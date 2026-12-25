(* The lock of §8.4 of the specification with a third context whose compare and swap fails and stores
   back.  Cell 1 is the data, cell 0 the lock.  Context 0 has written the data and releases the lock;
   context 2 reads the released value, expects another and stores it back; context 1 takes the lock
   from that store and reads the data.  The store back conveys what the release conveyed: the initial
   value of the data is not admissible there, the written one is. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Checker CheckerSound Orders AccessFacts Certain Textual.
Import ListNotations.

#[local] Instance zeros3 : Init := mkInit (fun _ => 0) (fun _ v => v).
Definition T3 : regs -> bool := fun _ => true.

Definition q0 : nat -> regs -> instr := fun k _ => match k with
  | 0 => ISt ty0 [1] T3 (fun _ => 1)
  | 1 => IFn FSs
  | 2 => IFn FLs
  | 3 => ISt ty0 [0] T3 (fun _ => 2)
  | _ => INop end.
Definition q1 : nat -> regs -> instr := fun k _ => match k with
  | 0 => ICas ty0 [0] T3 (fun _ => onerep 2) (fun _ => 1)
  | 1 => IFn FLl
  | 2 => IFn FLs
  | 3 => ILd ty0 [1] T3
  | _ => INop end.
Definition q2 : nat -> regs -> instr := fun k _ => match k with
  | 0 => ICas ty0 [0] T3 (fun _ => onerep 7) (fun _ => 3)
  | _ => INop end.
Definition pk : prog := [q0; q1; q2].

(* [data]: the write of the data that context 1's load observes, None for the initial value *)
Definition tk (data : option nat) : trace :=
  [ mkP 0 (KSt [1] [1]) [] [] [] (opT ty0); mkP 0 (KF FSs) [] [] [] (opT ty0); mkP 0 (KF FLs) [] [] [] (opT ty0);
    mkP 0 (KSt [0] [2]) [] [] [] (opT ty0);
    mkP 2 (KCl [0] true) [(0, Some 3)] [] [] (opT ty0); mkP 2 (KCs [0] [2] 4 false) [] [] [] (opT ty0);     (* stores back *)
    mkP 1 (KCl [0] true) [(0, Some 5)] [] [] (opT ty0); mkP 1 (KCs [0] [1] 6 true) [] [] [] (mkO ty0 [onerep 2]);      (* takes the lock *)
    mkP 1 (KF FLl) [] [] [] (opT ty0); mkP 1 (KF FLs) [] [] [] (opT ty0);
    mkP 1 (KLd [1]) [(1, data)] [] [] (opT ty0) ].

(* with no reliance there is nothing to satisfy *)
Lemma none_satisfiable : forall p t N, (forall n q, nth_error t n = Some q -> prel q = []) -> satisfiable p t N.
Proof.
  intros p t N H c nu.
  assert (R : crel t c = []).
  { unfold crel. induction t as [|a t IH]; [reflexivity|]. cbn [flat_map]. rewrite (H 0 a eq_refl).
    destruct (pctx a =? c); cbn [app]; apply IH; intros n q; apply (H (S n)). }
  rewrite R. unfold Model.consistent. apply forallb_forall. intros e _. cbn [forallb existsb negb andb].
  rewrite orb_true_r. apply orb_true_r.
Qed.
(* each part in the order of its context, with no commitment *)
Definition plainb (p : prog) (N : nat) (t : trace) : bool :=
  forallb (fun i => match nth_error t i with
                    | Some x => Nat.ltb (pctx x) (length p) && shape_okb (firstn i t) x
                                && inorder p (firstn i t) x N && nocommit x
                    | None => true end) (seq 0 (length t)).
Lemma plain_run : forall p N t, plainb p N t = true -> run p N t.
Proof.
  intros p N t. induction t as [|x t IH] using rev_ind; intros H; [constructor|].
  unfold plainb in H. rewrite forallb_forall in H.
  assert (Old : plainb p N t = true).
  { unfold plainb. apply forallb_forall. intros i I. apply in_seq in I.
    specialize (H i ltac:(apply in_seq; rewrite length_app; cbn; lia)). rewrite nth_error_app1 in H by lia.
    rewrite firstn_app in H. replace (i - length t) with 0 in H by lia. rewrite firstn_O, app_nil_r in H. exact H. }
  pose proof (H (length t) ltac:(apply in_seq; rewrite length_app; cbn; lia)) as L.
  rewrite nth_error_app2, Nat.sub_diag in L by lia. cbn [nth_error] in L.
  rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r in L.
  repeat (apply andb_true_iff in L; destruct L as [L ?]). apply Nat.ltb_lt in L.
  constructor; [exact (IH Old)|split; [exact L|split; [assumption|left; auto]]|].
  apply none_satisfiable. intros n q Hn. apply nth_error_In in Hn. apply In_nth_error in Hn. destruct Hn as (i & Hi).
  assert (Li : i < length (t ++ [x])) by (apply nth_error_Some; congruence).
  specialize (H i ltac:(apply in_seq; lia)). rewrite Hi in H.
  apply andb_true_iff in H. destruct H as [_ H]. unfold nocommit in H.
  destruct (pcnt q); [|discriminate]. destruct (prel q); [reflexivity|discriminate].
Qed.

(* the initial value of the data: a run that finishes, and no order of its cells *)
Theorem stale_run : run pk 5 (tk None) /\ finishedb pk 5 (tk None) = true /\ orders pk 5 (tk None) = [].
Proof. split; [apply plain_run|split]; vm_compute; reflexivity. Qed.
(* every course ends within 4 slots, and no execution of the text within fewer *)
Lemma pk_bounded : forall N, 4 <= N -> bounded pk N.
Proof.
  intros N L c k r Lk. unfold pk, ins, code.
  destruct c as [|[|[|c]]]; destruct k as [|[|[|[|k]]]]; try lia; try reflexivity; destruct c; reflexivity.
Qed.
Theorem stale_not_admissible : forall S wo, ~ admissible_text pk S (tk None) wo.
Proof.
  intros S wo (N & En & _ & O & _).
  assert (L : 4 <= N).
  { destruct (le_lt_dec 4 N) as [|G]; [assumption|]. specialize (En 0 3 ltac:(lia)). discriminate En. }
  assert (A : forall c, actual pk (tk None) c N = actual pk (tk None) c 5).
  { intros c. unfold actual, perform.
    rewrite (walk_whole pk 4 (pk_bounded 4 (le_n _)) c (tk None) [] [] true nuact N L).
    rewrite (walk_whole pk 4 (pk_bounded 4 (le_n _)) c (tk None) [] [] true nuact 5) by lia. reflexivity. }
  assert (Ac : accs pk N (tk None) = accs pk 5 (tk None)).
  { unfold accs. apply flat_map_ext. intros c. rewrite A. reflexivity. }
  rewrite Ac in O. destruct stale_run as (R & F & E).
  destruct (orders_complete pk 5 (tk None) (accs_awf _ _ _ R F) wo O) as (ch & I & _). rewrite E in I. exact I.
Qed.
(* the written value: the same execution is admissible *)
Theorem fresh_admissible : exists wo, admissible_text pk (fun _ => True) (tk (Some 0)) wo.
Proof.
  assert (R : run pk 5 (tk (Some 0))) by (apply plain_run; vm_compute; reflexivity).
  assert (F : finishedb pk 5 (tk (Some 0)) = true) by (vm_compute; reflexivity).
  assert (O : exists ch, In ch (orders pk 5 (tk (Some 0)))).
  { destruct (orders pk 5 (tk (Some 0))) as [|ch l] eqn:E; [|exists ch; left; reflexivity].
    exfalso. revert E. vm_compute. discriminate. }
  destruct O as (ch & I). exists (wofun ch).
  apply (calm_text pk (fun _ => True) (@all_symbols zeros3 pk (fun _ _ => eq_refl)) 5).
  - split; [exact R|]. split; [exact F|]. apply orders_sound; [exact (accs_awf _ _ _ R F)|exact I].
  - intros c k. apply pk_bounded. lia.
  - apply calmb_calm. vm_compute. reflexivity.
Qed.
