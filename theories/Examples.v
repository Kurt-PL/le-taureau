(* M.2.6.6 is not empty: a race-free programme with an execution that is not in order, to which it
   applies; and a programme with an admissible execution that no interleaving has. *)
From Stdlib Require Import List Arith Lia Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements AccessFacts Persistence RunsRace Certain Textual Unbounded Fenced Checker CheckerSound.
Import ListNotations.

#[local] Instance zeros : Init := mkInit (fun _ => 0) (fun _ v => v).


(* ---------- race-free: an early store, a joint access between guards in two contexts ---------- *)
Definition T_ : regs -> bool := fun _ => true.
Definition pg : prog :=
  [ fun k _ => match k with
               | 0 => ISt ty0 [0] T_ (fun _ => 5)
               | 1 => ISt ty0 [1] T_ (fun _ => 7)
               | 2 => IFn FFull
               | 3 => ICas ty0 [2] T_ (fun _ => onerep 0) (fun _ => 1)
               | 4 => IFn FFull
               | _ => INop end;
    fun k _ => match k with
               | 0 => IFn FFull
               | 1 => ICas ty0 [2] T_ (fun _ => onerep 0) (fun _ => 1)
               | 2 => IFn FFull
               | _ => INop end ].

Definition g0 : part := mkP 0 (KSt [1] [7]) [] [] [] (opT ty0).          (* before the store to cell 0 *)
Definition tg : trace :=
  [ g0;
    mkP 0 (KSt [0] [5]) [] [] [] (opT ty0);
    mkP 0 (KF FFull) [] [] [] (opT ty0);
    mkP 1 (KF FFull) [] [] [] (opT ty0);
    mkP 0 (KCl [2] true) [(2, None)] [] [] (opT ty0);
    mkP 0 (KCs [2] [1] 4 true) [] [] [] (mkO ty0 [onerep 0]);
    mkP 0 (KF FFull) [] [] [] (opT ty0);
    mkP 1 (KCl [2] false) [(2, Some 5)] [] [] (opT ty0);
    mkP 1 (KF FFull) [] [] [] (opT ty0) ].

Lemma pg_wf : wf pg.
Proof.
  apply wf_id; [reflexivity|].
  intros c k r r' _. unfold ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|[|[|k]]]]]; cbn; auto.
Qed.
Lemma pg_cellful : cellful pg.
Proof.
  intros c k r. unfold ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|[|[|k]]]]]; cbn; congruence.
Qed.
Lemma pg_bounded : bounded pg 5.
Proof.
  intros c k r L. unfold ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|[|[|k]]]]]; cbn; try reflexivity; lia.
Qed.

(* the cells an instruction names *)
Lemma pg_cells : forall c k r x, In x (icells (ins pg c k r)) ->
  (c = 0 /\ k = 0 /\ x = 0) \/ (c = 0 /\ k = 1 /\ x = 1) \/ (x = 2 /\ ((c = 0 /\ k = 3) \/ (c = 1 /\ k = 1))).
Proof.
  intros c k r x. unfold ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|[|[|k]]]]]; cbn; intuition auto.
Qed.
Lemma pg_guarded : forall c k r, (c = 0 /\ k = 3) \/ (c = 1 /\ k = 1) -> between_guards pg c r k.
Proof.
  intros c k r H. split.
  - exists (pred k). split; [lia|]. split; [destruct H as [[-> ->]|[-> ->]]; reflexivity|]. intros j J. lia.
  - exists (S k). split; [lia|]. split; [destruct H as [[-> ->]|[-> ->]]; reflexivity|]. intros j J. lia.
Qed.

(* every event of a run that accesses says where it stands and which cells that slot names *)
Lemma run_acc : forall p m l s, srunI p m l s -> forall e xs w, In e l -> sacc e = Some (xs, w) ->
  exists r, icells (ins p (sx e) (sk e) r) = xs.
Proof.
  intros p m l s R. induction R as [|l s e s' R IH S_]; intros e0 xs w I A; [destruct I|].
  apply in_app_iff in I. destruct I as [I|[<-|[]]]; [eauto|].
  destruct S_ as [s c i H Ia Co|s c md ys g H Co|s c md ys g v H Co|s c md ys g ex nw b H Co ok|s c f H|s c H];
    cbn [sacc] in A; try discriminate A; cbn [sx sk]; exists (sr s c); rewrite H; cbn [icells]; congruence.
Qed.

Theorem pg_race_free : race_free pg 5 init.
Proof.
  intros l g [R _] (i & j & e1 & e2 & x & xs1 & xs2 & w1 & w2 & _ & E1 & E2 & Ne & A1 & A2 & X1 & X2 & _ & Nb & _).
  destruct (run_acc pg init l g R e1 xs1 w1 (nth_error_In _ _ E1) A1) as (r1 & C1).
  destruct (run_acc pg init l g R e2 xs2 w2 (nth_error_In _ _ E2) A2) as (r2 & C2).
  rewrite <- C1 in X1. rewrite <- C2 in X2. apply pg_cells in X1, X2.
  assert (P : ((sx e1 = 0 /\ sk e1 = 3) \/ (sx e1 = 1 /\ sk e1 = 1)) /\
              ((sx e2 = 0 /\ sk e2 = 3) \/ (sx e2 = 1 /\ sk e2 = 1))).
  { destruct X1 as [(a & b & c)|[(a & b & c)|(c & d)]]; destruct X2 as [(a' & b' & c')|[(a' & b' & c')|(c' & d')]];
      try congruence; auto. }
  apply Nb. split; apply between_guards_walls; apply pg_guarded; apply P.
Qed.

Lemma pg_satisfiable : forall t, (forall c, crel t c = []) -> satisfiable pg t 5.
Proof. intros t Cr c nu. rewrite Cr. apply nothing. Qed.

Ltac walks := apply pg_satisfiable; intros [|[|c]]; reflexivity.

Lemma pg_run : run pg 5 tg.
Proof.
  assert (R0 : run pg 5 [g0]).
  { refine (runS pg 5 [] g0 (run0 pg 5) _ _); [|walks].
    split; [cbn; lia|]. split; [reflexivity|]. right. split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    split; [intros nu; vm_compute; reflexivity|]. split; [intros nu nu'; vm_compute; reflexivity|].
    split; [intros nu; vm_compute; reflexivity|].
    intros nu. change (crel [] (pctx g0) ++ prel g0) with (@nil (rkey * bool)). apply nothing. }
  assert (R1 : run pg 5 ([g0] ++ [mkP 0 (KSt [0] [5]) [] [] [] (opT ty0)])).
  { apply runS; [exact R0| |walks].
    split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  cbn [app] in R1.
  assert (R2 : run pg 5 ([g0; mkP 0 (KSt [0] [5]) [] [] [] (opT ty0)] ++ [mkP 0 (KF FFull) [] [] [] (opT ty0)])).
  { apply runS; [exact R1| |walks].
    split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  cbn [app] in R2.
  assert (R3 : run pg 5 ([g0; mkP 0 (KSt [0] [5]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0)] ++ [mkP 1 (KF FFull) [] [] [] (opT ty0)])).
  { apply runS; [exact R2| |walks].
    split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  cbn [app] in R3.
  assert (R4 : run pg 5 ([g0; mkP 0 (KSt [0] [5]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0); mkP 1 (KF FFull) [] [] [] (opT ty0)] ++ [mkP 0 (KCl [2] true) [(2, None)] [] [] (opT ty0)])).
  { apply runS; [exact R3| |walks].
    split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  cbn [app] in R4.
  assert (R5 : run pg 5 ([g0; mkP 0 (KSt [0] [5]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0); mkP 1 (KF FFull) [] [] [] (opT ty0); mkP 0 (KCl [2] true) [(2, None)] [] [] (opT ty0)] ++ [mkP 0 (KCs [2] [1] 4 true) [] [] [] (mkO ty0 [onerep 0])])).
  { apply runS; [exact R4| |walks].
    split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  cbn [app] in R5.
  assert (R6 : run pg 5 ([g0; mkP 0 (KSt [0] [5]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0); mkP 1 (KF FFull) [] [] [] (opT ty0); mkP 0 (KCl [2] true) [(2, None)] [] [] (opT ty0); mkP 0 (KCs [2] [1] 4 true) [] [] [] (mkO ty0 [onerep 0])] ++ [mkP 0 (KF FFull) [] [] [] (opT ty0)])).
  { apply runS; [exact R5| |walks].
    split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  cbn [app] in R6.
  assert (R7 : run pg 5 ([g0; mkP 0 (KSt [0] [5]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0); mkP 1 (KF FFull) [] [] [] (opT ty0); mkP 0 (KCl [2] true) [(2, None)] [] [] (opT ty0); mkP 0 (KCs [2] [1] 4 true) [] [] [] (mkO ty0 [onerep 0]); mkP 0 (KF FFull) [] [] [] (opT ty0)] ++ [mkP 1 (KCl [2] false) [(2, Some 5)] [] [] (opT ty0)])).
  { apply runS; [exact R6| |walks].
    split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  cbn [app] in R7.
  assert (R8 : run pg 5 ([g0; mkP 0 (KSt [0] [5]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0); mkP 1 (KF FFull) [] [] [] (opT ty0); mkP 0 (KCl [2] true) [(2, None)] [] [] (opT ty0); mkP 0 (KCs [2] [1] 4 true) [] [] [] (mkO ty0 [onerep 0]); mkP 0 (KF FFull) [] [] [] (opT ty0); mkP 1 (KCl [2] false) [(2, Some 5)] [] [] (opT ty0)] ++ [mkP 1 (KF FFull) [] [] [] (opT ty0)])).
  { apply runS; [exact R7| |walks].
    split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  cbn [app] in R8.
  exact R8.
Qed.

Lemma pg_admissible : exists wo, admissible pg 5 tg wo.
Proof.
  set (wo := fun x : cell => match x with 0 => [1] | 1 => [0] | 2 => [5] | _ => [] end).
  exists wo. apply admitted_by; [exact pg_run|vm_compute; reflexivity| |vm_compute; reflexivity].
  intros x N. unfold wo. destruct x as [|[|[|x]]]; try reflexivity; exfalso; apply N; vm_compute; auto.
Qed.

(* the first part of that execution is early *)
Lemma tg_early : inorder pg [] g0 5 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma pg_symbols : symbols pg (fun _ => True).
Proof. apply all_symbols. reflexivity. Qed.
Lemma tg_calm : calm pg 5 tg.
Proof. apply calmb_calm. vm_compute. reflexivity. Qed.
(* M.2.6.6 applies *)
Theorem pg_applies : exists wo, admissible_text pg (fun _ => True) tg wo /\ as_interleaving pg 5 tg wo.
Proof.
  destruct pg_admissible as (wo & A). exists wo. split; [apply (calm_text pg _ pg_symbols 5 tg wo A); [intros c k; apply pg_bounded|exact tg_calm]|].
  exact (race_free_sc zeros pg 5 pg_wf pg_cellful pg_bounded pg_race_free tg wo A).
Qed.

(* ---------- a race: store buffering ---------- *)
Definition ps : prog :=
  [ fun k _ => match k with 0 => ISt ty0 [0] T_ (fun _ => 1) | 1 => ILd ty0 [1] T_ | _ => INop end;
    fun k _ => match k with 0 => ISt ty0 [1] T_ (fun _ => 1) | 1 => ILd ty0 [0] T_ | _ => INop end ].
Definition ts : trace :=
  [ mkP 0 (KLd [1]) [(1, None)] [] [] (opT ty0);
    mkP 1 (KLd [0]) [(0, None)] [] [] (opT ty0);
    mkP 0 (KSt [0] [1]) [] [] [] (opT ty0);
    mkP 1 (KSt [1] [1]) [] [] [] (opT ty0) ].

Lemma ps_sat : forall t, satisfiable ps t 2.
Proof.
  intros t. apply no_cas_satisfiable. intros c k r. unfold ins, code.
  destruct c as [|[|[|c]]]; destruct k as [|[|[|k]]]; reflexivity.
Qed.

Lemma ps_run : run ps 2 ts.
Proof.
  assert (R1 : run ps 2 [mkP 0 (KLd [1]) [(1, None)] [] [] (opT ty0)]).
  { refine (runS ps 2 [] _ (run0 ps 2) _ (ps_sat _)). split; [cbn; lia|]. split; [vm_compute; reflexivity|].
    right. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [intros nu; vm_compute; reflexivity|]. split; [intros nu nu'; vm_compute; reflexivity|].
    split; intros nu; vm_compute; reflexivity. }
  assert (R2 : run ps 2 ([mkP 0 (KLd [1]) [(1, None)] [] [] (opT ty0)] ++ [mkP 1 (KLd [0]) [(0, None)] [] [] (opT ty0)])).
  { refine (runS ps 2 _ _ R1 _ (ps_sat _)). split; [cbn; lia|]. split; [vm_compute; reflexivity|].
    right. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [intros nu; vm_compute; reflexivity|]. split; [intros nu nu'; vm_compute; reflexivity|].
    split; intros nu; vm_compute; reflexivity. }
  cbn [app] in R2.
  assert (R3 : run ps 2 ([mkP 0 (KLd [1]) [(1, None)] [] [] (opT ty0); mkP 1 (KLd [0]) [(0, None)] [] [] (opT ty0)] ++ [mkP 0 (KSt [0] [1]) [] [] [] (opT ty0)])).
  { refine (runS ps 2 _ _ R2 _ (ps_sat _)). split; [cbn; lia|]. split; [vm_compute; reflexivity|].
    left. split; vm_compute; reflexivity. }
  cbn [app] in R3. refine (runS ps 2 _ (mkP 1 (KSt [1] [1]) [] [] [] (opT ty0)) R3 _ (ps_sat _)).
  split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity.
Qed.

Lemma ps_admissible : exists wo, admissible ps 2 ts wo /\ outreg ps 2 ts 0 1 = 0 /\ outreg ps 2 ts 1 1 = 0.
Proof.
  set (wo := fun x : cell => match x with 0 => [2] | 1 => [3] | _ => [] end).
  exists wo. split; [|split; vm_compute; reflexivity]. apply admitted_by; [exact ps_run|vm_compute; reflexivity| |vm_compute; reflexivity].
  intros x N. unfold wo. destruct x as [|[|x]]; try reflexivity; exfalso; apply N; vm_compute; auto.
Qed.

(* in an interleaving one of the two loads reads 1 *)
Definition sb_inv (s : sst) : Prop :=
  sm s 0 = (if 1 <=? sp s 0 then 1 else 0) /\ sm s 1 = (if 1 <=? sp s 1 then 1 else 0) /\
  (2 <= sp s 0 -> sr s 0 1 = 0 -> 2 <= sp s 1 -> sr s 1 1 <> 0).

Lemma sb_step : forall s e s', sstep ps s e s' -> sb_inv s -> sb_inv s'.
Proof.
  intros s e s' H (M0 & M1 & Q).
  destruct H as [s c i Hi Ia Co|s c md xs g Hi Co|s c md xs g v Hi Co|s c md xs g ex nw b Hi Co ok|s c fk_ Hi|s c Hi];
    destruct c as [|[|[|c]]];
    match type of Hi with ins _ ?d _ _ = _ =>
      destruct (sp s d) as [|[|k]] eqn:Ek; unfold ins, code in Hi; cbn in Hi;
      try (destruct k as [|k]; cbn in Hi)
    end;
    try discriminate Hi; try (subst i; discriminate Ia);
    try (injection Hi as; subst); try discriminate Co; unfold sb_inv; cbn [sp sr sm]; unfold upd, mupd; cbn;
    rewrite ?Ek in *; cbn in *; (split; [|split]); auto; try lia; intros; cbn in *; try lia; try congruence.
  all: try (subst i; discriminate Co).
  all: rewrite ?M0, ?M1 in *; destruct (sp s 0) as [|[|?]] eqn:E0; destruct (sp s 1) as [|[|?]] eqn:E1; try lia; cbn in *;
    try congruence; try lia.
Qed.

Lemma sb_no_interleaving : forall wo, outreg ps 2 ts 0 1 = 0 -> outreg ps 2 ts 1 1 = 0 -> ~ as_interleaving ps 2 ts wo.
Proof.
  intros wo A B (l & g & R & Sp & Sr & _).
  assert (I : sb_inv g).
  { clear Sp Sr. induction R as [|l s e s' R IH S_]; [|exact (sb_step _ _ _ S_ IH)].
    unfold sb_inv, ssinit_of. cbn. split; [reflexivity|]. split; [reflexivity|]. intros H. lia. }
  destruct I as (_ & _ & I). rewrite (Sp 0), (Sp 1) in I by (cbn; lia).
  apply (I (le_n _)); [|apply le_n|]; rewrite (Sr _ 1) by (cbn; lia); assumption.
Qed.

Lemma ps_wf : wf ps.
Proof. apply wf_id; [reflexivity|]. intros c k r r' _. unfold ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|k]]]; cbn; auto. Qed.
Lemma ps_cellful : cellful ps.
Proof. intros c k r. unfold ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|k]]]; cbn; congruence. Qed.
Lemma ps_bounded : bounded ps 2.
Proof. intros c k r L. unfold ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|k]]]; cbn; try reflexivity; lia. Qed.

(* an admissible execution that no interleaving has; hence the programme is not race-free *)
Lemma ps_symbols : symbols ps (fun _ => True).
Proof. apply all_symbols. reflexivity. Qed.
Lemma ts_calm : calm ps 2 ts.
Proof. apply calmb_calm. vm_compute. reflexivity. Qed.
Theorem ps_not_interleaving : exists wo, admissible_text ps (fun _ => True) ts wo /\ ~ as_interleaving ps 2 ts wo.
Proof.
  destruct ps_admissible as (wo & A & R0 & R1). exists wo. split; [|exact (sb_no_interleaving wo R0 R1)].
  apply (calm_text ps _ ps_symbols 2 ts wo A); [intros c k; apply ps_bounded|exact ts_calm].
Qed.
Theorem ps_racy : ~ race_free ps 2 init.
Proof.
  intros F. destruct ps_admissible as (wo & A & R0 & R1). apply (sb_no_interleaving wo R0 R1).
  exact (race_free_sc zeros ps 2 ps_wf ps_cellful ps_bounded F ts wo A).
Qed.

(* ---------- fully fenced: a store of 5 between two guard() ---------- *)
Module Fence.
Definition pf : prog := [fun k _ => match k with 0 | 2 => IFn FFull
                                    | 1 => ISt ty0 [0] (fun _ => true) (fun _ => 5) | _ => INop end].
Definition tf : trace := [mkP 0 (KF FFull) [] [] [] (opT ty0); mkP 0 (KSt [0] [5]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0)].
Lemma pf_bounded : bounded pf 3.
Proof. intros c k r H. unfold pf, ins, code. destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn; try reflexivity; lia. Qed.
Theorem applies : exists wo, admissible_text pf (fun _ => True) tf wo /\ as_interleaving pf 3 tf wo /\ outmem tf wo 0 = 5.
Proof.
  assert (R : run pf 3 tf).
  { change tf with ((([] ++ [mkP 0 (KF FFull) [] [] [] (opT ty0)]) ++ [mkP 0 (KSt [0] [5]) [] [] [] (opT ty0)]) ++ [mkP 0 (KF FFull) [] [] [] (opT ty0)]).
    repeat (apply runS; [|split; [cbn; lia|split; [reflexivity|left; split; vm_compute; reflexivity]]|
              apply no_cas_satisfiable; intros [|[|c9]] [|[|[|[|k9]]]] r9; reflexivity]). constructor. }
  set (wo := fun x : cell => if Nat.eqb x 0 then [1] else []).
  assert (A : admissible pf 3 tf wo).
  { split; [exact R|]. split; [vm_compute; reflexivity|].
    assert (E : accs pf 3 tf = [mkA 1 0 1 [] [(0, 1)] [] []]) by (vm_compute; reflexivity).
    rewrite E. assert (C : tcells [mkA 1 0 1 [] [(0, 1)] [] []] = [0]) by reflexivity. rewrite C.
    assert (Ac : acyclic []).
    { intros a H. induction H; auto. }
    split; [|split; [|split; [|split]]].
    - intros x N. unfold wo. destruct (Nat.eqb_spec x 0); [|reflexivity]. destruct N. left. congruence.
    - intros x [<-|[]]. split; [repeat constructor; intros []|]. intros w. cbn. tauto.
    - intros x [<-|[]] a [<-|[]]. reflexivity.
    - intros x [<-|[]]. exact Ac.
    - exact Ac. }
  exists wo.
  split; [apply (calm_text pf _ (@all_symbols zeros pf (fun _ _ => eq_refl)) 3 tf wo A); [intros c k; apply pf_bounded|apply calmb_calm; vm_compute; reflexivity]|].
  split; [|reflexivity].
  assert (W : wf pf). { apply wf_id; [reflexivity|]. intros c k r r' _. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn; auto. }
  refine (fenced_sc zeros pf 3 W _ pf_bounded _ tf wo A).
  - intros c k r H. unfold ins, code in *. destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn in *; try discriminate.
  - intros c k r H _. unfold ins, code in H. destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn in H; try discriminate.
    split; [exists 0|exists 2]; (split; [lia|split; [reflexivity|intros j L; lia]]).
Qed.
End Fence.
