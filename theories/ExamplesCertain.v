(* Executions of the text, and traces that are not, with loops, branches and joint accesses. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements AccessFacts Orders Unbounded Checker CheckerSound Courses Certain Textual.
Import ListNotations.

(* ---------- the boundary of a load assumption ----------
   *&atomic mut a >.< 1 then 2 fails and stores nothing back; then b is loaded; d = 1 happens before
   the load of c, with a load assumption about the load of b, which has happened.  Refused: the failed
   joint access has taken its load part, so it is done, and in every run so is all before the load of
   b. *)
Module Differ.
#[local] Instance zeros : Init := mkInit (fun _ => 0) (fun _ v => v).
Definition T_ (_ : regs) : bool := true.
Definition p0 (k : nat) (r : regs) : instr :=
  match k with
  | 0 => ICas ty0 [0] T_ (fun _ => onerep 1) (fun _ => 2)
  | 1 => ILd ty0 [1] T_
  | 2 => ILd ty0 [2] T_
  | 3 => ISt ty0 [3] T_ (fun _ => 1)
  | _ => INop
  end.
Definition q : prog := [p0].
Definition cl := mkP 0 (KCl [0] false) [(0, None)] [] [] (opT ty0).
Definition lb := mkP 0 (KLd [1]) [(1, None)] [] [] (opT ty0).
Definition sd := mkP 0 (KSt [3] [1]) [] [1] [] (opT ty0).
Definition lc := mkP 0 (KLd [2]) [(2, None)] [] [] (opT ty0).
Definition tq : trace := [cl; lb; sd; lc].
Definition wq (x : cell) : list wid := match x with 3 => [2] | _ => [] end.
Definition all (_ : Programmes.val) : Prop := True.
Lemma q_bounded : bounded q 4.
Proof. intros c k r L. unfold q, ins, code. destruct c as [|[|c]]; destruct k as [|[|[|[|k]]]]; cbn; try reflexivity; lia. Qed.
Lemma no_rel : forall n c, crel (firstn n tq) c = [].
Proof. intros n c. destruct n as [|[|[|[|n]]]]; destruct c; try reflexivity; cbn; destruct n; reflexivity. Qed.

Lemma run_q : run q 4 tq.
Proof.
  assert (S : forall n, satisfiable q (firstn n tq) 4) by (intros n c nu; rewrite no_rel; apply nothing).
  assert (R2 : run q 4 [cl; lb]).
  { change [cl; lb] with (([] ++ [cl]) ++ [lb]).
    repeat (apply runS; [| |first [exact (S 1)|exact (S 2)]]); try apply run0.
    - split; [cbn; lia|]. split; [reflexivity|]. left. split; vm_compute; reflexivity.
    - split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity. }
  assert (R3 : run q 4 ([cl; lb] ++ [sd])).
  { apply runS; [exact R2| |exact (S 3)]. split; [cbn; lia|]. split; [vm_compute; reflexivity|]. right.
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|intros nu; apply nothing]. intros nu. unfold with_x, perform, wrun. cbn [sd pctx pkd]. 
    cbn -[lst_eqb]. destruct (vg nu 0); vm_compute; reflexivity. }
  change tq with (([cl; lb] ++ [sd]) ++ [lc]). apply runS; [exact R3| |exact (S 4)].
  split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity.
Qed.

(* the control: the parts run and the cells have an order; only the certainty refuses *)
Lemma admitted_wide : admissible q 4 tq wq.
Proof.
  apply admitted_by; [exact run_q|vm_compute; reflexivity| |vm_compute; reflexivity].
  intros x N. unfold wq. destruct x as [|[|[|[|x]]]]; try reflexivity; exfalso; apply N; vm_compute; auto.
Qed.

(* a failed joint access that has taken its load part is done: nothing is yet to happen *)
Theorem refused_by_certainty : forall wo, ~ admissible_text q all tq wo.
Proof.
  intros wo (N & En & Fin & _ & _ & Parts & _).
  assert (L : 4 <= N).
  { destruct (le_lt_dec 4 N) as [|G]; [assumption|]. specialize (En 0 3 ltac:(lia)). discriminate En. }
  assert (Ni : inorder q (firstn 2 tq) sd N = false).
  { unfold inorder, actual, perform.
    assert (G : forall m, 4 <= m -> wrun q (pctx sd) (firstn 2 tq) [] [] true nuact m =
                                    wrun q (pctx sd) (firstn 2 tq) [] [] true nuact 4).
    { intros m Lm. induction Lm as [|m Lm IH]; [reflexivity|]. rewrite <- IH. unfold wrun.
      rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. destruct (fold_left _ (seq 0 m) _) as [[r u] o].
      unfold vstep. rewrite (q_bounded (pctx sd) m r Lm). reflexivity. }
    rewrite (G N L). vm_compute. reflexivity. }
  destruct (Parts 2 sd eq_refl) as (_ & _ & [[Io _]|[_ E]]); [congruence|].
  destruct (en_load _ _ _ _ _ _ E 1 (or_introl eq_refl)) as (g & j & Rg & Gj & Ek & _ & Y).
  change (firstn 2 tq) with [cl; lb] in *. change (cnt0 [cl; lb] sd) with (@nil nat) in *.
  change (rel0 [cl; lb] sd) with (@nil (rkey * bool)) in *. change (pctx sd) with 0 in *.
  (* the runs of the context: the joint access, then the load of b *)
  assert (First : forall x, goes q all [cl; lb] 0 [] [] [] x -> eslot x = 0 /\ happened x = true /\ elp x = Some 0).
  { intros x (k & sup & o & (_ & Sk & Nk) & Len & _ & Per & ->).
    assert (k = 0).
    { destruct k as [|k]; [reflexivity|]. specialize (Sk 0 ltac:(cbn; lia)). discriminate Sk. }
    subst k. destruct o; [specialize (Per eq_refl); vm_compute in Per; discriminate Per|].
    vm_compute. auto. }
  destruct Rg as [|g y Rg Gy].
  { destruct (First j Gj) as (E0 & _). congruence. }
  destruct Rg as [|g z Rg Gz].
  2:{ exfalso.
      assert (Len : forall g9, runs q all [cl; lb] 0 [] [] g9 -> forall a b, g9 = a :: b -> eslot a = length b).
      { intros g9 R9. induction R9 as [|g9 x R9 IH Gx]; intros a b Q; [discriminate|]. injection Q as -> ->.
        destruct Gx as (k & sup & o & (Ak & Sk & Nk) & _ & _ & _ & ->). rewrite evaluation_slot.
        destruct b as [|h b']; cbn [after length] in *.
        - destruct k as [|k]; [reflexivity|]. specialize (Sk 0 ltac:(lia)). discriminate Sk.
        - pose proof (IH h b' eq_refl) as Eh. rewrite Eh in Ak, Sk.
          destruct (Nat.eq_dec k (S (length b'))) as [|Ne]; [assumption|]. exfalso.
          specialize (Sk (S (length b')) ltac:(lia)). unfold silent in Sk, Nk. unfold q, ins, code in Sk, Nk. cbn [nth] in Sk, Nk.
          destruct k as [|[|[|[|k]]]]; try lia; destruct (length b') as [|[|[|?]]]; try lia;
            cbn in Sk; try discriminate Sk; cbn in Nk; discriminate Nk. }
      pose proof (Len (z :: g) (runs_next _ _ _ _ _ _ _ _ Rg Gz) z g eq_refl) as Lz.
      pose proof (Len (y :: z :: g) (runs_next _ _ _ _ _ _ _ _ (runs_next _ _ _ _ _ _ _ _ Rg Gz) Gy) y (z :: g) eq_refl) as Ly.
      pose proof (Len (j :: y :: z :: g) (runs_next _ _ _ _ _ _ _ _ (runs_next _ _ _ _ _ _ _ _ (runs_next _ _ _ _ _ _ _ _ Rg Gz) Gy) Gj) j (y :: z :: g) eq_refl) as Lj.
      cbn [length] in *. lia. }
  destruct (First y Gy) as (Ey & Hy & Ly).
  destruct Y as [Y|(w & Iw & H)].
  - destruct Gj as (k & sup & o & (Ak & Sk & Nk) & _ & _ & _ & ->). rewrite evaluation_slot in Ek. subst k.
    revert Y. unfold evaluation. change (ins q 0 1 (regs_of [y])) with (ILd ty0 [1] T_). cbv zeta.
    assert (U : used_of [y] = [0]).
    { unfold used_of, taken. cbn [flat_map]. rewrite Ly, app_nil_r. destruct (esp y) eqn:Es; [|reflexivity].
      destruct Gy as (k & sup9 & o9 & (_ & Sk9 & _) & _ & _ & Per & Q).
      assert (k = 0) by (rewrite Q, evaluation_slot in Ey; exact Ey). subst k.
      destruct o9; [specialize (Per eq_refl); vm_compute in Per; discriminate Per|].
      rewrite Q in Es. vm_compute in Es. discriminate Es. }
    rewrite U. vm_compute. discriminate.
  - destruct Iw as [<-|[]]. congruence.
Qed.
End Differ.

(* ---------- a loop that runs as often as a value read ----------
   Load b, then load c as many times as the value read, then store 1 to a; the store happens first.
   The symbols are 0 to 3: the store stands at slot 1 in the execution and at slot 4 on the longest
   course. *)
Module Loop.
Definition four (v : val) : val := v mod 4.
#[local] Instance zeros : Init := mkInit (fun _ => 0) (fun n v => enc (map four (projs n v))).
Definition T_ (_ : regs) : bool := true.
Definition p0 (k : nat) (r : regs) : instr :=
  match k with
  | 0 => ILd ty0 [0] T_
  | S j => if k <=? r 0 then ILd ty0 [2] T_ else if j =? r 0 then ISt ty0 [1] T_ (fun _ => 1) else INop
  end.
Definition px : prog := [p0].
Definition S4 (v : val) : Prop := v < 4.
Definition s0 := mkP 0 (KSt [1] [1]) [] [] [] (opT ty0).
Definition l0 := mkP 0 (KLd [0]) [(0, None)] [] [] (opT ty0).
Definition tx : trace := [s0; l0].
Definition wx (x : cell) : list wid := match x with 1 => [0] | _ => [] end.

Lemma fill_in : forall n v, Forall S4 (projs n (fill n v)).
Proof.
  intros n v. cbn [fill zeros]. destruct n as [|n]; [constructor|].
  assert (L : length (map four (projs (S n) v)) = S n) by (rewrite length_map; apply projs_length).
  rewrite <- L at 1. rewrite projs_enc by (destruct (map four (projs (S n) v)); [discriminate L|discriminate]).
  apply Forall_map. apply Forall_forall. intros y _. apply Nat.mod_upper_bound. lia.
Qed.
Lemma px_symbols : symbols px S4.
Proof.
  split; [intros x; cbn; unfold S4; lia|]. split; [|split; [exact fill_in|]].
  - intros c k r _ _.
    assert (Ld : forall y, cl S4 (ILd ty0 [y] T_) r).
    { intros y. split; [cbn; repeat constructor; unfold S4; lia|]. intros w l L Fa. cbn.
      destruct l as [|v [|]]; try discriminate. inversion Fa; assumption. }
    assert (St : cl S4 (ISt ty0 [1] T_ (fun _ => 1)) r).
    { split; [cbn; repeat constructor; unfold S4; lia|]. intros w l _ _. constructor. }
    assert (No : cl S4 INop r) by (split; [constructor|intros w l _ _; constructor]).
    unfold ins, code, px. destruct c as [|c]; cbn [nth].
    + unfold p0. destruct k as [|k]; [apply Ld|]. destruct (_ <=? _); [apply Ld|]. destruct (_ =? _); assumption.
    + destruct c; exact No.
  - intros n l L Fa. cbn [fill zeros]. destruct n as [|n]; [destruct l; [reflexivity|discriminate]|].
    rewrite <- L at 1. rewrite projs_enc by (destruct l; [discriminate|discriminate]). f_equal.
    clear L. induction Fa as [|y l Hy Fa IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal.
    apply Nat.mod_small. exact Hy.
Qed.

(* the walk up to the store: loads only *)
Definition loads (w : wstate) := Forall (fun e => ei e = ILd ty0 [0] T_ \/ ei e = ILd ty0 [2] T_) (snd w).
Lemma upto : forall nu j, j <= four (vf nu 0) ->
  let w := wrun px 0 [] [] [] false nu (S j) in
  fst (fst w) 0 = four (vf nu 0) /\ snd (fst w) = [] /\ loads w.
Proof.
  intros nu j. induction j as [|j IH]; intros L.
  - cbn. repeat split. constructor; [left; reflexivity|constructor].
  - destruct (IH ltac:(lia)) as (A & B & C). cbv zeta. unfold wrun in *. rewrite (seq_S (S j) 0), fold_left_app.
    cbn [fold_left Nat.add]. destruct (fold_left _ (seq 0 (S j)) _) as [[r u] o]. cbn [fst snd] in A, B. subst u.
    unfold vstep. unfold ins, code, px. cbn [nth]. unfold p0.
    assert (Q : (S j <=? r 0) = true) by (apply Nat.leb_le; lia). rewrite Q. cbn [executes isacc icond ieval fst T_ negb].
    cbn [icells dd nodup in_dec take takepart]. unfold loads in *. cbn [fst snd]. repeat split.
    + unfold upd. cbn. exact A.
    + constructor; [right; reflexivity|exact C].
Qed.
Lemma stands_stays : forall l r, cond4 (KSt [1] [1], opT ty0) [] l = true -> cond4 (KSt [1] [1], opT ty0) [] (l ++ r) = true.
Proof.
  intros l r. generalize (@nil ev). induction l as [|a l IH]; intros b H; [discriminate|].
  cbn [app cond4] in *. destruct (lacks _ a); [exact H|apply IH; exact H].
Qed.
Lemma placed : forall nu, cond4 (KSt [1] [1], opT ty0) [] (perform px 0 [] [] [] false nu 5) = true.
Proof.
  intros nu. set (m := four (vf nu 0)).
  assert (B : m < 4) by (apply Nat.mod_upper_bound; lia).
  apply (walked_longer px [] 0 [] [] (cond4 (KSt [1] [1], opT ty0) []) stands_stays nu (S (S m)) 5); [lia|].
  destruct (upto nu m (le_n _)) as (A & Bu & C). unfold walked, perform, wrun in *.
  rewrite (seq_S (S m) 0), fold_left_app. cbn [fold_left Nat.add].
  destruct (fold_left _ (seq 0 (S m)) _) as [[r u] o]. cbn [fst snd] in A, Bu. subst u.
  unfold vstep. unfold ins, code, px. cbn [nth]. unfold p0. rewrite A. fold m.
  assert (Q : (S m <=? m) = false) by (apply Nat.leb_gt; lia). rewrite Q, Nat.eqb_refl.
  cbn [executes isacc icond ieval fst T_ negb icells dd nodup in_dec take takepart length projs snd rev].
  unfold loads in C. cbn [snd] in C. apply Forall_rev in C.
  assert (G : forall l before, Forall (fun e => ei e = ILd ty0 [0] T_ \/ ei e = ILd ty0 [2] T_) before ->
            Forall (fun e => ei e = ILd ty0 [0] T_ \/ ei e = ILd ty0 [2] T_) l ->
            forall k, cond4 (KSt [1] [1], opT ty0) before (l ++ [mkE_ k (ISt ty0 [1] T_ (fun _ => 1)) [] [1] [] false None None]) = true).
  { intros l. induction l as [|a l IH]; intros before Bf Fl k.
    - cbn [app cond4]. change (lacks (KSt [1] [1], opT ty0) (mkE_ k (ISt ty0 [1] T_ (fun _ => 1)) [] [1] [] false None None)) with true.
      cbn iota. apply forallb_forall. intros y I. rewrite Forall_forall in Bf. destruct (Bf y I) as [->| ->]; reflexivity.
    - cbn [app cond4]. inversion Fl as [|? ? Ha Fl']; subst.
      assert (N : lacks (KSt [1] [1], opT ty0) a = false) by (unfold lacks, lacks_kcv, sameops; cbn [fst snd]; destruct Ha as [->| ->]; reflexivity).
      rewrite N. apply IH; [constructor; assumption|assumption]. }
  apply G; [constructor|exact C].
Qed.

Lemma s0_early : early px [] s0 5.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact placed|]. intros nu. apply nothing.
Qed.
Lemma sat : forall t, (forall c, crel t c = []) -> satisfiable px t 5.
Proof. intros t Q c nu. rewrite Q. apply nothing. Qed.
Lemma run_x : run px 5 tx.
Proof.
  assert (R1 : run px 5 [s0]).
  { refine (runS px 5 [] s0 (run0 px 5) _ (sat _ _)); [|intros [|c]; reflexivity].
    split; [cbn; lia|]. split; [reflexivity|]. right. split; [vm_compute; reflexivity|exact s0_early]. }
  refine (runS px 5 [s0] l0 R1 _ (sat _ _)); [|intros [|c]; reflexivity].
  split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity.
Qed.

Lemma admitted_wide : admissible px 5 tx wx.
Proof.
  apply admitted_by; [exact run_x|vm_compute; reflexivity| |vm_compute; reflexivity].
  intros x N. unfold wx. destruct x as [|[|x]]; try reflexivity; exfalso; apply N; vm_compute; auto.
Qed.
(* the store stands at slot 1 in the execution, and is early *)
Lemma s0_is_early : inorder px [] s0 5 = false.
Proof. vm_compute. reflexivity. Qed.
End Loop.
Theorem loop_admitted : @admissible_text Loop.zeros Loop.px Loop.S4 Loop.tx Loop.wx.
Proof.
  apply (@calm_text Loop.zeros Loop.px Loop.S4 Loop.px_symbols 5 _ _ Loop.admitted_wide).
  - intros c k L. destruct c as [|c]; [|unfold ins, code, Loop.px; cbn; destruct c; reflexivity].
    assert (E : @actregs Loop.zeros Loop.px Loop.tx 0 5 0 = 0) by (vm_compute; reflexivity).
    change (Loop.p0 k (@actregs Loop.zeros Loop.px Loop.tx 0 5) = INop). unfold Loop.p0. destruct k as [|k]; [lia|].
    rewrite E. destruct (Nat.leb_spec (S k) 0); [lia|]. destruct (Nat.eqb_spec k 0); [lia|reflexivity].
  - apply (@calmb_calm Loop.zeros). vm_compute. reflexivity.
Qed.

(* ---------- a waiting loop: not certain, since it has an endless way ----------
   Context 0 loads b until it reads other than 0, then stores a.  No trace has that store first. *)
Module Waiting.
#[local] Instance zeros : Init := mkInit (fun _ => 0) (fun _ v => v).
Definition T_ (_ : regs) : bool := true.
Definition p0 (k : nat) (r : regs) : instr :=
  if forallb (fun i => r i =? 0) (seq 0 k) then ILd ty0 [0] T_
  else match k with 0 => INop | S j => if r j =? 0 then INop else ISt ty0 [1] T_ (fun _ => 1) end.
Definition w : prog := [p0].
Definition sa := mkP 0 (KSt [1] [1]) [] [] [] (opT ty0).
Definition all (_ : Programmes.val) : Prop := True.

Lemma never : forall g, cert w all [] 0 [] [] (ready w 0 [] sa) g -> (forall j, regs_of g j = 0) -> False.
Proof.
  intros g H. induction H as [g Ex All IH]. intros Z.
  set (k := after g).
  assert (I : ins w 0 k (regs_of g) = ILd ty0 [0] T_).
  { unfold w, ins, code. cbn [nth]. unfold p0.
    replace (forallb _ _) with true; [reflexivity|]. symmetry. apply forallb_forall. intros i _. rewrite Z. reflexivity. }
  set (y := evaluation w [] 0 [] [] g k [0] false).
  assert (G : goes w all [] 0 [] [] g y).
  { exists k, [0], false. split.
    - split; [unfold k; lia|]. split; [unfold k; intros j L; lia|]. unfold silent. rewrite I. reflexivity.
    - split; [rewrite I; reflexivity|]. split; [repeat constructor|]. split; [intros Q; discriminate Q|reflexivity]. }
  assert (Q : ready w 0 [] sa g y = false).
  { unfold ready, takes, y, evaluation. rewrite I. reflexivity. }
  apply (IH y G Q). intros j. unfold y, evaluation. rewrite I. cbn [regs_of fold_right local eslot ei esym].
  fold (regs_of g). unfold upd, read_yields. cbn [memn existsb]. destruct (j =? k); [|apply Z].
  unfold take, takepart. reflexivity.
Qed.
Theorem refused : forall t wo, nth_error t 0 = Some sa -> ~ admissible_text w all t wo.
Proof.
  intros t wo H (N & _ & Fin & _ & _ & Parts & _).
  destruct (Parts 0 sa H) as (_ & _ & [[Io _]|[_ E]]).
  - cbn [firstn] in Io. unfold inorder, actual, perform, wrun in Io. destruct N as [|N]; [discriminate Io|].
    change (seq 0 (S N)) with (0 :: seq 1 N) in Io. cbn [fold_left] in Io.
    match type of Io with context [fold_left ?f (seq 1 N) ?s] =>
      assert (G : exists l, rev (snd (fold_left f (seq 1 N) s)) = rev (snd s) ++ l) end.
    { generalize (seq 1 N). intros ks. match goal with |- context [fold_left _ ks ?s] => generalize s end.
      induction ks as [|k ks IH]; intros s; [exists []; rewrite app_nil_r; reflexivity|]. cbn [fold_left].
      match goal with |- context [fold_left ?f ks ?s9] => destruct (IH s9) as (l & El) end. rewrite El.
      destruct s as [[r u] o]. unfold vstep. destruct (negb _); [exists l; reflexivity|].
      destruct (ins w (pctx sa) k r) as [? ? ?|? ? ? ?|? ? ? ? ?|?|]; cbv zeta; cbn [snd rev];
        try (eexists (_ ++ l); apply eq_sym, app_assoc). exists l. reflexivity. }
    destruct G as (l & G). rewrite G in Io. cbn in Io. discriminate Io.
  - apply (never [] (en_place _ _ _ _ _ _ E)). reflexivity.
Qed.
End Waiting.

(* ---------- a store in both branches, and in one branch ----------
   let r = *&atomic b;  if r == 0 { a = 1 } else { a = 1 }     and the same without the else *)
Module Branches.
#[local] Instance zeros : Init := mkInit (fun _ => 0) (fun _ v => v).
Definition T_ (_ : regs) : bool := true.
Definition st1 : instr := ISt ty0 [1] T_ (fun _ => 1).
Definition both (k : nat) (r : regs) : instr :=
  match k with 0 => ILd ty0 [0] T_ | 1 => if r 0 =? 0 then st1 else INop | 2 => if r 0 =? 0 then INop else st1 | _ => INop end.
Definition one (k : nat) (r : regs) : instr :=
  match k with 0 => ILd ty0 [0] T_ | 1 => if r 0 =? 0 then st1 else INop | _ => INop end.
Definition sa := mkP 0 (KSt [1] [1]) [] [] [] (opT ty0).
Definition lb := mkP 0 (KLd [0]) [(0, None)] [] [] (opT ty0).
Definition tb : trace := [sa; lb].
Definition wb (x : cell) : list wid := match x with 1 => [0] | _ => [] end.
Definition all (_ : Programmes.val) : Prop := True.

Lemma run_b : run [both] 3 tb.
Proof.
  assert (S : forall t, (forall c, crel t c = []) -> satisfiable [both] t 3)
    by (intros t Z c nu; rewrite Z; apply nothing).
  change tb with (([] ++ [sa]) ++ [lb]).
  apply runS; [apply runS; [apply run0| |apply S; intros [|c]; reflexivity]| |apply S; intros [|c]; reflexivity].
  - split; [cbn; lia|]. split; [reflexivity|]. right. split; [vm_compute; reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [|intros nu; apply nothing].
    intros nu. unfold with_x, perform, wrun. cbn -[lst_eqb]. destruct (vf nu 0); vm_compute; reflexivity.
  - split; [cbn; lia|]. split; [vm_compute; reflexivity|]. left. split; vm_compute; reflexivity.
Qed.
Theorem both_admitted : admissible_text [both] all tb wb.
Proof.
  assert (Sy : symbols [both] all) by (apply all_symbols; reflexivity).
  exists 3. split.
  { intros c k L. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn; try reflexivity; lia. }
  split; [vm_compute; reflexivity|]. split.
  { refine (proj2 (proj2 (admitted_by _ 3 tb wb run_b ltac:(vm_compute; reflexivity) _ ltac:(vm_compute; reflexivity)))).
    intros x N. unfold wb. destruct x as [|[|x]]; try reflexivity; exfalso; apply N; vm_compute; auto. }
  split; [exact Sy|]. split.
  2:{ intros m c g _. replace (crel (firstn m tb) c) with (@nil (rkey * bool)); [apply nothing|].
      destruct m as [|[|[|m]]]; destruct c; reflexivity. }
  intros n x Hx. pose proof (run_part [both] 3 tb n x run_b Hx) as (Cx & Sh & D). split; [exact Cx|]. split; [exact Sh|].
  destruct D as [D|[Ni _]]; [left; exact D|right]. split; [exact Ni|].
  destruct n as [|[|n]]; cbn in Hx; [|injection Hx as <-; vm_compute in Ni; discriminate Ni|destruct n; discriminate].
  injection Hx as <-. cbn [firstn]. constructor.
  - reflexivity.
  - exact Logic.I.
  - apply (bound_cert [both] all [] 0 _ _ Sy _ 3). intros nu. unfold found, perform, wrun.
    change (cnt1 [] sa) with (@nil nat). change (rel1 [] sa) with (@nil (rkey * bool)). change (pctx sa) with 0.
    cbn -[lst_eqb scan]. destruct (vf nu 0); vm_compute; reflexivity.
  - exact Logic.I.
  - intros k [].
  - intros key b [].
  - intros g _. apply nothing.
Qed.
(* where b is read other than 0 nothing is performed after the load *)
Theorem one_refused : forall t wo, nth_error t 0 = Some sa -> ~ admissible_text [one] all t wo.
Proof.
  intros t wo H (N & _ & Fin & _ & _ & Parts & _).
  destruct (Parts 0 sa H) as (_ & _ & [[Io _]|[_ E]]).
  - cbn [firstn] in Io. unfold inorder, actual, perform, wrun in Io. destruct N as [|N]; [discriminate Io|].
    change (seq 0 (S N)) with (0 :: seq 1 N) in Io. cbn [fold_left] in Io.
    match type of Io with context [fold_left ?f (seq 1 N) ?s] =>
      assert (G : exists l, rev (snd (fold_left f (seq 1 N) s)) = rev (snd s) ++ l) end.
    { generalize (seq 1 N). intros ks. match goal with |- context [fold_left _ ks ?s] => generalize s end.
      induction ks as [|k ks IH]; intros s; [exists []; rewrite app_nil_r; reflexivity|]. cbn [fold_left].
      match goal with |- context [fold_left ?f ks ?s9] => destruct (IH s9) as (l & El) end. rewrite El.
      destruct s as [[r u] o]. unfold vstep. destruct (negb _); [exists l; reflexivity|].
      destruct (ins [one] (pctx sa) k r) as [? ? ?|? ? ? ?|? ? ? ? ?|?|]; cbv zeta; cbn [snd rev];
        try (eexists (_ ++ l); apply eq_sym, app_assoc). exists l. reflexivity. }
    destruct G as (l & G). rewrite G in Io. cbn in Io. discriminate Io.
  - pose proof (en_place _ _ _ _ _ _ E) as C. cbn [firstn] in C.
    change (cnt1 [] sa) with (@nil nat) in C. change (rel1 [] sa) with (@nil (rkey * bool)) in C.
    change (pctx sa) with 0 in C. inversion C as [g _ All]; subst g.
    set (x := evaluation [one] [] 0 [] [] [] 0 [1] false).
    assert (G : goes [one] all [] 0 [] [] [] x).
    { exists 0, [1], false. split.
      - split; [cbn; lia|]. split; [intros j L; cbn in L; lia|reflexivity].
      - split; [reflexivity|]. split; [repeat constructor|]. split; [intros Q; discriminate Q|reflexivity]. }
    specialize (All x G eq_refl). inversion All as [g9 (y & k & sup & o & (Af & _ & Ns) & _) _]; subst g9.
    cbn [x evaluation after eslot] in Af. destruct k as [|[|k]]; [cbn in Af; lia| |]; vm_compute in Ns; discriminate Ns.
Qed.
End Branches.

(* ---------- the first example of 2.3.4 ----------
   context A: let r0 = *&atomic y;  let c = &atomic mut x >.< 0 then r0;  *&atomic mut x = 1;
   context B: let r1 = *&atomic x;  *&atomic mut y = r1;
   r0 = 1 with r1 = 1: the load part happens first and observes 0; the store to x assumes that the
   joint access fails, and happens early.  Cell 0 is x, cell 1 is y. *)
Module Joint.
#[local] Instance zeros : Init := mkInit (fun _ => 0) (fun _ v => v).
Definition T_ (_ : regs) : bool := true.
Definition a0 (k : nat) (r : regs) : instr :=
  match k with
  | 0 => ILd ty0 [1] T_
  | 1 => ICas ty0 [0] T_ (fun _ => onerep 0) (fun r => r 0)
  | 2 => ISt ty0 [0] T_ (fun _ => 1)
  | _ => INop
  end.
Definition b0 (k : nat) (r : regs) : instr :=
  match k with 0 => ILd ty0 [0] T_ | 1 => ISt ty0 [1] T_ (fun r => r 0) | _ => INop end.
Definition e : prog := [a0; b0].
Definition all (_ : Programmes.val) : Prop := True.
Definition cl := mkP 0 (KCl [0] false) [(0, None)] [] [] (opT ty0).
Definition sx := mkP 0 (KSt [0] [1]) [] [] [(RT 0, false)] (opT ty0).
Definition rx := mkP 1 (KLd [0]) [(0, Some 1)] [] [] (opT ty0).
Definition sy := mkP 1 (KSt [1] [1]) [] [] [] (opT ty0).
Definition ry := mkP 0 (KLd [1]) [(1, Some 3)] [] [] (opT ty0).
Definition te : trace := [cl; sx; rx; sy; ry].
Definition we (x : cell) : list wid := match x with 0 => [1] | 1 => [3] | _ => [] end.

Lemma e_symbols : symbols e all.
Proof. apply all_symbols. reflexivity. Qed.
Lemma e_ends : forall c k, 3 <= k -> ins e c k (actregs e te c 3) = INop.
Proof. intros c k L. unfold e, ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|k]]]; cbn; try reflexivity; lia. Qed.
(* what holds of the assumption of failure in every walk *)
Lemma holds : forall R l, (R = [] \/ R = [(RT 0, false)]) ->
  (forall ev_, In ev_ l -> keyed (RT 0) ev_ = true -> eok ev_ = false) -> Model.consistent R l = true.
Proof.
  intros R l [->| ->] H; [apply nothing|]. unfold Model.consistent. apply forallb_forall. intros ev_ I.
  cbn [forallb existsb fst snd]. destruct (keyed (RT 0) ev_) eqn:K; cbn [negb orb andb]; [|rewrite ?orb_true_r; destruct (is_cas (ei ev_)); reflexivity].
  rewrite (H ev_ I K). cbn. destruct (is_cas (ei ev_)); reflexivity.
Qed.
Lemma walks_hold : forall t c cnt rel nu n, (rel = [] /\ c = 1) \/ (rel = [(RT 0, false)] /\ c = 0 /\ t <> [] /\
    (t = [cl] \/ t = [cl; sx] \/ t = [cl; sx; rx] \/ t = [cl; sx; rx; sy] \/ t = te)) ->
  Model.consistent rel (perform e c t cnt rel false nu n) = true.
Proof.
  intros t c cnt rel nu n [[-> _]|(-> & -> & _ & Ts)]; [apply nothing|]. apply holds; [auto|]. intros ev_ I K.
  unfold perform in I. apply in_rev in I. revert ev_ I K.
  induction n as [|n IH]; intros ev_ I K; [destruct I|]. unfold wrun in *.
  rewrite seq_S, fold_left_app in I. cbn [fold_left Nat.add] in I.
  destruct (fold_left _ (seq 0 n) _) as [[r u] o]. cbn [snd] in IH.
  destruct n as [|[|[|n]]].
  - unfold vstep, e, ins, code in I. cbn in I. destruct I as [<-|I]; [discriminate K|exact (IH ev_ I K)].
  - assert (St : storeof 0 0 t = None) by (destruct Ts as [->|[->|[->|[->| ->]]]]; reflexivity).
    unfold vstep, e, ins, code in I. cbn [nth a0 executes isacc icond ieval fst T_ negb] in I. cbv zeta in I.
    cbn [snd] in I. destruct I as [<-|I]; [|exact (IH ev_ I K)]. unfold keyed in K. cbn [ei is_cas elp andb eslot] in K.
    cbn [eok]. destruct (take t 0 (KCl (icells (ICas ty0 [0] T_ (fun _ => onerep 0) (fun r0 => r0 0))) true, opT ty0) u) as [q9|] eqn:Tk.
    2:{ discriminate K. }
    apply Nat.eqb_eq in K. subst q9. rewrite St. cbn. reflexivity.
  - unfold vstep, e, ins, code in I. cbn in I. destruct I as [<-|I]; [discriminate K|exact (IH ev_ I K)].
  - unfold vstep, e, ins, code in I. cbn in I. exact (IH ev_ I K).
Qed.

Lemma parts : forall n x, nth_error te n = Some x -> (n = 0 /\ x = cl) \/ (n = 1 /\ x = sx) \/
  (pctx x < 2 /\ shape_okb (firstn n te) x = true /\ inorder e (firstn n te) x 3 = true /\ nocommit x = true).
Proof.
  intros n x Hx. destruct n as [|[|[|[|[|n]]]]]; cbn in Hx; try (destruct n; discriminate Hx); injection Hx as <-; auto;
    right; right; (split; [cbn; lia|]); repeat split; vm_compute; reflexivity.
Qed.
Lemma cl_early : early e [] cl 3.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [|intros nu; apply nothing]. intros nu. unfold with_x, perform, wrun. cbn -[lst_eqb]. vm_compute. reflexivity.
Qed.
Lemma sx_walk : forall nu, cond4 (psig sx) [] (perform e 0 [cl] [] [(RT 0, false)] false nu 3) = true.
Proof. intros nu. unfold perform, wrun. cbn -[lst_eqb]. vm_compute. reflexivity. Qed.
Lemma sx_early : early e [cl] sx 3.
Proof.
  split; [reflexivity|]. split; [intros nu; unfold may_rely_at, before_x, perform, wrun; cbn -[lst_eqb]; vm_compute; reflexivity|].
  split; [intros nu nu'; unfold same_syms, before_x, perform, wrun; cbn -[lst_eqb]; vm_compute; reflexivity|].
  split; [exact sx_walk|]. intros nu. change (crel [cl] (pctx sx) ++ prel sx) with [(RT 0, false)].
  unfold with_x. change (ccnt [cl] (pctx sx) ++ pcnt sx) with (@nil nat).
  change (crel [cl] (pctx sx) ++ prel sx ++ ownsh sx) with [(RT 0, false)].
  apply walks_hold. right. repeat split; auto. discriminate.
Qed.
(* after the second part the assumption stands, and the trace is one of four *)
Lemma later : forall n c, crel (firstn (S (S n)) te) c = (if c =? 0 then [(RT 0, false)] else []) /\
  firstn (S (S n)) te <> [] /\
  (firstn (S (S n)) te = [cl] \/ firstn (S (S n)) te = [cl; sx] \/ firstn (S (S n)) te = [cl; sx; rx] \/
   firstn (S (S n)) te = [cl; sx; rx; sy] \/ firstn (S (S n)) te = te).
Proof.
  intros n c. destruct n as [|[|[|n]]].
  4:{ rewrite firstn_all2 by (cbn; lia). split; [destruct c as [|[|c]]; reflexivity|]. split; [discriminate|auto]. }
  all: (split; [destruct c as [|[|c]]; reflexivity|]); (split; [discriminate|]); cbn [firstn te]; auto 8.
Qed.
Lemma sat : forall n, satisfiable e (firstn n te) 3.
Proof.
  intros n c nu. destruct n as [|[|n]].
  - apply nothing.
  - destruct c; apply nothing.
  - destruct (later n c) as (Q & Ne & Ts). rewrite Q. destruct (Nat.eqb_spec c 0) as [->|]; [|apply nothing].
    apply walks_hold. right. auto.
Qed.
Lemma run_e : run e 3 te.
Proof.
  assert (R : forall n, n <= 5 -> run e 3 (firstn n te)).
  { induction n as [|n IH]; intros L; [constructor|].
    destruct (nth_error te n) as [x|] eqn:Hx; [|apply nth_error_None in Hx; cbn in Hx; lia].
    rewrite (lengthen_snoc te n x Hx). apply runS; [apply IH; lia| |rewrite <- (lengthen_snoc te n x Hx); apply sat].
    destruct (parts n x Hx) as [[-> ->]|[[-> ->]|(A & B & C & D)]].
    - split; [cbn; lia|]. split; [reflexivity|]. right. split; [vm_compute; reflexivity|exact cl_early].
    - split; [cbn; lia|]. split; [reflexivity|]. right. split; [vm_compute; reflexivity|exact sx_early].
    - split; [exact A|]. split; [exact B|]. left. auto. }
  exact (R 5 (le_n _)).
Qed.

Theorem admitted : admissible_text e all te we /\ actregs e te 0 3 0 = 1 /\ actregs e te 1 3 0 = 1.
Proof.
  split; [|split; vm_compute; reflexivity].
  exists 3. split; [exact e_ends|]. split; [vm_compute; reflexivity|]. split.
  { refine (proj2 (proj2 (admitted_by _ 3 te we run_e ltac:(vm_compute; reflexivity) _ ltac:(vm_compute; reflexivity)))).
    intros x N. unfold we. destruct x as [|[|x]]; try reflexivity; exfalso; apply N; vm_compute; auto. }
  split; [exact e_symbols|]. split.
  2:{ intros m c. apply (proj2 (consistent_runs e all (firstn m te) c _ _ e_symbols _)). intros nu n.
      destruct m as [|[|m]]; [apply nothing|destruct c; apply nothing|].
      destruct (later m c) as (Q & Ne & Ts). rewrite Q. destruct (Nat.eqb_spec c 0) as [->|]; [|apply nothing].
      apply walks_hold. right. auto. }
  intros n x Hx. pose proof (run_part e 3 te n x run_e Hx) as (Cx & Sh & D). split; [exact Cx|]. split; [exact Sh|].
  destruct D as [D|[Ni _]]; [left; exact D|right]. split; [exact Ni|].
  destruct (parts n x Hx) as [[-> ->]|[[-> ->]|(_ & _ & Io & _)]]; [| |congruence].
  - change (firstn 0 te) with (@nil part). constructor.
    + reflexivity.
    + exact Logic.I.
    + apply (bound_cert e all [] 0 _ _ e_symbols _ 3). intros nu. unfold found, perform, wrun.
      change (cnt1 [] cl) with (@nil nat). change (rel1 [] cl) with (@nil (rkey * bool)). change (pctx cl) with 0.
      cbn -[lst_eqb scan]. vm_compute. reflexivity.
    + right. apply (bound_cert e all [] 0 _ _ e_symbols _ 3). intros nu. unfold found, perform, wrun.
      change (cnt1 [] cl) with (@nil nat). change (rel1 [] cl) with (@nil (rkey * bool)). change (pctx cl) with 0.
      cbn -[lst_eqb scan]. vm_compute. reflexivity.
    + intros k [].
    + intros key b [].
    + intros g _. apply nothing.
  - change (firstn 1 te) with [cl]. constructor.
    + reflexivity.
    + exact Logic.I.
    + apply (bound_cert e all [cl] 0 _ _ e_symbols _ 3). intros nu. unfold found, perform, wrun.
      change (cnt1 [cl] sx) with (@nil nat). change (rel1 [cl] sx) with [(RT 0, false)]. change (pctx sx) with 0.
      cbn -[lst_eqb scan]. vm_compute. reflexivity.
    + exact Logic.I.
    + intros k [].
    + intros key b [E|[]]. injection E as <- <-. exists [0].
      apply (bound_cert e all [cl] 0 _ _ e_symbols _ 3). intros nu. unfold found, perform, wrun.
      change (cnt1 [cl] sx) with (@nil nat). change (rel0 [cl] sx) with (@nil (rkey * bool)). change (pctx sx) with 0.
      cbn -[lst_eqb scan]. vm_compute. reflexivity.
    + change (cnt1 [cl] sx) with (@nil nat). change (rel1 [cl] sx) with [(RT 0, false)]. change (pctx sx) with 0.
      apply (proj2 (consistent_runs e all [cl] 0 _ _ e_symbols _)). intros nu n. apply walks_hold. right.
      repeat split; auto. discriminate.
Qed.

(* without the assumption the store to x is not certain: the joint access may succeed, and then is not
   done *)
Theorem not_certain_without : ~ cert e all [cl] 0 [] [] (ready e 3 te (mkP 0 (KSt [0] [1]) [] [] [] (opT ty0))) [].
Proof.
  intros H. set (s := mkP 0 (KSt [0] [1]) [] [] [] (opT ty0)) in *.
  assert (Step : forall g x, goes e all [cl] 0 [] [] g x -> ready e 3 te s g x = false ->
            cert e all [cl] 0 [] [] (ready e 3 te s) g -> cert e all [cl] 0 [] [] (ready e 3 te s) (x :: g)).
  { intros g x Gx Qx C. inversion C as [g9 _ Alls]; subst g9. apply Alls; assumption. }
  set (x0 := evaluation e [cl] 0 [] [] [] 0 [0] false).
  assert (G0 : goes e all [cl] 0 [] [] [] x0).
  { exists 0, [0], false. split; [split; [cbn; lia|split; [intros j L; cbn in L; lia|reflexivity]]|].
    split; [reflexivity|]. split; [repeat constructor|]. split; [intros Z; discriminate Z|reflexivity]. }
  pose proof (Step [] x0 G0 ltac:(vm_compute; reflexivity) H) as H1.
  set (x1 := evaluation e [cl] 0 [] [] [x0] 1 [0] true).
  assert (G1 : goes e all [cl] 0 [] [] [x0] x1).
  { exists 1, [0], true. split.
    { split; [cbn; lia|]. split; [intros j L; cbn in L; lia|reflexivity]. }
    split; [vm_compute; reflexivity|]. split; [repeat constructor|]. split; [intros _; vm_compute; reflexivity|reflexivity]. }
  pose proof (Step [x0] x1 G1 ltac:(vm_compute; reflexivity) H1) as H2.
  set (x2 := evaluation e [cl] 0 [] [] [x1; x0] 2 [0] false).
  assert (G2 : goes e all [cl] 0 [] [] [x1; x0] x2).
  { exists 2, [0], false. split.
    { split; [cbn; lia|]. split; [intros j L; cbn in L; lia|reflexivity]. }
    split; [vm_compute; reflexivity|]. split; [repeat constructor|]. split; [intros Z; discriminate Z|reflexivity]. }
  pose proof (Step [x1; x0] x2 G2 ltac:(vm_compute; reflexivity) H2) as H3.
  inversion H3 as [g (y & k & sup & o & (Af & _ & Ns) & _) _]; subst g.
  assert (A : after [x2; x1; x0] = 3) by (vm_compute; reflexivity). rewrite A in Af.
  unfold silent, e, ins, code in Ns. cbn [nth] in Ns. destruct k as [|[|[|k]]]; try lia. discriminate Ns.
Qed.
End Joint.

