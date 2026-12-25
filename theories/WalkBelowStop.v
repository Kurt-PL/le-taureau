(* The walk below the hole is the execution: at every slot whose symbol and outcome are the
   execution's, the walk of any part-prefix takes what the execution took.  (From persist: no
   condition that the slot be complete in the prefix.) *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Values Fenced Persistence RunWalk.
Import ListNotations.

(* what a walk takes at slot k is what it pushes there *)
Lemma takes_of_step : forall {Ini : Init} p c rs ro t cnt rel k,
  (let w := walk p c t cnt rel false (nur rs ro) k in
   executes (ins p c k (rg_ w)) (rg_ w) = true -> ins p c k (rg_ w) <> INop ->
   forall e, outs (walk p c t cnt rel false (nur rs ro) (S k)) = e :: outs w ->
     (is_load (ins p c k (rg_ w)) = true -> esym e = rs k) /\ (is_cas (ins p c k (rg_ w)) = true -> eok e = ro k)) ->
  takes p c rs ro t cnt rel false (nur rs ro) k.
Proof.
  intros Ini p c rs ro t cnt rel k H. cbv zeta in H.
  assert (S9 : walk p c t cnt rel false (nur rs ro) (S k)
               = vstep p c t cnt rel false (nur rs ro) (walk p c t cnt rel false (nur rs ro) k) k) by apply wrun_S_nu.
  rewrite S9 in H. unfold takes. destruct (walk p c t cnt rel false (nur rs ro) k) as [[r u] o].
  unfold vstep, rg_, outs in H. cbn [fst snd] in H. intros X. rewrite X in H. cbn [negb] in H.
  destruct (ins p c k r) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; try exact Logic.I; cbn [snd is_load is_cas] in H.
  - specialize (H eq_refl ltac:(discriminate) _ eq_refl). cbn [esym eok] in H. exact (proj1 H eq_refl).
  - specialize (H eq_refl ltac:(discriminate) _ eq_refl). cbn [esym eok] in H. destruct H as [H1 H2].
    split; [exact (H1 eq_refl)|exact (H2 eq_refl)].
Qed.

Section Below.
Context {Ini : Init}.
Variables (p : prog) (N : nat) (T : trace).
Hypotheses (W : wf p) (R : run p N T) (Fin : finishedb p N T = true).

Theorem below_walk : forall c n cnt rel rs ro K, n <= length T -> K <= N -> from_T T c rel cnt ->
  (forall e, In e (fin p N T c) -> eslot e < K ->
     (is_load (ei e) = true -> rs (eslot e) = esym e) /\ (is_cas (ei e) = true -> ro (eslot e) = eok e)) ->
  (forall k, k < K ->
    takes p c rs ro (firstn n T) cnt rel false (nur rs ro) k /\ run_ok p c rs ro (firstn n T) cnt rel k) /\
  (forall j, rg_ (walk p c (firstn n T) cnt rel false (nur rs ro) K) j = rg_ (St p c T K) j) /\
  (forall k, k <= K -> used_ (walk p c (firstn n T) cnt rel false (nur rs ro) k) = below n (used_ (St p c T k))).
Proof.
  intros c n cnt rel rs ro K Ln LK FT Ag.
  destruct (persist p N T W R Fin c K LK) as (TS & Agr). pose proof (Agr n cnt rel Ln FT) as AK. clear Agr.
  set (t := firstn n T).
  (* the execution's evaluation at a slot below K *)
  assert (Ev : forall k, k < K -> executes (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k)) = true ->
             ins p c k (rg_ (St p c T k)) <> INop ->
             exists e, outs (St p c T (S k)) = e :: outs (St p c T k) /\ eslot e = k /\ In e (fin p N T c)).
  { intros k Lk X Nn. assert (S9 : St p c T (S k) = stp p c T true [] [] (St p c T k) k) by apply St_S.
    assert (Q : exists e, outs (St p c T (S k)) = e :: outs (St p c T k) /\ eslot e = k).
    { rewrite S9. unfold stp, vstep, outs, rg_ in *. destruct (St p c T k) as [[r u] o]. cbn [fst snd] in *.
      rewrite X. cbn [negb]. destruct (ins p c k r); try congruence; cbn [snd]; eexists; split; reflexivity. }
    destruct Q as (e & Eo & Es). exists e. repeat split; auto. apply (in_fin p N T c (S k)); [lia|].
    rewrite Eo. left. reflexivity. }
  (* the walk under the run's valuation is the walk under the execution's *)
  assert (Same : forall k, k <= K ->
             walk p c t cnt rel false (nur rs ro) k = wrun p c t cnt rel false (nuT p N T c) k).
  { induction k as [|k IH]; intros Lk; [reflexivity|]. unfold walk. rewrite !wrun_S_nu.
    change (wrun p c t cnt rel false (nur rs ro) k) with (walk p c t cnt rel false (nur rs ro) k).
    rewrite IH by lia.
    destruct (persist p N T W R Fin c k ltac:(lia)) as (_ & Agr). destruct (Agr n cnt rel Ln FT) as (_ & _ & Ar).
    fold t in Ar. destruct (wrun p c t cnt rel false (nuT p N T c) k) as [[r u] o] eqn:Wk.
    unfold rg_ in Ar. cbn [fst] in Ar.
    assert (Ei : ins p c k r = ins p c k (rg_ (St p c T k)) /\
                 ieval (ins p c k (rg_ (St p c T k))) r = ieval (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k))).
    { destruct (W c k (rg_ (St p c T k)) r) as [E1 E2]; [intros j _; symmetry; apply Ar|]. split; auto. }
    destruct Ei as [Ei Ee].
    unfold vstep. destruct (executes (ins p c k r) r) eqn:X; cbn [negb]; [|reflexivity].
    assert (X0 : executes (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k)) = true).
    { rewrite <- X, Ei. unfold executes, icond. rewrite Ee. reflexivity. }
    destruct (ins p c k r) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; try reflexivity;
      destruct (Ev k ltac:(lia) X0 ltac:(rewrite <- Ei; discriminate)) as (e & Eo & Es & Ie);
      destruct (step_shape p T c k e Eo) as (Sh & _ & _); destruct (Ag e Ie ltac:(lia)) as [A1 A2];
      rewrite (sh_i _ _ _ _ _ _ _ Sh), <- Ei in A1, A2; cbn [is_load is_cas] in A1, A2; rewrite Es in A1, A2.
    - specialize (A1 eq_refl).
      assert (Q : projs (length (dd xs)) (fill (length (dd xs)) (vf (nur rs ro) k)) = projs (length (dd xs)) (fill (length (dd xs)) (vf (nuT p N T c) k))).
      { assert (F9 : find (fun e' => Nat.eqb (eslot e') k) (fin p N T c) = Some e)
          by (rewrite <- Es; apply find_slot; exact Ie).
        unfold nur, nuT. cbn [vf]. rewrite F9, A1. reflexivity. }
      cbn [tyof icells]. rewrite Q. reflexivity.
    - specialize (A1 eq_refl). specialize (A2 eq_refl).
      assert (F9 : find (fun e' => Nat.eqb (eslot e') k) (fin p N T c) = Some e)
        by (rewrite <- Es; apply find_slot; exact Ie).
      assert (Q1 : vf (nur rs ro) k = vf (nuT p N T c) k) by (unfold nur, nuT; cbn [vf]; rewrite F9, A1; reflexivity).
      assert (Q2 : vg (nur rs ro) k = vg (nuT p N T c) k) by (unfold nur, nuT; cbn [vg]; rewrite F9, A2; reflexivity).
      rewrite Q1, Q2. reflexivity. }
  split; [|split].
  2:{ intros j. rewrite (Same K (le_n _)). exact (proj2 (proj2 AK) j). }
  2:{ intros k Lk. rewrite (Same k Lk). destruct (persist p N T W R Fin c k ltac:(lia)) as (_ & Agr9).
      destruct (Agr9 n cnt rel Ln FT) as (_ & Au & _). exact Au. }
  intros k Lk.
  destruct (persist p N T W R Fin c k ltac:(lia)) as (_ & Agr0). destruct (Agr0 n cnt rel Ln FT) as (Ao & _ & Ar). fold t in Ao, Ar.
  destruct (persist p N T W R Fin c (S k) ltac:(lia)) as (_ & Agr1). destruct (Agr1 n cnt rel Ln FT) as (Ao1 & _ & _). fold t in Ao1.
  rewrite <- (Same k ltac:(lia)) in Ao, Ar. rewrite <- (Same (S k) ltac:(lia)) in Ao1.
  (* the walk's state at k, and the instruction there *)
  assert (Ei : ins p c k (rg_ (walk p c t cnt rel false (nur rs ro) k)) = ins p c k (rg_ (St p c T k)) /\
               executes (ins p c k (rg_ (walk p c t cnt rel false (nur rs ro) k))) (rg_ (walk p c t cnt rel false (nur rs ro) k))
               = executes (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k))).
  { destruct (W c k (rg_ (St p c T k)) (rg_ (walk p c t cnt rel false (nur rs ro) k))) as [E1 E2];
      [intros j _; symmetry; apply Ar|]. split; [symmetry; exact E1|]. unfold executes, icond. rewrite <- E1, E2. reflexivity. }
  destruct Ei as [Ei Ex].
  (* what the walk pushes at k is the execution's evaluation, cut *)
  assert (Push : executes (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k)) = true ->
                 ins p c k (rg_ (St p c T k)) <> INop ->
                 exists e, outs (walk p c t cnt rel false (nur rs ro) (S k))
                             = trunc n e :: outs (walk p c t cnt rel false (nur rs ro) k) /\
                           outs (St p c T (S k)) = e :: outs (St p c T k) /\ eslot e = k /\ In e (fin p N T c)).
  { intros X Nn. destruct (Ev k Lk X Nn) as (e & Eo & Es & Ie). exists e. split; [|auto].
    rewrite Ao1, Eo, Ao. reflexivity. }
  split.
  - apply takes_of_step. cbv zeta. rewrite Ex, Ei. intros X Nn e9 O9.
    destruct (Push X Nn) as (e & O1 & Eo & Es & Ie). rewrite O1 in O9. injection O9 as <-.
    destruct (step_shape p T c k e Eo) as (Sh & _ & _). destruct (Ag e Ie ltac:(lia)) as [A1 A2].
    rewrite (sh_i _ _ _ _ _ _ _ Sh), Es in A1, A2. unfold trunc. cbn [esym eok].
    split; intros H; symmetry; auto.
  - unfold run_ok, wT. destruct (walk p c t cnt rel false (nur rs ro) k) as [[r u] o] eqn:Wk.
    unfold rg_, outs in Ei, Ex, Ao, Push. cbn [fst snd] in Ei, Ex, Ao, Push. intros X. rewrite Ex in X. rewrite Ei. unfold rg_ in X, Ev |- *.
    destruct (ins p c k (fst (fst (St p c T k)))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I;
      cbn [is_load]; try solve [repeat split; intros; first [discriminate|exact Logic.I]].
    all: destruct (Push ltac:(unfold rg_; rewrite ?I; exact X) ltac:(unfold rg_; intros Q; try rewrite I in Q; congruence)) as (e & _ & Eo & Es & Ie);
      destruct (step_shape p T c k e Eo) as (Sh & _ & _); destruct (Ag e Ie ltac:(lia)) as [A1 A2];
      rewrite (sh_i _ _ _ _ _ _ _ Sh), Es in A1, A2; unfold rg_ in A1, A2; rewrite I in A1, A2; cbn [is_load is_cas] in A1, A2;
      specialize (A1 eq_refl).
    all: assert (Ld : is_load (ins p c k (rg_ (St p c T k))) = true) by (unfold rg_; rewrite I; reflexivity);
      pose proof (sh_nsym _ _ _ _ _ _ _ Sh Ld) as Len; unfold rg_ in Len; rewrite I in Len.
    all: destruct (final_ev p N T Fin c e Ie) as [Cm Cs].
    all: assert (El : exists l, elp e = Some l)
      by (unfold complete in Cm; rewrite (sh_i _ _ _ _ _ _ _ Sh) in Cm; unfold rg_ in Cm; rewrite I in Cm;
          destruct (elp e); [eauto|cbn in Cm; discriminate]); destruct El as (l & El).
    all: assert (Fx : fill (length (icells (ins p c k (rg_ (St p c T k))))) (enc (rs k)) = enc (rs k))
      by (rewrite A1, <- (sh_i _ _ _ _ _ _ _ Sh); apply (esym_fill p N T c e W R Fin Ie); rewrite (sh_i _ _ _ _ _ _ _ Sh); unfold rg_; rewrite I; cbn [is_load is_cas]; auto).
    all: assert (Sym : projs (length (icells (ins p c k (rg_ (St p c T k))))) (fill (length (icells (ins p c k (rg_ (St p c T k))))) (enc (rs k))) = rs k)
      by (rewrite Fx; unfold rg_; rewrite I, A1, <- Len; destruct (esym e); [reflexivity|]; apply projs_enc; discriminate);
      unfold rg_ in Sym; rewrite I in Sym.
    all: assert (Cnt : memn k cnt = true -> counted_sym o (ins p c k (rg_ (St p c T k))) (rs k) = rs k).
    1, 3: intros Mk; assert (MkT : memn k (ccnt T c) = true) by (apply memn_in; apply (proj1 FT); apply memn_in; exact Mk);
      destruct (TS k Lk) as [Tie _];
      pose proof (counted_core p N T c k n e l ltac:(lia) Ie Es Sh Ld El MkT
                    (counted_fin p N T Fin c k e ltac:(lia) Eo) Tie (fun j Lj => proj2 (TS j ltac:(lia)))) as CC;
      rewrite A1, Ao; exact CC.
    all: unfold rg_ in Cnt; rewrite I in Cnt.
    + repeat split; intros; auto.
    + specialize (A2 eq_refl). repeat split; intros; auto.
      assert (Se : fits_exp (eexp e) (esym e) = true).
      { apply Cs; [|congruence]. rewrite (sh_i _ _ _ _ _ _ _ Sh). unfold rg_. rewrite I. reflexivity. }
      destruct (sh_cas _ _ _ _ _ _ _ Sh _ _ _ _ _ I) as (_ & Ex9 & _). rewrite A1. rewrite Ex9 in Se.
      destruct (W c k (rg_ (St p c T k)) r) as [_ E2]; [intros j _; symmetry; apply Ar|].
      unfold rg_ in E2, Se |- *. rewrite I in E2. unfold ieval in E2. cbn [tyof icells] in E2 |- *.
      injection E2 as _ Een _. rewrite <- Een. exact Se.
Qed.
End Below.
