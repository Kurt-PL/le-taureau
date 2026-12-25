(* The first access or guard() of a context that is not complete at a time tau (its hole), and why no
   guard() of a run stands complete between it and an access that is ready.  A guard() at or after the
   hole has, among its evaluations, one that such an access is tied to and that no evaluation of the
   execution from the hole on holds a part for before tau: of an access before it that is not
   complete, the evaluation for the pair that both accesses are of; of a guard() whose time has not
   come, one of the side - loads or stores - on which neither evaluation has happened. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton ConflictOrder ReplayOrder.
Import ListNotations.

(* between two accesses, one evaluation of a guard() is tied to both *)
Lemma piece_pair : forall a b, isacc a = true -> isacc b = true ->
  exists q, q < 4 /\ tiedb a (IFn (four q)) = true /\ tiedb (IFn (four q)) b = true.
Proof.
  assert (L1 : forall a, is_load a = true -> tiedb a (IFn (four 0)) = true /\ tiedb a (IFn (four 2)) = true).
  { intros a H. split; apply tied_b; unfold tied; do 3 right; left; destruct a; try discriminate H; split; cbn; auto. }
  assert (L2 : forall a, is_store a = true -> tiedb a (IFn (four 1)) = true /\ tiedb a (IFn (four 3)) = true).
  { intros a H. split; apply tied_b; unfold tied; do 4 right; left; destruct a; try discriminate H; split; cbn; auto. }
  assert (R1 : forall b, is_load b = true -> tiedb (IFn (four 0)) b = true /\ tiedb (IFn (four 3)) b = true).
  { intros a H. split; apply tied_b; unfold tied; do 5 right; left; destruct a; try discriminate H; split; cbn; auto. }
  assert (R2 : forall b, is_store b = true -> tiedb (IFn (four 1)) b = true /\ tiedb (IFn (four 2)) b = true).
  { intros a H. split; apply tied_b; unfold tied; do 6 right; left; destruct a; try discriminate H; split; cbn; auto. }
  intros a b Aa Ab.
  assert (Ka : is_load a = true \/ is_store a = true) by (destruct a; try discriminate Aa; auto).
  assert (Kb : is_load b = true \/ is_store b = true) by (destruct b; try discriminate Ab; auto).
  destruct Ka as [Ka|Ka], Kb as [Kb|Kb].
  - exists 0. split; [lia|]. split; [apply L1; exact Ka|apply R1; exact Kb].
  - exists 2. split; [lia|]. split; [apply L1; exact Ka|apply R2; exact Kb].
  - exists 3. split; [lia|]. split; [apply L2; exact Ka|apply R1; exact Kb].
  - exists 1. split; [lia|]. split; [apply L2; exact Ka|apply R2; exact Kb].
Qed.
Lemma piece_side : forall b (t : nat -> nat) tau, isacc b = true ->
  tau <= Nat.max (Nat.min (t 0) (t 2)) (Nat.min (t 1) (t 3)) ->
  exists q, q < 4 /\ tiedb (IFn (four q)) b = true /\ tau <= t q.
Proof.
  intros b t tau Ab H.
  assert (Kb : is_load b = true \/ is_store b = true) by (destruct b; try discriminate Ab; auto).
  assert (R1 : is_load b = true -> tiedb (IFn (four 0)) b = true /\ tiedb (IFn (four 3)) b = true).
  { intros K. split; apply tied_b; unfold tied; do 5 right; left; destruct b; try discriminate K; split; cbn; auto. }
  assert (R2 : is_store b = true -> tiedb (IFn (four 1)) b = true /\ tiedb (IFn (four 2)) b = true).
  { intros K. split; apply tied_b; unfold tied; do 6 right; left; destruct b; try discriminate K; split; cbn; auto. }
  destruct (le_lt_dec tau (Nat.min (t 0) (t 2))) as [S1|S1]; destruct Kb as [K|K].
  - exists 0. split; [lia|]. split; [apply R1; exact K|lia].
  - exists 2. split; [lia|]. split; [apply R2; exact K|lia].
  - exists 3. split; [lia|]. split; [apply R1; exact K|lia].
  - exists 1. split; [lia|]. split; [apply R2; exact K|lia].
Qed.

Section WithInit.
Context {Ini : Init}.
Section Main.
Variables (p : prog) (N : nat) (T : trace) (wo : cell -> list wid).
Hypotheses (W : wf p) (Ad : admissible p N T wo).
Variables (tau c : nat).
Let R : run p N T := proj1 Ad.
Let Fin : finishedb p N T = true := proj1 (proj2 Ad).
Notation comp := (complete_at p N T tau c).

(* where every part of every evaluation before slot K is before tau, all of them are complete *)
Lemma complete_of_all : forall K n, (forall e, In e (fin p N T c) -> eslot e < K -> forall z, In z (parts_of e) -> z < n) -> n <= tau ->
  forall e, In e (fin p N T c) -> eslot e < K -> comp e.
Proof.
  intros K n H Ln e Ie Le. destruct (isacc (ei e)) eqn:Ac.
  - apply (complete_of_parts p N T wo Ad tau c e n Ie Ac); [|exact Ln]. intros z [Pz _]. exact (H e Ie Le z Pz).
  - assert (G : forall t, gtm p N T c (eslot e) = Some t -> t < tau).
    { intros t G. destruct (gd_owner p N T W Fin c e t (conj Ie G)) as (h & f & Ih & _ & Sh & _ & Lh).
      pose proof (H h Ih ltac:(lia) t (sp_in h t Sh)). lia. }
    unfold complete_at. destruct (ei e); try discriminate Ac; exact G.
Qed.
(* the first that is not complete, up to a slot *)
Lemma hole_or : forall i, (forall e, In e (fin p N T c) -> eslot e <= i -> comp e) \/
  exists eh, In eh (fin p N T c) /\ eslot eh <= i /\ ~ comp eh /\ forall e, In e (fin p N T c) -> eslot e < eslot eh -> comp e.
Proof.
  assert (One : forall i, (forall e, In e (fin p N T c) -> eslot e < i -> comp e) ->
            (forall e, In e (fin p N T c) -> eslot e <= i -> comp e) \/
            exists eh, In eh (fin p N T c) /\ eslot eh <= i /\ ~ comp eh /\ forall e, In e (fin p N T c) -> eslot e < eslot eh -> comp e).
  { intros i H. destruct (find (fun e => Nat.eqb (eslot e) i) (fin p N T c)) as [eh|] eqn:F.
    - apply find_some in F. destruct F as [Ih Eh]. apply Nat.eqb_eq in Eh.
      destruct (completeb p N T tau c eh) eqn:Cb.
      + left. intros e Ie Le. destruct (Nat.eq_dec (eslot e) i) as [Q|Q]; [|apply H; [exact Ie|lia]].
        assert (e = eh) by (apply (outs_one p c T N); auto; congruence). subst e. apply completeb_spec. exact Cb.
      + right. exists eh. split; [exact Ih|]. split; [lia|]. split.
        * intros C. apply completeb_spec in C. congruence.
        * intros e Ie Le. apply H; [exact Ie|lia].
    - left. intros e Ie Le. destruct (Nat.eq_dec (eslot e) i) as [Q|Q]; [|apply H; [exact Ie|lia]].
      pose proof (find_none _ _ F e Ie) as Q2. cbn in Q2. rewrite Q, Nat.eqb_refl in Q2. discriminate. }
  induction i as [|i IH].
  - apply One. intros e _ L. lia.
  - destruct IH as [H|(eh & A & B & D)].
    + apply One. intros e Ie L. apply H; [exact Ie|lia].
    + right. exists eh. split; [exact A|]. split; [lia|exact D].
Qed.

(* a fence of the execution after an access that is not complete, and tied to it, has no part before tau *)
Lemma none_after : forall eh ge gt, In eh (fin p N T c) -> isacc (ei eh) = true -> ~ comp eh ->
  In ge (fin p N T c) -> eslot eh < eslot ge -> tiedb (ei eh) (ei ge) = true -> esp ge = Some gt -> gt < tau -> False.
Proof.
  intros eh ge gt Ih Ac Nc Ig L Ti Sg Lt. apply Nc.
  pose proof (tied_order p N T W R Fin c ge eh gt Ig Ih L Ti (sp_in ge gt Sg)) as H.
  apply (complete_of_parts p N T wo Ad tau c eh gt Ih Ac); [|lia]. intros n En.
  exact (happened_eff p N T c eh gt n Ih Ac H En).
Qed.

(* r: registers under which the slots up to the hole hold what they hold in the execution *)
Theorem barrier : forall eh r i b, In eh (fin p N T c) -> ~ comp eh ->
  (forall j, j <= eslot eh -> ins p c j r = ins p c j (rf p N T c)) ->
  eslot eh <= i -> isw p c r i = true -> isacc b = true ->
  exists s f h0, h0 <= s /\ s <= i /\ h0 <= eslot eh /\ ins p c s r = IFn f /\ tiedb (IFn f) b = true /\
    forall ge gt, In ge (fin p N T c) -> h0 <= eslot ge -> ei ge = IFn f -> esp ge = Some gt -> gt < tau -> False.
Proof.
  intros eh r i b Ih Nc Same Li Iw Ab.
  destruct (ev_ins p N T W c eh Ih) as (Eh & _ & _).
  assert (Hr : ins p c (eslot eh) r = ei eh) by (rewrite Same by lia; symmetry; exact Eh).
  assert (Ne : forall ge f, In ge (fin p N T c) -> ei ge = IFn f -> ei eh <> IFn f -> eslot eh <= eslot ge -> eslot eh < eslot ge).
  { intros ge f Ig Eg Nf L. destruct (Nat.eq_dec (eslot eh) (eslot ge)) as [Q|Q]; [|lia].
    assert (eh = ge) by (apply (outs_one p c T N); auto). subst ge. contradiction. }
  assert (Tie : forall a f f' ta ge gt, In a (fin p N T c) -> ei a = IFn f' -> esp a = Some ta -> In ge (fin p N T c) -> ei ge = IFn f ->
            esp ge = Some gt -> eslot a < eslot ge -> tiedb (IFn f') (IFn f) = true -> ta < gt).
  { intros a f f' ta ge gt Ia Ea Sa Ig Eg Sg L Ti. apply (fence_happened gt f' a ta Ea Sa).
    apply (tied_order p N T W R Fin c ge a gt Ig Ia L); [rewrite Ea, Eg; exact Ti|apply sp_in; exact Sg]. }
  assert (GopR : forall f', tiedb (IFn f') (IFn FFull) = true) by (intros f'; apply tiedb_gop_r; reflexivity).
  assert (GopL : forall x, tiedb (IFn FFull) x = true) by (intros x; apply tiedb_gop_l; reflexivity).
  destruct (isacc (ei eh)) eqn:Ac.
  - (* an access *)
    destruct (isw_cases p c r i Iw) as [[H _]|(L3 & _ & H0 & H1 & H2 & H3)].
    + exists i, FFull, (eslot eh). split; [exact Li|]. split; [lia|]. split; [lia|]. split; [exact H|]. split; [apply GopL|].
      intros ge gt Ig Lg Eg Sg Lt. apply (none_after eh ge gt Ih Ac Nc Ig); auto.
      * apply (Ne ge FFull Ig Eg); [intros Q; rewrite Q in Ac; discriminate|exact Lg].
      * rewrite Eg. apply tiedb_gop_r. reflexivity.
    + assert (Out : eslot eh < i - 3).
      { destruct (le_lt_dec (i - 3) (eslot eh)) as [G|]; [|assumption]. exfalso.
        destruct (wall_fn p c r i (eslot eh) Iw) as (f & F).
        - split; [|exact Li]. unfold wst. rewrite H3. cbn [four]. exact G.
        - rewrite Hr in F. rewrite F in Ac. discriminate. }
      destruct (piece_pair (ei eh) b Ac Ab) as (q & Lq & T1 & T2).
      exists (i - 3 + q), (four q), (eslot eh). split; [lia|]. split; [lia|]. split; [lia|]. split.
      { destruct q as [|[|[|[|q]]]]; [| | | |lia].
        - rewrite Nat.add_0_r. exact H0.
        - replace (i - 3 + 1) with (i - 2) by lia. exact H1.
        - replace (i - 3 + 2) with (i - 1) by lia. exact H2.
        - replace (i - 3 + 3) with i by lia. exact H3. }
      split; [exact T2|]. intros ge gt Ig Lg Eg Sg Lt. apply (none_after eh ge gt Ih Ac Nc Ig); auto.
      * apply (Ne ge (four q) Ig Eg); [intros Q; rewrite Q in Ac; discriminate|exact Lg].
      * rewrite Eg. exact T1.
  - (* a guard() *)
    assert (Tm : exists t, gtm p N T c (eslot eh) = Some t /\ tau <= t).
    { destruct (gtm p N T c (eslot eh)) as [t|] eqn:G.
      - exists t. split; [reflexivity|]. destruct (le_lt_dec tau t) as [|Q]; [assumption|]. exfalso. apply Nc.
        apply (complete_gd p N T wo W Ad tau c eh t (conj Ih G)). exact Q.
      - exfalso. apply Nc. unfold complete_at. rewrite G. destruct (ei eh); try discriminate Ac; intros t Q; discriminate. }
    destruct Tm as (t & Tm & Lt). destruct (gd_cases p N T W Fin c eh t (conj Ih Tm)) as [(_ & Ee & Se)|G].
    + (* in one evaluation *)
      destruct (isw_cases p c r i Iw) as [[H _]|(L3 & _ & H0 & H1 & H2 & H3)].
      * exists i, FFull, (eslot eh). split; [exact Li|]. split; [lia|]. split; [lia|]. split; [exact H|]. split; [apply GopL|].
        intros ge gt Ig Lg Eg Sg Lg9. destruct (Nat.eq_dec (eslot eh) (eslot ge)) as [Q|Q].
        -- assert (eh = ge) by (apply (outs_one p c T N); auto). subst ge. assert (gt = t) by congruence. lia.
        -- pose proof (Tie eh FFull FFull t ge gt Ih Ee Se Ig Eg Sg ltac:(lia) (GopL _)). lia.
      * assert (Out : eslot eh < i - 3).
        { destruct (le_lt_dec (i - 3) (eslot eh)) as [G|]; [|assumption]. exfalso. rewrite Ee in Hr.
          assert (Cs : eslot eh = i - 3 \/ eslot eh = i - 2 \/ eslot eh = i - 1 \/ eslot eh = i) by lia.
          destruct Cs as [Q|[Q|[Q|Q]]]; rewrite Q in Hr; [rewrite H0 in Hr|rewrite H1 in Hr|rewrite H2 in Hr|rewrite H3 in Hr]; discriminate. }
        destruct (piece_pair b b Ab Ab) as (q & Lq & _ & T2).
        exists (i - 3 + q), (four q), (eslot eh). split; [lia|]. split; [lia|]. split; [lia|]. split.
        { destruct q as [|[|[|[|q]]]]; [| | | |lia].
          - rewrite Nat.add_0_r. exact H0.
          - replace (i - 3 + 1) with (i - 2) by lia. exact H1.
          - replace (i - 3 + 2) with (i - 1) by lia. exact H2.
          - replace (i - 3 + 3) with i by lia. exact H3. }
        split; [exact T2|]. intros ge gt Ig Lg Eg Sg Lg9.
        assert (eslot eh < eslot ge).
        { apply (Ne ge (four q) Ig Eg); [rewrite Ee; destruct q as [|[|[|q]]]; discriminate|exact Lg]. }
        pose proof (Tie eh (four q) FFull t ge gt Ih Ee Se Ig Eg Sg H (GopL _)). lia.
    + (* in four *)
      destruct G as (g0 & g1 & g2 & t0 & t1 & t2 & t3 & I0 & I1 & I2 & I3 & M3 & S0 & S1 & S2 & E0 & E1 & E2 & E3 & P0 & P1 & P2 & P3 & Et).
      destruct (isw_cases p c r i Iw) as [[H _]|(L3 & _ & H0 & H1 & H2 & H3)].
      * exists i, FFull, (eslot eh). split; [exact Li|]. split; [lia|]. split; [lia|]. split; [exact H|]. split; [apply GopL|].
        intros ge gt Ig Lg Eg Sg Lg9.
        assert (L9 : eslot eh < eslot ge) by (apply (Ne ge FFull Ig Eg); [rewrite E3; discriminate|exact Lg]).
        pose proof (Tie g0 FFull _ t0 ge gt I0 E0 P0 Ig Eg Sg ltac:(lia) (GopR _)).
        pose proof (Tie g1 FFull _ t1 ge gt I1 E1 P1 Ig Eg Sg ltac:(lia) (GopR _)). lia.
      * set (tm := fun q => match q with 0 => t0 | 1 => t1 | 2 => t2 | _ => t3 end).
        destruct (piece_side b tm tau Ab) as (q & Lq & T2 & Lt9); [cbn; lia|].
        exists (i - 3 + q), (four q), (eslot eh - 3 + q). split; [lia|]. split; [lia|]. split; [lia|]. split.
        { destruct q as [|[|[|[|q]]]]; [| | | |lia].
          - rewrite Nat.add_0_r. exact H0.
          - replace (i - 3 + 1) with (i - 2) by lia. exact H1.
          - replace (i - 3 + 2) with (i - 1) by lia. exact H2.
          - replace (i - 3 + 3) with i by lia. exact H3. }
        split; [exact T2|]. intros ge gt Ig Lg Eg Sg Lg9.
        assert (Pc : exists gq, In gq (fin p N T c) /\ eslot gq = eslot eh - 3 + q /\ ei gq = IFn (four q) /\ esp gq = Some (tm q)).
        { destruct q as [|[|[|[|q]]]]; [exists g0|exists g1|exists g2|exists eh|lia]; repeat split; auto; lia. }
        destruct Pc as (gq & Iq & Sq & Eq & Pq).
        destruct (Nat.eq_dec (eslot gq) (eslot ge)) as [Q|Q].
        -- assert (gq = ge) by (apply (outs_one p c T N); auto). subst ge. assert (gt = tm q) by congruence. lia.
        -- assert (Ts : tiedb (IFn (four q)) (IFn (four q)) = true) by (destruct q as [|[|[|q]]]; reflexivity).
           pose proof (Tie gq (four q) (four q) (tm q) ge gt Iq Eq Pq Ig Eg Sg ltac:(lia) Ts). lia.
Qed.
End Main.
End WithInit.
