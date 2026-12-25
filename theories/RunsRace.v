(* The theorem from one hypothesis about the runs above the points where the contexts stop.

   With u, v the conflicting pair and a the one whose part is the newest: where a is below its
   context's stopping point and every violating partner of a is between guards, both accesses are in
   the replayed list (ReplayOrderExtended.v adds a to it) and no run is needed; otherwise there is a
   partner b, one of a and b is not between guards in any completion, and the contexts of those that
   are not in the list are run. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.

(* ---------- steps of the interleaving machine ---------- *)
Inductive steps (p : prog) : sst -> list sev -> sst -> Prop :=
| st0 : forall s, steps p s [] s
| stS : forall s l s1 e s2, steps p s l s1 -> sstep p s1 e s2 -> steps p s (l ++ [e]) s2.
Lemma reach_steps : forall p l s ext s', reach p l s -> steps p s ext s' -> reach p (l ++ ext) s'.
Proof.
  intros p l s ext s' Rl H. induction H as [s|s ext s1 e s2 H IH S_]; [rewrite app_nil_r; exact Rl|].
  rewrite app_assoc. exact (sriS p init _ _ _ _ (IH Rl) S_).
Qed.
Lemma steps_app : forall p s l1 s1 l2 s2, steps p s l1 s1 -> steps p s1 l2 s2 -> steps p s (l1 ++ l2) s2.
Proof.
  intros p s l1 s1 l2 s2 H1 H2. induction H2 as [s0|s0 l s3 e s4 H2 IH S_]; [rewrite app_nil_r; exact H1|].
  rewrite app_assoc. exact (stS p _ _ _ _ _ (IH H1) S_).
Qed.
(* a step is one slot of one context *)
Lemma step_shape_ : forall p s e s', sstep p s e s' ->
  sk e = sp s (sx e) /\ (forall c, sp s' c = if Nat.eqb c (sx e) then S (sp s (sx e)) else sp s c) /\
  (forall c j, (c <> sx e \/ j <> sp s (sx e)) -> sr s' c j = sr s c j).
Proof.
  intros p s e s' H.
  assert (U : forall (f : nat -> nat) c0 v c, upd f c0 v c = if Nat.eqb c c0 then v else f c) by reflexivity.
  assert (K : forall c0 v c j, (c <> c0 \/ j <> sp s c0) -> upd (sr s) c0 (upd (sr s c0) (sp s c0) v) c j = sr s c j).
  { intros c0 v c j H0. unfold upd. destruct (Nat.eqb_spec c c0) as [->|]; [|reflexivity].
    destruct (Nat.eqb_spec j (sp s c0)) as [->|]; [destruct H0; congruence|reflexivity]. }
  destruct H; cbn [sx sk sp sr]; (split; [reflexivity|]; split; [intros; apply U|]); intros c9 j9 Q; try reflexivity; apply K; exact Q.
Qed.
Lemma steps_mono : forall p s ext s', steps p s ext s' ->
  forall c, sp s c <= sp s' c /\ forall j, j < sp s c -> sr s' c j = sr s c j.
Proof.
  intros p s ext s' H. induction H as [s|s ext s1 e s2 H IH S_]; intros c; [auto|].
  destruct (IH c) as [A B]. destruct (step_shape_ p s1 e s2 S_) as (_ & Ps & Rs). rewrite Ps. split.
  - destruct (Nat.eqb_spec c (sx e)) as [->|]; lia.
  - intros j L. rewrite Rs; [apply B; exact L|]. destruct (Nat.eq_dec c (sx e)) as [<-|]; [right; lia|left; auto].
Qed.
(* only an executing load or joint access leaves something in its register *)
Definition writes_reg (p : prog) (c : nat) (r : regs) (j : nat) : bool :=
  executes (ins p c j r) r && is_load (ins p c j r).
Lemma reg_zero : forall p, wf p -> forall l s, reach p l s -> forall c j,
  (sp s c <= j -> sr s c j = 0) /\ (writes_reg p c (sr s c) j = false -> sr s c j = 0).
Proof.
  intros p W l s H. induction H as [|l s e s' H IH S_]; intros c j; [split; reflexivity|].
  destruct (step_shape_ p s e s' S_) as (Ek & Ps & Rs). split.
  - intros L. rewrite Ps in L. destruct (Nat.eqb_spec c (sx e)) as [->|Ne].
    + assert (j <> sp s (sx e)) by lia. rewrite Rs by (right; exact H0). apply (proj1 (IH (sx e) j)). lia.
    + rewrite Rs by (left; exact Ne). apply (proj1 (IH c j)). exact L.
  - intros Wr.
    assert (Same : forall i, i < j -> sr s c i = sr s' c i -> True) by auto.
    destruct (Nat.eq_dec c (sx e)) as [Ec|Ne].
    2:{ rewrite Rs by (left; exact Ne). apply (proj2 (IH c j)). unfold writes_reg in *.
        assert (Eq : forall i, sr s c i = sr s' c i) by (intros i; symmetry; apply Rs; left; exact Ne).
        destruct (W c j (sr s c) (sr s' c) (fun i _ => Eq i)) as [E1 E2]. unfold executes, icond in *.
        rewrite E2, E1. exact Wr. }
    destruct (Nat.eq_dec j (sp s c)) as [Ej|Nj].
    + (* the slot just performed *)
      assert (Z : sr s c j = 0) by (apply (proj1 (IH c j)); lia).
      assert (Eq : forall i, i < j -> sr s' c i = sr s c i) by (intros i L; apply Rs; right; rewrite <- Ec; lia).
      destruct (W c j (sr s' c) (sr s c) Eq) as [E1 E2].
      assert (Wr9 : writes_reg p c (sr s c) j = false -> True) by auto. clear Wr9.
      assert (Wr2 : executes (ins p c j (sr s c)) (sr s c) && is_load (ins p c j (sr s c)) = false).
      { unfold writes_reg, executes, icond in Wr. unfold executes, icond. rewrite E1 in Wr. rewrite E1 in E2.
        rewrite E2 in Wr. exact Wr. }
      clear Wr. rename Wr2 into Wr.
      subst c j. inversion S_; subst; cbn [sx sk sr sp] in *; try exact Z;
        match goal with H : ins p _ _ _ = ILd _ _ _ |- _ => rewrite H in Wr
                      | H : ins p _ _ _ = ICas _ _ _ _ _ |- _ => rewrite H in Wr end;
        unfold executes, icond in Wr; cbn [isacc ieval fst] in Wr; rewrite andb_true_r in Wr; congruence.
    + rewrite Rs by (right; rewrite <- Ec; exact Nj).
      destruct (lt_dec j (sp s c)) as [L|G]; [|apply (proj1 (IH c j)); lia].
      apply (proj2 (IH c j)). unfold writes_reg in *.
      assert (Eq : forall i, i < j -> sr s c i = sr s' c i) by (intros i Li; symmetry; apply Rs; right; rewrite <- Ec; lia).
      destruct (W c j (sr s c) (sr s' c) Eq) as [E1 E2]. unfold executes, icond in *. rewrite E2, E1.
      replace (sr s' c j) with (sr s c j) in * by (symmetry; apply Rs; right; rewrite <- Ec; exact Nj). exact Wr.
Qed.
(* every state can be completed *)
Lemma can_step : forall p s c, exists e s', sstep p s e s' /\ sx e = c.
Proof.
  intros p s c. destruct (ins p c (sp s c) (sr s c)) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I.
  - destruct (cnd (sr s c)) eqn:C.
    + eexists _, _. split; [exact (ss_ld p s c md xs cnd I C)|reflexivity].
    + eexists _, _. split; [apply (ss_skip p s c _ I); [reflexivity|exact C]|reflexivity].
  - destruct (cnd (sr s c)) eqn:C.
    + eexists _, _. split; [exact (ss_st p s c md xs cnd v I C)|reflexivity].
    + eexists _, _. split; [apply (ss_skip p s c _ I); [reflexivity|exact C]|reflexivity].
  - destruct (cnd (sr s c)) eqn:C.
    + eexists _, _. split; [exact (ss_cas p s c md xs cnd en nw false I C)|reflexivity].
    + eexists _, _. split; [apply (ss_skip p s c _ I); [reflexivity|exact C]|reflexivity].
  - eexists _, _. split; [exact (ss_fn p s c f I)|reflexivity].
  - eexists _, _. split; [exact (ss_nop p s c I)|reflexivity].
Qed.
Lemma run_ctx : forall p c n s, exists ext s', steps p s ext s' /\ sp s' c = sp s c + n /\ (forall d, d <> c -> sp s' d = sp s d).
Proof.
  intros p c n. induction n as [|n IH]; intros s.
  - exists [], s. split; [constructor|]. split; [lia|auto].
  - destruct (IH s) as (ext & s1 & S1 & P1_ & O1). destruct (can_step p s1 c) as (e & s2 & S2 & Ec).
    destruct (step_shape_ p s1 e s2 S2) as (_ & Ps & _). exists (ext ++ [e]), s2. split; [exact (stS p _ _ _ _ _ S1 S2)|].
    split; [rewrite Ps, Ec, Nat.eqb_refl; lia|]. intros d Ne. rewrite Ps, Ec. destruct (Nat.eqb_spec d c); [contradiction|auto].
Qed.
Lemma complete_all : forall p N s, (forall c, sp s c <= N) ->
  exists ext s', steps p s ext s' /\ forall c, c < length p -> sp s' c = N.
Proof.
  intros p N s Le.
  assert (G : forall n, exists ext s', steps p s ext s' /\ (forall c, c < n -> sp s' c = N) /\ (forall c, sp s' c <= N)).
  { induction n as [|n IH].
    - exists [], s. split; [constructor|]. split; [intros c L; lia|exact Le].
    - destruct IH as (ext & s1 & S1 & D & L1). destruct (run_ctx p n (N - sp s1 n) s1) as (e2 & s2 & S2 & Pn & O).
      exists (ext ++ e2), s2. split; [exact (steps_app p _ _ _ _ _ S1 S2)|]. pose proof (L1 n). split.
      + intros c L. destruct (Nat.eq_dec c n) as [->|Ne]; [lia|]. rewrite O by exact Ne. apply D. lia.
      + intros c. destruct (Nat.eq_dec c n) as [->|Ne]; [lia|]. rewrite O by exact Ne. apply L1. }
  destruct (G (length p)) as (ext & s' & S1 & D & _). eauto.
Qed.

Section Main.
Variables (p : prog) (N : nat) (T : trace) (wo : cell -> list wid).
Hypotheses (W : wf p) (CF : cellful p) (Bd : bounded p N) (Ad : admissible p N T wo).
Let A := accs p N T.
Let R : run p N T := proj1 Ad.
Let Fin : finishedb p N T = true := proj1 (proj2 Ad).
Let Ord : ordered (tcells A) A wo := proj2 (proj2 Ad).
Let Wfa : awf (tcells A) A := accs_awf p N T R Fin.
Notation rf_ := (rf p N T).

(* ---------- conflict order against "ordered by guards" ---------- *)
(* a conflict into an access with a real write is in the common order *)
Lemma cf_com_real : forall u v tu tv, cf p N T wo u v tu tv -> rwrites p N T (aid v) -> comp_ p N T wo (aid u) (aid v).
Proof.
  intros u v tu tv (Iu & Iv & Nc & x & pu & pv & wu & wv & Hu & Hv & Lp & Or) (v' & y & s & Iv' & Ev & Jy & Rs).
  assert (v' = v) by (apply (same_aid _ _ Wfa); auto). subst v'.
  assert (Ne : u <> v) by (intros ->; congruence).
  destruct (item_on p N T wo Ad x v _ _ _ Iv Hv) as [Ix _].
  (* v writes x *)
  assert (Js : In (x, s) (awrites v)).
  { inversion Hv as [Rd|s0 J0 R0]; subst.
    - destruct (Nat.eq_dec (aid v) s) as [Q|Q].
      + exfalso. destruct (acc_of p N T v Iv) as (e & (_ & Ie) & Ma). destruct (fields T _ _ _ Ma) as (_ & F & _ & _ & Ra & Wa & _).
        rewrite Wa in Jy. destruct (esp e) as [s9|] eqn:Es; [|destruct Jy].
        assert (s9 = s) by (apply in_map_iff in Jy; destruct Jy as (z & E & _); congruence). subst s9.
        red in Rd. rewrite Ra in Rd. destruct (elp e) as [l|] eqn:El; [|destruct Rd].
        pose proof (load_before_store p N T wo W Ad (actx v) e l s Ie El Es). unfold first_part in F. rewrite El in F.
        assert (l = aid v) by congruence. lia.
      + pose proof (aid_le_write p N T wo W Ad v y s Iv Jy).
        destruct (cells_reads p N T wo Ad v y s Iv Jy ltac:(lia)) as (_ & Cr & _). exact (Cr x Rd).
    - assert (tv = s); [|subst; exact J0].
      destruct (acc_of p N T v Iv) as (e & _ & Ma). destruct (fields T _ _ _ Ma) as (_ & _ & _ & _ & _ & Wa & _).
      rewrite Wa in J0, Jy. destruct (esp e) as [s9|]; [|destruct Jy]. apply in_map_iff in J0, Jy.
      destruct J0 as (y1 & E1 & _), Jy as (y2 & E2 & _). congruence. }
  assert (Wit : exists qa qu tq, item T wo v x qa tq true /\ item T wo u x qu tu wu /\ qu < qa).
  { exists (wplace T wo x s). inversion Hv as [Rd|s0 J0 R0]; subst.
    - exists pu, s. split; [apply it_w; auto|]. split; [exact Hu|].
      pose proof (atomic_next p N T wo Ad x Ix v s Iv Rd Js) as Nx.
      destruct (orig_spec p N T wo W Ad x Ix v Iv Rd) as [_ Sp].
      assert (rplace T wo x (obsat (areads v) x) < wplace T wo x s); [|lia].
      unfold rplace. destruct (obsat (areads v) x) as [w0|] eqn:Ob.
      2:{ change (orig T None x) with (@None wid). unfold wplace. lia. }
      destruct Sp as [Iw0 [_ Sh]]. destruct (orig T (Some w0) x) as [s1|]; [|unfold wplace; lia].
      destruct Sh as (I1 & R1 & Le & _). destruct (next_index p N T wo Ad x Ix w0 s Iw0 Nx) as [_ Id].
      assert (Is : In s (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
      assert (index s1 (filter (real T) (wo x)) < index s (filter (real T) (wo x))).
      { apply index_filter_mono; auto; [exact (O_nodup p N T wo Ad x Ix)|lia]. }
      unfold wplace. lia.
    - exists pu, tv. assert (tv = s) by (exact (wf_one _ _ Wfa v x tv s Iv J0 Js)). subst tv.
      split; [apply it_w; auto|]. split; auto. }
  destruct Wit as (qa & qu & tq & Ha_ & Hu_ & Lq).
  apply (path p N T wo W Ad x Ix (erel (com p N T wo))) with (pa := qa) (pb := qu) (ta := tq) (tb := tu) (wa := true) (wb := wu);
    auto; try (apply orb_true_r).
  - intros i j H. unfold erel, com, comedges. apply in_or_app. left. apply in_flat_map. exists x. split; auto.
    apply in_or_app. left. exact H.
  - intros a0 n c I0 R0 Nx Wn Nv. unfold erel, com, comedges. apply in_or_app. left. apply in_flat_map. exists x.
    split; auto. apply in_or_app. right. apply in_flat_map. exists a0. split; [apply (on_cell p N T); auto|]. unfold fr.
    replace (memn x (map fst (areads a0))) with true by (symmetry; apply memn_in; exact R0). cbn [negb].
    rewrite Nx, Wn. destruct (Nat.eqb_spec c (aid a0)); [contradiction|left; reflexivity].
  - intros w0 c Rv Ob Wc Ncv. pose proof (atomic_next p N T wo Ad x Ix v s Iv Rv Js) as Nx. rewrite Ob in Nx.
    assert (Iw0 : In w0 (wo x)).
    { pose proof Ord as (_ & P & _). apply (proj2 (proj2 (P x Ix) w0)). exact (wf_obs _ _ Wfa v x w0 Iv Rv Ob). }
    destruct (next_index p N T wo Ad x Ix w0 s Iw0 Nx) as [Is Id].
    left. apply (writes_before p N T wo Ad x Ix (erel (com p N T wo))) with (w := w0) (w' := s); auto.
    + intros i j H. unfold erel, com, comedges. apply in_or_app. left. apply in_flat_map. exists x. split; auto.
      apply in_or_app. left. exact H.
    + lia.
    + exact (writer_uniq _ _ Wfa x s v Iv Js).
Qed.
Lemma cf_not_hb : forall u v tu tv, cf p N T wo u v tu tv -> hb_ p N T v u -> False.
Proof.
  intros u v tu tv C H. pose proof C as (Iu & Iv & _). pose proof Ord as (_ & _ & _ & _ & Ac).
  destruct (rwrites_dec p N T v Iv) as [Rw|No].
  - apply (Ac (aid u)). refine (t_trans _ _ _ _ _ (cf_com_real u v tu tv C Rw) (t_step _ _ _ _ _)).
    destruct Rw as (v' & y & s & Iv' & Ev & Jy & Rs). assert (v' = v) by (apply (same_aid _ _ Wfa); auto). subst v'.
    exact (hb_real p N T wo W CF Ad v u y s H Jy Rs).
  - exact (Ac (aid u) (cf_through p N T wo W Ad u v u tu tv C No H)).
Qed.

(* ---------- between guards in a completion ---------- *)
Lemma between_agree : forall l s c k, reach p l s -> (forall j, j <= k -> sr s c j = rf_ c j) ->
  (between_walls p c (sr s c) k <-> between_walls p c (rf_ c) k).
Proof.
  intros l s c k Rs Ag.
  assert (Zr : forall j, writes_reg p c (rf_ c) j = false -> rf_ c j = 0).
  { intros j Q. destruct (lt_dec j N) as [L|L].
    - apply (rf_zero p N T W); auto. unfold writes_reg in Q. apply andb_false_iff in Q. exact Q.
    - unfold rf. apply rg_above. lia. }
  (* the registers agree up to and including the first evaluation after k *)
  assert (Upto : forall m, k < m -> (forall j, k < j < m -> ~ evaluated p c (rf_ c) j) \/
                 (forall j, k < j < m -> ~ evaluated p c (sr s c) j) ->
                 forall j, j < m -> sr s c j = rf_ c j).
  { intros m Lm Ne j. induction j as [j IH] using lt_wf_ind. intros Lj.
    destruct (le_lt_dec j k) as [Q|Q]; [apply Ag; exact Q|].
    assert (Eq : forall i, i < j -> sr s c i = rf_ c i) by (intros i Li; apply IH; lia).
    destruct (W c j (sr s c) (rf_ c) Eq) as [E1 E2].
    assert (Ex : executes (ins p c j (sr s c)) (sr s c) = executes (ins p c j (rf_ c)) (rf_ c)).
    { unfold executes, icond. rewrite <- E1. rewrite E2. reflexivity. }
    assert (Nw : writes_reg p c (rf_ c) j = false /\ writes_reg p c (sr s c) j = false).
    { unfold writes_reg. rewrite Ex, E1.
      destruct (executes (ins p c j (rf_ c)) (rf_ c)) eqn:X; [|auto].
      destruct (is_load (ins p c j (rf_ c))) eqn:Ld; [|auto]. exfalso.
      destruct Ne as [Ne|Ne]; apply (Ne j ltac:(lia)); unfold evaluated.
      - split; [first [exact X | reflexivity]|]. intros H. rewrite H in Ld. discriminate.
      - rewrite E1. split; [first [rewrite <- E1; exact Ex | exact Ex | exact X | reflexivity]|]. intros H. rewrite H in Ld. discriminate. }
    rewrite (Zr j (proj1 Nw)). exact (proj2 (reg_zero p W l s Rs c j) (proj2 Nw)). }
  assert (Ev : forall m j, (forall i, i < m -> sr s c i = rf_ c i) -> j <= m ->
                 ins p c j (sr s c) = ins p c j (rf_ c) /\ (j < m -> (evaluated p c (sr s c) j <-> evaluated p c (rf_ c) j))).
  { intros m j Eq Lj. assert (Ej : forall i, i < j -> sr s c i = rf_ c i) by (intros i Li; apply Eq; lia).
    destruct (W c j (sr s c) (rf_ c) Ej) as [E1 E2]. split; [exact E1|]. intros Ljm.
    assert (Ex : executes (ins p c j (sr s c)) (sr s c) = executes (ins p c j (rf_ c)) (rf_ c)).
    { unfold executes, icond. rewrite <- E1. rewrite E2. reflexivity. }
    unfold evaluated. rewrite Ex, E1. reflexivity. }
  assert (Wl : forall m, (forall i, i < m -> sr s c i = rf_ c i) ->
            isw p c (sr s c) m = isw p c (rf_ c) m /\ wst p c (sr s c) m = wst p c (rf_ c) m).
  { intros m Eq. apply isw_ext. intros j Lj. exact (proj1 (Ev m j Eq Lj)). }
  assert (Before : (exists i, i < k /\ isw p c (sr s c) i = true /\ forall j, i < j < k -> ~ evaluated p c (sr s c) j) <->
                   (exists i, i < k /\ isw p c (rf_ c) i = true /\ forall j, i < j < k -> ~ evaluated p c (rf_ c) j)).
  { assert (Low : forall i, i < k -> isw p c (sr s c) i = isw p c (rf_ c) i /\
                    (evaluated p c (sr s c) i <-> evaluated p c (rf_ c) i)).
    { intros i Li. split; [apply (Wl i); intros i0 L0; apply Ag; lia|].
      destruct (Ev k i (fun i0 H => Ag i0 ltac:(lia)) ltac:(lia)) as [X Y]. auto. }
    split; intros (i & Li & Gi & Nb); exists i; (split; [exact Li|]); (split; [|intros j Lj H; apply (Nb j Lj)]).
    - rewrite <- (proj1 (Low i Li)). exact Gi.
    - apply (Low j); [lia|exact H].
    - rewrite (proj1 (Low i Li)). exact Gi.
    - apply (Low j); [lia|exact H]. }
  (* the slots of a wall leave nothing in the registers *)
  assert (Wal : forall i, k < wst p c (sr s c) i -> isw p c (sr s c) i = true ->
             (forall j, j < wst p c (sr s c) i -> sr s c j = rf_ c j) -> forall j, j < i -> sr s c j = rf_ c j).
  { intros i Li Gi Eq j. induction j as [j IH] using lt_wf_ind. intros Lj.
    destruct (le_lt_dec (wst p c (sr s c) i) j) as [Q|Q]; [|apply Eq; exact Q].
    destruct (wall_fn p c (sr s c) i j Gi ltac:(lia)) as (f & F).
    assert (E0 : forall i0, i0 < j -> sr s c i0 = rf_ c i0) by (intros i0 L0; apply IH; lia).
    destruct (W c j (sr s c) (rf_ c) E0) as [E1 _].
    rewrite (Zr j) by (unfold writes_reg; rewrite <- E1, F; apply andb_false_r).
    apply (proj2 (reg_zero p W l s Rs c j)). unfold writes_reg. rewrite F. apply andb_false_r. }
  assert (Wal2 : forall i, k < wst p c (rf_ c) i -> isw p c (rf_ c) i = true ->
             (forall j, j < wst p c (rf_ c) i -> sr s c j = rf_ c j) -> forall j, j < i -> sr s c j = rf_ c j).
  { intros i Li Gi Eq j. induction j as [j IH] using lt_wf_ind. intros Lj.
    destruct (le_lt_dec (wst p c (rf_ c) i) j) as [Q|Q]; [|apply Eq; exact Q].
    destruct (wall_fn p c (rf_ c) i j Gi ltac:(lia)) as (f & F).
    assert (E0 : forall i0, i0 < j -> sr s c i0 = rf_ c i0) by (intros i0 L0; apply IH; lia).
    destruct (W c j (sr s c) (rf_ c) E0) as [E1 _].
    rewrite (Zr j) by (unfold writes_reg; rewrite F; apply andb_false_r).
    apply (proj2 (reg_zero p W l s Rs c j)). unfold writes_reg. rewrite E1, F. apply andb_false_r. }
  assert (After : (exists i, k < wst p c (sr s c) i /\ isw p c (sr s c) i = true /\ forall j, k < j < wst p c (sr s c) i -> ~ evaluated p c (sr s c) j) <->
                  (exists i, k < wst p c (rf_ c) i /\ isw p c (rf_ c) i = true /\ forall j, k < j < wst p c (rf_ c) i -> ~ evaluated p c (rf_ c) j)).
  { split; intros (i & Li & Gi & Nb).
    - pose proof (Upto _ Li (or_intror Nb)) as Eq0. pose proof (Wal i Li Gi Eq0) as Eq. destruct (Wl i Eq) as [E1 E2].
      pose proof (wst_le p c (sr s c) i). exists i. rewrite <- E1, <- E2. split; [exact Li|]. split; [exact Gi|].
      intros j Lj H9. apply (Nb j Lj). apply (Ev i j Eq ltac:(lia)); [lia|exact H9].
    - pose proof (Upto _ Li (or_introl Nb)) as Eq0. pose proof (Wal2 i Li Gi Eq0) as Eq. destruct (Wl i Eq) as [E1 E2].
      pose proof (wst_le p c (rf_ c) i). exists i. rewrite E1, E2. split; [exact Li|]. split; [exact Gi|].
      intros j Lj H9. apply (Nb j Lj). apply (Ev i j Eq ltac:(lia)); [lia|exact H9]. }
  unfold between_walls. tauto.
Qed.

(* ---------- (d): what "ordered by guards" in such a run says about the execution ---------- *)
Lemma nth_split_ : forall {X} (l : list X) i x, nth_error l i = Some x -> l = firstn i l ++ x :: skipn (S i) l /\ length (firstn i l) = i.
Proof.
  induction l as [|y l IH]; intros i x H; [destruct i; discriminate|]. destruct i as [|i].
  - injection H as ->. auto.
  - destruct (IH i x H) as [E Ln]. cbn [firstn skipn app length]. split; [rewrite E at 1; reflexivity|lia].
Qed.
Definition pos (sl : list sev) (i : nat) : nat := length (filter shown (firstn i sl)).
Lemma pos_node : forall L sl i e, Forall2 (matches p N T) L (filter shown sl) -> nth_error sl i = Some e -> shown e = true ->
  exists n, nth_error L (pos sl i) = Some n /\ matches p N T n e.
Proof.
  intros L sl i e F H S9. destruct (nth_split_ sl i e H) as [E _].
  assert (Ef : filter shown sl = filter shown (firstn i sl) ++ e :: filter shown (skipn (S i) sl)).
  { rewrite E at 1. rewrite filter_app. cbn [filter]. rewrite S9. reflexivity. }
  rewrite Ef in F. apply Forall2_app_inv_r in F. destruct F as (l1 & l2 & F1 & F2 & ->).
  inversion F2 as [|n e0 t0 t1 M F3 E1 E2]; subst. exists n. split; [|exact M].
  unfold pos. rewrite <- (Forall2_length F1), nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Lemma pos_mono : forall sl i j e, nth_error sl i = Some e -> shown e = true -> i < j -> pos sl i < pos sl j.
Proof.
  intros sl i j e H S9 L. unfold pos. destruct (nth_split_ sl i e H) as [E Li].
  assert (firstn j sl = firstn i sl ++ e :: firstn (j - S i) (skipn (S i) sl)).
  { rewrite E at 1. rewrite firstn_app, Li. rewrite (firstn_all2 (firstn i sl)) by lia.
    replace (j - i) with (S (j - S i)) by lia. reflexivity. }
  rewrite H0, filter_app, length_app. cbn [filter]. rewrite S9. cbn [length]. lia.
Qed.
(* what the two lists give *)
Record nodes_ok (tau : nat) (L : list node) : Prop := {
  no_nd : NoDup (map (fun n => (nc n, nk n)) L);
  no_ok : forall n, In n L -> okn p N T n;
  no_po : forall h n t, L = h ++ n :: t -> forall j, j < nk n -> sync p N T (nc n) j ->
            exists m, In m h /\ nc m = nc n /\ nk m = j;
  no_g : forall c k, In (NG c k) L <-> exists g, guard_at p N T c k g /\ g < tau;
  no_go : forall h t c k d j g g', L = h ++ NG c k :: t -> guard_at p N T c k g -> guard_at p N T d j g' -> g' < g ->
            In (NG d j) h }.
Lemma order_slots : forall tau L i j n m, nodes_ok tau L -> nth_error L i = Some n -> nth_error L j = Some m -> i < j ->
  nc n = nc m -> nk n < nk m.
Proof.
  intros tau L i j n m K Hi Hj Lt Ec. destruct (nth_split_ L i n Hi) as [Ei Li]. destruct (nth_split_ L j m Hj) as [Ej Lj].
  set (h := firstn i L) in *.
  assert (Nm : In n (firstn j L)).
  { rewrite Ei at 1. rewrite firstn_app, Li. rewrite (firstn_all2 h) by lia.
    replace (j - i) with (S (j - S i)) by lia. apply in_or_app. right. left. reflexivity. }
  destruct (lt_eq_lt_dec (nk n) (nk m)) as [[Q|Q]|Q]; auto; exfalso.
  - apply (place_once L (no_nd _ _ K) _ m _ n Ej Nm Ec Q).
  - apply in_split in Nm. destruct Nm as (p1 & p2 & Ek).
    assert (E2 : L = p1 ++ n :: (p2 ++ m :: skipn (S j) L)).
    { rewrite Ej at 1. rewrite Ek, <- app_assoc. reflexivity. }
    assert (Om : okn p N T m) by (apply (no_ok _ _ K); rewrite Ej; apply in_or_app; right; left; reflexivity).
    destruct (node_sync p N T W m Om) as [_ Sm].
    destruct (no_po _ _ K p1 n _ E2 (nk m) Q) as (z & Iz & Cz & Kz); [rewrite Ec; exact Sm|].
    apply (place_once L (no_nd _ _ K) _ m _ z Ej); [rewrite Ek; apply in_or_app; left; exact Iz|congruence|exact Kz].
Qed.
Lemma sync_hb : forall tau L sl ext u v i j e1 e2,
  nodes_ok tau L -> Forall2 (matches p N T) L (filter shown sl) -> In u A -> In v A -> actx u <> actx v ->
  i < j -> nth_error (sl ++ ext) i = Some e1 -> nth_error (sl ++ ext) j = Some e2 ->
  (forall k e, nth_error ext k = Some e -> length sl + k <= j -> sg e = false) ->
  (i < length sl -> sg e1 = false /\ shown e1 = true /\ nth_error L (pos sl i) = Some (NA u)) ->
  (j < length sl /\ shown e2 = true /\ nth_error L (pos sl j) = Some (NA v)) \/
  (forall k g, guard_at p N T (actx v) k g -> g < tau -> k < aslot v) ->
  sg e2 = false ->
  gsync (sl ++ ext) i j (actx u) (actx v) -> hb_ p N T u v.
Proof.
  intros tau L sl ext u v i j e1 e2 K F Iu Iv Nc Lij H1 H2 NoG Pu Pv G2e (i' & j' & f1 & f2 & A1 & A2 & A3 & Hf1 & Hf2 & S1 & S2 & C1 & C2).
  assert (Jsl : j' < length sl).
  { destruct (lt_dec j' (length sl)); auto. exfalso. rewrite nth_error_app2 in Hf2 by lia.
    pose proof (NoG _ _ Hf2 ltac:(lia)). congruence. }
  assert (Isl : i < length sl) by lia.
  destruct (Pu Isl) as (G1e & Sh1 & Nu).
  assert (Ne : i <> i').
  { intros ->. rewrite H1 in Hf1. injection Hf1 as <-. congruence. }
  rewrite nth_error_app1 in H1, Hf1, Hf2 by lia.
  assert (Sf1 : shown f1 = true) by (unfold shown; destruct (sacc f1); auto).
  assert (Sf2 : shown f2 = true) by (unfold shown; destruct (sacc f2); auto).
  destruct (pos_node L sl i' f1 F Hf1 Sf1) as (n1 & N1 & (X1 & K1 & M1)).
  destruct (pos_node L sl j' f2 F Hf2 Sf2) as (n2 & N2 & (X2 & K2 & M2)).
  destruct n1 as [z|c1 k1]; [destruct M1 as [M1 _]; congruence|].
  destruct n2 as [z|c2 k2]; [destruct M2 as [M2 _]; congruence|].
  cbn [nc nk] in X1, K1, X2, K2.
  assert (Lij' : i' < j').
  { destruct (Nat.eq_dec i' j') as [->|]; [|lia]. rewrite Hf1 in Hf2. injection Hf2 as <-. congruence. }
  assert (P1_ : pos sl i < pos sl i') by (apply (pos_mono sl i i' e1); auto; lia).
  assert (P2_ : pos sl i' < pos sl j') by exact (pos_mono sl i' j' f1 Hf1 Sf1 Lij').
  assert (Ku : aslot u < k1).
  { pose proof (order_slots tau L _ _ _ _ K Nu N1 P1_) as Q. cbn [nc nk] in Q. apply Q. congruence. }
  assert (I1 : In (NG c1 k1) L) by exact (nth_error_In _ _ N1).
  assert (I2 : In (NG c2 k2) L) by exact (nth_error_In _ _ N2).
  destruct (proj1 (no_g _ _ K c1 k1) I1) as (t1 & Gd1 & Lt1).
  destruct (proj1 (no_g _ _ K c2 k2) I2) as (t2 & Gd2 & Lt2).
  assert (Cv : c2 = actx v) by congruence. assert (Cu : c1 = actx u) by congruence.
  assert (Kv : k2 < aslot v).
  { destruct Pv as [(Js & Sh2 & Nv)|Pv].
    - rewrite nth_error_app1 in H2 by lia.
      assert (j' <> j). { intros ->. rewrite H2 in Hf2. injection Hf2 as <-. congruence. }
      pose proof (pos_mono sl j' j f2 Hf2 Sf2 ltac:(lia)) as P3_.
      pose proof (order_slots tau L _ _ _ _ K N2 Nv P3_) as Q. cbn [nc nk] in Q. exact (Q Cv).
    - rewrite Cv in Gd2. exact (Pv k2 t2 Gd2 Lt2). }
  assert (Le : t1 <= t2).
  { destruct (le_lt_dec t1 t2) as [|Q]; auto. exfalso.
    destruct (nth_split_ L _ _ N1) as [E1 Ln1].
    pose proof (no_go _ _ K _ _ c1 k1 c2 k2 t1 t2 E1 Gd1 Gd2 Q) as Before.
    destruct (nth_split_ L _ _ N2) as [E2 Ln2].
    assert (In (NG c2 k2) (firstn (pos sl j') L)).
    { apply in_split in Before. destruct Before as (b1 & b2 & Eb).
      assert (Q2 : firstn (pos sl j') L = firstn (pos sl i') L ++ firstn (pos sl j' - pos sl i') (skipn (pos sl i') L)).
      { rewrite <- (firstn_skipn (pos sl i') L) at 1. rewrite firstn_app, Ln1.
        rewrite (firstn_all2 (firstn (pos sl i') L)) by lia. reflexivity. }
      rewrite Q2. apply in_or_app. left. rewrite Eb. apply in_or_app. right. left. reflexivity. }
    apply (place_once L (no_nd _ _ K) _ _ _ (NG c2 k2) E2 H); reflexivity. }
  destruct Gd1 as (g1 & G1 & S1_), Gd2 as (g2 & G2 & S2_).
  assert (D1 : gd p N T (actx u) g1 t1) by (rewrite <- Cu; exact G1).
  assert (D2 : gd p N T (actx v) g2 t2) by (rewrite <- Cv; exact G2).
  unfold hb_, hb. split; [exact Iu|]. split; [exact Iv|]. exists g1, g2, t1, t2.
  rewrite S1_, S2_. auto 10.
Qed.

(* ---------- facts about one access ---------- *)
Lemma item_event : forall u x q t w, In u A -> item T wo u x q t w ->
  In x (icells (ins p (actx u) (aslot u) (rf_ (actx u)))) /\ (w = true -> wflag p N T (actx u) (aslot u) = true).
Proof.
  intros u x q t w Iu H.
  destruct (acc_of p N T u Iu) as (e & (Lc & Ie) & Ma). destruct (fields T _ _ _ Ma) as (Ac & _ & _ & Sa & Ra & Wa_ & _).
  destruct (ev_ins p N T W (actx u) e Ie) as (Ei & _ & _). rewrite <- Sa in Ei. unfold rf. unfold rf in Ei. rewrite <- Ei.
  assert (Fl : real T t = true -> In (x, t) (awrites u) -> wflag p N T (actx u) (aslot u) = true).
  { intros Re J. unfold wflag, rf. rewrite <- Ei.
    rewrite Wa_ in J. destruct (esp e) as [s0|] eqn:Es; [|destruct J].
    assert (s0 = t) by (apply in_map_iff in J; destruct J as (y & Q & _); injection Q as _ Q; exact Q). subst s0.
    destruct (ei e) eqn:I; cbn [isacc] in Ac; try discriminate Ac; try reflexivity.
    - exfalso. pose proof (outs_vals p N T W R Fin (actx u) e Ie) as V. unfold ev_vals in V. rewrite <- Sa in V.
      unfold rf in V. rewrite <- Ei in V. cbv zeta in V. destruct V as (_ & V & _). congruence.
    - unfold eokat. rewrite Sa. change (outs (St p (actx u) T N)) with (fin p N T (actx u)).
      rewrite (find_slot p N T (actx u) e Ie).
      destruct (stored p N T W R Fin (actx u) e t Ie) as (qs & l0 & Hs & Ks & _); [rewrite I; reflexivity|exact Es|].
      unfold real in Re. rewrite Hs, Ks in Re. exact Re. }
  inversion H as [Rd|s0 J Re]; subst.
  - split; [|discriminate]. red in Rd. rewrite Ra in Rd. destruct (elp e) as [l|] eqn:El; [|destruct Rd].
    pose proof (outs_vals p N T W R Fin (actx u) e Ie) as V. unfold ev_vals in V. rewrite <- Sa in V.
    unfold rf in V. rewrite <- Ei in V. cbv zeta in V.
    destruct (ei e) as [md xs g0|md xs g0 v0|md xs g0 en_ nw|f|] eqn:I; cbn [isacc] in Ac; try discriminate Ac.
    + destruct V as (_ & _ & q0 & ql & E1 & Hql & Kq & _). rewrite El in E1. injection E1 as <-.
      unfold partobs in Rd. rewrite Hql in Rd.
      rewrite (load_cells p N T R l ql (icells (ILd md xs g0)) Hql (or_introl Kq)) in Rd. exact Rd.
    + destruct V as (V & _). congruence.
    + destruct (ev_St p (actx u) T N e (run_linked p N _ R) Ie) as (Hl & _). destruct (Hl l El) as (ql & Hql & _ & _).
      pose proof (perform_lpok p T (actx u) [] [] true nuact N) as Fo. rewrite Forall_forall in Fo.
      assert (Ip : In e (perform p (actx u) T [] [] true nuact N)) by (apply (in_actual p N T); exact Ie).
      destruct (Fo e Ip l El ltac:(rewrite I; reflexivity)) as (q' & w' & Hq' & _ & K'). rewrite Hql in Hq'. injection Hq' as <-.
      unfold partobs in Rd. rewrite Hql in Rd. rewrite I in K'.
      rewrite (load_cells p N T R l ql (icells (ICas md xs g0 en_ nw)) Hql (or_intror (ex_intro _ w' K'))) in Rd. exact Rd.
  - split.
    + rewrite Wa_ in J. destruct (esp e) as [s0|]; [|destruct J]. apply in_map_iff in J. destruct J as (y & Q & I).
      injection Q as -> _. exact I.
    + intros _. apply Fl; assumption.
Qed.
Lemma part_of : forall u x q t w, In u A -> item T wo u x q t w ->
  exists e, In e (fin p N T (actx u)) /\ eslot e = aslot u /\ In t (parts_of e) /\ aid u <= t.
Proof.
  intros u x q t w Iu H. destruct (acc_eval p N T W u Iu) as (e & Ie & Se & Pe & _). exists e. split; auto. split; auto.
  inversion H as [Rd|s0 J Re]; subst; [split; auto|].
  destruct (acc_of p N T u Iu) as (e9 & (_ & Ie9) & Ma). destruct (fields T _ _ _ Ma) as (_ & _ & _ & Sa & _ & Wa_ & _).
  assert (e9 = e) by (apply (outs_one p (actx u) T N); auto; congruence). subst e9.
  split; [|exact (aid_le_write p N T wo W Ad u x t Iu J)].
  rewrite Wa_ in J. destruct (esp e) as [s9|] eqn:Es; [|destruct J]. apply in_map_iff in J. destruct J as (y & Q & _).
  injection Q as _ ->. exact (sp_in e t Es).
Qed.
(* a part belongs to one access *)
Lemma time_one : forall u v x y q q' t w w', In u A -> In v A -> item T wo u x q t w -> item T wo v y q' t w' -> u = v.
Proof.
  intros u v x y q q' t w w' Iu Iv Hu Hv.
  destruct (part_of _ _ _ _ _ Iu Hu) as (e & Ie & Se & Pe & _). destruct (part_of _ _ _ _ _ Iv Hv) as (e' & Ie' & Se' & Pe' & _).
  assert (C : actx u = actx v).
  { assert (G : forall z e0, In e0 (fin p N T (actx z)) -> In t (parts_of e0) -> exists qq, nth_error T t = Some qq /\ pctx qq = actx z).
    { intros z e0 I0 P0. destruct (ev_St p (actx z) T N e0 (run_linked p N _ R) I0) as (Hl & Hs & _).
      unfold parts_of in P0. apply in_app_iff in P0. destruct P0 as [P0|P0].
      - destruct (esp e0) as [s0|] eqn:E; [|destruct P0]. destruct P0 as [<-|[]]. destruct (Hs _ eq_refl) as (qq & Hq & Pq & _). eauto.
      - destruct (elp e0) as [l0|] eqn:E; [|destruct P0]. destruct P0 as [<-|[]]. destruct (Hl _ eq_refl) as (qq & Hq & Pq & _). eauto. }
    destruct (G u e Ie Pe) as (q1 & H1 & P1_). destruct (G v e' Ie' Pe') as (q2 & H2 & P2_). congruence. }
  rewrite <- C in Ie'. assert (e = e') by (apply (one p N T R (actx u) e e' t Ie Ie' Pe Pe')). subst e'.
  apply (acc_slot_eq p N T wo Ad); auto. congruence.
Qed.
Lemma above_not_between : forall tau u, In u A -> aid u <= tau -> ~ below_hole p N T tau (actx u) (aslot u) -> ~ between p N T u.
Proof.
  intros tau u Iu Lu Nb B. apply Nb. intros h Ih Lh.
  destruct B as [(i & Li & Gi & Nbw) _].
  destruct (acc_eval p N T W u Iu) as (e & Ie & Se & Pe & _ & _ & _ & Lk_).
  destruct (acc_eval p N T W u Iu) as (e0 & _ & _ & _ & Ac0 & Ei0 & _).
  destruct (guard_eval p N T W Fin (actx u) i ltac:(lia) Gi) as (g & t & Gd & Eg).
  assert (Ac : isacc (ei e) = true).
  { destruct (ev_ins p N T W (actx u) e Ie) as (Ei & _). rewrite Se in Ei. rewrite Ei, Ei0. exact Ac0. }
  assert (Lt : t < aid u)
    by (apply (guard_before p N T W R Fin (actx u) g t e (aid u)); [exact Gd|exact Ie|exact Ac|lia|exact Pe]).
  destruct (lt_eq_lt_dec (eslot h) i) as [[Q|Q]|Q].
  - apply (complete_before p N T wo W Ad tau (actx u) g t h Gd Ih); lia.
  - assert (h = g) by (apply (outs_one p (actx u) T N h g Ih (proj1 Gd)); lia). subst h.
    apply (complete_gd p N T wo W Ad tau (actx u) g t Gd). lia.
  - exfalso. destruct (ev_pushed p (actx u) T N h Ih) as (_ & Pu & _ & Ei9).
    destruct (ev_ins p N T W (actx u) h Ih) as (Eih & Xeh & _).
    apply (Nbw (eslot h)); [lia|]. unfold evaluated, rf. unfold rf in Eih, Xeh. rewrite <- Eih. split; [exact Xeh|].
    intros Z. unfold pushes in Pu. rewrite <- Ei9, Z, andb_false_r in Pu. discriminate.
Qed.

(* a violating partner of a with the parts up to tau, between guards or not *)
Definition clash (tau : nat) (a w : acc) : bool :=
  existsb (fun x => existsb (fun i => existsb (fun j =>
      Nat.leb (snd (fst i)) tau && Nat.leb (snd (fst j)) tau && orb (snd i) (snd j)
      && negb (Nat.eqb (fst (fst i)) (fst (fst j))))
    (items_of T wo w x)) (items_of T wo a x)) (tcells A) && negb (Nat.eqb (actx a) (actx w)).
Lemma clash_spec : forall tau a w, In a A -> In w A -> (clash tau a w = true <->
  exists tu tv, (cf p N T wo a w tu tv \/ cf p N T wo w a tu tv) /\ tu <= tau /\ tv <= tau).
Proof.
  intros tau a w Ia Iw. unfold clash. rewrite andb_true_iff, existsb_exists, negb_true_iff, Nat.eqb_neq. split.
  - intros [(x & Ix & H) Nc]. apply existsb_exists in H. destruct H as (((pa, ta), wa) & I1 & H).
    apply existsb_exists in H. destruct H as (((pw, tw), ww) & I2 & H). cbn [fst snd] in H.
    rewrite !andb_true_iff, negb_true_iff, Nat.eqb_neq, !Nat.leb_le in H. destruct H as [[[L1 L2] O] Np].
    apply items_spec in I1, I2.
    destruct (lt_dec pa pw) as [Q|Q].
    + exists ta, tw. split; [left|auto]. split; auto. split; auto. split; auto. exists x, pa, pw, wa, ww. auto.
    + exists tw, ta. split; [right|auto]. split; auto. split; auto. split; [congruence|]. exists x, pw, pa, ww, wa.
      split; auto. split; auto. split; [lia|]. rewrite orb_comm. exact O.
  - intros (tu & tv & H & L1 & L2).
    assert (G : exists x pa pw wa ww ta tw, item T wo a x pa ta wa /\ item T wo w x pw tw ww /\ ta <= tau /\ tw <= tau /\
                  orb wa ww = true /\ pa <> pw /\ actx a <> actx w).
    { destruct H as [(_ & _ & Nc & x & pu & pv & wu & wv & H1 & H2 & L & O)|(_ & _ & Nc & x & pu & pv & wu & wv & H1 & H2 & L & O)].
      - exists x, pu, pv, wu, wv, tu, tv. repeat split; auto; lia.
      - exists x, pv, pu, wv, wu, tv, tu. rewrite orb_comm in O. repeat split; auto; lia. }
    destruct G as (x & pa & pw & wa & ww & ta & tw & H1 & H2 & L3 & L4 & O & Np & Nc). split; [|exact Nc].
    exists x. split.
    { inversion H1 as [Rd|s0 J Re]; subst; [exact (wf_rc _ _ Wfa a x Ia Rd)|exact (wf_wc _ _ Wfa a x ta Ia J)]. }
    apply existsb_exists. exists (pa, ta, wa). split; [apply items_spec; exact H1|].
    apply existsb_exists. exists (pw, tw, ww). split; [apply items_spec; exact H2|]. cbn [fst snd].
    rewrite !andb_true_iff, negb_true_iff, Nat.eqb_neq, !Nat.leb_le. auto.
Qed.
Definition partner (tau : nat) (a w : acc) : bool :=
  Nat.ltb (aid w) tau && negb (betb p N T w) && clash tau a w && negb (hbb p N T w a) && negb (hbb p N T a w).
End Main.

(* ---------- the two hypotheses ---------- *)
(* (a) and (c): the run of one context from the replayed part performs an access that is not in the
   list, or some completion has a race *)
Definition H_run : Prop := forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall tau, Mbelow p N T wo tau -> forall L sl s, nodes_ok p N T tau L ->
  reach p sl s -> is_state p N T (M T (accof L)) (fun c => nxtn c L) s -> Forall2 (matches p N T) L (filter shown sl) ->
  (forall a, In (NA a) L <-> inP p N T tau a) ->
  (* L follows the conflict order: without this the statement is false *)
  (forall u v tu tv, cf p N T wo u v tu tv -> In u (accof L) -> In v (accof L) -> before (accof L) u v) ->
  forall t, In t (accs p N T) -> aid t <= tau -> ~ In (NA t) L ->
  forall R s1, steps p s R s1 -> (forall e, In e R -> sg e = false /\ sx e <> actx t) -> (forall c, sp s1 c <= N) ->
  forall x q tm w, item T wo t x q tm w -> tm <= tau ->
  (exists l g, complete_run p N init l g /\ race p l g) \/
  exists ext s2, steps p s1 ext s2 /\ (forall e, In e ext -> sg e = false /\ sx e = actx t) /\ (forall c, sp s2 c <= N) /\
    exists e, In e ext /\ (exists xs wf_, sacc e = Some (xs, wf_) /\ In x xs /\ (w = true -> wf_ = true)) /\
      (~ below_hole p N T tau (actx t) (aslot t) ->
       forall ext2 g, steps p s2 ext2 g -> ~ between_walls p (sx e) (sr g (sx e)) (sk e)).
(* in case (II) the premises of P_order_plus hold *)
Definition H_two : Prop := forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall tau, Mbelow p N T wo tau -> forall a, In a (accs p N T) -> aid a = tau ->
  below_hole p N T tau (actx a) (aslot a) ->
  (forall w, In w (accs p N T) -> partner p N T wo tau a w = false) ->
  (forall w tu tv, cf p N T wo a w tu tv -> aid w < tau -> sinkb p N T tau w = false ->
     exists d tu' tv', cf p N T wo a d tu' tv' /\ aid d < tau /\ between p N T d /\
       clos_refl_trans nat (step p N T wo tau) (aid d) (aid w)) /\
  (forall u tu tv, cf p N T wo u a tu tv -> tu <= tau -> tv <= tau -> aid u < tau -> ~ between p N T u -> hb_ p N T u a) /\
  (forall u tu tv, cf p N T wo u a tu tv -> aid u < tau -> sinkb p N T tau u = true -> False).

(* ---------- the theorem ---------- *)
Lemma race_of : forall p l g i j e1 e2 x xs1 w1 xs2 w2,
  i <> j -> nth_error l i = Some e1 -> nth_error l j = Some e2 -> sx e1 <> sx e2 ->
  sacc e1 = Some (xs1, w1) -> sacc e2 = Some (xs2, w2) -> In x xs1 -> In x xs2 -> orb w1 w2 = true ->
  ~ (between_walls p (sx e1) (sr g (sx e1)) (sk e1) /\ between_walls p (sx e2) (sr g (sx e2)) (sk e2)) ->
  (i < j -> ~ gsync l i j (sx e1) (sx e2)) -> (j < i -> ~ gsync l j i (sx e2) (sx e1)) ->
  race p l g.
Proof.
  intros p l g i j e1 e2 x xs1 w1 xs2 w2 Ne H1 H2 Nc A1 A2 X1 X2 O Nb G1 G2.
  destruct (lt_dec i j) as [L|L].
  - exists i, j, e1, e2, x, xs1, xs2, w1, w2. auto 12.
  - assert (L' : j < i) by lia. exists j, i, e2, e1, x, xs2, xs1, w2, w1. rewrite orb_comm in O.
    repeat (split; auto). intros [B2 B1]. apply Nb. auto.
Qed.

Theorem runs_race : H_run -> H_two ->
  forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall tau, Mbelow p N T wo tau ->
  forall u v tu tv, cf p N T wo u v tu tv -> Nat.max tu tv = tau ->
  ~ (between p N T u /\ between p N T v) -> ~ hb_ p N T u v ->
  forall L sl s, P_list p N T tau L -> reach p sl s ->
  is_state p N T (M T (accof L)) (fun c => nxtn c L) s -> Forall2 (matches p N T) L (filter shown sl) ->
  exists l g, complete_run p N init l g /\ race p l g.
Proof.
  intros Hr Ht p N T wo W CF Bd Ad tau Mb u v tu tv C Mx Nbuv Nhb _ _ _ _ _ _ _.
  pose proof Ad as (R & Fin & Ord). pose proof (accs_awf p N T R Fin) as Wfa.
  (* a list that follows the conflict order, and its replay *)
  destruct (P_order p N T wo W CF Bd Ad tau Mb) as (L & PL & HcfL).
  destruct PL as (Nd9 & Ok9 & Po9 & Rd9 & Rest9).
  destruct (replay p N T W CF R Fin L Nd9 Ok9 Po9 Rd9) as (sl & s & Rs & Ist & F2).
  assert (PL : P_list p N T tau L) by exact (conj Nd9 (conj Ok9 (conj Po9 (conj Rd9 Rest9)))).
  assert (Nhb' : ~ hb_ p N T v u) by (intros H; exact (cf_not_hb p N T wo W CF Ad u v tu tv C H)).
  (* a is the one with the part at tau *)
  assert (AB : exists a b ta tb x qa qb wa wb, In a (accs p N T) /\ In b (accs p N T) /\ actx a <> actx b /\
     item T wo a x qa ta wa /\ item T wo b x qb tb wb /\ orb wa wb = true /\ qa <> qb /\
     ta = tau /\ tb < tau /\ ~ (between p N T a /\ between p N T b) /\ ~ hb_ p N T a b /\ ~ hb_ p N T b a).
  { pose proof C as (Iu & Iv & Nc & x & pu & pv & wu & wv & Hu & Hv & Lp & Or).
    assert (Nuv : u <> v) by (intros ->; congruence).
    destruct (Nat.eq_dec tu tau) as [Eu|Eu].
    - assert (tv < tau).
      { destruct (Nat.eq_dec tv tau) as [Ev|]; [|lia]. exfalso. apply Nuv. rewrite Eu in Hu. rewrite Ev in Hv.
        exact (time_one p N T wo W Ad u v _ _ _ _ _ _ _ Iu Iv Hu Hv). }
      exists u, v, tu, tv, x, pu, pv, wu, wv. repeat split; auto; lia.
    - assert (Ev : tv = tau) by lia.
      exists v, u, tv, tu, x, pv, pu, wv, wu. rewrite orb_comm in Or. repeat split; auto; try lia.
      intros [B1 B2]. apply Nbuv. auto. }
  destruct AB as (a & b & ta & tb & x & qa & qb & wa & wb & Ia & Ib & Ncab & Ha & Hb & Or & Nq & Eta & Ltb & Nbab & Nab & Nba).
  subst ta.
  destruct (part_of p N T wo W Ad a _ _ _ _ Ia Ha) as (ea & _ & _ & _ & La_).
  destruct (part_of p N T wo W Ad b _ _ _ _ Ib Hb) as (eb & _ & _ & _ & Lb_).
  assert (Lbt : aid b < tau) by lia.
  destruct PL as (Nd & Ok & Po & _ & MemA & MemG & GO).
  assert (K : nodes_ok p N T tau L) by (constructor; assumption).
  destruct (item_event p N T wo W Ad a _ _ _ _ Ia Ha) as [Xa Fa]. destruct (item_event p N T wo W Ad b _ _ _ _ Ib Hb) as [Xb Fb].
  (* an access of the list has its event in the replay *)
  assert (Ev : forall K0 sl0 z, Forall2 (matches p N T) K0 (filter shown sl0) -> nodes_ok p N T (S tau) K0 \/ True ->
            In (NA z) K0 -> exists i e, nth_error sl0 i = Some e /\ shown e = true /\ matches p N T (NA z) e /\
                                     nth_error K0 (pos sl0 i) = Some (NA z)).
  { intros K0 sl0 z F0 _ I0.
    assert (G : forall sl1 K1, Forall2 (matches p N T) K1 (filter shown sl1) -> In (NA z) K1 ->
              exists i e, nth_error sl1 i = Some e /\ shown e = true /\ matches p N T (NA z) e /\
                          nth_error K1 (pos sl1 i) = Some (NA z)).
    { induction sl1 as [|e sl1 IH]; intros K1 F1 I1.
      - inversion F1; subst. destruct I1.
      - cbn [filter] in F1. destruct (shown e) eqn:Se.
        + inversion F1 as [|n e0 K2 rest M0 F3 E1 E2]; subst. destruct I1 as [->|I1].
          * exists 0, e. auto.
          * destruct (IH K2 F3 I1) as (i & e9 & Hi & Si & Mi & Pi). exists (S i), e9. split; auto. split; auto. split; auto.
            unfold pos in *. cbn [firstn filter]. rewrite Se. exact Pi.
        + destruct (IH K1 F1 I1) as (i & e9 & Hi & Si & Mi & Pi). exists (S i), e9. split; auto. split; auto. split; auto.
          unfold pos in *. cbn [firstn filter]. rewrite Se. exact Pi. }
    exact (G sl0 K0 F0 I0). }
  (* the registers of a replayed access are the execution's, in every completion *)
  assert (Keep : forall K0 s0 z ext g0, In (NA z) K0 -> nodes_ok p N T tau K0 \/ NoDup (map (fun n => (nc n, nk n)) K0) ->
            (forall h n t0, K0 = h ++ n :: t0 -> forall j, j < nk n -> sync p N T (nc n) j -> exists m, In m h /\ nc m = nc n /\ nk m = j) ->
            (forall n, In n K0 -> okn p N T n) ->
            is_state p N T (M T (accof K0)) (fun c => nxtn c K0) s0 -> steps p s0 ext g0 -> forall sl0, reach p sl0 s0 ->
            (between_walls p (actx z) (sr g0 (actx z)) (aslot z) <-> between p N T z)).
  { intros K0 s0 z ext g0 I0 Nd0 Po0 Ok0 (_ & Sp0 & Sr0) St_ sl0 Rs0.
    assert (NdK : NoDup (map (fun n => (nc n, nk n)) K0)) by (destruct Nd0 as [Q|Q]; [exact (no_nd _ _ _ _ _ Q)|exact Q]).
    apply in_split in I0. destruct I0 as (h & t0 & E0).
    assert (Lt : aslot z < nxtn (actx z) K0).
    { apply (below_nxtn p N T W K0 NdK Ok0 Po0 K0 [] (NA z) (eq_sym (app_nil_r _))). rewrite E0. apply in_or_app. right. left. reflexivity. }
    apply (between_agree p N T W (sl0 ++ ext) g0).
    - exact (reach_steps p _ _ _ _ Rs0 St_).
    - intros j Lj. destruct (steps_mono p _ _ _ St_ (actx z)) as [_ Same]. rewrite Same by (rewrite Sp0; lia).
      rewrite Sr0. destruct (Nat.ltb_spec j (nxtn (actx z) K0)); [reflexivity|lia]. }
  assert (LeN : forall K0 s0, (forall n, In n K0 -> okn p N T n) -> is_state p N T (M T (accof K0)) (fun c => nxtn c K0) s0 ->
            forall c, sp s0 c <= N).
  { intros K0 s0 Ok0 (_ & Sp0 & _) c. rewrite Sp0. destruct (nxtn_last c K0) as [H|(k1 & z & k2 & El & _ & Nz & _)]; [lia|].
    rewrite Nz. assert (Iz : In z K0) by (rewrite El; apply in_or_app; right; left; reflexivity).
    destruct (node_sync p N T W z (Ok0 z Iz)). lia. }
  (* the case *)
  destruct (belowb p N T tau (actx a) (aslot a) && negb (existsb (partner p N T wo tau a) (accs p N T))) eqn:Case.
  { (* (II) *)
    apply andb_true_iff in Case. destruct Case as [Bh Np]. apply (belowb_spec p N T tau) in Bh. apply negb_true_iff in Np.
    assert (NoP : forall w, In w (accs p N T) -> partner p N T wo tau a w = false).
    { intros w Iw. destruct (partner p N T wo tau a w) eqn:Q; auto.
      assert (existsb (partner p N T wo tau a) (accs p N T) = true) by (apply existsb_exists; eauto). congruence. }
    (* b is between guards *)
    assert (Bb : between p N T b).
    { pose proof (NoP b Ib) as Q. unfold partner in Q.
      assert (Cl : clash p N T wo tau a b = true).
      { apply (clash_spec p N T wo Ad tau a b Ia Ib). destruct (lt_dec qa qb) as [Lq|Lq].
        - exists tau, tb. split; [left|lia]. split; auto. split; auto. split; auto. exists x, qa, qb, wa, wb. auto.
        - exists tb, tau. split; [right|lia]. split; auto. split; auto. split; [congruence|]. exists x, qb, qa, wb, wa.
          split; auto. split; auto. split; [lia|]. rewrite orb_comm. exact Or. }
      rewrite Cl, (proj2 (Nat.ltb_lt _ _) Lbt) in Q.
      destruct (hbb p N T b a) eqn:H1. { destruct Nba. apply (hbb_spec p N T b a Ib Ia). exact H1. }
      destruct (hbb p N T a b) eqn:H2. { destruct Nab. apply (hbb_spec p N T a b Ia Ib). exact H2. }
      destruct (betb p N T b) eqn:Bt; [apply (betb_spec p N T Bd); exact Bt|discriminate]. }
    assert (Bhb : below_hole p N T tau (actx b) (aslot b)).
    { apply (belowb_spec p N T tau). destruct (belowb p N T tau (actx b) (aslot b)) eqn:Q; auto. exfalso.
      apply (above_not_between p N T wo W Ad tau b Ib ltac:(lia)); auto. intros H. apply (belowb_spec p N T tau) in H. congruence. }
    assert (Pb : inP p N T tau b) by (split; auto).
    (* a list with both *)
    assert (Two : exists K0, nodes_ok p N T tau K0 /\ In (NA a) K0 /\ In (NA b) K0 /\
              (forall h z t0 y, K0 = h ++ NA z :: t0 -> reads z y -> M T (accof h) y = osym T (areads z) y)).
    { destruct (Nat.eq_dec (aid a) tau) as [Ea|Ea].
      - destruct (Ht p N T wo W CF Bd Ad tau Mb a Ia Ea Bh NoP) as (S1 & S2 & S3).
        destruct (P_order_plus p N T wo W CF Bd Ad tau Mb a Ia Ea Bh S1 S2 S3) as (K0 & N1 & N2 & N3 & N4 & N5 & N6 & N7).
        exists K0. split; [constructor; assumption|]. split; [apply N5; auto|]. split; [apply N5; auto|exact N4].
      - destruct (P_order p N T wo W CF Bd Ad tau Mb) as (K0 & (N1 & N2 & N3 & N4 & N5 & N6 & N7) & _).
        exists K0. split; [constructor; assumption|]. split; [apply N5; split; auto; split; [lia|exact Bh]|].
        split; [apply N5; exact Pb|exact N4]. }
    destruct Two as (K0 & K0ok & Ina & Inb & Rd).
    destruct (replay p N T W CF R Fin K0 (no_nd _ _ _ _ _ K0ok) (no_ok _ _ _ _ _ K0ok) (no_po _ _ _ _ _ K0ok) Rd)
      as (sl0 & s0 & Rs0 & Ist0 & F0).
    destruct (complete_all p N s0 (LeN K0 s0 (no_ok _ _ _ _ _ K0ok) Ist0)) as (ext & g & Sx & Done).
    exists (sl0 ++ ext), g. split; [split; [exact (reach_steps p _ _ _ _ Rs0 Sx)|exact Done]|].
    destruct (Ev K0 sl0 a F0 (or_intror I) Ina) as (i & e1 & H1 & S1 & (X1 & K1 & _ & A1) & P1_).
    destruct (Ev K0 sl0 b F0 (or_intror I) Inb) as (j & e2 & H2 & S2 & (X2 & K2 & _ & A2) & P2_).
    cbn [nc nk] in X1, K1, A1, X2, K2, A2.
    assert (Li : i < length sl0) by (apply nth_error_Some; congruence).
    assert (Lj : j < length sl0) by (apply nth_error_Some; congruence).
    assert (G1 : sg e1 = false).
    { destruct (pos_node p N T K0 sl0 i e1 F0 H1 S1) as (n & Hn & (_ & _ & Mn)). rewrite P1_ in Hn. injection Hn as <-. apply Mn. }
    assert (G2 : sg e2 = false).
    { destruct (pos_node p N T K0 sl0 j e2 F0 H2 S2) as (n & Hn & (_ & _ & Mn)). rewrite P2_ in Hn. injection Hn as <-. apply Mn. }
    assert (NoG : forall m, m < length sl0 -> forall k e, nth_error ext k = Some e -> length sl0 + k <= m -> sg e = false) by (intros; lia).
    eapply (race_of p (sl0 ++ ext) g i j e1 e2 x).
    - intros ->. rewrite H1 in H2. injection H2 as <-. congruence.
    - rewrite nth_error_app1 by exact Li. exact H1.
    - rewrite nth_error_app1 by exact Lj. exact H2.
    - congruence.
    - exact A1.
    - exact A2.
    - exact Xa.
    - exact Xb.
    - destruct wa; [rewrite Fa by reflexivity; reflexivity|]. cbn in Or. rewrite (Fb Or). apply orb_true_r.
    - rewrite X1, X2, K1, K2. intros [Q1 Q2]. apply Nbab. split.
      + apply (Keep K0 s0 a ext g Ina (or_introl K0ok) (no_po _ _ _ _ _ K0ok) (no_ok _ _ _ _ _ K0ok) Ist0 Sx sl0 Rs0). exact Q1.
      + apply (Keep K0 s0 b ext g Inb (or_introl K0ok) (no_po _ _ _ _ _ K0ok) (no_ok _ _ _ _ _ K0ok) Ist0 Sx sl0 Rs0). exact Q2.
    - intros Lij G. rewrite X1, X2 in G. apply Nab.
      apply (sync_hb p N T W tau K0 sl0 ext a b i j e1 e2 K0ok F0 Ia Ib Ncab Lij).
      + rewrite nth_error_app1 by exact Li. exact H1.
      + rewrite nth_error_app1 by exact Lj. exact H2.
      + apply NoG. exact Lj.
      + auto.
      + left. auto.
      + exact G2.
      + exact G.
    - intros Lji G. rewrite X1, X2 in G. apply Nba.
      apply (sync_hb p N T W tau K0 sl0 ext b a j i e2 e1 K0ok F0 Ib Ia (not_eq_sym Ncab) Lji).
      + rewrite nth_error_app1 by exact Lj. exact H2.
      + rewrite nth_error_app1 by exact Li. exact H1.
      + apply NoG. exact Li.
      + auto.
      + left. auto.
      + exact G1.
      + exact G. }
  (* (I): a partner b' for which one of the two is not between guards in any completion *)
  assert (Pick : exists b' tb' qa' qb' wa' wb' y ta', In b' (accs p N T) /\ actx a <> actx b' /\ aid b' < tau /\
     item T wo a y qa' ta' wa' /\ item T wo b' y qb' tb' wb' /\ orb wa' wb' = true /\ ta' <= tau /\ tb' <= tau /\
     ~ hb_ p N T a b' /\ ~ hb_ p N T b' a /\
     (~ between p N T b' \/ ~ below_hole p N T tau (actx a) (aslot a))).
  { destruct (existsb (partner p N T wo tau a) (accs p N T)) eqn:Ex.
    - apply existsb_exists in Ex. destruct Ex as (w & Iw & Pw). unfold partner in Pw.
      rewrite !andb_true_iff, !negb_true_iff, Nat.ltb_lt in Pw. destruct Pw as [[[[Lw Bw] Cl] H1] H2].
      apply (clash_spec p N T wo Ad tau a w Ia Iw) in Cl. destruct Cl as (t1 & t2 & Cw & L1 & L2).
      assert (G : exists y qa' qw wa' ww ta' tw, item T wo a y qa' ta' wa' /\ item T wo w y qw tw ww /\ orb wa' ww = true /\
                    ta' <= tau /\ tw <= tau /\ actx a <> actx w).
      { destruct Cw as [(_ & _ & Nc & y & pu & pv & wu & wv & Q1 & Q2 & _ & O)|(_ & _ & Nc & y & pu & pv & wu & wv & Q1 & Q2 & _ & O)].
        - exists y, pu, pv, wu, wv, t1, t2. auto 10.
        - exists y, pv, pu, wv, wu, t2, t1. rewrite orb_comm in O. repeat split; auto; congruence. }
      destruct G as (y & qa' & qw & wa' & ww & ta' & tw & Q1 & Q2 & O & L3 & L4 & Nc).
      exists w, tw, qa', qw, wa', ww, y, ta'. repeat (split; [assumption|]).
      split. { intros H. apply (hbb_spec p N T a w Ia Iw) in H. congruence. }
      split. { intros H. apply (hbb_spec p N T w a Iw Ia) in H. congruence. }
      left. intros H. apply (betb_spec p N T Bd) in H. congruence.
    - cbn [negb] in Case. rewrite andb_true_r in Case.
      exists b, tb, qa, qb, wa, wb, x, tau. repeat split; auto; try lia.
      right. intros H. apply (belowb_spec p N T tau) in H. congruence. }
  destruct Pick as (b' & tb' & qa' & qb' & wa' & wb' & y & ta' & Ib' & Nc' & Lb' & Ha' & Hb' & Or' & Lta & Ltb' & Nab' & Nba' & Side).
  destruct (item_event p N T wo W Ad a _ _ _ _ Ia Ha') as [Xa' Fa']. destruct (item_event p N T wo W Ad b' _ _ _ _ Ib' Hb') as [Xb' Fb'].
  (* an access that is not between: in the execution, hence in the list or above a hole *)
  assert (Dec : forall z, In z (accs p N T) -> aid z <= tau -> In (NA z) L \/ ~ In (NA z) L).
  { intros z Iz Lz. destruct (inPb p N T tau z) eqn:Q.
    - left. apply MemA. apply (inPb_spec p N T tau z Iz). exact Q.
    - right. intros H. apply MemA in H. apply (inPb_spec p N T tau z Iz) in H. congruence. }
  assert (PerList : forall z, In z (accs p N T) -> In (NA z) L -> forall ext g, steps p s ext g ->
            (between_walls p (actx z) (sr g (actx z)) (aslot z) <-> between p N T z)).
  { intros z Iz I0 ext g St_. exact (Keep L s z ext g I0 (or_introl K) Po Ok Ist St_ sl Rs). }
  (* where the event of z is, after the steps R from s *)
  assert (Get : forall z q0 t0 w0, In z (accs p N T) -> aid z <= tau -> item T wo z y q0 t0 w0 -> t0 <= tau ->
     forall Rv s1, steps p s Rv s1 -> (forall e, In e Rv -> sg e = false /\ sx e <> actx z) -> (forall c, sp s1 c <= N) ->
     (exists l g, complete_run p N init l g /\ race p l g) \/
     exists ext s2 i e xs f, steps p s1 ext s2 /\ (forall e0, In e0 ext -> sg e0 = false /\ sx e0 = actx z) /\
       (forall c, sp s2 c <= N) /\ nth_error (sl ++ Rv ++ ext) i = Some e /\ sx e = actx z /\ sg e = false /\
       sacc e = Some (xs, f) /\ In y xs /\ (w0 = true -> f = true) /\
       ((In (NA z) L /\ i < length sl /\ shown e = true /\ nth_error L (pos sl i) = Some (NA z) /\ sk e = aslot z) \/
        (~ In (NA z) L /\ length sl <= i)) /\
       ((~ between p N T z /\ aid z < tau) \/ ~ below_hole p N T tau (actx z) (aslot z) ->
        forall ext2 g, steps p s2 ext2 g -> ~ between_walls p (sx e) (sr g (sx e)) (sk e))).
  { intros z q0 t0 w0 Iz Lz Hz Lt0 Rv s1 S1 Gf Le1.
    destruct (item_event p N T wo W Ad z _ _ _ _ Iz Hz) as [Xz Fz9].
    destruct (Dec z Iz Lz) as [Inz|Ninz].
    - right. destruct (Ev L sl z F2 (or_intror I) Inz) as (i & e & Hi & Si & (X & Kz & Ge & Az) & Pi).
      cbn [nc nk] in X, Kz, Az.
      exists [], s1, i, e, (icells (ins p (actx z) (aslot z) (rf p N T (actx z)))), (wflag p N T (actx z) (aslot z)).
      split; [constructor|]. split; [intros e0 []|]. split; [exact Le1|].
      assert (Li : i < length sl) by (apply nth_error_Some; congruence).
      split; [rewrite nth_error_app1 by exact Li; exact Hi|]. split; [exact X|]. split; [exact Ge|]. split; [exact Az|].
      split; [exact Xz|]. split; [exact Fz9|]. split; [left; auto|].
      intros [[Nbz _]|Nbz] ext2 g S2 B.
      + apply Nbz. apply (PerList z Iz Inz (Rv ++ ext2) g (steps_app p _ _ _ _ _ S1 S2)). rewrite X, Kz in B. exact B.
      + apply Nbz. exact (proj2 (proj2 (proj1 (MemA z) Inz))).
    - destruct (Hr p N T wo W CF Bd Ad tau Mb L sl s K Rs Ist F2 MemA HcfL z Iz Lz Ninz Rv s1 S1 Gf Le1 y q0 t0 w0 Hz Lt0)
        as [Race|(ext & s2 & S2 & Gx & Le2 & e & Ie & (xs & f & Ae & Iy & Wf_) & Nbe)]; [left; exact Race|right].
      apply In_nth_error in Ie. destruct Ie as (k & Hk).
      exists ext, s2, (length sl + length Rv + k), e, xs, f. split; auto. split; auto. split; auto.
      split. { rewrite !nth_error_app2 by lia. replace (length sl + length Rv + k - length sl - length Rv) with k by lia. exact Hk. }
      destruct (Gx e (nth_error_In _ _ Hk)) as [Ge Xe]. split; auto. split; auto. split; auto. split; auto. split; auto.
      split; [right; split; [exact Ninz|lia]|]. intros Why.
      assert (Ab : ~ below_hole p N T tau (actx z) (aslot z)).
      { destruct Why as [[_ Lt9]|Q]; [|exact Q]. intros H. apply Ninz. apply MemA. split; [exact Iz|]. split; assumption. }
      exact (Nbe Ab). }
  (* the runs: b' first, then a *)
  assert (L0 : forall c, sp s c <= N) by exact (LeN L s Ok Ist).
  destruct (Get b' qb' tb' wb' Ib' ltac:(lia) Hb' Ltb' [] s (st0 p s) ltac:(intros e []) L0)
    as [Race|(ext1 & s1 & j & e2 & xs2 & f2 & S1 & G1x & Le1 & H2 & X2 & Ge2 & A2 & Y2 & Wf2 & Loc2 & Nb2)]; [exact Race|].
  cbn [app] in H2.
  assert (Sx1 : steps p s ext1 s1) by exact S1.
  assert (G1a : forall e, In e ext1 -> sg e = false /\ sx e <> actx a).
  { intros e Ie. destruct (G1x e Ie) as [Q1 Q2]. split; [exact Q1|congruence]. }
  destruct (Get a qa' ta' wa' Ia ltac:(lia) Ha' Lta ext1 s1 Sx1 G1a Le1)
    as [Race|(ext3 & s2 & i & e1 & xs1 & f1 & S2 & G2x & Le2 & H1 & X1 & Ge1 & A1 & Y1 & Wf1 & Loc1 & Nb1)]; [exact Race|].
  destruct (complete_all p N s2 Le2) as (fin_ & g & S3 & Done).
  set (l := (sl ++ ext1 ++ ext3) ++ fin_).
  assert (Cr : complete_run p N init l g).
  { split; [|exact Done]. unfold l. apply (reach_steps p _ s2); [|exact S3].
    exact (reach_steps p _ _ _ _ Rs (steps_app p _ _ _ _ _ Sx1 S2)). }
  exists l, g. split; [exact Cr|].
  assert (H1l : nth_error l i = Some e1).
  { unfold l. rewrite nth_error_app1; [exact H1|]. apply nth_error_Some. congruence. }
  assert (H2l : nth_error l j = Some e2).
  { unfold l. assert (j < length (sl ++ ext1)) by (apply nth_error_Some; congruence).
    rewrite nth_error_app1 by (rewrite !length_app in *; lia). rewrite app_assoc, nth_error_app1 by exact H. exact H2. }
  (* events beyond the replay and before the end of the runs are no guard() *)
  set (ext := ext1 ++ ext3 ++ fin_).
  assert (El : l = sl ++ ext) by (unfold l, ext; rewrite <- !app_assoc; reflexivity).
  assert (NoG : forall m, m < length (sl ++ ext1 ++ ext3) ->
            forall k e, nth_error ext k = Some e -> length sl + k <= m -> sg e = false).
  { intros m Lm k e Hk Lk_. unfold ext in Hk. rewrite app_assoc, nth_error_app1 in Hk by (rewrite !length_app in *; lia).
    apply nth_error_In in Hk. apply in_app_iff in Hk. destruct Hk as [Hk|Hk]; [apply G1x|apply G2x]; exact Hk. }
  assert (Mi : i < length (sl ++ ext1 ++ ext3)) by (apply nth_error_Some; congruence).
  assert (Mj : j < length (sl ++ ext1 ++ ext3)).
  { assert (j < length (sl ++ ext1)) by (apply nth_error_Some; congruence). rewrite !length_app in *. lia. }
  (* an access whose event lies beyond the replay is followed by no guard() of its context there *)
  assert (NoLater : forall z, In z (accs p N T) -> aid z <= tau -> ~ In (NA z) L ->
            forall k t0, guard_at p N T (actx z) k t0 -> t0 < tau -> k < aslot z).
  { intros z Iz Lz Ninz k t0 (gg & Gd & Eg) Lt0.
    destruct (acc_eval p N T W z Iz) as (ez & Iez & Sez & Pez & Acz & _).
    destruct (lt_eq_lt_dec k (aslot z)) as [[Q|Q]|Q]; auto; exfalso.
    - assert (gg = ez) by (apply (outs_one p (actx z) T N); [exact (proj1 Gd)|exact Iez|congruence]). subst gg.
      rewrite (gd_noacc p N T W Fin (actx z) ez t0 Gd) in Acz. discriminate.
    - apply Ninz. apply MemA.
      assert (B : forall h, In h (fin p N T (actx z)) -> eslot h < k -> complete_at p N T tau (actx z) h).
      { intros h Ih Lh. apply (complete_before p N T wo W Ad tau (actx z) gg t0 h Gd Ih); lia. }
      split; [exact Iz|]. split; [|intros h Ih Lh; apply (B h Ih); lia].
      exact (proj1 (done_access p N T wo W Ad tau z ez Iz Iez Sez (B ez Iez ltac:(lia)))). }
  assert (Ord12 : forall y1 y2 i1 i2 f f9, In y1 (accs p N T) -> In y2 (accs p N T) -> actx y1 <> actx y2 -> i1 < i2 ->
            aid y2 <= tau -> nth_error l i1 = Some f -> nth_error l i2 = Some f9 -> sg f9 = false ->
            i2 < length (sl ++ ext1 ++ ext3) ->
            ((In (NA y1) L /\ i1 < length sl /\ shown f = true /\ nth_error L (pos sl i1) = Some (NA y1) /\ sk f = aslot y1)
               \/ (~ In (NA y1) L /\ length sl <= i1)) -> sg f = false ->
            ((In (NA y2) L /\ i2 < length sl /\ shown f9 = true /\ nth_error L (pos sl i2) = Some (NA y2) /\ sk f9 = aslot y2)
               \/ (~ In (NA y2) L /\ length sl <= i2)) ->
            gsync l i1 i2 (actx y1) (actx y2) -> hb_ p N T y1 y2).
  { intros y1 y2 i1 i2 f f9 I1 I2 Nc12 L12 L2 Hf Hf9 Gf9 M2 Loc_1 Gf Loc_2 G.
    rewrite El in Hf, Hf9, G.
    apply (sync_hb p N T W tau L sl ext y1 y2 i1 i2 f f9 K F2 I1 I2 Nc12 L12 Hf Hf9); auto.
    - exact (NoG i2 M2).
    - intros Q. destruct Loc_1 as [(_ & _ & S9 & P9 & _)|[_ Q9]]; [split; [exact Gf|split; assumption]|exfalso; clear -Q Q9; lia].
    - destruct Loc_2 as [(_ & Q & S9 & P9 & _)|[Ni Q]]; [left; auto|right]. exact (NoLater y2 I2 L2 Ni). }
  eapply (race_of p l g i j e1 e2 y).
  - intros ->. rewrite H1l in H2l. injection H2l as ->. congruence.
  - exact H1l.
  - exact H2l.
  - congruence.
  - exact A1.
  - exact A2.
  - exact Y1.
  - exact Y2.
  - destruct wa'; [rewrite Wf1 by reflexivity; reflexivity|]. cbn in Or'. rewrite (Wf2 Or'). apply orb_true_r.
  - intros [Q1 Q2]. destruct Side as [Nbb|Nba9].
    + apply (Nb2 (or_introl (conj Nbb Lb')) (ext3 ++ fin_) g (steps_app p _ _ _ _ _ S2 S3)). exact Q2.
    + apply (Nb1 (or_intror Nba9) fin_ g S3). exact Q1.
  - intros Lij G. rewrite X1, X2 in G. apply Nab'.
    exact (Ord12 a b' i j e1 e2 Ia Ib' Nc' Lij ltac:(lia) H1l H2l Ge2 Mj Loc1 Ge1 Loc2 G).
  - intros Lji G. rewrite X1, X2 in G. apply Nba'.
    exact (Ord12 b' a j i e2 e1 Ib' Ia (not_eq_sym Nc') Lji ltac:(lia) H2l H1l Ge1 Mi Loc2 Ge2 Loc1 G).
Qed.
(* M.2.6.6 from the two facts about the replay that run_holds (Unbounded.v) supplies: its order and the runs *)
(* from the order of the replay and the runs *)
Theorem race_free_sc_from_order_and_runs :
  (forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
     forall tau, Mbelow p N T wo tau -> tau < length T -> exists L, P_list p N T tau L) ->
  (forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
     forall tau, Mbelow p N T wo tau ->
     forall u v tu tv, cf p N T wo u v tu tv -> Nat.max tu tv = tau ->
     ~ (between p N T u /\ between p N T v) -> ~ hb_ p N T u v ->
     forall L sl s, P_list p N T tau L -> reach p sl s ->
     is_state p N T (M T (accof L)) (fun c => nxtn c L) s -> Forall2 (matches p N T) L (filter shown sl) ->
     exists l g, complete_run p N init l g /\ race p l g) ->
  forall p N, wf p -> cellful p -> bounded p N -> race_free p N init ->
  forall t wo, admissible p N t wo -> as_interleaving p N t wo.
Proof.
  intros Ord Runs. apply race_free_sc_from_pieces; auto.
  - intros p N T wo W CF Bd Ad u v tu tv C Bv. exact (cf_R p N T wo W CF Ad u v tu tv C Bv).
  - intros p N T wo W CF Bd Ad. exact (R_acyclic p N T wo W CF Ad).
  - intros p N T wo W CF Bd Ad L Nd Mem Hcf Hpo. exact (P2 p N T wo W Ad L Nd Mem Hcf Hpo).
Qed.
(* from the runs alone; the order is ReplayOrderExtended's *)
Theorem race_free_sc_from_runs :
  (forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
     forall tau, Mbelow p N T wo tau ->
     forall u v tu tv, cf p N T wo u v tu tv -> Nat.max tu tv = tau ->
     ~ (between p N T u /\ between p N T v) -> ~ hb_ p N T u v ->
     forall L sl s, P_list p N T tau L -> reach p sl s ->
     is_state p N T (M T (accof L)) (fun c => nxtn c L) s -> Forall2 (matches p N T) L (filter shown sl) ->
     exists l g, complete_run p N init l g /\ race p l g) ->
  forall p N, wf p -> cellful p -> bounded p N -> race_free p N init ->
  forall t wo, admissible p N t wo -> as_interleaving p N t wo.
Proof.
  intros Runs. apply race_free_sc_from_order_and_runs; auto.
  intros p N T wo W CF Bd Ad tau Mb _. destruct (P_order p N T wo W CF Bd Ad tau Mb) as (L & PL & _). exists L. exact PL.
Qed.

(* M.2.6.6, from the two pieces left *)
Theorem race_free_sc_from_run_two : H_run -> H_two ->
  forall p N, wf p -> cellful p -> bounded p N -> race_free p N init ->
  forall t wo, admissible p N t wo -> as_interleaving p N t wo.
Proof. intros Hr Ht. apply race_free_sc_from_runs. exact (runs_race Hr Ht). Qed.
End WithInit.
