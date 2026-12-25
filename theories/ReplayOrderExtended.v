(* The list of ReplayOrder.v with one access a run ahead: the one the newest part belongs to, whose
   successors in the conflict order are all between guards.  P_order_ahead makes the list; here its
   premises are proved, the hard one that the edges with a have no cycle. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton ConflictOrder ReplayOrder.
Import ListNotations.

(* a cycle of a relation either avoids the vertex v, or leaves it and comes back through the rest *)
Lemma through_vertex : forall (R E : nat -> nat -> Prop) v,
  (forall i j, R i j -> i <> v -> j <> v -> E i j) -> (forall i j, E i j -> i <> v /\ j <> v) ->
  forall x, clos_trans nat R x x ->
  (exists y, clos_trans nat E y y) \/ (exists w y, R v w /\ clos_refl_trans nat E w y /\ R y v).
Proof.
  intros R E v Sub Av.
  set (Cyc := exists w y, R v w /\ clos_refl_trans nat E w y /\ R y v).
  set (to := fun x => exists y, clos_refl_trans nat E x y /\ R y v).
  set (from := fun z => exists w, R v w /\ clos_refl_trans nat E w z).
  assert (Rt : forall i j, clos_trans nat E i j -> clos_refl_trans nat E i j).
  { intros i j H. induction H; [apply rt_step; auto|eapply rt_trans; eauto]. }
  set (Q := fun x z => (x <> v /\ z <> v /\ (clos_trans nat E x z \/ (to x /\ from z))) \/
                       (x = v /\ z <> v /\ from z) \/ (x <> v /\ z = v /\ to x)).
  assert (Both : forall m, from m -> to m -> Cyc).
  { intros m (w & Qw & Hw) (y & Hy & Qy). exists w, y. split; auto. split; auto. exact (rt_trans _ _ _ _ _ Hw Hy). }
  assert (G : forall x z, clos_trans nat R x z -> Cyc \/ Q x z).
  { intros x z H. induction H as [x z H|x m z _ I1 _ I2].
    - destruct (Nat.eq_dec x v) as [Ex|Nx], (Nat.eq_dec z v) as [Ez|Nz].
      + left. exists v, v. subst. split; auto. split; [apply rt_refl|auto].
      + right. right. left. subst x. split; auto. split; auto. exists z. split; auto. apply rt_refl.
      + right. right. right. subst z. split; auto. split; auto. exists x. split; [apply rt_refl|auto].
      + right. left. split; auto. split; auto. left. apply t_step. auto.
    - destruct I1 as [C|Q1]; [auto|]. destruct I2 as [C|Q2]; [auto|].
      destruct Q1 as [(Nx & Nm & H1)|[(Ex & Nm & F1)|(Nx & Em & T1)]];
      destruct Q2 as [(Nm2 & Nz & H2)|[(Em2 & Nz & F2)|(Nm2 & Ez & T2)]]; try congruence.
      + right. left. split; auto. split; auto. destruct H1 as [P1_|[T1 F1]], H2 as [P2_|[T2 F2]].
        * left. exact (t_trans _ _ _ _ _ P1_ P2_).
        * right. split; auto. destruct T2 as (y & Hy & Qy). exists y. split; auto. exact (rt_trans _ _ _ _ _ (Rt _ _ P1_) Hy).
        * right. split; auto. destruct F1 as (w & Qw & Hw). exists w. split; auto. exact (rt_trans _ _ _ _ _ Hw (Rt _ _ P2_)).
        * right. auto.
      + right. right. right. split; auto. split; auto. destruct H1 as [P1_|[T1 _]]; [|exact T1].
        destruct T2 as (y & Hy & Qy). exists y. split; auto. exact (rt_trans _ _ _ _ _ (Rt _ _ P1_) Hy).
      + right. right. left. split; auto. split; auto. destruct H2 as [P2_|[_ F2]]; [|exact F2].
        destruct F1 as (w & Qw & Hw). exists w. split; auto. exact (rt_trans _ _ _ _ _ Hw (Rt _ _ P2_)).
      + left. exact (Both m F1 T2).
      + right. left. repeat split; auto. }
  intros x H. destruct (G x x H) as [C|[(Nx & _ & [P|[T F]])|[(Ex & Nx & _)|(Nx & Ex & _)]]].
  - right. exact C.
  - left. eauto.
  - right. exact (Both x F T).
  - congruence.
  - congruence.
Qed.

Section WithInit.
Context {Ini : Init}.
Section Main.
Variables (p : prog) (N : nat) (T : trace) (wo : cell -> list wid).
Hypotheses (W : wf p) (CF : cellful p) (Bd : bounded p N) (Ad : admissible p N T wo).
Variable tau : nat.
Hypothesis Mb : Mbelow p N T wo tau.
Let A := accs p N T.
Let R : run p N T := proj1 Ad.
Let Fin : finishedb p N T = true := proj1 (proj2 Ad).
Let Ord : ordered (tcells A) A wo := proj2 (proj2 Ad).
Let Wfa : awf (tcells A) A := accs_awf p N T R Fin.
Variable a : acc.
Hypotheses (Ia : In a A) (Aa : aid a = tau) (Ha : below_hole p N T tau (actx a) (aslot a)).
Notation inP_ := (inPr p N T tau).
Notation PN_ := (PN p N T tau).
Notation step_ := (step p N T wo tau).
Notation S__ := (S_ p N T tau).
Definition cfr2 (i j : nat) : Prop := cfr p N T wo tau i j \/
  (clos_trans nat (R_ p N T wo) i j /\ exists w, In w A /\ aid w = j /\ between p N T w).
Definition step2 (i j : nat) : Prop := cfr2 i j \/ pon p N T i j.
Lemma step_step2 : forall i j, clos_trans nat step_ i j -> clos_trans nat step2 i j.
Proof.
  intros i j H. induction H as [i j [C|B]|i k j _ A1 _ A2]; [apply t_step; left; left; exact C|apply t_step; right; exact B|eapply t_trans; eauto].
Qed.
Lemma P1R : forall u v tu tv, cf p N T wo u v tu tv -> between p N T v -> clos_trans nat (R_ p N T wo) (aid u) (aid v).
Proof. intros u v tu tv C Bv. apply t_step. exact (cf_R p N T wo W CF Ad u v tu tv C Bv). Qed.
Lemma cfr_R : forall x y, cfr p N T wo tau x y -> clos_trans nat (R_ p N T wo) x y.
Proof.
  intros x y [(u & v & tu & tv & Pu & Pv & C & G & <- & <-)|B]; [|apply t_step; right; exact B].
  destruct (betb p N T v) eqn:Bv.
  - apply (betb_spec p N T Bd) in Bv. exact (P1R u v tu tv C Bv).
  - destruct G as [G|[L1 L2]]; [apply (betb_spec p N T Bd) in G; congruence|].
    apply t_step. right. exists u, v. split; auto. split; auto. apply (Mb u v tu tv C L1 L2).
    intros [_ G]. apply (betb_spec p N T Bd) in G. congruence.
Qed.
Lemma step2_acyclic : forall i, ~ clos_trans nat step2 i i.
Proof.
  apply (cf_po_acyclic (pon p N T) (hbn p N T) cfr2) with
    (unfollowed := fun i => exists b, In b A /\ aid b = i /\ ~ between p N T b).
  - intros i j k (x & y & Ix & Iy & E1 & L1 & <- & <-) (y' & z & Iy' & Iz & E2 & L2 & Ej & <-).
    assert (y' = y) by (apply (same_aid _ _ Wfa); auto). subst y'. exists x, z. repeat split; auto; try congruence; lia.
  - intros i (x & y & Ix & Iy & _ & L & E1 & E2). assert (x = y) by (apply (same_aid _ _ Wfa); auto; congruence). subst. lia.
  - exact (po_split p N T wo W Ad).
  - intros z q H (b & Ib & Eb & Nb). destruct H as [[(u & v & tu & tv & Pu & Pv & C & G & <- & <-)|H]|(_ & w & Iw & Ew & Bw)].
    + assert (v = b) by (apply (same_aid _ _ Wfa); [exact (proj1 Pv)|exact Ib|congruence]). subst v.
      destruct G as [G|[L1 L2]]; [contradiction|]. exists u, b. split; auto. split; auto.
      apply (Mb u b tu tv C L1 L2). tauto.
    + exact H.
    + assert (w = b) by (apply (same_aid _ _ Wfa); auto; congruence). subst w. contradiction.
  - intros z q s (x & y & <- & Eb & H) (y' & d & Iy' & Id & Ec & L & Ej & <-).
    pose proof H as (Ix & Iy & g1 & g2 & t1 & t2 & G1 & G2 & L1 & L2 & Lt).
    assert (y' = y) by (apply (same_aid _ _ Wfa); auto; congruence). subst y'.
    exists x, d. split; auto. split; auto. split; auto. split; auto. exists g1, g2, t1, t2. rewrite <- Ec.
    repeat split; auto; try apply G1; try apply G2; lia.
  - intros i H.
    assert (G : forall x y, clos_trans nat (fun u v => cfr2 u v \/ hbn p N T u v) x y -> clos_trans nat (R_ p N T wo) x y).
    { intros x y H9. induction H9 as [x y [[C|[C _]]|B]|x y z _ I1 _ I2];
        [apply cfr_R; exact C|exact C|apply t_step; right; exact B|eapply t_trans; eauto]. }
    exact (R_acyclic p N T wo W CF Ad i (G i i H)).
Qed.

(* Every successor of a among the accesses that are not sinks is reached from a through a successor d
   that is between guards (d the successor itself where that is between). *)
Hypothesis Hsucc : forall w tu tv, cf p N T wo a w tu tv -> aid w < tau -> sinkb p N T tau w = false ->
  exists d tu' tv', cf p N T wo a d tu' tv' /\ aid d < tau /\ between p N T d /\ clos_refl_trans nat step_ (aid d) (aid w).
(* a predecessor that is not between guards, in a conflict completed by tau, is ordered before a *)
Hypothesis Hpred : forall u tu tv, cf p N T wo u a tu tv -> tu <= tau -> tv <= tau -> aid u < tau ->
  ~ between p N T u -> hb_ p N T u a.
(* and no sink precedes a *)
Hypothesis Hsink : forall u tu tv, cf p N T wo u a tu tv -> aid u < tau -> sinkb p N T tau u = true -> False.

Lemma a_between_succ : forall w tu tv, cf p N T wo a w tu tv -> between p N T w -> clos_trans nat step2 (aid a) (aid w).
Proof.
  intros w tu tv C B. apply t_step. left. right.
  split; [exact (P1R a w tu tv C B)|]. exists w. pose proof C as (_ & Iw & _). auto.
Qed.
Lemma happened_nonsink : forall z x s, In z A -> In (x, s) (awrites z) -> s < tau -> sinkb p N T tau z = false.
Proof.
  intros z x s Iz J L. unfold sinkb. replace (pendb T tau z) with false; [reflexivity|]. symmetry.
  destruct (pendb T tau z) eqn:Q; auto. exfalso. apply pendb_spec in Q. destruct Q as (y & s9 & J9 & _ & G).
  destruct (acc_of p N T z Iz) as (e & _ & Ma). destruct (fields T _ _ _ Ma) as (_ & _ & _ & _ & _ & Wa_ & _).
  rewrite Wa_ in J9, J. destruct (esp e) as [s8|]; [|destruct J9]. apply in_map_iff in J9, J.
  destruct J9 as (y1 & E1 & _), J as (y2 & E2 & _). injection E1 as _ E1. injection E2 as _ E2. lia.
Qed.
(* what leads into a leads on to each successor of a *)
Lemma into : forall u w tu tv tu' tv', inP_ u -> cf p N T wo u a tu tv -> cf p N T wo a w tu' tv' -> between p N T w ->
  clos_trans nat step2 (aid u) (aid w).
Proof.
  intros u w tu tv tu' tv' Pu C Cw Bw.
  pose proof (a_between_succ w tu' tv' Cw Bw) as Out.
  assert (Comp : comp_ p N T wo (aid u) (aid a) -> clos_trans nat step2 (aid u) (aid w)).
  { intros H. apply t_step. left. right. split.
    - apply t_step. exact (R_after p N T wo _ _ _ H (cf_thru p N T wo W CF Ad a w tu' tv' Cw Bw)).
    - exists w. pose proof Cw as (_ & Iw & _). auto. }
  assert (Via : clos_trans nat step2 (aid u) (aid a) -> clos_trans nat step2 (aid u) (aid w))
    by (intros H; exact (t_trans _ _ _ _ _ H Out)).
  pose proof C as (Iu & _ & Nc & x & pu & pv & wu & wv & Hu & Hv & Lp & Or).
  assert (Nua : u <> a) by (intros ->; congruence).
  destruct (item_on p N T wo Ad x a _ _ _ Ia Hv) as [Ix _].
  destruct (in_dec Nat.eq_dec x (map fst (filter (fun xs => real T (snd xs)) (awrites a)))) as [Wr|Nw].
  - (* a writes x: the path through the cell is in the common order *)
    apply in_map_iff in Wr. destruct Wr as ((y, s) & E & Js). cbn in E. subst y. apply filter_In in Js.
    destruct Js as [Js Rs]. cbn [snd] in Rs.
    assert (Wit : exists qa qu tq, item T wo a x qa tq true /\ item T wo u x qu tu wu /\ qu < qa).
    { exists (wplace T wo x s). inversion Hv as [Rd|s0 J0 R0]; subst.
      - (* the witness is a's load; its store is later in the cell *)
        exists pu, s. split; [apply it_w; auto|]. split; [exact Hu|].
        pose proof (atomic_next p N T wo Ad x Ix a s Ia Rd Js) as Nx.
        destruct (orig_spec p N T wo W Ad x Ix a Ia Rd) as [_ Sp].
        assert (rplace T wo x (obsat (areads a) x) < wplace T wo x s); [|lia].
        unfold rplace. destruct (obsat (areads a) x) as [w0|] eqn:Ob.
        2:{ change (orig T None x) with (@None wid). unfold wplace. lia. }
        destruct Sp as [Iw0 [_ Sh]]. destruct (orig T (Some w0) x) as [s1|]; [|unfold wplace; lia].
        destruct Sh as (I1 & R1 & Le & _). destruct (next_index p N T wo Ad x Ix w0 s Iw0 Nx) as [_ Id].
        assert (Is : In s (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
        assert (index s1 (filter (real T) (wo x)) < index s (filter (real T) (wo x))).
        { apply index_filter_mono; auto; [exact (O_nodup p N T wo Ad x Ix)|lia]. }
        unfold wplace. lia.
      - exists pu, tv. assert (tv = s) by (exact (wf_one _ _ Wfa a x tv s Ia J0 Js)). subst tv.
        split; [apply it_w; auto|]. split; auto. }
    destruct Wit as (qa & qu & tq & Ha_ & Hu_ & Lq).
    apply Comp. apply (path p N T wo W Ad x Ix (erel (com p N T wo))) with (pa := qa) (pb := qu) (ta := tq) (tb := tu) (wa := true) (wb := wu);
      auto; try (apply orb_true_r).
    + intros i j H. unfold erel, com, comedges. apply in_or_app. left. apply in_flat_map. exists x. split; auto.
      apply in_or_app. left. exact H.
    + intros a0 n c I0 R0 Nx Wn Nv. unfold erel, com, comedges. apply in_or_app. left. apply in_flat_map. exists x.
      split; auto. apply in_or_app. right. apply in_flat_map. exists a0. split; [apply (on_cell p N T); auto|]. unfold fr.
      replace (memn x (map fst (areads a0))) with true by (symmetry; apply memn_in; exact R0). cbn [negb].
      rewrite Nx, Wn. destruct (Nat.eqb_spec c (aid a0)); [contradiction|left; reflexivity].
    + (* a reads and writes: what it observed stands just before it in the chain *)
      intros w0 c Rv Ob Wc Ncv. pose proof (atomic_next p N T wo Ad x Ix a s Ia Rv Js) as Nx. rewrite Ob in Nx.
      assert (Iw0 : In w0 (wo x)).
      { pose proof Ord as (_ & P & _). apply (proj2 (proj2 (P x Ix) w0)). exact (wf_obs _ _ Wfa a x w0 Ia Rv Ob). }
      destruct (next_index p N T wo Ad x Ix w0 s Iw0 Nx) as [Is Id].
      left. apply (writes_before p N T wo Ad x Ix (erel (com p N T wo))) with (w := w0) (w' := s); auto.
      * intros i j H. unfold erel, com, comedges. apply in_or_app. left. apply in_flat_map. exists x. split; auto.
        apply in_or_app. left. exact H.
      * lia.
      * exact (writer_uniq _ _ Wfa x s a Ia Js).
  - (* a only loads x *)
    assert (Rd : reads a x /\ pv = rplace T wo x (obsat (areads a) x) /\ wv = false).
    { inversion Hv as [Rd|s0 J0 R0]; subst; [auto|]. exfalso. apply Nw. apply in_map_iff. exists (x, tv).
      split; auto. apply filter_In. auto. }
    destruct Rd as (Rd & -> & ->). rewrite orb_false_r in Or. subst wu.
    inversion Hu as [|s0 Ju Ru]; subst s0 pu.
    destruct (orig_spec p N T wo W Ad x Ix a Ia Rd) as [_ Sp]. unfold rplace in Lp.
    destruct (obsat (areads a) x) as [w0|] eqn:Ob.
    2:{ change (orig T None x) with (@None wid) in Lp. unfold wplace in Lp. lia. }
    destruct Sp as [Iw0 [_ Sh]]. destruct (orig T (Some w0) x) as [s1|] eqn:Oq; [|unfold wplace in Lp; lia].
    destruct Sh as (I1 & R1 & Le0 & _).
    destruct (proj1 (O_in p N T wo Ad x Ix s1) I1) as (c & Ic & Jc).
    pose proof (orig_le p N T wo W Ad x Ix _ w0 s1 Iw0 Oq) as Le1.
    pose proof (reads_obs p N T wo Ad a x w0 Ia Ob) as Lo.
    pose proof (aid_le_write p N T wo W Ad c x s1 Ic Jc) as Lc.
    assert (Pc : inP_ c).
    { apply (writer_below p N T wo W Ad tau a x s1 c Ia); auto; [lia| |rewrite Ob; exact Oq].
      intros v9 t9 C9 Lv Lv9 Nv. exact (Hpred v9 t9 (aid a) C9 ltac:(lia) ltac:(lia) Lv9 Nv). }
    assert (Rbv : item T wo a x (S (wplace T wo x s1)) (aid a) false).
    { pose proof (it_r T wo a x Rd) as H. unfold rplace in H. rewrite Ob, Oq in H. exact H. }
    pose proof (it_w T wo c x s1 Jc R1) as Wc_.
    (* u is c, or leads to it *)
    assert (Uc : u = c \/ clos_trans nat step2 (aid u) (aid c)).
    { assert (Iu_ : In tu (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
      assert (Le2 : wplace T wo x tu <= wplace T wo x s1) by lia.
      destruct (Nat.eq_dec (wplace T wo x tu) (wplace T wo x s1)) as [Q|Q].
      - left. assert (tu = s1).
        { unfold wplace in Q. apply (index_inj (filter (real T) (wo x))); [apply filter_In; auto|apply filter_In; auto|lia]. }
        subst tu. apply (same_aid _ _ Wfa); auto.
        pose proof (writer_uniq _ _ Wfa x s1 u Iu Ju). pose proof (writer_uniq _ _ Wfa x s1 c Ic Jc). congruence.
      - assert (Nuc : u <> c).
        { intros ->. pose proof (wf_one _ _ Wfa c x tu s1 Ic Ju Jc). subst. lia. }
        destruct (Nat.eq_dec (actx u) (actx c)) as [Ec|Ec].
        + right. apply t_step. right. exists u, c. split; auto. split; auto. split; auto. split; auto.
          apply (cell_po p N T wo W Ad x c u _ _ _ _ _ _ Ic Iu Ec Nuc (it_w T wo u x tu Ju Ru) Wc_); [lia|reflexivity].
        + right. apply step_step2.
          assert (Cuc : cf p N T wo u c tu s1).
          { split; auto. split; auto. split; [exact Ec|]. exists x, (wplace T wo x tu), (wplace T wo x s1), true, true.
            split; [apply it_w; auto|]. split; auto. split; [lia|reflexivity]. }
          apply (cf_path p N T wo W Bd Ad tau Mb u c tu s1 Pu Pc); [| |exact Cuc].
          * destruct (sinkb p N T tau u) eqn:Q9; auto. exfalso.
            exact (sink_no_succ p N T wo W Bd Ad tau Mb u c tu s1 Pu Q9 Ic (proj1 (proj2 Pc)) Cuc).
          * apply (happened_nonsink c x s1 Ic Jc). lia. }
    assert (Ca : clos_trans nat step2 (aid c) (aid w)).
    { assert (Nca : c <> a) by (intros ->; lia).
      assert (ViaC : clos_trans nat step2 (aid c) (aid a) -> clos_trans nat step2 (aid c) (aid w))
        by (intros H; exact (t_trans _ _ _ _ _ H Out)).
      assert (CompC : comp_ p N T wo (aid c) (aid a) -> clos_trans nat step2 (aid c) (aid w)).
      { intros H. apply t_step. left. right. split.
        - apply t_step. exact (R_after p N T wo _ _ _ H (cf_thru p N T wo W CF Ad a w tu' tv' Cw Bw)).
        - exists w. pose proof Cw as (_ & Iw & _). auto. }
      destruct (Nat.eq_dec (actx c) (actx a)) as [Ec|Ec].
      - apply ViaC. apply t_step. right. exists c, a. split; auto. split; auto. split; auto. split; auto.
        exact (cell_po p N T wo W Ad x a c _ _ _ _ _ _ Ia Ic Ec Nca Wc_ Rbv ltac:(lia) eq_refl).
      - assert (Cca : cf p N T wo c a s1 (aid a)).
        { split; auto. split; auto. split; [exact Ec|]. exists x, (wplace T wo x s1), (S (wplace T wo x s1)), true, false.
          split; auto. }
        destruct (betb p N T c) eqn:Bc.
        2:{ apply ViaC. apply t_step. left. left. right. exists c, a. split; auto. split; auto.
            apply (Hpred c s1 (aid a) Cca); [unfold inPr, inP in Pc; lia|lia|exact (proj1 (proj2 Pc))|].
            intros H. apply (betb_spec p N T Bd) in H. congruence. }
        (* c is between guards: through the writer d of the write a observed *)
        destruct (proj1 (O_in p N T wo Ad x Ix w0) Iw0) as (d & Id & Jd).
        assert (Nda : d <> a).
        { intros ->. pose proof (aid_le_write p N T wo W Ad a x w0 Ia Jd). lia. }
        assert (Cd : d = c \/ (index s1 (wo x) < index w0 (wo x) /\ reads d x /\ (actx c <> actx d -> cf p N T wo c d s1 (aid d)))).
        { destruct (write_facts p N T wo W Ad d x w0 Id Jd) as [(q & Hq & _) [Re|(vs & l & (q' & Hq' & K) & _ & Rdd & _)]].
          - left. assert (w0 = s1).
            { unfold orig in Oq. cbn [orig_] in Oq. unfold real in Re. rewrite Hq in Oq, Re.
              destruct (pkd q) as [| | |? ? ? []|]; try discriminate; congruence. }
            subst w0. apply (same_aid _ _ Wfa); auto.
            pose proof (writer_uniq _ _ Wfa x s1 d Id Jd). pose proof (writer_uniq _ _ Wfa x s1 c Ic Jc). congruence.
          - destruct (Nat.eq_dec (aid d) (aid c)) as [Ed|Ed]; [left; apply (same_aid _ _ Wfa); auto|right].
            assert (Nr : real T w0 = false) by (unfold real; rewrite Hq', K; reflexivity).
            assert (Nsw : s1 <> w0) by (intros ->; congruence).
            assert (Lt : index s1 (wo x) < index w0 (wo x)).
            { destruct (Nat.eq_dec (index s1 (wo x)) (index w0 (wo x))) as [Q|]; [|unfold wid in *; lia]. apply index_inj in Q; auto. contradiction. }
            split; [exact Lt|]. split; [exact Rdd|].
            pose proof (atomic_next p N T wo Ad x Ix d w0 Id Rdd Jd) as Nx.
            assert (Lr : wplace T wo x s1 < rplace T wo x (obsat (areads d) x)).
            { destruct (orig_spec p N T wo W Ad x Ix d Id Rdd) as [_ Spd]. unfold rplace.
              destruct (obsat (areads d) x) as [w1|] eqn:Od.
              2:{ destruct (head_index wo x w0 Nx) as [_ H0]. lia. }
              destruct Spd as [Iw1 [_ Sh1]]. destruct (next_index p N T wo Ad x Ix w1 w0 Iw1 Nx) as [_ Id1].
              destruct (orig T (Some w1) x) as [s2|].
              2:{ pose proof (Sh1 s1 I1 R1). lia. }
              destruct Sh1 as (I2 & R2 & _ & Nb).
              assert (index s1 (wo x) <= index s2 (wo x)).
              { destruct (le_lt_dec (index s1 (wo x)) (index s2 (wo x))) as [|Q]; auto. pose proof (Nb s1 I1 R1 Q). lia. }
              destruct (Nat.eq_dec (index s1 (wo x)) (index s2 (wo x))) as [Q|Q].
              - apply index_inj in Q; auto. subst s2. lia.
              - assert (index s1 (filter (real T) (wo x)) < index s2 (filter (real T) (wo x))).
                { apply index_filter_mono; auto; [exact (O_nodup p N T wo Ad x Ix)|lia]. }
                unfold wplace. lia. }
            intros Cxd. split; auto. split; auto. split; [exact Cxd|].
            exists x, (wplace T wo x s1), (rplace T wo x (obsat (areads d) x)), true, false.
            split; auto. split; [apply it_r; exact Rdd|]. auto. }
        assert (Chain : d = c \/ comp_ p N T wo (aid c) (aid d)).
        { destruct Cd as [->|(Lt & _)]; [left; reflexivity|right].
          apply (writes_before p N T wo Ad x Ix (erel (com p N T wo))) with (w := s1) (w' := w0); auto.
          - intros i j H. unfold erel, com, comedges. apply in_or_app. left. apply in_flat_map. exists x. split; auto.
            apply in_or_app. left. exact H.
          - exact (writer_uniq _ _ Wfa x s1 c Ic Jc).
          - exact (writer_uniq _ _ Wfa x w0 d Id Jd). }
        destruct (Nat.eq_dec (actx d) (actx a)) as [Ed|Ed].
        + (* a's own context wrote back what c wrote *)
          destruct Cd as [->|(Lt & Rdd & Cdd0)]; [contradiction|].
          pose proof (Cdd0 ltac:(congruence)) as Cdd.
          assert (Ld : aslot d < aslot a).
          { destruct (lt_eq_lt_dec (aslot d) (aslot a)) as [[Q|Q]|Q]; auto; exfalso.
            - apply Nda. apply (acc_slot_eq p N T wo Ad); auto.
            - destruct Ord as (_ & _ & _ & Ac & _). apply (Ac x Ix (aid d)).
              refine (t_trans _ _ _ _ _ (t_step _ _ _ _ _) (t_step _ _ (aid a) _ _)).
              + unfold erel, celledges. rewrite !in_app_iff. right. right. left. apply in_flat_map. exists a.
                split; [apply (on_cell p N T); auto|]. rewrite Ob, (writer_uniq _ _ Wfa x w0 d Id Jd).
                destruct (Nat.eqb_spec (aid d) (aid a)) as [Q9|_]; [destruct Nda; apply (same_aid _ _ Wfa); auto|left; reflexivity].
              + unfold erel, celledges. rewrite !in_app_iff. right. right. right. left.
                apply in_flat_map. exists a. split; [apply (on_cell p N T); auto|]. apply in_flat_map. exists d.
                split; [apply (on_cell p N T); auto|]. rewrite Ed, Nat.eqb_refl.
                destruct (Nat.ltb_spec (aslot a) (aslot d)); [|lia]. left. reflexivity. }
          pose proof (aid_le_write p N T wo W Ad d x w0 Id Jd) as Ldw.
          assert (Pd : inP_ d).
          { split; [exact Id|]. split; [lia|]. intros h Ih Lh. rewrite Ed. apply (Ha h); [rewrite <- Ed; exact Ih|lia]. }
          apply (t_trans _ _ _ (aid d)).
          * apply step_step2. apply (cf_path p N T wo W Bd Ad tau Mb c d s1 (aid d) Pc Pd); [| |exact Cdd].
            -- apply (happened_nonsink c x s1 Ic Jc). lia.
            -- apply (happened_nonsink d x w0 Id Jd). lia.
          * apply (t_trans _ _ _ (aid a)); [|exact Out]. apply t_step. right. exists d, a. auto 10.
        + assert (Rda : erel (com p N T wo) (aid d) (aid a)).
          { unfold erel, com, comedges. apply in_or_app. right. unfold edges6.
            apply in_flat_map. exists a. split; auto. apply in_flat_map. exists w0. split.
            - destruct (acc_of p N T a Ia) as (e & _ & Ma). destruct (fields T _ _ _ Ma) as (_ & _ & _ & _ & Ra_ & _ & Pu_).
              rewrite Pu_. apply add_in. right. apply in_flat_map. exists (x, Some w0). split; [apply obsat_in; exact Ob|].
              cbn [snd]. destruct (write_facts p N T wo W Ad d x w0 Id Jd) as [(q & Hq & Pq & _) _].
              unfold own. rewrite Hq, Pq. destruct (Nat.eqb_spec (actx d) (actx a)); [contradiction|]. left. reflexivity.
            - assert (Wv : writer_any (accs p N T) w0 = Some (aid d)) by exact (writer_any_of p N T R Fin d x w0 Id Jd).
              cbv beta. rewrite Wv.
              destruct (Nat.eqb_spec (aid d) (aid a)) as [Q9|_]; [|left; reflexivity].
              destruct Nda. apply (same_aid _ _ Wfa); auto. }
          apply CompC. destruct Chain as [<-|Chain]; [apply t_step; exact Rda|].
          exact (t_trans _ _ _ _ _ Chain (t_step _ _ _ _ Rda)). }
    destruct Uc as [->|Uc]; [exact Ca|exact (t_trans _ _ _ _ _ Uc Ca)].
Qed.

Lemma succ_any : forall w tu tv, cf p N T wo a w tu tv -> aid w < tau -> sinkb p N T tau w = false ->
  clos_trans nat step2 (aid a) (aid w) /\
  (forall u tu0 tv0, inP_ u -> cf p N T wo u a tu0 tv0 -> clos_trans nat step2 (aid u) (aid w)).
Proof.
  intros w tu tv C L S9. destruct (Hsucc w tu tv C L S9) as (d & tu' & tv' & Cd & Ld & Bd_ & Path).
  assert (Ext : forall i, clos_trans nat step2 i (aid d) -> clos_trans nat step2 i (aid w)).
  { intros i H. apply clos_rt_rtn1 in Path. clear -Path H. induction Path as [|y z S_ _ IH]; [exact H|].
    exact (t_trans _ _ _ _ _ IH (step_step2 _ _ (t_step _ _ _ _ S_))). }
  split; [apply Ext; exact (a_between_succ d tu' tv' Cd Bd_)|].
  intros u tu0 tv0 Pu Cu. apply Ext. exact (into u d tu0 tv0 tu' tv' Pu Cu Cd Bd_).
Qed.

(* ---------- the edges with a ---------- *)
Lemma a_run : forall b, In b [a] -> In b A /\ aid b = tau /\ below_hole p N T tau (actx b) (aslot b).
Proof. intros b [<-|[]]. auto. Qed.
Definition PNa : list (nat * node) := PNx p N T tau [a].
Definition nsa : list nat := nsx p N T tau [a].
Definition Ea : list (nat * nat) := edges p N T wo tau PNa nsa.
Notation E0 := (E_ p N T wo tau).
Lemma PNa_PN : forall i n, In (i, n) PNa -> i <> aid a -> In (i, n) PN_.
Proof. intros i n [H|H] Ne; [injection H as <- <-; contradiction|exact H]. Qed.
Lemma PN_not_a : forall i n, In (i, n) PN_ -> i <> aid a.
Proof.
  intros i n H ->. destruct (PN_inv p N T tau (aid a) n H) as [(b & -> & Pb & E)|(c & g & _ & _ & L)].
  - pose proof (proj1 (proj2 Pb)). lia.
  - lia.
Qed.
Definition ida_node : forall i n m, In (i, n) PNa -> In (i, m) PNa -> n = m := idx_node p N T wo W Ad tau [a] a_run.
(* nothing comes after a in programme order among the nodes *)
Lemma a_last : forall j m, In (j, m) PNa -> ~ po_ (NA a) m.
Proof.
  intros j m H [Ec L]. cbn [nc nk] in Ec, L.
  destruct (acc_eval p N T W a Ia) as (e & Ie & Se & _).
  assert (C : complete_at p N T tau (actx a) e).
  { rewrite Ec. apply (complx p N T wo W Ad tau [a] a_run j m e H); [rewrite <- Ec; exact Ie|lia]. }
  destruct (done_access p N T wo W Ad tau a e Ia Ie Se C) as [Q _]. lia.
Qed.
(* a path of programme order and guards into a guard before a comes down to a step into a *)
Lemma S_then_po : forall x i j G, In x A -> S__ i (NA x) j G -> isG G -> po_ G (NA a) -> step2 (aid x) (aid a).
Proof.
  intros x i j G Ix (Hn & Hm & H) (c & k & ->) Pa.
  destruct H as [P|(g & G0 & g' & G' & I1 & I2 & K1 & K2 & A1 & Le & B1 & _)].
  - right. exists x, a. destruct (po_tr_ _ _ _ P Pa) as [Ec L]. auto 10.
  - assert (Q : po_ G' (NA a)) by (destruct B1 as [->|B1]; [exact Pa|exact (po_tr_ _ _ _ B1 Pa)]).
    destruct K1 as (c1 & k1 & ->). destruct K2 as (c2 & k2 & ->). destruct A1 as [|A1]; [discriminate|].
    left. left. right. exists x, a. split; auto. split; auto. split; auto. split; auto.
    destruct (PN_inv p N T tau g _ I1) as [(z & Qz & _)|(c9 & e & Qz & Gd & _)]; [discriminate|]. injection Qz as -> ->.
    destruct (PN_inv p N T tau g' _ I2) as [(z & Qz & _)|(d9 & e' & Qz & Gd' & _)]; [discriminate|]. injection Qz as -> ->.
    destruct A1 as [C1 L1], Q as [C2 L2]. cbn [nc nk] in C1, L1, C2, L2.
    exists e, e', g, g'. rewrite C1, <- C2. auto 10.
Qed.
Lemma Ea_cycle_free : acyclic Ea.
Proof.
  intros i0 H.
  destruct (through_vertex (erel Ea) (erel E0) (aid a)) with (x := i0) as [(y & C)|(w0 & y & Out_ & Mid & In_)]; auto.
  - intros i j H1 Ni Nj. unfold erel, Ea, edges in H1. apply filter_In in H1. destruct H1 as [H1 Hm]. cbn [fst snd] in Hm.
    apply andb_true_iff in Hm. destruct Hm as [Mi Mj]. apply memn_in in Mi, Mj.
    destruct Mi as [Q|Mi]; [congruence|]. destruct Mj as [Q|Mj]; [congruence|].
    unfold erel, E_, edges. apply filter_In. split; [|cbn [fst snd]; apply andb_true_iff; split; apply memn_in; assumption].
    apply in_app_iff in H1. apply in_or_app. destruct H1 as [H1|H1]; [left; exact H1|right].
    apply in_app_iff in H1. apply in_or_app. destruct H1 as [H1|H1]; [left|right; exact H1].
    unfold polP in H1 |- *. apply in_flat_map in H1. destruct H1 as ((i1, n1) & I1 & H1).
    apply in_flat_map in H1. destruct H1 as ((j1, n2) & I2 & H1). cbn [fst snd] in H1.
    destruct (Nat.eqb (nc n1) (nc n2) && Nat.ltb (nk n1) (nk n2)) eqn:Q; [|destruct H1]. destruct H1 as [H1|[]].
    injection H1 as -> ->. apply in_flat_map. exists (i, n1). split; [exact (PNa_PN i n1 I1 Ni)|].
    apply in_flat_map. exists (j, n2). split; [exact (PNa_PN j n2 I2 Nj)|]. cbn [fst snd]. rewrite Q. left. reflexivity.
  - intros i j H1. destruct (E_ends p N T wo tau i j H1) as [I J]. apply ns_lt in I, J. lia.
  - exact (E_acyclic p N T wo W CF Bd Ad tau Mb y C).
  - (* a cycle through a *)
    assert (Out2 : exists tu tv w, cf p N T wo a w tu tv /\ inP_ w /\ aid w = w0 /\ sinkb p N T tau w = false).
    { unfold erel, Ea, edges in Out_. apply filter_In in Out_. destruct Out_ as [H1 Hm]. cbn [fst snd] in Hm.
      apply andb_true_iff in Hm. destruct Hm as [_ Mw]. apply memn_in in Mw.
      apply in_app_iff in H1. destruct H1 as [H1|H1]; [|apply in_app_iff in H1; destruct H1 as [H1|H1]].
      - apply (cfl_spec p N T wo R Fin) in H1. destruct H1 as (u & v & tu & tv & C & Eu & Ev).
        pose proof C as (Iu & Iv & Nc & _). assert (u = a) by (apply (same_aid _ _ Wfa); auto). subst u.
        destruct Mw as [Q|Mw]; [exfalso; assert (v = a) by (apply (same_aid _ _ Wfa); auto; congruence); subst v; congruence|].
        destruct (ns_PN p N T tau w0 Mw) as (n & Hn). destruct (acc_id p N T wo W Ad tau v w0 n Iv Ev Hn) as [_ Pv].
        exists tu, tv, v. split; auto. split; auto. split; auto. apply (ns_nonsink p N T tau v Pv). rewrite Ev. exact Mw.
      - exfalso. unfold polP in H1. apply in_flat_map in H1. destruct H1 as ((i1, n1) & I1 & H1).
        apply in_flat_map in H1. destruct H1 as ((j1, n2) & I2 & H1). cbn [fst snd] in H1.
        destruct (Nat.eqb_spec (nc n1) (nc n2)) as [Ec9|]; cbn [andb] in H1; [|destruct H1].
        destruct (Nat.ltb_spec (nk n1) (nk n2)) as [Lk9|]; [|destruct H1]. destruct H1 as [H1|[]]. injection H1 as -> ->.
        assert (n1 = NA a) by (apply (ida_node (aid a)); [exact I1|left; reflexivity]). subst n1.
        exact (a_last w0 n2 I2 (conj Ec9 Lk9)).
      - exfalso. unfold nontime in H1. apply in_flat_map in H1. destruct H1 as ((i1, n1) & I1 & H1).
        apply in_flat_map in H1. destruct H1 as ((j1, n2) & I2 & H1). cbn [fst snd] in H1.
        destruct n1 as [|c k]; [destruct H1|]. destruct n2 as [|d l]; [destruct H1|].
        destruct (Nat.ltb_spec i1 j1); [|destruct H1]. destruct H1 as [H1|[]]. injection H1 as -> ->.
        exact (PN_not_a _ _ I1 eq_refl). }
    destruct Out2 as (tu' & tv' & w & Cw & Pw & <- & Sw).
    pose proof (proj1 (proj2 Pw)) as Lw.
    destruct (succ_any w tu' tv' Cw Lw Sw) as [Step_aw Into_w].
    apply (step2_acyclic (aid w)).
    (* from w along the other edges to y *)
    assert (Path : forall x y9, clos_trans nat (erel E0) x y9 -> (exists q, In (y9, q) PN_) /\
             forall n m, In (x, n) PN_ -> In (y9, m) PN_ -> reachn p N T wo tau x n y9 m).
    { intros x y9 H9. induction H9 as [x y9 H9|x z y9 H1 [(qz & Hz) I1] H2 [Ey I2]].
      - split; [apply (ns_PN p N T tau); exact (proj2 (E_ends p N T wo tau x y9 H9))|]. intros n m Hn Hm.
        exact (edge_reach p N T wo W Bd Ad tau Mb x y9 n m H9 Hn Hm).
      - split; auto. intros n m Hn Hm. exact (reach_tr p N T wo W Ad tau x n z qz y9 m Hz (I1 n qz Hn Hz) (I2 qz m Hz Hm)). }
    assert (Acc : forall u, In u A -> forall n m, n = NA w -> m = NA u -> reachn p N T wo tau (aid w) n (aid u) m ->
              In (aid w, NA w) PN_ -> In (aid u, NA u) PN_ -> clos_trans nat step2 (aid w) (aid u)).
    { intros u Iu n m -> -> [S9|(a1 & b1 & P1a & P1b & Na & C & Mb_)] Hw Hu.
      - apply t_step. apply (S_acc p N T wo tau w u (proj1 Pw) Iu) in S9. destruct S9 as [Q|Q]; [left; left; exact Q|right; exact Q].
      - assert (C2 : clos_trans nat step2 (aid w) (aid b1)).
        { destruct Na as [[E1 E2]|S9]; [rewrite <- E2; exact (step_step2 _ _ C)|].
          refine (t_trans _ _ _ _ _ (step_step2 _ _ (t_step _ _ _ _ _)) (step_step2 _ _ C)).
          exact (S_acc p N T wo tau w a1 (proj1 Pw) (proj1 P1a) S9). }
        destruct Mb_ as [[E1 E2]|S9]; [rewrite <- E2; exact C2|].
        refine (t_trans _ _ _ _ _ C2 (step_step2 _ _ (t_step _ _ _ _ _))).
        exact (S_acc p N T wo tau b1 u (proj1 P1b) Iu S9). }
    assert (Hw : In (aid w, NA w) PN_) by exact (PN_acc p N T tau w Pw).
    (* the last edge, into a *)
    unfold erel, Ea, edges in In_. apply filter_In in In_. destruct In_ as [H1 Hm]. cbn [fst snd] in Hm.
    apply andb_true_iff in Hm. destruct Hm as [My _]. apply memn_in in My.
    assert (Ny : y <> aid a).
    { destruct (clos_rt_rtn1 _ _ _ _ Mid) as [|z9 q9 Hq]; [apply PN_not_a in Hw; exact Hw|].
      destruct (E_ends p N T wo tau _ _ Hq) as [_ J]. apply ns_lt in J. lia. }
    destruct My as [Q|My]; [congruence|]. destruct (ns_PN p N T tau y My) as (ny & Hy).
    assert (Reach : y = aid w \/ clos_trans nat (erel E0) (aid w) y).
    { apply clos_rt_rtn1 in Mid. clear - Mid. induction Mid as [|y0 z0 H H2 IH]; [left; reflexivity|right].
      destruct IH as [->|IH]; [apply t_step; exact H|exact (t_trans _ _ _ _ _ IH (t_step _ _ _ _ H))]. }
    assert (Ry : y = aid w /\ ny = NA w \/ reachn p N T wo tau (aid w) (NA w) y ny).
    { destruct Reach as [->|Reach]; [left; split; auto; exact (ida_node (aid w) ny (NA w) (or_intror Hy) (or_intror Hw))|].
      right. exact (proj2 (Path _ _ Reach) (NA w) ny Hw Hy). }
    apply in_app_iff in H1. destruct H1 as [H1|H1]; [|apply in_app_iff in H1; destruct H1 as [H1|H1]].
    + apply (cfl_spec p N T wo R Fin) in H1. destruct H1 as (u & v & tu & tv & C & Eu & Ev).
      pose proof C as (Iu & Iv & _). assert (v = a) by (apply (same_aid _ _ Wfa); auto). subst v.
      destruct (acc_id p N T wo W Ad tau u y ny Iu Eu Hy) as [-> Pu].
      pose proof (Into_w u tu tv Pu C) as Uw.
      destruct Ry as [[E1 _]|Ry].
      * replace (aid w) with (aid u) at 1 by congruence. exact Uw.
      * rewrite <- Eu in Ry, Hy. exact (t_trans _ _ _ _ _ (Acc u Iu (NA w) (NA u) eq_refl eq_refl Ry Hw Hy) Uw).
    + unfold polP in H1. apply in_flat_map in H1. destruct H1 as ((i1, n1) & I1 & H1).
      apply in_flat_map in H1. destruct H1 as ((j1, n2) & I2 & H1). cbn [fst snd] in H1.
      destruct (Nat.eqb_spec (nc n1) (nc n2)) as [Ec9|]; cbn [andb] in H1; [|destruct H1].
      destruct (Nat.ltb_spec (nk n1) (nk n2)) as [Lk9|]; [|destruct H1]. destruct H1 as [H1|[]]. injection H1 as -> ->.
      assert (n2 = NA a) by (apply (ida_node (aid a)); [exact I2|left; reflexivity]). subst n2.
      assert (n1 = ny) by (apply (ida_node y); [exact I1|right; exact Hy]). subst n1.
      assert (Po1 : po_ ny (NA a)) by (split; [exact Ec9|exact Lk9]).
      apply (t_trans _ _ _ (aid a)); [|exact Step_aw].
      destruct (PN_inv p N T tau y ny Hy) as [(u & -> & Pu & Eu)|(c & g & Eg & _ & _)].
      * assert (S9 : clos_trans nat step2 (aid u) (aid a)).
        { apply t_step. right. destruct Po1 as [Ec L9]. exists u, a. split; [exact (proj1 Pu)|]. auto 10. }
        destruct Ry as [[_ E2]|Ry]; [injection E2 as <-; exact S9|].
        rewrite <- Eu in Ry, Hy. exact (t_trans _ _ _ _ _ (Acc u (proj1 Pu) (NA w) (NA u) eq_refl eq_refl Ry Hw Hy) S9).
      * assert (Gn : isG ny) by (rewrite Eg; eexists; eexists; reflexivity).
        destruct Ry as [[_ E2]|[S9|(a1 & b1 & P1a & P1b & Na & C & Mb_)]].
        -- rewrite Eg in E2. discriminate.
        -- apply t_step. exact (S_then_po w _ _ ny (proj1 Pw) S9 Gn Po1).
        -- assert (C2 : clos_trans nat step2 (aid w) (aid b1)).
           { destruct Na as [[E1 E2]|S9]; [injection E1 as ->; exact (step_step2 _ _ C)|].
             refine (t_trans _ _ _ _ _ (step_step2 _ _ (t_step _ _ _ _ _)) (step_step2 _ _ C)).
             exact (S_acc p N T wo tau w a1 (proj1 Pw) (proj1 P1a) S9). }
           destruct Mb_ as [[E1 _]|S9]; [rewrite <- E1 in Eg; discriminate|].
           exact (t_trans _ _ _ _ _ C2 (t_step _ _ _ _ (S_then_po b1 _ _ ny (proj1 P1b) S9 Gn Po1))).
    + exfalso. unfold nontime in H1. apply in_flat_map in H1. destruct H1 as ((i1, n1) & I1 & H1).
      apply in_flat_map in H1. destruct H1 as ((j1, n2) & I2 & H1). cbn [fst snd] in H1.
      destruct n1 as [|c k]; [destruct H1|]. destruct n2 as [|d l]; [destruct H1|].
      destruct (Nat.ltb_spec i1 j1); [|destruct H1]. destruct H1 as [H1|[]]. injection H1 as -> ->.
      exact (PN_not_a _ _ I2 eq_refl).
Qed.
Theorem P_order_plus : exists L,
  NoDup (map (fun n => (nc n, nk n)) L) /\
  (forall n, In n L -> okn p N T n) /\
  (forall h n t, L = h ++ n :: t -> forall j, j < nk n -> sync p N T (nc n) j ->
     exists m, In m h /\ nc m = nc n /\ nk m = j) /\
  (forall h b t x, L = h ++ NA b :: t -> reads b x -> M T (accof h) x = osym T (areads b) x) /\
  (forall b, In (NA b) L <-> inP_ b \/ b = a) /\
  (forall c k, In (NG c k) L <-> exists g, guard_at p N T c k g /\ g < tau) /\
  (forall h t c k d j g g', L = h ++ NG c k :: t -> guard_at p N T c k g -> guard_at p N T d j g' -> g' < g ->
     In (NG d j) h).
Proof.
  assert (Nd1 : NoDup (map aid [a])) by (constructor; [intros []|constructor]).
  assert (Pred : forall b u tu, In b [a] -> cf p N T wo u b tu (aid b) -> tu < tau -> aid u < tau ->
                   ~ between p N T u -> hb_ p N T u b).
  { intros b u tu [<-|[]] C L1 L2 Nb. exact (Hpred u tu (aid a) C ltac:(lia) ltac:(lia) L2 Nb). }
  assert (Snk : forall b u tu tv, In b [a] -> cf p N T wo u b tu tv -> aid u < tau -> sinkb p N T tau u = true -> False).
  { intros b u tu tv [<-|[]]. exact (Hsink u tu tv). }
  destruct (P_order_ahead p N T wo W Bd Ad tau Mb [a] a_run Nd1 Ea_cycle_free Pred Snk)
    as (L & Nd & Ok & Po & Rd & Mem & Gin & Gord & _).
  assert (MemA : forall b, In (NA b) L <-> inP_ b \/ b = a).
  { intros b. rewrite Mem. cbn [In]. intuition auto. }
  exists L. exact (conj Nd (conj Ok (conj Po (conj Rd (conj MemA (conj Gin Gord)))))).
Qed.
End Main.
End WithInit.
