(* H_two of RunsRace.v: where a has no violating partner that is not between guards, the premises of
   ReplayOrderExtended.P_order_plus hold. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended RunsRace.
Import ListNotations.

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
Hypothesis NoP : forall w, In w A -> partner p N T wo tau a w = false.

(* a is at its context's hole: no guard() after it has happened *)
Lemma not_hb_a : forall w, aid w < tau -> In w A -> ~ hb_ p N T a w.
Proof.
  intros w Lw Iw H. pose proof (hb_aid p N T W R Fin a w H). lia.
Qed.
(* what a restricted conflict with an access not between guards gives *)
Lemma ordered_before : forall w tu tv, In w A -> aid w < tau -> ~ between p N T w ->
  (cf p N T wo a w tu tv \/ cf p N T wo w a tu tv) -> tu <= tau -> tv <= tau -> hb_ p N T w a.
Proof.
  intros w tu tv Iw Lw Nb C L1 L2. pose proof (NoP w Iw) as Q. unfold partner in Q.
  assert (Cl : clash p N T wo tau a w = true).
  { apply (clash_spec p N T wo Ad tau a w Ia Iw). exists tu, tv. auto. }
  rewrite Cl, (proj2 (Nat.ltb_lt _ _) Lw) in Q.
  destruct (hbb p N T w a) eqn:H1; [apply (hbb_spec p N T w a Iw Ia); exact H1|].
  destruct (hbb p N T a w) eqn:H2.
  { exfalso. apply (not_hb_a w Lw Iw). apply (hbb_spec p N T a w Ia Iw). exact H2. }
  destruct (betb p N T w) eqn:Bw; [|discriminate]. apply (betb_spec p N T Bd) in Bw. contradiction.
Qed.

(* ---------- places ---------- *)
Lemma wplace_inj : forall x s s', In s (wo x) -> In s' (wo x) -> real T s = true -> real T s' = true ->
  wplace T wo x s = wplace T wo x s' -> s = s'.
Proof.
  intros x s s' I I' Re Re' E. unfold wplace in E.
  apply (index_inj (filter (real T) (wo x))); [apply filter_In; auto|apply filter_In; auto|lia].
Qed.
(* the real write a joint access that stores observed stands before it, with nothing real between *)
Lemma cas_place : forall x u s, In x (tcells A) -> In u A -> reads u x -> In (x, s) (awrites u) -> real T s = true ->
  rplace T wo x (obsat (areads u) x) < wplace T wo x s /\
  forall s9, In s9 (wo x) -> real T s9 = true -> s9 <> s -> rplace T wo x (obsat (areads u) x) < wplace T wo x s9 ->
    wplace T wo x s < wplace T wo x s9.
Proof.
  intros x u s Ix Iu Ru Ju Re.
  pose proof (atomic_next p N T wo Ad x Ix u s Iu Ru Ju) as Nx.
  destruct (orig_spec p N T wo W Ad x Ix u Iu Ru) as [_ Sp].
  assert (Is : In s (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  assert (Fm : forall s1 s2, In s1 (wo x) -> In s2 (wo x) -> real T s1 = true -> real T s2 = true ->
             index s1 (wo x) < index s2 (wo x) -> wplace T wo x s1 < wplace T wo x s2).
  { intros s1 s2 I1 I2 R1 R2 L. unfold wplace.
    assert (index s1 (filter (real T) (wo x)) < index s2 (filter (real T) (wo x))); [|lia].
    apply index_filter_mono; auto. exact (O_nodup p N T wo Ad x Ix). }
  unfold rplace. destruct (obsat (areads u) x) as [w|] eqn:Ob.
  2:{ change (orig T None x) with (@None wid). split; [unfold wplace; lia|]. intros s9 I9 R9 N9 _.
      destruct (head_index wo x s Nx) as [_ H0]. apply Fm; auto.
      destruct (Nat.eq_dec (index s9 (wo x)) 0) as [Q|]; [|lia].
      exfalso. apply N9. apply (index_inj (wo x)); auto. congruence. }
  destruct Sp as [Iw [_ Sh]]. destruct (next_index p N T wo Ad x Ix w s Iw Nx) as [_ Id].
  destruct (orig T (Some w) x) as [s0|].
  2:{ split; [unfold wplace; lia|]. intros s9 I9 R9 N9 _. apply Fm; auto. pose proof (Sh s9 I9 R9).
      destruct (Nat.eq_dec (index s9 (wo x)) (index s (wo x))) as [Q|]; [|lia].
      exfalso. apply N9. apply (index_inj (wo x)); auto. }
  destruct Sh as (I0 & R0 & Le & Nb). split.
  - pose proof (Fm s0 s I0 Is R0 Re ltac:(lia)). unfold wplace in *. lia.
  - intros s9 I9 R9 N9 L9.
    assert (L0 : index s0 (wo x) < index s9 (wo x)).
    { destruct (le_lt_dec (index s9 (wo x)) (index s0 (wo x))) as [Q|]; auto. exfalso.
      destruct (Nat.eq_dec (index s9 (wo x)) (index s0 (wo x))) as [E|Ne].
      - apply index_inj in E; auto. subst s9. lia.
      - pose proof (Fm s9 s0 I9 I0 R9 R0 ltac:(lia)). lia. }
    pose proof (Nb s9 I9 R9 L0). apply Fm; auto.
    destruct (Nat.eq_dec (index s9 (wo x)) (index s (wo x))) as [Q|]; [|lia].
    exfalso. apply N9. apply (index_inj (wo x)); auto.
Qed.
(* two joint accesses that both store do not observe the same original write *)
Lemma cas_two : forall x u v s s', In x (tcells A) -> In u A -> In v A -> reads u x -> reads v x ->
  In (x, s) (awrites u) -> In (x, s') (awrites v) -> real T s = true -> real T s' = true ->
  rplace T wo x (obsat (areads u) x) = rplace T wo x (obsat (areads v) x) -> u = v.
Proof.
  intros x u v s s' Ix Iu Iv Ru Rv Ju Jv Re Re' E.
  destruct (cas_place x u s Ix Iu Ru Ju Re) as [Lu Nu]. destruct (cas_place x v s' Ix Iv Rv Jv Re') as [Lv Nv].
  assert (Is : In s (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  assert (Is' : In s' (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  destruct (Nat.eq_dec s s') as [Es|Ne].
  - subst s'. apply (same_aid _ _ Wfa); auto.
    pose proof (writer_uniq _ _ Wfa x s u Iu Ju). pose proof (writer_uniq _ _ Wfa x s v Iv Jv). congruence.
  - exfalso. pose proof (Nu s' Is' Re' (not_eq_sym Ne) ltac:(rewrite E; exact Lv)).
    pose proof (Nv s Is Re Ne ltac:(rewrite <- E; exact Lu)). lia.
Qed.
Lemma rplace_odd : forall x o, exists k, rplace T wo x o = 2 * k + 1.
Proof.
  intros x o. unfold rplace, wplace. destruct (orig T o x) as [s|]; [|exists 0; reflexivity].
  exists (S (index s (filter (real T) (wo x)))). lia.
Qed.
(* what stands after a place has, behind the load, a real write there or later *)
Lemma read_after : forall x w q, In x (tcells A) -> In w A -> reads w x -> 1 < q -> q < rplace T wo x (obsat (areads w) x) ->
  exists s d, In d A /\ In (x, s) (awrites d) /\ real T s = true /\ s < aid w /\
    q <= wplace T wo x s /\ rplace T wo x (obsat (areads w) x) = S (wplace T wo x s).
Proof.
  intros x w q Ix Iw Rw Lq L. unfold rplace in L |- *. destruct (orig_spec p N T wo W Ad x Ix w Iw Rw) as [_ Sp].
  destruct (obsat (areads w) x) as [o|] eqn:Ob.
  2:{ replace (orig T None x) with (@None wid) in L by (unfold orig; destruct (length T); reflexivity). cbn beta iota in L. lia. }
  destruct Sp as [Io _]. destruct (orig T (Some o) x) as [s|] eqn:Oq; [|lia].
  pose proof (orig_le p N T wo W Ad x Ix _ o s Io Oq) as Le. pose proof (reads_obs p N T wo Ad w x o Iw Ob) as Lo.
  destruct (orig_spec p N T wo W Ad x Ix w Iw Rw) as [_ Sp2]. rewrite Ob, Oq in Sp2. destruct Sp2 as [_ [_ (I1 & R1 & _)]].
  destruct (proj1 (O_in p N T wo Ad x Ix s) I1) as (d & Id & Jd).
  exists s, d. repeat split; auto; lia.
Qed.

Lemma pending_parts : forall u x s, In u A -> In (x, s) (awrites u) -> real T s = true -> tau <= s ->
  aid u < tau -> reads u x /\ (forall y q t wt, item T wo u y q t wt -> In (y, s) (awrites u) /\ reads u y).
Proof.
  intros u x s Iu J Re Ge Lu.
  destruct (cells_reads p N T wo Ad u x s Iu J ltac:(lia)) as (Ru & Cr & Cw). split; [exact Ru|].
  intros y q t wt H. inversion H as [Rd|s0 J0 R0]; subst.
  - split; [exact (Cr y Rd)|exact Rd].
  - destruct (Cw y t J0) as [-> Ry]. auto.
Qed.

(* ---------- the three ---------- *)
Lemma two_pred : forall u tu tv, cf p N T wo u a tu tv -> tu <= tau -> tv <= tau -> aid u < tau ->
  ~ between p N T u -> hb_ p N T u a.
Proof.
  intros u tu tv C L1 L2 Lu Nb. pose proof C as (Iu & _).
  exact (ordered_before u tu tv Iu Lu Nb (or_intror C) L1 L2).
Qed.
Lemma two_sink : forall u tu tv, cf p N T wo u a tu tv -> aid u < tau -> sinkb p N T tau u = true -> False.
Proof.
  intros u tu tv C Lu Sk. pose proof C as (Iu & _ & Nc & x & pu & pa & wu & wa & Hu & Hv & Lp & Or).
  unfold sinkb in Sk. apply andb_true_iff in Sk. destruct Sk as [Pe Nbu]. apply pendb_spec in Pe.
  destruct Pe as (y & s & J & Re & Ge).
  assert (Nb : ~ between p N T u).
  { intros H. apply (betb_spec p N T Bd) in H. rewrite H in Nbu. discriminate. }
  destruct (pending_parts u y s Iu J Re Ge Lu) as [_ Pp].
  destruct (Pp x pu tu wu Hu) as [Jx Rux].
  destruct (item_on p N T wo Ad x u _ _ _ Iu Hu) as [Ix _].
  destruct (cas_place x u s Ix Iu Rux Jx Re) as [Lr Nr].
  (* u is not ordered before a by guards: its store has yet to happen *)
  assert (Nhb : ~ hb_ p N T u a).
  { intros H. pose proof (hb_write p N T wo W Ad u a y s H J Re). lia. }
  (* a conflict of u's load with a, completed by tau, is therefore excluded *)
  assert (No : forall qa ta wt, item T wo a x qa ta wt -> ta <= tau ->
             rplace T wo x (obsat (areads u) x) < qa -> wt = true -> False).
  { intros qa ta wt Ha_ Lt Lq ->. apply Nhb. apply (two_pred u (aid u) ta); auto; [|lia].
    split; auto. split; auto. split; auto. exists x, (rplace T wo x (obsat (areads u) x)), qa, false, true.
    split; [apply it_r; exact Rux|]. auto. }
  (* a real write that has happened, after u's place: then u is between guards *)
  assert (Later : forall s9 d, In d A -> In (x, s9) (awrites d) -> real T s9 = true -> s9 < tau ->
             wplace T wo x s < wplace T wo x s9 -> False).
  { intros s9 d Id Jd R9 L9 Lpl. apply Nb.
    assert (Pz : inPr p N T tau u \/ True) by auto. clear Pz.
    (* u is at or below its hole, or else not between guards either way *)
    assert (Cud : cf p N T wo u d (aid u) s9).
    { split; auto. split; auto. split.
      - intros Ec. assert (Nud : d <> u) by (intros ->; pose proof (wf_one _ _ Wfa u x s s9 Iu Jx Jd); lia).
        pose proof (cell_po p N T wo W Ad x d u _ _ _ _ _ _ Id Iu Ec (not_eq_sym Nud)
                      (it_w T wo u x s Jx Re) (it_w T wo d x s9 Jd R9) Lpl eq_refl) as Po_.
        destruct (acc_eval p N T W u Iu) as (eu & Ieu & Seu & _). destruct (acc_of p N T d Id) as (ed & (_ & Ied) & Md).
        destruct (fields T _ _ _ Md) as (_ & _ & _ & Sd & _ & Wd & _).
        rewrite <- Ec in Ied.
        assert (Ed : esp ed = Some s9).
        { rewrite Wd in Jd. destruct (esp ed) as [s0|]; [|destruct Jd]. apply in_map_iff in Jd. destruct Jd as (z & Q & _).
          injection Q as _ Q. rewrite Q. reflexivity. }
        destruct (acc_of p N T u Iu) as (eu2 & (_ & Ieu2) & Mu). destruct (fields T _ _ _ Mu) as (Acu & _ & _ & Su & _ & Wu & _).
        assert (Es : esp eu2 = Some s).
        { rewrite Wu in Jx. destruct (esp eu2) as [s0|]; [|destruct Jx]. apply in_map_iff in Jx. destruct Jx as (z & Q & _).
          injection Q as _ Q. rewrite Q. reflexivity. }
        assert (Ti : tiedb (ei eu2) (ei ed) = true).
        { assert (Cz : In x (icells (ei eu2))).
          { rewrite Wu, Es in Jx. apply in_map_iff in Jx. destruct Jx as (z & Q & I9). injection Q as <-. exact I9. }
          assert (Cb : In x (icells (ei ed))).
          { rewrite Wd, Ed in Jd. apply in_map_iff in Jd. destruct Jd as (z & Q & I9). injection Q as <-. exact I9. }
          apply tied_b. apply (tied_cell _ _ x); assumption. }
        pose proof (tied_order p N T W R Fin (actx u) ed eu2 s9 Ied Ieu2 ltac:(lia) Ti (sp_in ed s9 Ed)) as H.
        unfold happened, trunc, cut in H. cbn [ei elp esp eok] in H. rewrite Es in H.
        destruct (Nat.ltb_spec s s9); [lia|].
        assert (Cz : is_cas (ei eu2) = true).
        { destruct (elp eu2) as [l|] eqn:El; [exact (cas_of p N T (actx u) eu2 l s Ieu2 El Es)|].
          destruct (fields T _ _ _ Mu) as (_ & Fu & _). unfold first_part in Fu. rewrite El, Es in Fu. injection Fu as Fu. lia. }
        destruct (stored p N T W R Fin (actx u) eu2 s Ieu2 Cz Es) as (qs & l0 & Hs & Ks & _).
        unfold real in Re. rewrite Hs, Ks in Re. destruct (ei eu2); try discriminate Cz.
        cbn [isSome] in H. rewrite Re in H. cbn in H. rewrite andb_false_r in H. discriminate.
      - exists x, (rplace T wo x (obsat (areads u) x)), (wplace T wo x s9), false, true.
        split; [apply it_r; exact Rux|]. split; [apply it_w; auto|]. split; [lia|reflexivity]. }
    destruct (betb p N T u && betb p N T d) eqn:Q.
    { apply andb_true_iff in Q. destruct Q as [Q _]. apply (betb_spec p N T Bd). exact Q. }
    exfalso. assert (Nbb : ~ (between p N T u /\ between p N T d)).
    { intros [B1 B2]. apply (betb_spec p N T Bd) in B1, B2. rewrite B1, B2 in Q. discriminate. }
    pose proof (Mb u d (aid u) s9 Cud Lu L9 Nbb) as H.
    pose proof (hb_write p N T wo W Ad u d y s H J Re).
    pose proof (aid_le_write p N T wo W Ad d x s9 Id Jd). lia. }
  (* a's place, at or after u's load *)
  assert (Ur : rplace T wo x (obsat (areads u) x) < pa).
  { inversion Hu as [Rd|s0 J0 R0]; subst; [exact Lp|].
    assert (tu = s) by exact (wf_one _ _ Wfa u x tu s Iu J0 Jx). subst tu. lia. }
  inversion Hv as [Ra|sa Ja Rea]; subst pa wa.
  - (* a loads: it observed a write after u's place *)
    assert (wu = true) by (rewrite orb_false_r in Or; exact Or). subst wu.
    inversion Hu as [|s0 J0 R0]; subst pu.
    assert (Etu : tu = s) by exact (wf_one _ _ Wfa u x tu s Iu J0 Jx). try rewrite Etu in *. replace s0 with s in Lp by congruence.
    destruct (read_after x a (wplace T wo x s) Ix Ia Ra ltac:(unfold wplace; lia) Lp) as (s9 & d & Id & Jd & R9 & L9 & Le9 & _).
    assert (s9 <> s) by lia.
    assert (I9 : In s9 (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
    assert (Is : In s (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
    apply (Later s9 d Id Jd R9 ltac:(lia)).
    destruct (Nat.eq_dec (wplace T wo x s9) (wplace T wo x s)) as [E|]; [|lia].
    apply wplace_inj in E; auto. contradiction.
  - (* a stores *)
    try match goal with H9 : sa = ?v |- _ => subst v end.
    destruct (le_lt_dec sa tau) as [Lsa|Gsa].
    { exact (No _ sa true (it_w T wo a x sa Ja Rea) Lsa Ur eq_refl). }
    (* its store has yet to happen too: a is a joint access, and has loaded *)
    destruct (cells_reads p N T wo Ad a x sa Ia Ja ltac:(lia)) as (Ra & _ & _).
    destruct (cas_place x a sa Ix Ia Ra Ja Rea) as [Lra Nra].
    destruct (lt_eq_lt_dec (rplace T wo x (obsat (areads u) x)) (rplace T wo x (obsat (areads a) x))) as [[Q|Q]|Q].
    + (* a observed a later write than u did *)
      destruct (rplace_odd x (obsat (areads u) x)) as (ku & Eu). destruct (rplace_odd x (obsat (areads a) x)) as (ka & Ea).
      destruct (read_after x a (S (rplace T wo x (obsat (areads u) x))) Ix Ia Ra ltac:(lia) ltac:(lia))
        as (s9 & d & Id & Jd & R9 & L9 & Le9 & E9).
      assert (I9 : In s9 (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
      assert (N9 : s9 <> s) by lia.
      apply (Later s9 d Id Jd R9 ltac:(lia)). apply (Nr s9 I9 R9 N9). lia.
    + assert (u = a) by exact (cas_two x u a s sa Ix Iu Ia Rux Ra Jx Ja Re Rea Q). subst u. lia.
    + (* u observed a later write than a did: it has happened, and stands after a's store *)
      assert (Is : In s (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
      assert (Isa : In sa (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
      exfalso. assert (wplace T wo x sa < rplace T wo x (obsat (areads u) x)).
      { destruct (rplace_odd x (obsat (areads u) x)) as (ku & Eu). destruct (rplace_odd x (obsat (areads a) x)) as (ka & Ea).
        destruct (read_after x u (S (rplace T wo x (obsat (areads a) x))) Ix Iu Rux ltac:(lia) ltac:(lia))
          as (s9 & d & Id & Jd & R9 & L9 & Le9 & E9).
        assert (I9 : In s9 (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
        assert (N9 : s9 <> sa) by lia.
        pose proof (Nra s9 I9 R9 N9 ltac:(lia)). lia. }
      lia.
Qed.
Lemma two_succ : forall w tu tv, cf p N T wo a w tu tv -> aid w < tau -> sinkb p N T tau w = false ->
  exists d tu' tv', cf p N T wo a d tu' tv' /\ aid d < tau /\ between p N T d /\
    clos_refl_trans nat (step p N T wo tau) (aid d) (aid w).
Proof.
  intros w tu tv C Lw Sw. pose proof C as (_ & Iw & Nc & x & pa & pw & wa & ww & Ha_ & Hw & Lp & Or).
  destruct (betb p N T w) eqn:Bw.
  { exists w, tu, tv. apply (betb_spec p N T Bd) in Bw. split; auto. split; auto. split; auto. apply rt_refl. }
  assert (Nbw : ~ between p N T w) by (intros H; apply (betb_spec p N T Bd) in H; congruence).
  (* w has no store yet to happen *)
  assert (Pw : forall y s, In (y, s) (awrites w) -> real T s = true -> s < tau).
  { intros y s J Re. destruct (lt_dec s tau) as [|Ge]; auto. exfalso. unfold sinkb in Sw. rewrite Bw in Sw.
    assert (pendb T tau w = true) by (apply pendb_spec; exists y, s; split; [exact J|split; [exact Re|lia]]).
    rewrite H in Sw. discriminate. }
  (* so no conflict of a with w is completed by tau: it would order w before a *)
  assert (No : forall t1 t2, cf p N T wo a w t1 t2 -> t1 <= tau -> t2 <= tau -> False).
  { intros t1 t2 C9 L1 L2. apply (cf_not_hb p N T wo W CF Ad a w t1 t2 C9).
    exact (ordered_before w t1 t2 Iw Lw Nbw (or_introl C9) L1 L2). }
  assert (Tw : tv <= tau).
  { inversion Hw as [Rd|s J Re]; subst; [lia|]. pose proof (Pw x tv J Re). lia. }
  destruct (le_lt_dec tu tau) as [Tu|Tu]; [destruct (No tu tv C Tu Tw)|].
  (* a's part in the conflict is a store yet to happen *)
  inversion Ha_ as [Rd|s Ja Rea]; subst pa wa tu; [lia|].
  destruct (item_on p N T wo Ad x a _ _ _ Ia Ha_) as [Ix _].
  destruct (cells_reads p N T wo Ad a x s Ia Ja ltac:(lia)) as (Ra & _ & _).
  destruct (cas_place x a s Ix Ia Ra Ja Rea) as [Lra Nra].
  assert (Ca : forall v (qv : nat) tv9 wv, In v A -> actx a <> actx v -> item T wo v x qv tv9 wv ->
             rplace T wo x (obsat (areads a) x) < qv -> wv = true -> cf p N T wo a v (aid a) tv9).
  { intros v qv tv9 wv Iv Nv H9 L9 ->. split; auto. split; auto. split; auto.
    exists x, (rplace T wo x (obsat (areads a) x)), qv, false, true. split; [apply it_r; exact Ra|]. auto. }
  inversion Hw as [Rw|sw Jw Rew]; subst pw ww tv.
  2:{ exfalso. apply (No (aid a) sw); [|lia|exact Tw].
      apply (Ca w (wplace T wo x sw) sw true Iw Nc (it_w T wo w x sw Jw Rew)); [lia|reflexivity]. }
  (* w loads a write made after a's store: its writer is between guards *)
  destruct (rplace_odd x (obsat (areads w) x)) as (kw & Ew).
  assert (Q2 : 1 < wplace T wo x s) by (unfold wplace; lia).
  destruct (read_after x w (wplace T wo x s) Ix Iw Rw Q2 Lp) as (s9 & d & Id & Jd & R9 & L9 & Le9 & E9).
  assert (I9 : In s9 (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  assert (Is : In s (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  assert (N9 : s9 <> s) by lia.
  assert (Lsd : wplace T wo x s < wplace T wo x s9).
  { destruct (Nat.eq_dec (wplace T wo x s9) (wplace T wo x s)) as [E|]; [|lia]. apply wplace_inj in E; auto. contradiction. }
  assert (Nda : d <> a) by (intros ->; pose proof (wf_one _ _ Wfa a x s9 s Ia Jd Ja); lia).
  assert (Cd : actx a <> actx d).
  { intros Ec. pose proof (cell_po p N T wo W Ad x d a _ _ _ _ _ _ Id Ia Ec (not_eq_sym Nda)
                  (it_w T wo a x s Ja Rea) (it_w T wo d x s9 Jd R9) Lsd eq_refl) as Po_.
    destruct (acc_eval p N T W a Ia) as (ea & Iea & Sea & Pea & _). destruct (acc_of p N T d Id) as (ed & (_ & Ied) & Md).
    destruct (fields T _ _ _ Md) as (_ & _ & _ & Sd & _ & Wd & _). rewrite <- Ec in Ied.
    assert (Ed : esp ed = Some s9).
    { rewrite Wd in Jd. destruct (esp ed) as [s0|]; [|destruct Jd]. apply in_map_iff in Jd. destruct Jd as (z & Q & _).
      injection Q as _ Q. rewrite Q. reflexivity. }
    destruct (acc_of p N T a Ia) as (ea2 & (_ & Iea2) & Ma). destruct (fields T _ _ _ Ma) as (_ & _ & _ & Sa & _ & Wa_ & _).
    assert (assert_ea : ea2 = ea) by (apply (outs_one p (actx a) T N); auto; congruence). subst ea2.
    assert (Ti : tiedb (ei ea) (ei ed) = true).
    { assert (Cz : In x (icells (ei ea))).
      { rewrite Wa_ in Ja. destruct (esp ea) as [s0|]; [|destruct Ja]. apply in_map_iff in Ja. destruct Ja as (z & Q & I8). injection Q as <-. exact I8. }
      assert (Cb : In x (icells (ei ed))).
      { rewrite Wd, Ed in Jd. apply in_map_iff in Jd. destruct Jd as (z & Q & I8). injection Q as <-. exact I8. }
      apply tied_b. apply (tied_cell _ _ x); assumption. }
    (* a's part at tau would have happened before d's store, which has *)
    pose proof (tied_order p N T W R Fin (actx a) ed ea s9 Ied Iea ltac:(lia) Ti (sp_in ed s9 Ed)) as H7.
    unfold happened, trunc, cut in H7. cbn [ei elp esp eok] in H7.
    assert (Cz : is_cas (ei ea) = true).
    { destruct (elp ea) as [l|] eqn:El.
      - destruct (esp ea) as [s0|] eqn:Es; [exact (cas_of p N T (actx a) ea l s0 Iea El Es)|].
        rewrite Wa_ in Ja. destruct Ja.
      - destruct (fields T _ _ _ Ma) as (_ & Fa & _). unfold first_part in Fa. rewrite El in Fa.
        rewrite Wa_ in Ja. rewrite Fa in Ja. apply in_map_iff in Ja. destruct Ja as (z & Q & _). injection Q as _ Q. lia. }
    destruct (ei ea); try discriminate Cz. apply andb_prop in H7. destruct H7 as [_ H7].
    assert (Es : esp ea = Some s).
    { rewrite Wa_ in Ja. destruct (esp ea) as [s0|]; [|destruct Ja]. apply in_map_iff in Ja. destruct Ja as (z & Q & _).
      injection Q as _ Q. rewrite Q. reflexivity. }
    rewrite Es in H7. destruct (Nat.ltb_spec s s9); [lia|]. cbn [isSome orb] in H7.
    destruct (stored p N T W R Fin (actx a) ea s Iea) as (qs & l0 & Hs & Ks & _); [|exact Es|].
    { destruct (elp ea) as [l|] eqn:El; [exact (cas_of p N T (actx a) ea l s Iea El Es)|].
      destruct (fields T _ _ _ Ma) as (_ & Fa & _). unfold first_part in Fa. rewrite El, Es in Fa. injection Fa as Fa. lia. }
    unfold real in Rea. rewrite Hs, Ks in Rea. rewrite Rea in H7. discriminate. }
  assert (Cad : cf p N T wo a d (aid a) s9).
  { apply (Ca d (wplace T wo x s9) s9 true Id Cd (it_w T wo d x s9 Jd R9)); [lia|reflexivity]. }
  assert (Ld : aid d < tau) by (pose proof (aid_le_write p N T wo W Ad d x s9 Id Jd); lia).
  assert (Bdd : between p N T d).
  { destruct (betb p N T d) eqn:Q; [apply (betb_spec p N T Bd); exact Q|]. exfalso.
    assert (Nbd : ~ between p N T d) by (intros H; apply (betb_spec p N T Bd) in H; congruence).
    apply (cf_not_hb p N T wo W CF Ad a d (aid a) s9 Cad).
    exact (ordered_before d (aid a) s9 Id Ld Nbd (or_introl Cad) ltac:(lia) ltac:(lia)). }
  exists d, (aid a), s9. split; auto. split; auto. split; auto.
  apply rt_step. assert (Ndw : d <> w) by (intros ->; contradiction).
  destruct (Nat.eq_dec (actx d) (actx w)) as [Ec|Ec].
  - right. exists d, w. split; auto. split; auto. split; auto. split; auto.
    apply (cell_po p N T wo W Ad x w d _ _ _ _ _ _ Iw Id Ec Ndw (it_w T wo d x s9 Jd R9) (it_r T wo w x Rw)); [lia|reflexivity].
  - left. right. exists d, w. split; auto. split; auto.
    assert (Cdw : cf p N T wo d w s9 (aid w)).
    { split; auto. split; auto. split; [exact Ec|]. exists x, (wplace T wo x s9), (rplace T wo x (obsat (areads w) x)), true, false.
      split; [apply it_w; auto|]. split; [apply it_r; exact Rw|]. split; [lia|reflexivity]. }
    apply (Mb d w s9 (aid w) Cdw); [lia|exact Lw|]. intros [_ H]. contradiction.
Qed.
End Main.
End WithInit.

Theorem two : forall {Ini : Init}, H_two.
Proof.
  intros Ini p N T wo W CF Bd Ad tau Mb a Ia Aa Ha NoP. split; [|split].
  - intros w tu tv. exact (two_succ p N T wo W CF Bd Ad tau Mb a Ia Aa Ha NoP w tu tv).
  - intros u tu tv. exact (two_pred p N T wo W Bd Ad tau a Ia Aa NoP u tu tv).
  - intros u tu tv. exact (two_sink p N T wo W Bd Ad tau Mb a Ia Aa Ha NoP u tu tv).
Qed.

(* M.2.6.6, from the one piece left *)
Theorem race_free_sc_from_run : forall {Ini : Init}, H_run ->
  forall p N, wf p -> cellful p -> bounded p N -> race_free p N init ->
  forall t wo, admissible p N t wo -> as_interleaving p N t wo.
Proof. intros Ini Hr. exact (race_free_sc_from_run_two Hr two). Qed.
