(* The order P_order of RaceFreeSkeleton.v: a list for the part of the execution below the points
   where the contexts stop.  P_order_ahead makes the list with accesses run ahead of that part, each
   with its first part at tau (ReplayOrderExtended.v runs one); P_order runs none.

   All of it is ordered by cf between those accesses, programme order and guard times, except the
   SINKS: joint accesses whose store part has yet to happen and that are not between guards.  They
   have no successor in the conflict order and are put at the end. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton ConflictOrder.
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
Let Lk : linked T := run_linked p N T R.

(* ---------- between, decided ---------- *)
Definition evalb (c j : nat) : bool :=
  executes (ins p c j (rf p N T c)) (rf p N T c) && match ins p c j (rf p N T c) with INop => false | _ => true end.
Lemma evalb_spec : forall c j, evalb c j = true <-> evaluated p c (rf p N T c) j.
Proof.
  intros c j. unfold evalb, evaluated. rewrite andb_true_iff.
  destruct (ins p c j (rf p N T c)); intuition (try discriminate; try congruence).
Qed.
Definition isg_at (c j : nat) : bool := isw p c (rf p N T c) j.
Definition betb (a : acc) : bool :=
  let c := actx a in let k := aslot a in
  existsb (fun i => isg_at c i && forallb (fun j => negb (evalb c j)) (seq (S i) (k - S i))) (seq 0 k) &&
  existsb (fun i => isg_at c i && Nat.ltb k (wst p c (rf p N T c) i) &&
             forallb (fun j => negb (evalb c j)) (seq (S k) (wst p c (rf p N T c) i - S k))) (seq (S k) (N - S k)).
Lemma nop_above : forall c j r, N <= j -> ins p c j r = INop.
Proof. intros c j r L. exact (Bd c j r L). Qed.
Lemma betb_spec : forall a, betb a = true <-> between p N T a.
Proof.
  intros a. unfold betb, between, between_walls. set (c := actx a). set (k := aslot a). rewrite andb_true_iff.
  assert (Q : forall lo n, forallb (fun j => negb (evalb c j)) (seq lo n) = true <->
              (forall j, lo <= j < lo + n -> ~ evaluated p c (rf p N T c) j)).
  { intros lo n. rewrite forallb_forall. split; intros H j Hj.
    - intros E. apply evalb_spec in E. specialize (H j (proj2 (in_seq _ _ _) Hj)). rewrite E in H. discriminate.
    - apply in_seq in Hj. destruct (evalb c j) eqn:E; [|reflexivity]. apply evalb_spec in E. destruct (H j Hj E). }
  split; intros [H1 H2]; split.
  - apply existsb_exists in H1. destruct H1 as (i & I & H). apply andb_true_iff in H. destruct H as [G F].
    apply in_seq in I. exists i. split; [lia|]. split; [exact G|]. intros j Hj. apply Q with (lo := S i) (n := k - S i); [exact F|lia].
  - apply existsb_exists in H2. destruct H2 as (i & I & H). apply andb_true_iff in H. destruct H as [G F].
    apply andb_true_iff in G. destruct G as [G Lw]. apply Nat.ltb_lt in Lw.
    exists i. split; [exact Lw|]. split; [exact G|]. intros j Hj. apply Q with (lo := S k) (n := wst p c (rf p N T c) i - S k); [exact F|lia].
  - destruct H1 as (i & Li & Gi & Nb). apply existsb_exists. exists i. split; [apply in_seq; lia|].
    apply andb_true_iff. split; [exact Gi|]. apply Q. intros j Hj. apply Nb. lia.
  - destruct H2 as (i & Li & Gi & Nb). apply existsb_exists. exists i.
    assert (Lin : i < N).
    { destruct (lt_dec i N); auto. destruct (isw_fn _ _ _ _ Gi) as [G'|G']; rewrite (nop_above c i) in G' by lia; discriminate. }
    pose proof (wst_le p c (rf p N T c) i).
    split; [apply in_seq; lia|]. rewrite !andb_true_iff, Nat.ltb_lt. split; [split; [exact Gi|exact Li]|]. apply Q. intros j Hj. apply Nb. lia.
Qed.

(* ---------- times ---------- *)
Notation comp := (complete_at p N T tau).
Lemma complete_of_parts : forall c e t, In e (fin p N T c) -> isacc (ei e) = true -> (forall n, eff e n -> n < t) -> t <= tau ->
  comp c e.
Proof.
  intros c e t Ie Ac H Lt. destruct (final_ev p N T Fin c e Ie) as [Cm _]. unfold complete in Cm. unfold complete_at.
  assert (Lp : forall l, elp e = Some l -> l < tau).
  { intros l E. pose proof (H l (lp_eff e l E)). lia. }
  destruct (ei e) eqn:I; try discriminate Ac.
  - destruct (elp e) eqn:E; [eauto|discriminate].
  - destruct (esp e) as [s|] eqn:E; [|discriminate]. exists s. split; [reflexivity|].
    assert (s < t); [|lia]. apply H. apply (sp_eff e s E). rewrite I. discriminate.
  - destruct (elp e) eqn:E; [|discriminate]. split; [eauto|]. intros O s Es.
    assert (s < t); [|lia]. apply H. apply (sp_eff e s Es). auto.
Qed.
(* everything before a guard() is complete at its time *)
Lemma complete_before : forall c g t e, gd p N T c g t -> In e (fin p N T c) -> eslot e < eslot g -> t <= tau -> comp c e.
Proof.
  intros c g t e Gd Ie L Lt. destruct (isacc (ei e)) eqn:Ac.
  - apply (complete_of_parts c e t Ie Ac); [|exact Lt]. intros n En. exact (guard_after p N T W R Fin c g t e n Gd Ie Ac L En).
  - assert (G : forall t', gtm p N T c (eslot e) = Some t' -> t' < tau).
    { intros t' H. pose proof (guard_guard p N T W R Fin c e t' g t (conj Ie H) Gd L). lia. }
    unfold complete_at. destruct (ei e); try discriminate Ac; exact G.
Qed.
Lemma complete_gd : forall c g t, gd p N T c g t -> (comp c g <-> t < tau).
Proof.
  intros c g t Gd. pose proof (gd_noacc p N T W Fin c g t Gd) as Na. destruct Gd as [Ig H]. unfold complete_at. rewrite H.
  destruct (ei g); try discriminate Na; (split; [intros K; apply K; reflexivity|intros L t' Q; injection Q as <-; exact L]).
Qed.
(* the effective parts of a complete access are before tau *)
Lemma comp_eff : forall c e n, In e (fin p N T c) -> isacc (ei e) = true -> comp c e -> eff e n -> n < tau.
Proof.
  intros c e n Ie Ac Cm [Pn Ef].
  destruct (ev_pushed p c T N e Ie) as (_ & _ & Eo & Ei).
  destruct (step_shape p T c (eslot e) e Eo) as (Sh & _ & _).
  unfold parts_of in Pn. apply in_app_iff in Pn.
  assert (Q : esp e = Some n \/ elp e = Some n).
  { destruct Pn as [Pn|Pn]; [left; destruct (esp e)|right; destruct (elp e)]; cbn in Pn; try contradiction;
      destruct Pn as [<-|[]]; reflexivity. }
  unfold complete_at in Cm. rewrite Ei in Cm, Ac, Ef.
  destruct (ins p c (eslot e) (rg_ (St p c T (eslot e)))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; try discriminate Ac.
  - destruct (sh_ld _ _ _ _ _ _ _ Sh _ _ _ I) as (_ & E0 & _). destruct Cm as (l & El & Ll). destruct Q as [Q|Q]; congruence.
  - destruct (sh_st _ _ _ _ _ _ _ Sh _ _ _ _ I) as (E0 & _). destruct Cm as (l & El & Ll). destruct Q as [Q|Q]; congruence.
  - destruct Cm as [(l & El & Ll) Cs]. destruct (eok e) eqn:O.
    + destruct Q as [Q|Q]; [exact (Cs eq_refl n Q)|congruence].
    + specialize (Ef eq_refl eq_refl). congruence.
Qed.

Lemma cas_of : forall c e l s, In e (fin p N T c) -> elp e = Some l -> esp e = Some s -> is_cas (ei e) = true.
Proof.
  intros c e l s Ie El Es.
  destruct (ev_pushed p c T N e Ie) as (_ & Pu & Eo & Ei).
    destruct (step_shape p T c (eslot e) e Eo) as (S_ & _ & _). rewrite Ei.
    destruct (ins p c (eslot e) (rg_ (St p c T (eslot e)))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I.
    - destruct (sh_ld _ _ _ _ _ _ _ S_ _ _ _ I) as (_ & H & _). congruence.
    - destruct (sh_st _ _ _ _ _ _ _ S_ _ _ _ _ I) as (H & _). congruence.
    - reflexivity.
    - destruct (sh_fn _ _ _ _ _ _ _ S_ _ I) as (H & _). congruence.
    - unfold pushes in Pu. rewrite I in Pu. rewrite andb_false_r in Pu. discriminate.
Qed.

(* the writes of a joint access that has its load part before its store part *)
Lemma cells_reads : forall a x s, In a A -> In (x, s) (awrites a) -> aid a < s ->
  reads a x /\ (forall y, reads a y -> In (y, s) (awrites a)) /\ (forall y s', In (y, s') (awrites a) -> s' = s /\ reads a y).
Proof.
  intros a x s Ia J L. destruct (acc_of p N T a Ia) as (e & (Lc & Ie) & Ma).
  destruct (fields T _ _ _ Ma) as (Ac & F & _ & _ & Ra & Wa & _).
  rewrite Wa in J |- *. destruct (esp e) as [s0|] eqn:Es; [|destruct J].
  assert (s0 = s /\ In x (icells (ei e))).
  { apply in_map_iff in J. destruct J as (y & E & I). injection E as <- <-. auto. }
  destruct H as [-> Ix]. unfold first_part in F. destruct (elp e) as [l|] eqn:El.
  2:{ rewrite ?Es in F. assert (s = aid a) by congruence. lia. }
  clear F.
  destruct (ev_St p (actx a) T N e Lk Ie) as (Hl & _). destruct (Hl l El) as (ql & Hql & _ & _).
  assert (Cl : map fst (areads a) = icells (ei e)).
  { rewrite Ra. unfold partobs. rewrite Hql.
    pose proof (perform_lpok p T (actx a) [] [] true nuact N) as Fo. rewrite Forall_forall in Fo.
    assert (Ip : In e (perform p (actx a) T [] [] true nuact N)) by (apply (in_actual p N T); exact Ie).
    assert (Il : is_cas (ei e) = true) by exact (cas_of (actx a) e l s Ie El Es).
    destruct (Fo e Ip l El Il) as (q' & w' & Hq' & _ & K'). rewrite Hql in Hq'. injection Hq' as <-.
    exact (load_cells p N T R l ql (icells (ei e)) Hql (or_intror (ex_intro _ w' K'))). }
  split; [red; rewrite Cl; exact Ix|]. split.
  - intros y Ry. red in Ry. rewrite Cl in Ry. apply in_map_iff. exists y. auto.
  - intros y s' J'. apply in_map_iff in J'. destruct J' as (z & E & I). injection E as <- <-. split; [reflexivity|].
    red. rewrite Cl. exact I.
Qed.
Lemma load_before_store : forall c e l s, In e (fin p N T c) -> elp e = Some l -> esp e = Some s -> l < s.
Proof.
  intros c e l s Ie El Es.
  pose proof (cas_of c e l s Ie El Es) as Is.
  destruct (stored p N T W R Fin c e s Ie Is Es) as (qs & l0 & Hs & Ks & El0). rewrite El in El0. injection El0 as <-.
  assert (Rq : run p N (firstn (S s) T)) by exact (run_prefix p N _ (skipn (S s) T) ltac:(rewrite firstn_skipn; exact R)).
  destruct (run_linked p N _ Rq s qs (icells (ei e)) (if eok e then evs e else esym e) l (eok e)) as (q' & w' & Hq' & _ & Kq); [|exact Ks|].
  { rewrite nth_error_firstn. destruct (Nat.ltb_spec s (S s)); [exact Hs|lia]. }
  rewrite nth_error_firstn in Hq'. destruct (Nat.ltb_spec l (S s)) as [L9|]; [|discriminate].
  destruct (Nat.eq_dec l s) as [E9|]; [|lia]. rewrite E9, Hs in Hq'. injection Hq' as <-. rewrite Ks in Kq. discriminate.
Qed.

Lemma aid_le_write : forall a x s, In a A -> In (x, s) (awrites a) -> aid a <= s.
Proof.
  intros a x s Ia J. destruct (acc_of p N T a Ia) as (e & (Lc & Ie) & Ma).
  destruct (fields T _ _ _ Ma) as (_ & F & _ & _ & _ & Wa & _).
  rewrite Wa in J. destruct (esp e) as [s0|] eqn:Es; [|destruct J].
  assert (s0 = s) by (apply in_map_iff in J; destruct J as (y & E & _); congruence). subst s0.
  unfold first_part in F. destruct (elp e) as [l|] eqn:El.
  - assert (l = aid a) by congruence. pose proof (load_before_store (actx a) e l s Ie El Es). lia.
  - rewrite ?Es in F. assert (s = aid a) by congruence. lia.
Qed.

(* ---------- guards before and after ---------- *)
Lemma hb_comp : forall z v h, hb_ p N T z v -> aid v <= tau -> In h (fin p N T (actx z)) -> eslot h <= aslot z ->
  comp (actx z) h.
Proof.
  intros z v h (Iz & Iv & g1 & g2 & t1 & t2 & G1 & G2 & L1 & L2 & L) Lv Ih Lh.
  destruct (acc_of p N T v Iv) as (e & (_ & Ie) & Ma). destruct (fields T _ _ _ Ma) as (Ac & F & _ & Sa & _).
  pose proof (guard_before p N T W R Fin (actx v) g2 t2 e (aid v) G2 Ie Ac ltac:(lia) (first_part_in _ _ F)) as X2.
  apply (complete_before (actx z) g1 t1 h G1 Ih); lia.
Qed.
(* an access ordered before by guards something that has happened has all its parts before it, but
   for a store back *)
Lemma hb_parts : forall z v e n, hb_ p N T z v -> aid v < tau -> In e (fin p N T (actx z)) -> eslot e = aslot z -> isacc (ei e) = true ->
  eff e n -> n < tau.
Proof.
  intros z v e n H Lv Ie Es Ac Pn. apply (comp_eff (actx z) e n Ie Ac); [|exact Pn].
  apply (hb_comp z v e H ltac:(lia) Ie). lia.
Qed.

(* ---------- pending writes ---------- *)
Definition pend (z : acc) (x : cell) (s : wid) : Prop := In (x, s) (awrites z) /\ real T s = true /\ tau <= s.
Definition inPr (a : acc) : Prop := inP p N T tau a.

Lemma index_filter_mono : forall (f : wid -> bool) l a b, NoDup l -> In a l -> In b l -> f a = true -> f b = true ->
  index a l < index b l -> index a (filter f l) < index b (filter f l).
Proof.
  intros f l a b Nd Ia Ib Fa Fb L.
  destruct (lt_eq_lt_dec (index a (filter f l)) (index b (filter f l))) as [[Q|Q]|Q]; auto; exfalso.
  - apply index_inj in Q; [subst; lia|apply filter_In; auto|apply filter_In; auto].
  - apply (index_filter f l b a Nd) in Q; [lia|apply filter_In; auto|apply filter_In; auto].
Qed.
(* an observed write is not later than the load, and what it resolves to not later than it *)
Lemma obs_earlier : forall t q x w, nth_error T t = Some q -> obsat (pobs q) x = Some w -> w < t.
Proof.
  intros t q x w H O. destruct (firstn_snoc T t q H) as (_ & _ & Ln).
  assert (Rq : run p N (firstn (S t) T)) by exact (run_prefix p N _ (skipn (S t) T) ltac:(rewrite firstn_skipn; exact R)).
  destruct (run_obs p N _ Rq t q x w) as (Lw & q' & Hq' & I); auto.
  { rewrite nth_error_firstn. destruct (Nat.ltb_spec t (S t)); [exact H|lia]. }
  rewrite length_firstn in Lw. assert (w <> t); [|lia]. intros ->.
  rewrite nth_error_firstn in Hq'. destruct (Nat.ltb_spec t (S t)); [|discriminate]. rewrite H in Hq'. injection Hq' as <-.
  apply obsat_in in O.
  (* a part that observes is a load part, which writes nothing *)
  assert (P : forall t0 y, run p N t0 -> In y t0 -> pobs y <> [] -> wcells (pkd y) = []).
  { intros t0 y R0. induction R0 as [|t0 y0 R0 IH S_ Sat]; intros I0 Ne; [destruct I0|]. apply in_app_iff in I0.
    destruct I0 as [I0|[<-|[]]]; [auto|]. destruct S_ as (_ & Sh & _). unfold shape_okb in Sh.
    destruct (pkd y0); try reflexivity; destruct (pobs y0); try discriminate; congruence. }
  assert (W0 : wcells (pkd q) = []).
  { apply (P T q R); [exact (nth_error_In _ _ H)|]. intros E. rewrite E in O. destruct O. }
  rewrite W0 in I. destruct I.
Qed.
Lemma reads_obs : forall a x w, In a A -> obsat (areads a) x = Some w -> w < aid a.
Proof.
  intros a x w Ia O. destruct (acc_of p N T a Ia) as (e & (_ & Ie) & Ma).
  destruct (fields T _ _ _ Ma) as (_ & F & _ & _ & Ra & _ & _). rewrite Ra in O.
  destruct (elp e) as [l|] eqn:El; [|discriminate]. unfold first_part in F. rewrite El in F. injection F as <-.
  unfold partobs in O. destruct (nth_error T l) as [q|] eqn:H; [|discriminate]. exact (obs_earlier l q x w H O).
Qed.
Lemma orig_le : forall x, In x (tcells A) -> forall fuel w s, In w (wo x) -> orig_ T fuel (Some w) x = Some s -> s <= w.
Proof.
  intros x Ix fuel. induction fuel as [|fuel IH]; intros w s Iw E.
  - cbn in E. injection E as ->. lia.
  - destruct (proj1 (O_in p N T wo Ad x Ix w) Iw) as (a & Ia & J).
    destruct (write_facts p N T wo W Ad a x w Ia J) as [(q & Hq & _) [Re|(vs & l & (q' & Hq' & K) & Ra & Rx & _)]].
    + cbn [orig_] in E. unfold real in Re. rewrite Hq in *. destruct (pkd q) as [| | |? ? ? []|]; try discriminate; injection E as ->; lia.
    + cbn [orig_] in E. rewrite Hq', K in E.
      destruct (obsat (partobs T l) x) as [w1|] eqn:O1; [|destruct fuel; discriminate].
      assert (I1 : In w1 (wo x)).
      { pose proof Ord as (_ & P & _). apply (proj2 (proj2 (P x Ix) w1)). apply (wf_obs _ _ Wfa a x w1 Ia Rx). rewrite Ra. exact O1. }
      pose proof (IH w1 s I1 E).
      assert (Ow : w1 < aid a) by (apply (reads_obs a x); auto; rewrite Ra; exact O1).
      pose proof (aid_le_write a x w Ia J). lia.
Qed.

(* A: a pending write and a later real write that has happened: both accesses are between guards *)
Lemma lemA : forall z x s b s', inPr z -> pend z x s -> In b A -> In (x, s') (awrites b) -> real T s' = true ->
  s' < tau -> wplace T wo x s < wplace T wo x s' -> between p N T z /\ between p N T b.
Proof.
  intros z x s b s' (Iz & Az & Hz) (Jz & Rs & Ps) Ib Jb Rs' Ls' Lp.
  assert (Ix : In x (tcells A)) by exact (wf_wc _ _ Wfa z x s Iz Jz).
  destruct (cells_reads z x s Iz Jz ltac:(lia)) as (Rz & _ & _).
  assert (Nb : b <> z).
  { intros ->. pose proof (wf_one _ _ Wfa z x s s' Iz Jz Jb). subst. lia. }
  assert (Is : In s (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  assert (Is' : In s' (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  assert (Rp : rplace T wo x (obsat (areads z) x) < wplace T wo x s).
  { unfold rplace. pose proof (atomic_next p N T wo Ad x Ix z s Iz Rz Jz) as Nx.
    destruct (orig_spec p N T wo W Ad x Ix z Iz Rz) as [_ Sp].
    destruct (obsat (areads z) x) as [w|] eqn:Ob.
    2:{ change (orig T None x) with (@None wid). unfold wplace. lia. }
    destruct Sp as [Iw [_ Sh]]. destruct (orig T (Some w) x) as [s0|]; [|unfold wplace; lia].
    destruct Sh as (I0 & R0 & Le & _). destruct (next_index p N T wo Ad x Ix w s Iw Nx) as [_ Id].
    assert (index s0 (filter (real T) (wo x)) < index s (filter (real T) (wo x))).
    { apply index_filter_mono; auto; [exact (O_nodup p N T wo Ad x Ix)|lia]. }
    unfold wplace. lia. }
  (* z is before its store: it is incomplete, at its place in the context *)
  destruct (acc_of p N T z Iz) as (ez & (_ & Iez) & Mz). destruct (fields T _ _ _ Mz) as (_ & _ & _ & Sz & _ & Wz & _).
  assert (Es : esp ez = Some s).
  { rewrite Wz in Jz. destruct (esp ez) as [s0|]; [|destruct Jz]. apply in_map_iff in Jz. destruct Jz as (y & E & _). injection E as _ E9. rewrite E9. reflexivity. }
  assert (Ezb : betb z && betb b = true).
  2:{ apply andb_true_iff in Ezb. destruct Ezb as [B1 B2]. split; apply betb_spec; assumption. }
  destruct (betb z && betb b) eqn:Q; [reflexivity|exfalso].
  assert (Nbb : ~ (between p N T z /\ between p N T b)).
  { intros [B1 B2]. apply betb_spec in B1, B2. rewrite B1, B2 in Q. discriminate. }
  destruct (Nat.eq_dec (actx b) (actx z)) as [Ec|Ec].
  - (* the same context: b is after z in programme order, and has waited for it *)
    pose proof (cell_po p N T wo W Ad x b z _ _ _ _ _ _ Ib Iz (eq_sym Ec) ltac:(congruence)
                  (it_w T wo z x s Jz Rs) (it_w T wo b x s' Jb Rs') Lp eq_refl) as Po_.
    destruct (acc_of p N T b Ib) as (eb & (_ & Ieb) & Mb_). destruct (fields T _ _ _ Mb_) as (_ & Fb & _ & Sb & _ & Wb & _).
    rewrite Ec in Ieb.
    assert (Eb : esp eb = Some s').
    { rewrite Wb in Jb. destruct (esp eb) as [s0|]; [|destruct Jb]. apply in_map_iff in Jb. destruct Jb as (y & E & _). injection E as _ E9. rewrite E9. reflexivity. }
    assert (Ti : tiedb (ei ez) (ei eb) = true).
    { destruct (ev_ins p N T W (actx z) ez Iez) as (E1 & _). destruct (ev_ins p N T W (actx z) eb Ieb) as (E2 & _).
      assert (Cz : In x (icells (ei ez))).
      { rewrite Wz, Es in Jz. apply in_map_iff in Jz. destruct Jz as (y & E & I). injection E as <-. exact I. }
      assert (Cb : In x (icells (ei eb))).
      { rewrite Wb, Eb in Jb. apply in_map_iff in Jb. destruct Jb as (y & E & I). injection E as <-. exact I. }
      apply tied_b. apply (tied_cell _ _ x); assumption. }
    pose proof (tied_order p N T W R Fin (actx z) eb ez s' Ieb Iez ltac:(lia) Ti (sp_in eb s' Eb)) as H.
    unfold happened, trunc, cut in H. cbn [ei elp esp eok] in H. rewrite Es in H.
    destruct (Nat.ltb_spec s s'); [lia|].
    assert (Cz : is_cas (ei ez) = true).
    { destruct (elp ez) as [l|] eqn:El.
      - exact (cas_of (actx z) ez l s Iez El Es).
      - unfold first_part in Fb. destruct (fields T _ _ _ Mz) as (_ & Fz9 & _). unfold first_part in Fz9.
        rewrite El, Es in Fz9. injection Fz9 as Fz9. lia. }
    assert (Ok_ : eok ez = true).
    { destruct (stored p N T W R Fin (actx z) ez s Iez Cz Es) as (qs & l0 & Hs & Ks & _). unfold real in Rs.
      rewrite Hs, Ks in Rs. exact Rs. }
    destruct (ei ez); try discriminate Cz. cbn [isSome] in H. rewrite Ok_ in H. cbn in H. rewrite andb_false_r in H. discriminate.
  - assert (C : cf p N T wo z b (aid z) s').
    { split; auto. split; auto. split; [congruence|]. exists x, (rplace T wo x (obsat (areads z) x)), (wplace T wo x s'), false, true.
      split; [apply it_r; exact Rz|]. split; [apply it_w; auto|]. split; [lia|reflexivity]. }
    pose proof (Mb z b (aid z) s' C Az Ls' Nbb) as H.
    pose proof (aid_le_write b x s' Ib Jb).
    assert (s < tau); [|lia].
    destruct (fields T _ _ _ Mz) as (Acz & _).
    apply (hb_parts z b ez s H ltac:(lia) Iez (eq_sym Sz) Acz (sp_eff ez s Es (real_ok p N T wo W Ad (actx z) s Rs ez Iez Es))).
Qed.

(* between is decided, so a sink is *)
Definition pendb (a : acc) : bool := existsb (fun xs => real T (snd xs) && Nat.leb tau (snd xs)) (awrites a).
Definition sinkb (a : acc) : bool := pendb a && negb (betb a).
Lemma pendb_spec : forall a, pendb a = true <-> exists x s, pend a x s.
Proof.
  intros a. unfold pendb, pend. rewrite existsb_exists. split.
  - intros ((x, s) & I & H). cbn [snd] in H. apply andb_true_iff in H. destruct H as [H1 H2].
    apply Nat.leb_le in H2. eauto.
  - intros (x & s & I & H1 & H2). exists (x, s). split; auto. cbn [snd]. rewrite H1. cbn. apply Nat.leb_le. exact H2.
Qed.
Lemma item_places : forall z x s y pz tz wz, In z A -> pend z x s -> aid z < tau -> item T wo z y pz tz wz ->
  In (y, s) (awrites z) /\ reads z y /\
  (wz = true -> pz = wplace T wo y s) /\ (wz = false -> pz = rplace T wo y (obsat (areads z) y)).
Proof.
  intros z x s y pz tz wz Iz (Jz & Rs & Ps) Az H.
  destruct (cells_reads z x s Iz Jz ltac:(lia)) as (_ & Cr & Cw).
  inversion H as [Rd|s0 J Re]; subst.
  - split; [exact (Cr y Rd)|]. split; [exact Rd|]. split; [discriminate|reflexivity].
  - destruct (Cw y tz J) as [-> Ry]. split; [exact J|]. split; [exact Ry|]. split; [reflexivity|discriminate].
Qed.
(* a write that is pending has, after it in the cell order, a real write that has happened wherever
   it has a successor among the accesses with a part before tau *)
Lemma successor : forall z v x s tz tv, inPr z -> pend z x s -> In v A -> aid v < tau -> cf p N T wo z v tz tv ->
  exists y s0 b s', In (y, s0) (awrites z) /\ s0 = s /\ In b A /\ In (y, s') (awrites b) /\ real T s' = true /\
    s' < tau /\ wplace T wo y s < wplace T wo y s'.
Proof.
  intros z v x s tz tv Pz Pe Iv Av (Iz & _ & Nc & y & pz & pv & wz & wv & Hz & Hv & L & Or).
  pose proof Pz as (_ & Az & _). pose proof Pe as (Jx & Rs & Ps).
  destruct (item_places z x s y pz tz wz Iz Pe Az Hz) as (Jz & Rz & Wp & Rp).
  assert (Ix : In y (tcells A)) by exact (wf_wc _ _ Wfa z y s Iz Jz).
  assert (Is : In s (wo y)) by (apply (O_in p N T wo Ad y Ix); eauto).
  assert (Nvz : v <> z) by (intros ->; congruence).
  (* the write after the one z observed is its own *)
  pose proof (atomic_next p N T wo Ad y Ix z s Iz Rz Jz) as Nx.
  assert (Before : forall s9, In s9 (wo y) -> real T s9 = true -> s9 <> s ->
             rplace T wo y (obsat (areads z) y) < wplace T wo y s9 -> wplace T wo y s < wplace T wo y s9).
  { intros s9 I9 R9 N9 L9. unfold rplace in L9. destruct (orig_spec p N T wo W Ad y Ix z Iz Rz) as [_ Sp].
    assert (Gt : index s (wo y) < index s9 (wo y)).
    { destruct (obsat (areads z) y) as [w|] eqn:Ob.
      - destruct Sp as [Iw [_ Sh]]. destruct (next_index p N T wo Ad y Ix w s Iw Nx) as [_ Id].
        assert (index w (wo y) < index s9 (wo y)).
        { destruct (orig T (Some w) y) as [s1|]; [|exact (Sh s9 I9 R9)]. destruct Sh as (I1 & R1 & _ & Nb).
          apply Nb; auto. apply (wplace_lt p N T wo Ad y Ix); auto. lia. }
        destruct (Nat.eq_dec (index s9 (wo y)) (index s (wo y))) as [Q|Q]; [|lia].
        apply index_inj in Q; auto. congruence.
      - destruct (head_index wo y s Nx) as [_ Id].
        destruct (Nat.eq_dec (index s9 (wo y)) (index s (wo y))) as [Q|Q]; [|lia]. apply index_inj in Q; auto. congruence. }
    assert (index s (filter (real T) (wo y)) < index s9 (filter (real T) (wo y))).
    { apply index_filter_mono; auto. exact (O_nodup p N T wo Ad y Ix). }
    unfold wplace. lia. }
  assert (Zlt : forall s9, In s9 (wo y) -> real T s9 = true -> s9 <> s -> pz < wplace T wo y s9 -> wplace T wo y s < wplace T wo y s9).
  { intros s9 I9 R9 N9 L9. destruct wz; [rewrite (Wp eq_refl) in L9; exact L9|]. rewrite (Rp eq_refl) in L9. auto. }
  (* a load of v that has happened and stands after z's write *)
  assert (Later : reads v y -> wplace T wo y s < rplace T wo y (obsat (areads v) y) ->
     exists b s', In b A /\ In (y, s') (awrites b) /\ real T s' = true /\ s' < tau /\ wplace T wo y s < wplace T wo y s').
  { intros Rv Lv. unfold rplace in Lv. destruct (orig_spec p N T wo W Ad y Ix v Iv Rv) as [_ Sp].
    destruct (obsat (areads v) y) as [w|] eqn:Ob.
    2:{ change (orig T None y) with (@None wid) in Lv. unfold wplace in Lv. lia. }
    destruct Sp as [Iw _]. destruct (orig T (Some w) y) as [s1|] eqn:Oq; [|unfold wplace in Lv; lia].
    pose proof (orig_le y Ix _ w s1 Iw Oq). pose proof (reads_obs v y w Iv Ob).
    destruct (orig_spec p N T wo W Ad y Ix v Iv Rv) as [_ Sp2]. rewrite Ob, Oq in Sp2. destruct Sp2 as [_ [_ (I1 & R1 & _)]].
    destruct (proj1 (O_in p N T wo Ad y Ix s1) I1) as (b & Ib & Jb).
    assert (s1 <> s) by lia. exists b, s1. repeat split; auto; [lia|].
    assert (wplace T wo y s1 <> wplace T wo y s).
    { unfold wplace. intros Q. assert (index s1 (filter (real T) (wo y)) = index s (filter (real T) (wo y))) by lia.
      apply index_inj in H2; [contradiction|apply filter_In; auto|apply filter_In; auto]. }
    unfold wplace in *. lia. }
  assert (K : exists b s', In b A /\ In (y, s') (awrites b) /\ real T s' = true /\ s' < tau /\ wplace T wo y s < wplace T wo y s').
  { inversion Hv as [Rv|sv Jv Rev]; subst pv tv wv.
    - rewrite orb_false_r in Or. assert (wplace T wo y s < rplace T wo y (obsat (areads v) y)); [|auto].
      rewrite (Wp Or) in L. exact L.
    - assert (Isv : In sv (wo y)) by (apply (O_in p N T wo Ad y Ix); eauto).
      assert (Nsv : sv <> s).
      { intros ->. apply Nvz. apply (same_aid _ _ Wfa); auto.
        pose proof (writer_uniq _ _ Wfa y s v Iv Jv). pose proof (writer_uniq _ _ Wfa y s z Iz Jz). congruence. }
      pose proof (Zlt sv Isv Rev Nsv L) as Lsv.
      destruct (lt_dec sv tau) as [Lt|Ge]; [exists v, sv; auto|].
      (* v is pending too: what it observed has happened and stands after z's write *)
      destruct (cells_reads v y sv Iv Jv ltac:(lia)) as (Rv & _ & _).
      pose proof (atomic_next p N T wo Ad y Ix v sv Iv Rv Jv) as Nxv.
      destruct (orig_spec p N T wo W Ad y Ix v Iv Rv) as [_ Sp].
      assert (Idx : index s (wo y) < index sv (wo y)).
      { apply (wplace_lt p N T wo Ad y Ix); auto. }
      destruct (obsat (areads v) y) as [w|] eqn:Ob.
      2:{ destruct (head_index wo y sv Nxv) as [_ Id]. lia. }
      destruct Sp as [Iw [_ Sh]]. destruct (next_index p N T wo Ad y Ix w sv Iw Nxv) as [_ Id].
      pose proof (reads_obs v y w Iv Ob) as Lw.
      assert (Iws : index s (wo y) < index w (wo y)).
      { destruct (Nat.eq_dec (index s (wo y)) (index w (wo y))) as [Q|Q]; [|lia]. apply index_inj in Q; auto. lia. }
      destruct (orig T (Some w) y) as [s1|] eqn:Oq.
      + destruct Sh as (I1 & R1 & Le1 & Nb). pose proof (orig_le y Ix _ w s1 Iw Oq).
        assert (s1 <> s) by lia.
        assert (index s (wo y) <= index s1 (wo y)).
        { destruct (le_lt_dec (index s (wo y)) (index s1 (wo y))) as [|Q]; auto. pose proof (Nb s Is Rs Q). lia. }
        assert (index s (wo y) <> index s1 (wo y)) by (intros Q; apply index_inj in Q; auto).
        destruct (proj1 (O_in p N T wo Ad y Ix s1) I1) as (b & Ib & Jb). exists b, s1. repeat split; auto; [lia|].
        assert (index s (filter (real T) (wo y)) < index s1 (filter (real T) (wo y))).
        { apply index_filter_mono; auto; [exact (O_nodup p N T wo Ad y Ix)|lia]. }
        unfold wplace. lia.
      + pose proof (Sh s Is Rs). lia. }
  destruct K as (b & s' & K). exists y, s, b, s'. tauto.
Qed.
(* so a sink has no successor *)
Lemma sink_no_succ : forall z v tz tv, inPr z -> sinkb z = true -> In v A -> aid v < tau -> cf p N T wo z v tz tv -> False.
Proof.
  intros z v tz tv Pz Sk Iv Av C. unfold sinkb in Sk. apply andb_true_iff in Sk. destruct Sk as [Pe Nb].
  apply pendb_spec in Pe. destruct Pe as (x & s & Pe).
  destruct (successor z v x s tz tv Pz Pe Iv Av C) as (y & s0 & b & s' & Jz & -> & Ib & Jb & Rs' & Ls & Lp).
  pose proof Pe as (_ & Rs & Ps).
  destruct (lemA z y s b s' Pz (conj Jz (conj Rs Ps)) Ib Jb Rs' Ls Lp) as [Bz _].
  apply betb_spec in Bz. rewrite Bz in Nb. discriminate.
Qed.

Definition completeb (c : nat) (e : ev) : bool :=
  match ei e with
  | ILd _ _ _ => match elp e with Some l => Nat.ltb l tau | None => false end
  | ISt _ _ _ _ => match esp e with Some s => Nat.ltb s tau | None => false end
  | ICas _ _ _ _ _ => match elp e with Some l => Nat.ltb l tau | None => false end
                      && (negb (eok e) || match esp e with Some s => Nat.ltb s tau | None => true end)
  | _ => match gtm p N T c (eslot e) with Some t => Nat.ltb t tau | None => true end
  end.
Lemma completeb_spec : forall c e, completeb c e = true <-> comp c e.
Proof.
  intros c e. unfold completeb, complete_at.
  destruct (ei e).
  - destruct (elp e) as [l|]; [rewrite Nat.ltb_lt|]; split; intros H; eauto; [|discriminate|]; destruct H as (l' & E & L); congruence.
  - destruct (esp e) as [l|]; [rewrite Nat.ltb_lt|]; split; intros H; eauto; [|discriminate|]; destruct H as (l' & E & L); congruence.
  - rewrite andb_true_iff, orb_true_iff, negb_true_iff. split.
    + intros [H1 H2]. split; [destruct (elp e) as [l|]; [apply Nat.ltb_lt in H1; eauto|discriminate]|].
      intros O s Es. destruct H2 as [H2|H2]; [congruence|]. rewrite Es in H2. apply Nat.ltb_lt. exact H2.
    + intros [(l & El & Ll) H]. rewrite El. split; [apply Nat.ltb_lt; exact Ll|]. destruct (eok e); [right|left; reflexivity].
      destruct (esp e) as [s|]; [apply Nat.ltb_lt; exact (H eq_refl s eq_refl)|reflexivity].
  - destruct (gtm p N T c (eslot e)) as [t|]; [rewrite Nat.ltb_lt|]; split; intros H; auto; [intros t' Q; congruence|intros t' Q; discriminate].
  - destruct (gtm p N T c (eslot e)) as [t|]; [rewrite Nat.ltb_lt|]; split; intros H; auto; [intros t' Q; congruence|intros t' Q; discriminate].
Qed.

(* ---------- what a load of the part below the holes observed is below the holes ---------- *)
Lemma acc_eval : forall a, In a A -> exists e, In e (fin p N T (actx a)) /\ eslot e = aslot a /\ In (aid a) (parts_of e) /\
  isacc (ei e) = true /\ ins p (actx a) (aslot a) (rf p N T (actx a)) = ei e /\
  executes (ei e) (rf p N T (actx a)) = true /\ aslot a < N.
Proof.
  intros a Ia. destruct (acc_slot p N T W a Ia) as (e & H). exists e. tauto.
Qed.
(* for a load whose context is complete before it, at or before tau, whose predecessors that are not
   between guards are ordered before it *)
Lemma writer_below : forall a x s0 c, In a A -> aid a <= tau ->
  (forall h, In h (fin p N T (actx a)) -> eslot h < aslot a -> comp (actx a) h) ->
  (forall u tu, cf p N T wo u a tu (aid a) -> tu < tau -> aid u < tau -> ~ between p N T u -> hb_ p N T u a) ->
  reads a x -> orig T (obsat (areads a) x) x = Some s0 -> In c A -> In (x, s0) (awrites c) -> inPr c.
Proof.
  intros a x s0 c Ia Aa Ha Hpred Rx Oq Ic Jc.
  assert (Ix : In x (tcells A)) by exact (wf_rc _ _ Wfa a x Ia Rx).
  destruct (orig_spec p N T wo W Ad x Ix a Ia Rx) as [_ Sp].
  destruct (obsat (areads a) x) as [w|] eqn:Ob; [|discriminate]. destruct Sp as [Iw [_ Sh]]. rewrite Oq in Sh.
  destruct Sh as (Is & Res & _).
  pose proof (orig_le x Ix _ w s0 Iw Oq) as Le1. pose proof (reads_obs a x w Ia Ob) as Lw.
  pose proof (aid_le_write c x s0 Ic Jc) as Lc.
  assert (Ne : c <> a).
  { intros ->. pose proof (aid_le_write a x s0 Ia Jc). lia. }
  split; [exact Ic|]. split; [lia|]. intros h Ih Lh.
  assert (Ra : item T wo a x (S (wplace T wo x s0)) (aid a) false).
  { pose proof (it_r T wo a x Rx) as H. unfold rplace in H. rewrite Ob, Oq in H. exact H. }
  pose proof (it_w T wo c x s0 Jc Res) as Wc.
  destruct (Nat.eq_dec (actx c) (actx a)) as [Ec|Ec].
  { (* the context's own write: before a in programme order *)
    pose proof (cell_po p N T wo W Ad x a c _ _ _ _ _ _ Ia Ic Ec Ne Wc Ra ltac:(lia) eq_refl).
    rewrite Ec. apply (Ha h); [rewrite <- Ec; exact Ih|lia]. }
  destruct (completeb (actx c) h) eqn:Al; [apply completeb_spec; exact Al|]. exfalso.
  assert (Ncm : ~ comp (actx c) h) by (intros H; apply completeb_spec in H; congruence).
  destruct (acc_eval c Ic) as (ec & Iec & Sec & Pec & Acc_ & Eic & Xec & Lcc).
  assert (Nbc : ~ between p N T c).
  { intros [(i & Li & Gi & Nbw) _].
    destruct (guard_eval p N T W Fin (actx c) i ltac:(lia) Gi) as (g & t & Gd & Eg).
    assert (Lt : t < aid c)
      by (apply (guard_before p N T W R Fin (actx c) g t ec (aid c)); [exact Gd|exact Iec|exact Acc_|lia|exact Pec]).
    destruct (lt_eq_lt_dec (eslot h) i) as [[Q|Q]|Q].
    - apply Ncm. apply (complete_before (actx c) g t h Gd Ih); lia.
    - assert (h = g) by (apply (outs_one p (actx c) T N h g Ih (proj1 Gd)); lia). subst h.
      apply Ncm. apply (complete_gd (actx c) g t Gd). lia.
    - destruct (ev_pushed p (actx c) T N h Ih) as (_ & Pu & _ & Ei9).
      destruct (ev_ins p N T W (actx c) h Ih) as (Eih & Xeh & _).
      apply (Nbw (eslot h)); [lia|]. unfold evaluated, rf. unfold rf in Eih, Xeh. rewrite <- Eih. split; [exact Xeh|].
      intros Z. unfold pushes in Pu. rewrite <- Ei9, Z, andb_false_r in Pu. discriminate. }
  assert (C : cf p N T wo c a s0 (aid a)).
  { split; auto. split; auto. split; [exact Ec|]. exists x, (wplace T wo x s0), (S (wplace T wo x s0)), true, false.
    split; auto. }
  pose proof (Hpred c s0 C ltac:(lia) ltac:(lia) Nbc) as H.
  exact (Ncm (hb_comp c a h H Aa Ih ltac:(lia))).
Qed.

Lemma writer_inP : forall a x s0 c, inPr a -> reads a x -> orig T (obsat (areads a) x) x = Some s0 ->
  In c A -> In (x, s0) (awrites c) -> inPr c.
Proof.
  intros a x s0 c (Ia & Aa & Ha) Rx Oq Ic Jc. apply (writer_below a x s0 c Ia); auto; [lia|].
  intros u tu C Lu _ Nb. apply (Mb u a tu (aid a) C Lu Aa). tauto.
Qed.

(* ---------- the nodes of the part below the holes ---------- *)
Definition belowb (c k : nat) : bool := forallb (fun e => negb (Nat.ltb (eslot e) k) || completeb c e) (fin p N T c).
Lemma belowb_spec : forall c k, belowb c k = true <-> below_hole p N T tau c k.
Proof.
  intros c k. unfold belowb, below_hole. rewrite forallb_forall. split.
  - intros H e I L. specialize (H e I). apply orb_true_iff in H. destruct H as [H|H].
    + apply negb_true_iff, Nat.ltb_ge in H. lia.
    + apply completeb_spec. exact H.
  - intros H e I. destruct (Nat.ltb_spec (eslot e) k); [|reflexivity]. cbn. apply completeb_spec. auto.
Qed.
Definition inPb (a : acc) : bool := Nat.ltb (aid a) tau && belowb (actx a) (aslot a).
Lemma inPb_spec : forall a, In a A -> (inPb a = true <-> inPr a).
Proof.
  intros a Ia. unfold inPb, inPr, inP. rewrite andb_true_iff, Nat.ltb_lt, belowb_spec. fold A. tauto.
Qed.
Definition pg (c : nat) : list (nat * node) :=
  flat_map (fun e => match gtm p N T c (eslot e) with Some t => if Nat.ltb t tau then [(t, NG c (eslot e))] else [] | None => [] end)
           (fin p N T c).
Definition PN : list (nat * node) := map (fun a => (aid a, NA a)) (filter inPb A) ++ flat_map pg (seq 0 (length p)).
Lemma PN_nodes : forall i n, In (i, n) PN -> In (i, n) (nodes_ p N T).
Proof.
  intros i n H. unfold PN in H. unfold nodes_. apply in_app_iff in H. apply in_or_app. destruct H as [H|H].
  - left. apply in_map_iff in H. destruct H as (a & E & I). apply filter_In in I. apply in_map_iff. exists a. tauto.
  - right. apply in_flat_map in H. destruct H as (c & Ic & H). apply in_flat_map. exists c. split; auto.
    unfold pg in H. apply in_flat_map in H. destruct H as (e & Ie & H). unfold guards_of. apply in_flat_map.
    exists e. split; auto. destruct (gtm p N T c (eslot e)) as [t|]; [|destruct H]. destruct (Nat.ltb t tau); [exact H|destruct H].
Qed.
Lemma PN_acc : forall a, inPr a -> In (aid a, NA a) PN.
Proof.
  intros a H. unfold PN. apply in_or_app. left. apply in_map_iff. exists a. split; auto. apply filter_In.
  destruct H as (Ia & H). split; [exact Ia|]. apply inPb_spec; [exact Ia|split; auto].
Qed.
Lemma PN_guard : forall c g t, gd p N T c g t -> c < length p -> t < tau -> In (t, NG c (eslot g)) PN.
Proof.
  intros c g t (Ig & Sg) Lc Lt. unfold PN. apply in_or_app. right. apply in_flat_map. exists c.
  split; [apply in_seq; lia|]. unfold pg. apply in_flat_map. exists g. split; auto. rewrite Sg.
  destruct (Nat.ltb_spec t tau); [left; reflexivity|lia].
Qed.
Lemma ctx_of : forall c g, In g (fin p N T c) -> c < length p.
Proof.
  intros c g I. destruct (lt_dec c (length p)); auto. exfalso. unfold fin in I. rewrite (no_code p c T N) in I by lia. destruct I.
Qed.
Lemma PN_inv : forall i n, In (i, n) PN ->
  (exists a, n = NA a /\ inPr a /\ aid a = i) \/
  (exists c g, n = NG c (eslot g) /\ gd p N T c g i /\ i < tau).
Proof.
  intros i n H. unfold PN in H. apply in_app_iff in H. destruct H as [H|H].
  - left. apply in_map_iff in H. destruct H as (a & E & I). injection E as <- <-. apply filter_In in I.
    destruct I as [Ia I]. exists a. split; auto. split; auto. apply inPb_spec; auto.
  - right. apply in_flat_map in H. destruct H as (c & _ & H). unfold pg in H. apply in_flat_map in H.
    destruct H as (g & Ig & H). destruct (gtm p N T c (eslot g)) as [t|] eqn:S_; [|destruct H]. destruct (Nat.ltb_spec t tau); [|destruct H].
    destruct H as [H|[]]. injection H as <- <-. exists c, g. split; auto. split; [split; auto|auto].
Qed.

(* ---------- the edges ---------- *)
Definition nontime : list (nat * nat) :=
  flat_map (fun u => flat_map (fun v => match snd u, snd v with
                                        | NG _ _, NG _ _ => if Nat.ltb (fst u) (fst v) then [(fst u, fst v)] else []
                                        | _, _ => [] end) PN) PN.
Definition polP (ps : list (nat * node)) : list (nat * nat) :=
  flat_map (fun u => flat_map (fun v => if Nat.eqb (nc (snd u)) (nc (snd v)) && Nat.ltb (nk (snd u)) (nk (snd v))
                                        then [(fst u, fst v)] else []) ps) ps.
Definition sinkid (i : nat) : bool := existsb (fun a => Nat.eqb (aid a) i && sinkb a) (filter inPb A).
Definition ns : list nat := nodup Nat.eq_dec (filter (fun i => negb (sinkid i)) (map fst PN)).
(* the edges among the nodes ps, on the vertices vs *)
Definition edges (ps : list (nat * node)) (vs : list nat) : list (nat * nat) :=
  filter (fun e => memn (fst e) vs && memn (snd e) vs) (cfl p N T wo ++ polP ps ++ nontime).
Definition E_ : list (nat * nat) := edges PN ns.

(* the order between accesses that the edges amount to *)
Definition cfG (i j : nat) : Prop := exists u v tu tv, inPr u /\ inPr v /\ cf p N T wo u v tu tv /\
  (between p N T v \/ (tu < tau /\ tv < tau)) /\ aid u = i /\ aid v = j.
Definition cfr (i j : nat) : Prop := cfG i j \/ hbn p N T i j.
Definition step (i j : nat) : Prop := cfr i j \/ pon p N T i j.

Lemma step_acyclic : forall i, ~ clos_trans nat step i i.
Proof.
  apply (cf_po_acyclic (pon p N T) (hbn p N T) cfr) with
    (unfollowed := fun i => exists a, In a A /\ aid a = i /\ ~ between p N T a).
  - intros i j k (a & b & Ia & Ib & E1 & L1 & <- & <-) (b' & d & Ib' & Id & E2 & L2 & Ej & <-).
    assert (b' = b) by (apply (same_aid _ _ Wfa); auto). subst b'. exists a, d. repeat split; auto; try congruence; lia.
  - intros i (a & b & Ia & Ib & _ & L & E1 & E2). assert (a = b) by (apply (same_aid _ _ Wfa); auto; congruence). subst. lia.
  - exact (po_split p N T wo W Ad).
  - intros z q [(u & v & tu & tv & Pu & Pv & C & G & <- & <-)|H] (a & Ia & Ea & Nb); [|exact H].
    assert (v = a) by (apply (same_aid _ _ Wfa); [exact (proj1 Pv)|exact Ia|congruence]). subst v.
    destruct G as [G|[L1 L2]]; [contradiction|]. exists u, a. split; auto. split; auto.
    apply (Mb u a tu tv C L1 L2). tauto.
  - intros z q s (a & b & <- & Eb & H) (b' & d & Ib' & Id & Ec & L & Ej & <-).
    pose proof H as (Ia & Ib & g1 & g2 & t1 & t2 & G1 & G2 & L1 & L2 & Lt).
    assert (b' = b) by (apply (same_aid _ _ Wfa); auto; congruence). subst b'.
    exists a, d. split; auto. split; auto. split; auto. split; auto. exists g1, g2, t1, t2. rewrite <- Ec.
    repeat split; auto; try apply G1; try apply G2; lia.
  - intros i H.
    assert (G : forall x y, clos_trans nat (fun a b => cfr a b \/ hbn p N T a b) x y -> clos_trans nat (R_ p N T wo) x y).
    { assert (One : forall x y, cfr x y -> clos_trans nat (R_ p N T wo) x y).
      { intros x y [(u & v & tu & tv & Pu & Pv & C & G & <- & <-)|B]; [|apply t_step; right; exact B].
        destruct (betb v) eqn:Bv.
        - apply betb_spec in Bv. apply t_step. exact (cf_R p N T wo W CF Ad u v tu tv C Bv).
        - destruct G as [G|[L1 L2]]; [apply betb_spec in G; congruence|].
          apply t_step. right. exists u, v. split; auto. split; auto. apply (Mb u v tu tv C L1 L2).
          intros [_ G]. apply betb_spec in G. congruence. }
      intros x y H9. induction H9 as [x y [C|B]|x y z _ I1 _ I2]; [auto|apply t_step; right; exact B|eapply t_trans; eauto]. }
    exact (R_acyclic p N T wo W CF Ad i (G i i H)).
Qed.

Lemma cf_path : forall z v tz tv, inPr z -> inPr v -> sinkb z = false -> sinkb v = false ->
  cf p N T wo z v tz tv -> clos_trans nat step (aid z) (aid v).
Proof.
  intros z v tz tv Pz Pv Sz Sv C.
  assert (Direct : between p N T v \/ (tz < tau /\ tv < tau) -> clos_trans nat step (aid z) (aid v)).
  { intros G. apply t_step. left. left. exists z, v, tz, tv. tauto. }
  destruct (betb v) eqn:Bv; [apply Direct; left; apply betb_spec; exact Bv|].
  assert (Nbv : ~ between p N T v) by (intros H; apply betb_spec in H; congruence).
  assert (Npv : pendb v = false) by (unfold sinkb in Sv; rewrite Bv in Sv; destruct (pendb v); [discriminate|reflexivity]).
  pose proof C as (Iz & Iv & Nc & x & pz & pv & wz & wv & Hz & Hv & L & Or).
  pose proof Pv as (_ & Av & _). pose proof Pz as (_ & Az & _).
  assert (Tv : tv < tau).
  { inversion Hv as [Rv|sv Jv Rev]; subst; [exact Av|]. destruct (lt_dec tv tau) as [|Ge]; auto. exfalso.
    assert (pendb v = true) by (apply pendb_spec; exists x, tv; split; [exact Jv|split; [exact Rev|lia]]). congruence. }
  destruct (lt_dec tz tau) as [Tz|Ge]; [apply Direct; right; auto|].
  (* z's item is its pending write *)
  assert (Wz : exists Rz : real T tz = true, In (x, tz) (awrites z) /\ pz = wplace T wo x tz /\ wz = true).
  { inversion Hz as [Rz|s0 Jz Rez]; subst; [lia|]. exists Rez. auto. }
  destruct Wz as (Rz & Jz & Epz & Ewz). subst pz wz.
  assert (Pe : pend z x tz) by (split; [exact Jz|split; [exact Rz|lia]]).
  assert (Ix : In x (tcells A)) by exact (wf_wc _ _ Wfa z x tz Iz Jz).
  inversion Hv as [Rv|sv Jv Rev]; subst pv tv wv.
  2:{ exfalso. destruct (lemA z x tz v sv Pz Pe Iv Jv Rev Tv L) as [_ G]. contradiction. }
  (* v loads what a later write b made *)
  unfold rplace in L. destruct (orig_spec p N T wo W Ad x Ix v Iv Rv) as [_ Sp].
  destruct (obsat (areads v) x) as [w|] eqn:Ob.
  2:{ change (orig T None x) with (@None wid) in L. unfold wplace in L. lia. }
  destruct Sp as [Iw [_ Sh]]. destruct (orig T (Some w) x) as [s1|] eqn:Oq; [|unfold wplace in L; lia].
  destruct Sh as (I1 & R1 & _).
  pose proof (orig_le x Ix _ w s1 Iw Oq) as Le1. pose proof (reads_obs v x w Iv Ob) as Lw.
  destruct (proj1 (O_in p N T wo Ad x Ix s1) I1) as (b & Ib & Jb).
  assert (Ns : s1 <> tz) by lia.
  assert (Lp : wplace T wo x tz < wplace T wo x s1).
  { assert (wplace T wo x s1 <> wplace T wo x tz); [|lia]. unfold wplace. intros Q.
    assert (index s1 (filter (real T) (wo x)) = index tz (filter (real T) (wo x))) by lia.
    apply index_inj in H; [contradiction|apply filter_In; auto|apply filter_In; auto].
    split; auto. apply (O_in p N T wo Ad x Ix). eauto. }
  destruct (lemA z x tz b s1 Pz Pe Ib Jb R1 ltac:(lia) Lp) as [Bz Bb].
  assert (Pb : inPr b).
  { apply (writer_inP v x s1 b Pv Rv); auto. rewrite Ob. exact Oq. }
  assert (Sb : sinkb b = false).
  { unfold sinkb. apply betb_spec in Bb. rewrite Bb. apply andb_false_r. }
  assert (Rbv : item T wo v x (S (wplace T wo x s1)) (aid v) false).
  { pose proof (it_r T wo v x Rv) as H. unfold rplace in H. rewrite Ob, Oq in H. exact H. }
  pose proof (it_w T wo b x s1 Jb R1) as Wb.
  assert (Nbz : b <> z).
  { intros ->. pose proof (wf_one _ _ Wfa z x tz s1 Iz Jz Jb). congruence. }
  assert (Nbv_ : b <> v).
  { intros ->. pose proof (aid_le_write v x s1 Iv Jb). lia. }
  assert (Czb : actx z <> actx b).
  { intros Ec. pose proof (cell_po p N T wo W Ad x b z _ _ _ _ _ _ Ib Iz Ec (not_eq_sym Nbz)
      (it_w T wo z x tz Jz Rz) Wb Lp eq_refl) as Q.
    (* z's store would have happened before b's *)
    destruct (acc_eval z Iz) as (ez & Iez & Sez & _ & _ & _ & _ & _). destruct (acc_eval b Ib) as (eb & Ieb & Seb & _).
    rewrite <- Ec in Ieb.
    destruct (acc_of p N T z Iz) as (e1 & (_ & I1e) & M1). destruct (fields T _ _ _ M1) as (_ & _ & _ & S1e & _ & W1 & _).
    destruct (acc_of p N T b Ib) as (e2 & (_ & I2e) & M2). destruct (fields T _ _ _ M2) as (_ & _ & _ & S2e & _ & W2 & _).
    rewrite <- Ec in I2e.
    assert (E1 : esp e1 = Some tz).
    { rewrite W1 in Jz. destruct (esp e1) as [s9|]; [|destruct Jz]. apply in_map_iff in Jz. destruct Jz as (y & E & _).
      injection E as _ E. rewrite E. reflexivity. }
    assert (E2 : esp e2 = Some s1).
    { rewrite W2 in Jb. destruct (esp e2) as [s9|]; [|destruct Jb]. apply in_map_iff in Jb. destruct Jb as (y & E & _).
      injection E as _ E. rewrite E. reflexivity. }
    assert (Below : In (NA b) [NA b]) by (left; reflexivity).
    destruct Pb as (_ & _ & Hb).
    pose proof (Hb e1) as Hc. rewrite <- Ec in Hc. specialize (Hc I1e ltac:(lia)).
    destruct (fields T _ _ _ M1) as (Ac1 & _).
    pose proof (comp_eff (actx z) e1 tz I1e Ac1 Hc (sp_eff e1 tz E1 (real_ok p N T wo W Ad (actx z) tz Rz e1 I1e E1))). lia. }
  assert (S1 : cfG (aid z) (aid b)).
  { exists z, b, tz, s1. split; auto. split; auto. split; [|split; [left; exact Bb|auto]].
    split; auto. split; auto. split; [exact Czb|]. exists x, (wplace T wo x tz), (wplace T wo x s1), true, true.
    split; auto. }
  apply (t_trans _ _ _ (aid b)); apply t_step; [left; left; exact S1|].
  destruct (Nat.eq_dec (actx b) (actx v)) as [Ec|Ec].
  - right. exists b, v. split; auto. split; auto. split; auto. split; auto.
    exact (cell_po p N T wo W Ad x v b _ _ _ _ _ _ Iv Ib Ec Nbv_ Wb Rbv ltac:(lia) eq_refl).
  - left. left. exists b, v, s1, (aid v). split; auto. split; auto. split; [|split; [right; lia|auto]].
    split; auto. split; auto. split; [exact Ec|]. exists x, (wplace T wo x s1), (S (wplace T wo x s1)), true, false. split; auto.
Qed.

(* ---------- paths through guards ---------- *)
Definition po_ (n m : node) : Prop := nc n = nc m /\ nk n < nk m.
Definition isG (n : node) : Prop := exists c k, n = NG c k.
Lemma id_node : forall i n m, In (i, n) PN -> In (i, m) PN -> n = m.
Proof. intros i n m H1 H2. apply (node_unique p N T wo W Ad i); apply PN_nodes; assumption. Qed.
Lemma node_id : forall i j n, In (i, n) PN -> In (j, n) PN -> i = j.
Proof. intros i j n H1 H2. apply (key_inj p N T wo W Ad i j n n); [apply PN_nodes; exact H1|apply PN_nodes; exact H2|reflexivity]. Qed.
(* the evaluations before a node of the part below the holes are complete *)
Lemma compl : forall i n e, In (i, n) PN -> In e (fin p N T (nc n)) -> eslot e < nk n -> comp (nc n) e.
Proof.
  intros i n e H Ie L. destruct (PN_inv i n H) as [(a & -> & (Ia & _ & Hb) & _)|(c & g & -> & Gd & Lt)].
  - exact (Hb e Ie L).
  - cbn [nc nk] in *. apply (complete_before c g i e Gd Ie L). lia.
Qed.
Lemma po_time : forall i j n m, In (i, n) PN -> In (j, m) PN -> po_ n m -> isG n \/ isG m -> i < j.
Proof.
  intros i j n m H1 H2 [Ec Lk_] G.
  destruct (PN_inv i n H1) as [(a & -> & (Ia & Aa & _) & Ei)|(c & g & -> & Gd & Lt)];
  destruct (PN_inv j m H2) as [(b & -> & (Ib & Ab & _) & Ej)|(d & h & -> & Gd' & Lt')]; cbn [nc nk] in Ec, Lk_.
  - destruct G as [(c0 & k0 & Q)|(c0 & k0 & Q)]; discriminate.
  - destruct (acc_eval a Ia) as (e & Ie & Se & Pe & Ac & _). rewrite <- Ei.
    destruct (acc_of p N T a Ia) as (e' & (_ & Ie') & Ma). destruct (fields T _ _ _ Ma) as (_ & Fp & _ & Sa & _).
    assert (e' = e) by (apply (outs_one p (actx a) T N); auto; congruence). subst e'. rewrite Ec in Ie.
    exact (guard_after p N T W R Fin d h j e (aid a) Gd' Ie Ac ltac:(lia) (first_eff p N T Fin d e _ Ie Fp)).
  - destruct (acc_eval b Ib) as (e & Ie & Se & Pe & Ac & _). rewrite <- Ej. rewrite <- Ec in Ie.
    exact (guard_before p N T W R Fin c g i e (aid b) Gd Ie Ac ltac:(lia) Pe).
  - subst d. exact (guard_guard p N T W R Fin c g i h j Gd Gd' Lk_).
Qed.
Definition gpath (i : nat) (n : node) (j : nat) (m : node) : Prop :=
  exists g G g' G', In (g, G) PN /\ In (g', G') PN /\ isG G /\ isG G' /\ (n = G \/ po_ n G) /\ g <= g' /\
    (G' = m \/ po_ G' m) /\ (po_ n G \/ g < g' \/ po_ G' m).
Definition S_ (i : nat) (n : node) (j : nat) (m : node) : Prop :=
  In (i, n) PN /\ In (j, m) PN /\ (po_ n m \/ gpath i n j m).
Lemma po_tr_ : forall a b d, po_ a b -> po_ b d -> po_ a d.
Proof. intros a b d [E1 L1] [E2 L2]. split; [congruence|lia]. Qed.
Lemma S_trans : forall i n j m k q, S_ i n j m -> S_ j m k q -> S_ i n k q.
Proof.
  intros i n j m k q (Hn & Hm & P1_) (_ & Hq & P2_). split; auto. split; auto.
  destruct P1_ as [P|(g1 & G1 & g2 & G2 & I1 & I2 & K1 & K2 & A1 & Le1 & B1 & Str1)];
  destruct P2_ as [Q|(g3 & G3 & g4 & G4 & I3 & I4 & K3 & K4 & A2 & Le2 & B2 & Str2)].
  - left. exact (po_tr_ _ _ _ P Q).
  - right. exists g3, G3, g4, G4. repeat (split; auto).
    + right. destruct A2 as [<-|A2]; [exact P|exact (po_tr_ _ _ _ P A2)].
    + left. destruct A2 as [<-|A2]; [exact P|exact (po_tr_ _ _ _ P A2)].
  - right. exists g1, G1, g2, G2. repeat (split; auto).
    + right. destruct B1 as [->|B1]; [exact Q|exact (po_tr_ _ _ _ B1 Q)].
    + right. right. destruct B1 as [->|B1]; [exact Q|exact (po_tr_ _ _ _ B1 Q)].
  - (* two stretches through guards: the guard leaving the first is not later than that entering the second *)
    assert (Mid : g2 <= g3 /\ ((po_ G2 m \/ po_ m G3) -> g2 < g3)).
    { destruct B1 as [E1|B1], A2 as [E2|A2].
      - subst G2. subst G3. pose proof (node_id g2 j m I2 Hm). pose proof (node_id g3 j m I3 Hm). subst. split; [lia|].
        intros [X|X]; destruct X; lia.
      - subst G2. pose proof (node_id g2 j m I2 Hm). subst g2.
        pose proof (po_time j g3 m G3 Hm I3 A2 (or_intror K3)). split; [lia|auto].
      - subst G3. pose proof (node_id g3 j m I3 Hm). subst g3.
        pose proof (po_time g2 j G2 m I2 Hm B1 (or_introl K2)). split; [lia|auto].
      - pose proof (po_time g2 g3 G2 G3 I2 I3 (po_tr_ _ _ _ B1 A2) (or_introl K2)). split; [lia|auto]. }
    destruct Mid as [Mle Mlt].
    right. exists g1, G1, g4, G4. repeat (split; auto). { lia. }
    destruct Str1 as [X|[X|X]]; [left; exact X|right; left; lia|right; left].
    assert (g2 < g3) by (apply Mlt; left; exact X). lia.
Qed.
Lemma S_irr : forall i n, ~ S_ i n i n.
Proof.
  intros i n (Hn & _ & [[_ L]|(g & G & g' & G' & I1 & I2 & K1 & K2 & A1 & Le & B1 & Str)]); [lia|].
  destruct A1 as [E1|A1], B1 as [E2|B1].
  - subst G. subst G'. pose proof (node_id g i n I1 Hn). pose proof (node_id g' i n I2 Hn). subst.
    destruct Str as [[_ X]|[X|[_ X]]]; lia.
  - subst G. pose proof (node_id g i n I1 Hn). subst g. pose proof (po_time g' i G' n I2 Hn B1 (or_introl K2)). lia.
  - subst G'. pose proof (node_id g' i n I2 Hn). subst g'. pose proof (po_time i g n G Hn I1 A1 (or_intror K1)). lia.
  - pose proof (po_time i g n G Hn I1 A1 (or_intror K1)). pose proof (po_time g' i G' n I2 Hn B1 (or_introl K2)). lia.
Qed.
Lemma S_acc : forall a b, In a A -> In b A -> S_ (aid a) (NA a) (aid b) (NA b) -> step (aid a) (aid b).
Proof.
  intros a b Ia Ib (Hn & Hm & [P|(g & G & g' & G' & I1 & I2 & K1 & K2 & A1 & Le & B1 & _)]).
  - right. destruct P as [Ec L]. exists a, b. auto 10.
  - destruct K1 as (c & k & ->). destruct K2 as (d & l & ->).
    destruct A1 as [|A1]; [discriminate|]. destruct B1 as [|B1]; [discriminate|].
    left. right. exists a, b. split; auto. split; auto. split; auto. split; auto.
    destruct (PN_inv g (NG c k) I1) as [(z & Q & _)|(c9 & e & Q & Gd & _)]; [discriminate|]. injection Q as -> ->.
    destruct (PN_inv g' (NG d l) I2) as [(z & Q & _)|(d9 & e' & Q & Gd' & _)]; [discriminate|]. injection Q as -> ->.
    destruct A1 as [C1 L1], B1 as [C2 L2]. cbn [nc nk] in C1, L1, C2, L2.
    exists e, e', g, g'. rewrite C1, <- C2. auto 10.
Qed.
Definition reachn (i : nat) (n : node) (j : nat) (m : node) : Prop :=
  S_ i n j m \/ exists a b, inPr a /\ inPr b /\ (NA a = n /\ aid a = i \/ S_ i n (aid a) (NA a)) /\
     clos_trans nat step (aid a) (aid b) /\ (NA b = m /\ aid b = j \/ S_ (aid b) (NA b) j m).
Lemma reach_tr : forall i n j m k q, In (j, m) PN -> reachn i n j m -> reachn j m k q -> reachn i n k q.
Proof.
  intros i n j m k q Hm [P1_|(a & b & Pa & Pb & Na & C1 & Mb_)] [P2_|(c & d & Pc & Pd & Mc & C2 & Kd)].
  - left. exact (S_trans _ _ _ _ _ _ P1_ P2_).
  - right. exists c, d. split; auto. split; auto. split; [|auto]. right.
    destruct Mc as [[E1 E2]|Mc]; [rewrite E1, E2; exact P1_|exact (S_trans _ _ _ _ _ _ P1_ Mc)].
  - right. exists a, b. split; auto. split; auto. split; auto. split; auto. right.
    destruct Mb_ as [[E1 E2]|Mb_]; [rewrite E1, E2; exact P2_|exact (S_trans _ _ _ _ _ _ Mb_ P2_)].
  - right. exists a, d. split; auto. split; auto. split; auto. split; [|auto].
    assert (J : b = c \/ S_ (aid b) (NA b) (aid c) (NA c)).
    { destruct Mb_ as [[E1 E2]|Mb_], Mc as [[E3 E4]|Mc].
      - left. congruence.
      - right. rewrite E1, E2. exact Mc.
      - right. rewrite E3, E4. exact Mb_.
      - right. exact (S_trans _ _ _ _ _ _ Mb_ Mc). }
    destruct J as [<-|J]; [exact (t_trans _ _ _ _ _ C1 C2)|].
    refine (t_trans _ _ _ _ _ C1 (t_trans _ _ _ _ _ (t_step _ _ _ _ _) C2)).
    apply S_acc; [exact (proj1 Pb)|exact (proj1 Pc)|exact J].
Qed.

Lemma ns_PN : forall i, In i ns -> exists n, In (i, n) PN.
Proof.
  intros i H. unfold ns in H. apply nodup_In in H. apply filter_In in H. destruct H as [H _].
  apply in_map_iff in H. destruct H as ((j, n) & E & I). cbn in E. subst j. eauto.
Qed.
Lemma ns_lt : forall i, In i ns -> i < tau.
Proof.
  intros i H. destruct (ns_PN i H) as (n & Hn).
  destruct (PN_inv i n Hn) as [(b & _ & Pb & E)|(c & g & _ & _ & L)]; [|exact L].
  pose proof (proj1 (proj2 Pb)). lia.
Qed.
Lemma acc_id : forall u i n, In u A -> aid u = i -> In (i, n) PN -> n = NA u /\ inPr u.
Proof.
  intros u i n Iu Eu H. assert (n = NA u).
  { apply (node_unique p N T wo W Ad i); [apply PN_nodes; exact H|]. rewrite <- Eu. apply acc_node. exact Iu. }
  subst n. split; auto. destruct (PN_inv i (NA u) H) as [(a & E & Pa & _)|(c & g & E & _)]; [|discriminate].
  injection E as ->. exact Pa.
Qed.
Lemma ns_nonsink : forall a, inPr a -> In (aid a) ns -> sinkb a = false.
Proof.
  intros a Pa H. unfold ns in H. apply nodup_In in H. apply filter_In in H. destruct H as [_ H].
  apply negb_true_iff in H. destruct (sinkb a) eqn:Q; auto. unfold sinkid in H.
  assert (T9 : existsb (fun a0 => Nat.eqb (aid a0) (aid a) && sinkb a0) (filter inPb A) = true).
  { apply existsb_exists. exists a. split; [apply filter_In; split; [exact (proj1 Pa)|apply inPb_spec; [exact (proj1 Pa)|exact Pa]]|].
    rewrite Nat.eqb_refl, Q. reflexivity. }
  congruence.
Qed.
Lemma edge_reach : forall i j n m, In (i, j) E_ -> In (i, n) PN -> In (j, m) PN -> reachn i n j m.
Proof.
  intros i j n m H Hn Hm. unfold E_, edges in H. apply filter_In in H. destruct H as [H Ins]. cbn [fst snd] in Ins.
  apply andb_true_iff in Ins. destruct Ins as [Ii Ij]. apply memn_in in Ii, Ij.
  apply in_app_iff in H. destruct H as [H|H]; [|apply in_app_iff in H; destruct H as [H|H]].
  - apply (cfl_spec p N T wo R Fin) in H. destruct H as (u & v & tu & tv & C & Eu & Ev).
    pose proof C as (Iu & Iv & _). destruct (acc_id u i n Iu Eu Hn) as [-> Pu]. destruct (acc_id v j m Iv Ev Hm) as [-> Pv].
    right. exists u, v. split; auto. split; auto. split; [left; auto|]. split; [|left; auto].
    apply (cf_path u v tu tv Pu Pv); auto; apply ns_nonsink; auto; congruence.
  - unfold polP in H. apply in_flat_map in H. destruct H as ((i0, n0) & I0 & H). apply in_flat_map in H.
    destruct H as ((j0, m0) & J0 & H). cbn [fst snd] in H. destruct (Nat.eqb_spec (nc n0) (nc m0)); [|destruct H].
    destruct (Nat.ltb_spec (nk n0) (nk m0)); [|destruct H]. destruct H as [H|[]]. injection H as -> ->.
    rewrite (id_node i n n0 Hn I0), (id_node j m m0 Hm J0). left. split; auto. split; auto. left. split; auto.
  - unfold nontime in H. apply in_flat_map in H. destruct H as ((i0, n0) & I0 & H). apply in_flat_map in H.
    destruct H as ((j0, m0) & J0 & H). cbn [fst snd] in H. destruct n0 as [|c k]; [destruct H|]. destruct m0 as [|d l]; [destruct H|].
    destruct (Nat.ltb_spec i0 j0); [|destruct H]. destruct H as [H|[]]. injection H as -> ->.
    rewrite (id_node i n _ Hn I0), (id_node j m _ Hm J0). left. split; auto. split; auto. right.
    exists i, (NG c k), j, (NG d l). split; auto. split; auto. split; [exists c, k; reflexivity|].
    split; [exists d, l; reflexivity|]. split; [left; reflexivity|]. split; [lia|]. split; [left; reflexivity|]. right. left. lia.
Qed.
Lemma E_ends : forall i j, In (i, j) E_ -> In i ns /\ In j ns.
Proof.
  intros i j H. unfold E_, edges in H. apply filter_In in H. destruct H as [_ H]. cbn [fst snd] in H.
  apply andb_true_iff in H. destruct H as [H1 H2]. apply memn_in in H1, H2. auto.
Qed.
Lemma E_acyclic : acyclic E_.
Proof.
  intros i H.
  assert (Path : forall x y, clos_trans nat (erel E_) x y -> (exists q, In (y, q) PN) /\
             forall n m, In (x, n) PN -> In (y, m) PN -> reachn x n y m).
  { intros x y H9. induction H9 as [x y H9|x z y H1 [(qz & Hz) I1] H2 [Ey I2]].
    - split; [apply ns_PN; exact (proj2 (E_ends x y H9))|]. intros n m Hn Hm. exact (edge_reach x y n m H9 Hn Hm).
    - split; auto. intros n m Hn Hm. exact (reach_tr x n z qz y m Hz (I1 n qz Hn Hz) (I2 qz m Hz Hm)). }
  destruct (Path i i H) as [(n & Hn) G]. destruct (G n n Hn Hn) as [S9|(a & b & Pa & Pb & Na & C & Mb_)].
  { exact (S_irr i n S9). }
  apply (step_acyclic (aid a)).
  assert (J : b = a \/ S_ (aid b) (NA b) (aid a) (NA a)).
  { destruct Mb_ as [[E1 E2]|Mb_], Na as [[E3 E4]|Na].
    - left. congruence.
    - right. rewrite E1, E2. exact Na.
    - right. rewrite E3, E4. exact Mb_.
    - right. exact (S_trans _ _ _ _ _ _ Mb_ Na). }
  destruct J as [->|J]; [exact C|]. apply (t_trans _ _ _ _ _ C). apply t_step. apply S_acc; [exact (proj1 Pb)|exact (proj1 Pa)|exact J].
Qed.

(* ---------- the list ---------- *)
Lemma split_in : forall {X} (o1 : list X) i o2 l1 j l2 l3, NoDup (o1 ++ i :: o2) ->
  o1 ++ i :: o2 = l1 ++ j :: l2 ++ i :: l3 -> In j o1.
Proof.
  intros X o1. induction o1 as [|x o1 IH]; intros i o2 l1 j l2 l3 Nd E.
  - exfalso. cbn in E, Nd. apply NoDup_cons_iff in Nd. destruct Nd as [Ni _]. destruct l1 as [|y l1]; cbn in E; injection E as Ex Et.
    + apply Ni. rewrite Et. apply in_or_app. right. left. reflexivity.
    + apply Ni. rewrite Et. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
  - cbn [app] in E, Nd. apply NoDup_cons_iff in Nd. destruct Nd as [_ Nd]. destruct l1 as [|y l1]; cbn in E; injection E as Ex Et.
    + left. exact Ex.
    + right. exact (IH i o2 l1 j l2 l3 Nd Et).
Qed.
Lemma accof_split : forall l h a t, accof l = h ++ a :: t -> exists hn tn, l = hn ++ NA a :: tn /\ accof hn = h.
Proof.
  induction l as [|n l IH]; intros h a t E.
  - destruct h; discriminate.
  - destruct n as [b|c k]; cbn [accof flat_map app] in E; fold (accof l) in E.
    + destruct h as [|y h]; cbn in E; injection E as E1 E2.
      * subst b. exists [], l. auto.
      * destruct (IH h a t E2) as (hn & tn & -> & Ha). exists (NA b :: hn), tn. split; [reflexivity|].
        cbn [accof flat_map app]. fold (accof hn). congruence.
    + destruct (IH h a t E) as (hn & tn & -> & Ha). exists (NG c k :: hn), tn. split; [reflexivity|exact Ha].
Qed.
Lemma accof_in : forall l a, In a (accof l) <-> In (NA a) l.
Proof.
  intros l a. unfold accof. rewrite in_flat_map. split.
  - intros (n & In_ & H). destruct n as [b|]; [|destruct H]. destruct H as [->|[]]. exact In_.
  - intros H. exists (NA a). split; auto. left. reflexivity.
Qed.
Lemma accof_nodup : forall l, NoDup (map (fun n => (nc n, nk n)) l) -> NoDup (accof l).
Proof.
  induction l as [|n l IH]; intros Nd; [constructor|]. cbn [map] in Nd. apply NoDup_cons_iff in Nd.
  destruct Nd as [Nx Nd]. destruct n as [a|c k]; cbn [accof flat_map app]; fold (accof l); [|exact (IH Nd)].
  constructor; [|exact (IH Nd)]. intros H. apply Nx. apply in_map_iff. exists (NA a). split; [reflexivity|].
  apply accof_in. exact H.
Qed.

(* an access whose evaluation is complete has all its parts before tau, so it is not a sink *)
Lemma done_access : forall a e, In a A -> In e (fin p N T (actx a)) -> eslot e = aslot a -> comp (actx a) e ->
  aid a < tau /\ sinkb a = false.
Proof.
  intros a e Ia Ie Se Cm. destruct (acc_of p N T a Ia) as (e' & (_ & Ie') & Ma).
  destruct (fields T _ _ _ Ma) as (Ac & Fp & _ & Sa & _ & Wa & _).
  assert (e' = e) by (apply (outs_one p (actx a) T N); auto; congruence). subst e'.
  split; [exact (comp_eff (actx a) e _ Ie Ac Cm (first_eff p N T Fin (actx a) e _ Ie Fp))|].
  unfold sinkb. destruct (pendb a) eqn:Pd; [|reflexivity]. exfalso. apply pendb_spec in Pd.
  destruct Pd as (x & s & J & Rs & Ge). rewrite Wa in J. destruct (esp e) as [s0|] eqn:Es; [|destruct J].
  assert (s0 = s) by (apply in_map_iff in J; destruct J as (y & Q & _); congruence). subst s0.
  pose proof (comp_eff (actx a) e s Ie Ac Cm (sp_eff e s Es (real_ok p N T wo W Ad (actx a) s Rs e Ie Es))). lia.
Qed.

(* ---------- the list, with the accesses X run ahead ---------- *)
Section Ahead.
Variable X : list acc.
Definition PNx : list (nat * node) := map (fun a => (aid a, NA a)) X ++ PN.
Definition nsx : list nat := map aid X ++ ns.
Notation Ex := (edges PNx nsx).
Hypothesis Xin : forall a, In a X -> In a A /\ aid a = tau /\ below_hole p N T tau (actx a) (aslot a).
Hypothesis Xnd : NoDup (map aid X).

Lemma Xat : forall i, In i (map aid X) -> i = tau.
Proof. intros i H. apply in_map_iff in H. destruct H as (a & <- & H). exact (proj1 (proj2 (Xin a H))). Qed.
Lemma PNx_nodes : forall i n, In (i, n) PNx -> In (i, n) (nodes_ p N T).
Proof.
  intros i n H. apply in_app_iff in H. destruct H as [H|H]; [|exact (PN_nodes i n H)].
  apply in_map_iff in H. destruct H as (a & E & I). injection E as <- <-. exact (acc_node p N T a (proj1 (Xin a I))).
Qed.
Lemma idx_node : forall i n m, In (i, n) PNx -> In (i, m) PNx -> n = m.
Proof. intros i n m H1 H2. apply (node_unique p N T wo W Ad i); apply PNx_nodes; assumption. Qed.
Lemma node_idx : forall i j n, In (i, n) PNx -> In (j, n) PNx -> i = j.
Proof. intros i j n H1 H2. apply (key_inj p N T wo W Ad i j n n); [apply PNx_nodes; exact H1|apply PNx_nodes; exact H2|reflexivity]. Qed.
Lemma complx : forall i n e, In (i, n) PNx -> In e (fin p N T (nc n)) -> eslot e < nk n -> comp (nc n) e.
Proof.
  intros i n e H Ie L. apply in_app_iff in H. destruct H as [H|H]; [|exact (compl i n e H Ie L)].
  apply in_map_iff in H. destruct H as (a & E & I). injection E as <- <-. exact (proj2 (proj2 (Xin a I)) e Ie L).
Qed.

Hypothesis Xacy : acyclic Ex.
(* a predecessor of an access run ahead that is not between guards is ordered before it, and no sink
   precedes it *)
Hypothesis Xpred : forall a u tu, In a X -> cf p N T wo u a tu (aid a) -> tu < tau -> aid u < tau ->
  ~ between p N T u -> hb_ p N T u a.
Hypothesis Xsink : forall a u tu tv, In a X -> cf p N T wo u a tu tv -> aid u < tau -> sinkb u = true -> False.

Theorem P_order_ahead : exists L,
  NoDup (map (fun n => (nc n, nk n)) L) /\
  (forall n, In n L -> okn p N T n) /\
  (forall h n t, L = h ++ n :: t -> forall j, j < nk n -> sync p N T (nc n) j ->
     exists m, In m h /\ nc m = nc n /\ nk m = j) /\
  (forall h a t x, L = h ++ NA a :: t -> reads a x -> M T (accof h) x = osym T (areads a) x) /\
  (forall a, In (NA a) L <-> inPr a \/ In a X) /\
  (forall c k, In (NG c k) L <-> exists g, guard_at p N T c k g /\ g < tau) /\
  (forall h t c k d j g g', L = h ++ NG c k :: t -> guard_at p N T c k g -> guard_at p N T d j g' -> g' < g ->
     In (NG d j) h) /\
  (forall u v tu tv, cf p N T wo u v tu tv -> In u (accof L) -> In v (accof L) -> before (accof L) u v).
Proof.
  assert (Ndn : NoDup nsx).
  { apply NoDup_app; [exact Xnd|apply NoDup_nodup|]. intros i H I. apply Xat in H. apply ns_lt in I. lia. }
  destruct (topo Ex Xacy (length nsx) nsx (le_n _) Ndn) as (o & Ndo & In_o & Ord_).
  set (sinks := filter sinkb (filter inPb A)).
  set (ids := o ++ map aid sinks).
  set (g := fun i => match find (fun q : nat * node => Nat.eqb (fst q) i) PNx with Some q => snd q | None => NG 0 0 end).
  assert (Gp : forall i n, In (i, n) PNx -> g i = n).
  { intros i n H. unfold g. destruct (find _ PNx) as [[i1 n1]|] eqn:F.
    - apply find_some in F. destruct F as [I1 E1]. cbn in E1. apply Nat.eqb_eq in E1. subst i1. exact (idx_node i n1 n I1 H).
    - pose proof (find_none _ _ F _ H) as Q. cbn in Q. rewrite Nat.eqb_refl in Q. discriminate. }
  assert (Sk : forall a, In a sinks -> inPr a /\ sinkb a = true).
  { intros a H. apply filter_In in H. destruct H as [H Q]. apply filter_In in H. destruct H as [Ia H].
    split; auto. apply inPb_spec; auto. }
  assert (NodeOf : forall a, inPr a \/ In a X -> In (aid a, NA a) PNx).
  { intros a [H|H]; apply in_or_app; [right; exact (PN_acc a H)|left].
    apply in_map_iff. exists a. auto. }
  assert (Idp : forall i, In i ids -> In (i, g i) PNx).
  { intros i H. apply in_app_iff in H. destruct H as [H|H].
    - apply In_o, in_app_iff in H. destruct H as [H|H].
      + apply in_map_iff in H. destruct H as (a & <- & H).
        rewrite (Gp _ _ (NodeOf a (or_intror H))). exact (NodeOf a (or_intror H)).
      + destruct (ns_PN i H) as (n & Hn). assert (Hn' : In (i, n) PNx) by (apply in_or_app; right; exact Hn).
        rewrite (Gp i n Hn'). exact Hn'.
    - apply in_map_iff in H. destruct H as (a & <- & H). destruct (Sk a H) as [Pa _].
      rewrite (Gp _ _ (NodeOf a (or_introl Pa))). exact (NodeOf a (or_introl Pa)). }
  assert (NsNot : forall a, In a sinks -> ~ In (aid a) nsx).
  { intros a H I. destruct (Sk a H) as [Pa Q]. apply in_app_iff in I. destruct I as [I|I].
    - apply Xat in I. pose proof (proj1 (proj2 Pa)). lia.
    - rewrite (ns_nonsink a Pa I) in Q. discriminate. }
  assert (All : forall i n, In (i, n) PNx -> In i ids).
  { intros i n H. apply in_or_app. apply in_app_iff in H. destruct H as [H|H].
    { left. apply In_o, in_or_app. left. apply in_map_iff in H. destruct H as (a & E & I).
      injection E as <- <-. apply in_map. exact I. }
    destruct (sinkid i) eqn:Q.
    - right. unfold sinkid in Q. apply existsb_exists in Q. destruct Q as (a & Ia & Q). apply andb_true_iff in Q.
      destruct Q as [Q1 Q2]. apply Nat.eqb_eq in Q1. apply in_map_iff. exists a. split; auto. apply filter_In. auto.
    - left. apply In_o, in_or_app. right. unfold ns. apply nodup_In. apply filter_In. split; [|rewrite Q; reflexivity].
      apply in_map_iff. exists (i, n). auto. }
  assert (Ndi : NoDup ids).
  { assert (Nds : NoDup (map aid sinks)).
    { assert (NA_ : NoDup (map aid A)) by exact (wf_ids _ _ Wfa).
      assert (G : forall (f : acc -> bool) l, NoDup (map aid l) -> NoDup (map aid (filter f l))).
      { intros f l. induction l as [|x l IH]; intros Nd; [constructor|]. cbn [map] in Nd. apply NoDup_cons_iff in Nd.
        destruct Nd as [Nx Nd]. cbn [filter]. destruct (f x); [|auto]. cbn [map]. constructor; [|auto].
        intros H. apply Nx. apply in_map_iff in H. destruct H as (y & E & I). apply in_map_iff. exists y. split; auto.
        apply filter_In in I. tauto. }
      apply G. apply G. exact NA_. }
    unfold ids. clear - Ndo Nds NsNot In_o. induction o as [|x o0 IH]; [exact Nds|].
    apply NoDup_cons_iff in Ndo. destruct Ndo as [Nx Nd0]. cbn [app]. constructor.
    - intros H. apply in_app_iff in H. destruct H as [H|H]; [contradiction|].
      apply in_map_iff in H. destruct H as (a & E & I). apply (NsNot a I). rewrite E. apply In_o. left. reflexivity.
    - assert (Sub : forall i, In i o0 -> In i nsx) by (intros i I; apply In_o; right; exact I).
      clear IH In_o Nx. induction o0 as [|y o1 IH1]; [exact Nds|].
      apply NoDup_cons_iff in Nd0. destruct Nd0 as [Ny Nd1]. cbn [app]. constructor.
      + intros H. apply in_app_iff in H. destruct H as [H|H]; [contradiction|].
        apply in_map_iff in H. destruct H as (a & E & I). apply (NsNot a I). rewrite E. apply Sub. left. reflexivity.
      + apply IH1; auto. intros i9 I9. apply Sub. right. exact I9. }
  set (L := map g ids).
  assert (InL : forall n, In n L -> exists i, In i ids /\ In (i, n) PNx).
  { intros n H. apply in_map_iff in H. destruct H as (i & <- & I). exists i. split; auto. }
  assert (LIn : forall i n, In (i, n) PNx -> In n L).
  { intros i n H. rewrite <- (Gp i n H). apply in_map. exact (All i n H). }
  (* what comes before in L *)
  assert (Bef : forall h n t m i j, L = h ++ n :: t -> In (j, m) PNx -> In (i, n) PNx -> In j nsx ->
                  (In i nsx -> In (j, i) Ex) -> In m h).
  { intros h n t m i j E Hm Hn Jn He. unfold L in E. apply map_eq_app in E. destruct E as (i1 & i2 & Ei & E1 & E2).
    destruct i2 as [|i' i2]; [discriminate|]. cbn in E2. injection E2 as E2 E3.
    assert (i' = i).
    { apply (node_idx i' i n); auto. rewrite <- E2. apply Idp. rewrite Ei. apply in_or_app. right. left. reflexivity. }
    subst i'. assert (Ji : In j i1).
    { assert (Jo : In j o) by (apply In_o; exact Jn).
      pose proof Ndi as Nd9. rewrite Ei in Nd9. unfold ids in Ei.
      destruct (in_dec Nat.eq_dec i o) as [Io|No].
      - assert (Ino : In i nsx) by (apply In_o; exact Io).
        destruct (Ord_ j i (He Ino) Jn Ino) as (l1 & l2 & l3 & Eo).
        apply (split_in i1 i i2 l1 j l2 (l3 ++ map aid sinks) Nd9). rewrite <- Ei, Eo.
        repeat (rewrite <- ?app_assoc; cbn [app]). reflexivity.
      - (* a sink stands after every node that is not one *)
        assert (G : forall (x y : list nat) u v, ~ In i x -> x ++ y = u ++ i :: v -> incl x u).
        { induction x as [|z x IH]; intros y u v Ni Q; [intros w []|]. destruct u as [|z' u]; cbn in Q; injection Q as Q1 Q2.
          - destruct Ni. left. exact Q1.
          - subst z'. intros w [->|Hw]; [left; reflexivity|right]. apply (IH y u v); auto. intros H. apply Ni. right. exact H. }
        exact (G o (map aid sinks) i1 i2 No Ei j Jo). }
    rewrite <- E1. rewrite <- (Gp j m Hm). apply in_map. exact Ji. }
  assert (NsId : forall i n, In (i, n) PNx -> (forall a, n = NA a -> ~ In a X -> sinkb a = false) -> In i nsx).
  { intros i n H Q. apply All in H as H9. apply in_app_iff in H9. destruct H9 as [H9|H9]; [apply In_o; exact H9|].
    exfalso. apply in_map_iff in H9. destruct H9 as (a & E & I). destruct (Sk a I) as [Pa Sa].
    assert (n = NA a) by (apply (idx_node i); [exact H|rewrite <- E; apply NodeOf; left; exact Pa]).
    assert (Na : ~ In a X) by (intros J; destruct (Xin a J) as (_ & Q9 & _); pose proof (proj1 (proj2 Pa)); lia).
    rewrite (Q a H0 Na) in Sa. discriminate. }
  assert (Po_edge : forall i j n m, In (i, n) PNx -> In (j, m) PNx -> po_ n m -> In i nsx -> In j nsx -> In (i, j) Ex).
  { intros i j n m Hn Hm [Ec L9] Ii Ij. unfold Ex, edges. apply filter_In. split.
    - apply in_or_app. right. apply in_or_app. left. unfold polP. apply in_flat_map. exists (i, n). split; auto.
      apply in_flat_map. exists (j, m). split; auto. cbn [fst snd]. rewrite Ec, Nat.eqb_refl.
      destruct (Nat.ltb_spec (nk n) (nk m)); [left; reflexivity|lia].
    - cbn [fst snd]. apply andb_true_iff. split; apply memn_in; assumption. }
  assert (Nd : NoDup (map (fun n => (nc n, nk n)) L)).
  { unfold L. rewrite map_map.
    assert (G : forall l, NoDup l -> incl l ids -> NoDup (map (fun x => (nc (g x), nk (g x))) l)).
    { induction l as [|x l IH]; intros N9 I9; [constructor|]. apply NoDup_cons_iff in N9. destruct N9 as [Nx N9].
      cbn [map]. constructor; [|apply IH; auto; intros y Hy; apply I9; right; exact Hy].
      intros H. apply in_map_iff in H. destruct H as (y & Ey & Iy). apply Nx.
      replace x with y; auto. apply (key_inj p N T wo W Ad y x (g y) (g x));
        [apply PNx_nodes, Idp, I9; right; exact Iy|apply PNx_nodes, Idp, I9; left; reflexivity|exact Ey]. }
    apply G; auto. apply incl_refl. }
  assert (Ok : forall n, In n L -> okn p N T n).
  { intros n H. destruct (InL n H) as (i & _ & Hn). exact (node_ok p N T W i n (PNx_nodes i n Hn)). }
  assert (Po : forall h n t, L = h ++ n :: t -> forall j, j < nk n -> sync p N T (nc n) j ->
                 exists m, In m h /\ nc m = nc n /\ nk m = j).
  { intros h n t E j Lj Sj.
    assert (In_ : In n L) by (rewrite E; apply in_or_app; right; left; reflexivity).
    destruct (InL n In_) as (i & _ & Hn). destruct (node_sync p N T W n (Ok n In_)) as [Ln _].
    destruct (sync_node p N T wo W Ad (nc n) j ltac:(lia) Sj) as (i2 & m & Hm & Cm & Km).
    assert (Pm : In (i2, m) PNx /\ In i2 nsx).
    { destruct (in_nodes p N T i2 m Hm) as [(a & -> & Ia & Ea)|(c & gg & -> & Lc & Gg)].
      - cbn [nc nk] in Cm, Km. destruct (acc_eval a Ia) as (e & Ie & Se & _).
        assert (Ce : comp (actx a) e) by (rewrite Cm; apply (complx i n e Hn); [rewrite <- Cm; exact Ie|lia]).
        destruct (done_access a e Ia Ie Se Ce) as [La_ Sa].
        assert (Pa : inPr a).
        { split; [exact Ia|]. split; [exact La_|]. intros e9 I9 L9. rewrite Cm. apply (complx i n e9 Hn); [rewrite <- Cm; exact I9|lia]. }
        rewrite <- Ea. split; [exact (NodeOf a (or_introl Pa))|]. apply (NsId _ _ (NodeOf a (or_introl Pa))).
        intros a9 Q _. injection Q as <-. exact Sa.
      - cbn [nc nk] in Cm, Km.
        assert (Ce : comp c gg) by (rewrite Cm; apply (complx i n gg Hn); [rewrite <- Cm; exact (proj1 Gg)|lia]).
        apply (complete_gd c gg i2 Gg) in Ce.
        assert (Pg : In (i2, NG c (eslot gg)) PNx) by (apply in_or_app; right; apply PN_guard; [exact Gg|exact Lc|exact Ce]).
        split; [exact Pg|]. apply (NsId _ _ Pg). intros a Q. discriminate. }
    destruct Pm as [Hm9 I2]. exists m. split; [|auto].
    apply (Bef h n t m i i2 E Hm9 Hn I2). intros Ii. apply (Po_edge i2 i m n); auto. split; [exact Cm|lia]. }
  assert (MemA : forall a, In (NA a) L <-> inPr a \/ In a X).
  { intros a. split.
    - intros H. destruct (InL _ H) as (i & _ & Hn). apply in_app_iff in Hn. destruct Hn as [Hn|Hn].
      + apply in_map_iff in Hn. destruct Hn as (b & Q & I). injection Q as _ <-. right. exact I.
      + left. destruct (PN_inv i _ Hn) as [(b & Q & Pb & _)|(c & e & Q & _)]; [|discriminate].
        injection Q as ->. exact Pb.
    - intros H. exact (LIn _ _ (NodeOf a H)). }
  set (La := accof L).
  assert (Sub : forall a, In a La -> In a A).
  { intros a H. apply accof_in, MemA in H. destruct H as [H|H]; [exact (proj1 H)|exact (proj1 (Xin a H))]. }
  assert (InLa : forall a, In a La <-> inPr a \/ In a X) by (intros a; unfold La; rewrite accof_in; apply MemA).
  assert (Lift : forall u v, In v La -> (forall hn tn, L = hn ++ NA v :: tn -> In (NA u) hn) -> before La u v).
  { intros u v Iv H. apply in_split in Iv. destruct Iv as (h & t & E). unfold La in E.
    destruct (accof_split L h v t E) as (hn & tn & E2 & Ha). specialize (H hn tn E2).
    assert (Ih : In u h) by (rewrite <- Ha; apply accof_in; exact H).
    apply in_split in Ih. destruct Ih as (h1 & h2 & Eh). exists h1, h2, t. unfold La. rewrite E, Eh, <- app_assoc. reflexivity. }
  assert (InNs : forall u, inPr u -> sinkb u = false -> In (aid u) nsx).
  { intros u Pu Su. apply (NsId _ _ (NodeOf u (or_introl Pu))). intros b Q _. injection Q as <-. exact Su. }
  assert (XNs : forall u, In u X -> In (aid u) nsx) by (intros u H; apply in_or_app; left; apply in_map; exact H).
  assert (Hcf : forall u v tu tv, cf p N T wo u v tu tv -> In u La -> In v La -> before La u v).
  { intros u v tu tv C Iu Iv. apply InLa in Iu. pose proof Iv as Iv0. apply InLa in Iv. apply Lift; auto. intros hn tn E2.
    assert (Ju : In (aid u) nsx).
    { destruct Iu as [Pu|Xu]; [|exact (XNs u Xu)]. apply InNs; auto.
      destruct (sinkb u) eqn:Q; auto. exfalso. destruct Iv as [Pv|Xv].
      - exact (sink_no_succ u v tu tv Pu Q (proj1 Pv) (proj1 (proj2 Pv)) C).
      - exact (Xsink v u tu tv Xv C (proj1 (proj2 Pu)) Q). }
    apply (Bef hn (NA v) tn (NA u) (aid v) (aid u) E2 (NodeOf u Iu) (NodeOf v Iv) Ju). intros Jv.
    unfold Ex, edges. apply filter_In. split.
    - apply in_or_app. left. apply (cfl_spec p N T wo R Fin). eauto 10.
    - cbn [fst snd]. apply andb_true_iff. split; apply memn_in; assumption. }
  assert (Hpo : forall a b, In a La -> In b La -> actx a = actx b -> aslot a < aslot b -> before La a b).
  { intros a b Ia Ib Ec Ls. apply InLa in Ia. pose proof Ib as Ib0. apply InLa in Ib. apply Lift; auto. intros hn tn E2.
    pose proof (Sub a (proj2 (InLa a) Ia)) as Aa.
    destruct (acc_eval a Aa) as (e & Ie & Se & _). rewrite Ec in Ie.
    assert (Ce : comp (actx a) e) by (rewrite Ec; apply (complx _ _ e (NodeOf b Ib)); [exact Ie|cbn [nk]; lia]).
    rewrite <- Ec in Ie. destruct (done_access a e Aa Ie Se Ce) as [La_ Sa].
    assert (Pa : inPr a) by (destruct Ia as [H|H]; [exact H|destruct (Xin a H) as (_ & Q & _); lia]).
    pose proof (InNs a Pa Sa) as Ja.
    apply (Bef hn (NA b) tn (NA a) (aid b) (aid a) E2 (NodeOf a Ia) (NodeOf b Ib) Ja). intros Jb.
    apply (Po_edge _ _ (NA a) (NA b)); [exact (NodeOf a Ia)|exact (NodeOf b Ib)|split; [exact Ec|exact Ls]|exact Ja|exact Jb]. }
  assert (Clo : forall a x s0 c, In a La -> reads a x -> orig T (obsat (areads a) x) x = Some s0 -> In c A ->
                  In (x, s0) (awrites c) -> In c La).
  { intros a x s0 c Ia Rx Oq Ic Jc. apply InLa. left. apply InLa in Ia. destruct Ia as [Pa|Xa].
    - exact (writer_inP a x s0 c Pa Rx Oq Ic Jc).
    - destruct (Xin a Xa) as (Aa & Ea & Ha). apply (writer_below a x s0 c Aa); auto; [lia|].
      intros u tu C Lu Lc Nb. exact (Xpred a u tu Xa C Lu Lc Nb). }
  exists L. split; [exact Nd|]. split; [exact Ok|]. split; [exact Po|]. split.
  { intros h a t x E Rx.
    assert (Ea : La = accof h ++ a :: accof t) by (unfold La; rewrite E; unfold accof; rewrite flat_map_app; reflexivity).
    exact (prefix_values p N T wo W Ad La (accof_nodup L Nd) Sub Clo Hcf Hpo (accof h) a (accof t) x Ea Rx). }
  split; [exact MemA|]. split.
  { intros c k. split.
    - intros H. destruct (InL _ H) as (i & _ & Hn). apply in_app_iff in Hn. destruct Hn as [Hn|Hn].
      { apply in_map_iff in Hn. destruct Hn as (b & Q & _). discriminate. }
      destruct (PN_inv i _ Hn) as [(b & Q & _)|(c9 & e & Q & Gd & Lt)]; [discriminate|].
      injection Q as -> ->. exists i. split; [exists e; auto|exact Lt].
    - intros (t & (e & Gd & <-) & Lt).
      exact (LIn t _ (in_or_app _ _ _ (or_intror (PN_guard c e t Gd (ctx_of c e (proj1 Gd)) Lt)))). }
  split; [|exact Hcf]. intros h tl c k d j gg gg' E (e & Gd & Ek) (e' & Gd' & Ej) Lt.
  assert (InG : In (NG c k) L) by (rewrite E; apply in_or_app; right; left; reflexivity).
  destruct (InL _ InG) as (i & _ & Hn). apply in_app_iff in Hn. destruct Hn as [Hn|Hn].
  { apply in_map_iff in Hn. destruct Hn as (b & Q & _). discriminate. }
  destruct (PN_inv i _ Hn) as [(b & Q & _)|(c9 & e9 & Q & Gd9 & Lt9)]; [discriminate|].
  injection Q as <- Q.
  assert (e9 = e) by (apply (outs_one p c T N); [exact (proj1 Gd9)|exact (proj1 Gd)|congruence]). subst e9.
  assert (i = gg).
  { exact (gd_fun p N T c e i gg Gd9 Gd). }
  subst i.
  assert (Hm : In (gg', NG d j) PN) by (rewrite <- Ej; apply PN_guard; [exact Gd'|exact (ctx_of d e' (proj1 Gd'))|lia]).
  assert (Hm' : In (gg', NG d j) PNx) by (apply in_or_app; right; exact Hm).
  assert (Hn' : In (gg, NG c k) PNx) by (apply in_or_app; right; exact Hn).
  assert (Jm : In gg' nsx) by (apply (NsId _ _ Hm'); intros a Qa; discriminate).
  apply (Bef h (NG c k) tl (NG d j) gg gg' E Hm' Hn' Jm). intros Jn.
  unfold Ex, edges. apply filter_In. split.
  - apply in_or_app. right. apply in_or_app. right. unfold nontime. apply in_flat_map. exists (gg', NG d j). split; auto.
    apply in_flat_map. exists (gg, NG c k). split; auto. cbn [fst snd]. destruct (Nat.ltb_spec gg' gg); [left; reflexivity|lia].
  - cbn [fst snd]. apply andb_true_iff. split; apply memn_in; assumption.
Qed.
End Ahead.

Theorem P_order : exists L, P_list p N T tau L /\
  (forall u v tu tv, cf p N T wo u v tu tv -> In u (accof L) -> In v (accof L) -> before (accof L) u v).
Proof.
  destruct (P_order_ahead [] (fun a (H : In a []) => match H with end) (NoDup_nil _) E_acyclic
              (fun a u tu (H : In a []) => match H with end) (fun a u tu tv (H : In a []) => match H with end))
    as (L & Nd & Ok & Po & Rd & Mem & Gin & Gord & Hcf).
  assert (MemA : forall a, In (NA a) L <-> inPr a).
  { intros a. rewrite Mem. cbn [In]. tauto. }
  exists L. exact (conj (conj Nd (conj Ok (conj Po (conj Rd (conj MemA (conj Gin Gord)))))) Hcf).
Qed.
End Main.
End WithInit.
