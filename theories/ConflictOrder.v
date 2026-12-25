(* P1 and P2 of RaceFreeSkeleton.v.  Both rest on one lemma: where two parts on a cell stand in that order,
   there is a path through the order of writes, read-before and observation. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton.
Import ListNotations.

(* ---------- positions in a list ---------- *)
Lemma index_before : forall l a b, In a l -> In b l -> index a l < index b l -> before l a b.
Proof.
  induction l as [|y l IH]; intros a b Ia Ib L; [destruct Ia|]. cbn [index] in L.
  destruct (Nat.eqb_spec y a) as [->|Na].
  - destruct (Nat.eqb_spec a b) as [->|Nb]; [lia|]. destruct Ib as [<-|Ib]; [congruence|].
    apply in_split in Ib. destruct Ib as (l1 & l2 & ->). exists [], l1, l2. reflexivity.
  - destruct (Nat.eqb_spec y b) as [->|Nb]; [lia|]. destruct Ia as [Q|Ia]; [congruence|]. destruct Ib as [Q|Ib]; [congruence|].
    apply before_cons. apply IH; auto. lia.
Qed.
Lemma index_inj : forall l a b, In a l -> In b l -> index a l = index b l -> a = b.
Proof.
  induction l as [|y l IH]; intros a b Ia Ib E; [destruct Ia|]. cbn [index] in E.
  destruct (Nat.eqb_spec y a) as [->|Na].
  - destruct (Nat.eqb_spec a b) as [->|Nb]; [reflexivity|discriminate].
  - destruct (Nat.eqb_spec y b) as [->|Nb]; [discriminate|]. destruct Ia as [Q|Ia]; [congruence|]. destruct Ib as [Q|Ib]; [congruence|].
    apply IH; auto.
Qed.
Lemma index_filter : forall f l a b, NoDup l -> In a (filter f l) -> In b (filter f l) ->
  index a (filter f l) < index b (filter f l) -> index a l < index b l.
Proof.
  intros f l. induction l as [|y l IH]; intros a b Nd Ia Ib L; [destruct Ia|].
  apply NoDup_cons_iff in Nd. destruct Nd as [Ny Nd]. cbn [filter] in Ia, Ib, L. cbn [index].
  destruct (f y) eqn:F.
  - cbn [index] in L. destruct (Nat.eqb_spec y a) as [->|Na].
    + destruct (Nat.eqb_spec a b) as [->|Nb]; [lia|lia].
    + destruct (Nat.eqb_spec y b) as [->|Nb]; [lia|]. destruct Ia as [Q|Ia]; [congruence|]. destruct Ib as [Q|Ib]; [congruence|].
      pose proof (IH a b Nd Ia Ib ltac:(lia)). lia.
  - assert (Na : y <> a) by (intros ->; apply filter_In in Ia; tauto).
    assert (Nb : y <> b) by (intros ->; apply filter_In in Ib; tauto).
    destruct (Nat.eqb_spec y a); [congruence|]. destruct (Nat.eqb_spec y b); [congruence|].
    pose proof (IH a b Nd Ia Ib L). lia.
Qed.

Section WithInit.
Context {Ini : Init}.
Section Main.
Variables (p : prog) (N : nat) (T : trace) (wo : cell -> list wid).
Hypotheses (W : wf p) (CF : cellful p) (Bd : bounded p N) (Ad : admissible p N T wo).
Let A := accs p N T.
Let R : run p N T := proj1 Ad.
Let Fin : finishedb p N T = true := proj1 (proj2 Ad).
Let Ord : ordered (tcells A) A wo := proj2 (proj2 Ad).
Let Wfa : awf (tcells A) A := accs_awf p N T R Fin.

(* what an access that writes x at w is *)
Lemma write_facts : forall a x w, In a A -> In (x, w) (awrites a) ->
  (exists q, nth_error T w = Some q /\ pctx q = actx a /\ (pkd q = KSt (map (fun y => y) (map fst (awrites a))) (match pkd q with KSt _ v => v | _ => [] end) \/ True)) /\
  (real T w = true \/
   exists vs l, (exists q, nth_error T w = Some q /\ pkd q = KCs (map fst (awrites a)) vs l false) /\
     areads a = partobs T l /\ reads a x /\ wval T w x = osym T (partobs T l) x).
Proof.
  intros a x w Ia J. destruct (acc_of p N T a Ia) as (e & (Lc & Ie) & Ma).
  destruct (fields T _ _ _ Ma) as (Ac & _ & _ & Sa & Ra & Wa & _).
  rewrite Wa in J. destruct (esp e) as [s|] eqn:Es; [|destruct J].
  assert (Ws : s = w /\ In x (icells (ei e))).
  { apply in_map_iff in J. destruct J as (y & E & I). injection E as <- <-. auto. }
  destruct Ws as [-> Ix].
  assert (Mw : map fst (awrites a) = icells (ei e)).
  { rewrite Wa. rewrite map_map. cbn [fst]. apply map_id. }
  destruct (ev_St p (actx a) T N e (run_linked p N _ R) Ie) as (_ & Hs & _).
  destruct (Hs w Es) as (q & Hq & Pq & _).
  split; [exists q; auto|].
  pose proof (outs_vals p N T W R Fin (actx a) e Ie) as V. unfold ev_vals in V.
  destruct (ev_ins p N T W (actx a) e Ie) as (Ei & _ & _). rewrite <- Ei in V. cbv zeta in V.
  destruct (ei e) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; try (cbn [tyof icells] in Ix; destruct Ix).
  all: cbn [tyof icells] in *.
  - destruct V as (_ & H & _). congruence.
  - left. destruct V as (_ & s0 & qs & E0 & Hs0 & Ks). rewrite Es in E0. injection E0 as <-.
    unfold real. rewrite Hs0, Ks. reflexivity.
  - destruct V as (_ & _ & _ & (l & El & Sy) & _ & _).
    destruct (stored p N T W R Fin (actx a) e w Ie) as (qs & l0 & Hs0 & Ks & El0); [rewrite I; reflexivity|exact Es|].
    rewrite El in El0. injection El0 as <-. rewrite I in Ks. cbn [tyof icells] in Ks.
    destruct (eok e) eqn:O.
    + left. unfold real. rewrite Hs0, Ks. reflexivity.
    + right. exists (esym e), l. split; [exists qs; rewrite Mw; auto|]. rewrite Ra, El. split; [reflexivity|].
      assert (Rx : reads a x).
      { red. rewrite Ra, El. unfold partobs.
        destruct (ev_St p (actx a) T N e (run_linked p N _ R) Ie) as (Hl & _). destruct (Hl l El) as (ql & Hql & _ & _).
        rewrite Hql. pose proof (perform_lpok p T (actx a) [] [] true nuact N) as F. rewrite Forall_forall in F.
        assert (Ip : In e (perform p (actx a) T [] [] true nuact N)) by (apply (in_actual p N T); exact Ie).
        destruct (F e Ip l El ltac:(rewrite I; reflexivity)) as (q' & w' & Hq' & _ & K'). rewrite Hql in Hq'. injection Hq' as <-.
        rewrite I in K'. cbn [tyof icells] in K'. rewrite (load_cells p N T R l ql (dd xs) Hql (or_intror (ex_intro _ w' K'))). exact Ix. }
      split; [exact Rx|]. unfold wval. rewrite Hs0, Ks, Sy.
      clear - Ix. induction (dd xs) as [|y ys IH]; [destruct Ix|]. cbn [map cval].
      destruct (Nat.eqb_spec x y) as [->|Ne]; [reflexivity|]. apply IH. destruct Ix as [->|Ix]; [congruence|exact Ix].
Qed.

Section Cell.
Variable x : cell.
Hypothesis Ix : In x (tcells A).
Let O := wo x.
Lemma O_nodup : NoDup O.
Proof. destruct Ord as (_ & P & _). apply (P x Ix). Qed.
Lemma O_in : forall w, In w O <-> exists a, In a A /\ In (x, w) (awrites a).
Proof. intros w. destruct Ord as (_ & P & _). unfold O. rewrite (proj2 (P x Ix)). apply in_writes_on. Qed.
Lemma atomic_next : forall a w, In a A -> reads a x -> In (x, w) (awrites a) -> nextw O (obsat (areads a) x) = Some w.
Proof.
  intros a w Ia Rx J. destruct Ord as (_ & _ & At & _). specialize (At x Ix a Ia). unfold atomicb in At.
  assert (M : memn x (map fst (areads a)) && memn x (map fst (awrites a)) = true).
  { apply andb_true_iff. split; apply memn_in; [exact Rx|]. apply in_map_iff. exists (x, w). auto. }
  rewrite M in At. cbn [negb orb] in At. fold O in At.
  destruct (nextw O (obsat (areads a) x)) as [n|]; [|discriminate].
  destruct (writer A x n) as [v|] eqn:H; [|discriminate]. apply Nat.eqb_eq in At.
  destruct (writer_spec _ _ _ _ H) as (b & Ib & Eb & K).
  assert (b = a) by (apply (same_aid _ _ Wfa); auto; congruence). subst b.
  f_equal. exact (wf_one _ _ Wfa a x n w Ia K J).
Qed.
Lemma next_index : forall w0 w, In w0 O -> nextw O (Some w0) = Some w -> In w O /\ index w O = S (index w0 O).
Proof.
  intros w0 w I H. apply in_split in I. destruct I as (l1 & l2 & E).
  pose proof O_nodup as Nd. rewrite E in Nd.
  assert (N1 : ~ In w0 l1) by (apply NoDup_remove_2 in Nd; intros J; apply Nd; apply in_or_app; auto).
  rewrite E, (nextw_split l1 w0 _ N1) in H. destruct l2 as [|b l2]; [discriminate|]. injection H as ->.
  assert (Idx : forall l a r, ~ In a l -> index a (l ++ a :: r) = length l).
  { induction l as [|z l IHl]; intros a r Na; cbn [app index length]; [rewrite Nat.eqb_refl; reflexivity|].
    destruct (Nat.eqb_spec z a) as [->|]; [destruct Na; left; reflexivity|]. rewrite IHl; [reflexivity|].
    intros J. apply Na. right. exact J. }
  assert (N2 : ~ In w (l1 ++ [w0])).
  { intros J. apply NoDup_remove_2 in Nd. replace (l1 ++ w0 :: w :: l2) with ((l1 ++ [w0]) ++ w :: l2) in E
      by (rewrite <- app_assoc; reflexivity). pose proof O_nodup as Nd9. rewrite E in Nd9. apply NoDup_remove_2 in Nd9.
    apply Nd9. apply in_or_app. left. exact J. }
  split; [rewrite E; apply in_or_app; right; right; left; reflexivity|].
  rewrite E. rewrite (Idx l1 w0 _ N1).
  replace (l1 ++ w0 :: w :: l2) with ((l1 ++ [w0]) ++ w :: l2) by (rewrite <- app_assoc; reflexivity).
  rewrite (Idx (l1 ++ [w0]) w _ N2), length_app. cbn [length]. lia.
Qed.
Lemma head_index : forall w, nextw O None = Some w -> In w O /\ index w O = 0.
Proof.
  intros w H. destruct O as [|y l]; [discriminate|]. cbn in H. injection H as ->.
  split; [left; reflexivity|]. cbn [index]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Definition val_of (w : option wid) : val := match w with Some s => wval T s x | None => init x end.
(* what the observation of w resolves to: the real write it repeats, with no real write between *)
Definition orig_ok (w : wid) (r : option wid) : Prop :=
  val_of r = wval T w x /\
  match r with
  | Some s => In s O /\ real T s = true /\ index s O <= index w O /\
              (forall z, In z O -> real T z = true -> index s O < index z O -> index w O < index z O)
  | None => forall z, In z O -> real T z = true -> index w O < index z O
  end.
Lemma orig_fuel : forall n w fuel, In w O -> index w O < n -> n <= fuel -> orig_ok w (orig_ T fuel (Some w) x).
Proof.
  induction n as [|n IH]; intros w fuel Iw Ln Lf; [lia|]. destruct fuel as [|fuel]; [lia|].
  destruct (proj1 (O_in w) Iw) as (a & Ia & J). destruct (write_facts a x w Ia J) as [(q & Hq & _) [Re|(vs & l & (q' & Hq' & K) & Ra & Rx & Vw)]].
  - assert (E : orig_ T (S fuel) (Some w) x = Some w).
    { cbn [orig_]. unfold real in Re. rewrite Hq in *. destruct (pkd q) as [| | |? ? ? []|]; try discriminate; reflexivity. }
    rewrite E. split; [reflexivity|]. split; [exact Iw|]. split; [exact Re|]. split; [lia|]. auto.
  - assert (E : orig_ T (S fuel) (Some w) x = orig_ T fuel (obsat (partobs T l) x) x).
    { cbn [orig_]. rewrite Hq', K. reflexivity. }
    rewrite E. pose proof (atomic_next a w Ia Rx J) as Nx. rewrite Ra in Nx.
    assert (Nr : real T w = false) by (unfold real; rewrite Hq', K; reflexivity).
    assert (V : wval T w x = val_of (obsat (partobs T l) x)).
    { rewrite Vw. unfold osym, val_of. reflexivity. }
    destruct (obsat (partobs T l) x) as [w1|] eqn:Ob.
    + assert (I1 : In w1 O).
      { destruct Ord as (_ & P & _). apply (proj2 (proj2 (P x Ix) w1)). apply (wf_obs _ _ Wfa a x w1 Ia Rx).
        rewrite Ra. exact Ob. }
      destruct (next_index w1 w I1 Nx) as [_ Id].
      destruct (IH w1 fuel I1 ltac:(lia) ltac:(lia)) as [Vr Sh]. split; [rewrite V; exact Vr|].
      destruct (orig_ T fuel (Some w1) x) as [s|].
      * destruct Sh as (Is & Res & Le & Nb). split; [exact Is|]. split; [exact Res|]. split; [lia|].
        intros z Iz Rz Lz. pose proof (Nb z Iz Rz Lz). destruct (Nat.eq_dec (index z O) (index w O)) as [Q|Q]; [|lia].
        apply (index_inj O) in Q; auto. congruence.
      * intros z Iz Rz. pose proof (Sh z Iz Rz). destruct (Nat.eq_dec (index z O) (index w O)) as [Q|Q]; [|lia].
        apply (index_inj O) in Q; auto. congruence.
    + assert (E0 : orig_ T fuel None x = None) by (destruct fuel; reflexivity). rewrite E0.
      split; [rewrite V; reflexivity|]. intros z Iz Rz. destruct (head_index w Nx) as [_ Id].
      destruct (Nat.eq_dec (index z O) (index w O)) as [Q|Q]; [|lia]. apply (index_inj O) in Q; auto. congruence.
Qed.
Lemma O_length : length O <= length T.
Proof.
  assert (Ls : length (seq 0 (length T)) = length T) by apply length_seq. rewrite <- Ls at 1. clear Ls. apply NoDup_incl_length; [exact O_nodup|]. intros w Iw. apply in_seq.
  destruct (proj1 (O_in w) Iw) as (a & Ia & J). destruct (write_facts a x w Ia J) as [(q & Hq & _) _].
  assert (nth_error T w <> None) by congruence. apply nth_error_Some in H. lia.
Qed.
Lemma index_lt_length : forall l (w : wid), In w l -> index w l < length l.
Proof.
  induction l as [|y l IH]; intros w I; [destruct I|]. cbn [index length]. destruct (Nat.eqb_spec y w); [lia|].
  destruct I as [Q|I]; [congruence|]. pose proof (IH w I). lia.
Qed.
Lemma orig_spec : forall a, In a A -> reads a x ->
  val_of (orig T (obsat (areads a) x) x) = osym T (areads a) x /\
  match obsat (areads a) x with
  | Some w => In w O /\ orig_ok w (orig T (Some w) x)
  | None => True
  end.
Proof.
  intros a Ia Rx. unfold osym, orig. destruct (obsat (areads a) x) as [w|] eqn:Ob.
  2:{ split; reflexivity. }
  assert (Iw : In w O).
  { destruct Ord as (_ & P & _). apply (proj2 (proj2 (P x Ix) w)). exact (wf_obs _ _ Wfa a x w Ia Rx Ob). }
  pose proof (index_lt_length O w Iw) as L. pose proof O_length.
  pose proof (orig_fuel (S (index w O)) w (S (length T)) Iw ltac:(lia) ltac:(lia)) as H1.
  split; [exact (proj1 H1)|]. split; auto.
Qed.

(* ---------- the path ---------- *)
Variable E : nat -> nat -> Prop.
Hypothesis Ec : forall i j, In (i, j) (chain A x O) -> E i j.
Hypothesis Ef : forall a n v, In a A -> reads a x -> nextw O (obsat (areads a) x) = Some n ->
  writer A x n = Some v -> v <> aid a -> E (aid a) v.
Lemma chain_E : forall i j, clos_trans nat (erel (chain A x O)) i j -> clos_trans nat E i j.
Proof. intros i j H. induction H as [i j H|]; [apply t_step; apply Ec; exact H|eapply t_trans; eauto]. Qed.
Lemma writes_before : forall w w' u v, In w O -> In w' O -> index w O < index w' O ->
  writer A x w = Some u -> writer A x w' = Some v -> clos_trans nat E u v.
Proof.
  intros w w' u v I I' L H H'. apply chain_E. apply (chain_path _ x O w w' u v); auto.
  - intros z Iz. apply writer_in. apply in_writes_on. apply O_in. exact Iz.
  - apply index_before; auto.
Qed.
Lemma wplace_lt : forall s s', In s O -> In s' O -> real T s = true -> real T s' = true ->
  wplace T wo x s < wplace T wo x s' -> index s O < index s' O.
Proof.
  intros s s' I I' Re Re' L. unfold wplace in L. fold O in L.
  apply (index_filter (real T)); [exact O_nodup| | |lia]; apply filter_In; auto.
Qed.

Lemma pred_index : forall w, In w O -> index w O <> 0 -> exists w1, In w1 O /\ index w O = S (index w1 O).
Proof.
  clear E Ec Ef. intros w I. generalize O_nodup. induction O as [|y l IH]; intros Nd Nz; [destruct I|]. cbn [index] in Nz |- *.
  destruct (Nat.eqb_spec y w) as [|Ny]; [lia|]. destruct I as [Q|I]; [congruence|]. apply NoDup_cons_iff in Nd.
  destruct Nd as [Nl Nd]. destruct (Nat.eq_dec (index w l) 0) as [Z|Z].
  - exists y. split; [left; reflexivity|]. rewrite Nat.eqb_refl, Z. reflexivity.
  - destruct (IH I Nd Z) as (w1 & I1 & E1). exists w1. split; [right; exact I1|].
    destruct (Nat.eqb_spec y w1) as [->|]; [contradiction|]. rewrite E1. reflexivity.
Qed.
(* a load that comes after a real write of the cell has observed that write or a later one *)
Lemma reader_after : forall a s q, In a A -> reads a x -> In s O -> real T s = true -> q = rplace T wo x (obsat (areads a) x) ->
  wplace T wo x s < q -> exists w, obsat (areads a) x = Some w /\ In w O /\ index s O <= index w O.
Proof.
  intros a s q Ia Ra I Re -> L. destruct (orig_spec a Ia Ra) as [_ Sp]. unfold rplace in L.
  destruct (obsat (areads a) x) as [w|] eqn:Ob.
  2:{ exfalso. change (orig T None x) with (@None wid) in L. unfold wplace in L. lia. }
  destruct Sp as [Iw [_ Sh]]. exists w. split; [reflexivity|]. split; [exact Iw|].
  destruct (orig T (Some w) x) as [s1|] eqn:Oq; [|unfold wplace in L; lia].
  destruct Sh as (Is & Res & Le & _).
  destruct (lt_eq_lt_dec (wplace T wo x s) (wplace T wo x s1)) as [[Q|Q]|Q]; [| |lia].
  - pose proof (wplace_lt s s1 I Is Re Res Q). lia.
  - assert (s = s1).
    { unfold wplace in Q. apply (index_inj (filter (real T) (wo x))); [apply filter_In; auto|apply filter_In; auto|lia]. }
    subst. exact Le.
Qed.

Lemma path : forall a b pa pb ta tb wa wb, In a A -> In b A -> b <> a ->
  (forall w c, reads a x -> obsat (areads a) x = Some w -> writer A x w = Some c -> c <> aid a ->
     clos_trans nat E c (aid a) \/
     (real T w = false /\ forall w1 c1, In w1 O -> index w O = S (index w1 O) -> writer A x w1 = Some c1 ->
        clos_trans nat E c1 (aid a))) ->
  item T wo b x pb tb wb -> item T wo a x pa ta wa -> pb < pa -> orb wb wa = true ->
  clos_trans nat E (aid b) (aid a).
Proof.
  intros a b pa pb ta tb wa wb Ia Ib Ne Eo Hb Ha L Or.
  assert (Nid : aid b <> aid a) by (intros Q; apply Ne; apply (same_aid _ _ Wfa); auto).
  inversion Hb as [Rb|s Jb Reb]; subst; inversion Ha as [Ra|s' Ja Rea]; subst; cbn [orb] in Or; try discriminate.
  - (* b reads, a writes *)
    assert (I' : In ta O) by (apply O_in; eauto).
    assert (Ws' : writer A x ta = Some (aid a)) by exact (writer_uniq _ _ Wfa x ta a Ia Ja).
    destruct (orig_spec b Ib Rb) as [_ Sp].
    assert (After : match obsat (areads b) x with None => True | Some w => before O w ta end).
    { destruct (obsat (areads b) x) as [w|] eqn:Ob; [|exact I]. destruct Sp as [Iw [_ Sh]].
      apply index_before; auto. unfold rplace in L. destruct (orig T (Some w) x) as [s|] eqn:Oq.
      - destruct Sh as (Is & Res & _ & Nb). apply Nb; auto. apply wplace_lt; auto. lia.
      - exact (Sh ta I' Rea). }
    destruct (next_reaches (tcells A) A wo Ord x Ix (obsat (areads b) x) ta (aid a) I' After Ws')
      as (n & ws & Nx & Wn & Reach).
    fold O in Nx.
    destruct (Nat.eq_dec ws (aid b)) as [Q|Q].
    + destruct Reach as [Q2|Reach]; [congruence|]. apply chain_E. rewrite <- Q. exact Reach.
    + pose proof (Ef b n ws Ib Rb Nx Wn Q) as S1. destruct Reach as [<-|Reach]; [apply t_step; exact S1|].
      exact (t_trans _ _ _ _ _ (t_step _ _ _ _ S1) (chain_E _ _ Reach)).
  - (* b writes, a reads *)
    assert (I : In tb O) by (apply O_in; eauto).
    assert (Wb : writer A x tb = Some (aid b)) by exact (writer_uniq _ _ Wfa x tb b Ib Jb).
    destruct (reader_after a tb _ Ia Ra I Reb eq_refl L) as (w & Ob & Iw & Lw).
    destruct (writer_in A x w) as (c & Wc). { apply in_writes_on. apply O_in. exact Iw. }
    assert (Nc : c <> aid a).
    { exact (obs_not_self (tcells A) A Wfa wo Ord x Ix a w c Ia Ra Ob Wc). }
    destruct (Eo w c Ra Ob Wc Nc) as [Last|[Nr Last]].
    + destruct (Nat.eq_dec (index tb O) (index w O)) as [Q|Q].
      * apply (index_inj O) in Q; auto. rewrite Q, Wc in Wb. injection Wb as <-. exact Last.
      * exact (t_trans _ _ _ _ _ (writes_before tb w (aid b) c I Iw ltac:(lia) Wb Wc) Last).
    + destruct (Nat.eq_dec (index tb O) (index w O)) as [Q|Q].
      { apply (index_inj O) in Q; auto. congruence. }
      destruct (pred_index w Iw ltac:(lia)) as (w1 & I1 & E1).
      destruct (writer_in A x w1) as (c1 & W1). { apply in_writes_on. apply O_in. exact I1. }
      pose proof (Last w1 c1 I1 E1 W1) as L1.
      destruct (Nat.eq_dec (index tb O) (index w1 O)) as [Q1|Q1].
      * apply (index_inj O) in Q1; auto. rewrite Q1, W1 in Wb. injection Wb as <-. exact L1.
      * exact (t_trans _ _ _ _ _ (writes_before tb w1 (aid b) c1 I I1 ltac:(lia) Wb W1) L1).
  - (* both write *)
    assert (I : In tb O) by (apply O_in; eauto). assert (I' : In ta O) by (apply O_in; eauto).
    apply (writes_before tb ta); auto.
    + apply wplace_lt; auto.
    + exact (writer_uniq _ _ Wfa x tb b Ib Jb).
    + exact (writer_uniq _ _ Wfa x ta a Ia Ja).
Qed.
End Cell.

(* an access of x is on the cell *)
Lemma on_cell : forall x a, In a A -> reads a x -> In a (filter (oncell x) A).
Proof.
  intros x a Ia Rx. apply filter_In. split; auto. unfold oncell. apply orb_true_iff. left. apply memn_in. exact Rx.
Qed.
Lemma on_cellw : forall x a w, In a A -> In (x, w) (awrites a) -> In a (filter (oncell x) A).
Proof.
  intros x a w Ia J. apply filter_In. split; auto. unfold oncell. apply orb_true_iff. right. apply memn_in.
  apply in_map_iff. exists (x, w). auto.
Qed.
Lemma item_on : forall x a q t w, In a A -> item T wo a x q t w -> In x (tcells A) /\ In a (filter (oncell x) A).
Proof.
  intros x a q t w Ia H. inversion H as [Rd|s J Re]; subst.
  - split; [exact (wf_rc _ _ Wfa a x Ia Rd)|apply on_cell; auto].
  - split; [exact (wf_wc _ _ Wfa a x t Ia J)|exact (on_cellw x a t Ia J)].
Qed.
Lemma acc_slot_eq : forall a b, In a A -> In b A -> actx a = actx b -> aslot a = aslot b -> a = b.
Proof.
  intros a b Ia Ib Ec Es. destruct (acc_of p N T a Ia) as (e & (_ & Ie) & Ma). destruct (acc_of p N T b Ib) as (e' & (_ & Ie') & Mb).
  destruct (fields T _ _ _ Ma) as (_ & Fa & _ & Sa & _). destruct (fields T _ _ _ Mb) as (_ & Fb & _ & Sb & _).
  rewrite <- Ec in Ie', Mb. assert (e = e') by (apply (outs_one p (actx a) T N); auto; congruence). subst e'.
  apply (same_aid _ _ Wfa); auto. congruence.
Qed.

(* the cell order of x has the path *)
Lemma cell_path : forall x a b pa pb ta tb wa wb, In a A -> In b A -> b <> a ->
  item T wo b x pb tb wb -> item T wo a x pa ta wa -> pb < pa -> orb wb wa = true ->
  clos_trans nat (erel (celledges A x (wo x))) (aid b) (aid a).
Proof.
  intros x a b pa pb ta tb wa wb Ia Ib Ne Hb Ha L Or. destruct (item_on x a _ _ _ Ia Ha) as [Ix Ona].
  assert (Item3 : forall a0 w c, In a0 A -> reads a0 x -> obsat (areads a0) x = Some w -> writer A x w = Some c ->
            c <> aid a0 -> In (c, aid a0) (celledges A x (wo x))).
  { intros a0 w c I0 R0 Ob Wc Nc. unfold celledges. rewrite !in_app_iff. right. right. left.
    apply in_flat_map. exists a0. split; [apply on_cell; auto|]. rewrite Ob, Wc.
    destruct (Nat.eqb_spec c (aid a0)); [contradiction|left; reflexivity]. }
  apply (path x Ix (erel (celledges A x (wo x)))) with (pa := pa) (pb := pb) (ta := ta) (tb := tb) (wa := wa) (wb := wb); auto.
  - intros i j H. unfold erel, celledges. apply in_or_app. left. exact H.
  - intros a0 n v I0 R0 Nx Wn Nv. unfold erel, celledges. rewrite !in_app_iff. right. left.
    apply in_flat_map. exists a0. split; [apply on_cell; auto|]. unfold fr.
    replace (memn x (map fst (areads a0))) with true by (symmetry; apply memn_in; exact R0). cbn [negb].
    rewrite Nx, Wn. destruct (Nat.eqb_spec v (aid a0)); [contradiction|left; reflexivity].
  - intros w c R0 Ob Wc Nc. left. apply t_step. exact (Item3 a w c Ia R0 Ob Wc Nc).
Qed.
(* programme order and the cell order agree (coherence) *)
Lemma cell_po : forall x a b pa pb ta tb wa wb, In a A -> In b A -> actx b = actx a -> b <> a ->
  item T wo b x pb tb wb -> item T wo a x pa ta wa -> pb < pa -> orb wb wa = true -> aslot b < aslot a.
Proof.
  intros x a b pa pb ta tb wa wb Ia Ib Ec Ne Hb Ha L Or.
  destruct (lt_eq_lt_dec (aslot b) (aslot a)) as [[Q|Q]|Q]; auto; exfalso.
  - destruct Ne. apply acc_slot_eq; auto.
  - destruct (item_on x a _ _ _ Ia Ha) as [Ix Ona]. destruct (item_on x b _ _ _ Ib Hb) as [_ Onb].
    destruct Ord as (_ & _ & _ & Ac & _). apply (Ac x Ix (aid b)).
    refine (t_trans _ _ _ _ _ (cell_path x a b pa pb ta tb wa wb Ia Ib Ne Hb Ha L Or) (t_step _ _ _ _ _)).
    unfold erel, celledges. rewrite !in_app_iff. right. right. right. left.
    apply in_flat_map. exists a. split; auto. apply in_flat_map. exists b. split; auto.
    rewrite <- Ec, Nat.eqb_refl. destruct (Nat.ltb_spec (aslot a) (aslot b)); [|lia]. left. reflexivity.
Qed.

(* ---------- P1 ---------- *)
Notation com_ := (com p N T wo).
Lemma e6 : forall i j, In (i, j) (edges6 A) -> In (i, j) com_.
Proof. intros i j H. unfold com, comedges. fold A. apply in_or_app. right. exact H. Qed.
(* a write that is real is no store back *)
Lemma real_ok : forall c s, real T s = true ->
  forall e, In e (fin p N T c) -> esp e = Some s -> is_cas (ei e) = true -> eok e = true.
Proof.
  intros c s Re e Ie Es Ic. destruct (stored p N T W R Fin c e s Ie Ic Es) as (qs & l & Hs & Ks & _).
  unfold real in Re. rewrite Hs, Ks in Re. exact Re.
Qed.
Lemma hb_real : forall a b x s, hb p N T a b -> In (x, s) (awrites a) -> real T s = true -> In (aid a, aid b) com_.
Proof.
  intros a b x s H J Re. apply e6. exact (hb_store p N T W CF R Fin a b x s H J (real_ok (actx a) s Re)).
Qed.
(* a write that is no store back has happened before what "ordered by guards" puts after it *)
Lemma hb_write : forall a b x s, hb p N T a b -> In (x, s) (awrites a) -> real T s = true -> s < aid b.
Proof.
  intros a b x s H J Re. apply (hb_times p N T W R Fin a b _ _ H).
  - intros e Ie M. destruct (fields T _ _ _ M) as (_ & _ & _ & _ & _ & Wa & _).
    rewrite Wa in J. destruct (esp e) as [s0|] eqn:Es; [|destruct J].
    assert (s0 = s) by (apply in_map_iff in J; destruct J as (y & E & _); injection E as _ E; exact E). subst s0.
    exact (sp_eff e s Es (real_ok (actx a) s Re e Ie Es)).
  - intros e Ie M. destruct (fields T _ _ _ M) as (_ & F & _). exact (first_part_in _ _ F).
Qed.
Lemma com_chain : forall x, In x (tcells A) -> forall i j, In (i, j) (chain A x (wo x)) -> erel com_ i j.
Proof.
  intros x Ix i j H. unfold erel, com, comedges. fold A. apply in_or_app. left. apply in_flat_map. exists x. split; [exact Ix|].
  apply in_or_app. left. exact H.
Qed.
(* a conflict into an access between guard()s is in the common order.  Where the access has observed a
   store back of its own context, that store back can have happened after the guard() and then the
   common order has nothing on the two; what the store back repeats is an antecedent *)
Theorem P1 : forall u v tu tv, cf p N T wo u v tu tv -> between p N T v ->
  clos_trans nat (erel com_) (aid u) (aid v).
Proof.
  intros u v tu tv (Iu & Iv & Nc & x & pu & pv & wu & wv & Hu & Hv & L & Or) Bv.
  assert (Ne : u <> v) by (intros ->; congruence).
  destruct (item_on x v _ _ _ Iv Hv) as [Ix Onv].
  apply (path x Ix (erel com_)) with (pa := pv) (pb := pu) (ta := tv) (tb := tu) (wa := wv) (wb := wu); auto.
  - exact (com_chain x Ix).
  - intros a0 n c I0 R0 Nx Wn Nv. unfold erel, com, comedges. fold A. apply in_or_app. left. apply in_flat_map. exists x.
    split; auto. apply in_or_app. right. apply in_flat_map. exists a0. split; [apply on_cell; auto|]. unfold fr.
    replace (memn x (map fst (areads a0))) with true by (symmetry; apply memn_in; exact R0). cbn [negb].
    rewrite Nx, Wn. destruct (Nat.eqb_spec c (aid a0)); [contradiction|left; reflexivity].
  - intros w c Rv Ob Wc Ncv. destruct (writer_spec _ _ _ _ Wc) as (b & Ib & <- & J).
    destruct (write_facts b x w Ib J) as [(q & Hq & Pq & _) Kind].
    destruct (Nat.eq_dec (actx b) (actx v)) as [Same|Diff].
    2:{ (* another context's write: item 6 *)
      left. apply t_step. apply e6. apply (e6_of p N T v w (aid b) Iv); [| |exact Ncv].
      - destruct (acc_of p N T v Iv) as (e & _ & Ma). destruct (fields T _ _ _ Ma) as (_ & _ & _ & _ & Ra & _ & Pu).
        rewrite Pu. apply add_in. right. apply in_flat_map. exists (x, Some w). split.
        + apply obsat_in. exact Ob.
        + cbn [snd]. unfold own. rewrite Hq, Pq. destruct (Nat.eqb_spec (actx b) (actx v)); [contradiction|]. left. reflexivity.
      - exact (writer_any_of p N T R Fin b x w Ib J). }
    (* its own context's write: ordered by the guard before v *)
    assert (Nb : b <> v) by (intros ->; congruence).
    assert (Lbv : aslot b < aslot v).
    { destruct (lt_eq_lt_dec (aslot b) (aslot v)) as [[Q|Q]|Q]; auto; exfalso.
      - destruct Nb. apply acc_slot_eq; auto.
      - destruct Ord as (_ & _ & _ & Ac & _). apply (Ac x Ix (aid b)).
        refine (t_trans _ _ _ _ _ (t_step _ _ _ _ _) (t_step _ _ (aid v) _ _)).
        + unfold erel, celledges. rewrite !in_app_iff. right. right. left. apply in_flat_map. exists v. split; auto.
          rewrite Ob, Wc. destruct (Nat.eqb_spec (aid b) (aid v)); [contradiction|left; reflexivity].
        + unfold erel, celledges. rewrite !in_app_iff. right. right. right. left.
          apply in_flat_map. exists v. split; auto. apply in_flat_map. exists b. split; [exact (on_cellw x b w Ib J)|].
          rewrite Same, Nat.eqb_refl. destruct (Nat.ltb_spec (aslot v) (aslot b)); [|lia]. left. reflexivity. }
    destruct Bv as [(i & Li & Gi & Nbw) _].
    destruct (acc_of p N T b Ib) as (eb & (_ & Ieb) & Mb). destruct (fields T _ _ _ Mb) as (Acb & _ & _ & Sb & _).
    destruct (ev_ins p N T W (actx b) eb Ieb) as (Eib & Xb & Lb). rewrite <- Sb in Eib, Lb.
    destruct (acc_of p N T v Iv) as (ev0 & (Lc & Iev) & Mv). destruct (fields T _ _ _ Mv) as (_ & _ & _ & Sv & _).
    destruct (ev_ins p N T W (actx v) ev0 Iev) as (_ & _ & Lv). rewrite <- Sv in Lv.
    assert (Eib2 : ei eb = ins p (actx v) (aslot b) (rf p N T (actx v))) by (rewrite <- Same; exact Eib).
    assert (Lbi : aslot b < i).
    { destruct (lt_eq_lt_dec i (aslot b)) as [[Q|Q]|Q]; auto; exfalso.
      - apply (Nbw (aslot b)); [lia|]. unfold evaluated. split.
        + rewrite <- Eib2. rewrite <- Same. exact Xb.
        + rewrite <- Eib2. intros H. rewrite H in Acb. discriminate.
      - rewrite Q in Gi. destruct (isw_fn _ _ _ _ Gi) as [F|F]; rewrite F in Eib2; rewrite Eib2 in Acb; discriminate. }
    destruct (guard_eval p N T W Fin (actx v) i ltac:(lia) Gi) as (g & t & Gd & Eg).
    assert (Hb : hb p N T b v).
    { split; auto. split; auto. exists g, g, t, t. rewrite Same. repeat split; auto; try apply Gd; lia. }
    destruct Kind as [Re|(vs & l & (q' & Hq' & Kq) & Ra & Rx & _)].
    { left. apply t_step. exact (hb_real b v x w Hb J Re). }
    right. split; [unfold real; rewrite Hq', Kq; reflexivity|]. intros w1 c1 I1 E1 W1.
    pose proof (atomic_next x Ix b w Ib Rx J) as Nx.
    destruct (obsat (areads b) x) as [w2|] eqn:O2.
    2:{ destruct (head_index x w Nx) as [_ Z]. lia. }
    assert (I2 : In w2 (wo x)).
    { destruct Ord as (_ & P & _). apply (proj2 (proj2 (P x Ix) w2)). exact (wf_obs _ _ Wfa b x w2 Ib Rx O2). }
    destruct (next_index x Ix w2 w I2 Nx) as [_ E2].
    assert (w2 = w1) by (apply (index_inj (wo x)); auto; lia). subst w2.
    apply t_step. apply e6. destruct (writer_spec _ _ _ _ W1) as (d & Id & <- & Jd).
    apply (hb_obs p N T W R Fin b v x w1 (aid d) Hb O2). exact (writer_any_of p N T R Fin d x w1 Id Jd).
Qed.

(* ---------- conflicts into accesses between guard()s, and "ordered by guards", have no cycle ---------- *)
Lemma rwrites_dec : forall a, In a A -> rwrites p N T (aid a) \/ (forall x s, In (x, s) (awrites a) -> real T s = false).
Proof.
  intros a Ia. destruct (existsb (fun xs => real T (snd xs)) (awrites a)) eqn:E.
  - apply existsb_exists in E. destruct E as ((x & s) & J & Re). left. exists a, x, s. auto.
  - right. intros x s J. destruct (real T s) eqn:Re; [|reflexivity].
    assert (existsb (fun xs => real T (snd xs)) (awrites a) = true) by (apply existsb_exists; exists (x, s); auto). congruence.
Qed.
(* into an access y with no real write and on through a guard() *)
Lemma cf_through : forall u y d tu ty, cf p N T wo u y tu ty -> (forall x s, In (x, s) (awrites y) -> real T s = false) ->
  hb p N T y d -> clos_trans nat (erel com_) (aid u) (aid d).
Proof.
  intros u y d tu ty (Iu & Iy & Nc & x & pu & py & wu & wy & Hu & Hy & L & Or) No Hb.
  destruct (item_on x y _ _ _ Iy Hy) as [Ix _].
  inversion Hy as [Ry|s J Re]; subst; [|rewrite (No x ty J) in Re; discriminate].
  rewrite orb_false_r in Or. subst wu. inversion Hu as [|s J Re]; subst.
  assert (Is : In tu (wo x)) by (apply (O_in x Ix); eauto).
  destruct (reader_after x Ix y tu _ Iy Ry Is Re eq_refl L) as (w & Ob & Iw & Lw).
  destruct (writer_in A x w) as (c & Wc). { apply in_writes_on. apply (O_in x Ix). exact Iw. }
  destruct (writer_spec _ _ _ _ Wc) as (b & Ib & <- & Jb).
  assert (Last : erel com_ (aid b) (aid d)).
  { apply e6. exact (hb_obs p N T W R Fin y d x w (aid b) Hb Ob (writer_any_of p N T R Fin b x w Ib Jb)). }
  assert (Wu : writer A x tu = Some (aid u)) by exact (writer_uniq _ _ Wfa x tu u Iu J).
  destruct (Nat.eq_dec (index tu (wo x)) (index w (wo x))) as [Q|Q].
  - apply index_inj in Q; auto. subst w. rewrite Wc in Wu. injection Wu as <-. apply t_step. exact Last.
  - refine (t_trans _ _ _ _ _ _ (t_step _ _ _ _ Last)).
    apply (writes_before x Ix (erel com_)) with (w := tu) (w' := w); auto; [exact (com_chain x Ix)|lia].
Qed.
(* so a conflict into an access between guard()s goes on through every guard() after it *)
Theorem cf_R : forall u v tu tv, cf p N T wo u v tu tv -> between p N T v -> R_ p N T wo (aid u) (aid v).
Proof.
  intros u v tu tv C Bv. pose proof C as (_ & Iv & _). left. split; [exact (P1 u v tu tv C Bv)|].
  destruct (rwrites_dec v Iv) as [Rw|No]; [left; exact Rw|right]. intros v' d Ev Hb.
  assert (v' = v) by (apply (same_aid _ _ Wfa); auto; exact (proj1 Hb)). subst v'.
  exact (cf_through u v d tu tv C No Hb).
Qed.
Lemma R_after : forall i j k, comp_ p N T wo i j -> thru p N T wo j k -> R_ p N T wo i k.
Proof.
  intros i j k C [C2 G]. left. split; [exact (t_trans _ _ _ _ _ C C2)|]. destruct G as [G|G]; [left; exact G|right].
  intros v d Ev Hb. exact (t_trans _ _ _ _ _ C (G v d Ev Hb)).
Qed.
Lemma cf_thru : forall u v tu tv, cf p N T wo u v tu tv -> between p N T v -> thru p N T wo (aid u) (aid v).
Proof.
  intros u v tu tv C Bv. pose proof C as (_ & Iv & _). split; [exact (P1 u v tu tv C Bv)|].
  destruct (rwrites_dec v Iv) as [Rw|No]; [left; exact Rw|right]. intros v' d Ev Hb.
  assert (v' = v) by (apply (same_aid _ _ Wfa); auto; exact (proj1 Hb)). subst v'.
  exact (cf_through u v d tu tv C No Hb).
Qed.
(* a path of n more steps after one of the common order *)
Fixpoint rp (n i j : nat) : Prop := match n with 0 => thru p N T wo i j | S n' => exists m, rp n' i m /\ R_ p N T wo m j end.
Lemma rp_com : forall n w z, rp n w z -> comp_ p N T wo w z.
Proof.
  assert (Hr : forall y d, rwrites p N T (aid y) -> hb p N T y d -> comp_ p N T wo (aid y) (aid d)).
  { intros y d (a & x & s & Ia & Ea & J & Re) Hb. assert (a = y) by (apply (same_aid _ _ Wfa); auto; exact (proj1 Hb)). subst a.
    apply t_step. exact (hb_real y d x s Hb J Re). }
  induction n as [n IH] using lt_wf_ind. intros w z P. destruct n as [|n]; cbn [rp] in P; [exact (proj1 P)|].
  destruct P as (m & P & Q). pose proof (IH n ltac:(lia) w m P) as Pm.
  destruct Q as [[C _]|(y & d & <- & <- & Hb)]; [exact (t_trans _ _ _ _ _ Pm C)|].
  destruct (rwrites_dec y (proj1 Hb)) as [Ry|No]; [exact (t_trans _ _ _ _ _ Pm (Hr y d Ry Hb))|].
  assert (Nr : ~ rwrites p N T (aid y)).
  { intros (a & x & s & Ia & Ea & J & Re). assert (a = y) by (apply (same_aid _ _ Wfa); auto; exact (proj1 Hb)). subst a.
    rewrite (No x s J) in Re. discriminate. }
  destruct n as [|n]; cbn [rp] in P.
  - destruct P as [_ [Rw|G]]; [contradiction|exact (G y d eq_refl Hb)].
  - destruct P as (m' & P & [[_ [Rw|G]]|(a & b & <- & Eb & Hab)]); [contradiction| |].
    + exact (t_trans _ _ _ _ _ (IH n ltac:(lia) w _ P) (G y d eq_refl Hb)).
    + assert (b = y) by (apply (same_aid _ _ Wfa); auto; [exact (proj1 (proj2 Hab))|exact (proj1 Hb)]). subst b.
      apply (IH (S n) ltac:(lia) w (aid d)). cbn [rp]. exists (aid a). split; [exact P|]. right.
      exists a, d. split; [reflexivity|]. split; [reflexivity|]. exact (hb_trans p N T W R Fin a y d Hab Hb).
Qed.
Lemma rp_of : forall i m j, thru p N T wo i m -> (m = j \/ clos_trans nat (R_ p N T wo) m j) -> exists n, rp n i j.
Proof.
  intros i m j G [<-|H]; [exists 0; exact G|]. apply clos_trans_tn1 in H. induction H as [j H|j k H _ (n & IH)].
  - exists 1. cbn [rp]. eauto.
  - exists (S n). cbn [rp]. eauto.
Qed.
Lemma either_thru : forall a b, clos_trans nat (R_ p N T wo) a b ->
  a < b \/ exists i j, thru p N T wo i j /\ (a = i \/ clos_trans nat (R_ p N T wo) a i) /\ (j = b \/ clos_trans nat (R_ p N T wo) j b).
Proof.
  intros a b H. induction H as [a b E|a b d H1 IH1 H2 IH2].
  - destruct E as [G|(x & y & <- & <- & Hxy)]; [right; exists a, b; auto|left; exact (hb_aid p N T W R Fin x y Hxy)].
  - destruct IH1 as [L1|(i & j & G & P & Q)].
    + destruct IH2 as [L2|(i & j & G & P & Q)]; [left; lia|]. right. exists i, j. split; auto. split; auto. right.
      destruct P as [<-|P]; [exact H1|eapply t_trans; eauto].
    + right. exists i, j. split; auto. split; auto. right. destruct Q as [->|Q]; [exact H2|eapply t_trans; eauto].
Qed.
Theorem R_acyclic : forall a, ~ clos_trans nat (R_ p N T wo) a a.
Proof.
  intros a H. destruct (either_thru a a H) as [L|(i & j & G & P & Q)]; [lia|].
  assert (C : j = i \/ clos_trans nat (R_ p N T wo) j i).
  { destruct Q as [->|Q], P as [E|P]; [left; congruence|right; exact P|right; subst; exact Q|right; eapply t_trans; [exact Q|exact P]]. }
  destruct (rp_of i j i G C) as (n & Rp). pose proof (rp_com n i i Rp) as Cy.
  destruct Ord as (_ & _ & _ & _ & Ac). exact (Ac i Cy).
Qed.

(* ---------- P2 ---------- *)
(* L: some of the accesses, with the writers of what they observe *)
Section Order.
Variable L : list acc.
Hypotheses (Nd : NoDup L) (Sub_ : forall a, In a L -> In a A).
Hypothesis Clo : forall a x s c, In a L -> reads a x -> orig T (obsat (areads a) x) x = Some s -> In c A -> In (x, s) (awrites c) -> In c L.
Hypothesis Hcf : forall u v tu tv, cf p N T wo u v tu tv -> In u L -> In v L -> before L u v.
Hypothesis Hpo : forall a b, In a L -> In b L -> actx a = actx b -> aslot a < aslot b -> before L a b.

Lemma not_after : forall h a t b, L = h ++ a :: t -> In b h -> ~ before L a b.
Proof.
  intros h a t b E I B.
  assert (B2 : before L b a).
  { apply in_split in I. destruct I as (h1 & h2 & ->). exists h1, h2, t. rewrite E, <- app_assoc. reflexivity. }
  assert (G : forall (l : list acc) x y, NoDup l -> before l x y -> before l y x -> False).
  { induction l as [|z l IH]; intros x y N9 (l1 & l2 & l3 & E1) (m1 & m2 & m3 & E2); [destruct l1; discriminate|].
    apply NoDup_cons_iff in N9. destruct N9 as [Nz N9].
    destruct l1 as [|z1 l1], m1 as [|z2 m1]; cbn in E1, E2; injection E1 as F1 G1; injection E2 as F2 G2.
    - subst x y. apply Nz. rewrite G1. apply in_or_app. right. left. reflexivity.
    - subst x. apply Nz. rewrite G2. apply in_or_app. right. right. apply in_or_app. right. left. exact (eq_sym eq_refl).
    - subst y. apply Nz. rewrite G1. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
    - apply (IH x y N9); [exists l1, l2, l3; exact G1|exists m1, m2, m3; exact G2]. }
  exact (G L a b Nd B B2).
Qed.
Lemma in_before : forall h a t b, L = h ++ a :: t -> before L b a -> In b h.
Proof.
  intros h a t b E (l1 & l2 & l3 & E2). rewrite E in E2, Nd. clear E. revert l1 E2 Nd.
  induction h as [|y h IH]; intros l1 E2 N9.
  - exfalso. cbn in E2, N9. apply NoDup_cons_iff in N9. destruct N9 as [Ni _].
    destruct l1 as [|z l1]; cbn in E2; injection E2 as Ex Et.
    + destruct Ni. rewrite Et, Ex. apply in_or_app. right. left. reflexivity.
    + destruct Ni. rewrite Et. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
  - cbn [app] in E2, N9. apply NoDup_cons_iff in N9. destruct N9 as [_ N9]. destruct l1 as [|z l1]; cbn in E2; injection E2 as Ex Et.
    + left. exact Ex.
    + right. exact (IH l1 Et N9).
Qed.
Lemma order_items : forall x a b pa pb ta tb wa wb, In a A -> In b A -> b <> a ->
  item T wo b x pb tb wb -> item T wo a x pa ta wa -> pb < pa -> orb wb wa = true ->
  In b L -> In a L -> before L b a.
Proof.
  intros x a b pa pb ta tb wa wb Ia Ib Ne Hb Ha Lp Or Lb La_. destruct (Nat.eq_dec (actx b) (actx a)) as [Ec|Ec].
  - apply Hpo; [exact Lb|exact La_|exact Ec|]. exact (cell_po x a b _ _ _ _ _ _ Ia Ib Ec Ne Hb Ha Lp Or).
  - apply (Hcf b a tb ta); auto. split; auto. split; auto. split; auto. exists x, pb, pa, wb, wa. auto.
Qed.

Section Cell2.
Variable x : cell.
Hypothesis Ix : In x (tcells A).
(* what the storage of x is after h *)
Definition Qh (h : list acc) : Prop :=
  (M T h x = init x /\ forall b s, In b h -> In (x, s) (awrites b) -> real T s = false) \/
  (exists b s, In b h /\ In (x, s) (awrites b) /\ real T s = true /\ M T h x = wval T s x /\
     forall b' s', In b' h -> In (x, s') (awrites b') -> real T s' = true -> wplace T wo x s' <= wplace T wo x s).
Lemma in_O : forall a s, In a A -> In (x, s) (awrites a) -> In s (wo x).
Proof. intros a s Ia J. apply (O_in x Ix). eauto. Qed.
Lemma place_inj : forall s s', In s (wo x) -> In s' (wo x) -> real T s = true -> real T s' = true ->
  wplace T wo x s = wplace T wo x s' -> s = s'.
Proof.
  intros s s' I I' Re Re' E. unfold wplace in E.
  apply (index_inj (filter (real T) (wo x))); [apply filter_In; auto|apply filter_In; auto|lia].
Qed.
Lemma read_value : forall h a t, L = h ++ a :: t -> reads a x -> Qh h -> M T h x = osym T (areads a) x.
Proof.
  intros h a t E Rx Q.
  assert (La_ : In a L) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (Ia : In a A) by (apply Sub_; exact La_).
  assert (Lh : forall b, In b h -> In b L) by (intros b I; rewrite E; apply in_or_app; auto).
  assert (Sub : forall b, In b h -> In b A) by (intros b I; apply Sub_; apply Lh; exact I).
  assert (Na : ~ In a h).
  { rewrite E in Nd. apply NoDup_remove_2 in Nd. intros I. apply Nd. apply in_or_app. auto. }
  destruct (orig_spec x Ix a Ia Rx) as [V Sp]. rewrite <- V.
  assert (Ra : item T wo a x (rplace T wo x (obsat (areads a) x)) (aid a) false) by (apply it_r; exact Rx).
  unfold rplace in Ra. destruct (orig T (obsat (areads a) x) x) as [s|] eqn:Oq; cbn [val_of].
  - destruct (obsat (areads a) x) as [w|] eqn:Ob; [|discriminate]. destruct Sp as [Iw [_ Sh]].
    rewrite Oq in Sh. destruct Sh as (Is & Res & Le & _).
    destruct (proj1 (O_in x Ix s) Is) as (c & Ic & Jc).
    assert (Lc : In c L). { apply (Clo a x s c La_ Rx); auto. rewrite Ob. unfold orig. exact Oq. }
    assert (Nc : c <> a).
    { intros ->. pose proof (atomic_next x Ix a s Ia Rx Jc) as Nx. rewrite Ob in Nx.
      destruct (next_index x Ix w s Iw Nx) as [_ Id]. lia. }
    assert (Ch : In c h).
    { apply (in_before h a t c E). apply (order_items x a c _ _ _ _ _ _ Ia Ic Nc (it_w T wo c x s Jc Res) Ra); [lia|reflexivity|exact Lc|exact La_]. }
    destruct Q as [[_ No]|(b & s2 & Ib & Jb & Re2 & Mv & Max)].
    { rewrite (No c s Ch Jc) in Res. discriminate. }
    rewrite Mv. pose proof (Max c s Ch Jc Res) as Le2.
    destruct (Nat.eq_dec (wplace T wo x s2) (wplace T wo x s)) as [Eq|Ne].
    + assert (Es : s2 = s) by (apply place_inj; auto; exact (in_O b s2 (Sub b Ib) Jb)). rewrite Es. reflexivity.
    + exfalso. assert (Nb : a <> b) by (intros <-; contradiction).
      apply (not_after h a t b E Ib). apply (order_items x b a _ _ _ _ _ _ (Sub b Ib) Ia Nb Ra (it_w T wo b x s2 Jb Re2)); [|reflexivity|exact La_|exact (Lh b Ib)].
      unfold wplace in *. lia.
  - destruct Q as [[Mi _]|(b & s2 & Ib & Jb & Re2 & _)]; [exact Mi|]. exfalso.
    assert (Nb : a <> b) by (intros <-; contradiction).
    apply (not_after h a t b E Ib). apply (order_items x b a _ _ _ _ _ _ (Sub b Ib) Ia Nb Ra (it_w T wo b x s2 Jb Re2)); [|reflexivity|exact La_|exact (Lh b Ib)].
    unfold wplace. lia.
Qed.
Lemma M_step : forall h a, In a A ->
  (forall s, In (x, s) (awrites a) -> M T (h ++ [a]) x = wval T s x) /\
  ((forall s, ~ In (x, s) (awrites a)) -> M T (h ++ [a]) x = M T h x).
Proof.
  intros h a Ia. rewrite M_snoc. unfold updm. destruct (find (fun w => fst w =? x) (awrites a)) as [(y, s0)|] eqn:F.
  - apply find_some in F. destruct F as [I0 E0]. cbn [fst] in E0. apply Nat.eqb_eq in E0. subst y. cbn [snd]. split.
    + intros s J. rewrite (wf_one _ _ Wfa a x s0 s Ia I0 J). reflexivity.
    + intros No. destruct (No s0 I0).
  - split; [|reflexivity]. intros s J. pose proof (find_none _ _ F (x, s) J) as H. cbn [fst] in H. rewrite Nat.eqb_refl in H. discriminate.
Qed.
Lemma writes_x : forall a, (exists s, In (x, s) (awrites a)) \/ (forall s, ~ In (x, s) (awrites a)).
Proof.
  intros a. destruct (find (fun w => fst w =? x) (awrites a)) as [(y, s0)|] eqn:F.
  - apply find_some in F. destruct F as [I0 E0]. cbn [fst] in E0. apply Nat.eqb_eq in E0. subst y. eauto.
  - right. intros s J. pose proof (find_none _ _ F (x, s) J) as H. cbn [fst] in H. rewrite Nat.eqb_refl in H. discriminate.
Qed.
Lemma Q_all : forall h t, L = h ++ t -> Qh h.
Proof.
  intros h. induction h as [|a h IH] using rev_ind; intros t E.
  - left. split; [reflexivity|]. intros b s [].
  - assert (E' : L = h ++ a :: t) by (rewrite E, <- app_assoc; reflexivity).
    pose proof (IH _ E') as Q. clear IH.
    assert (La_ : In a L) by (rewrite E'; apply in_or_app; right; left; reflexivity).
    assert (Ia : In a A) by (apply Sub_; exact La_).
    assert (Lh : forall b, In b h -> In b L) by (intros b I; rewrite E'; apply in_or_app; auto).
    assert (Sub : forall b, In b h -> In b A) by (intros b I; apply Sub_; apply Lh; exact I).
    assert (Na : ~ In a h).
    { pose proof Nd as Nd9. rewrite E' in Nd9. apply NoDup_remove_2 in Nd9. intros I. apply Nd9. apply in_or_app. auto. }
    assert (Keep : (forall s, In (x, s) (awrites a) -> real T s = false) -> M T (h ++ [a]) x = M T h x -> Qh (h ++ [a])).
    { intros Nr Em. unfold Qh. rewrite Em. destruct Q as [[Mi No]|(b & s & Ib & Jb & Re & Mv & Max)].
      - left. split; auto. intros b s I J. apply in_app_iff in I. destruct I as [I|[<-|[]]]; eauto.
      - right. exists b, s. split; [apply in_or_app; auto|]. split; auto. split; auto. split; auto.
        intros b' s' I J Re'. apply in_app_iff in I. destruct I as [I|[<-|[]]]; eauto. rewrite (Nr s' J) in Re'. discriminate. }
    destruct (M_step h a Ia) as [Mw Mn]. destruct (writes_x a) as [(s & J)|No].
    2:{ apply Keep; [intros s J; destruct (No s J)|exact (Mn No)]. }
    destruct (real T s) eqn:Re.
    + right. exists a, s. split; [apply in_or_app; right; left; reflexivity|]. split; auto. split; auto. split; [exact (Mw s J)|].
      intros b' s' I J' Re'. apply in_app_iff in I. destruct I as [I|[<-|[]]].
      2:{ rewrite (wf_one _ _ Wfa a x s' s Ia J' J). lia. }
      destruct (le_lt_dec (wplace T wo x s') (wplace T wo x s)) as [Q9|Q9]; auto. exfalso.
      assert (Nb : a <> b') by (intros <-; contradiction).
      apply (not_after h a t b' E' I). apply (order_items x b' a _ _ _ _ _ _ (Sub b' I) Ia Nb
        (it_w T wo a x s J Re) (it_w T wo b' x s' J' Re') Q9); [reflexivity|exact La_|exact (Lh b' I)].
    + assert (One : forall s', In (x, s') (awrites a) -> s' = s) by (intros s' J'; exact (wf_one _ _ Wfa a x s' s Ia J' J)).
      apply Keep; [intros s' J'; rewrite (One s' J'); exact Re|]. rewrite (Mw s J).
      destruct (write_facts a x s Ia J) as [_ [Re9|(vs & l & _ & Ra & Rx & Vw)]]; [congruence|].
      rewrite Vw, <- Ra. symmetry. exact (read_value h a t E' Rx Q).
Qed.
Lemma final_value : (forall a, In a A -> In a L) -> M T L x = outmem T wo x.
Proof.
  intros All. assert (Mem : forall a, In a L <-> In a A) by (intros a; split; auto).
  pose proof (Q_all L [] (eq_sym (app_nil_r _))) as Q. unfold outmem.
  destruct (rev (wo x)) as [|w l] eqn:Er.
  - assert (Eo : wo x = []) by (rewrite <- (rev_involutive (wo x)), Er; reflexivity).
    destruct Q as [[Mi _]|(b & s & Ib & Jb & _)]; [exact Mi|]. apply Mem in Ib.
    pose proof (in_O b s Ib Jb) as I. rewrite Eo in I. destruct I.
  - assert (Eo : wo x = rev l ++ [w]).
    { rewrite <- (rev_involutive (wo x)), Er. reflexivity. }
    assert (Iw : In w (wo x)) by (rewrite Eo; apply in_or_app; right; left; reflexivity).
    assert (Last : forall z, In z (wo x) -> index z (wo x) <= index w (wo x)).
    { intros z Iz. pose proof (O_nodup x Ix) as N9. rewrite Eo in N9, Iz |- *.
      assert (Iw9 : forall l0, ~ In w l0 -> index w (l0 ++ [w]) = length l0).
      { induction l0 as [|y l0 IH0]; intros Nw; cbn [app index length]; [rewrite Nat.eqb_refl; reflexivity|].
        destruct (Nat.eqb_spec y w) as [->|]; [destruct Nw; left; reflexivity|]. rewrite IH0; auto. intros H. apply Nw. right. exact H. }
      rewrite Iw9.
      2:{ intros H. apply NoDup_remove_2 in N9. apply N9. rewrite app_nil_r. exact H. }
      pose proof (index_lt_length (rev l ++ [w]) z Iz) as L9. rewrite length_app in L9. cbn [length] in L9. lia. }
    pose proof (O_length x Ix) as Ol. pose proof (index_lt_length (wo x) w Iw) as Il.
    pose proof (orig_fuel x Ix (S (index w (wo x))) w (S (length T)) Iw ltac:(lia) ltac:(lia)) as [V Sh].
    rewrite <- V. destruct (orig_ T (S (length T)) (Some w) x) as [s|]; cbn [val_of].
    + destruct Sh as (Is & Res & Le & Nb). destruct (proj1 (O_in x Ix s) Is) as (c & Ic & Jc).
      destruct Q as [[_ No]|(b & s2 & Ib & Jb & Re2 & Mv & Max)].
      { rewrite (No c s (proj2 (Mem c) Ic) Jc) in Res. discriminate. }
      rewrite Mv. pose proof (Max c s (proj2 (Mem c) Ic) Jc Res) as Le2.
      assert (I2 : In s2 (wo x)) by (apply (in_O b s2); [apply Mem; exact Ib|exact Jb]).
      destruct (Nat.eq_dec (wplace T wo x s2) (wplace T wo x s)) as [Eq|Ne].
      * assert (Es : s2 = s) by (apply place_inj; auto). rewrite Es. reflexivity.
      * exfalso. assert (Ls : index s (wo x) < index s2 (wo x)).
        { apply (wplace_lt x Ix); auto. lia. }
        pose proof (Nb s2 I2 Re2 Ls). pose proof (Last s2 I2). lia.
    + destruct Q as [[Mi _]|(b & s2 & Ib & Jb & Re2 & _)]; [exact Mi|]. exfalso.
      assert (I2 : In s2 (wo x)) by (apply (in_O b s2); [apply Mem; exact Ib|exact Jb]).
      pose proof (Sh s2 I2 Re2). pose proof (Last s2 I2). lia.
Qed.
End Cell2.

Theorem prefix_values : forall h a t x, L = h ++ a :: t -> reads a x -> M T h x = osym T (areads a) x.
Proof.
  intros h a t x E Rx.
  assert (Ia : In a A) by (apply Sub_; rewrite E; apply in_or_app; right; left; reflexivity).
  assert (Ix : In x (tcells A)) by exact (wf_rc _ _ Wfa a x Ia Rx).
  exact (read_value x Ix h a t E Rx (Q_all x Ix h _ E)).
Qed.
Theorem final_values : (forall a, In a A -> In a L) -> forall x, M T L x = outmem T wo x.
Proof.
  intros All x. destruct (in_dec Nat.eq_dec x (tcells A)) as [Ix|Nx]; [exact (final_value x Ix All)|].
  assert (Eo : wo x = []) by (destruct Ord as (H & _); exact (H x Nx)).
  unfold outmem. rewrite Eo. cbn [rev].
  assert (G : forall h, (forall a, In a h -> In a A) -> M T h x = init x).
  { induction h as [|a h IH] using rev_ind; intros Sh; [reflexivity|]. rewrite M_snoc. unfold updm.
    destruct (find (fun w => fst w =? x) (awrites a)) as [(y, s0)|] eqn:F.
    - exfalso. apply find_some in F. destruct F as [I0 E0]. cbn [fst] in E0. apply Nat.eqb_eq in E0. subst y.
      apply Nx. apply (wf_wc _ _ Wfa a x s0); [apply Sh; apply in_or_app; right; left; reflexivity|exact I0].
    - apply IH. intros b I. apply Sh. apply in_or_app. auto. }
  apply G. exact Sub_.
Qed.
End Order.

Theorem P2 : forall L, NoDup L -> (forall a, In a L <-> In a A) ->
  (forall u v tu tv, cf p N T wo u v tu tv -> before L u v) ->
  (forall a b, In a L -> In b L -> actx a = actx b -> aslot a < aslot b -> before L a b) ->
  (forall h a t x, L = h ++ a :: t -> reads a x -> M T h x = osym T (areads a) x) /\
  (forall x, M T L x = outmem T wo x).
Proof.
  intros L Nd Mem Hcf Hpo.
  assert (Sb : forall a, In a L -> In a A) by (intros a I; apply Mem; exact I).
  assert (Cl : forall a x s c, In a L -> reads a x -> orig T (obsat (areads a) x) x = Some s -> In c A -> In (x, s) (awrites c) -> In c L)
    by (intros; apply Mem; assumption).
  split.
  - exact (prefix_values L Nd Sb Cl (fun u v tu tv C _ _ => Hcf u v tu tv C) Hpo).
  - apply (final_values L Nd Sb Cl (fun u v tu tv C _ _ => Hcf u v tu tv C) Hpo). intros a Ia. apply Mem. exact Ia.
Qed.
End Main.
End WithInit.
