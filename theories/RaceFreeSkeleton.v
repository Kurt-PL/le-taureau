(* The race-free theorem (Statements.II_race_free_sc) assembled from its pieces.  Each piece is a
   Section hypothesis; nothing is assumed outside the Section, and race_free_sc_from_pieces carries
   them all as premises.  The pieces are proved in the files that follow. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.
Section Defs.
Variables (p : prog) (N : nat) (T : trace) (wo : cell -> list wid).
Let A := accs p N T.

(* ---------- the conflict order of the finished execution ---------- *)
(* a store part that writes: not a store back *)
Definition real (w : wid) : bool :=
  match nth_error T w with
  | Some q => match pkd q with KSt _ _ => true | KCs _ _ _ ok => ok | _ => false end
  | None => false
  end.
(* the write a load has observed, a store back read as what it repeats *)
Fixpoint orig_ (fuel : nat) (w : option wid) (x : cell) : option wid :=
  match fuel, w with
  | S f, Some s => match nth_error T s with
                   | Some q => match pkd q with KCs _ _ l false => orig_ f (obsat (partobs T l) x) x | _ => Some s end
                   | None => Some s
                   end
  | _, _ => w
  end.
Definition orig (w : option wid) (x : cell) : option wid := orig_ (S (length T)) w x.
Fixpoint index (w : wid) (l : list wid) : nat :=
  match l with [] => 0 | a :: l' => if Nat.eqb a w then 0 else S (index w l') end.
(* the place of a write, and of a load of what it observed, in the cell order *)
Definition wplace (x : cell) (w : wid) : nat := 2 * index w (filter real (wo x)) + 2.
Definition rplace (x : cell) (w : option wid) : nat :=
  match orig w x with Some s => S (wplace x s) | None => 1 end.
(* a part of access a on cell x: its place, its time, whether it writes *)
Inductive item (a : acc) (x : cell) : nat -> nat -> bool -> Prop :=
| it_r : reads a x -> item a x (rplace x (obsat (areads a) x)) (aid a) false
| it_w : forall s, In (x, s) (awrites a) -> real s = true -> item a x (wplace x s) s true.
Definition cf (u v : acc) (tu tv : nat) : Prop :=
  In u A /\ In v A /\ actx u <> actx v /\
  exists x pu pv wu wv, item u x pu tu wu /\ item v x pv tv wv /\ pu < pv /\ orb wu wv = true.

Definition between (a : acc) : Prop := between_walls p (actx a) (rf p N T (actx a)) (aslot a).
Definition hb_ := hb p N T.
(* a guard() of c between the slots j and k *)
Definition gat (c j k : nat) : bool :=
  existsb (fun e => match gtm p N T c (eslot e) with Some _ => Nat.ltb j (eslot e) && Nat.ltb (eslot e) k | None => false end)
          (fin p N T c).
Definition hbb (a b : acc) : bool :=
  existsb (fun g1 => existsb (fun g2 =>
     match gtm p N T (actx a) (eslot g1), gtm p N T (actx b) (eslot g2) with
     | Some t1, Some t2 =>
         Nat.ltb (aslot a) (eslot g1) && Nat.ltb (eslot g2) (aslot b) && Nat.leb t1 t2
     | _, _ => false
     end) (fin p N T (actx b))) (fin p N T (actx a)).
Lemma hbb_spec : forall a b, In a A -> In b A -> (hb_ a b <-> hbb a b = true).
Proof.
  intros a b Ia Ib. unfold hbb. split.
  - intros (_ & _ & g1 & g2 & t1 & t2 & (I1 & S1) & (I2 & S2) & L1 & L2 & L).
    apply existsb_exists. exists g1. split; auto. apply existsb_exists. exists g2. split; auto.
    rewrite S1, S2. rewrite !andb_true_iff, !Nat.ltb_lt, Nat.leb_le. auto.
  - intros H. apply existsb_exists in H. destruct H as (g1 & I1 & H). apply existsb_exists in H. destruct H as (g2 & I2 & H).
    destruct (gtm p N T (actx a) (eslot g1)) as [t1|] eqn:S1; try discriminate.
    destruct (gtm p N T (actx b) (eslot g2)) as [t2|] eqn:S2; try discriminate.
    rewrite !andb_true_iff, !Nat.ltb_lt, Nat.leb_le in H. destruct H as [[L1 L2] L].
    split; auto. split; auto. exists g1, g2, t1, t2. unfold gd. auto 10.
Qed.
(* what the finished execution puts before what.  R_ i j: i is before j in the common order, in a way that
   goes on through every guard() after j; or i and j are "ordered by guards".  (A store back can happen
   after a guard() that follows its joint access, so not every path into a joint access goes on.)  A
   conflict whose second access is between guard()s is one, and R_ has no cycle (ConflictOrder.v) *)
Definition hbn (i j : nat) : Prop := exists a b, aid a = i /\ aid b = j /\ hb_ a b.
Definition comp_ (i j : nat) : Prop := clos_trans nat (erel (com p N T wo)) i j.
Definition rwrites (i : nat) : Prop := exists a x s, In a A /\ aid a = i /\ In (x, s) (awrites a) /\ real s = true.
Definition thru (i j : nat) : Prop := comp_ i j /\ (rwrites j \/ forall v d, aid v = j -> hb_ v d -> comp_ i (aid d)).
Definition R_ (i j : nat) : Prop := thru i j \/ hbn i j.

(* the lemma, up to time tau *)
Definition Mbelow (tau : nat) : Prop := forall u v tu tv, cf u v tu tv -> tu < tau -> tv < tau ->
  ~ (between u /\ between v) -> hb_ u v.

(* ---------- at a time tau ---------- *)
(* an access: but for a store back; a guard(): its time has come (every other evaluation is nothing here) *)
Definition complete_at (tau c : nat) (e : ev) : Prop :=
  match ei e with
  | ILd _ _ _ => exists l, elp e = Some l /\ l < tau
  | ISt _ _ _ _ => exists s, esp e = Some s /\ s < tau
  | ICas _ _ _ _ _ => (exists l, elp e = Some l /\ l < tau) /\ (eok e = true -> forall s, esp e = Some s -> s < tau)
  | _ => forall t, gtm p N T c (eslot e) = Some t -> t < tau
  end.
(* no access and no guard() of c before slot k is incomplete: k is at or below c's hole *)
Definition below_hole (tau c k : nat) : Prop :=
  forall e, In e (fin p N T c) -> eslot e < k -> complete_at tau c e.
Definition inP (tau : nat) (a : acc) : Prop := In a A /\ aid a < tau /\ below_hole tau (actx a) (aslot a).
Definition guard_at (c k g : nat) : Prop := exists e, gd p N T c e g /\ eslot e = k.

(* what the replay of the part below the holes must be given *)
Definition P_list (tau : nat) (L : list node) : Prop :=
  NoDup (map (fun n => (nc n, nk n)) L) /\
  (forall n, In n L -> okn p N T n) /\
  (forall h n t, L = h ++ n :: t -> forall j, j < nk n -> sync p N T (nc n) j ->
     exists m, In m h /\ nc m = nc n /\ nk m = j) /\
  (forall h a t x, L = h ++ NA a :: t -> reads a x -> M T (accof h) x = osym T (areads a) x) /\
  (forall a, In (NA a) L <-> inP tau a) /\
  (forall c k, In (NG c k) L <-> exists g, guard_at c k g /\ g < tau) /\
  (forall h t c k d j g g', L = h ++ NG c k :: t -> guard_at c k g -> guard_at d j g' -> g' < g ->
     In (NG d j) h).
End Defs.

Section Pieces.
(* P1: a conflict into an access between guards is in R_, which has no cycle.  (NOT all conflicts: a
   context's load of its own store is not in the common order unless something is bound; and
   cf with "ordered by guards" does have cycles in racy executions.) *)
Hypothesis cf_com_between : forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall u v tu tv, cf p N T wo u v tu tv -> between p N T v -> R_ p N T wo (aid u) (aid v).
Hypothesis R_acyclic : forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall a, ~ clos_trans nat (R_ p N T wo) a a.
(* P2: all accesses in an order that respects the conflict order and programme order give every load
   its observed value and leave the storage of the execution *)
Hypothesis order_reads : forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall L, NoDup L -> (forall a, In a L <-> In a (accs p N T)) ->
  (forall u v tu tv, cf p N T wo u v tu tv -> before L u v) ->
  (forall a b, In a L -> In b L -> actx a = actx b -> aslot a < aslot b -> before L a b) ->
  (forall h a t x, L = h ++ a :: t -> reads a x -> M T h x = osym T (areads a) x) /\
  (forall x, M T L x = outmem T wo x).
(* P_order: the order of the part below the stopping points *)
Hypothesis P_order : forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall tau, Mbelow p N T wo tau -> tau < length T -> exists L, P_list p N T tau L.
(* P_runs: from the replay of that part, the runs above give an interleaving with a race, whenever
   x, the part at time tau, completes an unordered conflict *)
Hypothesis P_runs : forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall tau, Mbelow p N T wo tau ->
  forall u v tu tv, cf p N T wo u v tu tv -> Nat.max tu tv = tau ->
  ~ (between p N T u /\ between p N T v) -> ~ hb_ p N T u v ->
  forall L sl s, P_list p N T tau L -> reach p sl s ->
  is_state p N T (M T (accof L)) (fun c => nxtn c L) s -> Forall2 (matches p N T) L (filter shown sl) ->
  exists l g, complete_run p N init l g /\ race p l g.

Lemma item_time : forall p N T wo, run p N T -> finishedb p N T = true ->
  forall a x q t w, In a (accs p N T) -> item T wo a x q t w -> t < length T.
Proof.
  intros p N T wo R Fin a x q t w Ia H. destruct (acc_of p N T a Ia) as (e & (Lc & Ie) & Ma).
  destruct (fields T _ _ _ Ma) as (_ & F & _ & _ & _ & Wa & _).
  destruct (ev_St p (actx a) T N e (run_linked p N _ R) Ie) as (Hl & Hs & _).
  inversion H as [Rd|s J Re]; subst.
  - unfold first_part in F. destruct (elp e) as [l|] eqn:El.
    + injection F as <-. destruct (Hl l eq_refl) as (qq & Hq & _). apply nth_error_Some. congruence.
    + destruct (Hs _ F) as (qq & Hq & _). apply nth_error_Some. congruence.
  - rewrite Wa in J. destruct (esp e) as [s0|] eqn:Es; [|destruct J]. apply in_map_iff in J.
    destruct J as (y & E & _). injection E as _ <-. destruct (Hs _ eq_refl) as (qq & Hq & _).
    apply nth_error_Some. congruence.
Qed.

(* the lemma, at all times *)
Lemma lemma_all : forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  race_free p N init -> forall tau, tau <= length T -> Mbelow p N T wo tau.
Proof.
  intros p N T wo W CF Bd Ad RF. pose proof Ad as (R & Fin & Ord).
  induction tau as [|tau IH]; intros Lt u v tu tv C Lu Lv Nb; [lia|].
  specialize (IH ltac:(lia)). destruct (Nat.eq_dec (Nat.max tu tv) tau) as [E|E].
  2:{ apply (IH u v tu tv C); auto; lia. }
  assert (Dec : hb_ p N T u v \/ ~ hb_ p N T u v).
  { pose proof C as (Iu & Iv & _). destruct (hbb p N T u v) eqn:Q; [left; apply (hbb_spec p N T u v Iu Iv); exact Q|].
    right. intros H. apply (hbb_spec p N T u v Iu Iv) in H. congruence. }
  destruct Dec as [H|H]; [exact H|]. exfalso.
  destruct (P_order p N T wo W CF Bd Ad tau IH ltac:(lia)) as (L & PL).
  pose proof PL as (Nd & Ok & Po & Rd & _).
  destruct (replay p N T W CF R Fin L Nd Ok Po Rd) as (sl & s & Rs & St_ & F2).
  destruct (P_runs p N T wo W CF Bd Ad tau IH u v tu tv C E Nb H L sl s PL Rs St_ F2) as (l & g & Cr & Rc).
  exact (RF l g Cr Rc).
Qed.

(* ---------- the final theorem ---------- *)
(* the conflict order as a list of edges *)
Definition items_of (T : trace) (wo : cell -> list wid) (a : acc) (x : cell) : list (nat * nat * bool) :=
  (if memn x (map fst (areads a)) then [(rplace T wo x (obsat (areads a) x), aid a, false)] else []) ++
  flat_map (fun xs => if Nat.eqb (fst xs) x && real T (snd xs) then [(wplace T wo x (snd xs), snd xs, true)] else []) (awrites a).
Lemma items_spec : forall T wo a x q t w, In (q, t, w) (items_of T wo a x) <-> item T wo a x q t w.
Proof.
  intros. unfold items_of. rewrite in_app_iff, in_flat_map. split.
  - intros [H|((y, s) & I & H)].
    + destruct (memn x (map fst (areads a))) eqn:M; [|destruct H]. destruct H as [H|[]]. injection H as <- <- <-.
      apply it_r. red. apply memn_in. exact M.
    + cbn [fst snd] in H. destruct (Nat.eqb_spec y x) as [->|]; [|destruct H]. destruct (real T s) eqn:Re; [|destruct H].
      destruct H as [H|[]]. injection H as <- <- <-. apply it_w; auto.
  - intros H. inversion H as [Rd|s J Re]; subst.
    + left. replace (memn x (map fst (areads a))) with true by (symmetry; apply memn_in; exact Rd). left. reflexivity.
    + right. exists (x, t). split; [exact J|]. cbn [fst snd]. rewrite Nat.eqb_refl, Re. left. reflexivity.
Qed.
Definition cfl (p : prog) (N : nat) (T : trace) (wo : cell -> list wid) : list (nat * nat) :=
  let A := accs p N T in
  flat_map (fun u => flat_map (fun v => if Nat.eqb (actx u) (actx v) then [] else
    flat_map (fun x => flat_map (fun i => flat_map (fun j =>
      if Nat.ltb (fst (fst i)) (fst (fst j)) && orb (snd i) (snd j) then [(aid u, aid v)] else [])
      (items_of T wo v x)) (items_of T wo u x)) (tcells A)) A) A.
Lemma cfl_spec : forall p N T wo, run p N T -> finishedb p N T = true -> forall i j,
  In (i, j) (cfl p N T wo) <-> exists u v tu tv, cf p N T wo u v tu tv /\ aid u = i /\ aid v = j.
Proof.
  intros p N T wo R Fin i j. pose proof (accs_awf p N T R Fin) as Wfa. unfold cfl. split.
  - intros H. apply in_flat_map in H. destruct H as (u & Iu & H). apply in_flat_map in H. destruct H as (v & Iv & H).
    destruct (Nat.eqb_spec (actx u) (actx v)) as [|Ne]; [destruct H|]. apply in_flat_map in H. destruct H as (x & Ix & H).
    apply in_flat_map in H. destruct H as (((pu, tu), wu) & I1 & H). apply in_flat_map in H.
    destruct H as (((pv, tv), wv) & I2 & H). cbn [fst snd] in H.
    destruct (Nat.ltb_spec pu pv) as [L|]; [|destruct H]. destruct (orb wu wv) eqn:O; [|destruct H].
    destruct H as [H|[]]. injection H as <- <-. exists u, v, tu, tv. split; auto.
    split; auto. split; auto. split; [exact Ne|]. exists x, pu, pv, wu, wv. rewrite <- !items_spec. auto.
  - intros (u & v & tu & tv & (Iu & Iv & Ne & x & pu & pv & wu & wv & H1 & H2 & L & O) & <- & <-).
    apply in_flat_map. exists u. split; auto. apply in_flat_map. exists v. split; auto.
    destruct (Nat.eqb_spec (actx u) (actx v)) as [E|_]; [contradiction|].
    apply in_flat_map. exists x. split.
    { destruct H1 as [Rd|s J Re].
      - exact (wf_rc _ _ Wfa u x Iu Rd).
      - exact (wf_wc _ _ Wfa u x s Iu J). }
    apply in_flat_map. exists (pu, tu, wu). split; [apply items_spec; exact H1|].
    apply in_flat_map. exists (pv, tv, wv). split; [apply items_spec; exact H2|]. cbn [fst snd].
    destruct (Nat.ltb_spec pu pv); [|lia]. rewrite O. left. reflexivity.
Qed.

Section Final.
Variables (p : prog) (N : nat) (T : trace) (wo : cell -> list wid).
Hypotheses (W : wf p) (CF : cellful p) (Bd : bounded p N) (Ad : admissible p N T wo) (RF : race_free p N init).
Let A := accs p N T.
Let R : run p N T := proj1 Ad.
Let Fin : finishedb p N T = true := proj1 (proj2 Ad).
Let Wfa : awf (tcells A) A := accs_awf p N T R Fin.

Lemma M_full : forall u v tu tv, cf p N T wo u v tu tv -> ~ (between p N T u /\ between p N T v) -> hb_ p N T u v.
Proof.
  intros u v tu tv C Nb. pose proof C as (Iu & Iv & _ & x & pu & pv & wu & wv & H1 & H2 & _).
  apply (lemma_all p N T wo W CF Bd Ad RF (length T) (le_n _) u v tu tv C); auto.
  - exact (item_time p N T wo R Fin u x pu tu wu Iu H1).
  - exact (item_time p N T wo R Fin v x pv tv wv Iv H2).
Qed.

Definition cfn (i j : nat) : Prop := In (i, j) (cfl p N T wo).
Definition pon (i j : nat) : Prop :=
  exists a b, In a A /\ In b A /\ actx a = actx b /\ aslot a < aslot b /\ aid a = i /\ aid b = j.

Lemma acc_slot : forall a, In a A -> exists e, In e (fin p N T (actx a)) /\ eslot e = aslot a /\ aslot a < N /\
  ins p (actx a) (aslot a) (rf p N T (actx a)) = ei e /\ executes (ei e) (rf p N T (actx a)) = true /\
  isacc (ei e) = true /\ In (aid a) (parts_of e) /\ actx a < length p.
Proof.
  intros a Ia. destruct (acc_of p N T a Ia) as (e & (Lc & Ie) & Ma). destruct (fields T _ _ _ Ma) as (Ac & F & _ & Sa & _).
  destruct (ev_ins p N T W (actx a) e Ie) as (Ei & Xe & Lk). exists e. rewrite Sa. repeat split; auto.
  exact (first_part_in _ _ F).
Qed.
Lemma acc_at : forall a b, In a A -> In b A -> actx a = actx b -> aslot a = aslot b -> a = b.
Proof.
  intros a b Ia Ib Ec Es. destruct (acc_of p N T a Ia) as (e & (_ & Ie) & Ma). destruct (acc_of p N T b Ib) as (e' & (_ & Ie') & Mb).
  destruct (fields T _ _ _ Ma) as (_ & Fa & _ & Sa & _). destruct (fields T _ _ _ Mb) as (_ & Fb & _ & Sb & _).
  rewrite <- Ec in Ie', Mb. assert (e = e') by (apply (outs_one p (actx a) T N); auto; congruence). subst e'.
  apply (same_aid _ _ Wfa); auto. congruence.
Qed.

(* a step of programme order has a guard() between, or the first access is not between two *)
Lemma po_split : forall i j, pon i j -> hbn p N T i j \/
  (~ hbn p N T i j /\ exists a, In a A /\ aid a = i /\ ~ between p N T a).
Proof.
  intros i j (a & b & Ia & Ib & Ec & L & <- & <-).
  destruct (gat p N T (actx a) (aslot a) (aslot b)) eqn:G.
  - left. exists a, b. split; auto. split; auto. unfold gat in G. apply existsb_exists in G. destruct G as (g & Ig & G).
    destruct (gtm p N T (actx a) (eslot g)) as [t|] eqn:S1; try discriminate.
    apply andb_true_iff in G. rewrite !Nat.ltb_lt in G. destruct G as [G1 G2].
    split; auto. split; auto. exists g, g, t, t. unfold gd. rewrite <- Ec. auto 12.
  - right.
    assert (No : forall g t, gd p N T (actx a) g t -> aslot a < eslot g -> eslot g < aslot b -> False).
    { intros g t (Ig & Sg) L1 L2.
      assert (Q : gat p N T (actx a) (aslot a) (aslot b) = true); [|congruence].
      unfold gat. apply existsb_exists. exists g. split; auto. rewrite Sg, andb_true_iff, !Nat.ltb_lt. auto. }
    split.
    + intros (a' & b' & Ea & Eb & H).
      assert (a' = a) by (apply (same_aid _ _ Wfa); [exact (proj1 H)|exact Ia|exact Ea]).
      assert (b' = b) by (apply (same_aid _ _ Wfa); [exact (proj1 (proj2 H))|exact Ib|exact Eb]). subst a' b'.
      destruct H as (_ & _ & g1 & g2 & t1 & t2 & G1 & G2 & L1 & L2 & Lt12). rewrite <- Ec in G2.
      destruct (lt_dec (eslot g1) (aslot b)) as [Q|Q]; [exact (No g1 t1 G1 L1 Q)|].
      destruct (lt_dec (aslot a) (eslot g2)) as [Q2|Q2]; [exact (No g2 t2 G2 Q2 L2)|].
      pose proof (guard_guard p N T W R Fin (actx a) g2 t2 g1 t1 G2 G1 ltac:(lia)). lia.
    + exists a. split; auto. split; auto. intros (_ & i & Li & Gi & Nbw).
      destruct (acc_slot b Ib) as (eb & Ieb & Seb & Lb & Eib & Xb & Acb & _). rewrite <- Ec in Ieb, Eib, Xb.
      assert (Li2 : i < aslot b).
      { destruct (le_lt_dec (aslot b) i) as [Q|Q]; auto. exfalso.
        destruct (le_lt_dec (wst p (actx a) (rf p N T (actx a)) i) (aslot b)) as [Q2|Q2].
        - destruct (wall_fn _ _ _ _ (aslot b) Gi ltac:(lia)) as (f & F). rewrite F in Eib. rewrite <- Eib in Acb. discriminate.
        - apply (Nbw (aslot b)); [lia|]. split; [rewrite Eib; exact Xb|rewrite Eib; intros H; rewrite H in Acb; discriminate]. }
      destruct (guard_eval p N T W Fin (actx a) i ltac:(lia) Gi) as (g & t & Gd & Eg).
      pose proof (wst_le p (actx a) (rf p N T (actx a)) i).
      exact (No g t Gd ltac:(lia) ltac:(lia)).
Qed.
Lemma C_acyclic : forall i, ~ clos_trans nat (fun a b => cfn a b \/ pon a b) i i.
Proof.
  apply (cf_po_acyclic pon (hbn p N T) cfn) with
    (unfollowed := fun i => exists a, In a A /\ aid a = i /\ ~ between p N T a).
  - intros i j k (a & b & Ia & Ib & E1 & L1 & <- & <-) (b' & d & Ib' & Id & E2 & L2 & Ej & <-).
    assert (b' = b) by (apply (same_aid _ _ Wfa); auto). subst b'. exists a, d. repeat split; auto; try congruence; lia.
  - intros i (a & b & Ia & Ib & _ & L & E1 & E2). assert (a = b) by (apply (same_aid _ _ Wfa); auto; congruence). subst. lia.
  - exact po_split.
  - intros z q Hc (a & Ia & Ea & Nb). apply (cfl_spec p N T wo R Fin) in Hc. destruct Hc as (u & v & tu & tv & C & <- & Ev).
    pose proof C as (Iu & Iv & _). assert (v = a) by (apply (same_aid _ _ Wfa); auto; congruence). subst v.
    exists u, a. split; auto. split; auto. apply (M_full u a tu tv C). intros [_ H]. contradiction.
  - intros z q s (a & b & <- & Eb & H) (b' & d & Ib' & Id & Ec & L & Ej & <-).
    pose proof H as (Ia & Ib & g1 & g2 & t1 & t2 & G1 & G2 & L1 & L2 & Lt).
    assert (b' = b) by (apply (same_aid _ _ Wfa); auto; congruence). subst b'.
    exists a, d. split; auto. split; auto. split; auto. split; auto. exists g1, g2, t1, t2. rewrite <- Ec. repeat split; auto; try apply G1; try apply G2; lia.
  - intros a H.
    assert (G : forall x y, clos_trans nat (fun a b => cfn a b \/ hbn p N T a b) x y -> ~ ~ clos_trans nat (R_ p N T wo) x y).
    { intros x y H9. induction H9 as [x y [C|B]|x y z _ I1 _ I2]; intros K.
      - apply (cfl_spec p N T wo R Fin) in C. destruct C as (u & v & tu & tv & C & <- & <-).
        pose proof C as (Iu & Iv & _). destruct (hbb p N T u v) eqn:Q.
        + apply K, t_step. right. exists u, v. split; auto. split; auto. apply (hbb_spec p N T u v Iu Iv). exact Q.
        + assert (Nb : ~ (between p N T u /\ between p N T v)).
          { intros [B1 B2]. apply K. apply t_step. exact (cf_com_between p N T wo W CF Bd Ad u v tu tv C B2). }
          pose proof (M_full u v tu tv C Nb) as H1.
          apply (hbb_spec p N T u v Iu Iv) in H1. congruence.
      - apply K, t_step. right. exact B.
      - apply I1. intros A1. apply I2. intros A2. apply K. exact (t_trans _ _ _ _ _ A1 A2). }
    exact (G a a H (R_acyclic p N T wo W CF Bd Ad a)).
Qed.

(* the nodes of the whole execution, each at the time of its first part *)
Definition guards_of (c : nat) : list (nat * node) :=
  flat_map (fun e => match gtm p N T c (eslot e) with Some t => [(t, NG c (eslot e))] | None => [] end) (fin p N T c).
Definition nodes_ : list (nat * node) := map (fun a => (aid a, NA a)) A ++ flat_map guards_of (seq 0 (length p)).
Lemma in_nodes : forall i n, In (i, n) nodes_ ->
  (exists a, n = NA a /\ In a A /\ aid a = i) \/
  (exists c g, n = NG c (eslot g) /\ c < length p /\ gd p N T c g i).
Proof.
  intros i n H. unfold nodes_ in H. apply in_app_iff in H. destruct H as [H|H].
  - apply in_map_iff in H. destruct H as (a & E & I). injection E as <- <-. left. eauto.
  - apply in_flat_map in H. destruct H as (c & Ic & H). apply in_flat_map in H. destruct H as (g & Ig & H).
    apply in_seq in Ic. right. destruct (gtm p N T c (eslot g)) as [t|] eqn:E; [|destruct H].
    destruct H as [H|[]]. injection H as <- <-. exists c, g. split; [reflexivity|]. split; [lia|]. split; auto.
Qed.
Lemma node_ok : forall i n, In (i, n) nodes_ -> okn p N T n.
Proof.
  intros i n H. destruct (in_nodes i n H) as [(a & -> & Ia & _)|(c & g & -> & Lc & Gd)]; [exact Ia|].
  pose proof (gd_isw p N T c g i Gd) as Iw.
  destruct (ev_ins p N T W c g (proj1 Gd)) as (Ei & Xe & Lk). cbn [okn]. unfold sync.
  rewrite Ei in Xe. split; [exact Lk|]. split; [split; [exact Xe|right; exact Iw]|exact Iw].
Qed.
(* one time, one node *)
Lemma node_unique : forall i n m, In (i, n) nodes_ -> In (i, m) nodes_ -> n = m.
Proof.
  intros i n m Hn Hm.
  assert (H : forall a, In a A -> aid a = i -> forall c g, gd p N T c g i -> False).
  { intros a Ia Ea c g Gd. destruct (gd_part p N T W Fin c g i Gd) as (q & Hq & _ & Cq).
    destruct (acc_slot a Ia) as (e & Ie & _ & _ & _ & _ & Ac & Pe & _). rewrite Ea in Pe.
    assert (Ca : actx a = c).
    { destruct (acc_of p N T a Ia) as (e2 & A2 & M2).
      destruct (first_of p N T R (actx a) e2 a A2 M2) as (q2 & H2 & P2 & _). rewrite Ea, Hq in H2. injection H2 as <-. congruence. }
    rewrite Ca in Ie. exact (gd_not_acc p N T W R Fin c g i e Gd Ie Ac Pe). }
  destruct (in_nodes i n Hn) as [(a & -> & Ia & Ea)|(c & g & -> & Lc & Gd)];
    destruct (in_nodes i m Hm) as [(b & -> & Ib & Eb)|(d & h & -> & Ld & Hd)].
  - f_equal. apply (same_aid _ _ Wfa); auto. congruence.
  - destruct (H a Ia Ea d h Hd).
  - destruct (H b Ib Eb c g Gd).
  - destruct (gd_part p N T W Fin c g i Gd) as (q & Hq & _ & Cq). destruct (gd_part p N T W Fin d h i Hd) as (q' & Hq' & _ & Cq').
    assert (E9 : c = d) by (rewrite Hq in Hq'; injection Hq' as Eq9; congruence). rewrite <- E9 in Hd. rewrite <- E9.
    f_equal. f_equal. exact (gd_time p N T W R Fin c g h i Gd Hd).
Qed.

Definition po_node (n m : node) : Prop := nc n = nc m /\ nk n < nk m.
Definition pol : list (nat * nat) :=
  flat_map (fun u => flat_map (fun v => if Nat.eqb (nc (snd u)) (nc (snd v)) && Nat.ltb (nk (snd u)) (nk (snd v))
                                        then [(fst u, fst v)] else []) nodes_) nodes_.
Lemma pol_spec : forall i j, In (i, j) pol <-> exists n m, In (i, n) nodes_ /\ In (j, m) nodes_ /\ po_node n m.
Proof.
  intros i j. unfold pol, po_node. split.
  - intros H. apply in_flat_map in H. destruct H as ((i0, n) & In1 & H). apply in_flat_map in H.
    destruct H as ((j0, m) & In2 & H). cbn [fst snd] in H.
    destruct (Nat.eqb_spec (nc n) (nc m)); cbn [andb] in H; [|destruct H].
    destruct (Nat.ltb_spec (nk n) (nk m)); [|destruct H]. destruct H as [H|[]]. injection H as <- <-. exists n, m. auto.
  - intros (n & m & H1 & H2 & E & L). apply in_flat_map. exists (i, n). split; auto. apply in_flat_map.
    exists (j, m). split; auto. cbn [fst snd]. destruct (Nat.eqb_spec (nc n) (nc m)); [|contradiction].
    destruct (Nat.ltb_spec (nk n) (nk m)); [|lia]. left. reflexivity.
Qed.
Lemma acc_node : forall a, In a A -> In (aid a, NA a) nodes_.
Proof. intros a Ia. unfold nodes_. apply in_or_app. left. apply in_map_iff. exists a. auto. Qed.
Lemma pon_po : forall a b, In a A -> In b A -> (pon (aid a) (aid b) <-> po_node (NA a) (NA b)).
Proof.
  intros a b Ia Ib. split.
  - intros (a' & b' & Ia' & Ib' & E & L & E1 & E2).
    assert (a' = a) by (apply (same_aid _ _ Wfa); auto). assert (b' = b) by (apply (same_aid _ _ Wfa); auto). subst. split; auto.
  - intros [E L]. exists a, b. auto 10.
Qed.

(* paths through guards come down to paths between accesses *)
Definition E_ := cfl p N T wo ++ pol.
Let step a b := cfn a b \/ pon a b.
Definition reachn (n m : node) : Prop :=
  po_node n m \/ exists a b, In a A /\ In b A /\ (n = NA a \/ po_node n (NA a)) /\
     clos_trans nat step (aid a) (aid b) /\ (m = NA b \/ po_node (NA b) m).
Lemma po_tr : forall a b d, po_node a b -> po_node b d -> po_node a d.
Proof. intros a b d [E1 L1] [E2 L2]. split; [congruence|lia]. Qed.
Lemma reach_tr : forall n m k, reachn n m -> reachn m k -> reachn n k.
Proof.
  intros n m k [P1|(a & b & Ia & Ib & Na & C1 & Mb)] [P2|(c & d & Ic & Id & Mc & C2 & Kd)].
  - left. exact (po_tr _ _ _ P1 P2).
  - right. exists c, d. split; auto. split; auto. split; [|auto]. right.
    destruct Mc as [->|Mc]; [exact P1|exact (po_tr _ _ _ P1 Mc)].
  - right. exists a, b. split; auto. split; auto. split; auto. split; auto. right.
    destruct Mb as [->|Mb]; [exact P2|exact (po_tr _ _ _ Mb P2)].
  - right. exists a, d. split; auto. split; auto. split; auto. split; [|auto].
    assert (J : b = c \/ po_node (NA b) (NA c)).
    { destruct Mb as [->|Mb], Mc as [Mc|Mc].
      - injection Mc. auto.
      - auto.
      - subst m. auto.
      - right. exact (po_tr _ _ _ Mb Mc). }
    destruct J as [<-|J]; [exact (t_trans _ _ _ _ _ C1 C2)|].
    refine (t_trans _ _ _ _ _ C1 (t_trans _ _ _ _ _ (t_step _ _ _ _ _) C2)). right. apply pon_po; auto.
Qed.
Lemma reach_of : forall i j, clos_trans nat (erel E_) i j ->
  forall n m, In (i, n) nodes_ -> In (j, m) nodes_ -> reachn n m.
Proof.
  assert (Ex : forall i j, clos_trans nat (erel E_) i j -> exists n, In (i, n) nodes_).
  { intros i j H. induction H as [i j H|]; auto. unfold erel, E_ in H. apply in_app_iff in H. destruct H as [H|H].
    - apply (cfl_spec p N T wo R Fin) in H. destruct H as (u & v & tu & tv & (Iu & _) & <- & _). exists (NA u). apply acc_node. exact Iu.
    - apply pol_spec in H. destruct H as (n & m & H & _). eauto. }
  intros i j H. induction H as [i j H|i k j H1 I1 H2 I2]; intros n m Hn Hm.
  - unfold erel, E_ in H. apply in_app_iff in H. destruct H as [H|H].
    + pose proof H as H0. apply (cfl_spec p N T wo R Fin) in H. destruct H as (u & v & tu & tv & (Iu & Iv & _) & Eu & Ev).
      assert (n = NA u) by (apply (node_unique i); auto; rewrite <- Eu; apply acc_node; exact Iu).
      assert (m = NA v) by (apply (node_unique j); auto; rewrite <- Ev; apply acc_node; exact Iv).
      right. exists u, v. split; auto. split; auto. split; auto. split; [|auto]. apply t_step. left. rewrite Eu, Ev. exact H0.
    + apply pol_spec in H. destruct H as (n' & m' & Hn' & Hm' & P).
      rewrite (node_unique i n n' Hn Hn'), (node_unique j m m' Hm Hm'). left. exact P.
  - destruct (Ex k j H2) as (mid & Hk). exact (reach_tr _ _ _ (I1 n mid Hn Hk) (I2 mid m Hk Hm)).
Qed.
Lemma E_acyclic : acyclic E_.
Proof.
  intros i H.
  assert (Ni : exists n, In (i, n) nodes_).
  { assert (G : forall x y, clos_trans nat (erel E_) x y -> exists n, In (x, n) nodes_).
    { intros x y H9. induction H9 as [x y H9|]; auto. unfold erel, E_ in H9. apply in_app_iff in H9. destruct H9 as [H9|H9].
      - apply (cfl_spec p N T wo R Fin) in H9. destruct H9 as (u & v & tu & tv & (Iu & _) & <- & _). exists (NA u). apply acc_node. exact Iu.
      - apply pol_spec in H9. destruct H9 as (n & m & H9 & _). eauto. }
    exact (G i i H). }
  destruct Ni as (n & Hn).
  destruct (reach_of i i H n n Hn Hn) as [[_ L]|(a & b & Ia & Ib & Na & C & Mb)]; [lia|].
  apply (C_acyclic (aid a)). change (clos_trans nat step (aid a) (aid a)).
  assert (J : b = a \/ po_node (NA b) (NA a)).
  { destruct Mb as [->|Mb], Na as [Na|Na].
    - injection Na. auto.
    - auto.
    - subst n. auto.
    - right. exact (po_tr _ _ _ Mb Na). }
  destruct J as [->|J]; [exact C|]. apply (t_trans _ _ _ _ _ C). apply t_step. right. apply pon_po; auto.
Qed.

Definition key (n : node) : nat * nat := (nc n, nk n).
Lemma node_facts : forall i n, In (i, n) nodes_ -> match n with
   | NA a => In a A /\ aid a = i
   | NG c k => exists g, gd p N T c g i /\ eslot g = k /\ c < length p end.
Proof.
  intros i n H. destruct (in_nodes i n H) as [(a & -> & Ia & E)|(c & g & -> & Lc & Gd)]; [auto|]. exists g. auto.
Qed.
Lemma key_inj : forall i j n m, In (i, n) nodes_ -> In (j, m) nodes_ -> key n = key m -> i = j.
Proof.
  intros i j n m Hn Hm K. unfold key in K. injection K as Kc Kk. apply node_facts in Hn, Hm.
  assert (Mix : forall a k g c t, In a A -> actx a = c -> aslot a = k -> gd p N T c g t -> eslot g = k -> False).
  { intros a k g c t Ia Ec Ek Gd Es. destruct (acc_slot a Ia) as (e & Ie & Se & _ & _ & _ & Ac & _ & _). rewrite Ec in Ie.
    assert (e = g) by (apply (outs_one p c T N); [exact Ie|exact (proj1 Gd)|congruence]). subst e.
    rewrite (gd_noacc p N T W Fin c g t Gd) in Ac. discriminate. }
  destruct n as [a|c k], m as [b|d l]; cbn [nc nk] in Kc, Kk.
  - destruct Hn as [Ia <-], Hm as [Ib <-]. f_equal. apply acc_at; auto.
  - destruct Hn as [Ia _], Hm as (g & Gd & Es & _). destruct (Mix a l g d j Ia Kc Kk Gd Es).
  - destruct Hm as [Ib _], Hn as (g & Gd & Es & _). destruct (Mix b k g c i Ib (eq_sym Kc) (eq_sym Kk) Gd Es).
  - destruct Hn as (g & [Ig Sg] & Es & _), Hm as (h & [Ih Sh] & Es' & _). subst c. congruence.
Qed.
Lemma sync_node : forall c j, j < N -> sync p N T c j -> exists i m, In (i, m) nodes_ /\ nc m = c /\ nk m = j.
Proof.
  intros c j Lj [X [Ac|G]].
  - destruct (node_at p N T W Fin c j Lj X Ac) as (a & Ia & Ca & Sa). exists (aid a), (NA a). split; auto. apply acc_node. exact Ia.
  - assert (Lc : c < length p).
    { destruct (lt_dec c (length p)); auto. destruct (isw_fn _ _ _ _ G) as [G'|G']; unfold ins, code in G'; rewrite nth_overflow in G' by lia; discriminate. }
    destruct (guard_eval p N T W Fin c j Lj G) as (g & t & Gd & Eg).
    exists t, (NG c (eslot g)). split; [|split; [reflexivity|exact Eg]].
    unfold nodes_. apply in_or_app. right. apply in_flat_map. exists c. split; [apply in_seq; lia|].
    apply in_flat_map. exists g. split; [exact (proj1 Gd)|]. rewrite (proj2 Gd). left. reflexivity.
Qed.

Lemma finishing : forall (L : list node) n sl s m pos, reach p sl s -> is_state p N T m pos s -> (forall c, pos c <= N) ->
  (forall c j, pos c <= j < N -> ~ sync p N T c j) ->
  exists sl' s' pos', reach p sl' s' /\ is_state p N T m pos' s' /\ (forall c, c < n -> pos' c = N) /\ (forall c, pos' c <= N) /\
    (forall c j, pos' c <= j < N -> ~ sync p N T c j).
Proof.
  intros L n. induction n as [|n IH]; intros sl s m pos Rs St_ Le H.
  - exists sl, s, pos. split; [exact Rs|]. split; [exact St_|]. split; [intros c Lc; lia|]. auto.
  - destruct (IH sl s m pos Rs St_ Le H) as (l1 & s1 & pos1 & Rs1 & St1 & D1 & Le1 & H1).
    destruct (pass_to' p N T W (N - pos1 n) n l1 s1 m pos1 Rs1 St1) as (ext & s2 & pos2 & Rs2 & St2 & P2 & O2 & _).
    + specialize (Le1 n). lia.
    + intros j Lj. apply H1. specialize (Le1 n). lia.
    + assert (P2' : pos2 n = N) by (specialize (Le1 n); lia).
      exists (l1 ++ ext), s2, pos2. split; [exact Rs2|]. split; [exact St2|]. split; [|split].
      * intros c Lc. destruct (Nat.eq_dec c n) as [->|Ne]; [exact P2'|]. rewrite O2 by exact Ne. apply D1. lia.
      * intros c. destruct (Nat.eq_dec c n) as [->|Ne]; [lia|]. rewrite O2 by exact Ne. apply Le1.
      * intros c j Lj. destruct (Nat.eq_dec c n) as [->|Ne]; [lia|]. apply H1. rewrite <- O2 by exact Ne. exact Lj.
Qed.

Theorem sc : as_interleaving p N T wo.
Proof.
  set (ns := nodup Nat.eq_dec (map fst nodes_)).
  destruct (topo E_ E_acyclic (length ns) ns (le_n _) (NoDup_nodup _ _)) as (o & Ndo & In_o & Ord_).
  set (g := fun i => match find (fun q : nat * node => Nat.eqb (fst q) i) nodes_ with Some q => snd q | None => NG 0 0 end).
  assert (Gn : forall i, In i o -> In (i, g i) nodes_).
  { intros i Ii. apply In_o in Ii. unfold ns in Ii. apply nodup_In in Ii. apply in_map_iff in Ii.
    destruct Ii as ((i0, n) & E & I). cbn in E. subst i0. unfold g.
    destruct (find _ nodes_) as [[i1 n1]|] eqn:F.
    - apply find_some in F. destruct F as [I1 E1]. cbn in E1. apply Nat.eqb_eq in E1. subst. exact I1.
    - pose proof (find_none _ _ F _ I) as Q. cbn in Q. rewrite Nat.eqb_refl in Q. discriminate. }
  assert (Gi : forall i n, In (i, n) nodes_ -> In i o /\ g i = n).
  { intros i n I. assert (Io : In i o).
    { apply In_o. unfold ns. apply nodup_In. apply in_map_iff. exists (i, n). auto. }
    split; auto. apply (node_unique i); auto. }
  set (L := map g o).
  assert (InL : forall n, In n L -> exists i, In i o /\ n = g i /\ In (i, n) nodes_).
  { intros n H. apply in_map_iff in H. destruct H as (i & <- & I). eauto. }
  (* what comes before in the edges comes before in L *)
  assert (Bef : forall h n t m i j, L = h ++ n :: t -> In (j, m) nodes_ -> In (i, n) nodes_ -> In (j, i) E_ -> In m h).
  { intros h n t m i j E Hm Hn He. unfold L in E. apply map_eq_app in E. destruct E as (o1 & o2 & Eo & E1 & E2).
    destruct o2 as [|i' o2]; [discriminate|]. cbn in E2. injection E2 as E2 E3.
    destruct (Gi i n Hn) as [Io _].
    assert (i' = i).
    { apply (key_inj i' i (g i') n); [apply Gn; rewrite Eo; apply in_or_app; right; left; reflexivity|exact Hn|congruence]. }
    subst i'. destruct (Gi j m Hm) as [Jo Gj].
    destruct (Ord_ j i He) as (l1 & l2 & l3 & Eb).
    { apply In_o. exact Jo. } { apply In_o. exact Io. }
    assert (In j o1).
    { rewrite Eo in Eb, Ndo. clear - Eb Ndo. revert l1 Eb Ndo. induction o1 as [|x o1 IH]; intros l1 Eb Nd9.
      - exfalso. cbn in Eb, Nd9. apply NoDup_cons_iff in Nd9. destruct Nd9 as [Ni _].
        destruct l1 as [|y l1]; cbn in Eb; injection Eb as Ex Et.
        + destruct Ni. rewrite Et, Ex. apply in_or_app. right. left. reflexivity.
        + destruct Ni. rewrite Et. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
      - cbn [app] in Eb, Nd9. apply NoDup_cons_iff in Nd9. destruct Nd9 as [_ Nd9]. destruct l1 as [|y l1]; cbn in Eb; injection Eb as Ex Et.
        + left. exact Ex.
        + right. exact (IH l1 Et Nd9). }
    rewrite <- E1. rewrite <- Gj. apply in_map. exact H. }
  assert (Nd : NoDup (map (fun n => (nc n, nk n)) L)).
  { unfold L. rewrite map_map.
    assert (G : forall l, NoDup l -> incl l o -> NoDup (map (fun x => (nc (g x), nk (g x))) l)).
    { induction l as [|x l IH]; intros N9 I9; [constructor|]. apply NoDup_cons_iff in N9. destruct N9 as [Nx N9].
      cbn [map]. constructor; [|apply IH; auto; intros y Hy; apply I9; right; exact Hy].
      intros H. apply in_map_iff in H. destruct H as (y & Ey & Iy). apply Nx.
      replace x with y; auto. apply (key_inj y x (g y) (g x)); [apply Gn, I9; right; exact Iy|apply Gn, I9; left; reflexivity|exact Ey]. }
    apply G; auto. apply incl_refl. }
  assert (Ok : forall n, In n L -> okn p N T n).
  { intros n H. destruct (InL n H) as (i & _ & _ & Hn). exact (node_ok i n Hn). }
  assert (Po : forall h n t, L = h ++ n :: t -> forall j, j < nk n -> sync p N T (nc n) j ->
                 exists m, In m h /\ nc m = nc n /\ nk m = j).
  { intros h n t E j Lj Sj.
    assert (In_ : In n L) by (rewrite E; apply in_or_app; right; left; reflexivity).
    destruct (InL n In_) as (i & _ & _ & Hn). destruct (node_sync p N T W n (Ok n In_)) as [Ln _].
    destruct (sync_node (nc n) j ltac:(lia) Sj) as (i2 & m & Hm & Cm & Km).
    exists m. split; [|auto]. apply (Bef h n t m i i2 E Hm Hn). unfold E_. apply in_or_app. right.
    apply pol_spec. exists m, n. split; auto. split; auto. split; [exact Cm|lia]. }
  set (La := accof L).
  assert (InLa : forall a, In a La <-> In (NA a) L).
  { intros a. unfold La, accof. rewrite in_flat_map. split.
    - intros (n & In_ & H). destruct n as [b|]; [|destruct H]. destruct H as [->|[]]. exact In_.
    - intros H. exists (NA a). split; auto. left. reflexivity. }
  assert (AllA : forall a, In a A -> In a La).
  { intros a Ia. apply InLa. destruct (Gi (aid a) (NA a) (acc_node a Ia)) as [Io Ga]. rewrite <- Ga. apply in_map. exact Io. }
  assert (SubA : forall a, In a La -> In a A).
  { intros a H. apply InLa in H. destruct (InL _ H) as (i & _ & _ & Hn). apply node_facts in Hn. tauto. }
  (* the list of accesses has no access twice and respects the conflict order *)
  assert (Split : forall h a t, La = h ++ a :: t -> exists hn tn, L = hn ++ NA a :: tn /\ accof hn = h).
  { intros h a t E. unfold La in E. revert h E. generalize L as l. induction l as [|n l IH]; intros h E.
    - destruct h; discriminate.
    - destruct n as [b|c k]; cbn [accof flat_map app] in E; fold (accof l) in E.
      + destruct h as [|y h]; cbn in E; injection E as E1 E2.
        * subst b. exists [], l. auto.
        * destruct (IH h E2) as (hn & tn & -> & Ha). exists (NA b :: hn), tn. split; [reflexivity|].
          cbn [accof flat_map app]. fold (accof hn). congruence.
      + destruct (IH h E) as (hn & tn & -> & Ha). exists (NG c k :: hn), tn. split; [reflexivity|exact Ha]. }
  assert (NdLa : NoDup La).
  { unfold La. clear - Nd. induction L as [|n l IH]; [constructor|]. cbn [map] in Nd. apply NoDup_cons_iff in Nd.
    destruct Nd as [Nx Nd]. destruct n as [a|c k]; cbn [accof flat_map app]; fold (accof l); [|exact (IH Nd)].
    constructor; [|exact (IH Nd)]. intros H. apply Nx. apply in_map_iff. exists (NA a). split; [reflexivity|].
    unfold accof in H. apply in_flat_map in H. destruct H as (m & Im & H). destruct m; [|destruct H].
    destruct H as [->|[]]. exact Im. }
  assert (Lift : forall u v, In u A -> In v A ->
                 (forall h tn hn, L = hn ++ NA v :: tn -> accof hn = h -> In (NA u) hn) -> before La u v).
  { intros u v Au Av H. pose proof (AllA v Av) as Iv. apply in_split in Iv. destruct Iv as (h & t & E).
    destruct (Split h v t E) as (hn & tn & E2 & Ha). specialize (H h tn hn E2 Ha).
    assert (Ih : In u h).
    { rewrite <- Ha. unfold accof. apply in_flat_map. exists (NA u). split; auto. left. reflexivity. }
    apply in_split in Ih. destruct Ih as (h1 & h2 & ->). exists h1, h2, t. rewrite E, <- app_assoc. reflexivity. }
  assert (Resp : forall u v tu tv, cf p N T wo u v tu tv -> before La u v).
  { intros u v tu tv C. pose proof C as (Au & Av & _). apply Lift; auto. intros h tn hn E2 _.
    apply (Bef hn (NA v) tn (NA u) (aid v) (aid u) E2); [apply acc_node; exact Au|apply acc_node; exact Av|].
    unfold E_. apply in_or_app. left. apply (cfl_spec p N T wo R Fin). eauto 10. }
  assert (PoL : forall a b, In a La -> In b La -> actx a = actx b -> aslot a < aslot b -> before La a b).
  { intros a b Ia Ib Ec Ls. pose proof (SubA a Ia) as Aa. pose proof (SubA b Ib) as Ab. apply Lift; auto.
    intros h tn hn E2 _.
    apply (Bef hn (NA b) tn (NA a) (aid b) (aid a) E2); [apply acc_node; exact Aa|apply acc_node; exact Ab|].
    unfold E_. apply in_or_app. right. apply pol_spec. exists (NA a), (NA b).
    split; [apply acc_node; exact Aa|]. split; [apply acc_node; exact Ab|]. split; auto. }
  assert (Mem : forall a, In a La <-> In a A) by (intros a; split; auto).
  destruct (order_reads p N T wo W CF Bd Ad La NdLa Mem Resp PoL) as (Rdh & Last).
  assert (Rd : forall h a t x, L = h ++ NA a :: t -> reads a x -> M T (accof h) x = osym T (areads a) x).
  { intros h a t x E Rx.
    assert (Ea : La = accof h ++ a :: accof t).
    { unfold La. rewrite E. unfold accof. rewrite flat_map_app. reflexivity. }
    exact (Rdh (accof h) a (accof t) x Ea Rx). }
  destruct (replay p N T W CF R Fin L Nd Ok Po Rd) as (sl & s & Rs & St_ & _).
  assert (Le : forall c, nxtn c L <= N).
  { intros c. destruct (nxtn_last c L) as [H|(k1 & z & k2 & El & Cz & Nz & _)]; [lia|]. rewrite Nz.
    assert (Iz : In z L) by (rewrite El; apply in_or_app; right; left; reflexivity).
    destruct (node_sync p N T W z (Ok z Iz)). lia. }
  assert (No : forall c j, nxtn c L <= j < N -> ~ sync p N T c j).
  { intros c j Lj Sj. destruct (sync_node c j ltac:(lia) Sj) as (i & m & Hm & Cm & Km).
    assert (Im : In m L). { destruct (Gi i m Hm) as [Io G9]. rewrite <- G9. apply in_map. exact Io. }
    pose proof (below_nxtn p N T W L Nd Ok Po L [] m (eq_sym (app_nil_r _)) Im) as B. rewrite Cm in B. lia. }
  destruct (finishing L (length p) sl s _ _ Rs St_ Le No) as (l' & s' & pos' & Rs' & (Sm & Sp & Sr) & Done & _).
  exists l', s'. split; [exact Rs'|]. split; [|split].
  - intros c Lc. rewrite Sp. apply Done. exact Lc.
  - intros c j Lc Lj. rewrite Sr, (Done c Lc). destruct (Nat.ltb_spec j N); [|lia]. reflexivity.
  - intros x. rewrite Sm. apply Last.
Qed.
End Final.

(* II_race_free_sc at this choice of initial values, from the pieces *)
Theorem race_free_sc_from_pieces : forall p N, wf p -> cellful p -> bounded p N -> race_free p N init ->
  forall t wo, admissible p N t wo -> as_interleaving p N t wo.
Proof. intros p N W CF Bd RF t wo Ad. exact (sc p N t wo W CF Bd Ad RF). Qed.
End Pieces.
End WithInit.
