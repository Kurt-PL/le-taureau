(* For H_run: loads under a load assumption ("counted"), and a context's own writes.

   A counted load j is given, at each cell y has, what y gives, y the latest evaluation before j that
   is tied to it.  A guard() is tied to everything, so no guard() of the context lies between y and j;
   hence every write another context performs to such a cell after y is unordered with j, and j does
   not stand between guards. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended RunsRace LoadReadOrRace.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.


(* ---------- after y ---------- *)
(* The interleaving so far is l1 ++ ey :: l2, ey the event of y; since then the context of j has
   neither accessed x nor executed a guard().  It then performs a load e of x that no guard()
   follows.  Either x still holds what it held after ey, or a completion has a race. *)
Theorem after_y : forall p N, forall l1 ey l2 sy s1 x c e s2 xs f,
  reach p (l1 ++ [ey]) sy -> steps p sy l2 s1 ->
  (forall e0, In e0 l2 -> sx e0 = c -> sg e0 = false /\ forall ys w, sacc e0 = Some (ys, w) -> ~ In x ys) ->
  sstep p s1 e s2 -> sx e = c -> sg e = false -> sacc e = Some (xs, f) -> In x xs ->
  (forall c0, sp s2 c0 <= N) ->
  (forall ext g, steps p s2 ext g -> ~ between_walls p (sx e) (sr g (sx e)) (sk e)) ->
  sm s1 x = sm sy x \/ exists l g, complete_run p N init l g /\ race p l g.
Proof.
  intros p N l1 ey l2 sy s1 x c e s2 xs f Ry S2 Own S9 Xe Ge Ae Ix Le Nb.
  destruct (last_split (wev x) l2) as [None_|(m1 & ew & m2 & El & We & _)].
  { left. exact (steps_keep p sy l2 s1 x S2 None_). }
  right. destruct (complete_all p N s2 Le) as (fin_ & g & Sf & Done).
  set (l := ((l1 ++ [ey]) ++ l2) ++ [e] ++ fin_).
  assert (Cr : complete_run p N init l g).
  { split; [|exact Done]. unfold l. rewrite app_assoc. apply (reach_steps p _ s2); [|exact Sf].
    exact (sriS p init _ _ _ _ (reach_steps p _ _ _ _ Ry S2) S9). }
  set (i := length (l1 ++ ey :: m1)). set (j := length ((l1 ++ [ey]) ++ l2)).
  assert (Hi : nth_error l i = Some ew).
  { unfold l, i. rewrite El. replace (((l1 ++ [ey]) ++ m1 ++ ew :: m2) ++ [e] ++ fin_)
      with ((l1 ++ ey :: m1) ++ ew :: (m2 ++ [e] ++ fin_)) by (repeat (rewrite <- ?app_assoc; cbn [app]); reflexivity).
    rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (Hj : nth_error l j = Some e).
  { unfold l, j. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (Lij : i < j).
  { unfold i, j. rewrite El. repeat (rewrite length_app; cbn [length]). lia. }
  assert (Iw : In ew l2) by (rewrite El; apply in_or_app; right; left; reflexivity).
  unfold wev in We. destruct (sacc ew) as [(ys, [|])|] eqn:Aw; try discriminate. apply memn_in in We.
  (* the write is another context's *)
  assert (Nc : sx ew <> c).
  { intros Q. destruct (Own ew Iw Q) as [_ H]. exact (H ys true Aw We). }
  exists l, g. split; [exact Cr|].
  assert (N2 : sx ew <> sx e) by (intros Q; apply Nc; rewrite Q; exact Xe).
  assert (N3 : ~ (between_walls p (sx ew) (sr g (sx ew)) (sk ew) /\ between_walls p (sx e) (sr g (sx e)) (sk e)))
    by (intros [_ B]; exact (Nb fin_ g Sf B)).
  (* a guard() of j's context between them would be one after ey *)
  assert (N4 : i < j -> ~ gsync l i j (sx ew) (sx e)).
  { intros _ (i' & j' & f1 & f2 & A1 & A2 & A3 & H1 & H2 & G1 & G2 & C1 & C2).
    rewrite Xe in C2. assert (j' <> j). { intros ->. rewrite Hj in H2. injection H2 as <-. congruence. }
    assert (I2 : In f2 l2); [|destruct (Own f2 I2 C2) as [Q _]; congruence].
    assert (Hk : nth_error ((l1 ++ [ey]) ++ l2) j' = Some f2).
    { unfold l in H2. rewrite nth_error_app1 in H2 by (unfold j in *; lia). exact H2. }
    rewrite nth_error_app2 in Hk.
    - exact (nth_error_In _ _ Hk).
    - unfold i in A1. rewrite !length_app in *. cbn [length] in *. lia. }
  assert (N5 : j < i -> ~ gsync l j i (sx e) (sx ew)) by (intros Q; exfalso; lia).
  exact (race_of p l g i j ew e x ys true xs f ltac:(lia) Hi Hj N2 Aw Ae We Ix eq_refl N3 N4 N5).
Qed.

(* ---------- a context's own write above its hole ---------- *)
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

(* u: the last write of x in programme order before the load m of the same context, u above the
   context's hole.  Then m observed what u wrote. *)
Theorem own_read : forall u m x su, In u A -> In m A -> actx u = actx m -> aslot u < aslot m ->
  In (x, su) (awrites u) -> real T su = true -> reads m x -> aid m < tau ->
  ~ below_hole p N T tau (actx u) (aslot u) -> aid u < tau -> su < tau ->
  (forall d sd, In d A -> actx d = actx m -> In (x, sd) (awrites d) -> real T sd = true ->
     aslot d < aslot m -> aslot d <= aslot u) ->
  val_of T x (orig T (obsat (areads m) x) x) = wval T su x.
Proof.
  intros u m x su Iu Im Ec Ls Ju Re Rm Lm Above Lu Ls2 Last.
  assert (Ix : In x (tcells A)) by exact (wf_rc _ _ Wfa m x Im Rm).
  assert (Rmi : item T wo m x (rplace T wo x (obsat (areads m) x)) (aid m) false) by (apply it_r; exact Rm).
  pose proof (it_w T wo u x su Ju Re) as Wu.
  assert (Num : u <> m) by (intros ->; lia).
  assert (Od : exists k, rplace T wo x (obsat (areads m) x) = 2 * k + 1).
  { unfold rplace, wplace. destruct (orig T _ x) as [s9|]; [|exists 0; reflexivity].
    exists (S (index s9 (filter (real T) (wo x)))). lia. }
  destruct Od as (k & Ek).
  assert (Ev : exists j, wplace T wo x su = 2 * j + 2) by (unfold wplace; eauto). destruct Ev as (j & Ej).
  (* m did not observe anything older than u's write *)
  assert (Lt : wplace T wo x su < rplace T wo x (obsat (areads m) x)).
  { destruct (le_lt_dec (rplace T wo x (obsat (areads m) x)) (wplace T wo x su)) as [Q|]; auto. exfalso.
    pose proof (cell_po p N T wo W Ad x u m _ _ _ _ _ _ Iu Im (eq_sym Ec) (not_eq_sym Num) Rmi Wu ltac:(lia) eq_refl). lia. }
  destruct (orig_spec p N T wo W Ad x Ix m Im Rm) as [_ Sp].
  unfold rplace in Lt. destruct (orig T (obsat (areads m) x) x) as [s0|] eqn:Oq; cbn [val_of].
  2:{ unfold wplace in Lt. lia. }
  destruct (obsat (areads m) x) as [w|] eqn:Ob; [|discriminate]. destruct Sp as [Iw [_ Sh]]. rewrite Oq in Sh.
  destruct (Sh) as (Is & Res & _).
  assert (Isu : In su (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  destruct (Nat.eq_dec (wplace T wo x su) (wplace T wo x s0)) as [Q|Q].
  { assert (su = s0).
    { unfold wplace in Q. apply (index_inj (filter (real T) (wo x))); [apply filter_In; auto|apply filter_In; auto|lia]. }
    subst s0. reflexivity. }
  exfalso. assert (Lp : wplace T wo x su < wplace T wo x s0) by (unfold wplace in *; lia).
  destruct (proj1 (O_in p N T wo Ad x Ix s0) Is) as (d & Id & Jd).
  assert (Nud : u <> d).
  { intros ->. apply Q. rewrite (wf_one _ _ Wfa d x su s0 Id Ju Jd). reflexivity. }
  assert (Ls0 : s0 < tau).
  { pose proof (orig_le p N T wo W Ad x Ix _ w s0 Iw Oq). pose proof (reads_obs p N T wo Ad m x w Im Ob). lia. }
  pose proof (it_w T wo d x s0 Jd Res) as Wd.
  destruct (Nat.eq_dec (actx d) (actx m)) as [Ed|Ed].
  - (* a later write of the same context, before m *)
    assert (L1 : aslot u < aslot d).
    { apply (cell_po p N T wo W Ad x d u _ _ _ _ _ _ Id Iu ltac:(congruence) Nud Wu Wd Lp eq_refl). }
    assert (Ndm : d <> m).
    { intros ->. pose proof (atomic_next p N T wo Ad x Ix m s0 Im Rm Jd) as Nx. rewrite Ob in Nx.
      destruct (next_index p N T wo Ad x Ix w s0 Iw Nx) as [_ Idx].
      destruct Sh as (_ & _ & Le & _). lia. }
    assert (L2 : aslot d < aslot m).
    { apply (cell_po p N T wo W Ad x m d _ _ _ _ _ _ Im Id Ed Ndm Wd Rmi).
      - unfold rplace. rewrite ?Ob, ?Oq. lia.
      - reflexivity. }
    pose proof (Last d s0 Id Ed Jd Res L2). lia.
  - (* another context's write: guards would order u before it *)
    assert (C : cf p N T wo u d su s0).
    { split; auto. split; auto. split; [congruence|]. exists x, (wplace T wo x su), (wplace T wo x s0), true, true. auto. }
    assert (Nbu : ~ between p N T u).
    { apply (above_not_between p N T wo W Ad tau u Iu ltac:(lia) Above). }
    pose proof (Mb u d su s0 C Ls2 Ls0 ltac:(tauto)) as H.
    apply Above. intros h Ih Lh.
    pose proof (aid_le_write p N T wo W Ad d x s0 Id Jd).
    exact (hb_comp p N T wo W Ad tau u d h H ltac:(lia) Ih ltac:(lia)).
Qed.
End Main.
End WithInit.
