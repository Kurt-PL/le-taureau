(* The slot induction.  From the replay and the others' guard-free steps, context c runs to its end
   or its next guard(), keeping the walk of the prefix in step with the run.  Two things the induction
   does not give by itself are premises: H_obs (a load observes the run's storage) and H_joint (a
   joint success the walk already holds is permitted by it), each or a complete run with a race. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Values Fenced Persistence GuardOrder RunWalk Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended RunsRace RunInvariant WalkBelowStop.
Import ListNotations.

(* what an interleaving holds lies in every set the operations do not leave *)
Lemma cval_in : forall (G : val -> Prop) xs vs x, Forall G vs -> length vs = length xs -> In x xs -> G (cval xs vs x).
Proof.
  intros G. induction xs as [|y xs IH]; intros [|v vs] x F L I; try destruct I; try discriminate.
  - subst. cbn. rewrite Nat.eqb_refl. inversion F; auto.
  - cbn. inversion F; subst. destruct (Nat.eqb x y); auto.
Qed.
Lemma reach_in : forall {Ini : Init} p (G : val -> Prop), Programmes.wf p -> (forall x, G (init x)) -> closed_in p G ->
  forall l s, reach p l s ->
  (forall x, G (sm s x)) /\ (forall c j, j < sp s c -> evaluated p c (sr s c) j -> kV G (ins p c j (sr s c)) (sr s c j)).
Proof.
  intros Ini p G W Gi Cl l s R. unfold reach in R. induction R as [|l s e s' R IH S_].
  - split; [exact Gi|]. intros c j L. cbn in L. lia.
  - destruct IH as [M Rg]. destruct (step_shape_ p s e s' S_) as (_ & Sps & Srs).
    set (c := sx e). set (k := sp s c).
    (* below and at k nothing that was read has changed *)
    assert (Keep : forall j, j <= k -> ins p c j (sr s' c) = ins p c j (sr s c) /\
              (evaluated p c (sr s' c) j <-> evaluated p c (sr s c) j)).
    { intros j Lj. destruct (W c j (sr s c) (sr s' c)) as [E1 E2].
      - intros i Li. symmetry. apply Srs. right. unfold k, c in *. lia.
      - split; [symmetry; exact E1|]. unfold evaluated. rewrite <- E1. unfold executes, icond. rewrite E2. tauto. }
    assert (Below : forall j, j < k -> evaluated p c (sr s c) j -> kV G (ins p c j (sr s c)) (sr s c j))
      by (intros j Lj; apply Rg; exact Lj).
    assert (New : (evaluated p c (sr s c) k -> kV G (ins p c k (sr s c)) (sr s' c k)) /\ (forall x, G (sm s' x))).
    { assert (C : evaluated p c (sr s c) k -> cl G (ins p c k (sr s c)) (sr s c)) by (intros Ev; exact (Cl c k (sr s c) Below Ev)).
      unfold c, k in *. clear Keep. destruct S_ as [s c0 i Hi Ia Co|s c0 md xs g Hi Co|s c0 md xs g v Hi Co|s c0 md xs g ex nw b Hi Co ok|s c0 f Hi|s c0 Hi];
        cbn [sx sm sr] in *.
      all: unfold c, k in *; cbn [sx] in *.
      - split; [|exact M]. intros [X _]. rewrite Hi in X. unfold executes in X. rewrite Ia, Co in X. discriminate.
      - split; [|exact M]. intros Ev. destruct (C Ev) as [_ Cr]. rewrite Hi in Cr |- *. unfold upd. rewrite !Nat.eqb_refl.
        exact (Cr false (map (sm s) (dd xs)) (length_map _ _) ltac:(apply Forall_forall; intros v Iv; apply in_map_iff in Iv; destruct Iv as (y & <- & _); apply M)).
      - assert (Ev : evaluated p c0 (sr s c0) (sp s c0)).
        { split; rewrite Hi; [exact Co|discriminate]. }
        destruct (C Ev) as [Wv _]. rewrite Hi in Wv. split.
        + intros _. rewrite Hi. constructor.
        + intros x. unfold mupd. destruct (existsb (Nat.eqb x) (dd xs)) eqn:Mx; [|apply M].
          apply existsb_exists in Mx. destruct Mx as (y & Iy & Q). apply Nat.eqb_eq in Q. subst y.
          apply cval_in; [exact Wv|apply projs_length|exact Iy].
      - assert (Ev : evaluated p c0 (sr s c0) (sp s c0)).
        { split; rewrite Hi; [exact Co|discriminate]. }
        destruct (C Ev) as [Wv Cr]. rewrite Hi in Wv, Cr. split.
        + intros _. rewrite Hi. unfold upd. rewrite !Nat.eqb_refl.
          exact (Cr ok (map (sm s) (dd xs)) (length_map _ _) ltac:(apply Forall_forall; intros v Iv; apply in_map_iff in Iv; destruct Iv as (y & <- & _); apply M)).
        + intros x. destruct ok; [|apply M]. unfold mupd. destruct (existsb (Nat.eqb x) (dd xs)) eqn:Mx; [|apply M].
          apply existsb_exists in Mx. destruct Mx as (y & Iy & Q). apply Nat.eqb_eq in Q. subst y.
          apply cval_in; [exact Wv|apply projs_length|exact Iy].
      - split; [|exact M]. intros _. rewrite Hi. constructor.
      - split; [|exact M]. intros [_ Q]. rewrite Hi in Q. congruence. }
    destruct New as [Nk Nm]. split; [exact Nm|]. intros d j Lj Ev. rewrite Sps in Lj. destruct (Nat.eqb_spec d (sx e)) as [E|Ne].
    + fold c in E, Lj. subst d. fold k in Lj. destruct (Keep j ltac:(lia)) as [K1 K2]. apply K2 in Ev. rewrite K1.
      destruct (Nat.eq_dec j k) as [->|Q].
      * exact (Nk Ev).
      * rewrite Srs by (right; unfold k, c in *; lia). apply Below; [lia|exact Ev].
    + assert (E9 : forall i, sr s d i = sr s' d i) by (intros i; symmetry; apply Srs; left; exact Ne).
      destruct (W d j (sr s d) (sr s' d) ltac:(intros i _; apply E9)) as [E1 E2].
      assert (Ev9 : evaluated p d (sr s d) j).
      { unfold evaluated, executes, icond in *. rewrite <- E1 in Ev. rewrite E2. exact Ev. }
      rewrite <- E1, <- E9. apply Rg; [exact Lj|exact Ev9].
Qed.

Section WithInit.
Context {Ini : Init}.

(* the walk under a reference depends on the reference below the slot only *)
Lemma walk_ext : forall p c t cnt rel rs ro rs' ro' n,
  (forall j, j < n -> rs j = rs' j /\ ro j = ro' j) ->
  walk p c t cnt rel false (nur rs ro) n = walk p c t cnt rel false (nur rs' ro') n.
Proof.
  intros p c t cnt rel rs ro rs' ro'. induction n as [|n IH]; intros H; [reflexivity|].
  unfold walk. rewrite !wrun_S_nu. change (wrun p c t cnt rel false (nur rs ro) n) with (walk p c t cnt rel false (nur rs ro) n).
  rewrite IH by (intros; apply H; lia). destruct (H n ltac:(lia)) as [A B].
  unfold walk, vstep, nur. cbn [vf vg]. rewrite A, B. reflexivity.
Qed.
Lemma takes_ext : forall p c t cnt rel rs ro rs' ro' k,
  (forall j, j <= k -> rs j = rs' j /\ ro j = ro' j) ->
  (takes p c rs ro t cnt rel false (nur rs ro) k -> takes p c rs' ro' t cnt rel false (nur rs' ro') k) /\
  (run_ok p c rs ro t cnt rel k -> run_ok p c rs' ro' t cnt rel k).
Proof.
  intros p c t cnt rel rs ro rs' ro' k H.
  assert (E : walk p c t cnt rel false (nur rs ro) k = walk p c t cnt rel false (nur rs' ro') k)
    by (apply walk_ext; intros; apply H; lia).
  destruct (H k (le_n _)) as [A B]. unfold takes, run_ok, wT. rewrite <- E.
  destruct (walk p c t cnt rel false (nur rs ro) k) as [[r u] o]. unfold nur. cbn [vf vg]. rewrite <- A, <- B. auto.
Qed.

(* the outcome the walk has at a joint slot *)
Definition jout (t : trace) (rel : list (rkey * bool)) (k : nat) (lp : option nat) (permit : bool) : bool :=
  match match lp with Some q => storeof q 0 t | None => None end with
  | Some (_, o) => o
  | None => match match lp with Some q => relfind rel (RT q) | None => None end with
            | Some b => b
            | None => match relfind rel (RS k) with Some b => b | None => permit end
            end
  end.

Section Run.
Variables (p : prog) (N c : nat) (t : trace) (cnt : list nat) (rel : list (rkey * bool)) (s1 : sst).

Definition rsO (s2 : sst) : nat -> list val := run_syms p c s2.
Definition roO (s2 : sst) : nat -> bool := fun j => vok (sr s2 c j).
Record inv (ext : list sev) (s2 : sst) : Prop := {
  iv_steps : steps p s1 ext s2;
  iv_own : forall e, In e ext -> sg e = false /\ sx e = c;
  iv_le : forall d, sp s2 d <= N;
  iv_above : forall j, sp s2 c <= j -> sr s2 c j = 0;
  iv_regs : forall j, rg_ (walk p c t cnt rel false (nur (rsO s2) (roO s2)) (sp s2 c)) j = sr s2 c j;
  iv_ok : forall k, k < sp s2 c ->
    (is_cas (ins p c k (sr s2 c)) = true -> executes (ins p c k (sr s2 c)) (sr s2 c) = true -> roO s2 k = vok (sr s2 c k)) /\
    takes p c (rsO s2) (roO s2) t cnt rel false (nur (rsO s2) (roO s2)) k /\ run_ok p c (rsO s2) (roO s2) t cnt rel k /\
    (is_cas (ins p c k (sr s2 c)) = true -> executes (ins p c k (sr s2 c)) (sr s2 c) = true ->
     relied_slot p c t rel (walk p c t cnt rel false (nur (rsO s2) (roO s2)) k) (ins p c k (sr s2 c)) k (roO s2 k));
  (* the run succeeds only where the walk holds a success *)
  iv_held : forall k, k < sp s2 c -> is_cas (ins p c k (sr s2 c)) = true -> executes (ins p c k (sr s2 c)) (sr s2 c) = true ->
    roO s2 k = true -> forall l,
    take t c (KCl (icells (ins p c k (sr s2 c))) true, opT (tyof (ins p c k (sr s2 c)))) (used_ (walk p c t cnt rel false (nur (rsO s2) (roO s2)) k)) = Some l ->
    partwill t l = true \/ jout t rel k (Some l) false = true }.

Definition raced : Prop := exists l g, complete_run p N init l g /\ race p l g.

(* at a load slot: the part the walk takes observed what storage holds now; with no part and a
   count, counting gives what storage holds *)
Definition H_obs : Prop := forall ext s2, inv ext s2 -> sp s2 c < N ->
  let k := sp s2 c in let i := ins p c k (sr s2 c) in
  executes i (sr s2 c) = true -> is_load i = true ->
  let w := walk p c t cnt rel false (nur (rsO s2) (roO s2)) k in
  let sym := map (sm s2) (icells i) in
  raced \/
  (match take t c (if is_cas i then KCl (icells i) true else KLd (icells i), opT (tyof i)) (used_ w) with
   | Some q => map (osym t (partobs t q)) (icells i) = sym
   | None => True
   end /\ (memn k cnt = true -> counted_sym (outs w) i sym = sym)).
(* a success the walk already holds: storage holds the expected value *)
Definition H_joint : Prop := forall ext s2, inv ext s2 -> sp s2 c < N ->
  forall md xs g e nw, let k := sp s2 c in ins p c k (sr s2 c) = ICas md xs g e nw -> g (sr s2 c) = true ->
  let w := walk p c t cnt rel false (nur (rsO s2) (roO s2)) k in
  jout t rel k (take t c (KCl (dd xs) true, opT md) (used_ w)) false = true ->
  raced \/ fits_exp (projs (length (dd xs)) (e (sr s2 c))) (map (sm s2) (dd xs)) = true.

(* the reliances on a joint slot are the outcome the walk has there (they agree with each other and
   with a store part that has happened) *)
Definition H_outs : Prop := forall ext s2, inv ext s2 -> sp s2 c < N ->
  forall md xs g e nw, let k := sp s2 c in ins p c k (sr s2 c) = ICas md xs g e nw -> g (sr s2 c) = true ->
  let w := walk p c t cnt rel false (nur (rsO s2) (roO s2)) k in
  forall b, relfind rel (RS k) = Some b \/
            (exists q, take t c (KCl (dd xs) true, opT md) (used_ w) = Some q /\ relfind rel (RT q) = Some b) ->
  raced \/ jout t rel k (take t c (KCl (dd xs) true, opT md) (used_ w)) false = b.

Definition stopped (s2 : sst) : Prop :=
  sp s2 c = N \/ isw p c (sr s2 c) (sp s2 c) = true.

Hypotheses (W : wf p) (Cf : cellful p) (HO : H_obs) (HJ : H_joint) (HR : H_outs) (Rs1 : exists l1, reach p l1 s1).

(* a step of c that keeps the walk in step *)
Lemma extend : forall ext s2 ev_ s3, inv ext s2 -> sp s2 c < N -> sstep p s2 ev_ s3 -> sx ev_ = c -> sg ev_ = false ->
  sp s3 c = S (sp s2 c) -> (forall d, d <> c -> sp s3 d = sp s2 d) ->
  (forall j, j <> sp s2 c -> sr s3 c j = sr s2 c j) ->
  (forall j, rg_ (walk p c t cnt rel false (nur (rsO s3) (roO s3)) (S (sp s2 c))) j = sr s3 c j) ->
  (let k := sp s2 c in
   (is_cas (ins p c k (sr s3 c)) = true -> executes (ins p c k (sr s3 c)) (sr s3 c) = true -> roO s3 k = vok (sr s3 c k)) /\
   takes p c (rsO s3) (roO s3) t cnt rel false (nur (rsO s3) (roO s3)) k /\ run_ok p c (rsO s3) (roO s3) t cnt rel k /\
   (is_cas (ins p c k (sr s3 c)) = true -> executes (ins p c k (sr s3 c)) (sr s3 c) = true ->
    relied_slot p c t rel (walk p c t cnt rel false (nur (rsO s3) (roO s3)) k) (ins p c k (sr s3 c)) k (roO s3 k))) ->
  (let k := sp s2 c in is_cas (ins p c k (sr s3 c)) = true -> executes (ins p c k (sr s3 c)) (sr s3 c) = true ->
   roO s3 k = true -> forall l,
   take t c (KCl (icells (ins p c k (sr s3 c))) true, opT (tyof (ins p c k (sr s3 c)))) (used_ (walk p c t cnt rel false (nur (rsO s3) (roO s3)) k)) = Some l ->
   partwill t l = true \/ jout t rel k (Some l) false = true) ->
  inv (ext ++ [ev_]) s3.
Proof.
  intros ext s2 ev_ s3 I Lk S_ Cx Ng Sp Spo Sr Rg At At2.
  assert (Ins : forall j, j <= sp s2 c -> ins p c j (sr s3 c) = ins p c j (sr s2 c) /\
                ieval (ins p c j (sr s2 c)) (sr s3 c) = ieval (ins p c j (sr s2 c)) (sr s2 c)).
  { intros j Lj. destruct (W c j (sr s2 c) (sr s3 c)) as [E1 E2].
    - intros i Li. symmetry. apply Sr. lia.
    - split; [symmetry; exact E1|symmetry; exact E2]. }
  assert (Old : forall j, j < sp s2 c -> rsO s3 j = rsO s2 j /\ roO s3 j = roO s2 j).
  { intros j Lj. unfold rsO, roO, run_syms. destruct (Ins j ltac:(lia)) as [E _]. rewrite E, Sr by lia. auto. }
  constructor.
  - exact (stS p s1 _ _ _ _ (iv_steps _ _ I) S_).
  - intros e He. apply in_app_iff in He. destruct He as [He|[<-|[]]]; [exact (iv_own _ _ I e He)|auto].
  - intros d. destruct (Nat.eq_dec d c) as [->|Ne]; [lia|]. rewrite Spo by exact Ne. apply (iv_le _ _ I).
  - intros j Lj. rewrite Sr by lia. apply (iv_above _ _ I). lia.
  - rewrite Sp. exact Rg.
  - intros k L. rewrite Sp in L. destruct (Nat.eq_dec k (sp s2 c)) as [->|Ne]; [exact At|].
    assert (Lk_ : k < sp s2 c) by lia. destruct (iv_ok _ _ I k Lk_) as (A & B & C & D).
    destruct (Ins k ltac:(lia)) as [E1 E2].
    destruct (takes_ext p c t cnt rel (rsO s2) (roO s2) (rsO s3) (roO s3) k) as [T1 T2].
    { intros j Lj. destruct (Old j ltac:(lia)). auto. }
    assert (Xs : executes (ins p c k (sr s3 c)) (sr s3 c) = executes (ins p c k (sr s2 c)) (sr s2 c)).
    { rewrite E1. unfold executes, icond. rewrite E2. reflexivity. }
    split; [|split; [auto|split; [auto|]]].
    + intros Ic X. rewrite (proj2 (Old k Lk_)), Sr by lia. rewrite E1 in Ic. apply A; [exact Ic|]. rewrite <- Xs. exact X.
    + intros Ic X. rewrite E1 in Ic |- *. rewrite (proj2 (Old k Lk_)).
      replace (walk p c t cnt rel false (nur (rsO s3) (roO s3)) k) with (walk p c t cnt rel false (nur (rsO s2) (roO s2)) k)
        by (apply walk_ext; intros j Lj; destruct (Old j ltac:(lia)); auto).
      apply D; [exact Ic|]. rewrite <- Xs. exact X.
  - intros k L Ic X Ro l. rewrite Sp in L. destruct (Nat.eq_dec k (sp s2 c)) as [->|Ne]; [exact (At2 Ic X Ro l)|].
    assert (Lk_ : k < sp s2 c) by lia. destruct (Ins k ltac:(lia)) as [E1 E2].
    assert (Xs : executes (ins p c k (sr s3 c)) (sr s3 c) = executes (ins p c k (sr s2 c)) (sr s2 c)).
    { rewrite E1. unfold executes, icond. rewrite E2. reflexivity. }
    rewrite Xs in X. rewrite E1 in Ic |- *. rewrite (proj2 (Old k Lk_)) in Ro.
    replace (walk p c t cnt rel false (nur (rsO s3) (roO s3)) k) with (walk p c t cnt rel false (nur (rsO s2) (roO s2)) k)
      by (apply walk_ext; intros j Lj; destruct (Old j ltac:(lia)); auto).
    exact (iv_held _ _ I k Lk_ Ic X Ro l).
Qed.

(* one slot, unless the run stops there *)
Lemma one_slot : forall ext s2, inv ext s2 -> sp s2 c < N -> ~ stopped s2 ->
  raced \/ exists ev_ s3, inv (ext ++ [ev_]) s3 /\ sp s3 c = S (sp s2 c).
Proof.
  intros ext s2 I Lk NS.
  set (k := sp s2 c) in *. set (r := sr s2 c). set (i := ins p c k r).
  set (w := walk p c t cnt rel false (nur (rsO s2) (roO s2)) k).
  assert (Rw : forall j, rg_ w j = r j) by (intros; apply (iv_regs _ _ I)).
  (* the walk has the same instruction and condition *)
  assert (Wi : ins p c k (rg_ w) = i /\ ieval i (rg_ w) = ieval i r).
  { destruct (W c k r (rg_ w)) as [E1 E2]; [intros j _; symmetry; apply Rw|]. split; [symmetry; exact E1|symmetry; exact E2]. }
  destruct Wi as [Wi We].
  (* the step, from the instruction at s2 *)
  set (spn := upd (sp s2) c (S k)).
  assert (Spn : spn c = S k /\ forall d, d <> c -> spn d = sp s2 d).
  { unfold spn, upd. rewrite Nat.eqb_refl. split; [reflexivity|]. intros d Ne. destruct (Nat.eqb_spec d c); congruence. }
  destruct Spn as [Spc Spo].
  assert (Keep : forall (a : val) j, j <> k -> upd (sr s2) c (upd (sr s2 c) k a) c j = r j).
  { intros a j Ne. unfold upd. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec j k); [contradiction|reflexivity]. }
  assert (Here : forall a : val, upd (sr s2) c (upd (sr s2 c) k a) c k = a).
  { intros a. unfold upd. rewrite !Nat.eqb_refl. reflexivity. }
  (* the walk one slot on, under the new reference: below k nothing changed *)
  assert (Next : forall s3, (forall j, j <> k -> sr s3 c j = r j) ->
            walk p c t cnt rel false (nur (rsO s3) (roO s3)) (S k)
            = vstep p c t cnt rel false (nur (rsO s3) (roO s3)) w k).
  { intros s3 Sr. unfold walk at 1. rewrite wrun_S_nu.
    change (wrun p c t cnt rel false (nur (rsO s3) (roO s3)) k) with (walk p c t cnt rel false (nur (rsO s3) (roO s3)) k).
    f_equal. unfold w. apply walk_ext. intros j Lj. unfold rsO, roO, run_syms.
    destruct (W c j r (sr s3 c)) as [E1 _]; [intros h Lh; symmetry; apply Sr; lia|].
    unfold r in E1 |- *. rewrite <- E1, Sr by lia. auto. }
  assert (Same : forall s3, (forall j, j <> k -> sr s3 c j = r j) -> ins p c k (sr s3 c) = i /\
            ieval i (sr s3 c) = ieval i r).
  { intros s3 Sr. destruct (W c k r (sr s3 c)) as [E1 E2]; [intros j Lj; symmetry; apply Sr; lia|].
    split; [symmetry; exact E1|symmetry; exact E2]. }
  assert (Zero : r k = 0) by (apply (iv_above _ _ I); unfold k; lia).
  destruct (executes i r) eqn:X.
  2:{ (* skipped *)
    assert (Ia : isacc i = true /\ icond i r = false).
    { unfold executes in X. destruct (isacc i); [auto|discriminate]. }
    destruct Ia as [Ia Ic].
    set (s3 := mkSS spn (sr s2) (sm s2)).
    assert (St_ : sstep p s2 (mkE c k None false) s3) by exact (ss_skip p s2 c i eq_refl Ia Ic).
    right. exists (mkE c k None false), s3. split; [|exact Spc].
    assert (Sr : forall j, j <> k -> sr s3 c j = r j) by reflexivity.
    assert (Xw : executes (ins p c k (rg_ w)) (rg_ w) = false).
    { rewrite Wi. unfold executes, icond. rewrite We. exact X. }
    assert (St3 : vstep p c t cnt rel false (nur (rsO s3) (roO s3)) w k = w).
    { unfold vstep. unfold rg_ in Xw. destruct w as [[r0 u0] o0]. cbn [fst] in Xw. rewrite Xw. reflexivity. }
    apply (extend ext s2 _ s3 I Lk St_); auto.
    - intros j. fold k. rewrite (Next s3 Sr), St3. apply Rw.
    - cbv zeta. fold k. destruct (Same s3 Sr) as [E1 E2].
      assert (X3 : executes (ins p c k (sr s3 c)) (sr s3 c) = false).
      { rewrite E1. unfold executes, icond. rewrite E2. exact X. }
      split; [intros _ Q; congruence|]. cut ((takes p c (rsO s3) (roO s3) t cnt rel false (nur (rsO s3) (roO s3)) k /\
        run_ok p c (rsO s3) (roO s3) t cnt rel k)). { intros [T1 T2]. split; [exact T1|split; [exact T2|intros _ Q; congruence]]. }
      unfold takes, run_ok, wT.
      assert (Ew : walk p c t cnt rel false (nur (rsO s3) (roO s3)) k = w).
      { unfold w. apply walk_ext. intros j Lj. unfold rsO, roO, run_syms. split; reflexivity. }
      rewrite Ew. unfold rg_ in Xw. destruct w as [[r0 u0] o0]. cbn [fst] in Xw. split; intros Q; congruence.
    - cbv zeta. fold k. intros _ Q _. exfalso. destruct (Same s3 Sr) as [E1 E2]. rewrite E1 in Q.
      unfold executes, icond in Q, X. rewrite E2 in Q. congruence. }
    assert (Xc : icond i r = true \/ isacc i = false).
  { unfold executes in X. destruct (isacc i); auto. }
  assert (Xw : executes (ins p c k (rg_ w)) (rg_ w) = true).
  { rewrite Wi. unfold executes, icond. rewrite We. exact X. }
  assert (Ew : forall s3, (forall j, j < k -> rsO s3 j = rsO s2 j /\ roO s3 j = roO s2 j) ->
             walk p c t cnt rel false (nur (rsO s3) (roO s3)) k = w) by (intros s3 H; apply walk_ext; exact H).
  assert (Low : forall s3, (forall j, j <> k -> sr s3 c j = r j) ->
             forall j, j < k -> rsO s3 j = rsO s2 j /\ roO s3 j = roO s2 j).
  { intros s3 Sr j Lj. unfold rsO, roO, run_syms.
    destruct (W c j r (sr s3 c)) as [E1 _]; [intros h Lh; symmetry; apply Sr; lia|].
    unfold r in E1 |- *. rewrite <- E1, Sr by lia. auto. }
  assert (Cl : cellful p) by exact Cf.
  destruct i as [md xs g|md xs g v|md xs g e nw|f|] eqn:Ei; unfold i in Ei.
  - (* a load *)
    assert (Gd : g r = true) by (destruct Xc as [Q|Q]; [exact Q|discriminate Q]).
    assert (Ne : dd xs <> []).
    { pose proof (Cf c k r) as Q. rewrite Ei in Q. exact (Q eq_refl). }
    set (sym := map (sm s2) (dd xs)).
    assert (Enc : projs (length (dd xs)) (enc sym) = sym).
    { unfold sym. rewrite <- (length_map (sm s2) (dd xs)). apply projs_enc. destruct (dd xs); [congruence|discriminate]. }
    assert (Fx : fill (length (dd xs)) (enc sym) = enc sym).
    { destruct (wfG p W) as (G & Gi & Gc & Gf).
      assert (Ci : icells (ins p c k r) = dd xs) by (rewrite Ei; reflexivity). rewrite <- Ci.
      apply (Gf c k r); [rewrite Ei; reflexivity|rewrite Ci; unfold sym; apply length_map|].
      apply Forall_forall. intros v9 Iv. apply in_map_iff in Iv.
      destruct Iv as (y & <- & _).
      destruct Rs1 as (l1 & R1).
      exact (proj1 (reach_in p G W Gi Gc _ s2 (reach_steps p _ _ _ _ R1 (iv_steps _ _ I))) y). }
    set (s3 := mkSS spn (upd (sr s2) c (upd (sr s2 c) k (enc sym))) (sm s2)).
    assert (St_ : sstep p s2 (mkE c k (Some (dd xs, false)) false) s3) by exact (ss_ld p s2 c md xs g Ei Gd).
    destruct (HO ext s2 I Lk ltac:(fold k r; rewrite Ei; exact X) ltac:(fold k r; rewrite Ei; reflexivity))
      as [Ra|[Ob Co]]; [left; exact Ra|right].
    fold k r in Ob, Co. rewrite Ei in Ob, Co. cbn [tyof is_cas icells] in Ob, Co. fold w sym in Ob, Co.
    exists (mkE c k (Some (dd xs, false)) false), s3. split; [|exact Spc].
    assert (Sr : forall j, j <> k -> sr s3 c j = r j) by (intros j H; apply Keep; exact H).
    destruct (Same s3 Sr) as [E1 E2].
    assert (Rs3 : rsO s3 k = sym).
    { unfold rsO, run_syms. rewrite E1. cbn [tyof is_cas icells]. change (sr s3 c k) with (upd (sr s2) c (upd (sr s2 c) k (enc sym)) c k).
      rewrite Here. exact Enc. }
    assert (Wk : match take t c (KLd (dd xs), opT md) (used_ w) with
                 | Some q => map (osym t (partobs t q)) (dd xs)
                 | None => let s := projs (length (dd xs)) (fill (length (dd xs)) (vf (nur (rsO s3) (roO s3)) k)) in
                           if memn k cnt then counted_sym (outs w) (ILd md xs g) s else s
                 end = sym).
    { destruct (take t c (KLd (dd xs), opT md) (used_ w)); [exact Ob|]. cbv zeta. unfold nur. cbn [vf]. rewrite Rs3, Fx, Enc.
      destruct (memn k cnt) eqn:M9; [exact (Co eq_refl)|reflexivity]. }
    apply (extend ext s2 _ s3 I Lk St_); auto.
    + intros j. fold k. rewrite (Next s3 Sr). unfold vstep. unfold rg_, used_, outs in Xw, Wi, Wk, Rw.
      destruct w as [[r0 u0] o0]. cbn [fst snd] in Xw, Wi, Wk, Rw. rewrite Xw. cbn [negb]. rewrite Wi. cbn [tyof icells].
      cbv zeta in Wk. rewrite Wk. unfold rg_. cbn [fst].
      destruct (Nat.eq_dec j k) as [->|Q].
      * change (sr s3 c k) with (upd (sr s2) c (upd (sr s2 c) k (enc sym)) c k). rewrite Here.
        unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * rewrite Sr by exact Q. unfold upd. destruct (Nat.eqb_spec j k); [contradiction|apply Rw].
    + cbv zeta. fold k. rewrite E1. split; [intros Q; discriminate Q|].
      cut ((takes p c (rsO s3) (roO s3) t cnt rel false (nur (rsO s3) (roO s3)) k /\
        run_ok p c (rsO s3) (roO s3) t cnt rel k)). { intros [T1 T2]. split; [exact T1|split; [exact T2|intros Q; discriminate Q]]. }
      unfold takes, run_ok, wT.
      rewrite (Ew s3 (Low s3 Sr)). unfold rg_, used_, outs in Xw, Wi, Wk, Co.
      destruct w as [[r0 u0] o0]. cbn [fst snd] in Xw, Wi, Wk, Co. rewrite Wi. cbn [tyof icells is_load]. split; intros _.
      * rewrite Rs3. exact Wk.
      * rewrite Rs3. split; [intros _; rewrite Fx; exact Enc|split; [intros _ Mk; exact (Co Mk)|exact Logic.I]].
    + cbv zeta. fold k. rewrite E1. intros Q; discriminate Q.
  - (* a store *)
    assert (Gd : g r = true) by (destruct Xc as [Q|Q]; [exact Q|discriminate Q]).
    set (s3 := mkSS spn (sr s2) (mupd (sm s2) (dd xs) (projs (length (dd xs)) (v r)))).
    assert (St_ : sstep p s2 (mkE c k (Some (dd xs, true)) false) s3) by exact (ss_st p s2 c md xs g v Ei Gd).
    right. exists (mkE c k (Some (dd xs, true)) false), s3. split; [|exact Spc].
    assert (Sr : forall j, j <> k -> sr s3 c j = r j) by reflexivity.
    destruct (Same s3 Sr) as [E1 E2].
    apply (extend ext s2 _ s3 I Lk St_); auto.
    + intros j. fold k. rewrite (Next s3 Sr). unfold vstep. unfold rg_ in Xw, Wi, Rw.
      destruct w as [[r0 u0] o0]. cbn [fst] in Xw, Wi, Rw. rewrite Xw. cbn [negb]. rewrite Wi. unfold rg_. cbn [fst].
      apply Rw.
    + cbv zeta. fold k. rewrite E1. split; [intros Q; discriminate Q|].
      cut ((takes p c (rsO s3) (roO s3) t cnt rel false (nur (rsO s3) (roO s3)) k /\
        run_ok p c (rsO s3) (roO s3) t cnt rel k)). { intros [T1 T2]. split; [exact T1|split; [exact T2|intros Q; discriminate Q]]. }
      unfold takes, run_ok, wT.
      rewrite (Ew s3 (Low s3 Sr)). unfold rg_ in Wi. destruct w as [[r0 u0] o0]. cbn [fst] in Wi. rewrite Wi.
      cbn [is_load]. split; intros _; [exact Logic.I|]. repeat split; intros; discriminate.
    + cbv zeta. fold k. rewrite E1. intros Q; discriminate Q.
  - (* a joint access *)
    assert (Gd : g r = true) by (destruct Xc as [Q|Q]; [exact Q|discriminate Q]).
    assert (Ne : dd xs <> []).
    { pose proof (Cf c k r) as Q. rewrite Ei in Q. exact (Q eq_refl). }
    set (sym := map (sm s2) (dd xs)).
    assert (Enc : projs (length (dd xs)) (enc sym) = sym).
    { unfold sym. rewrite <- (length_map (sm s2) (dd xs)). apply projs_enc. destruct (dd xs); [congruence|discriminate]. }
    assert (Fx : fill (length (dd xs)) (enc sym) = enc sym).
    { destruct (wfG p W) as (G & Gi & Gc & Gf).
      assert (Ci : icells (ins p c k r) = dd xs) by (rewrite Ei; reflexivity). rewrite <- Ci.
      apply (Gf c k r); [rewrite Ei; reflexivity|rewrite Ci; unfold sym; apply length_map|].
      apply Forall_forall. intros v9 Iv. apply in_map_iff in Iv.
      destruct Iv as (y & <- & _).
      destruct Rs1 as (l1 & R1).
      exact (proj1 (reach_in p G W Gi Gc _ s2 (reach_steps p _ _ _ _ R1 (iv_steps _ _ I))) y). }
    set (lp := take t c (KCl (dd xs) true, opT md) (used_ w)).
    set (b := jout t rel k lp false). set (ok := fits_exp (projs (length (dd xs)) (e r)) sym && b).
    set (s3 := mkSS spn (upd (sr s2) c (upd (sr s2 c) k (vd ok (enc sym))))
                 (if ok then mupd (sm s2) (dd xs) (projs (length (dd xs)) (nw r)) else sm s2)).
    assert (St_ : sstep p s2 (mkE c k (Some (dd xs, ok)) false) s3) by exact (ss_cas p s2 c md xs g e nw b Ei Gd).
    destruct (HO ext s2 I Lk ltac:(fold k r; rewrite Ei; exact X) ltac:(fold k r; rewrite Ei; reflexivity))
      as [Ra|[Ob Co]]; [left; exact Ra|].
    fold k r in Ob, Co. rewrite Ei in Ob, Co. cbn [tyof is_cas icells] in Ob, Co. fold w sym lp in Ob, Co.
    (* the walk's outcome is the run's, or there is a race *)
    set (eqv := fits_exp (projs (length (dd xs)) (e r)) sym).
    assert (Eqv : fits_exp (projs (length (dd xs)) (e r)) sym = eqv) by reflexivity.
    assert (J : raced \/ jout t rel k lp (ok && eqv) = ok).
    { unfold ok. rewrite Eqv.
      assert (Shape : (forall a9, jout t rel k lp a9 = a9) \/ (exists o9, forall a9, jout t rel k lp a9 = o9)).
      { unfold jout. destruct (match lp with Some q => storeof q 0 t | None => None end) as [[s9 o9]|]; [right; eauto|].
        destruct (match lp with Some q => relfind rel (RT q) | None => None end) as [b9|]; [right; eauto|].
        destruct (relfind rel (RS k)) as [b9|]; [right; eauto|left; auto]. }
      unfold b. destruct Shape as [F|(o9 & F)]; rewrite !F.
      - right. destruct eqv; reflexivity.
      - destruct o9; [|right; rewrite andb_false_r; reflexivity].
        destruct (HJ ext s2 I Lk md xs g e nw Ei Gd) as [Ra|Q].
        + fold k r. fold w lp. apply F.
        + left; exact Ra.
        + right. fold sym in Q. fold k r in Q. unfold eqv. rewrite Q. reflexivity. }
    assert (RL : raced \/ forall b0, relfind rel (RS k) = Some b0 \/ (exists q, lp = Some q /\ relfind rel (RT q) = Some b0) -> ok = b0).
    { assert (Dec : forall o : bool, (relfind rel (RS k) = Some o \/ (exists q, lp = Some q /\ relfind rel (RT q) = Some o)) ->
                raced \/ ok = o).
      { intros o Ho. destruct (HR ext s2 I Lk md xs g e nw Ei Gd o) as [Ra|Jo]; [exact Ho|left; exact Ra|].
        fold k w lp in Jo. unfold ok. fold b in Jo. rewrite Jo, Eqv. destruct o; [|right; apply andb_false_r].
        destruct (HJ ext s2 I Lk md xs g e nw Ei Gd) as [Ra|Q]; [fold k w lp; fold b; exact Jo|left; exact Ra|].
        right. fold sym k in Q. fold r in Q. unfold eqv. rewrite Q. reflexivity. }
      destruct (relfind rel (RS k)) as [b1|] eqn:R1;
        destruct (match lp with Some q => relfind rel (RT q) | None => None end) as [b2|] eqn:R2.
      - destruct lp as [q|] eqn:Elp; [|discriminate].
        destruct (Dec b1 (or_introl eq_refl)) as [Ra|A1]; [left; exact Ra|].
        destruct (Dec b2 (or_intror (ex_intro _ q (conj eq_refl R2)))) as [Ra|A2]; [left; exact Ra|right].
        intros b0 [Q|(q0 & Q0 & Q)]; [congruence|]. injection Q0 as <-. congruence.
      - destruct (Dec b1 (or_introl eq_refl)) as [Ra|A1]; [left; exact Ra|right].
        intros b0 [Q|(q0 & Q0 & Q)]; [congruence|]. subst lp. rewrite Q0 in R2. congruence.
      - destruct lp as [q|] eqn:Elp; [|discriminate].
        destruct (Dec b2 (or_intror (ex_intro _ q (conj eq_refl R2)))) as [Ra|A2]; [left; exact Ra|right].
        intros b0 [Q|(q0 & Q0 & Q)]; [congruence|]. injection Q0 as <-. congruence.
      - right. intros b0 [Q|(q0 & Q0 & Q)]; [congruence|]. subst lp. rewrite Q0 in R2. congruence. }
    destruct RL as [Ra|RL]; [left; exact Ra|].
    destruct J as [Ra|J]; [left; exact Ra|right].
    exists (mkE c k (Some (dd xs, ok)) false), s3. split; [|exact Spc].
    assert (Sr : forall j, j <> k -> sr s3 c j = r j) by (intros j H; apply Keep; exact H).
    destruct (Same s3 Sr) as [E1 E2].
    assert (Sk : sr s3 c k = vd ok (enc sym)) by exact (Here _).
    assert (Rs3 : rsO s3 k = sym).
    { unfold rsO, run_syms. rewrite E1, Sk. cbn [tyof is_cas icells]. rewrite vv_vd. exact Enc. }
    assert (Ro3 : roO s3 k = ok) by (unfold roO; rewrite Sk; apply vok_vd).
    assert (Sym3 : match lp with
                   | Some q => map (osym t (partobs t q)) (dd xs)
                   | None => let s := projs (length (dd xs)) (fill (length (dd xs)) (vf (nur (rsO s3) (roO s3)) k)) in
                             if memn k cnt then counted_sym (outs w) (ICas md xs g e nw) s else s
                   end = sym).
    { destruct lp; [exact Ob|]. cbv zeta. unfold nur. cbn [vf]. rewrite Rs3, Fx, Enc.
      destruct (memn k cnt) eqn:M9; [exact (Co eq_refl)|reflexivity]. }
    assert (Er : e (rg_ w) = e r /\ nw (rg_ w) = nw r).
    { pose proof We as Q. unfold ieval in Q. split; congruence. }
    assert (Ok3 : match match lp with Some q => storeof q 0 t | None => None end with
                  | Some (_, o) => o
                  | None => match match lp with Some q => relfind rel (RT q) | None => None end with
                            | Some b0 => b0
                            | None => match relfind rel (RS k) with
                                      | Some b0 => b0
                                      | None => vg (nur (rsO s3) (roO s3)) k && fits_exp (projs (length (dd xs)) (e (rg_ w))) sym
                                      end
                            end
                  end = ok).
    { unfold nur. cbn [vg]. rewrite Ro3, (proj1 Er). exact J. }
    apply (extend ext s2 _ s3 I Lk St_); auto.
    + intros j. fold k. rewrite (Next s3 Sr). unfold vstep. unfold rg_, used_, outs in Xw, Wi, Sym3, Ok3, Rw.
      unfold lp, used_ in Sym3, Ok3.
      destruct w as [[r0 u0] o0]. cbn [fst snd] in Xw, Wi, Sym3, Ok3, Rw. rewrite Xw. cbn [negb]. rewrite Wi. cbn [tyof icells].
      cbv zeta in Sym3. rewrite Sym3, Ok3. unfold rg_. cbn [fst].
      destruct (Nat.eq_dec j k) as [->|Q].
      * rewrite Sk. unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * rewrite Sr by exact Q. unfold upd. destruct (Nat.eqb_spec j k); [contradiction|apply Rw].
    + cbv zeta. fold k. rewrite E1. split; [intros _ _; unfold roO; reflexivity|].
      cut ((takes p c (rsO s3) (roO s3) t cnt rel false (nur (rsO s3) (roO s3)) k /\
        run_ok p c (rsO s3) (roO s3) t cnt rel k)).
      { intros [T1 T2]. split; [exact T1|split; [exact T2|]]. intros _ _ b0 Hb. rewrite (Ew s3 (Low s3 Sr)) in Hb.
        rewrite Ro3. apply RL. exact Hb. }
      unfold takes, run_ok, wT.
      rewrite (Ew s3 (Low s3 Sr)). unfold lp, rg_, used_, outs in Xw, Wi, Sym3, Ok3, Co, Er.
      destruct w as [[r0 u0] o0]. cbn [fst snd] in Xw, Wi, Sym3, Ok3, Co, Er. rewrite Wi. cbn [tyof icells is_load]. split; intros _.
      * split; [rewrite Rs3; exact Sym3|]. cbv zeta in Sym3 |- *. rewrite Sym3, Ro3. exact Ok3.
      * rewrite Rs3, Ro3. split; [intros _; rewrite Fx; exact Enc|split; [intros _ Mk; exact (Co Mk)|]].
        intros Q. rewrite (proj1 Er). unfold ok in Q. apply andb_true_iff in Q. destruct Q as [Q _]. rewrite Eqv in Q.
        exact Q.
    + cbv zeta. fold k. rewrite E1. intros _ _ Ro l Hl. right. cbn [tyof icells] in Hl. rewrite (Ew s3 (Low s3 Sr)) in Hl.
      fold lp in Hl. rewrite <- Hl. fold b. rewrite Ro3 in Ro. unfold ok in Ro. apply andb_true_iff in Ro. exact (proj2 Ro).
  - (* guard() stops the run; any other fence steps *)
    assert (Nf : isw p c (sr s2 c) (sp s2 c) = false).
    { destruct (isw p c (sr s2 c) (sp s2 c)) eqn:Iw; [|reflexivity]. exfalso. apply NS. right. exact Iw. }
    set (s3 := mkSS spn (sr s2) (sm s2)).
    assert (St_ : sstep p s2 (mkE c k None false) s3).
    { rewrite <- Nf.
      exact (ss_fn p s2 c f Ei). }
    right. exists (mkE c k None false), s3. split; [|exact Spc].
    assert (Sr : forall j, j <> k -> sr s3 c j = r j) by reflexivity.
    destruct (Same s3 Sr) as [E1 E2].
    apply (extend ext s2 _ s3 I Lk St_); auto.
    + intros j. fold k. rewrite (Next s3 Sr). unfold vstep. unfold rg_ in Xw, Wi, Rw.
      destruct w as [[r0 u0] o0]. cbn [fst] in Xw, Wi, Rw. rewrite Xw. cbn [negb]. rewrite Wi. unfold rg_. cbn [fst].
      apply Rw.
    + cbv zeta. fold k. rewrite E1. split; [intros Q; discriminate Q|].
      cut ((takes p c (rsO s3) (roO s3) t cnt rel false (nur (rsO s3) (roO s3)) k /\
        run_ok p c (rsO s3) (roO s3) t cnt rel k)). { intros [T1 T2]. split; [exact T1|split; [exact T2|intros Q; discriminate Q]]. }
      unfold takes, run_ok, wT.
      rewrite (Ew s3 (Low s3 Sr)). unfold rg_ in Wi. destruct w as [[r0 u0] o0]. cbn [fst] in Wi. rewrite Wi.
      cbn [is_load]. split; intros _; [exact Logic.I|]. repeat split; intros; discriminate.
    + cbv zeta. fold k. rewrite E1. intros Q; discriminate Q.
  - (* no instruction *)
    set (s3 := mkSS spn (sr s2) (sm s2)).
    assert (St_ : sstep p s2 (mkE c k None false) s3) by exact (ss_nop p s2 c Ei).
    right. exists (mkE c k None false), s3. split; [|exact Spc].
    assert (Sr : forall j, j <> k -> sr s3 c j = r j) by reflexivity.
    destruct (Same s3 Sr) as [E1 E2].
    apply (extend ext s2 _ s3 I Lk St_); auto.
    + intros j. fold k. rewrite (Next s3 Sr). unfold vstep. unfold rg_ in Xw, Wi, Rw.
      destruct w as [[r0 u0] o0]. cbn [fst] in Xw, Wi, Rw. rewrite Xw. cbn [negb]. rewrite Wi. unfold rg_. cbn [fst].
      apply Rw.
    + cbv zeta. fold k. rewrite E1. split; [intros Q; discriminate Q|].
      cut ((takes p c (rsO s3) (roO s3) t cnt rel false (nur (rsO s3) (roO s3)) k /\
        run_ok p c (rsO s3) (roO s3) t cnt rel k)). { intros [T1 T2]. split; [exact T1|split; [exact T2|intros Q; discriminate Q]]. }
      unfold takes, run_ok, wT.
      rewrite (Ew s3 (Low s3 Sr)). unfold rg_ in Wi. destruct w as [[r0 u0] o0]. cbn [fst] in Wi. rewrite Wi.
      cbn [is_load]. split; intros _; [exact Logic.I|]. repeat split; intros; discriminate.
    + cbv zeta. fold k. rewrite E1. intros Q; discriminate Q.
Qed.

(* to the end or the next guard() *)
Theorem run_to_stop : forall n ext s2, inv ext s2 -> N - sp s2 c <= n ->
  raced \/ exists ext3 s3, inv ext3 s3 /\ stopped s3.
Proof.
  induction n as [|n IH]; intros ext s2 I L.
  - right. exists ext, s2. split; [exact I|]. left. pose proof (iv_le _ _ I c). lia.
  - destruct (lt_dec (sp s2 c) N) as [Lk|Ge].
    2:{ right. exists ext, s2. split; [exact I|]. left. pose proof (iv_le _ _ I c). lia. }
    assert (D : stopped s2 \/ ~ stopped s2).
    { unfold stopped. destruct (isw p c (sr s2 c) (sp s2 c)) eqn:Iw; [left; right; reflexivity|].
      right. intros [Q|Q]; [lia|discriminate]. }
    destruct D as [D|D]; [right; exists ext, s2; auto|].
    destruct (one_slot ext s2 I Lk D) as [Ra|(ev_ & s3 & I3 & Sp)]; [left; exact Ra|].
    apply (IH _ _ I3). lia.
Qed.
End Run.
End WithInit.

(* a store part is added only to a load part that has one *)
Lemma run_partwill : forall {Ini : Init} p N t, run p N t -> forall s x xs vs l ok,
  nth_error t s = Some x -> pkd x = KCs xs vs l ok -> partwill t l = true.
Proof.
  intros Ini p N t R. induction R as [|t y R IH P Sa]; intros s x xs vs l ok H K; [destruct s; discriminate|].
  assert (St_ : forall j, partwill t j = true -> partwill (t ++ [y]) j = true).
  { intros j Q. unfold partwill in *. destruct (nth_error t j) as [z|] eqn:E; [|discriminate].
    rewrite nth_error_app1 by (apply nth_error_Some; congruence). rewrite E. exact Q. }
  destruct (lt_dec s (length t)) as [Ls|Ls].
  - rewrite nth_error_app1 in H by exact Ls. apply St_. exact (IH s x xs vs l ok H K).
  - rewrite nth_error_app2 in H by lia. destruct (s - length t) as [|d]; [|destruct d; discriminate].
    injection H as ->. apply St_. destruct P as (_ & _ & [[Io _]|[_ (Es & _)]]).
    + unfold inorder in Io. destruct (find _ _) as [e|]; [|discriminate]. rewrite K in Io.
      repeat (apply andb_true_iff in Io; destruct Io as [Io ?]). assumption.
    + unfold early_static in Es. apply andb_true_iff in Es. destruct Es as [Es _]. apply andb_true_iff in Es.
      destruct Es as [_ Sr]. unfold store_loaded in Sr. rewrite K in Sr. exact Sr.
Qed.

(* ---------- from the replay ---------- *)
Section Start.
Context {Ini : Init}.

(* the two premises, at every place the induction is started *)
Definition H_start (P : prog -> nat -> nat -> trace -> list nat -> list (rkey * bool) -> sst -> Prop) : Prop :=
  forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall tau, tau < length T -> Mbelow p N T wo tau -> forall L sl s, nodes_ok p N T tau L ->
  reach p sl s -> is_state p N T (M T (accof L)) (fun c => nxtn c L) s -> Forall2 (matches p N T) L (filter shown sl) ->
  (forall a, In (NA a) L <-> inP p N T tau a) ->
  (forall u v tu tv, cf p N T wo u v tu tv -> In u (accof L) -> In v (accof L) -> before (accof L) u v) ->
  forall x, nth_error T tau = Some x -> forall c, c < length p -> forall Rv s1, steps p s Rv s1 ->
  (forall e, In e Rv -> sg e = false /\ sx e <> c) -> (forall d, sp s1 d <= N) ->
  P p N c (firstn tau T) (ccnt (firstn tau T) c ++ (if Nat.eqb (pctx x) c then pcnt x else []))
    (crel (firstn tau T) c ++ (if Nat.eqb (pctx x) c then own_rel p (firstn tau T) x N else [])) s1.

Lemma others_keep : forall p c s Rv s1, steps p s Rv s1 -> (forall e, In e Rv -> sx e <> c) ->
  sp s1 c = sp s c /\ forall j, sr s1 c j = sr s c j.
Proof.
  intros p c s Rv s1 H. induction H as [s|s ext s2 e s3 H IH S_]; intros Ne; [auto|].
  destruct IH as [A B]; [intros f F; apply Ne; apply in_or_app; auto|].
  assert (Nc : sx e <> c) by (apply Ne; apply in_or_app; right; left; reflexivity).
  destruct S_; cbn [sp sr sx] in *; unfold upd in *; destruct (Nat.eqb_spec c c0); try congruence; auto.
Qed.

Theorem walk_from : H_start H_obs -> H_start H_joint -> H_start H_outs -> H_walk.
Proof.
  intros HO HJ HR p N T wo W Cf Bd Ad tau Lt Mb L sl s K Re Is Ma MemA Hcf x Hx c Lc Rv s1 S1 Own Le1.
  set (t := firstn tau T).
  set (cnt := ccnt t c ++ (if Nat.eqb (pctx x) c then pcnt x else [])).
  set (rel := crel t c ++ (if Nat.eqb (pctx x) c then own_rel p (firstn tau T) x N else [])).
  pose proof (HO p N T wo W Cf Bd Ad tau Lt Mb L sl s K Re Is Ma MemA Hcf x Hx c Lc Rv s1 S1 Own Le1) as Obs.
  pose proof (HJ p N T wo W Cf Bd Ad tau Lt Mb L sl s K Re Is Ma MemA Hcf x Hx c Lc Rv s1 S1 Own Le1) as Jnt.
  pose proof (HR p N T wo W Cf Bd Ad tau Lt Mb L sl s K Re Is Ma MemA Hcf x Hx c Lc Rv s1 S1 Own Le1) as Ous.
  fold t cnt rel in Obs, Jnt, Ous.
  pose proof (proj1 Ad) as R. pose proof (proj1 (proj2 Ad)) as Fin.
  destruct (others_keep p c s Rv s1 S1) as [Sp1 Sr1]; [intros e He; apply Own; exact He|].
  destruct Is as (_ & Ps & Rs).
  set (k0 := sp s1 c).
  assert (K0 : k0 = nxtn c L) by (unfold k0; rewrite Sp1; apply Ps).
  assert (Lk0 : k0 <= N) by apply Le1.
  assert (Reg : forall j, j < k0 -> sr s1 c j = rg_ (St p c T (S j)) j).
  { intros j Lj. rewrite Sr1, Rs, <- K0. destruct (Nat.ltb_spec j k0); [|lia].
    unfold rf. apply rg_stable. lia. }
  assert (Above : forall j, k0 <= j -> sr s1 c j = 0).
  { intros j Lj. rewrite Sr1, Rs, <- K0. destruct (Nat.ltb_spec j k0); [lia|reflexivity]. }
  assert (FT : from_T T c rel cnt).
  { unfold rel, cnt, t. destruct (Nat.eqb_spec (pctx x) c) as [E|E]; [exact (from_own p N T R tau x c Hx E)|].
    rewrite !app_nil_r. destruct (firstn_snoc T tau x Hx) as (_ & E2 & _).
    split.
    - intros j I. rewrite E2. unfold ccnt. rewrite flat_map_app. apply in_or_app. left. exact I.
    - intros k b H. unfold relfind in H. destruct (find _ _) as [[k' b']|] eqn:F; [|discriminate]. injection H as ->.
      apply find_some in F. destruct F as [I Q]. cbn [fst] in Q. left. exists k'. split; [exact Q|].
      rewrite E2. unfold crel. rewrite flat_map_app. apply in_or_app. left. exact I. }
  set (rs0 := run_syms p c s1). set (ro0 := fun j => vok (sr s1 c j)).
  (* the registers of s1 below k0, and the instructions, are the execution's *)
  assert (Ins : forall j, j < k0 -> ins p c j (sr s1 c) = ins p c j (rg_ (St p c T j))).
  { intros j Lj. destruct (W c j (rg_ (St p c T j)) (sr s1 c)) as [E1 _]; [|symmetry; exact E1].
    intros i Li. rewrite Reg by lia. rewrite (rg_stable p c T i j) by lia. reflexivity. }
  assert (Ag : forall e, In e (fin p N T c) -> eslot e < k0 ->
             (is_load (ei e) = true -> rs0 (eslot e) = esym e) /\ (is_cas (ei e) = true -> ro0 (eslot e) = eok e)).
  { intros e Ie Lj. destruct (ev_pushed p c T N e Ie) as (_ & _ & Eo & _).
    destruct (step_shape p T c (eslot e) e Eo) as (Sh & _ & Rg).
    pose proof (sh_i _ _ _ _ _ _ _ Sh) as Ei. unfold rs0, ro0, run_syms. rewrite (Ins _ Lj), <- Ei.
    rewrite (Reg _ Lj), Rg, <- Ei.
    assert (Len : is_load (ei e) = true -> projs (length (icells (ei e))) (enc (esym e)) = esym e).
    { intros Ld. rewrite Ei in Ld. pose proof (sh_nsym _ _ _ _ _ _ _ Sh Ld) as Q. rewrite <- Ei in Q.
      rewrite <- Q. destruct (esym e); [reflexivity|]. apply projs_enc. discriminate. }
    destruct (ei e) eqn:I; cbn [is_load is_cas] in *; split; intros H; try discriminate H.
    - exact (Len eq_refl).
    - rewrite vv_vd. exact (Len eq_refl).
    - apply vok_vd. }
  destruct (below_walk p N T W R Fin c tau cnt rel rs0 ro0 k0 ltac:(lia) Lk0 FT Ag) as (Bel & Brg & Bus).
  assert (I0 : inv p N c t cnt rel s1 [] s1).
  { constructor.
    7:{ intros k Lk Ic X Ro l Hl. left. fold k0 in Lk. change (rsO p c s1) with rs0 in Ro, Hl. change (roO c s1) with ro0 in Ro, Hl.
        assert (E1 : ins p c k (sr s1 c) = ins p c k (rg_ (St p c T k))) by exact (Ins k Lk).
        assert (X0 : executes (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k)) = true).
        { rewrite <- X, E1. destruct (W c k (rg_ (St p c T k)) (sr s1 c)) as [_ E2].
          - intros i Li. rewrite Reg by lia. rewrite (rg_stable p c T i k) by lia. reflexivity.
          - unfold executes, icond. rewrite E2. reflexivity. }
        rewrite E1 in Ic, Hl.
        assert (Ev : exists e, outs (St p c T (S k)) = e :: outs (St p c T k) /\ eslot e = k /\ In e (fin p N T c)).
        { assert (S9 : St p c T (S k) = stp p c T true [] [] (St p c T k) k) by apply St_S.
          assert (Q : exists e, outs (St p c T (S k)) = e :: outs (St p c T k) /\ eslot e = k).
          { rewrite S9. unfold stp, vstep, outs, rg_ in *. destruct (St p c T k) as [[r u] o]. cbn [fst snd] in *.
            rewrite X0. cbn [negb]. destruct (ins p c k r); cbn [is_cas] in Ic; try discriminate Ic; cbn [snd]; eexists; split; reflexivity. }
          destruct Q as (e & Eo & Es). exists e. repeat split; auto. apply (in_fin p N T c (S k)); [lia|].
          rewrite Eo. left. reflexivity. }
        destruct Ev as (e & Eo & Es & Ie).
        destruct (step_shape p T c k e Eo) as (Sh & _ & _).
        pose proof (sh_i _ _ _ _ _ _ _ Sh) as Ei.
        assert (Ok : eok e = true).
        { pose proof (Ag e Ie ltac:(lia)) as [_ A2]. rewrite Es in A2. rewrite <- Ro. symmetry. apply A2.
          rewrite Ei. exact Ic. }
        destruct (ins p c k (rg_ (St p c T k))) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9; try discriminate Ic.
        destruct (sh_cas _ _ _ _ _ _ _ Sh _ _ _ _ _ I9) as (Elp & _ & _ & H9). cbn [tyof icells] in Hl.
        assert (Tk : take t c (KCl (dd xs) true, opT md) (used_ (walk p c t cnt rel false (nur rs0 ro0) k))
                     = cut tau (elp e)).
        { pose proof (Bus k ltac:(lia)) as Bk. unfold t in Bk |- *. rewrite Bk, take_cut, Elp. reflexivity. }
        rewrite Tk in Hl. unfold cut in Hl. destruct (elp e) as [le|] eqn:Le9; [|discriminate].
        destruct (Nat.ltb_spec le tau) as [Lt9|]; [|discriminate]. injection Hl as <-.
        destruct (H9 le eq_refl) as (_ & _ & Ok9). rewrite Ok in Ok9.
        destruct (storeof le 0 T) as [[s9 o9]|] eqn:So; [|discriminate Ok9].
        destruct (storeof_spec _ _ _ _ _ So) as (a9 & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
        unfold partwill, t. rewrite nth_error_firstn. destruct (Nat.ltb_spec le tau); [|lia].
        exact (run_partwill p N T R s9 a9 ys vs le o9 Ha Ka). }
    - apply st0.
    - intros e [].
    - exact Le1.
    - exact Above.
    - intros j. fold k0. change (rsO p c s1) with rs0. change (roO c s1) with ro0. unfold t. rewrite Brg.
      destruct (lt_dec j k0) as [Lj|Ge].
      + rewrite Reg by exact Lj. apply rg_stable. exact Lj.
      + rewrite Above by lia. apply rg_above. lia.
    - intros k Lk. fold k0 in Lk. change (rsO p c s1) with rs0. change (roO c s1) with ro0.
      split; [reflexivity|]. destruct (Bel k Lk) as [T1 T2]. split; [exact T1|split; [exact T2|]].
      (* a replayed slot: the execution honoured what was relied on *)
      intros Ic X b Hb.
      assert (E1 : ins p c k (sr s1 c) = ins p c k (rg_ (St p c T k))) by exact (Ins k Lk).
      assert (X0 : executes (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k)) = true).
      { rewrite <- X, E1. destruct (W c k (rg_ (St p c T k)) (sr s1 c)) as [_ E2].
        - intros i Li. rewrite Reg by lia. rewrite (rg_stable p c T i k) by lia. reflexivity.
        - unfold executes, icond. rewrite E2. reflexivity. }
      rewrite E1 in Ic, Hb.
      assert (Ev : exists e, outs (St p c T (S k)) = e :: outs (St p c T k) /\ eslot e = k /\ In e (fin p N T c)).
      { assert (S9 : St p c T (S k) = stp p c T true [] [] (St p c T k) k) by apply St_S.
        assert (Q : exists e, outs (St p c T (S k)) = e :: outs (St p c T k) /\ eslot e = k).
        { rewrite S9. unfold stp, vstep, outs, rg_ in *. destruct (St p c T k) as [[r u] o]. cbn [fst snd] in *.
          rewrite X0. cbn [negb]. destruct (ins p c k r); cbn [is_cas] in Ic; try discriminate Ic; cbn [snd]; eexists; split; reflexivity. }
        destruct Q as (e & Eo & Es). exists e. repeat split; auto. apply (in_fin p N T c (S k)); [lia|].
        rewrite Eo. left. reflexivity. }
      destruct Ev as (e & Eo & Es & Ie).
      destruct (step_shape p T c k e Eo) as (Sh & _ & _).
      assert (Ec : is_cas (ei e) = true) by (rewrite (sh_i _ _ _ _ _ _ _ Sh); exact Ic).
      assert (Ro : ro0 k = eok e) by (rewrite <- Es; apply (Ag e Ie); [lia|exact Ec]).
      change (roO c s1 k) with (ro0 k). rewrite Ro.
      destruct Hb as [Hb|(q & Tq & Hb)].
      + apply (rel_outcome p N T R Fin c rel cnt (RS k) b e FT Hb Ie). unfold keyed. rewrite Ec. cbn [andb].
        rewrite Es. apply Nat.eqb_refl.
      + apply (rel_outcome p N T R Fin c rel cnt (RT q) b e FT Hb Ie). unfold keyed. rewrite Ec. cbn [andb].
        (* the load part the walk takes is the execution's *)
        unfold t in Tq. change (nur (rsO p c s1) (roO c s1)) with (nur rs0 ro0) in Tq.
        rewrite (Bus k ltac:(lia)), take_cut in Tq. unfold cut in Tq.
        destruct (take T c (KCl (icells (ins p c k (rg_ (St p c T k)))) true, opT (tyof (ins p c k (rg_ (St p c T k))))) (used_ (St p c T k))) as [q9|] eqn:T9; [|discriminate Tq].
        destruct (q9 <? tau); [|discriminate Tq]. injection Tq as ->.
        destruct (ins p c k (rg_ (St p c T k))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; cbn [is_cas] in Ic; try discriminate Ic.
        destruct (sh_cas _ _ _ _ _ _ _ Sh _ _ _ _ _ I) as (El & _). cbn [tyof icells] in T9. rewrite El, T9. apply Nat.eqb_refl. }
  destruct (run_to_stop p N c t cnt rel s1 W Cf Obs Jnt Ous ltac:(eexists; eapply reach_steps; [exact Re|exact S1]) N [] s1 I0 ltac:(lia)) as [Ra|(ext & s2 & I2 & St2)];
    [left; exact Ra|right].
  exists ext, s2. split; [exact (iv_steps _ _ _ _ _ _ _ _ _ I2)|]. split; [exact (iv_own _ _ _ _ _ _ _ _ _ I2)|].
  split; [exact (iv_le _ _ _ _ _ _ _ _ _ I2)|]. split; [exact St2|].
  exists (roO c s2). cbv zeta. fold t cnt rel. split; [exact (iv_regs _ _ _ _ _ _ _ _ _ I2)|].
  intros k Lk. split; [|exact (proj2 (iv_ok _ _ _ _ _ _ _ _ _ I2 k Lk))].
  exact (proj1 (iv_ok _ _ _ _ _ _ _ _ _ I2 k Lk)).
Qed.
End Start.
