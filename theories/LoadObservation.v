(* H_obs: at a load slot of the run, the part the walk takes observed what storage holds, and a
   counted load is given it; or a complete run has a race.  A part that holds a write of a cell the
   slot reads, and happened before the part the slot takes, is taken by the run before the slot
   (otherwise condition 4 would put the slot's load before it).  So a write of the context itself is
   the run's own, seen by parts alone, and every other case is read_or_race or after_y. *)
From Stdlib Require Import Arith Lia List Bool Relations Wf_nat.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Values Fenced Persistence GuardOrder RunWalk Replay RaceFreeSkeleton ConflictOrder ReplayOrder Hole ReplayOrderExtended RunsRace LoadReadOrRace CountedReads RunInvariant WalkBelowStop SlotInduction WalkToRun JointOutcomes.
Import ListNotations.

(* Storage after y is what y gives: for the step of the run at y's slot and the walk's evaluation y
   whose symbols, stored values and outcome are the step's. *)
Lemma cval_map : forall (m : cell -> val) xs x, In x xs -> cval xs (map m xs) x = m x.
Proof.
  intros m xs. induction xs as [|y xs IH]; intros x I; [destruct I|]. cbn [map cval].
  destruct (Nat.eqb_spec x y) as [->|Ne]; [reflexivity|]. destruct I as [E|I]; [congruence|auto].
Qed.
Lemma mupd_in : forall m xs vs x, In x xs -> mupd m xs vs x = cval xs vs x.
Proof.
  intros m xs vs x I. unfold mupd. replace (existsb (Nat.eqb x) xs) with true; [reflexivity|].
  symmetry. apply existsb_exists. exists x. split; [exact I|apply Nat.eqb_refl].
Qed.

(* the register the step writes, read back as the walk's symbols and outcome *)
Definition reg_syms (i : instr) (a : val) : list val :=
  projs (length (icells i)) (if is_cas i then vv a else a).

Theorem storage_gives : forall {Ini : Init} p s ev_ s' y x, sstep p s ev_ s' ->
  let c := sx ev_ in let k := sp s c in let i := ins p c k (sr s c) in
  executes i (sr s c) = true -> ei y = i -> In x (icells i) ->
  (is_load i = true -> esym y = reg_syms i (sr s' c k)) ->
  (forall md xs g v, i = ISt md xs g v -> evs y = projs (length (dd xs)) (v (sr s c))) ->
  (forall md xs g e nw, i = ICas md xs g e nw ->
     evs y = projs (length (dd xs)) (nw (sr s c)) /\ eok y = vok (sr s' c k)) ->
  sm s' x = gives y x.
Proof.
  intros Ini p s ev_ s' y x S_. destruct S_ as [s c i9 H A C|s c md xs g H C|s c md xs g v H C|s c md xs g e nw b H C ok|s c f H|s c H];
    cbn [sx]; intros X Ei Ix Ld St_ Cs; unfold gives, stores; rewrite Ei.
  - rewrite H in X, Ei, Ix. unfold executes in X. rewrite A in X. congruence.
  - rewrite H in *. cbn [sm icells is_load] in *. specialize (Ld eq_refl). rewrite Ld. unfold reg_syms, upd.
    cbn [sr is_cas icells]. rewrite !Nat.eqb_refl. 
    destruct (dd xs) as [|z zs] eqn:Q; [destruct Ix|]. rewrite <- (length_map (sm s) (z :: zs)).
    rewrite projs_enc by discriminate. symmetry. apply cval_map. exact Ix.
  - rewrite H in *. cbn [sm icells] in *. rewrite (St_ _ _ _ _ eq_refl). apply mupd_in. exact Ix.
  - rewrite H in *. cbn [sm icells is_load] in *. specialize (Ld eq_refl). destruct (Cs _ _ _ _ _ eq_refl) as [Ev Ok].
    assert (R : sr (mkSS (upd (sp s) c (S (sp s c))) (upd (sr s) c (upd (sr s c) (sp s c) (vd ok (enc (map (sm s) (dd xs))))))
                  (if ok then mupd (sm s) (dd xs) (projs (length (dd xs)) (nw (sr s c))) else sm s)) c (sp s c)
              = vd ok (enc (map (sm s) (dd xs)))) by (cbn [sr]; unfold upd; rewrite !Nat.eqb_refl; reflexivity).
    rewrite R in Ld, Ok. rewrite vok_vd in Ok. rewrite Ok, Ev, Ld. unfold reg_syms. cbn [tyof is_cas icells]. rewrite vv_vd.
    destruct ok; [apply mupd_in; exact Ix|]. destruct (dd xs) as [|z zs] eqn:Q; [destruct Ix|].
    rewrite <- (length_map (sm s) (z :: zs)). rewrite projs_enc by discriminate. symmetry. apply cval_map. exact Ix.
  - rewrite H in Ix. destruct Ix.
  - rewrite H in Ix. destruct Ix.
Qed.

Lemma all_or : forall {X} (R : Prop) (Q : X -> Prop) l, (forall x, In x l -> R \/ Q x) -> R \/ forall x, In x l -> Q x.
Proof.
  intros X R Q l. induction l as [|a l IH]; intros H; [right; intros x []|].
  destruct (H a (or_introl eq_refl)) as [r|q]; [left; exact r|].
  destruct IH as [r|A]; [intros x I; apply H; right; exact I|left; exact r|].
  right. intros x [<-|I]; auto.
Qed.

Section WithInit.
Context {Ini : Init}.

(* the run's step at a slot it passed *)
Lemma step_at : forall p c s1 ext s2, steps p s1 ext s2 -> (forall e, In e ext -> sx e = c) ->
  forall j, sp s1 c <= j -> j < sp s2 c ->
  exists pre sa ev_ sb post, ext = pre ++ ev_ :: post /\ steps p s1 pre sa /\ sstep p sa ev_ sb /\ steps p sb post s2 /\
    sx ev_ = c /\ sp sa c = j.
Proof.
  intros p c s1 ext s2 H. induction H as [s|s ext s3 ev_ s4 H IH S_]; intros Own j L1 L2; [lia|].
  assert (Ce : sx ev_ = c) by (apply Own; apply in_or_app; right; left; reflexivity).
  destruct (step_shape_ p s3 ev_ s4 S_) as (_ & Ps & _).
  assert (Sp : sp s4 c = S (sp s3 c)) by (rewrite Ps, Ce, Nat.eqb_refl; reflexivity).
  destruct (Nat.eq_dec j (sp s3 c)) as [->|Ne].
  - exists ext, s3, ev_, s4, []. split; [reflexivity|]. split; [exact H|]. split; [exact S_|]. split; [apply st0|]. auto.
  - destruct (IH ltac:(intros e He; apply Own; apply in_or_app; auto) j L1 ltac:(lia)) as (pre & sa & e0 & sb & post & E & A & B & D & F).
    exists pre, sa, e0, sb, (post ++ [ev_]). split; [rewrite E, <- app_assoc; reflexivity|]. split; [exact A|].
    split; [exact B|]. split; [exact (stS p sb _ _ _ _ D S_)|exact F].
Qed.
(* the instruction and the registers below a slot stay as they were at the step *)
Lemma later_regs : forall p c sa ev_ sb post s2, wf p -> sstep p sa ev_ sb -> steps p sb post s2 -> sx ev_ = c ->
  (forall j, j < sp sa c -> sr s2 c j = sr sa c j) /\ sr s2 c (sp sa c) = sr sb c (sp sa c) /\
  ins p c (sp sa c) (sr s2 c) = ins p c (sp sa c) (sr sa c) /\
  ieval (ins p c (sp sa c) (sr sa c)) (sr s2 c) = ieval (ins p c (sp sa c) (sr sa c)) (sr sa c).
Proof.
  intros p c sa ev_ sb post s2 W S_ S2 Cx. destruct (step_shape_ p sa ev_ sb S_) as (_ & Ps & Rs).
  destruct (steps_mono p sb post s2 S2 c) as [_ K].
  assert (Sp : sp sb c = S (sp sa c)) by (rewrite Ps, Cx, Nat.eqb_refl; reflexivity).
  assert (Low : forall j, j < sp sa c -> sr s2 c j = sr sa c j).
  { intros j Lj. rewrite K by lia. apply Rs. right. rewrite Cx. lia. }
  split; [exact Low|]. split; [apply K; lia|].
  destruct (W c (sp sa c) (sr sa c) (sr s2 c)) as [E1 E2]; [intros j Lj; symmetry; apply Low; exact Lj|].
  split; symmetry; assumption.
Qed.


(* what kind of part the two parts of an evaluation of the execution are *)
Lemma part_kinds : forall p N T c e, run p N T -> In e (fin p N T c) ->
  (forall z, elp e = Some z -> exists q, nth_error T z = Some q /\ pctx q = c /\
      match pkd q with KLd xs | KCl xs _ => xs = icells (ei e) | _ => False end /\ is_load (ei e) = true) /\
  (forall z, esp e = Some z -> exists q, nth_error T z = Some q /\ pctx q = c /\
      match pkd q with KSt xs vs => xs = icells (ei e) /\ vs = evs e /\ is_store (ei e) = true
                     | KCs xs _ l _ => xs = icells (ei e) /\ elp e = Some l /\ is_cas (ei e) = true
                     | KF _ => isacc (ei e) = false | _ => False end).
Proof.
  intros p N T c e R Ie.
  destruct (ev_pushed p c T N e Ie) as (_ & _ & Eo & _).
  destruct (push_parts p c T [] [] true nuact (eslot e) e Eo) as (_ & Ei & _ & Pp).
  change (wrun p c T [] [] true nuact (eslot e)) with (St p c T (eslot e)) in Ei, Pp.
  assert (Tk : forall s u z, take T c s u = Some z -> exists q, nth_error T z = Some q /\ pctx q = c /\ same_kcv (pkd q) (fst s) = true).
  { intros s u z H. destruct (take_spec _ _ _ _ _ H) as (q & A & B & C & _). apply samesig_kcv in C. eauto. }
  destruct (ev_St p c T N e (run_linked _ _ _ R) Ie) as (_ & Hs & _).
  destruct (ins p c (eslot e) (rg_ (St p c T (eslot e)))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; rewrite Ei.
  - destruct Pp as [H1 H2]. split; intros z Z; [|congruence]. rewrite Z in H1. symmetry in H1.
    destruct (Tk _ _ _ H1) as (q & A & B & C). exists q. split; [exact A|]. split; [exact B|]. split; [|reflexivity].
    destruct (pkd q); cbn in C; try discriminate. apply lst_eqb_eq in C. exact C.
  - destruct Pp as (H1 & H2 & H3). split; intros z Z; [congruence|]. rewrite Z in H3. symmetry in H3.
    destruct (Tk _ _ _ H3) as (q & A & B & C). exists q. split; [exact A|]. split; [exact B|].
    destruct (pkd q) as [|ys vs| | |]; cbn in C; try discriminate. apply andb_true_iff in C. destruct C as [C1 C2].
    apply lst_eqb_eq in C1, C2. auto.
  - destruct Pp as [H1 H2]. split; intros z Z.
    + rewrite Z in H1. symmetry in H1. destruct (Tk _ _ _ H1) as (q & A & B & C). exists q.
      split; [exact A|]. split; [exact B|]. split; [|reflexivity].
      destruct (pkd q); cbn in C; try discriminate. apply lst_eqb_eq in C. exact C.
    + destruct (H2 _ Z) as (l & o & El & So). destruct (storeof_spec _ _ _ _ _ So) as (a0 & ys & vs & Ha & _ & Ka).
      rewrite Nat.sub_0_r in Ha. destruct (Hs _ Z) as (q & Hq & Cq & H3).
      assert (a0 = q) by congruence. subst a0. exists q. split; [exact Hq|]. split; [exact Cq|]. rewrite Ka.
      assert (Ic : is_cas (ei e) = true) by (rewrite Ei; reflexivity).
      split; [|auto]. rewrite H1 in El. symmetry in El. rewrite <- H1 in El.
      destruct (run_linked p N T R z q ys vs l o Hq Ka) as (q8 & w9 & Hq8 & _ & K8).
      rewrite H1 in El. destruct (Tk _ _ _ (eq_sym El)) as (q7 & A7 & _ & C7). rewrite Hq8 in A7. injection A7 as <-.
      rewrite K8 in C7. cbn in C7. apply lst_eqb_eq in C7. exact C7.
  - destruct Pp as [H1 H2]. split; intros z Z; [congruence|]. rewrite Z in H2. symmetry in H2.
    destruct (Tk _ _ _ H2) as (q & A & B & C). exists q. split; [exact A|]. split; [exact B|].
    destruct (pkd q); cbn in C; try discriminate. reflexivity.
  - destruct Pp.
Qed.

(* takes pins the symbols the walk has at a load slot *)
Lemma takes_esym : forall p c rs ro t cnt rel k e,
  takes p c rs ro t cnt rel false (nur rs ro) k ->
  outs (walk p c t cnt rel false (nur rs ro) (S k)) = e :: outs (walk p c t cnt rel false (nur rs ro) k) ->
  is_load (ei e) = true -> esym e = rs k.
Proof.
  intros p c rs ro t cnt rel k e Tk Eo Ld.
  destruct (push_parts p c t cnt rel false (nur rs ro) k e Eo) as (_ & Ei & Xx & _).
  change (wrun p c t cnt rel false (nur rs ro) k) with (walk p c t cnt rel false (nur rs ro) k) in Ei, Xx.
  assert (S9 : walk p c t cnt rel false (nur rs ro) (S k)
               = vstep p c t cnt rel false (nur rs ro) (walk p c t cnt rel false (nur rs ro) k) k) by apply wrun_S_nu.
  rewrite S9 in Eo. unfold takes in Tk. destruct (walk p c t cnt rel false (nur rs ro) k) as [[r u] o].
  unfold rg_ in Ei, Xx. cbn [fst] in Ei, Xx. unfold vstep, outs in Eo. cbn [snd] in Eo.
  rewrite Ei in Xx, Ld. specialize (Tk Xx). rewrite Xx in Eo. cbn [negb] in Eo.
  destruct (ins p c k r) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I; cbn [is_load] in Ld; try discriminate Ld;
    cbn [snd] in Eo; injection Eo as <-; cbn [esym].
  - exact Tk.
  - exact (proj1 Tk).
Qed.
Lemma steps_split : forall p s a x b s', steps p s (a ++ x :: b) s' ->
  exists sa sb, steps p s a sa /\ sstep p sa x sb /\ steps p sb b s'.
Proof.
  intros p s a x b. induction b as [|y b IH] using rev_ind; intros s' H.
  - inversion H as [|s0 l s1 e s2 H1 S_ E1 E2 E3]; [destruct a; discriminate|].
    apply app_inj_tail in E2. destruct E2 as [Ea Eb]. exists s1, s'. split; [rewrite <- Ea; exact H1|]. split; [rewrite <- Eb; exact S_|apply st0].
  - assert (E9 : a ++ x :: b ++ [y] = (a ++ x :: b) ++ [y]) by (rewrite <- app_assoc; reflexivity). rewrite E9 in H.
    inversion H as [|s0 l s1 e s2 H1 S_ E1 E2 E3]; [destruct a; discriminate|].
    apply app_inj_tail in E2. destruct E2 as [Ea Eb]. rewrite Ea in H1. destruct (IH _ H1) as (sa & sb & A & B & C).
    exists sa, sb. split; [exact A|]. split; [exact B|]. apply (stS p sb _ s1 _ _ C). rewrite <- Eb. exact S_.
Qed.
Lemma reach_split : forall p l s a x b, reach p l s -> l = a ++ x :: b ->
  exists sx_ sy, reach p a sx_ /\ sstep p sx_ x sy /\ reach p (a ++ [x]) sy /\ steps p sy b s.
Proof.
  intros p l s a x b H. revert a x b. induction H as [|l s e s' H IH S_]; intros a x b E; [destruct a; discriminate|].
  destruct (rev_case b) as [->|(b' & z & ->)].
  - apply app_inj_tail in E. destruct E as [-> ->]. exists s, s'. split; [exact H|]. split; [exact S_|].
    split; [exact (sriS p init _ _ _ _ H S_)|apply st0].
  - rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E. destruct E as [E <-].
    destruct (IH a x b' E) as (sx_ & sy & A & B & C & D). exists sx_, sy. split; [exact A|]. split; [exact B|].
    split; [exact C|]. exact (stS p sy _ _ _ _ D S_).
Qed.

(* a load part observes a write that happened before it *)
Lemma obs_lt : forall p N T q yq ys y w, run p N T -> nth_error T q = Some yq ->
  (pkd yq = KLd ys \/ exists wl, pkd yq = KCl ys wl) -> obsat (pobs yq) y = Some w -> w < q.
Proof.
  intros p N T q yq ys y w R Hq K O. destruct (firstn_snoc T q yq Hq) as (_ & E2 & Ln).
  assert (Rq : run p N (firstn q T ++ [yq])).
  { apply (run_prefix p N _ (skipn (S q) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
  destruct (run_inv _ _ _ _ Rq) as [_ (_ & Sh & _)].
  assert (Ob : obs_okb (firstn q T) ys (pobs yq) = true).
  { unfold shape_okb in Sh. destruct K as [K|(wl & K)]; rewrite K in Sh; exact Sh. }
  unfold obs_okb in Ob. apply andb_true_iff in Ob. destruct Ob as [_ Ob]. rewrite forallb_forall in Ob.
  assert (In_ : In (y, Some w) (pobs yq)).
  { clear - O. induction (pobs yq) as [|[z w'] l IH]; [discriminate|]. cbn [obsat] in O.
    destruct (Nat.eqb_spec y z) as [->|]; [left; congruence|right; auto]. }
  specialize (Ob _ In_). cbn [snd fst] in Ob. destruct (nth_error (firstn q T) w) as [q'|] eqn:E; [|discriminate].
  assert (w < length (firstn q T)) by (apply nth_error_Some; congruence). lia.
Qed.

Lemma steps_len : forall p c s l s', steps p s l s' -> (forall e, In e l -> sx e = c) -> sp s' c = sp s c + length l.
Proof.
  intros p c s l s' H. induction H as [s|s l s1 e s2 H IH S_]; intros Own; [cbn; lia|].
  destruct (step_shape_ p s1 e s2 S_) as (_ & Ps & _).
  rewrite Ps, (Own e ltac:(apply in_or_app; right; left; reflexivity)), Nat.eqb_refl, length_app.
  rewrite (IH ltac:(intros x Ix; apply Own; apply in_or_app; auto)). cbn [length]. lia.
Qed.
(* what a step's event says it did *)
Lemma sacc_step : forall p s e s' ys f, sstep p s e s' -> sacc e = Some (ys, f) ->
  let c := sx e in let i := ins p c (sp s c) (sr s c) in
  executes i (sr s c) = true /\ i <> INop /\ icells i = ys.
Proof.
  intros p s e s' ys f S_ A. destruct S_ as [s c i H Ia Co|s c md xs g H Co|s c md xs g v H Co|s c md xs g ex nw b H Co ok|s c g H|s c H];
    cbn [sacc sx] in *; try discriminate A; cbv zeta; injection A as <- _ || (assert (ys = dd xs) by congruence; subst ys);
    rewrite H; unfold executes, icond; cbn; (split; [exact Co|split; [discriminate|reflexivity]]).
Qed.
Lemma sg_step : forall p s e s', sstep p s e s' -> sg e = true -> isw p (sx e) (sr s (sx e)) (sp s (sx e)) = true.
Proof.
  intros p s e s' S_ G. destruct S_ as [s c i H Ia Co|s c md xs g H Co|s c md xs g v H Co|s c md xs g ex nw b H Co ok|s c f H|s c H];
    cbn [sg sx] in *; try discriminate G. exact G.
Qed.
(* the last evaluation of a guard() is tied to every load after it *)
Lemma isw_tie : forall p c r k b, isw p c r k = true -> is_load b = true ->
  (exists f, ins p c k r = IFn f) /\ tiedb (ins p c k r) b = true.
Proof.
  intros p c r k b H L. destruct (isw_fn _ _ _ _ H) as [E|E]; rewrite E; (split; [eauto|]).
  - apply tiedb_gop_l. reflexivity.
  - apply tied_b. unfold tied. do 5 right. left. split; [right; reflexivity|]. destruct b; try discriminate L; reflexivity.
Qed.

Lemma happened_store : forall n a z, happened (trunc n a) = true -> stores a = true -> esp a = Some z -> z < n.
Proof.
  intros n a z H S E. unfold happened, trunc in H. unfold stores in S. cbn [ei elp esp eok] in H.
  rewrite E in H. unfold cut in H. destruct (Nat.ltb_spec z n); [assumption|]. exfalso.
  destruct (ei a); try discriminate S; try discriminate H. rewrite S in H. cbn [isSome negb orb] in H.
  rewrite andb_false_r in H. discriminate H.
Qed.
Lemma happened_load : forall n a z, happened (trunc n a) = true -> is_load (ei a) = true -> elp a = Some z -> z < n.
Proof.
  intros n a z H S E. unfold happened, trunc in H. cbn [ei elp esp eok] in H.
  rewrite E in H. unfold cut in H. destruct (Nat.ltb_spec z n); [assumption|]. exfalso.
  destruct (ei a); try discriminate S; discriminate H.
Qed.
Lemma tied_cell : forall i1 i2 x, In x (icells i1) -> In x (icells i2) -> tiedb i1 i2 = true.
Proof.
  intros i1 i2 x A B. apply tied_b. exact (Programmes.tied_cell i1 i2 x A B).
Qed.

(* the walk's evaluations are in slot order: each is the one pushed at its slot *)
Lemma walk_in : forall p c rs ro t cnt rel n y, In y (outs (walk p c t cnt rel false (nur rs ro) n)) ->
  eslot y < n /\
  outs (walk p c t cnt rel false (nur rs ro) (S (eslot y))) = y :: outs (walk p c t cnt rel false (nur rs ro) (eslot y)).
Proof.
  intros p c rs ro t cnt rel n y. induction n as [|n IH]; intros H; [destruct H|].
  destruct (walk_slot p c rs ro t cnt rel n) as [[Eo _]|(e & Eo & _)]; unfold wT in Eo; pose proof Eo as Eq; rewrite Eo in H.
  - destruct (IH H) as [A B]. split; [lia|exact B].
  - destruct H as [<-|H].
    + destruct (push_parts p c t cnt rel false (nur rs ro) n e Eq) as (A & _). rewrite A. split; [lia|exact Eq].
    + destruct (IH H) as [A B]. split; [lia|exact B].
Qed.
Lemma find_latest : forall p c rs ro t cnt rel f n y e,
  find f (outs (walk p c t cnt rel false (nur rs ro) n)) = Some y ->
  In e (outs (walk p c t cnt rel false (nur rs ro) n)) -> f e = true -> eslot e <= eslot y.
Proof.
  intros p c rs ro t cnt rel f n y e. induction n as [|n IH]; intros F I Fe; [destruct I|].
  destruct (walk_slot p c rs ro t cnt rel n) as [[Eo _]|(e0 & Eo & _)]; unfold wT in Eo; pose proof Eo as Eq;
    rewrite Eo in F, I.
  - exact (IH F I Fe).
  - destruct (push_parts p c t cnt rel false (nur rs ro) n e0 Eq) as (A & _). cbn [find] in F.
    destruct (f e0) eqn:F0.
    + injection F as <-. destruct I as [<-|I]; [lia|]. destruct (walk_in p c rs ro t cnt rel n e I). lia.
    + destruct I as [<-|I]; [congruence|]. exact (IH F I Fe).
Qed.
Lemma reach_steps : forall p l s l2 s', reach p l s -> steps p s l2 s' -> reach p (l ++ l2) s'.
Proof.
  intros p l s l2 s' R H. induction H as [s|s l2 s1 e s2 H IH S_]; [rewrite app_nil_r; exact R|].
  rewrite app_assoc. exact (sriS p init _ _ _ _ (IH R) S_).
Qed.
(* a slot the context has passed was stepped by some event *)
Lemma slot_event : forall p l s c j, reach p l s -> j < sp s c ->
  exists a e b sx_ sy, l = a ++ e :: b /\ reach p a sx_ /\ sstep p sx_ e sy /\ steps p sy b s /\ sx e = c /\ sp sx_ c = j.
Proof.
  intros p l s c j R. induction R as [|l s e s' R IH S_]; intros L.
  - cbn in L. lia.
  - destruct (step_shape_ p s e s' S_) as (_ & Ps & _). rewrite Ps in L.
    destruct (lt_dec j (sp s c)) as [Lj|Ge].
    + destruct (IH Lj) as (a & e0 & b & sx_ & sy & E & Ra & S0 & St0 & C0 & P0).
      exists a, e0, (b ++ [e]), sx_, sy. split; [rewrite E, <- app_assoc; reflexivity|]. split; [exact Ra|].
      split; [exact S0|]. split; [exact (stS p sy _ _ _ _ St0 S_)|auto].
    + destruct (Nat.eqb_spec c (sx e)) as [Cx|Nx]; [|lia].
      exists l, e, [], s, s'. split; [reflexivity|]. split; [exact R|]. split; [exact S_|]. split; [apply st0|].
      split; [exact (eq_sym Cx)|rewrite <- Cx in L; lia].
Qed.

Theorem obs_proved : H_start H_obs.
Proof.
  intros p N T wo W Cf Bd Ad tau Lt Mb L sl s K Re Is Ma MemA Hcf xp Hxp c Lc Rv s1 S1 Own Le1.
  intros ext s2 I Lkk. cbv zeta. intros Xk Ldk.
  pose proof (proj1 Ad) as R. pose proof (proj1 (proj2 Ad)) as Fin.
  assert (Lk : linked T) by exact (run_linked _ _ _ R).
  set (t := firstn tau T) in *.
  set (cnt := ccnt t c ++ (if Nat.eqb (pctx xp) c then pcnt xp else [])) in *.
  set (rel := crel t c ++ (if Nat.eqb (pctx xp) c then own_rel p t xp N else [])) in *.
  set (k := sp s2 c) in *.
  set (nu := nur (rsO p c s2) (roO c s2)) in *.
  set (w := walk p c t cnt rel false nu k) in *.
  set (i := ins p c k (sr s2 c)) in *.
  set (cs := icells i) in *.
  set (sym := map (sm s2) cs) in *.
  set (sig := (if is_cas i then KCl cs true else KLd cs, opT (tyof i))) in *.
  assert (Rt0 : run p N t).
  { apply (run_prefix p N t (skipn tau T)). unfold t. rewrite firstn_skipn. exact R. }
  assert (Lt0 : length t = tau) by (unfold t; rewrite length_firstn; lia).
  destruct (others_keep p c s Rv s1 S1) as [Sp1 Sr1]; [intros e He; apply Own; exact He|].
  destruct Is as (Sm0 & Ps & Rs9).
  set (k0 := sp s1 c).
  assert (K0 : k0 = nxtn c L) by (unfold k0; rewrite Sp1; apply Ps).
  pose proof (iv_steps _ _ _ _ _ _ _ _ _ I) as Sx. pose proof (iv_own _ _ _ _ _ _ _ _ _ I) as Ow.
  pose proof (iv_le _ _ _ _ _ _ _ _ _ I) as Le2.
  assert (Owc : forall e, In e ext -> sx e = c) by (intros e He; apply Ow; exact He).
  destruct (steps_mono p s1 ext s2 Sx c) as [Mono Keep]. fold k0 k in Mono, Keep.
  assert (Rg : forall j, rg_ w j = sr s2 c j) by (intros; apply (iv_regs _ _ _ _ _ _ _ _ _ I)).
  assert (WR : forall g, g <= k -> forall j, j < g -> rg_ (walk p c t cnt rel false nu g) j = sr s2 c j).
  { intros g Lg j Lj. transitivity (rg_ w j); [|apply Rg]. symmetry. exact (walk_rg_later p c t cnt rel false nu g k j Lj Lg). }
  assert (SameI : forall h r r', (forall j, j < h -> r j = r' j) ->
     ins p c h r' = ins p c h r /\ executes (ins p c h r') r' = executes (ins p c h r) r /\
     ieval (ins p c h r) r' = ieval (ins p c h r) r).
  { intros h r r' A. destruct (W c h r r' A) as [E1 E2]. split; [symmetry; exact E1|].
    split; [rewrite <- E1; unfold executes, icond; rewrite E2; reflexivity|symmetry; exact E2]. }
  assert (Slot : forall h, h < k ->
      takes p c (rsO p c s2) (roO c s2) t cnt rel false nu h /\ run_ok p c (rsO p c s2) (roO c s2) t cnt rel h /\
      (is_cas (ins p c h (sr s2 c)) = true -> executes (ins p c h (sr s2 c)) (sr s2 c) = true -> roO c s2 h = vok (sr s2 c h))).
  { intros h Lh. destruct (iv_ok _ _ _ _ _ _ _ _ _ I h Lh) as (A & B & C & _). auto. }
  (* what was relied on at an earlier time is honoured below k *)
  assert (Rl : forall cnt' rel', (exists mc, cnt = cnt' ++ mc) -> (exists mr, rel = rel' ++ mr) ->
             relied_ok p c (rsO p c s2) (roO c s2) t cnt rel k cnt' rel').
  { intros cnt' rel' (mc & Ec) (mr & Er). split.
    - intros j M. apply memn_in in M. apply memn_in. rewrite Ec. apply in_or_app. left. exact M.
    - intros h b Lh Ic X. unfold wT in *.
      destruct (SameI h (sr s2 c) (rg_ (walk p c t cnt rel false nu h))
                  ltac:(intros j Lj; symmetry; apply WR; [lia|exact Lj])) as (E1 & E2 & _).
      change (walk p c t cnt rel false (nur (rsO p c s2) (roO c s2)) h) with (walk p c t cnt rel false nu h) in *.
      rewrite E1 in Ic. rewrite E2 in X.
      destruct (iv_ok _ _ _ _ _ _ _ _ _ I h Lh) as (_ & _ & _ & D). specialize (D Ic X). unfold relied_slot in D.
      split.
      + intros H. apply D. left. rewrite Er. apply relfind_app. exact H.
      + change (walk p c t cnt rel false (nur (rsO p c s2) (roO c s2)) h) with (walk p c t cnt rel false nu h) in D.
        destruct (walk p c t cnt rel false nu h) as [[r9 u9] o9] eqn:Wk. intros q9 Tq H. apply D. right. exists q9.
        unfold used_. cbn [fst snd]. unfold rg_ in E1. cbn [fst] in E1. rewrite E1 in Tq.
        split; [exact Tq|]. rewrite Er. apply relfind_app. exact H. }
  (* the walk of an earlier prefix is the walk cut there *)
  assert (Lists : forall m y, nth_error T m = Some y -> pctx y = c -> m < tau ->
      (exists mc, cnt = (ccnt (firstn m T) c ++ pcnt y) ++ mc) /\ exists mr, rel = (crel (firstn m T) c ++ prel y) ++ mr).
  { intros m y Hy Cy Lm.
    assert (Hy0 : nth_error t m = Some y).
    { unfold t. rewrite nth_error_firstn. destruct (Nat.ltb_spec m tau); [exact Hy|lia]. }
    destruct (nth_error_split t m Hy0) as (a1 & a2 & Es & La).
    assert (a1 = firstn m T).
    { assert (F : firstn m t = firstn m T) by (unfold t; rewrite firstn_firstn; f_equal; lia).
      rewrite <- F, Es, firstn_app, La, Nat.sub_diag, firstn_O, app_nil_r. rewrite <- La. symmetry. apply firstn_all. }
    subst a1. unfold cnt, rel. rewrite Es. unfold ccnt, crel. rewrite !flat_map_app. cbn [flat_map].
    rewrite Cy, Nat.eqb_refl. split; eexists; rewrite <- !app_assoc; reflexivity. }
  set (cn := fun m y => ccnt (firstn m T) c ++ pcnt y). set (rl := fun m y => crel (firstn m T) c ++ prel y ++ ownsh y).
  (* with the outcome y shows: the walk took it from that store part *)
  assert (Rlo : forall m y, nth_error T m = Some y -> pctx y = c -> m < tau ->
             relied_ok p c (rsO p c s2) (roO c s2) t cnt rel k (cn m y) (rl m y)).
  { intros m y Hy Cy Lm. destruct (Lists m y Hy Cy Lm) as [A B].
    assert (Hy0 : nth_error t m = Some y).
    { unfold t. rewrite nth_error_firstn. destruct (Nat.ltb_spec m tau); [exact Hy|lia]. }
    unfold rl, cn. rewrite app_assoc.
    apply (relied_shown p c (rsO p c s2) (roO c s2) t cnt rel k _ _ y); [intros h Lh; apply Slot; exact Lh| |exact (Rl _ _ A B)].
    intros l ok Sh. unfold ownsh in Sh. destruct (pkd y) as [| | |xs9 vs9 l0 ok0|] eqn:K9; try discriminate Sh.
    injection Sh as <- <-. exists m. exact (store_once p N t Rt0 m y xs9 vs9 l0 ok0 Hy0 K9). }
  set (pw := fun m y g => walk p c (firstn m T) (cn m y) (rl m y) false nu g).
  assert (WP : forall m y g, nth_error T m = Some y -> pctx y = c -> m < tau -> g <= k ->
      (forall j, rg_ (pw m y g) j = rg_ (walk p c t cnt rel false nu g) j) /\
      used_ (pw m y g) = below m (used_ (walk p c t cnt rel false nu g)) /\
      outs (pw m y g) = map (trunc m) (outs (walk p c t cnt rel false nu g))).
  { intros m y g Hy Cy Lm Lg.
    assert (F : firstn m t = firstn m T) by (unfold t; rewrite firstn_firstn; f_equal; lia).
    unfold pw, cn, rl.
    pose proof (walk_prefix p N c (rsO p c s2) (roO c s2) t cnt rel W Rt0 m
                  (ccnt (firstn m T) c ++ pcnt y) (crel (firstn m T) c ++ prel y ++ ownsh y) g ltac:(lia)) as WPr.
    rewrite F in WPr. apply WPr.
    - destruct (Rlo m y Hy Cy Lm) as [A9 B9]. split; [exact A9|]. intros h b Lh. apply B9. lia.
    - intros h Lh. apply Slot. lia.
    - intros h Lh. apply Slot. lia. }
  (* the execution below the replay *)
  assert (NodeLt : forall n9, In n9 L -> nc n9 = c -> nk n9 < k0).
  { intros n9 Im Cm. destruct (In_nth_error _ _ Im) as (i9 & Hi). destruct (nxtn_last c L) as [Z|(h1 & z & h2 & El & Cz & Nz & Af)].
    - exfalso. clear - Z Im Cm. unfold nxtn in Z. revert Z. induction L as [|a l IH] using rev_ind; [destruct Im|].
      rewrite fold_left_app. cbn [fold_left]. apply in_app_iff in Im. destruct (Nat.eqb_spec (nc a) c) as [|Na]; [discriminate|].
      intros Z. destruct Im as [Im|[<-|[]]]; [exact (IH Im Z)|congruence].
    - assert (Im' := Im). rewrite El in Im'. apply in_app_iff in Im'. destruct Im' as [I1|[<-|I2]].
      + apply in_split in I1. destruct I1 as (u1 & u2 & Eu).
        assert (Hm : nth_error L (length u1) = Some n9).
        { rewrite El, Eu. rewrite <- app_assoc. cbn [app]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
        assert (Hz : nth_error L (length h1) = Some z) by (rewrite El, nth_error_app2, Nat.sub_diag by lia; reflexivity).
        pose proof (order_slots p N T W tau L (length u1) (length h1) n9 z K Hm Hz
                      ltac:(rewrite Eu, length_app; cbn; lia) ltac:(congruence)). lia.
      + lia.
      + exfalso. exact (Af n9 I2 Cm). }
  assert (Sync : forall e, In e (fin p N T c) -> isacc (ei e) = true \/ isw p c (rf p N T c) (eslot e) = true -> sync p N T c (eslot e)).
  { intros e He Kd. destruct (ev_ins p N T W c e He) as (Ex & Xx & _). unfold rf in Ex, Xx. split.
    - unfold rf. rewrite <- Ex. exact Xx.
    - destruct Kd as [Kd|Kd]; [left; unfold rf; rewrite <- Ex; exact Kd|right; exact Kd]. }
  assert (NodeAt : forall j, j < k0 -> sync p N T c j -> exists m, In m L /\ nc m = c /\ nk m = j).
  { intros j Lj Sy. destruct (nxtn_last c L) as [Z|(h1 & z & h2 & El & Cz & Nz & _)]; [lia|].
    destruct (Nat.eq_dec j (nk z)) as [->|Ne].
    - exists z. split; [rewrite El; apply in_or_app; right; left; reflexivity|auto].
    - destruct (no_po _ _ _ _ _ K h1 z h2 El j ltac:(lia) ltac:(rewrite Cz; exact Sy)) as (m & Im & Cm & Nm).
      exists m. split; [rewrite El; apply in_or_app; left; exact Im|]. split; [congruence|exact Nm]. }
  (* an access of the execution at a replayed slot is in L, and the other way round *)
  assert (InL : forall a e, In a (accs p N T) -> actx a = c -> In e (fin p N T c) -> isacc (ei e) = true ->
             aslot a = eslot e -> eslot e < k0 -> In (NA a) L).
  { intros a e Ia Ca He Ie Sa Lj. destruct (NodeAt (eslot e) Lj (Sync e He (or_introl Ie))) as (m & Im & Cm & Nm).
    pose proof (no_ok _ _ _ _ _ K m Im) as Ok. destruct m as [a9|c9 k9]; cbn [okn nc nk] in Ok, Cm, Nm.
    - destruct (acc_of p N T a9 Ok) as (e9 & [_ Ie9] & Mk9). rewrite Cm in Ie9, Mk9.
      change (outs (St p c T N)) with (fin p N T c) in Ie9.
      destruct (fields T _ _ _ Mk9) as (_ & _ & _ & Sl9 & _).
      assert (e9 = e) by (apply (outs_one p c T N e9 e Ie9 He); congruence). subst e9.
      destruct (acc_of p N T a Ia) as (e8 & [_ Ie8] & Mk8). rewrite Ca in Ie8, Mk8.
      change (outs (St p c T N)) with (fin p N T c) in Ie8.
      destruct (fields T _ _ _ Mk8) as (_ & _ & _ & Sl8 & _).
      assert (e8 = e) by (apply (outs_one p c T N e8 e Ie8 He); congruence). subst e8.
      assert (a9 = a).
      { unfold mkacc in Mk8, Mk9. destruct (negb _); [destruct Mk8|]. destruct (match elp e with Some _ => _ | None => _ end); [|destruct Mk8].
        destruct Mk8 as [E8|[]]. destruct Mk9 as [E9|[]]. congruence. }
      subst a9. exact Im.
    - exfalso. destruct Ok as (Lk9 & _ & Kg). rewrite Cm, Nm in Kg.
      destruct (ev_ins p N T W c e He) as (Ex & _).
      destruct (isw_fn _ _ _ _ Kg) as [Kg'|Kg']; rewrite <- Ex in Kg'; rewrite Kg' in Ie; discriminate. }
  assert (K02 : forall K9, K9 <= k0 ->
     forall e, In e (fin p N T c) -> k0 <= eslot e < K9 -> is_load (ei e) = false /\ is_cas (ei e) = false)
    by (intros K9 L9 e _ B; lia).
  assert (FT : from_T T c rel cnt).
  { unfold rel, cnt, t. destruct (Nat.eqb_spec (pctx xp) c) as [E|E]; [exact (from_own p N T R tau xp c Hxp E)|].
    rewrite !app_nil_r. destruct (firstn_snoc T tau xp Hxp) as (_ & E2 & _). split.
    - intros j I9. rewrite E2. unfold ccnt. rewrite flat_map_app. apply in_or_app. left. exact I9.
    - intros k9 b H. unfold relfind in H. destruct (find _ _) as [[k' b']|] eqn:F; [|discriminate]. injection H as ->.
      apply find_some in F. destruct F as [I9 Q]. cbn [fst] in Q. left. exists k'. split; [exact Q|].
      rewrite E2. unfold crel. rewrite flat_map_app. apply in_or_app. left. exact I9. }
  (* as long as the run has no load of its own below K9, its state is the execution's *)
  assert (State : forall K9, K9 <= k ->
     (forall e, In e (fin p N T c) -> k0 <= eslot e < K9 -> is_load (ei e) = false /\ is_cas (ei e) = false) ->
     (forall h, h <= K9 -> used_ (walk p c t cnt rel false nu h) = below tau (used_ (St p c T h))) /\
     (forall j, j < K9 -> sr s2 c j = rg_ (St p c T K9) j)).
  { intros K9 LK9 NoL.
    assert (Ag : forall e, In e (fin p N T c) -> eslot e < K9 ->
               (is_load (ei e) = true -> rsO p c s2 (eslot e) = esym e) /\ (is_cas (ei e) = true -> roO c s2 (eslot e) = eok e)).
    { intros e He Le9. destruct (lt_dec (eslot e) k0) as [Lj|Ge9].
      2:{ destruct (NoL e He ltac:(lia)) as [N1 N2]. split; intros Q; congruence. }
      destruct (ev_pushed p c T N e He) as (Lk9 & Pu & Eo & _).
      destruct (step_shape p T c (eslot e) e Eo) as (Sh & _ & Rge).
      pose proof (sh_i _ _ _ _ _ _ _ Sh) as Ei9.
      assert (Reg : forall j, j < k0 -> sr s2 c j = rg_ (St p c T (S j)) j).
      { intros j Ljj. rewrite Keep by exact Ljj. rewrite Sr1, Rs9, <- K0. destruct (Nat.ltb_spec j k0); [|lia].
        unfold rf. apply rg_stable. pose proof (Le2 c). lia. }
      destruct (SameI (eslot e) (rg_ (St p c T (eslot e))) (sr s2 c)) as (Ins & _ & Ie2).
      { intros j Lj9. rewrite Reg by lia. rewrite (rg_stable p c T j (eslot e)) by lia. reflexivity. }
      unfold rsO, roO, run_syms. rewrite Ins, <- Ei9, (Reg _ Lj), Rge, <- Ei9.
      assert (Len : is_load (ei e) = true -> projs (length (icells (ei e))) (enc (esym e)) = esym e).
      { intros Ld. rewrite Ei9 in Ld. pose proof (sh_nsym _ _ _ _ _ _ _ Sh Ld) as Q. rewrite <- Ei9 in Q.
        rewrite <- Q. destruct (esym e); [reflexivity|]. apply projs_enc. discriminate. }
      split.
      - intros Q. destruct (ei e) eqn:I9; cbn [is_load is_cas] in *; try discriminate Q.
        + exact (Len eq_refl).
        + rewrite vv_vd. exact (Len eq_refl).
      - intros Ic. destruct (ei e); cbn [is_cas] in Ic; try discriminate Ic. apply vok_vd. }
    destruct (below_walk p N T W R Fin c tau cnt rel (rsO p c s2) (roO c s2) K9 ltac:(lia) ltac:(pose proof (Le2 c); lia) FT Ag)
      as (_ & Brg & Bus). fold t nu in Brg, Bus. split; [exact Bus|].
    intros j Lj. rewrite <- (WR K9 LK9 j Lj). exact (Brg j). }
  (* a part the walk has taken is held by an evaluation at a slot below *)
  assert (Held : forall g n9, g <= k -> In n9 (used_ (walk p c t cnt rel false nu g)) ->
     exists j e, j < g /\ outs (walk p c t cnt rel false nu (S j)) = e :: outs (walk p c t cnt rel false nu j) /\
                 In n9 (parts_of e)).
  { intros g n9 Lg. induction g as [|g IH]; intros Iu; [destruct Iu|].
    destruct (walk_slot p c (rsO p c s2) (roO c s2) t cnt rel g) as [[Eo Eu]|(e & Eo & Eu & _)];
      unfold wT in Eo, Eu; change (nur (rsO p c s2) (roO c s2)) with nu in Eo, Eu.
    - rewrite Eu in Iu. destruct (IH ltac:(lia) Iu) as (j & e & Lj & A). exists j, e. split; [lia|exact A].
    - rewrite Eu in Iu. apply in_app_iff in Iu. destruct Iu as [Iu|Iu].
      + exists g, e. split; [lia|]. split; [exact Eo|exact Iu].
      + destruct (IH ltac:(lia) Iu) as (j & e9 & Lj & A). exists j, e9. split; [lia|exact A]. }
  assert (Lkn : forall z q, nth_error t z = Some q -> nth_error T z = Some q /\ z < tau).
  { intros z q H. unfold t in H. rewrite nth_error_firstn in H. destruct (Nat.ltb_spec z tau); [auto|discriminate]. }
  assert (Used0 : forall e z, In e (fin p N T c) -> eslot e < k0 -> In z (parts_of e) -> z < tau -> In z (used_ w)).
  { intros e z He Le9 Pz Lz. destruct (State k0 ltac:(lia) (K02 k0 (le_n _))) as [Bus _].
    assert (In z (used_ (walk p c t cnt rel false nu k0))).
    { rewrite (Bus k0 (le_n _)). unfold below. apply filter_In. split; [|apply Nat.ltb_lt; exact Lz].
      rewrite used_parts by exact Lk. apply in_flat_map. exists e. split; [|exact Pz].
      destruct (ev_pushed p c T N e He) as (_ & _ & Eo9 & _).
      apply (outs_mono p c T (S (eslot e)) k0); [lia|]. rewrite Eo9. left. reflexivity. }
    exact (proj1 (val_later p c t cnt rel false nu k0 k Mono) z H). }
  (* an access part the walk has not taken happened early *)
  assert (Early : forall m y, nth_error T m = Some y -> pctx y = c -> m < tau ->
             match pkd y with KF _ => False | _ => True end ->
             (forall e, In e (fin p N T c) -> eslot e < k0 -> ~ In m (parts_of e)) ->
             cond4 (psig y) [] (perform p c (firstn m T) (cn m y) (rl m y) false nu N) = true).
  { intros m y Hy Cy Lm Ac Nu.
    destruct (firstn_snoc T m y Hy) as (_ & E2 & Lnm).
    assert (Rm : run p N (firstn m T ++ [y])).
    { apply (run_prefix p N _ (skipn (S m) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
    destruct (run_inv _ _ _ _ Rm) as [Rm0 (_ & _ & [[Io _]|[_ (_ & _ & _ & C4 & _)]])].
    2:{ specialize (C4 nu). unfold with_x in C4. rewrite Cy in C4. exact C4. }
    exfalso.
    destruct (inorder_at p N T R c m y Hy Cy Io) as (ms & Lms & ES & _ & em & Eom & Pm & _).
    assert (Iem : In em (fin p N T c)).
    { apply (in_fin p N T c (S ms)); [lia|]. rewrite Eom. left. reflexivity. }
    assert (Sm : eslot em = ms).
    { destruct (walk_shape p c T [] [] true nuact ms) as [Q|(e9 & Q & Es8 & _)];
        change (wrun p c T [] [] true nuact (S ms)) with (St p c T (S ms)) in Q;
        change (wrun p c T [] [] true nuact ms) with (St p c T ms) in Q; rewrite Q in Eom.
      - apply (f_equal (@length _)) in Eom. cbn in Eom. lia.
      - injection Eom as ->. exact Es8. }
    assert (Am : isacc (ei em) = true).
    { destruct (part_kinds p N T c em R Iem) as [Kl Ks]. destruct (isacc (ei em)) eqn:Ia; [reflexivity|]. exfalso.
      unfold parts_of in Pm. apply in_app_iff in Pm. destruct Pm as [Pm|Pm].
      - destruct (esp em) as [z|] eqn:Ez; [|destruct Pm]. destruct Pm as [<-|[]].
        destruct (Ks _ eq_refl) as (q9 & Hq9 & _ & M). rewrite Hy in Hq9. injection Hq9 as <-.
        destruct (pkd y) as [| | |ys vs l o|]; try (destruct (ei em); cbn in Ia, M; intuition congruence).
      - destruct (elp em) as [z|] eqn:Ez; [|destruct Pm]. destruct Pm as [<-|[]].
        destruct (Kl _ eq_refl) as (_ & _ & _ & _ & Ld). destruct (ei em); cbn in Ia, Ld; discriminate. }
    destruct (mk_acc p N T Fin c em Lc Iem Am) as (a & Ia & Ca & Sa & Fa).
    assert (Below_ : forall e z, In e (fin p N T c) -> eslot e < ms -> In z (parts_of e) -> z < m).
    { intros e z He Le9 Pz. assert (Ie9 : In e (outs (St p c (firstn m T) ms))).
      { rewrite <- ES. destruct (outs_ext p c T ms N ltac:(lia)) as (l9 & El9 & B9).
        unfold fin in He. rewrite El9 in He. apply in_app_iff in He. destruct He as [He|He]; [|exact He].
        pose proof (B9 e He). lia. }
      assert (Lkm : linked (firstn m T)) by exact (run_linked _ _ _ Rm0).
      assert (In z (used_ (St p c (firstn m T) ms))) by (rewrite used_parts by exact Lkm; apply in_flat_map; eauto).
      pose proof (used_lt p c (firstn m T) ms z Lkm H). lia. }
    assert (Am9 : aid a <= m).
    { assert (In (aid a) (parts_of em) /\ (forall z, In z (parts_of em) -> aid a <= z)).
      { unfold first_part in Fa. unfold parts_of. destruct (elp em) as [l|] eqn:El.
        - injection Fa as <-. split; [apply in_or_app; right; left; reflexivity|].
          intros z Iz. apply in_app_iff in Iz. destruct Iz as [Iz|Iz].
          + destruct (esp em) as [s9|] eqn:Es; [|destruct Iz]. destruct Iz as [<-|[]].
            pose proof (load_before_store p N T wo W Ad c em l s9 Iem El Es). lia.
          + destruct Iz as [<-|[]]. lia.
        - rewrite Fa. split; [apply in_or_app; left; left; reflexivity|].
          intros z Iz. apply in_app_iff in Iz. destruct Iz as [[<-|[]]|[]]. lia. }
      exact (proj2 H m Pm). }
    assert (InPa : inP p N T tau a).
    { split; [exact Ia|]. split; [lia|]. rewrite Ca, Sa, Sm.
      refine (complete_of_all p N T wo W Ad tau c ms m _ ltac:(lia)). intros e He Le9 z Pz. exact (Below_ e z He Le9 Pz). }
    apply MemA in InPa. pose proof (NodeLt _ InPa Ca) as H. cbn [nk] in H.
    exact (Nu em Iem ltac:(lia) Pm). }
  (* a store of a cell the slot reads, older than the part the slot takes, is already taken *)
  set (lp := take t c sig (used_ w)) in *.
  assert (Before : forall m y x, nth_error T m = Some y -> pctx y = c -> m < tau -> In x cs ->
             match pkd y with KSt xs _ => In x xs | KCs xs _ _ _ => In x xs | _ => False end ->
             (forall q, lp = Some q -> m < q) -> In m (used_ w)).
  { intros m y x Hy Cy Lm Ix Ky Old. destruct (in_dec Nat.eq_dec m (used_ w)) as [|Nu]; [assumption|]. exfalso.
    assert (Ac : match pkd y with KF _ => False | _ => True end) by (destruct (pkd y); auto).
    assert (Nr : forall e, In e (fin p N T c) -> eslot e < k0 -> ~ In m (parts_of e)).
    { intros e He Le9 Pz. exact (Nu (Used0 e m He Le9 Pz Lm)). }
    pose proof (Early m y Hy Cy Lm Ac Nr) as C4.
    destruct (cond4_first _ _ _ C4) as (l1 & e1 & l2 & El & Lke & _ & Hap).
    unfold perform in El. change (snd (wrun p c (firstn m T) (cn m y) (rl m y) false nu N)) with (outs (pw m y N)) in El.
    assert (El2 : outs (pw m y N) = rev l2 ++ e1 :: rev l1).
    { apply (f_equal (@rev _)) in El. rewrite rev_involutive, rev_app_distr in El. cbn [rev] in El.
      rewrite <- app_assoc in El. exact El. }
    destruct (walk_split p c (firstn m T) (cn m y) (rl m y) false nu N _ _ _ El2) as (j & LjN & Oj & Rj).
    change (wrun p c (firstn m T) (cn m y) (rl m y) false nu) with (pw m y) in Oj, Rj.
    assert (Tied : forall a, In a (outs (pw m y j)) -> tiedb (ei a) (ei e1) = true -> happened a = true).
    { intros a Ia Ta. apply Hap; [|exact Ta]. rewrite <- Rj in Ia. apply in_rev. exact Ia. }
    assert (Ce1 : In x (icells (ei e1))).
    { apply lacks_kcv_of in Lke. cbn [fst psig] in Lke. unfold lacks_kcv in Lke. destruct (pkd y) as [|ys vs| |ys vs l o|]; try contradiction; destruct (ei e1); try discriminate Lke;
        repeat (apply andb_true_iff in Lke; destruct Lke as [Lke ?]);
        match goal with H : lst_eqb (icells _) ys = true |- _ => apply lst_eqb_eq in H; rewrite H; exact Ky end. }
    destruct (lt_eq_lt_dec j k) as [[Q|Q]|Q].
    - assert (Lj0 : j < k) by exact Q.
      assert (Hy0 : nth_error t m = Some y).
      { unfold t. rewrite nth_error_firstn. destruct (Nat.ltb_spec m tau); [exact Hy|lia]. }
      assert (F : firstn m t = firstn m T) by (unfold t; rewrite firstn_firstn; f_equal; lia).
      assert (Rlj : relied_ok p c (rsO p c s2) (roO c s2) t cnt rel j (cn m y) (rl m y)).
      { destruct (Rlo m y Hy Cy Lm) as [A9 B9]. split; [exact A9|]. intros h b Lh. apply B9. lia. }
      apply Nu. apply (proj1 (val_later p c t cnt rel false nu (S j) k ltac:(lia))).
      apply (taken_at p N c (rsO p c s2) (roO c s2) t cnt rel W Rt0 m y (cn m y) (rl m y) j e1 Hy0 Cy Rlj);
        [intros h Lh; apply Slot; lia|intros h Lh; apply Slot; lia|exact LjN| |exact Lke].
      rewrite F. exact Oj.
    - subst j. destruct (push_parts p c (firstn m T) (cn m y) (rl m y) false nu k e1 Oj) as (_ & Ie1 & _ & Pp).
      change (wrun p c (firstn m T) (cn m y) (rl m y) false nu k) with (pw m y k) in Ie1, Pp.
      destruct (WP m y k Hy Cy Lm (le_n _)) as (Rgp & Up & _).
      destruct (SameI k (sr s2 c) (rg_ (pw m y k))) as (E1 & _ & _).
      { intros h Lh. rewrite Rgp. symmetry. apply Rg. }
      fold i in E1. rewrite E1 in Ie1, Pp. apply lacks_kcv_of in Lke. cbn [fst psig] in Lke. unfold lacks_kcv in Lke. rewrite Ie1 in Lke.
      unfold lp, sig in Old.
      destruct i as [md xs gd|md xs gd v|md xs gd ex nw|f|] eqn:I9; try discriminate Ldk.
      + destruct (pkd y); try contradiction; discriminate Lke.
      + destruct (pkd y) as [|ys vs| |ys vs l o|] eqn:Ky9; try contradiction; try discriminate Lke.
        repeat (apply andb_true_iff in Lke; destruct Lke as [Lke ?]). destruct Pp as [P1 _]. rewrite P1, Up in Lke.
        assert (F : firstn m t = firstn m T) by (unfold t; rewrite firstn_firstn; f_equal; lia).
        rewrite <- F, take_cut in Lke. cbn [tyof is_cas icells] in Old.
        change (used_ (walk p c t cnt rel false nu k)) with (used_ w) in Lke.
        unfold cut in Lke. unfold cs in Old. cbn [tyof icells] in Old.
        destruct (take t c (KCl (dd xs) true, opT md) (used_ w)) as [q|]; [|discriminate Lke].
        specialize (Old q eq_refl). destruct (Nat.ltb_spec q m); [lia|cbn in Lke; discriminate Lke].
    - assert (Xw : executes (ins p c k (rg_ (pw m y k))) (rg_ (pw m y k)) = true /\ ins p c k (rg_ (pw m y k)) = i).
      { destruct (WP m y k Hy Cy Lm (le_n _)) as (Rgp & _ & _).
        destruct (SameI k (sr s2 c) (rg_ (pw m y k))) as (E1 & E2 & _).
        { intros h Lh. rewrite Rgp. symmetry. apply Rg. }
        split; [rewrite E2; exact Xk|exact E1]. }
      destruct Xw as [Xw Iw].
      destruct (walk_push p c (firstn m T) (cn m y) (rl m y) false nu k) as (ek & Ek & _ & Eik).
      { exact Xw. }
      { change (wrun p c (firstn m T) (cn m y) (rl m y) false nu k) with (pw m y k). rewrite Iw. intros Qn. rewrite Qn in Ldk. discriminate. }
      destruct (push_parts p c (firstn m T) (cn m y) (rl m y) false nu k ek Ek) as (_ & _ & _ & Pp).
      change (wrun p c (firstn m T) (cn m y) (rl m y) false nu k) with (pw m y k) in Eik, Pp, Ek.
      change (wrun p c (firstn m T) (cn m y) (rl m y) false nu (S k)) with (pw m y (S k)) in Ek.
      rewrite Iw in Eik, Pp.
      assert (Ik : In ek (outs (pw m y j))).
      { apply (walk_mono p c (firstn m T) (cn m y) (rl m y) false nu (S k) j); [lia|].
        change (wrun p c (firstn m T) (cn m y) (rl m y) false nu (S k)) with (pw m y (S k)). rewrite Ek. left. reflexivity. }
      assert (Hp : happened ek = true).
      { apply Tied; [exact Ik|]. rewrite Eik. apply (tiedb_cells _ _ x); [exact Ix|exact Ce1]. }
      destruct (WP m y k Hy Cy Lm (le_n _)) as (_ & Up & _).
      assert (NoLp : elp ek = None).
      { unfold lp, sig in Old. unfold cs in Old.
        destruct i as [md xs gd|md xs gd v|md xs gd ex nw|f|] eqn:I9; try discriminate Ldk; destruct Pp as [P1 _];
          assert (F : firstn m t = firstn m T) by (unfold t; rewrite firstn_firstn; f_equal; lia);
          rewrite P1, Up, <- F, take_cut; change (used_ (walk p c t cnt rel false nu k)) with (used_ w);
          cbn [tyof is_cas icells] in Old; unfold cut.
        - destruct (take t c (KLd (dd xs), opT md) (used_ w)) as [q|]; [|reflexivity].
          specialize (Old q eq_refl). destruct (Nat.ltb_spec q m); [lia|reflexivity].
        - destruct (take t c (KCl (dd xs) true, opT md) (used_ w)) as [q|]; [|reflexivity].
          specialize (Old q eq_refl). destruct (Nat.ltb_spec q m); [lia|reflexivity]. }
      unfold happened in Hp. rewrite Eik, NoLp in Hp.
      destruct i; try discriminate Ldk; discriminate Hp. }
  (* the run has no guard() of its own *)
  assert (NoRunGuard : forall j, k0 <= j -> j < k -> isw p c (sr s2 c) j = false).
  { intros j A B. destruct (isw p c (sr s2 c) j) eqn:G; [|reflexivity]. exfalso.
    destruct (step_at p c s1 ext s2 Sx Owc j A B) as (pre & sa & ev_ & sb & post & E & _ & S_ & S2' & Cx & Spa).
    destruct (later_regs p c sa ev_ sb post s2 W S_ S2' Cx) as (Low & _ & _ & _). rewrite Spa in Low.
    assert (Ga : isw p c (sr sa c) j = true).
    { rewrite <- G. apply isw_ext. intros h Lh. symmetry. apply (SameI h). intros h' Lh'. symmetry. apply Low. lia. }
    assert (Sg : sg ev_ = true).
    { destruct (isw_fn _ _ _ _ Ga) as [Gi|Gi];
        (destruct S_ as [s9 c9 i9 H9 Ia9 Co9|s9 c9 md xs g H9 Co9|s9 c9 md xs g v H9 Co9|s9 c9 md xs g ex nw b9 H9 Co9 ok9|s9 c9 f H9|s9 c9 H9];
         cbn [sx] in Cx; subst c9; rewrite Spa in *;
         [subst i9; rewrite Gi in Ia9; discriminate|congruence|congruence|congruence|cbn [sg]; exact Ga|congruence]). }
    assert (Ie : In ev_ ext) by (rewrite E; apply in_or_app; right; left; reflexivity).
    destruct (Ow _ Ie) as [F _]. congruence. }
  (* the load step that is next *)
  assert (Xr : executes i (sr s2 c) = true) by exact Xk.
  assert (Gd : icond i (sr s2 c) = true).
  { unfold executes in Xr. destruct (isacc i) eqn:Ia; [exact Xr|]. destruct i; discriminate. }
  assert (Step : exists e3 s3, sstep p s2 e3 s3 /\ sx e3 = c /\ sk e3 = k /\ sg e3 = false /\
                   (exists f, sacc e3 = Some (cs, f)) /\ (forall c0, sp s3 c0 <= N) /\ (forall j, j < k -> sr s3 c j = sr s2 c j)).
  { assert (Le3 : forall c0, upd (sp s2) c (S k) c0 <= N).
    { intros c0. unfold upd. destruct (Nat.eqb_spec c0 c); [lia|apply Le2]. }
    assert (Keep3 : forall (a : val) j, j < k -> upd (sr s2) c (upd (sr s2 c) k a) c j = sr s2 c j).
    { intros a j Lj. unfold upd. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec j k); [lia|reflexivity]. }
    unfold cs, i in *. destruct (ins p c k (sr s2 c)) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:Ei; try discriminate Ldk;
      cbn [icond ieval fst] in Gd.
    - eexists; eexists. split; [exact (ss_ld p s2 c md xs g Ei Gd)|]. cbn [sx sk sg sacc sp sr].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [eexists; reflexivity|].
      split; [exact Le3|exact (Keep3 _)].
    - eexists; eexists. split; [exact (ss_cas p s2 c md xs g ex nw false Ei Gd)|]. cbn [sx sk sg sacc sp sr].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [eexists; reflexivity|].
      split; [exact Le3|exact (Keep3 _)]. }
  destruct Step as (e3 & s3 & S3 & Cx3 & Kx3 & Ng3 & (f3 & Sa3) & Le3 & Keep3).
  set (Adj := exists i', i' < k /\ isw p c (sr s2 c) i' = true /\ forall j, i' < j < k -> ~ evaluated p c (sr s2 c) j).
  assert (NB : ~ Adj -> forall ext2 g, steps p s3 ext2 g -> ~ between_walls p (sx e3) (sr g (sx e3)) (sk e3)).
  { intros NA_ ext2 g S4 [(i' & Li & Gi & Nbw) _]. apply NA_. rewrite Cx3, Kx3 in *.
    destruct (steps_mono p s3 ext2 g S4 c) as [_ K4].
    assert (A : forall j, j < k -> sr g c j = sr s2 c j).
    { intros j Lj. rewrite K4; [apply Keep3; exact Lj|].
      destruct (step_shape_ p s2 e3 s3 S3) as (_ & Ps3 & _). rewrite Ps3, Cx3, Nat.eqb_refl. fold k. lia. }
    assert (Am : forall h, h < k -> ins p c h (sr g c) = ins p c h (sr s2 c) /\
                 (evaluated p c (sr g c) h <-> evaluated p c (sr s2 c) h)).
    { intros h Lh. destruct (SameI h (sr s2 c) (sr g c) ltac:(intros j Lj; symmetry; apply A; lia)) as (E1 & E2 & _).
      split; [exact E1|]. unfold evaluated. rewrite E2, E1. reflexivity. }
    exists i'. split; [exact Li|].
    split; [rewrite <- Gi; symmetry; apply isw_ext; intros h Lh; exact (proj1 (Am h ltac:(lia)))|].
    intros j Lj Ev. apply (Nbw j Lj). apply (proj2 (Am j ltac:(lia))). exact Ev. }
  (* a guard() immediately before is a replayed one, and nothing of the execution's stands between *)
  assert (AdjFacts : Adj -> exists i', i' < k0 /\ i' < k /\ isw p c (sr s2 c) i' = true /\
              (forall j, i' < j < k -> ~ evaluated p c (sr s2 c) j) /\
              (forall j, i' < j < k -> forall e, In e (fin p N T c) -> eslot e <> j) /\
              (forall h, h <= k -> used_ (walk p c t cnt rel false nu h) = below tau (used_ (St p c T h))) /\
              (forall j, j < k -> sr s2 c j = rg_ (St p c T k) j)).
  { intros (i' & Li & Gi & Nbw). assert (Lk0_ : i' < k0).
    { destruct (le_lt_dec k0 i') as [G|]; [|assumption]. exfalso. rewrite (NoRunGuard i' G Li) in Gi. discriminate. }
    assert (NoE : forall j, i' < j -> j < k -> forall e, In e (fin p N T c) -> eslot e <> j).
    { intros j. induction j as [j IHj] using lt_wf_ind. intros Lij Ljk e He Em.
      assert (NoL : forall e9, In e9 (fin p N T c) -> k0 <= eslot e9 < j -> False).
      { intros e9 He9 B. exact (IHj (eslot e9) ltac:(lia) ltac:(lia) ltac:(lia) e9 He9 eq_refl). }
      destruct (State j ltac:(lia) ltac:(intros e9 He9 B; destruct (NoL e9 He9 B))) as [_ Rgs].
      destruct (ev_pushed p c T N e He) as (_ & Pu9 & _ & _). rewrite Em in Pu9.
      destruct (SameI j (rg_ (St p c T j)) (sr s2 c) ltac:(intros h Lh; symmetry; apply Rgs; exact Lh)) as (E1 & E2 & _).
      apply (Nbw j); [lia|]. unfold evaluated. unfold pushes in Pu9. apply andb_true_iff in Pu9. destruct Pu9 as [P1 P2].
      split; [rewrite E2; exact P1|]. rewrite E1. intros Q. rewrite Q in P2. discriminate. }
    destruct (State k (le_n _)) as [Bus Rgs].
    { intros e He B. exfalso. exact (NoE (eslot e) ltac:(lia) ltac:(lia) e He eq_refl). }
    exists i'. split; [exact Lk0_|]. split; [exact Li|]. split; [exact Gi|]. split; [exact Nbw|].
    split; [intros j [A B]; exact (NoE j A B)|]. split; [exact Bus|exact Rgs]. }
  (* a step of c at a slot below k, on the run's registers: the walk pushes there, and storage
     after it is what that evaluation gives *)
  assert (StepW : forall sa ev_ sb h, sstep p sa ev_ sb -> sx ev_ = c -> sp sa c = h -> h < k ->
     (forall h', h' < h -> sr sa c h' = sr s2 c h') -> sr sb c h = sr s2 c h ->
     executes (ins p c h (sr sa c)) (sr sa c) = true -> ins p c h (sr sa c) <> INop ->
     exists e, outs (walk p c t cnt rel false nu (S h)) = e :: outs (walk p c t cnt rel false nu h) /\
       eslot e = h /\ ei e = ins p c h (sr sa c) /\
       (forall x, In x (icells (ei e)) -> sm sb x = gives e x)).
  { intros sa ev_ sb h S_ Cx Spa Lh Low Atj Xa Nn.
    destruct (SameI h (sr sa c) (rg_ (walk p c t cnt rel false nu h))) as (I1 & I2 & I3).
    { intros h' Lh'. rewrite (WR h ltac:(lia) h' Lh'). apply Low. exact Lh'. }
    destruct (walk_push p c t cnt rel false nu h) as (e & Eo & Es & Eie).
    { change (wrun p c t cnt rel false nu h) with (walk p c t cnt rel false nu h). rewrite I2. exact Xa. }
    { change (wrun p c t cnt rel false nu h) with (walk p c t cnt rel false nu h). rewrite I1. exact Nn. }
    change (wrun p c t cnt rel false nu (S h)) with (walk p c t cnt rel false nu (S h)) in Eo.
    change (wrun p c t cnt rel false nu h) with (walk p c t cnt rel false nu h) in Eo, Eie.
    assert (Ei' : ei e = ins p c h (sr sa c)) by (rewrite Eie; exact I1).
    exists e. split; [exact Eo|]. split; [exact Es|]. split; [exact Ei'|].
    intros x Ix. rewrite Ei' in Ix.
    destruct (push_parts p c t cnt rel false nu h e Eo) as (_ & Ei & Xx & Pp).
    change (wrun p c t cnt rel false nu h) with (walk p c t cnt rel false nu h) in Ei, Xx, Pp.
    destruct (Slot h Lh) as (Tk & _ & Ro).
    destruct (SameI h (sr sa c) (sr s2 c)) as (J1 & J2 & _).
    { intros h' Lh'. apply Low. exact Lh'. }
    assert (Eok : is_cas (ins p c h (sr sa c)) = true -> eok e = vok (sr sb c h)).
    { intros Ic. rewrite Atj. rewrite <- (Ro ltac:(rewrite J1; exact Ic) ltac:(rewrite J2; exact Xa)).
      destruct (ins p c h (sr sa c)) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9; try discriminate Ic.
      apply (takes_eok p c (rsO p c s2) (roO c s2) t cnt rel h e md xs g ex nw Tk); [exact I1| |exact Eo].
      change (nur (rsO p c s2) (roO c s2)) with nu. rewrite I1 in I2. unfold executes, icond in I2, Xa. cbn in I2, Xa.
      rewrite I2. exact Xa. }
    pose proof (storage_gives p sa ev_ sb e x S_) as SG. cbv zeta in SG. rewrite !Cx in SG. rewrite !Spa in SG.
    apply SG; [exact Xa|exact Ei'|exact Ix| | |].
    - intros Ld. rewrite (takes_esym p c (rsO p c s2) (roO c s2) t cnt rel h e Tk Eo ltac:(rewrite Ei'; exact Ld)).
      unfold rsO, run_syms, reg_syms. rewrite J1, Atj. reflexivity.
    - intros md xs g v I9. rewrite I9 in I1. rewrite I1 in Pp. destruct Pp as (_ & Pv & _). rewrite Pv.
      rewrite I9 in I3. cbn [ieval] in I3. injection I3 as _ I3. rewrite I3. reflexivity.
    - intros md xs g ex nw I9. split; [|apply Eok; rewrite I9; reflexivity].
      rewrite I9 in I1. rewrite I1 in Pp.
      assert (Ev9 : evs e = projs (length (dd xs)) (nw (rg_ (walk p c t cnt rel false nu h)))).
      { assert (S9 : walk p c t cnt rel false nu (S h) = vstep p c t cnt rel false nu (walk p c t cnt rel false nu h) h)
          by apply wrun_S_nu.
        pose proof Eo as Eo8. rewrite S9 in Eo8.
        assert (X7 : executes (ICas md xs g ex nw) (rg_ (walk p c t cnt rel false nu h)) = true).
        { rewrite <- I1. rewrite I2. exact Xa. }
        destruct (walk p c t cnt rel false nu h) as [[r9 u9] o9]. unfold rg_, outs in *. cbn [fst snd] in *.
        unfold vstep in Eo8. rewrite I1, X7 in Eo8. cbn [negb snd] in Eo8. injection Eo8 as <-. reflexivity. }
      rewrite Ev9. rewrite I9 in I3. cbn [ieval] in I3. injection I3 as _ _ I3. rewrite I3. reflexivity. }
  (* a walk evaluation at a slot of the run: the run's step there, and what it stores *)
  assert (RunAt : forall j e, k0 <= j -> j < k ->
     outs (walk p c t cnt rel false nu (S j)) = e :: outs (walk p c t cnt rel false nu j) ->
     exists pre sa ev_ sb post, ext = pre ++ ev_ :: post /\ steps p s1 pre sa /\ sstep p sa ev_ sb /\ steps p sb post s2 /\ sx ev_ = c /\
       sp sa c = j /\ ei e = ins p c j (sr sa c) /\ executes (ins p c j (sr sa c)) (sr sa c) = true /\
       (forall x, In x (icells (ei e)) -> sm sb x = gives e x) /\
       (forall x, In x (icells (ei e)) -> stores e = true -> wev x ev_ = true)).
  { intros j e A B Eo.
    destruct (step_at p c s1 ext s2 Sx Owc j A B) as (pre & sa & ev_ & sb & post & E & Sp0 & S_ & S2' & Cx & Spa).
    destruct (later_regs p c sa ev_ sb post s2 W S_ S2' Cx) as (Low & Atj & Ins & Iev). rewrite Spa in Low, Atj, Ins, Iev.
    destruct (push_parts p c t cnt rel false nu j e Eo) as (_ & Ei & Xx & Pp).
    change (wrun p c t cnt rel false nu j) with (walk p c t cnt rel false nu j) in Ei, Xx, Pp.
    destruct (SameI j (sr sa c) (rg_ (walk p c t cnt rel false nu j))) as (I1 & I2 & I3).
    { intros h Lh. rewrite (WR j ltac:(lia) h Lh). symmetry. apply Low. exact Lh. }
    assert (Ei' : ei e = ins p c j (sr sa c)) by (rewrite Ei; exact I1).
    assert (Xa : executes (ins p c j (sr sa c)) (sr sa c) = true) by (rewrite <- I2, I1, <- Ei'; exact Xx).
    exists pre, sa, ev_, sb, post. split; [exact E|]. split; [exact Sp0|]. split; [exact S_|]. split; [exact S2'|]. split; [exact Cx|].
    split; [exact Spa|]. split; [exact Ei'|]. split; [exact Xa|].
    destruct (Slot j B) as (Tk & _ & Ro).
    assert (Eok : is_cas (ins p c j (sr sa c)) = true -> eok e = vok (sr sb c j)).
    { intros Ic. rewrite <- Atj. destruct (ins p c j (sr sa c)) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9; try discriminate Ic.
      rewrite <- (Ro ltac:(rewrite Ins; reflexivity) ltac:(rewrite Ins; unfold executes, icond; rewrite Iev; exact Xa)).
      apply (takes_eok p c (rsO p c s2) (roO c s2) t cnt rel j e md xs g ex nw Tk); [| |exact Eo].
      - exact I1.
      - unfold executes, icond in Xa. cbn in Xa. cbn [ieval] in I3. injection I3 as I3 _ _. exact (eq_trans I3 Xa). }
    assert (Sym : is_load (ins p c j (sr sa c)) = true -> esym e = reg_syms (ins p c j (sr sa c)) (sr sb c j)).
    { intros Ld. rewrite (takes_esym p c (rsO p c s2) (roO c s2) t cnt rel j e Tk Eo ltac:(rewrite Ei'; exact Ld)).
      unfold rsO, run_syms, reg_syms. rewrite Ins, Atj. reflexivity. }
    assert (Gv : forall x, In x (icells (ei e)) -> sm sb x = gives e x).
    { intros x Ix. rewrite Ei' in Ix.
      pose proof (storage_gives p sa ev_ sb e x S_) as SG. cbv zeta in SG. rewrite !Cx in SG. rewrite !Spa in SG.
      apply SG; [exact Xa|exact Ei'|exact Ix|exact Sym| |].
      - intros md xs g v I9. rewrite I9 in I1. rewrite I1 in Pp. destruct Pp as (_ & Pv & _). rewrite Pv.
        rewrite I9 in I3. cbn [ieval] in I3. injection I3 as _ I3. rewrite I3. reflexivity.
      - intros md xs g ex nw I9. rewrite I9 in I1. rewrite I1 in Pp.
        split; [|apply Eok; rewrite I9; reflexivity].
        assert (Ev9 : evs e = projs (length (dd xs)) (nw (rg_ (walk p c t cnt rel false nu j)))).
        { assert (S9 : walk p c t cnt rel false nu (S j) = vstep p c t cnt rel false nu (walk p c t cnt rel false nu j) j)
            by apply wrun_S_nu.
          rewrite S9 in Eo. unfold rg_, outs in *. destruct (walk p c t cnt rel false nu j) as [[r9 u9] o9].
          cbn [fst snd] in *. unfold vstep in Eo. rewrite ?I1 in Eo. rewrite ?I1 in Xx. rewrite ?Ei in Xx. rewrite ?I1 in Xx. rewrite Xx in Eo.
          cbn [negb snd] in Eo. injection Eo as <-. reflexivity. }
        rewrite Ev9. rewrite I9 in I3. cbn [ieval] in I3. injection I3 as _ _ I3. rewrite I3. reflexivity. }
    split; [exact Gv|]. intros x Ix Sto.
    rewrite Ei' in Ix. unfold stores in Sto. rewrite Ei' in Sto. unfold wev.
    assert (Sacc : sacc ev_ = Some (icells (ins p c j (sr sa c)), true)).
    { destruct S_ as [s9 c9 i9 H9 Ia9 Co9|s9 c9 md xs g H9 Co9|s9 c9 md xs g v H9 Co9|s9 c9 md xs g ex nw b9 H9 Co9 ok9|s9 c9 f H9|s9 c9 H9];
        cbn [sx] in Cx; subst c9; rewrite Spa in *.
      - unfold executes in Xa. rewrite <- H9 in Ia9, Co9. rewrite Ia9, Co9 in Xa. discriminate.
      - rewrite H9 in Sto. discriminate.
      - rewrite H9. reflexivity.
      - assert (Ic : is_cas (ins p c j (sr s9 c)) = true) by (rewrite H9; reflexivity).
        specialize (Eok Ic). rewrite H9 in Sto. rewrite Sto in Eok. cbn [sr] in Eok. unfold upd in Eok.
        rewrite !Nat.eqb_refl, vok_vd in Eok. cbn [sacc]. rewrite H9. cbn [tyof icells]. fold ok9 in Eok. rewrite <- Eok. reflexivity.
      - rewrite H9 in Ix. destruct Ix.
      - rewrite H9 in Ix. destruct Ix. }
    rewrite Sacc. apply memn_in. exact Ix. }
  (* the walk's evaluation that holds a store part the run has not taken in the replay *)
  assert (Wrote : forall z q9 x, In z (used_ w) -> nth_error t z = Some q9 -> In x cs ->
             match pkd q9 with KSt xs _ => In x xs | KCs xs _ _ ok => In x xs /\ ok = true | _ => False end ->
             (forall e, In e (fin p N T c) -> eslot e < k0 -> ~ In z (parts_of e)) ->
             exists j e, k0 <= j /\ j < k /\
               outs (walk p c t cnt rel false nu (S j)) = e :: outs (walk p c t cnt rel false nu j) /\
               In z (parts_of e) /\ esp e = Some z /\ stores e = true /\ In x (icells (ei e))).
  { intros z q9 x Iz Hz Ix Kz Nr. destruct (Held k z (le_n _) Iz) as (j & e & Lj & Eo & Pz).
    assert (K0j : k0 <= j).
    { destruct (le_lt_dec k0 j) as [|G]; [assumption|]. exfalso.
      destruct (State k0 ltac:(lia) (K02 k0 (le_n _))) as [Bus _].
      assert (In z (used_ (walk p c t cnt rel false nu (S j)))).
      { apply (walk_used p c (rsO p c s2) (roO c s2) t cnt rel (S j) z). exists e. split; [|exact Pz].
        unfold wT. change (nur (rsO p c s2) (roO c s2)) with nu. rewrite Eo. left. reflexivity. }
      rewrite (Bus (S j) ltac:(lia)) in H. unfold below in H. apply filter_In in H. destruct H as [H _].
      rewrite used_parts in H by exact Lk. apply in_flat_map in H. destruct H as (e8 & Ie8 & P8).
      pose proof (outs_slot p c T (S j) e8 Ie8) as Sl8.
      exact (Nr e8 (in_fin p N T c (S j) e8 ltac:(pose proof (Le2 c); lia) Ie8) ltac:(lia) P8). }
    exists j, e. split; [exact K0j|]. split; [exact Lj|]. split; [exact Eo|]. split; [exact Pz|].
    destruct (push_parts p c t cnt rel false nu j e Eo) as (_ & Ei & Xx & Pp).
    change (wrun p c t cnt rel false nu j) with (walk p c t cnt rel false nu j) in Ei, Xx, Pp.
    assert (Sg : forall s0 u, take t c s0 u = Some z -> same_kcv (pkd q9) (fst s0) = true).
    { intros s0 u H. destruct (take_spec _ _ _ _ _ H) as (q8 & Hq8 & _ & S8 & _). rewrite Hz in Hq8. injection Hq8 as <-. apply samesig_kcv in S8. exact S8. }
    unfold parts_of in Pz. apply in_app_iff in Pz.
    destruct (ins p c j (rg_ (walk p c t cnt rel false nu j))) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9.
    - exfalso. destruct Pp as [H1 H2]. rewrite H2 in Pz. destruct Pz as [[]|Pz].
      destruct (elp e) as [l|] eqn:El; [|destruct Pz]. destruct Pz as [<-|[]]. symmetry in H1. apply Sg in H1.
      destruct (pkd q9); cbn in H1, Kz; congruence || contradiction.
    - destruct Pp as (H1 & H2 & H3). rewrite H1 in Pz. destruct Pz as [Pz|[]].
      destruct (esp e) as [s9|] eqn:Es; [|destruct Pz]. destruct Pz as [<-|[]]. symmetry in H3. apply Sg in H3.
      split; [reflexivity|]. split; [unfold stores; rewrite Ei; reflexivity|]. rewrite Ei. cbn [tyof icells].
      destruct (pkd q9) as [|ys vs| |ys vs l o|]; cbn in H3; try discriminate. apply andb_true_iff in H3.
      destruct H3 as [H3 _]. apply lst_eqb_eq in H3. rewrite <- H3. exact Kz.
    - destruct Pp as [H1 H2].
      assert (Es : esp e = Some z).
      { destruct Pz as [Pz|Pz]; [destruct (esp e) as [s9|]; [destruct Pz as [<-|[]]; reflexivity|destruct Pz]|].
        exfalso. destruct (elp e) as [l|] eqn:El; [|destruct Pz]. destruct Pz as [<-|[]]. symmetry in H1. apply Sg in H1.
        destruct (pkd q9); cbn in H1, Kz; congruence || contradiction. }
      split; [exact Es|]. destruct (H2 _ Es) as (l & o & El & So).
      destruct (storeof_spec _ _ _ _ _ So) as (a0 & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r, Hz in Ha.
      injection Ha as <-. rewrite Ka in Kz. destruct Kz as [Ky Ko].
      assert (Ok : eok e = true).
      { assert (S9 : walk p c t cnt rel false nu (S j) = vstep p c t cnt rel false nu (walk p c t cnt rel false nu j) j)
          by apply wrun_S_nu.
        rewrite S9 in Eo. destruct (walk p c t cnt rel false nu j) as [[r9 u9] o9] eqn:Wk. unfold rg_ in I9, Xx.
        cbn [fst] in I9, Xx. unfold vstep, outs in Eo. cbn [snd] in Eo. rewrite ?Ei in Xx. rewrite ?I9 in Xx.
        rewrite ?I9 in Eo. rewrite Xx in Eo. cbn [negb] in Eo. rewrite ?I9 in Eo. cbn [snd] in Eo. injection Eo as Ee.
        rewrite <- Ee in El |- *. cbn [elp eok] in El |- *. rewrite El, So. exact Ko. }
      split; [unfold stores; rewrite Ei; exact Ok|]. rewrite Ei. cbn [tyof icells].
      assert (Sl : same_kcv (KCl ys true) (KCl (dd xs) true) = true).
      { rewrite H1 in El. symmetry in El. rewrite <- H1 in El.
        destruct (run_linked p N _ Rt0 z q9 ys vs l o Hz Ka) as (q8 & w9 & Hq8 & _ & K8).
        rewrite H1 in El. destruct (take_spec _ _ _ _ _ (eq_sym El)) as (q7 & Hq7 & _ & S7 & _).
        rewrite Hq8 in Hq7. injection Hq7 as <-. apply samesig_kcv in S7. cbn [fst] in S7. rewrite K8 in S7. exact S7. }
      cbn in Sl. apply lst_eqb_eq in Sl. rewrite <- Sl. exact Ky.
    - exfalso. destruct Pp as [H1 H2]. rewrite H1 in Pz. destruct Pz as [Pz|[]].
      destruct (esp e) as [s9|] eqn:Es; [|destruct Pz]. destruct Pz as [<-|[]]. symmetry in H2. apply Sg in H2.
      destruct (pkd q9); cbn in H2, Kz; congruence || contradiction.
    - destruct Pp. }
  (* what follows from a part the walk takes at the load slot *)
  assert (PartCase : forall q, lp = Some q -> raced p N \/ forall x, In x cs -> osym t (partobs t q) x = sm s2 x).
  { intros q Elp. unfold lp in Elp.
    destruct (take_spec _ _ _ _ _ Elp) as (yq & Hyq & Cyq & Sgq & Nq).
    destruct (Lkn q yq Hyq) as [HqT Lq].
    assert (Kq : (exists ys, pkd yq = KLd ys /\ cs = ys) \/ (exists ys wl, pkd yq = KCl ys wl /\ cs = ys)).
    { unfold sig in Sgq. unfold cs, i in *. destruct (ins p c k (sr s2 c)) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:Ei;
        try discriminate Ldk; cbn [tyof is_cas icells] in Sgq |- *.
      - left. apply samesig_kcv in Sgq; cbn [fst] in Sgq; revert Sgq; destruct (pkd yq) as [ys| | | |]; intros Sgq; cbn in Sgq; try discriminate. apply lst_eqb_eq in Sgq. eauto.
      - right. apply samesig_kcv in Sgq; cbn [fst] in Sgq; revert Sgq; destruct (pkd yq) as [| |ys wl| |]; intros Sgq; cbn in Sgq; try discriminate. apply lst_eqb_eq in Sgq. eauto. }
    destruct (fin_part p N T c q yq Fin Lc HqT Cyq) as (em & Iem & Pem).
    destruct (part_kinds p N T c em R Iem) as [Kl Ks].
    assert (Elm : elp em = Some q /\ is_load (ei em) = true).
    { unfold parts_of in Pem. apply in_app_iff in Pem. destruct Pem as [Pz|Pz].
      - exfalso. destruct (esp em) as [z|]; [|destruct Pz]. destruct Pz as [<-|[]].
        destruct (Ks _ eq_refl) as (q8 & Hq8 & _ & M). rewrite HqT in Hq8. injection Hq8 as <-.
        destruct Kq as [(ys & K9 & _)|(ys & wl & K9 & _)]; rewrite K9 in M; exact M.
      - destruct (elp em) as [z|] eqn:Ez; [|destruct Pz]. destruct Pz as [<-|[]].
        destruct (Kl _ eq_refl) as (_ & _ & _ & _ & Ld). auto. }
    destruct Elm as [Elm Ldm].
    destruct (mk_acc p N T Fin c em Lc Iem ltac:(destruct (ei em); cbn in Ldm |- *; congruence)) as (a & Ia & Ca & Sa & Fa).
    assert (Aq : aid a = q) by (unfold first_part in Fa; rewrite Elm in Fa; congruence).
    assert (Ard : areads a = partobs T q).
    { destruct (acc_of p N T a Ia) as (e8 & [_ Ie8] & Mk8). rewrite Ca in Ie8, Mk8.
      change (outs (St p c T N)) with (fin p N T c) in Ie8.
      destruct (fields T _ _ _ Mk8) as (_ & _ & _ & Sl8 & Rd8 & _).
      assert (e8 = em) by (apply (outs_one p c T N e8 em Ie8 Iem); congruence). subst e8. rewrite Elm in Rd8. exact Rd8. }
    assert (NmL : ~ In (NA a) L).
    { intros Im. pose proof (NodeLt _ Im Ca) as H. cbn [nk] in H.
      apply Nq. exact (Used0 em q Iem ltac:(lia) ltac:(unfold parts_of; rewrite Elm; apply in_or_app; right; left; reflexivity) Lq). }
    assert (Eq0 : partobs t q = partobs T q) by (unfold partobs; rewrite Hyq, HqT; reflexivity).
    assert (ObsLt : forall y w9, obsat (partobs T q) y = Some w9 -> w9 < q).
    { intros y w9 H. unfold partobs in H. rewrite HqT in H.
      destruct Kq as [(ys & K9 & _)|(ys & wl & K9 & _)];
        [exact (obs_lt p N T q yq ys y w9 R HqT (or_introl K9) H)
        |exact (obs_lt p N T q yq ys y w9 R HqT (or_intror (ex_intro _ wl K9)) H)]. }
    assert (Osym : forall x, osym t (partobs t q) x = osym T (areads a) x).
    { intros x. rewrite Ard, Eq0. transitivity (osym (t ++ skipn tau T) (partobs T q) x).
      - symmetry. apply osym_prefix_. intros y w9 H. pose proof (ObsLt y w9 H). rewrite Lt0. lia.
      - unfold t. rewrite firstn_skipn. reflexivity. }
    assert (Reads : forall x, In x cs -> reads a x).
    { intros x Ix. unfold reads. rewrite Ard. unfold partobs. rewrite HqT.
      destruct Kq as [(ys & K9 & E9)|(ys & wl & K9 & E9)].
      - rewrite (load_cells p N T R q yq ys HqT (or_introl K9)). rewrite <- E9. exact Ix.
      - rewrite (load_cells p N T R q yq ys HqT (or_intror (ex_intro _ wl K9))). rewrite <- E9. exact Ix. }
    assert (Older : forall m, m < q -> forall q8, lp = Some q8 -> m < q8).
    { intros m Lm q8 H. unfold lp in H. congruence. }
    assert (Ix_tc : forall x, In x cs -> In x (tcells (accs p N T))).
    { intros x Ix. exact (wf_rc _ _ (accs_awf p N T R Fin) a x Ia (Reads x Ix)). }
    apply all_or. intros x Ix. rewrite Osym.
    pose proof (proj2 (proj2 Ad)) as Ord.
    destruct (orig_spec p N T wo W Ad x (Ix_tc x Ix) a Ia (Reads x Ix)) as [Vo So].
    destruct (last_split (wev x) ext) as [NoW|(m1 & ew & m2 & El & We & After)].
    - (* the run's own steps do not write x *)
      assert (NoWr : forall z q9, In z (used_ w) -> nth_error t z = Some q9 ->
                match pkd q9 with KSt xs _ => In x xs | KCs xs _ _ ok => In x xs /\ ok = true | _ => False end ->
                (forall e, In e (fin p N T c) -> eslot e < k0 -> ~ In z (parts_of e)) -> False).
      { intros z q9 Iz Hz Kz Nr. destruct (Wrote z q9 x Iz Hz Ix Kz Nr) as (j & e & A & B & Eo & _ & _ & Sto & Ice).
        destruct (RunAt j e A B Eo) as (pre & sa & ev_ & sb & post & E & _ & _ & _ & _ & _ & _ & _ & _ & Wv).
        assert (In ev_ ext) by (rewrite E; apply in_or_app; right; left; reflexivity).
        specialize (Wv x Ice Sto). rewrite (NoW _ H) in Wv. discriminate. }
      assert (Own9 : forall s0 d, orig T (obsat (areads a) x) x = Some s0 -> In d (accs p N T) ->
                 In (x, s0) (awrites d) -> actx d = actx a -> In (NA d) L).
      { intros s0 d Oq Id Wd Cd.
        destruct (obsat (areads a) x) as [w0|] eqn:Ob; [|discriminate Oq].
        destruct So as [Iw [_ Sh]]. rewrite Oq in Sh. destruct Sh as (_ & Re0 & _).
        assert (Lw0 : w0 < q) by (apply (ObsLt x w0); rewrite <- Ard; exact Ob).
        assert (Ls0 : s0 <= w0) by exact (orig_le p N T wo W Ad x (Ix_tc x Ix) (S (length T)) w0 s0 Iw Oq).
        destruct (acc_of p N T d Id) as (ed & [_ Ied] & Mkd). rewrite Cd, Ca in Ied, Mkd.
        change (outs (St p c T N)) with (fin p N T c) in Ied.
        destruct (fields T _ _ _ Mkd) as (Isd & _ & _ & Sld & _ & Wrd & _). rewrite Wrd in Wd.
        destruct (esp ed) as [s9|] eqn:Esd; [|destruct Wd]. apply in_map_iff in Wd. destruct Wd as (z9 & Ez9 & Iz9).
        injection Ez9 as -> ->. destruct (part_kinds p N T c ed R Ied) as [_ Ksd]. destruct (Ksd _ Esd) as (q9 & Hq9 & Cq9 & M).
        assert (Kz : match pkd q9 with KSt xs _ => In x xs | KCs xs _ _ ok => In x xs /\ ok = true | _ => False end).
        { unfold real in Re0. rewrite Hq9 in Re0. destruct (pkd q9) as [|ys vs| |ys vs l o|f]; try contradiction.
          - destruct M as (-> & _). exact Iz9.
          - destruct M as (-> & _). split; [exact Iz9|exact Re0].
          - discriminate Re0. }
        assert (Hz9 : nth_error t s0 = Some q9).
        { unfold t. rewrite nth_error_firstn. destruct (Nat.ltb_spec s0 tau); [exact Hq9|lia]. }
        destruct (lt_dec (eslot ed) k0) as [Lr|Gr]; [exact (InL d ed Id (eq_trans Cd Ca) Ied Isd Sld Lr)|]. exfalso.
        assert (NrD : forall e, In e (fin p N T c) -> eslot e < k0 -> ~ In s0 (parts_of e)).
        { intros e He Le9 Pz. assert (e = ed) by (apply (one p N T R c e ed s0 He Ied Pz); apply sp_in; exact Esd). subst e. lia. }
        assert (Us : In s0 (used_ w)).
        { apply (Before s0 q9 x Hq9 Cq9 ltac:(lia) Ix).
          - destruct (pkd q9); try contradiction; [exact Kz|exact (proj1 Kz)].
          - apply Older. lia. }
        exact (NoWr s0 q9 Us Hz9 Kz NrD). }
      assert (NotAdj : ~ Adj).
      { intros Ha. destruct (AdjFacts Ha) as (i' & Li0 & Li & Gi & _ & NoE & Bus & Rgs).
        assert (Ek : exists ek, In ek (fin p N T c) /\ eslot ek = k /\ In q (parts_of ek)).
        { destruct (SameI k (rg_ (St p c T k)) (sr s2 c) ltac:(intros h Lh; symmetry; apply Rgs; exact Lh)) as (E1 & E2 & _).
          destruct (walk_push p c T [] [] true nuact k) as (ek & Eg & Es8 & _).
          { change (wrun p c T [] [] true nuact k) with (St p c T k). rewrite <- E2. exact Xr. }
          { change (wrun p c T [] [] true nuact k) with (St p c T k). rewrite <- E1. intros Qn. fold i in Qn. rewrite Qn in Ldk. discriminate. }
          destruct (push_parts p c T [] [] true nuact k ek Eg) as (_ & _ & _ & Pp).
          change (wrun p c T [] [] true nuact (S k)) with (St p c T (S k)) in Eg.
          change (wrun p c T [] [] true nuact k) with (St p c T k) in Pp.
          exists ek. split; [apply (in_fin p N T c (S k)); [lia|rewrite Eg; left; reflexivity]|]. split; [exact Es8|].
          assert (Tk : take T c sig (used_ (St p c T k)) = Some q).
          { unfold w in Elp. rewrite (Bus k (le_n _)) in Elp. unfold t in Elp. rewrite take_cut in Elp. unfold cut in Elp.
            destruct (take T c sig (used_ (St p c T k))) as [q8|]; [|discriminate]. destruct (q8 <? tau); [exact Elp|discriminate]. }
          unfold parts_of. apply in_or_app. right. unfold sig in Tk. rewrite <- E1 in Pp. fold i in Pp.
          destruct i as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9; try discriminate Ldk; destruct Pp as [P1 _];
            cbn [tyof is_cas icells] in Tk; unfold cs in Tk; cbn [tyof icells] in Tk; rewrite P1, Tk; left; reflexivity. }
        destruct Ek as (ek & Iek & Sek & Pek). assert (ek = em) by (exact (one p N T R c ek em q Iek Iem Pek Pem)). subst ek.
        assert (Bh : below_hole p N T tau c k).
        { assert (Ig : isw p c (rf p N T c) i' = true).
          { rewrite <- Gi. symmetry. apply isw_ext. intros h9 Lh9.
            destruct (SameI h9 (rg_ (St p c T k)) (sr s2 c) ltac:(intros h Lh; symmetry; apply Rgs; lia)) as (E1 & _ & _).
            rewrite E1. unfold rf. apply (W c h9).
            intros h Lh. rewrite (rg_stable p c T h k), (rg_stable p c T h N) by (pose proof (Le2 c); lia). reflexivity. }
          destruct (guard_eval p N T W Fin c i' ltac:(pose proof (Le2 c); lia) Ig) as (gg & qg & Gg & Sg9).
          assert (Lg9 : qg < q).
          { apply (guard_before p N T W R Fin c gg qg em q Gg Iem); [|lia|apply lp_in; exact Elm].
            destruct (ei em); try discriminate Ldm; reflexivity. }
          intros e He Le9. assert (Le8 : eslot e <= i').
          { destruct (le_lt_dec (eslot e) i') as [|G]; [assumption|]. exfalso. exact (NoE (eslot e) ltac:(lia) e He eq_refl). }
          destruct (Nat.eq_dec (eslot e) i') as [Ei8|Ne8].
          - assert (e = gg) by (apply (outs_one p c T N e gg He (proj1 Gg)); congruence). subst e.
            apply (complete_gd p N T wo W Ad tau c gg qg Gg). lia.
          - apply (complete_before p N T wo W Ad tau c gg qg e Gg He); lia. }
        apply NmL. apply MemA. split; [exact Ia|]. split; [lia|]. rewrite Ca, Sa, Sek. exact Bh. }
      destruct (read_or_race p N T wo W Cf Ad tau Mb L sl s K Re (conj Sm0 (conj Ps Rs9)) Ma MemA Hcf a x Ia
                  ltac:(lia) NmL (Reads x Ix) Own9 (Rv ++ ext) s2 e3 s3 cs f3
                  (steps_app p s Rv s1 ext s2 S1 Sx)) as [Q|Q].
      + intros e0 He0. apply in_app_iff in He0. destruct He0 as [He0|He0]; [exact (proj1 (Own _ He0))|exact (proj1 (Ow _ He0))].
      + intros e0 He0 Ce0. apply in_app_iff in He0. destruct He0 as [He0|He0]; [destruct (Own _ He0); congruence|exact (NoW _ He0)].
      + exact S3.
      + congruence.
      + exact Ng3.
      + exact Sa3.
      + exact Ix.
      + exact Le3.
      + exact (NB NotAdj).
      + right. symmetry. exact Q.
      + left. exact Q.
    - (* the run wrote x, last at this slot *)
      right.
      rewrite El in Sx. destruct (steps_split p s1 m1 ew m2 s2 Sx) as (sa & sb & S1a & S_ & S2').
      assert (Iw : In ew ext) by (rewrite El; apply in_or_app; right; left; reflexivity).
      assert (Cw : sx ew = c) by (apply Ow; exact Iw).
      set (j := sp sa c).
      assert (Jr : k0 <= j /\ j < k).
      { destruct (steps_mono p s1 m1 sa S1a c) as [A _]. split; [exact A|].
        destruct (steps_mono p sb m2 s2 S2' c) as [B _]. destruct (step_shape_ p sa ew sb S_) as (_ & Ps9 & _).
        rewrite Ps9, Cw, Nat.eqb_refl in B. fold j k in B. lia. }
      destruct Jr as [K0j Ljk].
      destruct (later_regs p c sa ew sb m2 s2 W S_ S2' Cw) as (Low & _ & Ins & Iev). fold j in Low, Ins, Iev.
      assert (Wx : exists xs9, sacc ew = Some (xs9, true) /\ In x xs9).
      { unfold wev in We. destruct (sacc ew) as [(xs9, [|])|]; try discriminate. exists xs9. split; [reflexivity|apply memn_in; exact We]. }
      destruct Wx as (xs9 & Sac & Ixw).
      assert (Wi : executes (ins p c j (sr sa c)) (sr sa c) = true /\ isacc (ins p c j (sr sa c)) = true /\ In x (icells (ins p c j (sr sa c)))).
      { unfold j. rewrite <- Cw.
        destruct S_ as [s9 c9 i9 H9 Ia9 Co9|s9 c9 md xs g H9 Co9|s9 c9 md xs g v H9 Co9|s9 c9 md xs g ex nw b9 H9 Co9 ok9|s9 c9 f H9|s9 c9 H9];
          cbn [sx]; cbn [sacc] in Sac; try discriminate Sac.
        - assert (xs9 = dd xs) by congruence. subst xs9. rewrite H9. unfold executes, icond. cbn. auto.
        - assert (xs9 = dd xs) by congruence. subst xs9. rewrite H9. unfold executes, icond. cbn. auto. }
      destruct Wi as (Xj & Aj & Ixj).
      assert (Xw : executes (ins p c j (rg_ (walk p c t cnt rel false nu j))) (rg_ (walk p c t cnt rel false nu j)) = true /\
                   ins p c j (rg_ (walk p c t cnt rel false nu j)) = ins p c j (sr sa c)).
      { destruct (SameI j (sr sa c) (rg_ (walk p c t cnt rel false nu j))) as (E1 & E2 & _).
        { intros h Lh. rewrite (WR j ltac:(lia) h Lh). symmetry. apply Low. exact Lh. }
        split; [rewrite E2; exact Xj|exact E1]. }
      destruct Xw as [Xw Iw9].
      destruct (walk_push p c t cnt rel false nu j) as (e & Eo & _ & Eie).
      { exact Xw. }
      { change (wrun p c t cnt rel false nu j) with (walk p c t cnt rel false nu j). rewrite Iw9. intros Qn. rewrite Qn in Aj. discriminate. }
      change (wrun p c t cnt rel false nu (S j)) with (walk p c t cnt rel false nu (S j)) in Eo.
      change (wrun p c t cnt rel false nu j) with (walk p c t cnt rel false nu j) in Eo, Eie. rewrite Iw9 in Eie.
      assert (Ice : In x (icells (ei e))) by (rewrite Eie; exact Ixj).
      (* storage holds what that evaluation gives *)
            assert (Gives : sm s2 x = gives e x /\ stores e = true).
      { assert (Same : sm sb x = gives e x).
        { pose proof (storage_gives p sa ew sb e x S_) as SG. cbv zeta in SG. rewrite !Cw in SG. fold j in SG.
          destruct (push_parts p c t cnt rel false nu j e Eo) as (_ & Ei & Xx & Pp).
          change (wrun p c t cnt rel false nu j) with (walk p c t cnt rel false nu j) in Ei, Xx, Pp.
          destruct (Slot j Ljk) as (Tk & _ & Ro).
          destruct (later_regs p c sa ew sb m2 s2 W S_ S2' Cw) as (_ & Atj & _ & _). fold j in Atj.
          assert (Eok : is_cas (ins p c j (sr sa c)) = true -> eok e = vok (sr sb c j)).
          { intros Ic. rewrite <- Atj. destruct (ins p c j (sr sa c)) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I8; try discriminate Ic.
            rewrite <- (Ro ltac:(rewrite Ins; reflexivity) ltac:(rewrite Ins; unfold executes, icond; rewrite Iev; exact Xj)).
            apply (takes_eok p c (rsO p c s2) (roO c s2) t cnt rel j e md xs g ex nw Tk); [exact Iw9| |exact Eo].
            unfold executes, icond in Xw. change (nur (rsO p c s2) (roO c s2)) with nu. rewrite Iw9 in Xw. exact Xw. }
          apply SG; [exact Xj|exact Eie|exact Ixj| | |].
          - intros Ld. rewrite (takes_esym p c (rsO p c s2) (roO c s2) t cnt rel j e Tk Eo ltac:(rewrite Eie; exact Ld)).
            unfold rsO, run_syms, reg_syms. rewrite Ins, Atj. reflexivity.
          - intros md xs g v I8. rewrite Iw9, I8 in Pp. destruct Pp as (_ & Pv & _). rewrite Pv.
            rewrite I8 in Iev. assert (R9 : ieval (ISt md xs g v) (rg_ (walk p c t cnt rel false nu j)) = ieval (ISt md xs g v) (sr sa c)).
            { destruct (SameI j (sr sa c) (rg_ (walk p c t cnt rel false nu j))) as (_ & _ & E3).
              { intros h Lh. rewrite (WR j ltac:(lia) h Lh). symmetry. apply Low. exact Lh. } rewrite I8 in E3. exact E3. }
            cbn [ieval] in R9. injection R9 as _ R9. rewrite R9. reflexivity.
          - intros md xs g ex nw I8. split; [|apply Eok; rewrite I8; reflexivity].
            assert (R9 : ieval (ICas md xs g ex nw) (rg_ (walk p c t cnt rel false nu j)) = ieval (ICas md xs g ex nw) (sr sa c)).
            { destruct (SameI j (sr sa c) (rg_ (walk p c t cnt rel false nu j))) as (_ & _ & E3).
              { intros h Lh. rewrite (WR j ltac:(lia) h Lh). symmetry. apply Low. exact Lh. } rewrite I8 in E3. exact E3. }
            cbn [ieval] in R9. injection R9 as _ _ R9.
            assert (Ev8 : evs e = projs (length (dd xs)) (nw (rg_ (walk p c t cnt rel false nu j)))).
            { assert (S8 : walk p c t cnt rel false nu (S j) = vstep p c t cnt rel false nu (walk p c t cnt rel false nu j) j)
                by apply wrun_S_nu.
              pose proof Eo as Eo8. rewrite S8 in Eo8. pose proof Iw9 as I7. rewrite I8 in I7. pose proof Xw as X7. rewrite I7 in X7.
              destruct (walk p c t cnt rel false nu j) as [[r9 u9] o9]. unfold rg_, outs in *. cbn [fst snd] in *.
              unfold vstep in Eo8. rewrite I7, X7 in Eo8. cbn [negb snd] in Eo8. injection Eo8 as <-. reflexivity. }
            rewrite Ev8, R9. reflexivity. }
        assert (Keepx : sm s2 x = sm sb x).
        { apply (steps_keep p sb m2 s2 x S2'). intros e0 He0. exact (After e0 He0). }
        split; [rewrite Keepx; exact Same|].
        unfold stores. rewrite Eie. destruct S_ as [s9 c9 i9 H9 Ia9 Co9|s9 c9 md xs g H9 Co9|s9 c9 md xs g v H9 Co9|s9 c9 md xs g ex nw b9 H9 Co9 ok9|s9 c9 f H9|s9 c9 H9];
          cbn [sx] in Cw; subst c9; cbn [sacc] in Sac; try discriminate Sac.
        - unfold j. rewrite H9. reflexivity.
        - unfold j. rewrite H9. injection Sac as _ Ok8.
          assert (Ic : is_cas (ins p c j (sr s9 c)) = true) by (unfold j; rewrite H9; reflexivity).
          destruct (Slot j Ljk) as (Tk & _ & Ro).
          destruct (later_regs p c s9 _ _ m2 s2 W (ss_cas p s9 c md xs g ex nw b9 H9 Co9) S2' eq_refl) as (_ & Atj & Ins8 & Iev8).
          fold j in Atj, Ins8, Iev8.
          assert (Eok : eok e = ok9).
          { rewrite (takes_eok p c (rsO p c s2) (roO c s2) t cnt rel j e md xs g ex nw Tk); [| | |exact Eo].
            - rewrite (Ro ltac:(rewrite Ins8; exact Ic) ltac:(rewrite Ins8; unfold executes, icond; rewrite Iev8; exact Xj)).
              rewrite Atj. cbn [sr]. unfold upd, j. rewrite !Nat.eqb_refl, vok_vd. reflexivity.
            - change (nur (rsO p c s2) (roO c s2)) with nu. rewrite Iw9. unfold j. exact H9.
            - change (nur (rsO p c s2) (roO c s2)) with nu. unfold executes, icond in Xw. rewrite Iw9 in Xw. unfold j in Xw |- *.
              rewrite H9 in Xw. exact Xw. }
          rewrite Eok. exact Ok8. }
      destruct Gives as [Sm2 Sto].
      (* its store part is before the part the slot takes: it is what the load observed *)
      destruct (push_parts p c t cnt rel false nu j e Eo) as (Ese & Eie2 & Xxe & Ppe).
      change (wrun p c t cnt rel false nu j) with (walk p c t cnt rel false nu j) in Eie2, Xxe, Ppe.
      assert (Ftm : forall m, m <= tau -> firstn m t = firstn m T).
      { intros m Lm. unfold t. rewrite firstn_firstn. f_equal. lia. }
      (* the slot at which a part not held by the replay is first lacked happens after what is tied *)
      assert (CutAt : forall m yk g, nth_error T m = Some yk -> pctx yk = c -> m < tau -> g <= k ->
                 forall e0, In e0 (outs (walk p c t cnt rel false nu g)) ->
                 In (trunc m e0) (outs (pw m yk g))).
      { intros m yk g Hy Cy Lm Lg e0 I0. destruct (WP m yk g Hy Cy Lm Lg) as (_ & _ & Os). rewrite Os. apply in_map. exact I0. }
      assert (Ie : In e (outs w)).
      { apply (walk_mono p c t cnt rel false nu (S j) k); [lia|].
        change (wrun p c t cnt rel false nu (S j)) with (walk p c t cnt rel false nu (S j)). rewrite Eo. left. reflexivity. }
      assert (Tq : exists s9, esp e = Some s9 /\ s9 < q).
      { assert (Nr : forall e0, In e0 (fin p N T c) -> eslot e0 < k0 -> ~ In q (parts_of e0)).
        { intros e0 He0 Le0 Pz. exact (Nq (Used0 e0 q He0 Le0 Pz Lq)). }
        assert (Acq : match pkd yq with KF _ => False | _ => True end).
        { destruct Kq as [(ys & K9 & _)|(ys & wl & K9 & _)]; rewrite K9; exact Logic.I. }
        pose proof (Early q yq HqT Cyq Lq Acq Nr) as C4.
        destruct (cond4_first _ _ _ C4) as (l1 & e1 & l2 & El4 & Lke & NoL4 & Hap).
        unfold perform in El4. change (snd (wrun p c (firstn q T) (cn q yq) (rl q yq) false nu N)) with (outs (pw q yq N)) in El4.
        assert (El2 : outs (pw q yq N) = rev l2 ++ e1 :: rev l1).
        { apply (f_equal (@rev _)) in El4. rewrite rev_involutive, rev_app_distr in El4. cbn [rev] in El4.
          rewrite <- app_assoc in El4. exact El4. }
        destruct (walk_split p c (firstn q T) (cn q yq) (rl q yq) false nu N _ _ _ El2) as (j9 & Lj9 & Oj & Rj).
        change (wrun p c (firstn q T) (cn q yq) (rl q yq) false nu) with (pw q yq) in Oj, Rj.
        assert (J9 : j9 = k).
        { destruct (lt_eq_lt_dec j9 k) as [[Q|Q]|Q]; [|exact Q|]; exfalso.
          - apply Nq. assert (Hyt : nth_error t q = Some yq) by exact Hyq.
            assert (Rlj : relied_ok p c (rsO p c s2) (roO c s2) t cnt rel j9 (cn q yq) (rl q yq)).
            { destruct (Rlo q yq HqT Cyq Lq) as [A9 B9]. split; [exact A9|]. intros h b Lh9. apply B9. lia. }
            unfold w. apply (proj1 (val_later p c t cnt rel false nu (S j9) k ltac:(lia))).
            apply (taken_at p N c (rsO p c s2) (roO c s2) t cnt rel W Rt0 q yq (cn q yq) (rl q yq) j9 e1 Hyt Cyq Rlj);
              [intros h Lh9; apply Slot; lia|intros h Lh9; apply Slot; lia|exact Lj9| |exact Lke].
            rewrite (Ftm q ltac:(lia)). exact Oj.
          - (* the evaluation at slot k lacks q, so it is not before the first one that does *)
            destruct (WP q yq k HqT Cyq Lq (le_n _)) as (Rgp & Up & _).
            destruct (SameI k (sr s2 c) (rg_ (pw q yq k))) as (E1 & E2 & _).
            { intros h Lh9. rewrite Rgp. symmetry. apply Rg. }
            fold i in E1.
            destruct (walk_push p c (firstn q T) (cn q yq) (rl q yq) false nu k) as (ek & Ek & _ & Eik).
            { change (wrun p c (firstn q T) (cn q yq) (rl q yq) false nu k) with (pw q yq k). rewrite E2. exact Xr. }
            { change (wrun p c (firstn q T) (cn q yq) (rl q yq) false nu k) with (pw q yq k). rewrite E1. intros Qn. rewrite Qn in Ldk. discriminate. }
            change (wrun p c (firstn q T) (cn q yq) (rl q yq) false nu (S k)) with (pw q yq (S k)) in Ek.
            change (wrun p c (firstn q T) (cn q yq) (rl q yq) false nu k) with (pw q yq k) in Ek, Eik. rewrite E1 in Eik.
            destruct (push_parts p c (firstn q T) (cn q yq) (rl q yq) false nu k ek Ek) as (_ & _ & _ & Pp).
            change (wrun p c (firstn q T) (cn q yq) (rl q yq) false nu k) with (pw q yq k) in Pp. rewrite E1 in Pp.
            assert (Iek : In ek (rev l1)).
            { rewrite Rj. apply (walk_mono p c (firstn q T) (cn q yq) (rl q yq) false nu (S k) j9); [lia|].
              change (wrun p c (firstn q T) (cn q yq) (rl q yq) false nu (S k)) with (pw q yq (S k)). rewrite Ek. left. reflexivity. }
            apply in_rev in Iek. pose proof (NoL4 ek Iek) as Nl.
            assert (Nl1 : elp ek = None).
            { destruct i as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9; try discriminate Ldk; destruct Pp as [P1 _];
                rewrite P1, Up, <- (Ftm q ltac:(lia)), take_cut;
                unfold lp, sig in Elp; cbn [is_cas] in Elp; unfold cs in Elp; cbn [tyof icells] in Elp;
                change (used_ (walk p c t cnt rel false nu k)) with (used_ w); rewrite Elp; unfold cut;
                rewrite Nat.ltb_irrefl; reflexivity. }
            pose proof (proj2 (andb_prop _ _ Sgq)) as Ty.
            unfold lacks, psig, lacks_kcv, sameops in Nl; cbn [fst snd] in Nl. rewrite Eik, Nl1 in Nl. apply samesig_kcv in Sgq. unfold sig in Sgq, Ty. unfold cs in Kq.
            destruct i as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9; try discriminate Ldk; cbn [tyof is_cas icells fst snd psig opT oty] in Sgq, Kq, Ty;
              cbn [isSome negb andb icells] in Nl;
              destruct Kq as [(ys & K7 & E7)|(ys & wl & K7 & E7)]; rewrite K7 in Nl, Sgq, Ty; cbn in Sgq; try discriminate Sgq;
              rewrite E7, lst_refl, Ty in Nl; discriminate Nl. }
        subst j9.
        assert (Itr : In (trunc q e) (outs (pw q yq k))).
        { apply (CutAt q yq k HqT Cyq Lq (le_n _)). exact Ie. }
        assert (Ce1 : In x (icells (ei e1))).
        { apply lacks_kcv_of in Lke. cbn [fst psig] in Lke. unfold lacks_kcv in Lke. destruct Kq as [(ys & K7 & E7)|(ys & wl & K7 & E7)]; rewrite K7 in Lke;
            destruct (ei e1); try discriminate Lke; apply andb_true_iff in Lke; destruct Lke as [_ Lke];
            apply lst_eqb_eq in Lke; rewrite Lke, <- E7; exact Ix. }
        assert (Hp : happened (trunc q e) = true).
        { apply Hap.
          - apply in_rev. rewrite Rj. exact Itr.
          - apply (tiedb_cells _ _ x); [change (ei (trunc q e)) with (ei e); exact Ice|exact Ce1]. }
        unfold happened, trunc in Hp. cbn [ei elp esp eok] in Hp. unfold stores in Sto.
        destruct (ei e) as [md xs g|md xs g v|md xs g ex nw|f|]; try discriminate Sto.
        - destruct (esp e) as [s9|]; [|discriminate Hp]. unfold cut in Hp. destruct (Nat.ltb_spec s9 q); [|discriminate Hp]. eauto.
        - rewrite Sto in Hp. cbn [negb] in Hp. rewrite orb_false_r in Hp. apply andb_true_iff in Hp. destruct Hp as [_ Hp].
          destruct (esp e) as [s9|]; [|discriminate Hp]. unfold cut in Hp. destruct (Nat.ltb_spec s9 q); [|discriminate Hp]. eauto. }
      destruct Tq as (s9 & Es9 & Ls9).
      assert (P9 : In s9 (parts_of e)) by (apply sp_in; exact Es9).
      assert (L9 : s9 < tau) by lia.
      (* no replayed evaluation holds it *)
      assert (Nr9 : forall e0, In e0 (fin p N T c) -> eslot e0 < k0 -> ~ In s9 (parts_of e0)).
      { intros e0 He0 Le0 Pz.
        assert (U0 : In s9 (used_ (walk p c t cnt rel false nu k0))).
        { destruct (State k0 ltac:(lia) (K02 k0 (le_n _))) as [Bus _]. rewrite (Bus k0 (le_n _)). unfold below.
          apply filter_In. split; [|apply Nat.ltb_lt; exact L9]. rewrite used_parts by exact Lk. apply in_flat_map.
          exists e0. split; [|exact Pz]. destruct (ev_pushed p c T N e0 He0) as (_ & _ & Eo0 & _).
          apply (outs_mono p c T (S (eslot e0)) k0); [lia|]. rewrite Eo0. left. reflexivity. }
        assert (Uj : In s9 (used_ (walk p c t cnt rel false nu j)))
          by exact (proj1 (val_later p c t cnt rel false nu k0 j K0j) s9 U0).
        destruct (walk_slot p c (rsO p c s2) (roO c s2) t cnt rel j) as [[Eo9 _]|(e9 & Eo9 & _ & _ & _ & Fr9 & _)];
          unfold wT in Eo9; change (nur (rsO p c s2) (roO c s2)) with nu in Eo9.
        - rewrite Eo in Eo9. apply (f_equal (@length _)) in Eo9. cbn in Eo9. lia.
        - rewrite Eo in Eo9. injection Eo9 as <-. unfold wT in Fr9. change (nur (rsO p c s2) (roO c s2)) with nu in Fr9.
          exact (Fr9 s9 P9 Uj). }
      (* the store part, and its values *)
      assert (Ys : exists y9, nth_error T s9 = Some y9 /\ pctx y9 = c /\
                   match pkd y9 with KSt xs vs => xs = icells (ei e) /\ vs = evs e /\ oty (pop y9) = tyof (ei e)
                                | KCs xs _ l ok => xs = icells (ei e) /\ elp e = Some l /\ ok = eok e
                                | _ => False end).
      { assert (Sg9 : forall s0 u, take t c s0 u = Some s9 -> exists y9, nth_error T s9 = Some y9 /\ pctx y9 = c /\ samesig (psig y9) s0 = true).
        { intros s0 u H. destruct (take_spec _ _ _ _ _ H) as (y9 & Hy9 & Cy9 & Sg7 & _).
          destruct (Lkn _ _ Hy9) as [Hy9T _]. eauto. }
        unfold stores in Sto.
        destruct (ins p c j (rg_ (walk p c t cnt rel false nu j))) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9;
          rewrite Eie2 in Sto |- *; try discriminate Sto; cbn [tyof icells].
        - destruct Ppe as (_ & _ & H3). rewrite Es9 in H3. symmetry in H3. destruct (Sg9 _ _ H3) as (y9 & Hy9 & Cy9 & Sg7).
          exists y9. split; [exact Hy9|]. split; [exact Cy9|]. pose proof (proj2 (andb_prop _ _ Sg7)) as Ty. cbn [fst snd psig opT oty] in Ty.
          apply samesig_kcv in Sg7; cbn [fst] in Sg7; revert Sg7 Ty; destruct (pkd y9) as [|ys vs| | |]; intros Sg7 Ty; cbn in Sg7; try discriminate.
          apply andb_true_iff in Sg7. destruct Sg7 as [Sg7 Sg6]. apply lst_eqb_eq in Sg7, Sg6. apply Nat.eqb_eq in Ty. auto.
        - destruct Ppe as [H1 H2]. destruct (H2 _ Es9) as (l & o & El9 & Sf9).
          destruct (storeof_spec _ _ _ _ _ Sf9) as (y9 & ys & vs & Hy9 & _ & Ka). rewrite Nat.sub_0_r in Hy9.
          destruct (Lkn _ _ Hy9) as [Hy9T _]. exists y9. split; [exact Hy9T|].
          destruct (run_linked p N _ Rt0 s9 y9 ys vs l o Hy9 Ka) as (q8 & w9 & Hq8 & Cq8 & K8).
          rewrite H1 in El9. destruct (take_spec _ _ _ _ _ El9) as (q7 & Hq7 & Cq7 & S7 & _).
          rewrite Hq8 in Hq7. injection Hq7 as <-. split; [congruence|]. rewrite Ka.
          apply samesig_kcv in S7. cbn [fst] in S7. rewrite K8 in S7. cbn in S7. apply lst_eqb_eq in S7. split; [exact S7|]. split; [rewrite H1; exact El9|].
          assert (Ok : eok e = o).
          { assert (S8 : walk p c t cnt rel false nu (S j) = vstep p c t cnt rel false nu (walk p c t cnt rel false nu j) j)
              by apply wrun_S_nu.
            pose proof Eo as Eo8. rewrite S8 in Eo8. pose proof H1 as H7. pose proof Xxe as X7.
            rewrite Eie2 in X7.
            destruct (walk p c t cnt rel false nu j) as [[r9 u9] o9]. unfold rg_, used_, outs in *. cbn [fst snd] in *.
            unfold vstep in Eo8. rewrite I9, X7 in Eo8. cbn [negb snd icells] in Eo8. injection Eo8 as Ee.
            rewrite <- Ee. cbn [eok]. rewrite ?El9, Sf9. reflexivity. }
          symmetry. exact Ok. }
      destruct Ys as (y9 & Hy9 & Cy9 & My).
      assert (Ll : forall ys vs l o, pkd y9 = KCs ys vs l o -> l < s9).
      { intros ys vs l o Ky.
        assert (Rp : run p N (firstn (S s9) T)).
        { apply (run_prefix p N _ (skipn (S s9) T)). rewrite firstn_skipn. exact R. }
        assert (H9 : nth_error (firstn (S s9) T) s9 = Some y9).
        { rewrite nth_error_firstn. destruct (Nat.ltb_spec s9 (S s9)); [exact Hy9|lia]. }
        destruct (run_linked p N _ Rp s9 y9 ys vs l o H9 Ky) as (q8 & w9 & Hq8 & _ & K8).
        rewrite nth_error_firstn in Hq8. destruct (Nat.ltb_spec l (S s9)) as [Lt9|]; [|discriminate].
        destruct (Nat.eq_dec l s9) as [->|]; [|lia]. rewrite Hy9 in Hq8. injection Hq8 as <-. congruence. }
      assert (Uniq : forall n u1 u2 z, In u1 (outs (pw s9 y9 n)) -> In u2 (outs (pw s9 y9 n)) ->
                  In z (parts_of u1) -> In z (parts_of u2) -> u1 = u2).
      { intros n. induction n as [|n IH]; intros u1 u2 z Ju1 Ju2 Pu1 Pu2; [destruct Ju1|].
        destruct (walk_slot p c (rsO p c s2) (roO c s2) (firstn s9 T) (cn s9 y9) (rl s9 y9) n) as [[Eo7 _]|(e7 & Eo7 & _ & _ & _ & Fr7 & _)];
          unfold wT in Eo7; change (nur (rsO p c s2) (roO c s2)) with nu in Eo7;
          change (walk p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu) with (pw s9 y9) in Eo7;
          rewrite Eo7 in Ju1, Ju2; [exact (IH u1 u2 z Ju1 Ju2 Pu1 Pu2)|].
        unfold wT in Fr7. change (nur (rsO p c s2) (roO c s2)) with nu in Fr7.
        change (walk p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu) with (pw s9 y9) in Fr7.
        destruct Ju1 as [<-|Ju1], Ju2 as [<-|Ju2]; auto.
        - exfalso. apply (Fr7 z Pu1). apply (walk_used p c (rsO p c s2) (roO c s2) (firstn s9 T) (cn s9 y9) (rl s9 y9) n z). exists u2. auto.
        - exfalso. apply (Fr7 z Pu2). apply (walk_used p c (rsO p c s2) (roO c s2) (firstn s9 T) (cn s9 y9) (rl s9 y9) n z). exists u1. auto.
        - exact (IH u1 u2 z Ju1 Ju2 Pu1 Pu2). }
      (* it was asked early, under this valuation: the slot that lacks it first is j *)
      assert (C4s : exists e1, e1 = trunc s9 e /\ (forall a0, In a0 (outs (pw s9 y9 j)) -> tiedb (ei a0) (ei e) = true -> happened a0 = true)).
      { assert (Acs : match pkd y9 with KF _ => False | _ => True end) by (destruct (pkd y9); auto).
        pose proof (Early s9 y9 Hy9 Cy9 L9 Acs Nr9) as C4.
        destruct (cond4_first _ _ _ C4) as (l1 & e1 & l2 & El4 & Lke & NoL4 & Hap).
        unfold perform in El4. change (snd (wrun p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu N)) with (outs (pw s9 y9 N)) in El4.
        assert (El2 : outs (pw s9 y9 N) = rev l2 ++ e1 :: rev l1).
        { apply (f_equal (@rev _)) in El4. rewrite rev_involutive, rev_app_distr in El4. cbn [rev] in El4.
          rewrite <- app_assoc in El4. exact El4. }
        destruct (walk_split p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu N _ _ _ El2) as (j9 & Lj9 & Oj & Rj).
        change (wrun p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu) with (pw s9 y9) in Oj, Rj.
        assert (Itr : In (trunc s9 e) (outs (pw s9 y9 (S j)))).
        { apply (CutAt s9 y9 (S j) Hy9 Cy9 L9 ltac:(lia)). rewrite Eo. left. reflexivity. }
        assert (OutsSj : outs (pw s9 y9 (S j)) = trunc s9 e :: outs (pw s9 y9 j)).
        { destruct (WP s9 y9 (S j) Hy9 Cy9 L9 ltac:(lia)) as (_ & _ & Os1).
          destruct (WP s9 y9 j Hy9 Cy9 L9 ltac:(lia)) as (_ & _ & Os0). rewrite Os1, Os0, Eo. reflexivity. }
        assert (J9 : j9 = j).
        { destruct (lt_eq_lt_dec j9 j) as [[Q|Q]|Q]; [|exact Q|]; exfalso.
          - (* it would be taken before slot j *)
            assert (Hyt : nth_error t s9 = Some y9).
            { unfold t. rewrite nth_error_firstn. destruct (Nat.ltb_spec s9 tau); [exact Hy9|lia]. }
            assert (Rlj : relied_ok p c (rsO p c s2) (roO c s2) t cnt rel j9 (cn s9 y9) (rl s9 y9)).
            { destruct (Rlo s9 y9 Hy9 Cy9 L9) as [A9 B9]. split; [exact A9|]. intros h b Lh9. apply B9. lia. }
            assert (U9 : In s9 (used_ (walk p c t cnt rel false nu (S j9)))).
            { apply (taken_at p N c (rsO p c s2) (roO c s2) t cnt rel W Rt0 s9 y9 (cn s9 y9) (rl s9 y9) j9 e1 Hyt Cy9 Rlj);
                [intros h Lh9; apply Slot; lia|intros h Lh9; apply Slot; lia|exact Lj9| |exact Lke].
              rewrite (Ftm s9 ltac:(lia)). exact Oj. }
            assert (Uj : In s9 (used_ (walk p c t cnt rel false nu j)))
              by exact (proj1 (val_later p c t cnt rel false nu (S j9) j ltac:(lia)) s9 U9).
            destruct (walk_slot p c (rsO p c s2) (roO c s2) t cnt rel j) as [[Eo9 _]|(e9 & Eo9 & _ & _ & _ & Fr9 & _)];
              unfold wT in Eo9; change (nur (rsO p c s2) (roO c s2)) with nu in Eo9.
            + rewrite Eo in Eo9. apply (f_equal (@length _)) in Eo9. cbn in Eo9. lia.
            + rewrite Eo in Eo9. injection Eo9 as <-. unfold wT in Fr9. change (nur (rsO p c s2) (roO c s2)) with nu in Fr9.
              exact (Fr9 s9 P9 Uj).
          - (* the evaluation that lacks it holds its load part, hence is the one at slot j *)
            assert (I1 : In (trunc s9 e) (rev l1)).
            { rewrite Rj. apply (walk_mono p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu (S j) j9); [lia|]. exact Itr. }
            apply in_rev in I1. pose proof (NoL4 _ I1) as Nl.
            unfold lacks, psig, lacks_kcv, sameops in Lke, Nl. cbn [fst snd] in Lke, Nl. change (ei (trunc s9 e)) with (ei e) in Nl.
            destruct (pkd y9) as [|ys vs| |ys vs l o|] eqn:Ky9; try contradiction.
            + (* a plain store part: the evaluation at slot j lacks it *)
              destruct My as (M1 & M2 & M3). unfold stores in Sto.
              destruct (ei e) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:Ie9; try discriminate Sto.
              * assert (Z : esp (trunc s9 e) = None).
                { unfold trunc, cut. cbn [esp]. rewrite Es9, Nat.ltb_irrefl. reflexivity. }
                rewrite Z in Nl. change (evs (trunc s9 e)) with (evs e) in Nl. cbn [isSome negb andb] in Nl.
                rewrite <- M1, <- M2, !lst_refl in Nl. cbn [tyof] in M3. rewrite M3, Nat.eqb_refl in Nl. discriminate Nl.
              * exfalso. destruct (ei e1) as [| md8 xs8 g8 v8 | | |]; try discriminate Lke.
                clear - Ppe Eie2 Ie9 M1 M2 Es9 Sto Hy9 Ky9 Cy9 Lkn Rt0.
                rewrite <- Eie2 in Ppe. destruct Ppe as [H1 H2]. destruct (H2 _ Es9) as (l & o & _ & So).
                destruct (storeof_spec _ _ _ _ _ So) as (a0 & as_ & av & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
                destruct (Lkn _ _ Ha) as [HaT _]. rewrite Hy9 in HaT. injection HaT as <-. congruence.
            + destruct My as (M1 & M2 & M3).
              destruct (ei e1) as [| |md8 xs8 g8 ex8 nw8| |] eqn:I8; try discriminate Lke.
              repeat (apply andb_true_iff in Lke; destruct Lke as [Lke ?]).
              destruct (elp e1) as [l1_|] eqn:El1; [|discriminate Lke]. apply Nat.eqb_eq in Lke. subst l1_.
              (* two evaluations of one walk holding the same load part are one *)
              assert (Same : e1 = trunc s9 e).
              { apply (Uniq (S j9) e1 (trunc s9 e) l).
                - rewrite Oj. left. reflexivity.
                - apply (walk_mono p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu (S j) (S j9)); [lia|]. exact Itr.
                - apply lp_in. exact El1.
                - apply lp_in. unfold trunc, cut. cbn [elp]. rewrite M2. pose proof (Ll _ _ _ _ eq_refl).
                  destruct (Nat.ltb_spec l s9); [reflexivity|lia]. }
              assert (Ej9 : eslot e1 = j9).
              { destruct (push_parts p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu j9 e1 Oj) as (A & _). exact A. }
              rewrite Same in Ej9. change (eslot (trunc s9 e)) with (eslot e) in Ej9. lia. }
        exists (trunc s9 e). split; [reflexivity|]. intros a0 Ia0 Ta0.
        assert (E1t : e1 = trunc s9 e).
        { rewrite J9, OutsSj in Oj. symmetry. congruence. }
        apply Hap; [|rewrite E1t; exact Ta0]. apply in_rev. rewrite Rj, J9. exact Ia0. }
      destruct C4s as (e1 & _ & Before9).
      assert (Val : wval T s9 x = gives e x).
      { unfold wval, gives. rewrite Hy9, Sto.
        destruct (pkd y9) as [|ys vs| |ys vs l o|] eqn:Ky9; try contradiction.
        - destruct My as (-> & -> & _). reflexivity.
        - destruct My as (M1 & M2 & M3). rewrite M1. f_equal.
          (* its values were asked under this valuation at slot j *)
          assert (Acs : match pkd y9 with KF _ => False | _ => True end) by (rewrite Ky9; exact Logic.I).
          pose proof (Early s9 y9 Hy9 Cy9 L9 Acs Nr9) as C4.
          destruct (cond4_first _ _ _ C4) as (l1 & e2 & l2 & El4 & Lke & _ & _).
          unfold perform in El4. change (snd (wrun p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu N)) with (outs (pw s9 y9 N)) in El4.
          apply lacks_kcv_of in Lke. cbn [fst psig] in Lke. rewrite Ky9 in Lke. unfold lacks_kcv in Lke.
          destruct (ei e2) as [| |md8 xs8 g8 ex8 nw8| |] eqn:I8; try discriminate Lke.
          repeat (apply andb_true_iff in Lke; destruct Lke as [Lke ?]).
          destruct (elp e2) as [l2_|] eqn:El2_; [|discriminate Lke]. apply Nat.eqb_eq in Lke. subst l2_.
          match goal with H : lst_eqb vs _ = true |- _ => apply lst_eqb_eq in H; rename H into Ev8 end.
          match goal with H : Bool.eqb (eok e2) o = true |- _ => apply eqb_prop in H; rename H into Ok8 end.
          assert (Sto2 : e2 = trunc s9 e).
          { pose proof (Ll _ _ _ _ eq_refl) as Lls. apply (Uniq N e2 (trunc s9 e) l).
            - apply in_rev. rewrite El4. apply in_or_app. right. left. reflexivity.
            - apply (walk_mono p c (firstn s9 T) (cn s9 y9) (rl s9 y9) false nu (S j) N); [lia|].
              apply (CutAt s9 y9 (S j) Hy9 Cy9 L9 ltac:(lia)). rewrite Eo. left. reflexivity.
            - apply lp_in. exact El2_.
            - apply lp_in. unfold trunc, cut. cbn [elp]. rewrite M2. destruct (Nat.ltb_spec l s9); [reflexivity|lia]. }
          rewrite Ev8, Sto2. unfold trunc. cbn [eok evs]. rewrite Sto2 in Ok8. unfold trunc in Ok8. cbn [eok] in Ok8.
          unfold stores in Sto. rewrite <- M3.
          assert (Ic : is_cas (ei e) = true).
          { rewrite Sto2 in I8. unfold trunc in I8. cbn [ei] in I8. rewrite I8. reflexivity. }
          destruct (ei e); try discriminate Ic. rewrite M3, Sto. reflexivity. }
      (* the execution's holder of that store part, and the read *)
      assert (Cyq9 : match pkd y9 with KF _ => False | _ => True end) by (destruct (pkd y9); auto).
      destruct (fin_part p N T c s9 y9 Fin Lc Hy9 Cy9) as (eu & Ieu & Peu).
      destruct (part_kinds p N T c eu R Ieu) as [Klu Ksu].
      assert (Re9 : real T s9 = true).
      { unfold real. rewrite Hy9. destruct (pkd y9) as [|ys vs| |ys vs l o|] eqn:Ky9; try contradiction; [reflexivity|].
        destruct My as (_ & M2 & M3). unfold stores in Sto. rewrite M3.
        destruct (ei e) eqn:Ie9; try discriminate Sto; [|exact Sto].
        exfalso. rewrite <- Eie2 in Ppe. destruct Ppe as (P1 & _). congruence. }
      assert (Esu : esp eu = Some s9 /\ In x (icells (ei eu)) /\ Programmes.isacc (ei eu) = true).
      { unfold parts_of in Peu. apply in_app_iff in Peu. destruct Peu as [Pz|Pz].
        - destruct (esp eu) as [z|] eqn:Ez; [|destruct Pz]. destruct Pz as [<-|[]]. split; [reflexivity|].
          destruct (Ksu _ eq_refl) as (q8 & Hq8 & _ & M). rewrite Hy9 in Hq8. injection Hq8 as <-.
          destruct (pkd y9) as [|ys vs| |ys vs l o|]; try contradiction.
          + destruct My as [M1 _]. destruct M as (M & _ & Is9). rewrite <- M, M1. split; [exact Ice|].
            destruct (ei eu); cbn in Is9 |- *; congruence.
          + destruct My as (M1 & _ & _). destruct M as (M & _ & Is9). rewrite <- M, M1. split; [exact Ice|].
            destruct (ei eu); cbn in Is9 |- *; congruence.
        - exfalso. destruct (elp eu) as [z|] eqn:Ez; [|destruct Pz]. destruct Pz as [<-|[]].
          destruct (Klu _ eq_refl) as (q8 & Hq8 & _ & M & _). rewrite Hy9 in Hq8. injection Hq8 as <-.
          destruct (pkd y9); try contradiction. }
      destruct Esu as (Esu & Ixu & Isu).
      assert (Gu : k0 <= eslot eu).
      { destruct (le_lt_dec k0 (eslot eu)) as [|G]; [assumption|]. exfalso.
        exact (Nr9 eu Ieu G (sp_in _ _ Esu)). }
      destruct (mk_acc p N T Fin c eu Lc Ieu Isu) as (u & Iu & Cu & Su & Fu).
      assert (Au : aid u < tau).
      { unfold first_part in Fu. destruct (elp eu) as [l8|] eqn:El8.
        - pose proof (ReplayOrder.load_before_store p N T wo W Ad c eu l8 s9 Ieu El8 Esu). injection Fu as <-. lia.
        - rewrite Esu in Fu. injection Fu as <-. exact L9. }
      assert (Uw : In (x, s9) (awrites u)).
      { destruct (acc_of p N T u Iu) as (e8 & [_ Ie8] & Mk8). rewrite Cu in Ie8, Mk8.
        change (outs (St p c T N)) with (fin p N T c) in Ie8.
        destruct (fields T _ _ _ Mk8) as (_ & _ & _ & Sl8 & _ & Wr8 & _).
        assert (e8 = eu) by (apply (outs_one p c T N e8 eu Ie8 Ieu); congruence). subst e8.
        rewrite Wr8, Esu. apply in_map_iff. exists x. auto. }
      assert (NuL : ~ In (NA u) L).
      { intros Im. pose proof (NodeLt _ Im Cu) as H. cbn [nk] in H. lia. }
      assert (Au_above : ~ below_hole p N T tau (actx u) (aslot u)).
      { intros B9. apply NuL. apply MemA. split; [exact Iu|]. split; [exact Au|exact B9]. }
      assert (Stu : stores eu = true).
      { unfold stores. unfold stores in Sto. destruct (part_kinds p N T c eu R Ieu) as [_ Ks9].
        destruct (Ks9 _ Esu) as (q8 & Hq8 & _ & M). rewrite Hy9 in Hq8. injection Hq8 as <-.
        destruct (pkd y9) as [|ys vs| |ys vs l o|] eqn:Ky9; try contradiction; try congruence.
        - destruct M as (_ & _ & Is9). destruct (ei eu) eqn:Iu9; try discriminate Is9; [reflexivity|]. exfalso.
          destruct (stored p N T W R Fin c eu s9 Ieu ltac:(rewrite Iu9; reflexivity) Esu) as (qs & l7 & Hq7 & K7 & _).
          rewrite Hy9 in Hq7. injection Hq7 as <-. congruence.
        - destruct M as (_ & _ & Is9). destruct (ei eu) eqn:Iu9; try discriminate Is9.
          unfold real in Re9. rewrite Hy9, Ky9 in Re9. destruct (eok eu) eqn:Eok9; [reflexivity|]. exfalso.
          destruct (stored p N T W R Fin c eu s9 Ieu ltac:(rewrite Iu9; reflexivity) Esu) as (qs & l7 & Hq7 & K7 & _).
          rewrite Hy9 in Hq7. injection Hq7 as <-. rewrite Ky9 in K7. injection K7 as _ _ _ Ok7. congruence. }
      assert (Ixm : In x (icells (ei em))).
      { destruct (Kl _ Elm) as (q8 & Hq8 & _ & M & _). rewrite HqT in Hq8. injection Hq8 as <-.
        destruct Kq as [(ys & K9 & E9)|(ys & wl & K9 & E9)]; rewrite K9 in M; rewrite <- M, <- E9; exact Ix. }
      assert (Before_em : eslot eu < eslot em).
      { destruct (lt_eq_lt_dec (eslot eu) (eslot em)) as [[Q|Q]|Q]; [exact Q| |]; exfalso.
        - assert (eu = em) by (apply (outs_one p c T N eu em Ieu Iem Q)). subst eu.
          pose proof (ReplayOrder.load_before_store p N T wo W Ad c em q s9 Iem Elm Esu). lia.
        - assert (Hp : happened (trunc s9 em) = true).
          { apply (tied_order p N T W R Fin c eu em s9 Ieu Iem Q); [|apply sp_in; exact Esu].
            apply (tied_cell _ _ x); [exact Ixm|exact Ixu]. }
          pose proof (happened_load s9 em q Hp Ldm Elm). lia. }
      assert (Sl : aslot u < aslot a) by lia.
      assert (Dn : forall d sd, In d (accs p N T) -> actx d = actx a -> In (x, sd) (awrites d) ->
                   real T sd = true -> aslot d < aslot a -> aslot d <= aslot u).
      { intros d sd Id Cd Wd Rd Ld. destruct (le_lt_dec (aslot d) (aslot u)) as [|Gd9]; [assumption|]. exfalso.
        destruct (acc_of p N T d Id) as (ed & [_ Ied] & Mkd). rewrite Cd, Ca in Ied, Mkd.
        change (outs (St p c T N)) with (fin p N T c) in Ied.
        destruct (fields T _ _ _ Mkd) as (Isd & _ & _ & Sld & _ & Wrd & _). rewrite Wrd in Wd.
        destruct (esp ed) as [s8|] eqn:Esd; [|destruct Wd]. apply in_map_iff in Wd. destruct Wd as (z9 & Ez9 & Iz9).
        injection Ez9 as -> ->. destruct (part_kinds p N T c ed R Ied) as [_ Ksd].
        destruct (Ksd _ Esd) as (q9 & Hq9 & Cq9 & M).
        assert (Kz : match pkd q9 with KSt xs _ => In x xs | KCs xs _ _ ok => In x xs /\ ok = true | _ => False end /\
                     stores ed = true).
        { unfold real in Rd. rewrite Hq9 in Rd. unfold stores. destruct (pkd q9) as [|ys vs| |ys vs l o|f] eqn:Kq9; try contradiction.
          - destruct M as (-> & _ & Is9). split; [exact Iz9|]. destruct (ei ed) eqn:Id9; try discriminate Is9; [reflexivity|]. exfalso.
            destruct (stored p N T W R Fin c ed sd Ied ltac:(rewrite Id9; reflexivity) Esd) as (qs & l7 & Hq7 & K7 & _).
            rewrite Hq9 in Hq7. injection Hq7 as <-. congruence.
          - destruct M as (-> & _ & Is9). split; [auto|]. destruct (ei ed) eqn:Id9; try discriminate Is9.
            destruct (stored p N T W R Fin c ed sd Ied ltac:(rewrite Id9; reflexivity) Esd) as (qs & l7 & Hq7 & K7 & _).
            rewrite Hq9 in Hq7. injection Hq7 as <-. rewrite Kq9 in K7. injection K7 as _ _ _ Ok7. congruence.
          - discriminate Rd. }
        destruct Kz as [Kz Sted].
        assert (Q1 : sd < q).
        { apply (happened_store q ed sd); [|exact Sted|exact Esd].
          apply (tied_order p N T W R Fin c em ed q Iem Ied ltac:(lia)); [|apply lp_in; exact Elm].
          apply (tied_cell _ _ x); [exact Iz9|exact Ixm]. }
        assert (Q2 : s9 < sd).
        { apply (happened_store sd eu s9); [|exact Stu|exact Esu].
          apply (tied_order p N T W R Fin c ed eu sd Ied Ieu ltac:(lia)); [|apply sp_in; exact Esd].
          apply (tied_cell _ _ x); [exact Ixu|exact Iz9]. }
        assert (Lsd : sd < tau) by lia.
        assert (Hz9 : nth_error t sd = Some q9).
        { unfold t. rewrite nth_error_firstn. destruct (Nat.ltb_spec sd tau); [exact Hq9|lia]. }
        assert (NrD : forall e0, In e0 (fin p N T c) -> eslot e0 < k0 -> ~ In sd (parts_of e0)).
        { intros e0 He0 Le0 Pz. assert (e0 = ed) by (apply (one p N T R c e0 ed sd He0 Ied Pz); apply sp_in; exact Esd).
          subst e0. lia. }
        assert (Us : In sd (used_ w)).
        { apply (Before sd q9 x Hq9 Cq9 Lsd Ix).
          - destruct (pkd q9); try contradiction; [exact Kz|exact (proj1 Kz)].
          - intros q8 H8. assert (q8 = q) by (unfold lp in H8; congruence). lia. }
        destruct (Wrote sd q9 x Us Hz9 Ix Kz NrD) as (j8 & e8 & A8 & B8 & Eo8 & P8 & Es8 & Sto8 & Ic8).
        destruct (lt_eq_lt_dec j8 j) as [[Lt8|Eq8]|Gt8].
        - assert (I8 : In (trunc s9 e8) (outs (pw s9 y9 j))).
          { apply (CutAt s9 y9 j Hy9 Cy9 L9 ltac:(lia)).
            apply (walk_mono p c t cnt rel false nu (S j8) j); [lia|].
            change (wrun p c t cnt rel false nu (S j8)) with (walk p c t cnt rel false nu (S j8)). rewrite Eo8. left. reflexivity. }
          pose proof (Before9 _ I8 (tied_cell (ei e8) (ei e) x Ic8 Ice)) as Hp.
          pose proof (happened_store s9 e8 sd Hp Sto8 Es8). lia.
        - subst j8. rewrite Eo in Eo8. injection Eo8 as <-. rewrite Es9 in Es8. injection Es8 as <-. lia.
        - destruct (RunAt j8 e8 A8 B8 Eo8) as (pre' & sa9 & ev9 & sb9 & post' & E9 & Sp9 & _ & _ & _ & Spa9 & _ & _ & _ & Wv).
          specialize (Wv x Ic8 Sto8).
          assert (Len1 : sp sa9 c = sp s1 c + length pre').
          { apply (steps_len p c s1 pre' sa9 Sp9). intros e0 I0. apply Owc. rewrite E9. apply in_or_app. auto. }
          assert (Len2 : sp sa c = sp s1 c + length m1).
          { apply (steps_len p c s1 m1 sa S1a). intros e0 I0. apply Owc. rewrite El. apply in_or_app. auto. }
          fold j in Len2. rewrite Spa9 in Len1.
          assert (Ll8 : length m1 < length pre') by lia.
          assert (Im2 : In ev9 m2).
          { assert (N9 : nth_error ext (length pre') = Some ev9).
            { rewrite E9, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
            rewrite El, nth_error_app2 in N9 by lia.
            destruct (length pre' - length m1) as [|d9] eqn:Dl; [lia|]. cbn [nth_error] in N9. exact (nth_error_In _ _ N9). }
          rewrite (After ev9 Im2) in Wv. discriminate Wv. }
      rewrite <- Vo.
      rewrite (own_read p N T wo W Ad tau Mb u a x s9 Iu Ia (eq_trans Cu (eq_sym Ca)) Sl Uw Re9 (Reads x Ix)
                 ltac:(lia) Au_above Au L9 Dn).
      rewrite Val. symmetry. exact Sm2. }
  (* counting gives what storage holds *)
  assert (Counted : raced p N \/ counted_sym (outs w) i sym = sym).
  { unfold counted_sym. destruct (find (fun y => tiedb (ei y) i) (outs w)) as [y|] eqn:Fy; [|right; reflexivity].
    assert (Each : raced p N \/ forall x, In x cs -> has_cell y x = true -> gives y x = sm s2 x).
    { apply all_or. intros x Ix. destruct (has_cell y x) eqn:Hc; [|right; discriminate].
      unfold has_cell in Hc. apply memn_in in Hc.
      pose proof (find_some _ _ Fy) as [Iy _].
      destruct (walk_in p c (rsO p c s2) (roO c s2) t cnt rel k y Iy) as [Ljy Eoy].
      change (nur (rsO p c s2) (roO c s2)) with nu in Eoy. set (jy := eslot y) in *.
      assert (Rall : reach p ((sl ++ Rv) ++ ext) s2).
      { apply (reach_steps p (sl ++ Rv) s1); [exact (reach_steps p sl s Rv s1 Re S1)|exact Sx]. }
      assert (Psl : jy < sp s2 c) by (fold k; lia).
      destruct (slot_event p _ s2 c jy Rall Psl) as (a9 & ev_ & b9 & sx_ & sy & El9 & Ra & S_ & Sb & Cx & Spa).
      (* the registers below a passed slot stay *)
      destruct (later_regs p c sx_ ev_ sy b9 s2 W S_ Sb Cx) as (Low & Atj & Ins & Iev). rewrite Spa in Low, Atj, Ins, Iev.
      (* what a walk evaluation says about a slot, on the run's registers *)
      assert (AtSlot : forall h e0, h < k ->
                 outs (walk p c t cnt rel false nu (S h)) = e0 :: outs (walk p c t cnt rel false nu h) ->
                 ei e0 = ins p c h (sr s2 c) /\ executes (ins p c h (sr s2 c)) (sr s2 c) = true).
      { intros h e0 Lh Eo0. destruct (push_parts p c t cnt rel false nu h e0 Eo0) as (_ & Ei0 & Xx0 & _).
        change (wrun p c t cnt rel false nu h) with (walk p c t cnt rel false nu h) in Ei0, Xx0.
        destruct (SameI h (rg_ (walk p c t cnt rel false nu h)) (sr s2 c)) as (I1 & I2 & _).
        { intros h' Lh'. exact (WR h ltac:(lia) h' Lh'). }
        split; [rewrite Ei0; symmetry; exact I1|rewrite I2, <- Ei0; exact Xx0]. }
      destruct (AtSlot jy y Ljy Eoy) as [Eiy Xy].
      destruct (SameI jy (sr sx_ c) (sr s2 c)) as (J1 & J2 & _); [intros h' Lh'; symmetry; apply Low; exact Lh'|].
      assert (Xa : executes (ins p c jy (sr sx_ c)) (sr sx_ c) = true) by (rewrite <- J2; exact Xy).
      assert (Nn : ins p c jy (sr sx_ c) <> INop).
      { rewrite <- J1, <- Eiy. intros Q. rewrite Q in Hc. destruct Hc. }
      destruct (StepW sx_ ev_ sy jy S_ Cx Spa Ljy (fun h' L9 => eq_sym (Low h' L9)) (eq_sym Atj) Xa Nn) as (e9 & Eo9 & _ & _ & Gv).
      rewrite Eoy in Eo9. injection Eo9 as <-.
      assert (Smy : sm sy x = gives y x) by (apply Gv; exact Hc).
      (* nothing after that step touches x, and there is no guard() *)
      assert (Quiet : forall e0, In e0 b9 -> sx e0 = c ->
                 sg e0 = false /\ (forall ys w9, sacc e0 = Some (ys, w9) -> ~ In x ys)).
      { intros e0 Ie0 C0. destruct (in_split _ _ Ie0) as (b1 & b2 & Eb). rewrite Eb in Sb.
        destruct (steps_split p sy b1 e0 b2 s2 Sb) as (sa & sb & S1b & S0 & S2b).
        set (h := sp sa c).
        assert (Lh : jy < h /\ h < k).
        { destruct (steps_mono p sy b1 sa S1b c) as [A _]. destruct (steps_mono p sb b2 s2 S2b c) as [B _].
          destruct (step_shape_ p sx_ ev_ sy S_) as (_ & Ps1 & _). rewrite Ps1, Cx, Nat.eqb_refl, Spa in A.
          destruct (step_shape_ p sa e0 sb S0) as (_ & Ps0 & _). rewrite Ps0, C0, Nat.eqb_refl in B. fold h k in B. unfold h. lia. }
        destruct Lh as [Ljh Lhk].
        destruct (later_regs p c sa e0 sb b2 s2 W S0 S2b C0) as (Low0 & _ & _ & _). fold h in Low0.
        destruct (SameI h (sr sa c) (sr s2 c)) as (K1 & K2 & _); [intros h' Lh'; symmetry; apply Low0; exact Lh'|].
        (* an instruction there that runs and is tied to the load would be counted instead of y *)
        assert (NoTie : executes (ins p c h (sr sa c)) (sr sa c) = true -> ins p c h (sr sa c) <> INop ->
                        tiedb (ins p c h (sr sa c)) i = true -> False).
        { intros Xh Nh Th.
          destruct (SameI h (sr sa c) (rg_ (walk p c t cnt rel false nu h))) as (M1 & M2 & _).
          { intros h' Lh'. rewrite (WR h ltac:(lia) h' Lh'). symmetry. apply Low0. exact Lh'. }
          destruct (walk_push p c t cnt rel false nu h) as (eh & Eoh & Esh & Eih).
          { change (wrun p c t cnt rel false nu h) with (walk p c t cnt rel false nu h). rewrite M2. exact Xh. }
          { change (wrun p c t cnt rel false nu h) with (walk p c t cnt rel false nu h). rewrite M1. exact Nh. }
          change (wrun p c t cnt rel false nu (S h)) with (walk p c t cnt rel false nu (S h)) in Eoh.
          change (wrun p c t cnt rel false nu h) with (walk p c t cnt rel false nu h) in Eoh, Eih.
          assert (Ieh : In eh (outs w)).
          { apply (walk_mono p c t cnt rel false nu (S h) k); [lia|].
            change (wrun p c t cnt rel false nu (S h)) with (walk p c t cnt rel false nu (S h)). rewrite Eoh. left. reflexivity. }
          assert (Le9 : eslot eh <= jy).
          { apply (find_latest p c (rsO p c s2) (roO c s2) t cnt rel (fun y0 => tiedb (ei y0) i) k y eh);
              [exact Fy|exact Ieh|]. rewrite Eih, M1. exact Th. }
          lia. }
        split.
        - destruct (sg e0) eqn:G0; [|reflexivity]. exfalso.
          pose proof (sg_step p sa e0 sb S0 G0) as I0. rewrite C0 in I0. fold h in I0.
          destruct (isw_tie p c (sr sa c) h i I0 Ldk) as [(f0 & F0) T0].
          apply NoTie; [rewrite F0; reflexivity|rewrite F0; discriminate|exact T0].
        - intros ys w9 A0 Ixs. pose proof (sacc_step p sa e0 sb ys w9 S0 A0) as Q. cbv zeta in Q. rewrite C0 in Q. fold h in Q.
          destruct Q as (Xh & Nh & Ic). apply NoTie; [exact Xh|exact Nh|].
          apply (tied_cell _ _ x); [rewrite Ic; exact Ixs|exact Ix]. }
      (* no guard() immediately before the load: the latest tied evaluation is an access *)
      assert (NotAdj : ~ Adj).
      { intros (i9 & Li9 & Gi9 & Nbw). destruct (lt_eq_lt_dec i9 jy) as [[Q|Q]|Q].
        - apply (Nbw jy ltac:(lia)). split; [exact Xy|]. intros Z. rewrite <- Eiy in Z. rewrite Z in Hc. destruct Hc.
        - subst i9. destruct (isw_fn _ _ _ _ Gi9) as [G9|G9]; rewrite <- Eiy in G9; rewrite G9 in Hc; destruct Hc.
        - destruct (isw_tie p c (sr s2 c) i9 i Gi9 Ldk) as [(f0 & F0) T0].
          destruct (SameI i9 (sr s2 c) (rg_ (walk p c t cnt rel false nu i9))) as (M1 & M2 & _).
          { intros h' Lh'. rewrite (WR i9 ltac:(lia) h' Lh'). reflexivity. }
          destruct (walk_push p c t cnt rel false nu i9) as (eg & Eog & Esg & Eig).
          { change (wrun p c t cnt rel false nu i9) with (walk p c t cnt rel false nu i9). rewrite M2, F0. reflexivity. }
          { change (wrun p c t cnt rel false nu i9) with (walk p c t cnt rel false nu i9). rewrite M1, F0. discriminate. }
          change (wrun p c t cnt rel false nu (S i9)) with (walk p c t cnt rel false nu (S i9)) in Eog.
          change (wrun p c t cnt rel false nu i9) with (walk p c t cnt rel false nu i9) in Eog, Eig.
          assert (Ieg : In eg (outs w)).
          { apply (walk_mono p c t cnt rel false nu (S i9) k); [lia|].
            change (wrun p c t cnt rel false nu (S i9)) with (walk p c t cnt rel false nu (S i9)). rewrite Eog. left. reflexivity. }
          assert (Le9 : eslot eg <= jy).
          { apply (find_latest p c (rsO p c s2) (roO c s2) t cnt rel (fun y0 => tiedb (ei y0) i) k y eg);
              [exact Fy|exact Ieg|]. rewrite Eig, M1. exact T0. }
          lia. }
      destruct (after_y p N a9 ev_ b9 sy s2 x c e3 s3 cs f3 (sriS p init _ _ _ _ Ra S_) Sb Quiet S3 Cx3 Ng3 Sa3 Ix Le3 (NB NotAdj))
        as [Q|Q].
      - right. rewrite <- Smy. symmetry. exact Q.
      - left. exact Q. }
    destruct Each as [Ra|Each]; [left; exact Ra|right].
    unfold sym. change (icells i) with cs.
    assert (Sub : forall x, In x cs -> has_cell y x = true -> gives y x = sm s2 x) by exact Each.
    assert (G : forall l, (forall x, In x l -> has_cell y x = true -> gives y x = sm s2 x) ->
              map (fun xv => if has_cell y (fst xv) then gives y (fst xv) else snd xv) (combine l (map (sm s2) l))
              = map (sm s2) l).
    { intros l. induction l as [|a9 l IH]; intros Su; [reflexivity|]. cbn [map combine fst snd]. f_equal.
      - destruct (has_cell y a9) eqn:H; [apply Su; [left; reflexivity|exact H]|reflexivity].
      - apply IH. intros x I9. apply Su. right. exact I9. }
    exact (G cs Sub). }
  destruct Counted as [Ra|Counted]; [left; exact Ra|].
  destruct lp as [q|] eqn:Elp9.
  - destruct (PartCase q eq_refl) as [Ra|Eq9]; [left; exact Ra|]. right. split; [|intros _; exact Counted].
    unfold sym. apply map_ext_in. exact Eq9.
  - right. split; [exact Logic.I|intros _; exact Counted].
Qed.
End WithInit.
