(* H_joint and H_outs from admission.  The walk H_walk speaks of (the prefix before x, with x's
   counts and reliances) is consistent under every valuation: where x is early, by the clause for the
   walks of x itself; where it is in order, or of another context, because the prefix is admitted.
   So every outcome that applies to a joint slot is the walk's (H_outs), and a success it holds is
   permitted by what the slot observes, which is the run's storage (H_obs): H_joint. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Values Fenced Persistence GuardOrder RunWalk Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended RunsRace RunInvariant WalkBelowStop SlotInduction WalkToRun.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.

(* the walk with nothing relied on and nothing happened: a success is a permitted one *)
Lemma run_satisfiable : forall p N t, run p N t -> satisfiable p t N.
Proof.
  intros p N t R. destruct R as [|t x R P S]; [|exact S].
  intros c nu. unfold Model.consistent. apply forallb_forall. intros e _. change (crel [] c) with (@nil (rkey * bool)).
  cbn [forallb existsb negb andb]. rewrite orb_true_r. destruct (is_cas (ei e)); reflexivity.
Qed.

(* what the walk of H_walk gives a joint slot *)
Lemma walk_consistent : forall p N T c tau x, run p N T -> nth_error T tau = Some x -> forall nu,
  let t := firstn tau T in
  let cnt := ccnt t c ++ (if Nat.eqb (pctx x) c then pcnt x else []) in
  let rel := crel t c ++ (if Nat.eqb (pctx x) c then own_rel p (firstn tau T) x N else []) in
  Model.consistent rel (perform p c t cnt rel false nu N) = true.
Proof.
  intros p N T c tau x R Hx nu. cbv zeta. set (t := firstn tau T).
  destruct (firstn_snoc T tau x Hx) as (_ & E2 & _). fold t in E2.
  assert (Rtx : run p N (t ++ [x])).
  { apply (run_prefix p N _ (skipn (S tau) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
  destruct (run_inv _ _ _ _ Rtx) as [Rt (_ & _ & P)].
  destruct (Nat.eqb_spec (pctx x) c) as [Ec|Nc].
  2:{ rewrite !app_nil_r. exact (run_satisfiable p N t Rt c nu). }
  destruct P as [[Io Nocm]|[Nio (_ & _ & _ & C4 & C)]].
  - unfold own_rel. fold t in Io. rewrite Io. rewrite app_nil_r. unfold nocommit in Nocm. destruct (pcnt x); [|discriminate]. destruct (prel x); [|discriminate].
    rewrite !app_nil_r. exact (run_satisfiable p N t Rt c nu).
  - specialize (C nu). specialize (C4 nu). unfold with_x in C, C4. rewrite Ec in C, C4.
    unfold own_rel. fold t in Nio. rewrite Nio. unfold perform in C, C4 |- *.
    pose proof (consistent_shown p c t (ccnt t c ++ pcnt x) (crel t c ++ prel x ++ ownsh x) (crel t c ++ prel x)
                  false nu N x (run_linked _ _ _ Rt) (or_intror C4) C) as G.
    rewrite <- (app_assoc (crel t c) (prel x) (ownsh x)) in G at 1. exact G.
Qed.

(* the evaluation at a joint slot, under a valuation that gives the slot the run's storage and a
   permission: what it observes and what outcome it has *)
Section Slot.
Variables (p : prog) (N c : nat) (t : trace) (cnt : list nat) (rel : list (rkey * bool)) (s1 : sst).
Hypotheses (W : wf p).

Lemma slot_push : forall ext s2 md xs g ex nw, cellful p -> (exists l1, reach p l1 s1) -> inv p N c t cnt rel s1 ext s2 -> sp s2 c < N ->
  let k := sp s2 c in ins p c k (sr s2 c) = ICas md xs g ex nw -> g (sr s2 c) = true ->
  let w := walk p c t cnt rel false (nur (rsO p c s2) (roO c s2)) k in
  let lp := take t c (KCl (dd xs) true, opT md) (used_ w) in
  let sto := map (sm s2) (dd xs) in
  let sym := match lp with Some q => map (osym t (partobs t q)) (dd xs)
             | None => if memn k cnt then counted_sym (outs w) (ICas md xs g ex nw) sto else sto end in
  exists nu e, In e (perform p c t cnt rel false nu N) /\ eslot e = k /\ is_cas (ei e) = true /\
    elp e = lp /\ esym e = sym /\ eexp e = projs (length (dd xs)) (ex (sr s2 c)) /\
    eok e = jout t rel k lp (fits_exp (projs (length (dd xs)) (ex (sr s2 c))) sym).
Proof.
  intros ext s2 md xs g ex nw Cf Rs1 I Lk k Ei Gd w lp sto sym.
  assert (Ne : dd xs <> []).
  { pose proof (Cf c k (sr s2 c)) as Q. rewrite Ei in Q. exact (Q eq_refl). }
  set (rs := fun j => if Nat.eqb j k then sto else rsO p c s2 j).
  set (ro := fun j => if Nat.eqb j k then true else roO c s2 j).
  set (nu := nur rs ro).
  assert (Ew : walk p c t cnt rel false nu k = w).
  { unfold w, nu. apply walk_ext. intros j Lj. unfold rs, ro. destruct (Nat.eqb_spec j k); [lia|]. auto. }
  assert (Rw : forall j, rg_ w j = sr s2 c j) by (intros; apply (iv_regs _ _ _ _ _ _ _ _ _ I)).
  destruct (W c k (sr s2 c) (rg_ w)) as [Wi We]; [intros j _; symmetry; apply Rw|].
  assert (Wi' : ins p c k (rg_ w) = ICas md xs g ex nw) by (rewrite <- Wi; exact Ei).
  rewrite Ei in We. cbn [ieval] in We. injection We as Gw Exw Nww.
  assert (Xw : executes (ins p c k (rg_ w)) (rg_ w) = true).
  { rewrite Wi'. unfold executes, icond. cbn. rewrite <- Gw. exact Gd. }
  assert (Enc : projs (length (dd xs)) (enc sto) = sto).
  { unfold sto. rewrite <- (length_map (sm s2) (dd xs)). apply projs_enc. destruct (dd xs); [congruence|discriminate]. }
  assert (Fx : fill (length (dd xs)) (enc sto) = enc sto).
  { destruct (wfG p W) as (G & Gi & Gc & Gf).
    assert (Ci : icells (ins p c k (sr s2 c)) = dd xs) by (rewrite Ei; reflexivity). rewrite <- Ci.
      apply (Gf c k (sr s2 c)); [rewrite Ei; reflexivity|rewrite Ci; unfold sto; apply length_map|].
    apply Forall_forall. intros v9 Iv. apply in_map_iff in Iv.
    destruct Iv as (y & <- & _). destruct Rs1 as (l1 & R1).
    exact (proj1 (reach_in p G W Gi Gc _ s2 (reach_steps p _ _ _ _ R1 (iv_steps _ _ _ _ _ _ _ _ _ I))) y). }
  destruct (walk_push p c t cnt rel false nu k) as (e & Eo & Es & Eie).
  { change (wrun p c t cnt rel false nu k) with (walk p c t cnt rel false nu k). rewrite Ew. exact Xw. }
  { change (wrun p c t cnt rel false nu k) with (walk p c t cnt rel false nu k). rewrite Ew, Wi'. discriminate. }
  change (wrun p c t cnt rel false nu (S k)) with (walk p c t cnt rel false nu (S k)) in Eo.
  change (wrun p c t cnt rel false nu k) with (walk p c t cnt rel false nu k) in Eo, Eie.
  rewrite Ew in Eo, Eie. rewrite Wi' in Eie. exists nu, e.
  split.
  { unfold perform. apply -> in_rev.
    assert (M : incl (outs (walk p c t cnt rel false nu (S k))) (outs (walk p c t cnt rel false nu N)))
      by (apply (walk_mono p c t cnt rel false nu (S k) N); unfold k; lia).
    apply M. rewrite Eo. left. reflexivity. }
  split; [exact Es|]. split; [rewrite Eie; reflexivity|].
  assert (S9 : walk p c t cnt rel false nu (S k) = vstep p c t cnt rel false nu (walk p c t cnt rel false nu k) k)
    by apply wrun_S_nu.
  rewrite S9, Ew in Eo. unfold vstep in Eo. unfold lp, sym, used_, rg_, outs in *.
  destruct w as [[r u] o]. cbn [fst snd] in *. rewrite Xw in Eo. cbn [negb] in Eo. rewrite Wi' in Eo.
  cbn [tyof icells snd] in Eo. injection Eo as <-. cbn [elp esym eexp eok].
  assert (Rk : rs k = sto) by (unfold rs; rewrite Nat.eqb_refl; reflexivity).
  assert (Ok_ : ro k = true) by (unfold ro; rewrite Nat.eqb_refl; reflexivity).
  unfold nu, nur. cbn [vf vg]. rewrite ?Rk, ?Ok_, ?Fx, ?Enc, <- ?Exw. cbn [andb].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. unfold jout.
  destruct (take t c (KCl (dd xs) true, opT md) u) as [q|]; [|reflexivity]. reflexivity.
Qed.
End Slot.

(* a success or failure some source holds is what the walk gives whatever the permission *)
Lemma jout_held : forall t rel k lp a b,
  (relfind rel (RS k) = Some b \/ exists q, lp = Some q /\ relfind rel (RT q) = Some b) ->
  jout t rel k lp a = jout t rel k lp false.
Proof.
  intros t rel k lp a b H. unfold jout.
  destruct (match lp with Some q => storeof q 0 t | None => None end) as [[s o]|]; [reflexivity|].
  destruct (match lp with Some q => relfind rel (RT q) | None => None end) as [b1|] eqn:R1; [reflexivity|].
  destruct H as [H|(q & -> & H)]; [rewrite H; reflexivity|congruence].
Qed.

Lemma relfind_in : forall R k b, relfind R k = Some b -> exists k', rkey_eqb k' k = true /\ In (k', b) R.
Proof.
  intros R k b H. unfold relfind in H. destruct (find _ R) as [[k' b']|] eqn:F; [|discriminate]. injection H as ->.
  apply find_some in F. destruct F as [I Q]. exists k'. auto.
Qed.
Lemma rkey_eq : forall a b, rkey_eqb a b = true -> a = b.
Proof. intros [x|x] [y|y] H; cbn in H; try discriminate; apply Nat.eqb_eq in H; congruence. Qed.

Lemma entry_is : forall rel l e key b,
  Model.consistent rel l = true -> In e l -> is_cas (ei e) = true -> relfind rel key = Some b -> keyed key e = true ->
  eok e = b.
Proof.
  intros rel l e key b C Ie Ic Rf Ke. unfold Model.consistent in C. rewrite forallb_forall in C. specialize (C e Ie).
  rewrite Ic in C. cbn [negb orb] in C. apply andb_true_iff in C. destruct C as [C _]. rewrite forallb_forall in C.
  apply relfind_in in Rf. destruct Rf as (k' & Q & I). apply rkey_eq in Q. subst k'.
  specialize (C _ I). cbn [fst snd] in C. rewrite Ke in C. cbn [negb orb] in C. symmetry. apply eqb_prop. exact C.
Qed.
Lemma success_permitted : forall rel l e,
  Model.consistent rel l = true -> In e l -> is_cas (ei e) = true -> eok e = true ->
  existsb (fun kb => keyed (fst kb) e) rel = true -> fits_exp (eexp e) (esym e) = true.
Proof.
  intros rel l e C Ie Ic O Rl. unfold Model.consistent in C. rewrite forallb_forall in C. specialize (C e Ie).
  rewrite Ic in C. cbn [negb orb] in C. apply andb_true_iff in C. destruct C as [_ C]. rewrite O, Rl in C. cbn in C.
  exact C.
Qed.

(* ---------- a walk of a longer prefix keeps to the execution of a shorter one ---------- *)
Lemma take_longer : forall u r c s used q, take u c s used = Some q -> take (u ++ r) c s used = Some q.
Proof.
  intros u r c s used q. unfold take.
  assert (G : forall l m m' i, takepart m c s used i l = Some q -> takepart m' c s used i (l ++ r) = Some q).
  { induction l as [|a l IH]; intros m m' i H; [discriminate|]. cbn [takepart app] in *.
    destruct (_ && _); [exact H|exact (IH _ _ _ H)]. }
  apply G.
Qed.

(* the evaluations of the execution itself are pushed in slot order; all before the first that is
   not complete are complete *)
Lemma first_incomplete : forall p c t (f : ev -> bool) N e0,
  find f (actual p t c N) = Some e0 ->
  exists j, j < N /\ outs (wrun p c t [] [] true nuact (S j)) = e0 :: outs (wrun p c t [] [] true nuact j) /\
    (forall h e, h < j -> outs (wrun p c t [] [] true nuact (S h)) = e :: outs (wrun p c t [] [] true nuact h) -> f e = false).
Proof.
  intros p c t f. set (V := fun n => wrun p c t [] [] true nuact n).
  assert (Step : forall n, outs (V (S n)) = outs (V n) \/ exists e, outs (V (S n)) = e :: outs (V n)).
  { intros n. unfold V. rewrite wrun_S_nu. destruct (wrun p c t [] [] true nuact n) as [[r u] o].
    unfold vstep, outs. destruct (negb _); [left; reflexivity|]. destruct (ins p c n r); cbn [snd]; eauto. }
  assert (All : forall n h e, h < n -> outs (V (S h)) = e :: outs (V h) -> In e (outs (V n))).
  { intros n. induction n as [|n IH]; intros h e L E; [lia|].
    destruct (Nat.eq_dec h n) as [->|Ne]; [rewrite E; left; reflexivity|].
    assert (In e (outs (V n))) by (apply (IH h); [lia|exact E]).
    destruct (Step n) as [->|(e1 & ->)]; [assumption|right; assumption]. }
  intros N. unfold actual, perform. change (snd (wrun p c t [] [] true nuact N)) with (outs (V N)).
  induction N as [|n IH]; intros e0 F; [discriminate|].
  destruct (Step n) as [E|(e & E)].
  - rewrite E in F. destruct (IH e0 F) as (j & Lj & A & B). exists j. split; [lia|]. auto.
  - rewrite E in F. cbn [rev] in F. assert (Fa : forall l, find f (l ++ [e]) = match find f l with Some x => Some x | None => if f e then Some e else None end).
    { induction l as [|a l IHl]; cbn [app find]; [reflexivity|]. destruct (f a); [reflexivity|exact IHl]. }
    rewrite Fa in F. destruct (find f (rev (outs (V n)))) as [x|] eqn:F9.
    + injection F as ->. destruct (IH e0 eq_refl) as (j & Lj & A & B). exists j. split; [lia|]. auto.
    + destruct (f e) eqn:Fe; [|discriminate]. injection F as <-. exists n. split; [lia|]. split; [exact E|].
      intros h e1 Lh E1. apply (find_none _ _ F9). apply -> in_rev. exact (All n h e1 Lh E1).
Qed.

Lemma osym_prefix_ : forall t l o x, (forall y w, obsat o y = Some w -> w < length t) -> osym (t ++ l) o x = osym t o x.
Proof.
  intros t l o x H. unfold osym. destruct (obsat o x) as [w|] eqn:O; [|reflexivity].
  unfold wval. rewrite nth_error_app1 by (exact (H x w O)). reflexivity.
Qed.

(* u: the trace when the store part happened; t: a longer one.  As long as the execution's
   evaluations are complete in u, a walk of t whose open joint accesses fail keeps to them *)
Lemma align : forall p c u r cnt rel act nu j,
  (forall s y xs vs l ok, nth_error (u ++ r) s = Some y -> pkd y = KCs xs vs l ok -> partwill (u ++ r) l = true) ->
  let V := fun n => wrun p c u [] [] true nuact n in
  let W := fun n => wrun p c (u ++ r) cnt rel act nu n in
  (forall h e, h < j -> outs (V (S h)) = e :: outs (V h) -> complete u e = true) ->
  (forall h md xs g ex nw l, h < j -> ins p c h (rg_ (V h)) = ICas md xs g ex nw -> g (rg_ (V h)) = true ->
     take u c (KCl (dd xs) true, opT md) (used_ (V h)) = Some l -> partwill u l = false -> used_ (W h) = used_ (V h) ->
     rg_ (W h) = rg_ (V h) ->
     (if act then false else
        match relfind rel (RT l) with
        | Some b => b
        | None => match relfind rel (RS h) with
                  | Some b => b
                  | None => vg nu h && fits_exp (projs (length (dd xs)) (ex (rg_ (V h)))) (map (osym (u ++ r) (partobs (u ++ r) l)) (dd xs))
                  end
        end) = false) ->
  (forall l xs, l < length u -> (forall y w, obsat (partobs u l) y = Some w -> w < length u) ->
     map (osym (u ++ r) (partobs (u ++ r) l)) xs = map (osym u (partobs u l)) xs) /\
  ((forall l y w, obsat (partobs u l) y = Some w -> w < length u) ->
   forall h, h <= j -> rg_ (W h) = rg_ (V h) /\ used_ (W h) = used_ (V h) /\ outs (W h) = outs (V h)).
Proof.
  intros p c u r cnt rel act nu j Lk V W Cmp Open.
  assert (Syms : forall l xs, l < length u -> (forall y w, obsat (partobs u l) y = Some w -> w < length u) ->
            map (osym (u ++ r) (partobs (u ++ r) l)) xs = map (osym u (partobs u l)) xs).
  { intros l xs Ll Ob. assert (E : partobs (u ++ r) l = partobs u l) by (unfold partobs; rewrite nth_error_app1 by exact Ll; reflexivity).
    rewrite E. apply map_ext. intros x. apply osym_prefix_. exact (Ob). }
  split; [exact Syms|]. intros Ob h. induction h as [|h IH]; intros Lh; [repeat repeat split; reflexivity|].
  destruct (IH ltac:(lia)) as (Rg & Us & Os). unfold V, W in *. cbv beta in *.
  rewrite !wrun_S_nu.
  assert (S9 : wrun p c u [] [] true nuact (S h) = vstep p c u [] [] true nuact (wrun p c u [] [] true nuact h) h)
    by apply wrun_S_nu.
  pose proof (Cmp h) as Cm. rewrite S9 in Cm.
  pose proof (Open h) as Op.
  destruct (wrun p c u [] [] true nuact h) as [[rv uv] ov].
  destruct (wrun p c (u ++ r) cnt rel act nu h) as [[rw uw] ow].
  unfold rg_, used_, outs in *. cbn [fst snd] in Rg, Us, Os, Cm, Op |- *. subst rw uw ow.
  unfold vstep in Cm |- *. destruct (executes (ins p c h rv) rv) eqn:Xv; cbn [negb] in Cm |- *; [|repeat split; reflexivity].
  assert (Tl : forall s l, take u c s uv = Some l -> take (u ++ r) c s uv = Some l /\ l < length u).
  { intros s l T. split; [apply take_longer; exact T|]. destruct (take_spec _ _ _ _ _ T) as (y & Hy & _).
    apply nth_error_Some. congruence. }
  destruct (ins p c h rv) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:Ei; cbn [snd fst icells] in Cm |- *.
  - specialize (Cm _ ltac:(lia) eq_refl). unfold complete in Cm. cbn [ei elp icells] in Cm.
    destruct (take u c (KLd (dd xs), opT md) uv) as [l|] eqn:T; [|cbn in Cm; discriminate Cm]. destruct (Tl _ _ T) as [T9 Ll]. rewrite T9.
    rewrite (Syms l (dd xs) Ll (Ob l)). repeat split; reflexivity.
  - specialize (Cm _ ltac:(lia) eq_refl). unfold complete in Cm. cbn [ei esp icells] in Cm.
    destruct (take u c (KSt (dd xs) (projs (length (dd xs)) (v rv)), opT md) uv) as [l|] eqn:T; [|cbn in Cm; discriminate Cm].
    destruct (Tl _ _ T) as [T9 Ll]. rewrite T9. repeat split; reflexivity.
  - specialize (Cm _ ltac:(lia) eq_refl). unfold complete in Cm. cbn [ei elp esp icells eok] in Cm.
    destruct (take u c (KCl (dd xs) true, opT md) uv) as [l|] eqn:T; [|cbn in Cm; discriminate Cm]. destruct (Tl _ _ T) as [T9 Ll]. rewrite T9.
    rewrite (Syms l (dd xs) Ll (Ob l)).
    assert (Gd : g rv = true) by (unfold executes, icond in Xv; cbn in Xv; exact Xv).
    destruct (storeof l 0 u) as [[s o]|] eqn:So.
    + rewrite (storeof_app l u 0 (s, o) So r). repeat split; reflexivity.
    + cbn [isSome orb] in Cm. apply negb_true_iff in Cm.
      assert (So9 : storeof l 0 (u ++ r) = None).
      { destruct (storeof l 0 (u ++ r)) as [[s o]|] eqn:Q; [|reflexivity]. exfalso.
        destruct (storeof_spec _ _ _ _ _ Q) as (a & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
        pose proof (Lk s a ys vs l o Ha Ka) as Pw. unfold partwill in Pw, Cm.
        rewrite nth_error_app1 in Pw by exact Ll. congruence. }
      rewrite So9. specialize (Op md xs g ex nw l ltac:(lia) eq_refl Gd T Cm eq_refl eq_refl).
      rewrite (Syms l (dd xs) Ll (Ob l)) in Op. rewrite Op. repeat split; reflexivity.
  - specialize (Cm _ ltac:(lia) eq_refl). unfold complete in Cm. cbn [ei esp icells] in Cm.
    destruct (take u c (KF f, opT ty0) uv) as [l|] eqn:T; [|cbn in Cm; discriminate Cm]. destruct (Tl _ _ T) as [T9 Ll]. rewrite T9. repeat split; reflexivity.
  - repeat split; reflexivity.
Qed.

Lemma walk_regs_below : forall p c t cnt rel nu h k i, h <= k -> i < h ->
  rg_ (walk p c t cnt rel false nu h) i = rg_ (walk p c t cnt rel false nu k) i.
Proof.
  intros p c t cnt rel nu h k i Lh Li. induction Lh as [|k Lh IH]; [reflexivity|]. rewrite IH. unfold walk.
  rewrite wrun_S_nu. destruct (wrun p c t cnt rel false nu k) as [[r u] o]. unfold rg_, vstep.
  destruct (negb _); [reflexivity|]. destruct (ins p c k r); cbn [fst]; try reflexivity; unfold upd;
    destruct (Nat.eqb_spec i k); try lia; reflexivity.
Qed.

(* what a walk pushes at a slot with a compare and swap *)
Lemma push_elp : forall p c t cnt rel act nu n e md xs g ex nw,
  outs (wrun p c t cnt rel act nu (S n)) = e :: outs (wrun p c t cnt rel act nu n) ->
  ins p c n (rg_ (wrun p c t cnt rel act nu n)) = ICas md xs g ex nw ->
  let lp := take t c (KCl (dd xs) true, opT md) (used_ (wrun p c t cnt rel act nu n)) in
  ei e = ICas md xs g ex nw /\ elp e = lp /\ eexp e = projs (length (dd xs)) (ex (rg_ (wrun p c t cnt rel act nu n))) /\
  (forall q, lp = Some q -> esym e = map (osym t (partobs t q)) (dd xs) /\ In q (used_ (wrun p c t cnt rel act nu (S n)))).
Proof.
  intros p c t cnt rel act nu n e md xs g ex nw. rewrite wrun_S_nu. destruct (wrun p c t cnt rel act nu n) as [[r u] o].
  unfold rg_, used_, outs, vstep. cbn [fst snd]. intros E I. rewrite I in E |- *.
  destruct (negb (executes (ICas md xs g ex nw) r)).
  { exfalso. cbn [snd] in E. apply (f_equal (@length _)) in E. cbn in E. lia. }
  cbn [snd fst icells] in E |- *. injection E as <-. cbn [ei elp eexp esym].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros q L. rewrite L. split; [reflexivity|].
  match goal with |- context [match ?st with Some _ => _ | None => _ end] => idtac end.
  destruct (storeof q 0 t) as [[s o0]|]; cbn [In]; auto.
Qed.
Lemma used_mono : forall p c t cnt rel act nu q n m, n <= m ->
  In q (used_ (wrun p c t cnt rel act nu n)) -> In q (used_ (wrun p c t cnt rel act nu m)).
Proof.
  intros p c t cnt rel act nu q n m L H. induction L as [|m L IH]; [exact H|]. rewrite wrun_S_nu.
  destruct (wrun p c t cnt rel act nu m) as [[r u] o]. unfold used_, vstep in *. cbn [fst snd] in *.
  destruct (negb _); [exact IH|]. destruct (ins p c m r); cbn [fst snd]; try exact IH;
    repeat match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
    repeat (try right); try exact IH.
Qed.

Lemma ev_exec : forall p c t n e,
  outs (wrun p c t [] [] true nuact (S n)) = e :: outs (wrun p c t [] [] true nuact n) ->
  executes (ins p c n (rg_ (wrun p c t [] [] true nuact n))) (rg_ (wrun p c t [] [] true nuact n)) = true.
Proof.
  intros p c t n e. rewrite wrun_S_nu. destruct (wrun p c t [] [] true nuact n) as [[r u] o].
  unfold rg_, outs, vstep. cbn [fst snd]. intros E. destruct (executes (ins p c n r) r); [reflexivity|].
  exfalso. cbn [negb snd] in E. apply (f_equal (@length _)) in E. cbn in E. lia.
Qed.
Lemma ev_cas : forall p c t n e,
  outs (wrun p c t [] [] true nuact (S n)) = e :: outs (wrun p c t [] [] true nuact n) -> is_cas (ei e) = true ->
  exists md xs g ex nw, ins p c n (rg_ (wrun p c t [] [] true nuact n)) = ICas md xs g ex nw.
Proof.
  intros p c t n e E Ic.
  destruct (push_parts p c t [] [] true nuact n e E) as (_ & Ei & _). rewrite Ei in Ic.
  destruct (ins p c n (rg_ (wrun p c t [] [] true nuact n))) as [| |md xs g ex nw| |]; try discriminate Ic. eauto 6.
Qed.

(* a success that only a happened store part shows, at the slot the run stands at, is permitted by
   what storage holds: the store part was in order when it happened, and the run's walk keeps to the
   execution of then as far as that slot *)
Lemma happened_permitted : forall p N T wo c tau cnt rel rs ro k (r : regs) md xs g ex nw q s,
  wf p -> admissible p N T wo -> tau <= length T -> c < length p -> from_T T c rel cnt ->
  (exists mc, cnt = ccnt (firstn tau T) c ++ mc) -> (exists mr, rel = crel (firstn tau T) c ++ mr) ->
  k < N ->
  let t := firstn tau T in
  let nu := nur rs ro in
  let w := fun h => walk p c t cnt rel false nu h in
  (forall i, rg_ (w k) i = r i) ->
  (forall h, h < k -> takes p c rs ro t cnt rel false nu h /\ run_ok p c rs ro t cnt rel h /\
     (is_cas (ins p c h r) = true -> executes (ins p c h r) r = true -> relied_slot p c t rel (w h) (ins p c h r) h (ro h))) ->
  (forall h, h < k -> is_cas (ins p c h r) = true -> executes (ins p c h r) r = true -> vg nu h = true ->
     forall l, take t c (KCl (icells (ins p c h r)) true, opT (tyof (ins p c h r))) (used_ (w h)) = Some l ->
     partwill t l = true \/ jout t rel h (Some l) false = true) ->
  ins p c k r = ICas md xs g ex nw -> g r = true ->
  take t c (KCl (dd xs) true, opT md) (used_ (w k)) = Some q ->
  storeof q 0 t = Some (s, true) -> relfind rel (RT q) = None ->
  fits_exp (projs (length (dd xs)) (ex r)) (map (osym t (partobs t q)) (dd xs)) = true.
Proof.
  intros p N T wo c tau cnt rel rs ro k r md xs g ex nw q s W Ad Lt Lc FT Mc Mr Lk t nu w Rg Wkf Held Ik Gk Tk So Rt.
  assert (Inc : incl (crel t c) rel).
  { destruct Mr as (mr & E). intros z Iz. rewrite E. apply in_or_app. left. exact Iz. }
  pose proof (proj1 Ad) as R. pose proof (proj1 (proj2 Ad)) as Fin.
  assert (RunPre : forall n, run p N (firstn n T)).
  { intros n. apply (run_prefix p N _ (skipn n T)). rewrite firstn_skipn. exact R. }
  assert (Rtt : run p N t) by apply RunPre.
  destruct (storeof_spec _ _ _ _ _ So) as (y & ys & vs & Hy & _ & Ky). rewrite Nat.sub_0_r in Hy.
  assert (Ls : s < tau /\ nth_error T s = Some y).
  { unfold t in Hy. rewrite nth_error_firstn in Hy. destruct (Nat.ltb_spec s tau); [auto|discriminate]. }
  destruct Ls as [Ls HyT]. set (u := firstn s T). set (r2 := firstn (tau - s) (skipn s T)).
  destruct (firstn_snoc T s y HyT) as (_ & _ & Lu). fold u in Lu.
  assert (Et : t = u ++ r2).
  { unfold t, u, r2. replace tau with (s + (tau - s)) at 1 by lia. rewrite <- (firstn_skipn s T) at 1.
    rewrite firstn_app. rewrite length_firstn. replace (Nat.min s (length T)) with s.
    - rewrite firstn_all2 by (rewrite length_firstn; lia). f_equal. f_equal. lia.
    - symmetry. apply Nat.min_l. assert (s < length T) by (apply nth_error_Some; congruence). lia. }
  assert (ET : T = u ++ skipn s T) by (symmetry; apply firstn_skipn).
  assert (Uy : run p N (u ++ [y])).
  { apply (run_prefix p N _ (skipn (S s) T)). rewrite <- app_assoc. cbn [app].
    destruct (firstn_snoc T s y HyT) as (_ & E2 & _). unfold u. rewrite <- E2. exact R. }
  destruct (run_inv _ _ _ _ Uy) as [Ru (Lcy & _ & Py)].
  assert (Cy : pctx y = c).
  { destruct (take_spec _ _ _ _ _ Tk) as (yq & Hq & Cq & _).
    destruct (run_linked p N _ Rtt s y ys vs q true Hy Ky) as (q8 & w8 & Hq8 & Cq8 & _). congruence. }
  destruct Py as [[Io _]|[_ (_ & _ & _ & C4 & _)]].
  2:{ (* early: the evaluation that met its conditions lacked exactly this store part, so it was permitted;
         its walk and the run's agree as far as the slot that takes the load part *)
    assert (Lks : linked t) by exact (run_linked _ _ _ Rtt).
    assert (Eu : firstn s t = u) by (unfold t, u; rewrite firstn_firstn; f_equal; lia).
    assert (Ok : storeof q 0 t = Some (s, true)) by exact So.
    assert (Kyo : exists ys9 vs9, pkd y = KCs ys9 vs9 q true).
    { pose proof (store_once p N t Rtt s y ys vs q true Hy Ky) as _. exists ys, vs. exact Ky. }
    (* q lies before the store part *)
    assert (Lq : q < s).
    { destruct (run_linked p N _ Uy (length u) y ys vs q true) as (q8 & w8 & Hq8 & _ & K8).
      - rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
      - exact Ky.
      - assert (q < length (u ++ [y])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn [length] in H.
        destruct (Nat.eq_dec q s) as [Eq|]; [|lia]. rewrite nth_error_app2 in Hq8 by lia.
        replace (q - length u) with 0 in Hq8 by lia. injection Hq8 as <-. congruence. }
    assert (Gr : forall h, h < k -> (forall i, i < h -> rg_ (w h) i = r i)).
    { intros h Lh i Li. rewrite <- Rg. apply (walk_regs_below p c t cnt rel nu h k i); lia. }
    set (cnt9 := ccnt u c ++ pcnt y). set (rel9 := crel u c ++ prel y ++ ownsh y).
    assert (Et' : t = u ++ y :: skipn (S s) t).
    { destruct (firstn_snoc t s y Hy) as (_ & E2 & _). rewrite Eu in E2. exact E2. }
    assert (Pc : exists mc, cnt = cnt9 ++ mc).
    { destruct Mc as (mc & E). fold t in E. rewrite E, Et'. unfold cnt9, ccnt. rewrite flat_map_app. cbn [flat_map].
      rewrite Cy, Nat.eqb_refl. eexists. rewrite <- !app_assoc. reflexivity. }
    assert (Pr : exists mr, rel = (crel u c ++ prel y) ++ mr).
    { destruct Mr as (mr & E). fold t in E. rewrite E, Et'. unfold crel. rewrite flat_map_app. cbn [flat_map].
      rewrite Cy, Nat.eqb_refl. eexists. rewrite <- !app_assoc. reflexivity. }
    assert (Rl : relied_ok p c rs ro t cnt rel k cnt9 rel9).
    { split.
      - intros j M. apply memn_in in M. apply memn_in. destruct Pc as (mc & E). rewrite E. apply in_or_app. left. exact M.
      - intros key b Lh Ic X. unfold wT. change (RunWalk.walk p c t cnt rel false (nur rs ro) key) with (w key) in *.
        destruct (W c key r (rg_ (w key)) ltac:(intros i Li; symmetry; apply Gr; assumption)) as [I1 I2].
        assert (Ir : ins p c key (rg_ (w key)) = ins p c key r) by (symmetry; exact I1).
        pose proof X as X0. change (wT p c rs ro t cnt rel key) with (w key) in X0.
        assert (Xr9 : executes (ins p c key r) r = true).
        { change (wT p c rs ro t cnt rel key) with (w key) in X, Ic. rewrite Ir in X. unfold executes, icond in *. rewrite I2. exact X. }
        change (wT p c rs ro t cnt rel key) with (w key) in Ic. rewrite Ir in Ic. destruct (Wkf key Lh) as (_ & _ & RS9). specialize (RS9 Ic Xr9).
        assert (F : forall kk, relfind rel9 kk = Some b -> relfind rel kk = Some b \/ (kk = RT q /\ b = true)).
        { intros kk H. unfold rel9 in H. rewrite app_assoc in H. destruct Pr as (mr & E). rewrite E. clear E RS9.
          unfold relfind in *. induction (crel u c ++ prel y) as [|[k0 b0] R9 IH]; cbn [app find fst] in *.
          - right. unfold ownsh in H. rewrite Ky in H. cbn [find fst] in H.
            destruct kk as [j|j]; cbn [rkey_eqb] in H; [|discriminate H].
            destruct (Nat.eqb_spec q j) as [->|]; [|discriminate H]. injection H as <-. auto.
          - destruct (rkey_eqb k0 kk); [auto|exact (IH H)]. }
        split.
        + intros H. destruct (F _ H) as [H1|[Q _]]; [|discriminate Q]. apply RS9. left. exact H1.
        + destruct (w key) as [[r9 u9] o9] eqn:Wk. intros q9 Tq H. unfold rg_ in Ir, X0. cbn [fst] in Ir, X0. rewrite Ir in Tq.
          destruct (F _ H) as [H1|[Q _]].
          * apply RS9. right. exists q9. split; [exact Tq|exact H1].
          * injection Q as ->. exfalso.
            (* the slot that takes q is the one the run stands at *)
            assert (In q (used_ (w (S key)))).
            { change (w (S key)) with (wrun p c t cnt rel false nu (S key)). rewrite wrun_S_nu.
              change (wrun p c t cnt rel false nu key) with (w key). rewrite Wk. unfold used_, vstep.
              rewrite X0. cbn [negb]. rewrite Ir. destruct (ins p c key r) as [| |md9 xs9 g9 e9 n9| |]; try discriminate Ic.
              cbv zeta. cbn [tyof icells] in Tq |- *. rewrite Tq. cbn [fst snd].
              destruct (storeof q 0 t) as [[s9 o9']|]; cbn [fst snd In]; auto. }
            assert (In q (used_ (w k))) by (apply (used_mono p c t cnt rel false nu q (S key) k); [lia|assumption]).
            destruct (take_spec _ _ _ _ _ Tk) as (_ & _ & _ & _ & Nq). contradiction. }
    pose proof (walk_prefix p N c rs ro t cnt rel W Rtt s cnt9 rel9 k ltac:(assert (s < length t) by (apply nth_error_Some; congruence); lia)
                  Rl (fun h Lh => proj1 (Wkf h Lh)) (fun h Lh => proj1 (proj2 (Wkf h Lh)))) as WP.
    cbv zeta in WP. rewrite Eu in WP. change (wT p c rs ro t cnt rel k) with (w k) in WP.
    change (nur rs ro) with nu in WP. destruct WP as (Wr & Wu & _).
    change (RunWalk.walk p c u cnt9 rel9 false nu k) with (wrun p c u cnt9 rel9 false nu k) in Wr, Wu.
    set (v := wrun p c u cnt9 rel9 false nu k) in *.
    (* the evaluation of that walk at slot k takes q too *)
    assert (Tv : take u c (KCl (dd xs) true, opT md) (used_ v) = Some q).
    { rewrite Wu, <- Eu, take_cut, Tk. unfold cut. destruct (Nat.ltb_spec q s); [reflexivity|lia]. }
    assert (Iv : ins p c k (rg_ v) = ICas md xs g ex nw /\ ieval (ICas md xs g ex nw) (rg_ v) = ieval (ICas md xs g ex nw) r).
    { destruct (W c k r (rg_ v) ltac:(intros i Li; rewrite Wr; symmetry; apply Rg)) as [I1 I2].
      rewrite Ik in I1, I2. split; [symmetry; exact I1|symmetry; exact I2]. }
    destruct Iv as [Iv Ev]. cbn [ieval] in Ev. injection Ev as Eg Ee En.
    assert (E1 : exists e1, In e1 (outs (wrun p c u cnt9 rel9 false nu (S k))) /\ elp e1 = Some q /\
                   esym e1 = map (osym u (partobs u q)) (dd xs) /\ eexp e1 = projs (length (dd xs)) (ex r)).
    { rewrite wrun_S_nu. fold v. destruct v as [[rv uv] ov] eqn:Ve. unfold vstep, outs.
      unfold rg_ in Iv, Eg, Ee. cbn [fst] in Iv, Eg, Ee. unfold used_ in Tv. cbn [fst snd] in Tv.
      rewrite Iv. assert (Xv : executes (ICas md xs g ex nw) rv = true) by (unfold executes, icond; cbn; rewrite Eg; exact Gk).
      rewrite Xv. cbn [negb icells]. cbv zeta. rewrite Tv. cbn [snd]. eexists. split; [left; reflexivity|].
      cbn [elp esym eexp]. rewrite Ee. auto. }
    destruct E1 as (e1 & I1 & El1 & Es1 & Ex1).
    specialize (C4 nu). unfold with_x in C4. rewrite Cy in C4. fold cnt9 rel9 in C4. unfold perform in C4.
    apply cond4_in in C4. destruct C4 as (e0 & I0 & L0). apply in_rev in I0.
    apply lacks_kcv_of in L0. cbn [fst psig] in L0. rewrite Ky in L0. unfold lacks_kcv in L0. destruct (ei e0) eqn:Ei0; try discriminate L0.
    repeat (apply andb_true_iff in L0; destruct L0 as [L0 ?]).
    destruct (elp e0) as [l0|] eqn:El0; [|discriminate]. apply Nat.eqb_eq in L0. subst l0.
    assert (e0 = e1).
    { apply (lp_once p c u cnt9 rel9 false nu N e0 e1 q (run_linked _ _ _ Ru)); [exact I0| |exact El0|exact El1].
      destruct (val_later p c u cnt9 rel9 false nu (S k) N ltac:(lia)) as (_ & z & Ez & _). cbv zeta in Ez. rewrite Ez. apply in_or_app. right. exact I1. }
    subst e0.
    match goal with H : negb true || _ = true |- _ => cbn [negb orb] in H; rewrite Es1, Ex1 in H; rename H into Fin9 end.
    rewrite <- Fin9. f_equal. rewrite Et'. apply map_ext. intros z. apply osym_app; [exact (run_obs p N u Ru)|].
    assert (q < length u) by lia. assumption. }
  (* in order: the evaluation that received it was permitted *)
  unfold inorder in Io. rewrite Cy in Io.
  destruct (find (fun e => negb (complete u e)) (actual p u c N)) as [e0|] eqn:F; [|discriminate].
  rewrite Ky in Io. apply andb_prop in Io. destruct Io as [Io _].
  repeat (apply andb_true_iff in Io; destruct Io as [Io ?]).
  rename H into Perm. rename Io into Ic0.
  destruct (elp e0) as [l0|] eqn:El0; [|discriminate]. cbn [negb orb] in Perm.
  match goal with H : Nat.eqb q l0 = true |- _ => apply Nat.eqb_eq in H; subst l0 end.
  destruct (first_incomplete p c u _ N e0 F) as (j & Lj & Eo & Cmp0).
  set (V := fun n => wrun p c u [] [] true nuact n) in *.
  assert (Cmp : forall h e, h < j -> outs (V (S h)) = e :: outs (V h) -> complete u e = true).
  { intros h e Lh E. specialize (Cmp0 h e Lh E). apply negb_false_iff in Cmp0. exact Cmp0. }
  assert (Ob : forall l y9 w9, obsat (partobs u l) y9 = Some w9 -> w9 < length u).
  { intros l y9 w9 H. unfold partobs in H. destruct (nth_error u l) as [q9|] eqn:Hq; [|discriminate H].
    destruct (run_obs p N u Ru l q9 y9 w9 Hq H) as (A & _).
    assert (l < length u) by (apply nth_error_Some; congruence). lia. }
  assert (PwU : forall l, l < length u -> partwill T l = partwill u l).
  { intros l Ll. unfold partwill. rewrite ET at 1. rewrite nth_error_app1 by exact Ll. reflexivity. }
  (* the finished execution keeps to u's as far as j *)
  assert (AlignT : forall h, h <= j -> rg_ (wrun p c T [] [] true nuact h) = rg_ (V h) /\
                                     used_ (wrun p c T [] [] true nuact h) = used_ (V h) /\
                                     outs (wrun p c T [] [] true nuact h) = outs (V h)).
  { assert (Pt : forall s9 y9 xs9 vs9 l ok, nth_error (u ++ skipn s T) s9 = Some y9 -> pkd y9 = KCs xs9 vs9 l ok ->
              partwill (u ++ skipn s T) l = true).
    { rewrite <- ET. intros s9 y9 xs9 vs9 l ok H K. exact (run_partwill p N T R s9 y9 xs9 vs9 l ok H K). }
    pose proof (align p c u (skipn s T) [] [] true nuact j Pt Cmp ltac:(intros; reflexivity)) as [_ A].
    rewrite <- ET in A. exact (A Ob). }
  (* what a successful evaluation of the finished execution says of its load part *)
  assert (FinOk : forall ef l, In ef (fin p N T c) -> is_cas (ei ef) = true -> elp ef = Some l -> eok ef = true ->
             partwill T l = true).
  { intros ef l Ie Ic El Ok. destruct (ev_pushed p c T N ef Ie) as (_ & _ & Eo9 & _).
    destruct (step_shape p T c (eslot ef) ef Eo9) as (Sh & _ & _). pose proof (sh_i _ _ _ _ _ _ _ Sh) as Ei.
    rewrite Ei in Ic.
    destruct (ins p c (eslot ef) (rg_ (St p c T (eslot ef)))) as [| |md9 xs9 g9 e9 n9| |] eqn:I9; try discriminate Ic.
    destruct (sh_cas _ _ _ _ _ _ _ Sh _ _ _ _ _ I9) as (_ & _ & _ & H9). destruct (H9 l El) as (_ & _ & Ok9).
    rewrite Ok in Ok9. destruct (storeof l 0 T) as [[s9 o9]|] eqn:S9; [|discriminate Ok9].
    destruct (storeof_spec _ _ _ _ _ S9) as (a9 & ys9 & vs9 & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
    exact (run_partwill p N T R s9 a9 ys9 vs9 l o9 Ha Ka). }
  assert (InFin : forall ef kb, find (keyed kb) (actual p T c N) = Some ef -> In ef (fin p N T c) /\ keyed kb ef = true).
  { intros ef kb H. apply find_some in H. destruct H as [H K]. split; [|exact K].
    unfold actual, perform in H. apply in_rev in H. exact H. }
  assert (Fk : forall key, relfind rel key = Some true -> (exists ef, In ef (fin p N T c) /\ keyed key ef = true /\ eok ef = true)
                \/ (exists l, key = RT l /\ partwill T l = true)).
  { intros key H. destruct (proj2 FT key true H) as [(k' & Q & I)|(l9 & s8 & -> & S8)].
    2:{ right. exists l9. split; [reflexivity|].
        destruct (storeof_spec _ _ _ _ _ S8) as (a8 & ys8 & vs8 & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
        exact (run_partwill p N T R s8 a8 ys8 vs8 l9 true Ha Ka). }
    left. apply rkey_eq in Q. subst k'.
    unfold finishedb in Fin. rewrite forallb_forall in Fin. specialize (Fin c ltac:(apply in_seq; lia)).
    unfold ctx_finished in Fin. apply andb_true_iff in Fin. destruct Fin as [_ Fc]. rewrite forallb_forall in Fc.
    specialize (Fc _ I). cbn [fst snd] in Fc.
    destruct (find (keyed key) (actual p T c N)) as [ef|] eqn:Ff; [|discriminate].
    destruct (InFin _ _ Ff) as [A B]. exists ef. split; [exact A|]. split; [exact B|]. apply eqb_prop. exact Fc. }
  (* the run's walk keeps to u's as far as j and k both reach *)
  assert (AlignW : forall h, h <= Nat.min j k -> rg_ (w h) = rg_ (V h) /\ used_ (w h) = used_ (V h) /\ outs (w h) = outs (V h)).
  { assert (Pt : forall s9 y9 xs9 vs9 l ok, nth_error (u ++ r2) s9 = Some y9 -> pkd y9 = KCs xs9 vs9 l ok ->
              partwill (u ++ r2) l = true).
    { rewrite <- Et. intros s9 y9 xs9 vs9 l ok H K. exact (run_partwill p N t Rtt s9 y9 xs9 vs9 l ok H K). }
    assert (Op : forall h md9 xs9 g9 e9 n9 l, h < Nat.min j k -> ins p c h (rg_ (V h)) = ICas md9 xs9 g9 e9 n9 ->
               g9 (rg_ (V h)) = true -> take u c (KCl (dd xs9) true, opT md9) (used_ (V h)) = Some l -> partwill u l = false ->
               used_ (wrun p c (u ++ r2) cnt rel false nu h) = used_ (V h) ->
               rg_ (wrun p c (u ++ r2) cnt rel false nu h) = rg_ (V h) ->
               (match relfind rel (RT l) with
                | Some b => b
                | None => match relfind rel (RS h) with
                          | Some b => b
                          | None => vg nu h && fits_exp (projs (length (dd xs9)) (e9 (rg_ (V h))))
                                                        (map (osym (u ++ r2) (partobs (u ++ r2) l)) (dd xs9))
                          end
                end) = false).
    { intros h md9 xs9 g9 e9 n9 l Lh Ih Gh Th Ph Uh Rh. rewrite <- Et in Uh, Rh |- *.
      assert (Ll : l < length u).
      { destruct (take_spec _ _ _ _ _ Th) as (y9 & Hy9 & _). apply nth_error_Some. congruence. }
      assert (Nt : relfind rel (RT l) <> Some true).
      { intros Q. destruct (Fk _ Q) as [(ef & A & B & C)|(l8 & K8 & P8)].
        2:{ injection K8 as <-. rewrite PwU in P8 by exact Ll. congruence. }
        unfold keyed in B. apply andb_true_iff in B. destruct B as [B1 B2].
        destruct (elp ef) as [l9|] eqn:El; [|discriminate]. apply Nat.eqb_eq in B2. subst l9.
        pose proof (FinOk ef l A B1 El C) as P9. rewrite PwU in P9 by exact Ll. congruence. }
      assert (Ns : relfind rel (RS h) <> Some true).
      { intros Q. destruct (Fk _ Q) as [(ef & A & B & C)|(l8 & K8 & _)]; [|discriminate K8].
        unfold keyed in B. apply andb_true_iff in B. destruct B as [B1 B2].
        apply Nat.eqb_eq in B2. destruct (ev_pushed p c T N ef A) as (_ & _ & Eo9 & _).
        destruct (step_shape p T c (eslot ef) ef Eo9) as (Sh & _ & _). rewrite B2 in Sh.
        destruct (AlignT h ltac:(lia)) as (A1 & A2 & _).
        change (wrun p c T [] [] true nuact h) with (St p c T h) in A1, A2. rewrite A1, A2 in Sh.
        destruct (sh_cas _ _ _ _ _ _ _ Sh _ _ _ _ _ Ih) as (El & _).
        assert (Tl : take T c (KCl (dd xs9) true, opT md9) (used_ (V h)) = Some l).
        { rewrite ET. apply take_longer. exact Th. }
        rewrite Tl in El. pose proof (FinOk ef l A B1 El C) as P9. rewrite PwU in P9 by exact Ll. congruence. }
      destruct (relfind rel (RT l)) as [[|]|] eqn:R1; [congruence|reflexivity|].
      destruct (relfind rel (RS h)) as [[|]|] eqn:R2; [congruence|reflexivity|].
      destruct (vg nu h) eqn:Vg; [|reflexivity]. exfalso.
      (* the run succeeds there only where its walk holds a success *)
      assert (Ag : forall i, i < h -> rg_ (V h) i = r i).
      { intros i Li. rewrite <- Rh, <- Rg. apply (walk_regs_below p c t cnt rel nu h k i); lia. }
      destruct (W c h (rg_ (V h)) r Ag) as [I1 I2]. rewrite Ih in I1, I2. symmetry in I1. cbn [ieval] in I2.
      assert (Xh : executes (ins p c h r) r = true).
      { rewrite I1. unfold executes, icond. cbn. injection I2 as I2 _ _. rewrite <- I2. exact Gh. }
      destruct (Held h ltac:(lia) ltac:(rewrite I1; reflexivity) Xh Vg l) as [Q|Q].
      - rewrite I1. cbn [tyof icells]. unfold w. change (walk p c t cnt rel false nu h) with (wrun p c t cnt rel false nu h).
        rewrite Uh, Et. apply take_longer. exact Th.
      - assert (partwill t l = partwill u l) by (unfold partwill; rewrite Et, nth_error_app1 by exact Ll; reflexivity). congruence.
      - unfold jout in Q. rewrite R1, R2 in Q. destruct (storeof l 0 t) as [[s9 o9]|] eqn:S9; [|discriminate Q].
        destruct (storeof_spec _ _ _ _ _ S9) as (a9 & ys9 & vs9 & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
        pose proof (run_partwill p N t Rtt s9 a9 ys9 vs9 l o9 Ha Ka) as P9.
        assert (partwill t l = partwill u l) by (unfold partwill; rewrite Et, nth_error_app1 by exact Ll; reflexivity). congruence. }
    assert (Cmp' : forall h e, h < Nat.min j k -> outs (V (S h)) = e :: outs (V h) -> complete u e = true)
      by (intros h e Lh; apply Cmp; lia).
    pose proof (align p c u r2 cnt rel false nu (Nat.min j k) Pt Cmp' Op) as [_ A].
    rewrite <- Et in A. exact (A Ob). }
  (* the slot the run stands at is the slot that received the store part *)
  assert (TakeAt : forall h, h <= Nat.min j k -> rg_ (V h) = rg_ (w h)) by (intros h Lh; symmetry; apply AlignW; exact Lh).
  assert (E0 : elp e0 = Some q) by exact El0.
  assert (KJ : k = j).
  { destruct (lt_eq_lt_dec k j) as [[Lkj|]|Ljk]; [|assumption|]; exfalso.
    - destruct (AlignW k ltac:(lia)) as (A1 & A2 & _).
      assert (Ag : forall i, i < k -> rg_ (V k) i = r i) by (intros i Li; rewrite <- A1; apply Rg).
      destruct (W c k (rg_ (V k)) r Ag) as [I1 I2]. rewrite <- I1 in Ik. rewrite Ik in I2. cbn [ieval] in I2.
      assert (Gv : g (rg_ (V k)) = true) by (injection I2 as I2 _ _; rewrite I2; exact Gk).
      assert (Xv : executes (ins p c k (rg_ (V k))) (rg_ (V k)) = true) by (rewrite Ik; unfold executes, icond; cbn; exact Gv).
      destruct (walk_push p c u [] [] true nuact k Xv ltac:(change (ins p c k (rg_ (V k)) <> INop); rewrite Ik; discriminate)) as (ek & Ek & _ & Eik).
      change (wrun p c u [] [] true nuact (S k)) with (V (S k)) in Ek.
      change (wrun p c u [] [] true nuact k) with (V k) in Ek, Eik. rewrite Ik in Eik.
      pose proof (Cmp k ek Lkj Ek) as Ck. unfold complete in Ck. rewrite Eik in Ck.
      destruct (push_elp p c u [] [] true nuact k ek md xs g ex nw Ek Ik) as (_ & El & _ & Us). change (wrun p c u [] [] true nuact k) with (V k) in El, Us.
      rewrite El in Ck.
      destruct (take u c (KCl (dd xs) true, opT md) (used_ (V k))) as [l|] eqn:Tl; [|discriminate Ck].
      assert (l = q).
      { unfold w in Tk. change (walk p c t cnt rel false nu k) with (wrun p c t cnt rel false nu k) in Tk, A2.
        unfold w in A2. change (walk p c t cnt rel false nu k) with (wrun p c t cnt rel false nu k) in A2.
        rewrite A2, Et in Tk. rewrite (take_longer u r2 c _ _ l Tl) in Tk. congruence. }
      subst l.
      assert (Uq : In q (used_ (V j))).
      { apply (used_mono p c u [] [] true nuact q (S k) j); [lia|]. exact (proj2 (Us q eq_refl)). }
      destruct (ev_cas p c u j e0 Eo Ic0) as (md9 & xs9 & g9 & e9 & n9 & I9).
      destruct (push_elp p c u [] [] true nuact j e0 md9 xs9 g9 e9 n9 Eo I9) as (_ & El0' & _).
      rewrite E0 in El0'. symmetry in El0'. destruct (take_spec _ _ _ _ _ El0') as (_ & _ & _ & _ & Nq). exact (Nq Uq).
    - (* the walk takes it at j already *)
      destruct (AlignW j ltac:(lia)) as (A1 & A2 & _).
      destruct (ev_cas p c u j e0 Eo Ic0) as (md9 & xs9 & g9 & e9 & n9 & I9).
      destruct (push_elp p c u [] [] true nuact j e0 md9 xs9 g9 e9 n9 Eo I9) as (_ & El0' & _).
      rewrite E0 in El0'. change (wrun p c u [] [] true nuact j) with (V j) in El0'. symmetry in El0'.
      assert (Iw : ins p c j (rg_ (wrun p c t cnt rel false nu j)) = ICas md9 xs9 g9 e9 n9).
      { unfold w in A1. change (walk p c t cnt rel false nu j) with (wrun p c t cnt rel false nu j) in A1. rewrite A1. exact I9. }
      assert (Xw : executes (ins p c j (rg_ (wrun p c t cnt rel false nu j))) (rg_ (wrun p c t cnt rel false nu j)) = true).
      { unfold w in A1. change (walk p c t cnt rel false nu j) with (wrun p c t cnt rel false nu j) in A1. rewrite A1.
        exact (ev_exec p c u j e0 Eo). }
      destruct (walk_push p c t cnt rel false nu j Xw ltac:(rewrite Iw; discriminate)) as (ej & Ej & _ & _).
      destruct (push_elp p c t cnt rel false nu j ej md9 xs9 g9 e9 n9 Ej Iw) as (_ & _ & _ & H9).
      assert (Tw : take t c (KCl (dd xs9) true, opT md9) (used_ (wrun p c t cnt rel false nu j)) = Some q).
      { unfold w in A2. change (walk p c t cnt rel false nu j) with (wrun p c t cnt rel false nu j) in A2.
        rewrite A2, Et. apply take_longer. exact El0'. }
      destruct (H9 q Tw) as [_ Uw].
      assert (Uk : In q (used_ (w k))).
      { unfold w. change (walk p c t cnt rel false nu k) with (wrun p c t cnt rel false nu k).
        exact (used_mono p c t cnt rel false nu q (S j) k Ljk Uw). }
      destruct (take_spec _ _ _ _ _ Tk) as (_ & _ & _ & _ & Nq). exact (Nq Uk). }
  subst k. destruct (AlignW j ltac:(lia)) as (A1 & A2 & _).
  assert (Ag : forall i, i < j -> rg_ (V j) i = r i) by (intros i Li; rewrite <- A1; apply Rg).
  destruct (W c j (rg_ (V j)) r Ag) as [I1 I2]. rewrite <- I1 in Ik. rewrite Ik in I2. cbn [ieval] in I2.
  assert (Ex9 : ex (rg_ (V j)) = ex r) by (injection I2 as _ I2 _; exact I2).
  destruct (push_elp p c u [] [] true nuact j e0 md xs g ex nw Eo Ik) as (_ & El0' & Ee & H9).
  rewrite E0 in El0'. symmetry in El0'. destruct (H9 q El0') as [Es0 _].
  change (rg_ (wrun p c u [] [] true nuact j)) with (rg_ (V j)) in Ee.
  rewrite <- Ex9, <- Ee.
  cut (map (osym t (partobs t q)) (dd xs) = esym e0); [intros Same; rewrite Same; exact Perm|].
  rewrite Es0.
  assert (Lq : q < length u).
  { destruct (take_spec _ _ _ _ _ El0') as (y9 & Hy9 & _). apply nth_error_Some. congruence. }
  assert (Po : partobs t q = partobs u q) by (unfold partobs; rewrite Et, nth_error_app1 by exact Lq; reflexivity).
  rewrite Po, Et. apply map_ext. intros z. apply osym_prefix_. exact (Ob q).
Qed.

Theorem outs_proved : H_start H_outs.
Proof.
  intros p N T wo W Cf Bd Ad tau Lt Mb L sl s K Re Is Ma MemA Hcf x Hx c Lc Rv s1 S1 Own Le1.
  intros ext s2 I Lk md xs g ex nw k Ei Gd w b Hb. right.
  pose proof (proj1 Ad) as R.
  destruct (slot_push p N c _ _ _ s1 W ext s2 md xs g ex nw Cf ltac:(eexists; eapply reach_steps; [exact Re|exact S1]) I Lk Ei Gd) as (nu & e & Ie & Es & Ic & El & _ & _ & Eo).
  fold k in Es, El, Eo. fold w in El, Eo.
  pose proof (walk_consistent p N T c tau x R Hx nu) as C. cbv zeta in C.
  set (t := firstn tau T) in *. set (cnt := ccnt t c ++ (if Nat.eqb (pctx x) c then pcnt x else [])) in *.
  set (rel := crel t c ++ (if Nat.eqb (pctx x) c then own_rel p t x N else [])) in *.
  set (lp := take t c (KCl (dd xs) true, opT md) (used_ w)) in *.
  assert (Eok : eok e = b).
  { destruct Hb as [Hb|(q & Tq & Hb)].
    - apply (entry_is rel _ e (RS k) b C Ie Ic Hb). unfold keyed. rewrite Ic, Es. cbn [andb]. apply Nat.eqb_refl.
    - apply (entry_is rel _ e (RT q) b C Ie Ic Hb). unfold keyed. rewrite Ic, El, Tq. cbn [andb]. apply Nat.eqb_refl. }
  rewrite <- Eok, Eo. symmetry. apply (jout_held t rel k lp _ b). exact Hb.
Qed.

Theorem joint_from_obs : H_start H_obs -> H_start H_joint.
Proof.
  intros HO p N T wo W Cf Bd Ad tau Lt Mb L sl s K Re Is Ma MemA Hcf x Hx c Lc Rv s1 S1 Own Le1.
  intros ext s2 I Lk md xs g ex nw k Ei Gd w J.
  pose proof (HO p N T wo W Cf Bd Ad tau Lt Mb L sl s K Re Is Ma MemA Hcf x Hx c Lc Rv s1 S1 Own Le1 ext s2 I Lk) as O.
  cbv zeta in O. fold k in O. rewrite Ei in O.
  assert (Xr : executes (ICas md xs g ex nw) (sr s2 c) = true) by (unfold executes, icond; cbn; exact Gd).
  specialize (O Xr eq_refl). destruct O as [Ra|[Ob Co]]; [left; exact Ra|right].
  cbn [tyof is_cas icells] in Ob, Co. fold w in Ob, Co.
  pose proof (proj1 Ad) as R.
  destruct (slot_push p N c _ _ _ s1 W ext s2 md xs g ex nw Cf ltac:(eexists; eapply reach_steps; [exact Re|exact S1]) I Lk Ei Gd) as (nu & e & Ie & Es & Ic & El & Sy & Ex & Eo).
  fold k in Es, El, Sy, Eo. fold w in El, Sy, Eo.
  pose proof (walk_consistent p N T c tau x R Hx nu) as C. cbv zeta in C.
  set (t := firstn tau T) in *. set (cnt := ccnt t c ++ (if Nat.eqb (pctx x) c then pcnt x else [])) in *.
  set (rel := crel t c ++ (if Nat.eqb (pctx x) c then own_rel p t x N else [])) in *.
  set (lp := take t c (KCl (dd xs) true, opT md) (used_ w)) in *.
  (* what the slot observes is what storage holds *)
  assert (Sym : esym e = map (sm s2) (dd xs)).
  { rewrite Sy. destruct lp as [q|]; [exact Ob|]. destruct (memn k cnt) eqn:M; [exact (Co eq_refl)|reflexivity]. }
  assert (Ok : eok e = true).
  { rewrite Eo, <- Sy, Sym.
    assert (Held : forall a, jout t rel k lp a = true \/ (a = false /\ jout t rel k lp a = false)).
    { intros a. unfold jout in J |- *.
      destruct (match lp with Some q => storeof q 0 t | None => None end) as [[s9 o]|]; [left; exact J|].
      destruct (match lp with Some q => relfind rel (RT q) | None => None end) as [b1|]; [left; exact J|].
      destruct (relfind rel (RS k)) as [b2|]; [left; exact J|discriminate J]. }
    destruct (Held (fits_exp (projs (length (dd xs)) (ex (sr s2 c))) (map (sm s2) (dd xs)))) as [H|[_ H]]; [exact H|].
    exfalso. destruct (Held true) as [H1|[H1 _]]; [|discriminate H1].
    unfold jout in H, H1, J.
    destruct (match lp with Some q => storeof q 0 t | None => None end) as [[s9 o]|]; [congruence|].
    destruct (match lp with Some q => relfind rel (RT q) | None => None end) as [b1|]; [congruence|].
    destruct (relfind rel (RS k)) as [b2|]; [congruence|discriminate J]. }
  rewrite <- Sym, <- Ex.
  destruct (existsb (fun kb => keyed (fst kb) e) rel) eqn:Rl; [exact (success_permitted rel _ e C Ie Ic Ok Rl)|].
  (* the success is a happened store part's and nothing is relied on *)
  assert (NoK : forall key, keyed key e = true -> relfind rel key = None).
  { intros key Kk. destruct (relfind rel key) as [b9|] eqn:F; [|reflexivity]. exfalso.
    apply relfind_in in F. destruct F as (k' & Q & I9). apply rkey_eq in Q. subst k'.
    assert (existsb (fun kb => keyed (fst kb) e) rel = true)
      by (apply existsb_exists; exists (key, b9); split; [exact I9|exact Kk]). congruence. }
  assert (Ks : relfind rel (RS k) = None).
  { apply NoK. unfold keyed. rewrite Ic. cbn [andb]. rewrite Es. apply Nat.eqb_refl. }
  unfold jout in J. destruct lp as [q|] eqn:Elp.
  2:{ rewrite Ks in J. discriminate J. }
  assert (Kt : relfind rel (RT q) = None).
  { apply NoK. unfold keyed. rewrite Ic, El. cbn [andb]. apply Nat.eqb_refl. }
  rewrite Kt, Ks in J. destruct (storeof q 0 t) as [[s9 [|]]|] eqn:So; try discriminate J.
  rewrite Sym, Ex. rewrite <- Sym at 1. rewrite Sym.
  assert (Ob9 : map (osym t (partobs t q)) (dd xs) = map (sm s2) (dd xs)) by exact Ob.
  rewrite <- Ob9.
  assert (FT : from_T T c rel cnt).
  { unfold rel, cnt, t. destruct (Nat.eqb_spec (pctx x) c) as [E|E]; [exact (from_own p N T R tau x c Hx E)|].
    rewrite !app_nil_r. destruct (firstn_snoc T tau x Hx) as (_ & E2 & _). split.
    - intros j9 I9. rewrite E2. unfold ccnt. rewrite flat_map_app. apply in_or_app. left. exact I9.
    - intros k9 b9 H. unfold relfind in H. destruct (find _ _) as [[k' b']|] eqn:F; [|discriminate]. injection H as ->.
      apply find_some in F. destruct F as [I9 Q]. cbn [fst] in Q. left. exists k'. split; [exact Q|].
      rewrite E2. unfold crel. rewrite flat_map_app. apply in_or_app. left. exact I9. }
  apply (happened_permitted p N T wo c tau cnt rel (rsO p c s2) (roO c s2) k (sr s2 c) md xs g ex nw q s9 W Ad
           ltac:(lia) Lc FT).
  - eexists. reflexivity.
  - eexists. reflexivity.
  - exact Lk.
  - exact (iv_regs _ _ _ _ _ _ _ _ _ I).
  - intros h Lh. destruct (iv_ok _ _ _ _ _ _ _ _ _ I h Lh) as (_ & A9 & B9 & C9). auto.
  - intros h Lh Ic9 X9 Vg l Tl. exact (iv_held _ _ _ _ _ _ _ _ _ I h Lh Ic9 X9 Vg l Tl).
  - exact Ei.
  - exact Gd.
  - exact Elp.
  - exact So.
  - exact Kt.
Qed.

Theorem walk_from_obs : H_start H_obs -> H_walk.
Proof. intros HO. exact (walk_from HO (joint_from_obs HO) outs_proved). Qed.
End WithInit.
