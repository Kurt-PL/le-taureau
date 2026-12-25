(* M.2.6.4, M.2.6.6 and the fenced theorem for programmes without a common bound on their slots.

   The execution is admissible with its evaluations within some N of each context and ends there.
   The programme cut after N, with one more guard() in the courses that differ from the
   execution's, is bounded and admits the same execution; its interleavings are those of p as far
   as slot N.  The added guard() keeps the cut from separating an access from the guard() after it:
   where p has begun one of four evaluations just below N, the cut completes that one. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Values Fenced Persistence RunsRace Orders AccessFacts GuardOrder RunWalk Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended TwoRuns LoadReadOrRace CountedReads RunInvariant WalkBelowStop SlotInduction WalkToRun JointOutcomes LoadObservation.
Import ListNotations.

(* M.2.6.6: the three facts about the replay put together, without premises. *)
Theorem run_holds : forall {Ini : Init}, H_run.
Proof. intros Ini. exact (run_from_walk (walk_from_obs obs_proved)). Qed.

(* M.2.6.6 *)
Lemma race_free_sc : II_race_free_sc.
Proof. intros Ini. exact (race_free_sc_from_run run_holds). Qed.

(* the execution is over at N: no context evaluates anything from slot N on *)
Definition ends {Ini : Init} (p : prog) (N : nat) (t : trace) : Prop :=
  forall c k, N <= k -> ins p c k (actregs p t c N) = INop.
(* a complete interleaving of p, whatever its length, with the registers and storage of (t, wo) *)
Definition as_interleaving_at {I0 : Init} (p : prog) (N : nat) (t : trace) (wo : cell -> list wid) : Prop :=
  exists l g, srunI p init l g /\ (forall c, c < length p -> sp g c = N) /\
    (forall c k, sp g c <= k -> ins p c k (sr g c) = INop) /\
    (forall c j, c < length p -> j < N -> sr g c j = outreg p N t c j) /\ (forall x, sm g x = outmem t wo x).
(* no interleaving has a race, those that are not yet over included *)
Definition race_free_all (p : prog) (m : cell -> val) : Prop := forall l g, srunI p m l g -> ~ race p l g.

Section Cut.
Context {Ini : Init}.
Variables (p : prog) (N : nat) (A : nat -> regs).

Definition agrees (c : nat) (r : regs) : bool := forallb (fun j => Nat.eqb (r j) (A c j)) (seq 0 N).
(* how many evaluations of a guard() the programme f has begun with just below N *)
Definition begun (f : nat -> regs -> instr) (r : regs) : nat :=
  if Nat.leb 3 N && isfn (four 0) (f (N - 3) r) && isfn (four 1) (f (N - 2) r) && isfn (four 2) (f (N - 1) r) then 3
  else if Nat.leb 2 N && isfn (four 0) (f (N - 2) r) && isfn (four 1) (f (N - 1) r) then 2
  else if Nat.leb 1 N && isfn (four 0) (f (N - 1) r) then 1 else 0.
(* slot N + j where a guard() is added: the one begun is completed, or it is one evaluation *)
Definition tail_ (a j : nat) : instr :=
  if Nat.eqb a 0 then (if Nat.eqb j 0 then IFn FFull else INop) else if Nat.ltb (a + j) 4 then IFn (four (a + j)) else INop.
Definition cut1 (c : nat) (f : nat -> regs -> instr) : nat -> regs -> instr :=
  fun k r => if k <? N then f k r else if negb (agrees c r) then tail_ (begun f r) (k - N) else INop.
Definition pcut : prog := map (fun c => cut1 c (code p c)) (seq 0 (length p)).

Lemma cut_len : length pcut = length p.
Proof. unfold pcut. rewrite length_map, length_seq. reflexivity. Qed.
Lemma cut_ins : forall c k r, ins pcut c k r = if c <? length p then cut1 c (code p c) k r else INop.
Proof.
  intros c k r. unfold ins, code at 1. unfold pcut. destruct (Nat.ltb_spec c (length p)) as [L|L].
  - rewrite nth_indep with (d' := (fun c0 => cut1 c0 (code p c0)) 0) by (rewrite length_map, length_seq; exact L).
    rewrite (map_nth (fun c0 => cut1 c0 (code p c0))), seq_nth by exact L. reflexivity.
  - rewrite nth_overflow by (rewrite length_map, length_seq; exact L). reflexivity.
Qed.
Lemma no_ctx : forall c k r, length p <= c -> ins p c k r = INop.
Proof. intros c k r L. unfold ins, code. rewrite nth_overflow by exact L. reflexivity. Qed.
Lemma cut_below : forall c k r, k < N -> ins pcut c k r = ins p c k r.
Proof.
  intros c k r L. rewrite cut_ins. destruct (Nat.ltb_spec c (length p)) as [Lc|Lc].
  - unfold cut1, ins. destruct (Nat.ltb_spec k N); [reflexivity|lia].
  - symmetry. apply no_ctx. exact Lc.
Qed.
Lemma tail_fn : forall a j, (exists f, tail_ a j = IFn f) \/ tail_ a j = INop.
Proof. intros a j. unfold tail_. destruct (Nat.eqb a 0); [destruct (Nat.eqb j 0)|destruct (Nat.ltb (a + j) 4)]; eauto. Qed.
Lemma cut_above : forall c k r, N <= k -> (exists f, ins pcut c k r = IFn f) \/ ins pcut c k r = INop.
Proof.
  intros c k r L. rewrite cut_ins. destruct (c <? length p); [|auto]. unfold cut1.
  destruct (Nat.ltb_spec k N); [lia|]. destruct (negb _); [apply tail_fn|auto].
Qed.
Lemma cut_isw : forall c k r, k < N -> isw pcut c r k = isw p c r k /\ wst pcut c r k = wst p c r k.
Proof.
  intros c k r L. unfold isw, wst. rewrite !cut_below by lia. auto.
Qed.
Lemma agrees_ext : forall c r r', (forall j, j < N -> r j = r' j) -> agrees c r = agrees c r'.
Proof.
  intros c r r' H. unfold agrees. assert (G : forall l, (forall j, In j l -> j < N) ->
    forallb (fun j => r j =? A c j) l = forallb (fun j => r' j =? A c j) l).
  { induction l as [|a l IH]; intros L; [reflexivity|]. cbn [forallb]. rewrite (H a) by (apply L; left; reflexivity).
    rewrite IH by (intros; apply L; right; assumption). reflexivity. }
  apply G. intros j I. apply in_seq in I. lia.
Qed.
(* from N on the cut reads only the registers below N *)
Lemma cut_high : Programmes.wf p -> forall c k r r', N <= k -> (forall j, j < N -> r j = r' j) -> ins pcut c k r = ins pcut c k r'.
Proof.
  intros W c k r r' L H. rewrite !cut_ins. unfold cut1. destruct (Nat.ltb_spec k N); [lia|]. rewrite (agrees_ext c r r' H).
  assert (S9 : forall h, h < N -> code p c h r = code p c h r') by (intros h Lh; apply (W c h); intros; apply H; lia).
  assert (Eb : begun (code p c) r = begun (code p c) r').
  { unfold begun. destruct (Nat.leb_spec 3 N) as [L3|L3]; [rewrite !S9 by lia; reflexivity|].
    destruct (Nat.leb_spec 2 N) as [L2|L2]; [rewrite !S9 by lia; reflexivity|].
    destruct (Nat.leb_spec 1 N) as [L1|L1]; [rewrite !S9 by lia; reflexivity|reflexivity]. }
  rewrite Eb. reflexivity.
Qed.
Lemma agrees_spec : forall c r, agrees c r = true <-> forall j, j < N -> r j = A c j.
Proof.
  intros c r. unfold agrees. rewrite forallb_forall. split.
  - intros H j L. apply Nat.eqb_eq. apply H. apply in_seq. lia.
  - intros H j I. apply Nat.eqb_eq. apply H. apply in_seq in I. lia.
Qed.
Lemma cut_closed : forall V : val -> Prop, closed_in p V -> closed_in pcut V.
Proof.
  intros V Cl c k r H Ev. destruct (lt_dec k N) as [L|L].
  - assert (E : forall h, h <= k -> ins pcut c h r = ins p c h r) by (intros; apply cut_below; lia).
    unfold evaluated in Ev. rewrite (E k (le_n _)) in Ev |- *. apply Cl; [|exact Ev].
    intros j Lj Ej. rewrite <- (E j) by lia. apply H; [exact Lj|]. unfold evaluated. rewrite (E j) by lia. exact Ej.
  - destruct (cut_above c k r ltac:(lia)) as [(f0 & Q)|Q]; rewrite Q; split; cbn; repeat constructor.
Qed.
Lemma cut_wf : wf p -> wf pcut.
Proof.
  intros Wp. destruct (wfG p Wp) as (G & Gi & Gc & Gf).
  split; [|exists G; split; [exact Gi|split; [apply cut_closed; exact Gc|]]].
  2:{ intros c k r l Ac. destruct (lt_dec k N) as [L|L].
      - rewrite cut_below in Ac |- * by exact L. exact (Gf c k r l Ac).
      - destruct (cut_above c k r ltac:(lia)) as [(f0 & Q)|Q]; rewrite Q in Ac; discriminate Ac. }
  pose proof (wfm p Wp) as W. intros c k r r' H. destruct (lt_dec k N) as [L|L].
  - rewrite !cut_below by exact L. apply W. exact H.
  - assert (E : ins pcut c k r = ins pcut c k r').
    { apply (cut_high (wfm p Wp)); [lia|]. intros j Lj. apply H. lia. }
    split; [exact E|]. destruct (cut_above c k r ltac:(lia)) as [(f0 & Q)|Q]; rewrite Q; reflexivity.
Qed.
Lemma cut_cellful : cellful p -> cellful pcut.
Proof.
  intros C c k r. destruct (lt_dec k N) as [L|L].
  - rewrite cut_below by exact L. apply C.
  - destruct (cut_above c k r ltac:(lia)) as [(f0 & Q)|Q]; rewrite Q; discriminate.
Qed.
Lemma cut_bounded : bounded pcut (N + 4).
Proof.
  intros c k r L. rewrite cut_ins. destruct (c <? length p); [|reflexivity]. unfold cut1.
  destruct (Nat.ltb_spec k N); [lia|]. destruct (negb _); [|reflexivity]. unfold tail_.
  destruct (Nat.eqb_spec (begun (code p c) r) 0); [destruct (Nat.eqb_spec (k - N) 0); [lia|reflexivity]|].
  destruct (Nat.ltb_spec (begun (code p c) r + (k - N)) 4); [lia|reflexivity].
Qed.

(* ---------- walks ---------- *)
Lemma cut_step : forall c t cnt rel act nu w k, k < N ->
  vstep pcut c t cnt rel act nu w k = vstep p c t cnt rel act nu w k.
Proof. intros c t cnt rel act nu [[r u] o] k L. unfold vstep. rewrite cut_below by exact L. reflexivity. Qed.
(* the walk of the cut: that of p, then at most the evaluations of the guard() that is added *)
Definition added (g : ev) : Prop := (exists f, ei g = IFn f) /\ elp g = None.
Lemma cut_low : forall c t cnt rel act nu, wrun pcut c t cnt rel act nu N = wrun p c t cnt rel act nu N.
Proof.
  intros c t cnt rel act nu. unfold wrun.
  assert (G : forall l w, (forall k, In k l -> k < N) ->
            fold_left (vstep pcut c t cnt rel act nu) l w = fold_left (vstep p c t cnt rel act nu) l w).
  { induction l as [|a l IH]; intros w L; [reflexivity|]. cbn [fold_left].
    rewrite cut_step by (apply L; left; reflexivity). apply IH. intros; apply L; right; assumption. }
  apply G. intros k I. apply in_seq in I. lia.
Qed.
Lemma cut_walk : forall c t cnt rel act nu n, exists u l,
  wrun pcut c t cnt rel act nu (N + n) = (fst (fst (wrun p c t cnt rel act nu N)), u, l ++ snd (wrun p c t cnt rel act nu N)) /\
  Forall added l /\ (agrees c (fst (fst (wrun p c t cnt rel act nu N))) = true -> l = [] /\ u = snd (fst (wrun p c t cnt rel act nu N))).
Proof.
  intros c t cnt rel act nu n. induction n as [|n (u & l & E & Al & Ag)].
  - rewrite Nat.add_0_r, cut_low. destruct (wrun p c t cnt rel act nu N) as [[r u] o]. exists u, []. auto.
  - replace (N + S n) with (S (N + n)) by lia. rewrite wrun_S_nu, E.
    destruct (wrun p c t cnt rel act nu N) as [[r u0] o]. cbn [fst snd] in *. unfold vstep.
    destruct (cut_above c (N + n) r ltac:(lia)) as [(f & Q)|Q]; rewrite Q; cbn [executes isacc negb].
    + eexists. eexists (_ :: l). split; [reflexivity|]. split; [constructor; [split; [eexists; reflexivity|reflexivity]|exact Al]|].
      intros A0. exfalso. rewrite cut_ins in Q. destruct (c <? length p); [|discriminate]. unfold cut1 in Q.
      destruct (Nat.ltb_spec (N + n) N); [lia|]. rewrite A0 in Q. discriminate.
    + exists u, l. auto.
Qed.
Lemma cut_perform : forall c t cnt rel act nu,
  exists l, Forall added l /\ perform pcut c t cnt rel act nu (N + 4) = perform p c t cnt rel act nu N ++ l.
Proof.
  intros c t cnt rel act nu. destruct (cut_walk c t cnt rel act nu 4) as (u & l & E & Al & _). exists (rev l).
  split; [apply Forall_rev; exact Al|]. unfold perform. rewrite E. cbn [snd]. apply rev_app_distr.
Qed.

Lemma find_tail : forall (f : ev -> bool) l l', (forall g, In g l' -> f g = false) -> find f (l ++ l') = find f l.
Proof.
  intros f l l' H. induction l as [|a l IH]; cbn [app find].
  - induction l' as [|b l' IH]; [reflexivity|]. cbn [find]. rewrite (H b (or_introl eq_refl)). apply IH. intros g I. apply H. right. exact I.
  - destruct (f a); [reflexivity|exact IH].
Qed.
Lemma forallb_tail : forall (f : ev -> bool) l l', (forall g, In g l' -> f g = true) -> forallb f (l ++ l') = forallb f l.
Proof.
  intros f l l' H. rewrite forallb_app. replace (forallb f l') with true; [apply andb_true_r|]. symmetry. apply forallb_forall. exact H.
Qed.
Lemma added_keyed : forall g k, added g -> keyed k g = false.
Proof. intros g k [(f & E) _]. unfold keyed. rewrite E. reflexivity. Qed.
Lemma added_cas : forall g, added g -> is_cas (ei g) = false.
Proof. intros g [(f & E) _]. rewrite E. reflexivity. Qed.
Lemma cond4_tail : forall x l' l before, cond4 x before l = true -> cond4 x before (l ++ l') = true.
Proof.
  intros x l' l. induction l as [|a l IH]; intros before H; [discriminate|]. cbn [app cond4] in *.
  destruct (lacks x a); [exact H|exact (IH _ H)].
Qed.
(* no part is early where every evaluation is complete: under the valuation of the execution itself none
   of them lacks it *)
Lemma early_unfinished : forall T t x rest, run p N T -> finishedb p N T = true -> T = t ++ x :: rest -> early p t x N ->
  find (fun e => negb (complete t e)) (actual p t (pctx x) N) = None -> False.
Proof.
  intros T t x rest RT Fin ET (_ & _ & _ & C4 & _) F.
  assert (Al : forall e, In e (outs (St p (pctx x) t N)) -> complete t e = true).
  { intros e Ie. pose proof (find_none _ _ F e) as H. cbv beta in H. rewrite actual_outs in H.
    specialize (H (proj1 (in_rev _ _) Ie)). apply negb_false_iff in H. exact H. }
  assert (Fr : front p N (pctx x) t N) by (split; [lia|split; [exact Al|intros L; lia]]).
  specialize (C4 nuact). unfold with_x in C4.
  unfold perform in C4. rewrite (val_prefix p N T RT Fin t x rest N ET Fr) in C4 by lia.
  destruct (cond4_in _ _ _ C4) as (e & Ie & Le). apply in_rev in Ie.
  rewrite (not_lacks_done p N T RT t x rest N ET Fr e Ie) in Le. discriminate.
Qed.

Lemma cut_part_ok : forall T t x rest, run p N T -> finishedb p N T = true -> T = t ++ x :: rest -> part_ok p N t x -> part_ok pcut (N + 4) t x.
Proof.
  intros T t x rest RT Fin ET (Lc & Sh & Cs). split; [rewrite cut_len; exact Lc|]. split; [exact Sh|].
  assert (Bx : forall nu, exists l, Forall added l /\ before_x pcut t x (N + 4) nu = before_x p t x N nu ++ l) by (intros; apply cut_perform).
  assert (Wx : forall nu, exists l, Forall added l /\ with_x pcut t x (N + 4) nu = with_x p t x N nu ++ l) by (intros; apply cut_perform).
  assert (Early : early p t x N -> early pcut t x (N + 4)).
  { intros (Es & Mr & Ss & C4 & Co).
    assert (Ra : forall nu kb, relies_at (fst kb) (snd kb) (before_x pcut t x (N + 4) nu)
                             = relies_at (fst kb) (snd kb) (before_x p t x N nu)).
    { intros nu kb. destruct (Bx nu) as (l & Al & ->). unfold relies_at.
      rewrite find_tail; [reflexivity|]. intros g Ig. apply added_keyed. exact (proj1 (Forall_forall _ _) Al g Ig). }
    split; [exact Es|]. split; [|split; [|split]].
    - intros nu. specialize (Mr nu). unfold may_rely_at in *. rewrite forallb_forall in *. intros kb I. rewrite Ra. exact (Mr kb I).
    - intros nu nu'. specialize (Ss nu nu'). unfold same_syms in *. rewrite forallb_forall in *.
      intros kb I. rewrite (Ra nu kb), (Ra nu' kb). exact (Ss kb I).
    - intros nu. destruct (Wx nu) as (l & _ & ->). apply cond4_tail. apply C4.
    - intros nu. destruct (Wx nu) as (l & Al & ->). unfold Model.consistent.
      rewrite forallb_tail; [apply Co|]. intros g Ig. rewrite added_cas by exact (proj1 (Forall_forall _ _) Al g Ig). reflexivity. }
  unfold inorder in *. set (f := fun e => negb (complete t e)) in *.
  assert (Cl : forall e, find f (actual p t (pctx x) N) = Some e -> find f (actual pcut t (pctx x) (N + 4)) = Some e).
  { intros e F. unfold actual in *. destruct (cut_perform (pctx x) t [] [] true nuact) as (l' & _ & ->).
    clear - F. induction (perform p (pctx x) t [] [] true nuact N) as [|a l IH]; [discriminate|]. cbn [app find] in *.
    destruct (f a); auto. }
  destruct (find f (actual p t (pctx x) N)) as [e|] eqn:F.
  - rewrite (Cl e eq_refl). destruct Cs as [Cs|[I E]]; [left; exact Cs|]. right. split; [exact I|exact (Early E)].
  - exfalso. destruct Cs as [[I _]|[_ E]]; [discriminate I|]. exact (early_unfinished T t x rest RT Fin ET E F).
Qed.

Lemma cut_satisfiable : forall t, satisfiable p t N -> satisfiable pcut t (N + 4).
Proof.
  intros t H c nu. specialize (H c nu).
  destruct (cut_perform c t (ccnt t c) (crel t c) false nu) as (l & Al & ->).
  unfold Model.consistent in *. rewrite forallb_tail; [exact H|].
  intros g Ig. rewrite added_cas by exact (proj1 (Forall_forall _ _) Al g Ig). reflexivity.
Qed.
Lemma cut_run : forall T, run p N T -> finishedb p N T = true -> run pcut (N + 4) T.
Proof.
  intros T RT Fin.
  assert (G : forall t rest, T = t ++ rest -> run pcut (N + 4) t); [|exact (G T [] (eq_sym (app_nil_r _)))].
  intros t. induction t as [|x t IH] using rev_ind; intros rest E; [constructor|].
  assert (E' : T = t ++ x :: rest) by (rewrite E, <- app_assoc; reflexivity).
  assert (Rx : run p N (t ++ [x])) by (apply (run_prefix p N _ rest); rewrite <- E; exact RT).
  inversion Rx as [E0|t0 x0 R0 P0 Sa E0]; [destruct t; discriminate|].
  apply app_inj_tail in E0. destruct E0 as [-> ->].
  apply runS; [exact (IH _ E')|exact (cut_part_ok T t x rest RT Fin E' P0)|apply cut_satisfiable; exact Sa].
Qed.
End Cut.

(* ---------- an execution that ends at N, in the cut ---------- *)
Section Finished.
Context {Ini : Init}.
Variables (p : prog) (N : nat) (t : trace).
Hypotheses (W : wf p).
Let A : nat -> regs := fun c => actregs p t c N.
Let q := pcut p N A.

Lemma cut_actual_full : forall c, actual q t c (N + 4) = actual p t c N /\ actregs q t c (N + 4) = actregs p t c N.
Proof.
  intros c. unfold actual, actregs, perform, q. destruct (cut_walk p N A c t [] [] true nuact 4) as (u & l & E & _ & Ag).
  destruct Ag as [-> ->].
  { apply agrees_spec. intros j _. reflexivity. }
  rewrite E. split; reflexivity.
Qed.
Lemma cut_finished : finishedb p N t = true -> finishedb q (N + 4) t = true.
Proof.
  intros F. unfold finishedb in *. unfold q at 2. rewrite ?cut_len. replace (length q) with (length p) by (symmetry; apply cut_len). rewrite forallb_forall in *. intros c I.
  specialize (F c I). unfold ctx_finished in *. rewrite (proj1 (cut_actual_full c)). exact F.
Qed.
Lemma cut_accs : accs q (N + 4) t = accs p N t.
Proof.
  unfold accs. replace (length q) with (length p) by (symmetry; apply cut_len).
  cbv zeta. apply flat_map_ext. intros c. rewrite (proj1 (cut_actual_full c)). reflexivity.
Qed.
Lemma cut_admissible : forall wo, admissible p N t wo -> admissible q (N + 4) t wo.
Proof.
  intros wo (R & F & O). split; [exact (cut_run p N A t R F)|]. split; [apply cut_finished; exact F|].
  rewrite cut_accs. exact O.
Qed.
End Finished.

(* ---------- the interleavings of the cut are interleavings of p as far as slot N ---------- *)
Section Back.
Context {Ini : Init}.
Variables (p : prog) (N : nat) (A : nat -> regs) (m : cell -> val).
Hypotheses (W : wf p) (A0 : forall c j, N <= j -> A c j = 0)
  (End_ : forall c k, N <= k -> ins p c k (A c) = INop).
Let q := pcut p N A.
Definition keep (e : sev) : bool := sk e <? N.
Definition mirror (s g : sst) : Prop :=
  (forall c, sp g c = Nat.min (sp s c) N) /\ sr g = sr s /\ sm g = sm s /\ (forall c j, N <= j -> sr s c j = 0).

Lemma step_mirror : forall s e s' g, sstep q s e s' -> mirror s g ->
  if keep e then exists g', sstep p g e g' /\ mirror s' g' else mirror s' g.
Proof.
  intros s e s' g S_ (Ms & Mr & Mm & Z). destruct (step_shape_ q s e s' S_) as (Sk & Sps & _).
  unfold keep. destruct (Nat.ltb_spec (sk e) N) as [L|L].
  - assert (Lc : sp s (sx e) < N) by lia.
    assert (G : sp g (sx e) = sp s (sx e)) by (rewrite Ms; lia).
    assert (I : forall r, ins q (sx e) (sp s (sx e)) r = ins p (sx e) (sp s (sx e)) r) by (intros; apply cut_below; exact Lc).
    assert (Spn : forall c, sp s c < N -> forall c9, upd (sp g) c (S (sp s c)) c9 = Nat.min (upd (sp s) c (S (sp s c)) c9) N).
    { intros c0 L0 c9. unfold upd. destruct (Nat.eqb_spec c9 c0); [lia|apply Ms]. }
    assert (Upd : forall c k v, k < N -> forall c9 j, N <= j -> upd (sr s) c (upd (sr s c) k v) c9 j = 0).
    { intros c0 k v Lk c9 j Lj. unfold upd. destruct (Nat.eqb_spec c9 c0); [subst c9|apply Z; exact Lj].
      destruct (Nat.eqb_spec j k); [lia|apply Z; exact Lj]. }
    destruct S_ as [s c i Hi Ia Co|s c md xs cnd Hi Co|s c md xs cnd v Hi Co|s c md xs cnd ex nw b Hi Co ok|s c f Hi|s c Hi];
      cbn [sx sk] in *; rewrite I in Hi.
    + assert (S9 := ss_skip p g c i). rewrite G, Mr, Mm in S9. eexists. split; [exact (S9 Hi Ia Co)|].
      unfold mirror. cbn [sp sr sm]. auto.
    + assert (S9 := ss_ld p g c md xs cnd). rewrite G, Mr, Mm in S9. eexists. split; [exact (S9 Hi Co)|].
      unfold mirror. cbn [sp sr sm]. split; [auto|]. split; [reflexivity|]. split; [reflexivity|]. auto.
    + assert (S9 := ss_st p g c md xs cnd v). rewrite G, Mr, Mm in S9. eexists. split; [exact (S9 Hi Co)|].
      unfold mirror. cbn [sp sr sm]. auto.
    + assert (S9 := ss_cas p g c md xs cnd ex nw b). cbv zeta in S9. rewrite G, Mr, Mm in S9. eexists. split; [exact (S9 Hi Co)|].
      unfold mirror. subst ok. cbv zeta. cbn [sp sr sm]. split; [auto|]. split; [reflexivity|]. split; [reflexivity|]. auto.
    + assert (S9 := ss_fn p g c f). rewrite G, Mr, Mm in S9. rewrite <- (proj1 (cut_isw p N A c (sp s c) (sr s c) Lc)) in S9.
      eexists. split; [exact (S9 Hi)|].
      unfold mirror. cbn [sp sr sm]. auto.
    + assert (S9 := ss_nop p g c). rewrite G, Mr, Mm in S9. eexists. split; [exact (S9 Hi)|].
      unfold mirror. cbn [sp sr sm]. auto.
  - (* at or past N: a guard() or nothing *)
    assert (Ge : N <= sp s (sx e)) by lia.
    assert (Same : sr s' = sr s /\ sm s' = sm s).
    { pose proof (cut_above p N A (sx e) (sp s (sx e))) as Ab.
      destruct S_ as [s c i Hi Ia Co|s c md xs cnd Hi Co|s c md xs cnd v Hi Co|s c md xs cnd ex nw b Hi Co ok|s c f Hi|s c Hi];
        cbn [sx] in *; try (split; reflexivity); exfalso; destruct (Ab (sr s c) Ge) as [(f0 & Q)|Q];
        change (pcut p N A) with q in Q; congruence. }
    destruct Same as [Er Em]. unfold mirror. rewrite Er, Em. split; [|auto].
    intros c. rewrite Sps, Ms. destruct (Nat.eqb_spec c (sx e)); [subst; lia|reflexivity].
Qed.

Lemma run_mirror : forall l s, srunI q m l s -> exists g, srunI p m (filter keep l) g /\ mirror s g.
Proof.
  intros l s R. induction R as [|l s e s' R (g & Rg & Mg) S_].
  - exists (ssinit_of m). split; [constructor|]. repeat split.
  - pose proof (step_mirror s e s' g S_ Mg) as H. rewrite filter_app. cbn [filter]. destruct (keep e).
    + destruct H as (g' & S' & M'). exists g'. split; [exact (sriS p m _ _ _ _ Rg S')|exact M'].
    + exists g. rewrite app_nil_r. auto.
Qed.

(* positions in the filtered interleaving *)
Definition pos (l : list sev) (i : nat) : nat := length (filter keep (firstn i l)).
Lemma pos_nth : forall l i e, nth_error l i = Some e -> keep e = true -> nth_error (filter keep l) (pos l i) = Some e.
Proof.
  unfold pos. induction l as [|a l IH]; intros i e H K; [destruct i; discriminate|].
  destruct i as [|i]; cbn [nth_error firstn filter] in *.
  - injection H as ->. rewrite K. reflexivity.
  - destruct (keep a); cbn [length nth_error]; apply IH; assumption.
Qed.
Lemma pos_strict : forall l i j e, nth_error l i = Some e -> keep e = true -> i < j -> pos l i < pos l j.
Proof.
  unfold pos. induction l as [|a l IH]; intros i j e H K L; [destruct i; discriminate|].
  destruct j as [|j]; [lia|]. destruct i as [|i]; cbn [nth_error firstn filter] in *.
  - injection H as ->. rewrite K. cbn. lia.
  - specialize (IH i j e H K ltac:(lia)). destruct (keep a); cbn [length]; lia.
Qed.
Lemma pos_back : forall l n e, nth_error (filter keep l) n = Some e ->
  exists i, nth_error l i = Some e /\ pos l i = n /\ keep e = true.
Proof.
  unfold pos. induction l as [|a l IH]; intros n e H; [destruct n; discriminate|]. cbn [filter] in H.
  destruct (keep a) eqn:K.
  - destruct n as [|n]; cbn [nth_error] in H.
    + injection H as <-. exists 0. auto.
    + destruct (IH n e H) as (i & A1 & A2 & A3). exists (S i). cbn [nth_error firstn filter]. rewrite K. cbn. auto.
  - destruct (IH n e H) as (i & A1 & A2 & A3). exists (S i). cbn [nth_error firstn filter]. rewrite K. auto.
Qed.
Lemma sync_back : forall l i j c d, gsync (filter keep l) (pos l i) (pos l j) c d ->
  (exists e, nth_error l i = Some e /\ keep e = true) -> (exists e, nth_error l j = Some e /\ keep e = true) ->
  gsync l i j c d.
Proof.
  intros l i j c d (i1 & j1 & f1 & f2 & L1 & L2 & L3 & N1 & N2 & G1 & G2 & X1 & X2) (ei_ & Ei_ & Ki) (ej & Ej & Kj).
  destruct (pos_back l i1 f1 N1) as (a & Na & Pa & Ka). destruct (pos_back l j1 f2 N2) as (b & Nb & Pb & Kb).
  assert (Le : forall u v x y, nth_error l u = Some x -> keep x = true -> nth_error l v = Some y -> keep y = true ->
             pos l u <= pos l v -> u <= v).
  { intros u v x y Nu Ku Nv Kv H. destruct (le_lt_dec u v) as [|Lt]; [assumption|].
    pose proof (pos_strict l v u y Nv Kv Lt). lia. }
  exists a, b, f1, f2. split; [apply (Le i a ei_ f1); auto; lia|]. split; [apply (Le a b f1 f2); auto; lia|].
  split; [apply (Le b j f2 ej); auto; lia|]. auto 10.
Qed.

(* an access of an interleaving of the cut stands below N, and what stands between guards in p does
   in the cut *)
Lemma acc_below : forall l s, srunI q m l s -> forall e xs w, In e l -> sacc e = Some (xs, w) -> keep e = true.
Proof.
  intros l s R. induction R as [|l s e s' R IH S_]; intros e0 xs w I Ac; [destruct I|].
  apply in_app_iff in I. destruct I as [I|[<-|[]]]; [eauto|]. unfold keep. apply Nat.ltb_lt.
  destruct (step_shape_ q s e s' S_) as (Sk & _). destruct (le_lt_dec N (sk e)) as [Ge|]; [|assumption]. exfalso.
  rewrite Sk in Ge. pose proof (cut_above p N A (sx e) (sp s (sx e))) as Ab.
  destruct S_ as [s c i Hi Ia Co|s c md xs0 cnd Hi Co|s c md xs0 cnd v Hi Co|s c md xs0 cnd ex nw b Hi Co ok|s c f Hi|s c Hi];
    cbn [sacc sx] in *; try discriminate Ac; destruct (Ab (sr s c) Ge) as [(f0 & Q)|Q]; change (pcut p N A) with q in Q; congruence.
Qed.
(* where a course differs from the execution's, no evaluation stands between an access below N and the
   first evaluation, from N on, of p's own guard(), the cut has one that starts no later *)
Lemma disagree : forall c r j f, (forall j, N <= j -> r j = 0) -> N <= j -> ins p c j r = IFn f ->
  c < length p /\ agrees N A c r = false.
Proof.
  intros c r j f Z L Gj.
  split; [destruct (le_lt_dec (length p) c) as [G|]; [|assumption]; rewrite no_ctx in Gj by exact G; discriminate|].
  destruct (agrees N A c r) eqn:Q; [|reflexivity]. exfalso. rewrite agrees_spec in Q.
  assert (E : forall h, r h = A c h).
  { intros h. destruct (lt_dec h N) as [Lh|Lh]; [apply Q; exact Lh|]. rewrite Z, A0 by lia. reflexivity. }
  destruct (W c j r (A c) (fun h _ => E h)) as [E1 _]. rewrite E1, End_ in Gj by lia. discriminate.
Qed.
Lemma cut_tail : forall c r k, c < length p -> agrees N A c r = false -> N <= k -> ins q c k r = tail_ (begun N (code p c) r) (k - N).
Proof.
  intros c r k Lc Na L. unfold q. rewrite cut_ins. destruct (Nat.ltb_spec c (length p)); [|lia]. unfold cut1.
  destruct (Nat.ltb_spec k N); [lia|]. rewrite Na. reflexivity.
Qed.
Lemma begun_none : forall c r k, k < N -> isacc (ins p c k r) = true -> (forall h, k < h < N -> ~ evaluated p c r h) ->
  begun N (code p c) r = 0.
Proof.
  intros c r k Lk Ac Nh.
  assert (No : forall f, isfn f (code p c (N - 1) r) = false).
  { intros f. destruct (isfn f (code p c (N - 1) r)) eqn:E; [|reflexivity]. exfalso. apply isfn_eq in E.
    change (ins p c (N - 1) r = IFn f) in E. destruct (Nat.eq_dec k (N - 1)) as [->|Ne]; [rewrite E in Ac; discriminate|].
    apply (Nh (N - 1) ltac:(lia)). split; rewrite E; [reflexivity|discriminate]. }
  unfold begun. rewrite !No, !andb_false_r. reflexivity.
Qed.
Lemma cut_evaluated : forall c r h, h < N -> evaluated q c r h <-> evaluated p c r h.
Proof. intros c r h Lh. unfold evaluated, q. rewrite cut_below by exact Lh. reflexivity. Qed.
Lemma between_cut : forall c r k, (forall j, N <= j -> r j = 0) -> k < N -> isacc (ins p c k r) = true ->
  between_walls p c r k -> between_walls q c r k.
Proof.
  intros c r k Z Lk Ac ((i & Li & Gi & Ni) & (j & Lj & Gj & Nj)). split.
  - exists i. split; [exact Li|]. split; [unfold q; rewrite (proj1 (cut_isw p N A c i r ltac:(lia))); exact Gi|].
    intros h H E. apply (Ni h H). apply cut_evaluated; [lia|exact E].
  - destruct (lt_dec j N) as [L|L].
    + destruct (cut_isw p N A c j r L) as [I1 I2]. fold q in I1, I2. pose proof (wst_le p c r j). exists j. rewrite I1, I2.
      split; [exact Lj|]. split; [exact Gj|]. intros h H9 E. apply (Nj h H9). apply cut_evaluated; [lia|exact E].
    + destruct (isw_fn _ _ _ _ Gj) as [F|F]; destruct (disagree c r j _ Z ltac:(lia) F) as [Lc Na];
        (destruct (le_lt_dec N (wst p c r j)) as [Lw|Lw];
         [(* the whole of it is past N *)
          assert (B0 : begun N (code p c) r = 0)
            by (apply (begun_none c r k Lk Ac); intros h H E; apply (Nj h ltac:(lia)); exact E);
          assert (QN : ins q c N r = IFn FFull)
            by (rewrite (cut_tail c r N Lc Na (le_n _)), B0, Nat.sub_diag; reflexivity);
          exists N; unfold wst, isw; rewrite QN; split; [exact Lk|]; split; [reflexivity|];
          intros h H E; apply (Nj h ltac:(lia)); apply cut_evaluated; [lia|exact E]|]).
      * (* FFull does not stand on both sides of N *)
        exfalso. unfold wst in Lw. rewrite F in Lw. lia.
      * (* the cut completes what p has begun below N *)
        destruct (isw_cases p c r j Gj) as [[F' _]|(L3 & Ew & H0 & H1 & H2 & _)]; [congruence|].
        rewrite Ew in Lw, Lj, Nj.
        assert (Low : forall h, h < N -> ins q c h r = ins p c h r) by (intros h Lh; apply cut_below; exact Lh).
        assert (Fn : forall g x, isfn g x = true -> forall g', g <> g' -> isfn g' x = false).
        { intros g x E g' Ne. apply isfn_eq in E. subst x. destruct (isfn g' (IFn g)) eqn:E'; [|reflexivity].
          apply isfn_eq in E'. congruence. }
        assert (C : exists a, 1 <= a <= 3 /\ N = j - 3 + a /\ begun N (code p c) r = a).
        { exists (N - (j - 3)). assert (D : N = j - 2 \/ N = j - 1 \/ N = j) by lia.
          assert (I0 : isfn (four 0) (ins p c (j - 3) r) = true) by (apply isfn_eq; exact H0).
          assert (I1 : isfn (four 1) (ins p c (j - 2) r) = true) by (apply isfn_eq; exact H1).
          assert (I2 : isfn (four 2) (ins p c (j - 1) r) = true) by (apply isfn_eq; exact H2).
          unfold ins in I0, I1, I2.
          split; [lia|]. split; [lia|]. unfold begun. destruct D as [D|[D|D]].
          - replace (N - 1) with (j - 3) by lia. rewrite I0.
            rewrite (Fn _ _ I0 (four 2)) by discriminate. rewrite (Fn _ _ I0 (four 1)) by discriminate.
            rewrite !andb_false_r. destruct (Nat.leb_spec 1 N); [|lia]. cbn [andb]. lia.
          - replace (N - 1) with (j - 2) by lia. replace (N - 2) with (j - 3) by lia. rewrite I0, I1.
            rewrite (Fn _ _ I1 (four 2)) by discriminate. rewrite !andb_false_r.
            destruct (Nat.leb_spec 2 N); [|lia]. cbn [andb]. lia.
          - replace (N - 1) with (j - 1) by lia. replace (N - 2) with (j - 2) by lia. replace (N - 3) with (j - 3) by lia.
            rewrite I0, I1, I2. destruct (Nat.leb_spec 3 N); [|lia]. cbn [andb]. lia. }
        destruct C as (a & La & EN & Ba).
        assert (Pc : forall x, x < 4 -> ins q c (j - 3 + x) r = IFn (four x)).
        { intros x Lx. destruct (lt_dec (j - 3 + x) N) as [Lh|Lh].
          - rewrite Low by exact Lh. destruct x as [|[|[|x]]]; [rewrite Nat.add_0_r; exact H0| | |lia].
            + replace (j - 3 + 1) with (j - 2) by lia. exact H1.
            + replace (j - 3 + 2) with (j - 1) by lia. exact H2.
          - rewrite (cut_tail c r (j - 3 + x) Lc Na ltac:(lia)), Ba. unfold tail_.
            destruct (Nat.eqb_spec a 0); [lia|]. replace (a + (j - 3 + x - N)) with x by lia.
            destruct (Nat.ltb_spec x 4); [reflexivity|lia]. }
        assert (Q3 : ins q c j r = IFn FSl) by (replace j with (j - 3 + 3) by lia; exact (Pc 3 ltac:(lia))).
        assert (Q0 : ins q c (j - 3) r = IFn (four 0)) by (rewrite <- (Nat.add_0_r (j - 3)); exact (Pc 0 ltac:(lia))).
        assert (Q1 : ins q c (j - 2) r = IFn (four 1)) by (replace (j - 2) with (j - 3 + 1) by lia; exact (Pc 1 ltac:(lia))).
        assert (Q2 : ins q c (j - 1) r = IFn (four 2)) by (replace (j - 1) with (j - 3 + 2) by lia; exact (Pc 2 ltac:(lia))).
        exists j. unfold wst, isw. rewrite Q3, Q0, Q1, Q2. split; [exact Lj|]. split.
        { destruct (Nat.leb_spec 3 j); [reflexivity|lia]. }
        intros h H E. apply (Nj h H). apply cut_evaluated; [lia|exact E].
Qed.
(* the same for a guard() in one evaluation *)
Lemma between_cut1 : forall c r k, (forall j, N <= j -> r j = 0) -> k < N -> isacc (ins p c k r) = true ->
  between_guards p c r k -> between_guards q c r k.
Proof.
  intros c r k Z Lk Ac ((i & Li & Gi & Ni) & (j & Lj & Gj & Nj)). split.
  - exists i. split; [exact Li|]. split; [unfold q; rewrite cut_below by lia; exact Gi|].
    intros h H E. apply (Ni h H). apply cut_evaluated; [lia|exact E].
  - destruct (lt_dec j N) as [L|L].
    + exists j. split; [exact Lj|]. split; [unfold q; rewrite cut_below by exact L; exact Gj|].
      intros h H E. apply (Nj h H). apply cut_evaluated; [lia|exact E].
    + destruct (disagree c r j _ Z ltac:(lia) Gj) as [Lc Na].
      assert (B0 : begun N (code p c) r = 0) by (apply (begun_none c r k Lk Ac); intros h H E; apply (Nj h ltac:(lia)); exact E).
      exists N. split; [exact Lk|]. split; [rewrite (cut_tail c r N Lc Na (le_n _)), B0, Nat.sub_diag; reflexivity|].
      intros h H E. apply (Nj h ltac:(lia)). apply cut_evaluated; [lia|exact E].
Qed.

Lemma cut_race_free : race_free_all p m -> race_free q (N + 4) m.
Proof.
  intros F l g [R _] (i & j & e1 & e2 & x & xs1 & xs2 & w1 & w2 & L & E1 & E2 & Ne & A1 & A2 & X1 & X2 & Wr & Nb & Ns).
  destruct (run_mirror l g R) as (g' & R' & (Ms & Mr & Mm & Z)).
  pose proof (acc_below l g R e1 xs1 w1 (nth_error_In _ _ E1) A1) as K1.
  pose proof (acc_below l g R e2 xs2 w2 (nth_error_In _ _ E2) A2) as K2.
  apply (F (filter keep l) g' R'). exists (pos l i), (pos l j), e1, e2, x, xs1, xs2, w1, w2.
  split; [exact (pos_strict l i j e1 E1 K1 L)|]. split; [apply pos_nth; assumption|]. split; [apply pos_nth; assumption|].
  do 5 (split; [assumption|]). split; [exact Wr|]. split.
  - intros [B1 B2]. apply Nb. rewrite Mr in B1, B2.
    pose proof (proj2 (performed_access p m _ g' (wfm p W) R' e1 (nth_error_In _ _ (pos_nth l i e1 E1 K1))) xs1 w1 A1) as I1.
    pose proof (proj2 (performed_access p m _ g' (wfm p W) R' e2 (nth_error_In _ _ (pos_nth l j e2 E2 K2))) xs2 w2 A2) as I2.
    rewrite Mr in I1, I2.
    split; apply between_cut; try (intros h Lh; apply Z; exact Lh); try assumption;
      [apply Nat.ltb_lt; exact K1|apply Nat.ltb_lt; exact K2].
  - intros G. apply Ns. apply sync_back; [exact G|eauto|eauto].
Qed.
End Back.

(* ---------- the three theorems ---------- *)
Section Theorems.
Context {Ini : Init}.
Variables (p : prog) (N : nat) (t : trace) (wo : cell -> list wid).
Hypotheses (W : wf p) (Cf : cellful p) (Ad : admissible p N t wo) (En : ends p N t).
Let A : nat -> regs := fun c => actregs p t c N.
Let q := pcut p N A.

Lemma A_above : forall c j, N <= j -> A c j = 0.
Proof.
  intros c j L. unfold A, actregs, wrun.
  assert (G : forall l w, (forall k, In k l -> k < N) -> fst (fst w) j = 0 ->
            fst (fst (fold_left (vstep p c t [] [] true nuact) l w)) j = 0).
  { induction l as [|a l IH]; intros w Ll Z; [exact Z|]. cbn [fold_left]. apply IH; [intros; apply Ll; right; assumption|].
    pose proof (Ll a (or_introl eq_refl)) as La. destruct w as [[r u] o]. unfold vstep. destruct (negb _); [exact Z|].
    cbn [fst] in Z. destruct (ins p c a r); cbn [fst]; try exact Z; unfold upd; destruct (Nat.eqb_spec j a); lia || exact Z. }
  apply G; [intros k I; apply in_seq in I; lia|reflexivity].
Qed.

(* an interleaving of the cut, as one of p *)
Lemma back : as_interleaving q (N + 4) t wo -> as_interleaving_at p N t wo.
Proof.
  intros (l & g & R & Sp & Sr & Sm).
  destruct (run_mirror p N A init l g R) as (g' & R' & (Ms & Mr & Mm & Z)).
  exists (filter (keep N) l), g'. split; [exact R'|].
  assert (Lq : length q = length p) by apply cut_len.
  assert (Pc : forall c, c < length p -> sp g' c = N).
  { intros c Lc. rewrite Ms, Sp by (rewrite Lq; exact Lc). lia. }
  assert (Rg : forall c j, c < length p -> j < N -> sr g' c j = A c j).
  { intros c j Lc Lj. rewrite Mr, Sr by (rewrite ?Lq; lia).
    exact (f_equal (fun r => r j) (proj2 (cut_actual_full p N t c))). }
  split; [exact Pc|]. split; [|split].
  - intros c k Lk. destruct (le_lt_dec (length p) c) as [G|Lc]; [apply no_ctx; exact G|].
    rewrite Pc in Lk by exact Lc.
    assert (E : forall h, sr g' c h = A c h).
    { intros h. destruct (lt_dec h N) as [Lh|Lh]; [apply Rg; assumption|]. rewrite Mr, Z, A_above by lia. reflexivity. }
    destruct (W c k (sr g' c) (A c) (fun h _ => E h)) as [E1 _]. rewrite E1. apply En. exact Lk.
  - intros c j Lc Lj. rewrite (Rg c j Lc Lj). reflexivity.
  - intros x. rewrite Mm. apply Sm.
Qed.

(* M.2.6.6 *)
Lemma race_free_sc_unbounded : race_free_all p init -> as_interleaving_at p N t wo.
Proof.
  intros F. apply back.
  apply (race_free_sc _ q (N + 4)).
  - apply cut_wf. exact W.
  - apply cut_cellful. exact Cf.
  - apply cut_bounded.
  - exact (cut_race_free p N A init W A_above En F).
  - exact (cut_admissible p N t wo Ad).
Qed.

(* every access that is evaluated stands between two guard() *)
Lemma fenced_sc_unbounded : fencedx p -> as_interleaving_at p N t wo.
Proof.
  intros Fz. apply back. apply (fenced_sc _ q (N + 4)).
  - apply cut_wf. exact W.
  - apply cut_cellful. exact Cf.
  - apply cut_bounded.
  - intros c k r Ia Xa.
    destruct (lt_dec k N) as [Lk|Lk].
    2:{ exfalso. destruct (cut_above p N A c k r ltac:(lia)) as [(f0 & Q)|Q]; change (pcut p N A) with q in Q; rewrite Q in Ia; discriminate. }
    assert (Ep : forall h r0, h < N -> ins q c h r0 = ins p c h r0) by (intros; apply cut_below; assumption).
    rewrite (Ep k r Lk) in Ia, Xa.
    (* between_guards reads the slots from N on through its guard() after k *)
    set (r0 := fun h => if h <? N then r h else 0).
    assert (Low : forall h, h < N -> r0 h = r h) by (intros h L; unfold r0; destruct (Nat.ltb_spec h N); [reflexivity|lia]).
    assert (At : forall h, h <= N -> ins p c h r0 = ins p c h r /\ ieval (ins p c h r0) r0 = ieval (ins p c h r0) r).
    { intros h L. apply W. intros j Lj. apply Low. lia. }
    assert (Ik : isacc (ins p c k r0) = true) by (rewrite (proj1 (At k ltac:(lia))); exact Ia).
    assert (Xk : executes (ins p c k r0) r0 = true).
    { unfold executes, icond. rewrite (proj2 (At k ltac:(lia))), (proj1 (At k ltac:(lia))). exact Xa. }
    assert (B0 : between_guards q c r0 k).
    { apply between_cut1; [exact W|exact A_above|exact En| |exact Lk|exact Ik|exact (Fz c k r0 Ik Xk)].
      intros j Lj. unfold r0. destruct (Nat.ltb_spec j N); [lia|reflexivity]. }
    (* the cut reads r and r0 alike at every slot *)
    assert (Same : forall h, ins q c h r = ins q c h r0 /\ (evaluated q c r h <-> evaluated q c r0 h)).
    { intros h. assert (Wq : wf q) by (apply cut_wf; exact W).
      assert (E : ins q c h r = ins q c h r0 /\ ieval (ins q c h r) r = ieval (ins q c h r) r0).
      { destruct (lt_dec h N) as [Lh|Lh].
        - apply Wq. intros j Lj. symmetry. apply Low. lia.
        - assert (E9 : ins q c h r = ins q c h r0).
          { apply cut_high; [exact (wfm p W)|lia|]. intros j Lj. symmetry. apply Low. exact Lj. }
          split; [exact E9|]. destruct (cut_above p N A c h r ltac:(lia)) as [(f0 & Q)|Q]; change (pcut p N A) with q in Q;
            rewrite Q; reflexivity. }
      destruct E as [E1 E2]. split; [exact E1|]. unfold evaluated, executes, icond. rewrite <- E1, E2. reflexivity. }
    destruct B0 as ((i & Li & Gi & Ni) & (j & Lj & Gj & Nj)). split.
    + exists i. split; [exact Li|]. split; [rewrite (proj1 (Same i)); exact Gi|].
      intros h H E. apply (Ni h H). apply (proj2 (Same h)). exact E.
    + exists j. split; [exact Lj|]. split; [rewrite (proj1 (Same j)); exact Gj|].
      intros h H E. apply (Nj h H). apply (proj2 (Same h)). exact E.
  - exact (cut_admissible p N t wo Ad).
Qed.
End Theorems.

(* M.2.6.4 *)
Lemma values_unbounded : forall {Ini : Init} p N (V : val -> Prop) t wo, wf p -> cellful p ->
  admissible p N t wo -> ends p N t -> (forall x, V (init x)) -> closed_in p V ->
  (forall w q x, nth_error t w = Some q -> In x (wcells (pkd q)) -> V (wval t w x)) /\
  (forall c k, k < N -> evaluated p c (actregs p t c N) k -> kV V (ins p c k (actregs p t c N)) (actregs p t c N k)).
Proof.
  intros Ini p N V t wo W Cf Ad En Vi Cl. set (A := fun c : nat => actregs p t c N). set (q := pcut p N A).
  assert (Clq : closed_in q V) by (apply cut_closed; exact Cl).
  pose proof (values_gen Ini q (N + 4) V (cut_wf p N A W) Vi Clq t (cut_run p N A t (proj1 Ad) (proj1 (proj2 Ad)))) as [H1 H2].
  split; [exact H1|]. intros c k Lk Ev.
  assert (R : actregs q t c (N + 4) = actregs p t c N) by exact (proj2 (cut_actual_full p N t c)).
  assert (I9 : ins q c k (actregs p t c N) = ins p c k (actregs p t c N)) by (apply cut_below; exact Lk).
  specialize (H2 (cut_finished p N t (proj1 (proj2 Ad))) c k ltac:(lia)). rewrite R, I9 in H2. apply H2.
  unfold evaluated in *. rewrite I9. exact Ev.
Qed.
