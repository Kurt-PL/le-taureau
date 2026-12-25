(* H_walk -> H_run.  The part of t that stands at or before tau is taken, under the run's valuation,
   by an evaluation that lacks it (the text's condition on an early part, or, for the hole access
   itself, the execution); that evaluation is the run's slot j, on the same cells, and writes where
   the part does.  It comes before the guard() the run stops at, and after the replay. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Values Fenced Persistence GuardOrder RunWalk Replay RaceFreeSkeleton ConflictOrder ReplayOrder Hole ReplayOrderExtended RunsRace RunInvariant WalkBelowStop SlotInduction.
Import ListNotations.

Lemma relfind_app : forall a b k v, relfind a k = Some v -> relfind (a ++ b) k = Some v.
Proof.
  intros a b k v. unfold relfind. induction a as [|x a IH]; [discriminate|]. cbn [app find].
  destruct (rkey_eqb (fst x) k); auto.
Qed.

Section WithInit.
Context {Ini : Init}.

(* a slot changes the register of its own slot only *)
Lemma walk_rg_other : forall p c t cnt rel act nu n j, j <> n ->
  rg_ (wrun p c t cnt rel act nu (S n)) j = rg_ (wrun p c t cnt rel act nu n) j.
Proof.
  intros p c t cnt rel act nu n j Ne. rewrite wrun_S_nu. destruct (wrun p c t cnt rel act nu n) as [[r u] o].
  unfold vstep, rg_. destruct (negb _); [reflexivity|]. cbn [fst].
  destruct (ins p c n r); cbn [fst]; try reflexivity; unfold upd; destruct (Nat.eqb_spec j n); congruence.
Qed.
Lemma walk_rg_later : forall p c t cnt rel act nu a b j, j < a -> a <= b ->
  rg_ (wrun p c t cnt rel act nu b) j = rg_ (wrun p c t cnt rel act nu a) j.
Proof.
  intros p c t cnt rel act nu a b j Lj L. induction L as [|b L IH]; [reflexivity|].
  rewrite walk_rg_other by lia. exact IH.
Qed.
(* what slot n pushes *)
Lemma walk_push : forall p c t cnt rel act nu n,
  let w := wrun p c t cnt rel act nu n in
  executes (ins p c n (rg_ w)) (rg_ w) = true -> ins p c n (rg_ w) <> INop ->
  exists e, outs (wrun p c t cnt rel act nu (S n)) = e :: outs w /\ eslot e = n /\ ei e = ins p c n (rg_ w).
Proof.
  intros p c t cnt rel act nu n. cbv zeta. rewrite wrun_S_nu. destruct (wrun p c t cnt rel act nu n) as [[r u] o].
  unfold vstep, rg_, outs. cbn [fst snd]. intros X Nn. rewrite X. cbn [negb].
  destruct (ins p c n r) eqn:I; try congruence; eexists; cbn [snd]; repeat split.
Qed.
Lemma walk_shape : forall p c t cnt rel act nu n,
  outs (wrun p c t cnt rel act nu (S n)) = outs (wrun p c t cnt rel act nu n) \/
  exists e, outs (wrun p c t cnt rel act nu (S n)) = e :: outs (wrun p c t cnt rel act nu n) /\ eslot e = n /\
            ei e = ins p c n (rg_ (wrun p c t cnt rel act nu n)) /\ executes (ei e) (rg_ (wrun p c t cnt rel act nu n)) = true.
Proof.
  intros p c t cnt rel act nu n. rewrite wrun_S_nu. destruct (wrun p c t cnt rel act nu n) as [[r u] o].
  unfold vstep, rg_, outs. cbn [fst snd]. destruct (executes (ins p c n r) r) eqn:X; cbn [negb]; [|left; reflexivity].
  destruct (ins p c n r) eqn:I; try (left; reflexivity); right; eexists; cbn [snd]; (split; [reflexivity|]); cbn [eslot ei];
    repeat split; exact X.
Qed.

(* each evaluation of a walk sits on top of those of the slots before it *)
Lemma walk_split : forall p c t cnt rel act nu N h e r,
  outs (wrun p c t cnt rel act nu N) = h ++ e :: r ->
  exists j, j < N /\ outs (wrun p c t cnt rel act nu (S j)) = e :: outs (wrun p c t cnt rel act nu j) /\
            r = outs (wrun p c t cnt rel act nu j).
Proof.
  intros p c t cnt rel act nu N. induction N as [|N IH]; intros h e r E; [destruct h; discriminate|].
  destruct (walk_shape p c t cnt rel act nu N) as [Q|(e0 & Q & _)].
  - rewrite Q in E. destruct (IH _ _ _ E) as (j & L & A). exists j. split; [lia|exact A].
  - rewrite Q in E. destruct h as [|a h].
    + injection E as -> <-. exists N. auto.
    + injection E as _ E. destruct (IH _ _ _ E) as (j & L & A). exists j. split; [lia|exact A].
Qed.
Lemma walk_mono : forall p c t cnt rel act nu a b, a <= b ->
  incl (outs (wrun p c t cnt rel act nu a)) (outs (wrun p c t cnt rel act nu b)).
Proof.
  intros p c t cnt rel act nu a b L. induction L as [|b L IH]; [apply incl_refl|].
  destruct (walk_shape p c t cnt rel act nu b) as [Q|(e0 & Q & _)]; rewrite Q; [exact IH|].
  intros z Z. right. exact (IH z Z).
Qed.

(* what a walk pushes at a slot, in terms of the state there *)
Lemma push_parts : forall p c t cnt rel act nu n e,
  let w := wrun p c t cnt rel act nu n in
  outs (wrun p c t cnt rel act nu (S n)) = e :: outs w ->
  eslot e = n /\ ei e = ins p c n (rg_ w) /\ executes (ei e) (rg_ w) = true /\
  match ins p c n (rg_ w) with
  | ILd a xs _ => elp e = take t c (KLd (dd xs), opT a) (used_ w) /\ esp e = None
  | ISt a xs _ v => elp e = None /\ evs e = projs (length (dd xs)) (v (rg_ w)) /\
                    esp e = take t c (KSt (dd xs) (evs e), opT a) (used_ w)
  | ICas a xs _ _ _ => elp e = take t c (KCl (dd xs) true, opT a) (used_ w) /\
                      (forall s, esp e = Some s -> exists l o, elp e = Some l /\ storeof l 0 t = Some (s, o))
  | IFn f => elp e = None /\ esp e = take t c (KF f, opT ty0) (used_ w)
  | INop => False
  end.
Proof.
  intros p c t cnt rel act nu n e. cbv zeta. rewrite wrun_S_nu. destruct (wrun p c t cnt rel act nu n) as [[r u] o].
  unfold vstep, rg_, used_, outs. cbn [fst snd]. intros E.
  destruct (executes (ins p c n r) r) eqn:X; cbn [negb] in E; [|apply (f_equal (@length _)) in E; cbn in E; lia].
  destruct (ins p c n r) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; cbn [snd icells] in E;
    try (apply (f_equal (@length _)) in E; cbn in E; lia); injection E as <-; cbn [eslot ei elp esp evs];
    repeat split; auto.
  intros s9. destruct (take t c (KCl (dd xs) true, opT md) u) as [l|]; [|discriminate].
  destruct (storeof l 0 t) as [[s0 o0]|] eqn:S9; [|discriminate]. intros Q. injection Q as ->. eauto.
Qed.

(* every part of a context is held by one of its evaluations in the execution *)
Lemma fin_part : forall p N T c n q, finishedb p N T = true -> c < length p ->
  nth_error T n = Some q -> pctx q = c -> exists e, In e (fin p N T c) /\ In n (parts_of e).
Proof.
  intros p N T c n q Fin Lc Hn Cq. unfold finishedb in Fin. rewrite forallb_forall in Fin.
  specialize (Fin c). assert (Ic : In c (seq 0 (length p))) by (apply in_seq; lia). specialize (Fin Ic).
  unfold ctx_finished in Fin. apply andb_true_iff in Fin. destruct Fin as [Fin _]. apply andb_true_iff in Fin.
  destruct Fin as [_ U]. unfold used_all in U. rewrite forallb_forall in U.
  assert (In_ : In n (seq 0 (length T))). { apply in_seq. assert (nth_error T n <> None) by congruence. apply nth_error_Some in H. lia. }
  specialize (U n In_). rewrite Hn, Cq, Nat.eqb_refl in U. cbn [negb orb] in U. apply memn_in in U.
  apply in_flat_map in U. destruct U as (e & Ie & U). rewrite actual_outs in Ie. apply in_rev in Ie.
  exists e. split; [exact Ie|]. unfold parts_of. apply in_app_iff in U. apply in_or_app.
  destruct U as [U|U]; [right|left]; destruct (elp e), (esp e); cbn in U |- *; tauto.
Qed.

(* the outcome the walk pushes at a joint slot is the one it takes there *)
Lemma takes_eok : forall p c rs ro t cnt rel k e md xs g ex nw,
  takes p c rs ro t cnt rel false (nur rs ro) k ->
  ins p c k (rg_ (walk p c t cnt rel false (nur rs ro) k)) = ICas md xs g ex nw ->
  g (rg_ (walk p c t cnt rel false (nur rs ro) k)) = true ->
  outs (walk p c t cnt rel false (nur rs ro) (S k)) = e :: outs (walk p c t cnt rel false (nur rs ro) k) ->
  eok e = ro k.
Proof.
  intros p c rs ro t cnt rel k e md xs g ex nw Tk Ei Gd Eo.
  assert (S9 : walk p c t cnt rel false (nur rs ro) (S k)
               = vstep p c t cnt rel false (nur rs ro) (walk p c t cnt rel false (nur rs ro) k) k) by apply wrun_S_nu.
  rewrite S9 in Eo. unfold takes in Tk. destruct (walk p c t cnt rel false (nur rs ro) k) as [[r u] o].
  unfold rg_ in Ei, Gd. cbn [fst] in Ei, Gd. unfold vstep, outs in Eo. cbn [snd] in Eo.
  assert (X : executes (ins p c k r) r = true) by (rewrite Ei; unfold executes, icond; cbn; exact Gd).
  specialize (Tk X). rewrite X in Eo. cbn [negb] in Eo. rewrite Ei in Eo, Tk. cbn [snd] in Eo. injection Eo as <-.
  cbn [eok]. exact (proj2 Tk).
Qed.

(* the event of the run at a slot it passed *)
Lemma event_at : forall p c s1 ext s2, steps p s1 ext s2 -> wf p -> (forall e, In e ext -> sx e = c) ->
  forall j, sp s1 c <= j -> j < sp s2 c ->
  exists e, In e ext /\ sx e = c /\ sk e = j /\
    (executes (ins p c j (sr s2 c)) (sr s2 c) = true -> isacc (ins p c j (sr s2 c)) = true ->
     sacc e = Some (icells (ins p c j (sr s2 c)),
                    match ins p c j (sr s2 c) with ISt _ _ _ _ => true | ICas _ _ _ _ _ => vok (sr s2 c j) | _ => false end)).
Proof.
  intros p c s1 ext s2 H W. induction H as [s|s ext s3 ev_ s4 H IH S_]; intros Own j L1 L2; [lia|].
  assert (Ce : sx ev_ = c) by (apply Own; apply in_or_app; right; left; reflexivity).
  destruct (step_shape_ p s3 ev_ s4 S_) as (Ek & Ps & Rs).
  assert (Sp : sp s4 c = S (sp s3 c)) by (rewrite Ps, Ce, Nat.eqb_refl; reflexivity).
  assert (Keep : forall i, i < sp s3 c -> sr s4 c i = sr s3 c i).
  { intros i Li. apply Rs. right. rewrite Ce. lia. }
  destruct (Nat.eq_dec j (sp s3 c)) as [->|Ne].
  - exists ev_. split; [apply in_or_app; right; left; reflexivity|]. split; [exact Ce|]. split; [rewrite Ek, Ce; reflexivity|].
    set (j := sp s3 c) in *.
    destruct (W c j (sr s3 c) (sr s4 c)) as [E1 E2]; [intros i Li; symmetry; apply Keep; exact Li|].
    rewrite <- E1. intros X Ia.
    assert (X3 : executes (ins p c j (sr s3 c)) (sr s3 c) = true) by (rewrite <- X; unfold executes, icond; rewrite E2; reflexivity).
    clear X E1 E2.
    destruct S_ as [s0 c0 i9 H0 A0 C0|s0 c0 md xs g H0 C0|s0 c0 md xs g v0 H0 C0|s0 c0 md xs g ex nw b H0 C0 ok|s0 c0 f H0|s0 c0 H0];
      cbn [sx] in Ce; subst c0; unfold j in *.
    + unfold executes in X3. rewrite H0, A0, C0 in X3. discriminate.
    + rewrite H0. reflexivity.
    + rewrite H0. reflexivity.
    + rewrite H0. cbn [sacc icells sr]. unfold upd. rewrite !Nat.eqb_refl, vok_vd. reflexivity.
    + rewrite H0 in Ia. discriminate.
    + rewrite H0 in Ia. discriminate.
  - destruct (IH ltac:(intros e He; apply Own; apply in_or_app; auto) j L1 ltac:(lia)) as (e & Ie & Cx & Kx & Sa).
    exists e. split; [apply in_or_app; left; exact Ie|]. split; [exact Cx|]. split; [exact Kx|].
    destruct (W c j (sr s3 c) (sr s4 c)) as [E1 E2]; [intros i Li; symmetry; apply Keep; lia|].
    rewrite <- E1. intros X Ia. rewrite (Keep j) by lia. apply Sa; [|exact Ia].
    rewrite <- X. unfold executes, icond. rewrite E2. reflexivity.
Qed.
End WithInit.

Section Thm.
Context {Ini : Init}.

(* the evaluation that holds the part of a fence is that fence *)
Lemma guard_holds : forall p N T c e q qg f0, run p N T -> In e (fin p N T c) -> In q (parts_of e) ->
  nth_error T q = Some qg -> pkd qg = KF f0 -> ei e = IFn f0 /\ esp e = Some q.
Proof.
  intros p N T c e q qg f0 R Ie Pq Hq Kq.
  destruct (ev_pushed p c T N e Ie) as (_ & Pu & Eo & _).
  destruct (push_parts p c T [] [] true nuact (eslot e) e Eo) as (_ & Ei & _ & Pp).
  assert (Sig : forall s u, take T c s u = Some q -> same_kcv (KF f0) (fst s) = true).
  { intros s u H. destruct (take_spec _ _ _ _ _ H) as (q0 & Hq0 & _ & Sg & _). rewrite Hq in Hq0. injection Hq0 as <-.
    apply samesig_kcv in Sg. rewrite Kq in Sg. exact Sg. }
  unfold parts_of in Pq. apply in_app_iff in Pq.
  assert (A : esp e = Some q \/ elp e = Some q).
  { destruct Pq as [Pq|Pq]; [left; destruct (esp e); [destruct Pq as [<-|[]]; reflexivity|destruct Pq]
                            |right; destruct (elp e); [destruct Pq as [<-|[]]; reflexivity|destruct Pq]]. }
  change (wrun p c T [] [] true nuact (eslot e)) with (St p c T (eslot e)) in Ei, Pp.
  destruct (ins p c (eslot e) (rg_ (St p c T (eslot e)))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I.
  - exfalso. destruct Pp as [H1 H2]. destruct A as [A|A]; [congruence|].
    rewrite A in H1. symmetry in H1. apply Sig in H1. discriminate.
  - exfalso. destruct Pp as (H1 & _ & H2). destruct A as [A|A]; [|congruence].
    rewrite A in H2. symmetry in H2. apply Sig in H2. discriminate.
  - exfalso. destruct Pp as [H1 H2]. destruct A as [A|A].
    + destruct (H2 _ A) as (l & o & _ & So). destruct (storeof_spec _ _ _ _ _ So) as (a0 & ys & vs & Ha & _ & Ka).
      rewrite Nat.sub_0_r, Hq in Ha. injection Ha as <-. rewrite Kq in Ka. discriminate.
    + rewrite A in H1. symmetry in H1. apply Sig in H1. discriminate.
  - destruct Pp as [H1 H2]. destruct A as [A|A]; [|congruence].
    rewrite A in H2. symmetry in H2. apply Sig in H2. cbn in H2.
    split; [|exact A]. rewrite Ei. apply fk_eqb_eq in H2. congruence.
  - destruct Pp.
Qed.

(* every access of the execution has its node *)
Lemma mk_acc : forall p N T, finishedb p N T = true -> forall c e, c < length p -> In e (fin p N T c) -> isacc (ei e) = true ->
  exists a, In a (accs p N T) /\ actx a = c /\ aslot a = eslot e /\ first_part e = Some (aid a).
Proof.
  intros p N T Fin c e Lc Ie Ia.
  assert (F : exists f, first_part e = Some f).
  { destruct (final_ev p N T Fin c e Ie) as [Cm _]. unfold complete in Cm. unfold first_part.
    destruct (ei e) eqn:I; cbn [isacc] in Ia; try discriminate Ia.
    - destruct (elp e); [eauto|discriminate].
    - destruct (elp e); [eauto|]. destruct (esp e); [eauto|discriminate].
    - destruct (elp e); [eauto|discriminate]. }
  destruct F as (f & F). unfold accs.
  assert (M : exists a, In a (mkacc T (knows T) c e) /\ actx a = c /\ aslot a = eslot e /\ aid a = f).
  { unfold mkacc. rewrite Ia. cbn [negb]. unfold first_part in F. rewrite F. eexists. split; [left; reflexivity|]. auto. }
  destruct M as (a & Ma & A1 & A2 & A3). exists a. split; [|split; [exact A1|split; [exact A2|congruence]]].
  apply in_flat_map. exists c. split; [apply in_seq; lia|]. apply in_flat_map. exists e. split; [|exact Ma].
  rewrite actual_outs. apply -> in_rev. exact Ie.
Qed.

Theorem run_from_walk : H_walk -> H_run.
Proof.
  intros HW p N T wo W Cf Bd Ad tau Mb L sl s K Re Is Ma MemA Hcf t It Lt NtL Rv s1 S1 Own Le1 x q tm w Itm Le_.
  pose proof (proj1 Ad) as R. pose proof (proj1 (proj2 Ad)) as Fin.
  assert (Lk : linked T) by exact (run_linked _ _ _ R).
  set (c := actx t) in *.
  destruct (acc_of p N T t It) as (ea & Av & Mk). fold c in Av, Mk. destruct Av as [Lc Ie].
  change (outs (St p c T N)) with (fin p N T c) in Ie.
  destruct (fields T _ _ _ Mk) as (Isa & Fp & _ & Sl & Rd & Wr & _).
  assert (Comp : (forall e, In e (fin p N T c) -> forall i, In i (parts_of e) -> i < tau) ->
             forall e, In e (fin p N T c) -> complete_at p N T tau c e).
  { intros H e He. apply (complete_of_all p N T wo W Ad tau c (S (eslot e)) tau); [|lia|exact He|lia].
    intros e' He' _. exact (H e' He'). }
  (* a load part is before its store part *)
  assert (Ls : forall e l s0, In e (fin p N T c) -> elp e = Some l -> esp e = Some s0 -> l < s0).
  { intros e l s0 He El Es. pose proof (cas_of p N T c e l s0 He El Es) as Ic.
    destruct (stored p N T W R Fin c e s0 He Ic Es) as (qs & l0 & Hq & Kq & El0). assert (l0 = l) by congruence. subst l0.
    destruct (firstn_snoc T s0 qs Hq) as (_ & E2 & Ln).
    assert (Rs9 : run p N (firstn s0 T ++ [qs])).
    { apply (run_prefix p N _ (skipn (S s0) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
    assert (Kn : nth_error (firstn s0 T ++ [qs]) s0 = Some qs).
    { rewrite nth_error_app2 by lia. replace (s0 - length (firstn s0 T)) with 0 by lia. reflexivity. }
    destruct (run_linked p N _ Rs9 s0 qs _ _ _ _ Kn Kq) as (q8 & w9 & Hq8 & _ & K8).
    assert (B : l < length (firstn s0 T ++ [qs])) by (apply nth_error_Some; congruence).
    rewrite length_app, Ln in B. cbn in B. destruct (Nat.eq_dec l s0) as [->|]; [|lia].
    rewrite Kn in Hq8. injection Hq8 as <-. rewrite Kq in K8. discriminate. }
  (* the first part of t is not later than its others *)
  assert (Fa : forall n, In n (parts_of ea) -> aid t <= n).
  { intros n Pn. unfold first_part in Fp. unfold parts_of in Pn. apply in_app_iff in Pn.
    destruct (elp ea) as [l|] eqn:El; destruct (esp ea) as [s0|] eqn:Es.
    - injection Fp as Fp. pose proof (Ls ea l s0 Ie El Es). destruct Pn as [[<-|[]]|[<-|[]]]; lia.
    - injection Fp as Fp. destruct Pn as [[]|[<-|[]]]. lia.
    - injection Fp as Fp. destruct Pn as [[<-|[]]|[]]. lia.
    - discriminate. }
  (* the part of t the item speaks of *)
  assert (Part : exists n y, nth_error T n = Some y /\ pctx y = c /\ n <= tau /\ In n (parts_of ea) /\
     In x (icells (ei ea)) /\
     if w then (exists vs, pkd y = KSt (icells (ei ea)) vs /\ elp ea = None /\ esp ea = Some n) \/
               (exists vs l, pkd y = KCs (icells (ei ea)) vs l true /\ elp ea = Some l /\ esp ea = Some n)
     else elp ea = Some n /\ (pkd y = KLd (icells (ei ea)) \/ exists wl, pkd y = KCl (icells (ei ea)) wl)).
  { destruct (ev_pushed p c T N ea Ie) as (_ & _ & Eo0 & _).
    destruct (step_shape p T c (eslot ea) ea Eo0) as (Sh & _ & _).
    pose proof (sh_i _ _ _ _ _ _ _ Sh) as Ei0.
    destruct Itm as [Rx|s0 Jx Rl9].
    - red in Rx. rewrite Rd in Rx. destruct (elp ea) as [l|] eqn:El; [|destruct Rx].
      assert (Kl : exists q0, nth_error T l = Some q0 /\ pctx q0 = c /\
                 (pkd q0 = KLd (icells (ei ea)) \/ exists wl, pkd q0 = KCl (icells (ei ea)) wl)).
      { rewrite Ei0. destruct (ins p c (eslot ea) (rg_ (St p c T (eslot ea)))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I.
        - destruct (sh_ld _ _ _ _ _ _ _ Sh _ _ _ I) as (H & _). rewrite El in H. symmetry in H.
          destruct (take_spec _ _ _ _ _ H) as (q0 & Hq & Cq & Sg & _). exists q0. split; [exact Hq|]. split; [exact Cq|].
          left. apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg; destruct (pkd q0); intros Sg; cbn in Sg; try discriminate. apply lst_eqb_eq in Sg. subst. reflexivity.
        - destruct (sh_st _ _ _ _ _ _ _ Sh _ _ _ _ I) as (H & _). congruence.
        - destruct (sh_cas _ _ _ _ _ _ _ Sh _ _ _ _ _ I) as (H & _). rewrite El in H. symmetry in H.
          destruct (take_spec _ _ _ _ _ H) as (q0 & Hq & Cq & Sg & _). exists q0. split; [exact Hq|]. split; [exact Cq|].
          right. apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg; destruct (pkd q0) as [| |ys wl| |]; intros Sg; cbn in Sg; try discriminate. apply lst_eqb_eq in Sg. subst. eauto.
        - destruct (sh_fn _ _ _ _ _ _ _ Sh _ I) as (H & _). congruence.
        - rewrite Ei0 in Isa. cbn in Isa. discriminate. }
      destruct Kl as (q0 & Hq & Cq & Kq). exists l, q0.
      assert (Al : aid t = l) by (unfold first_part in Fp; rewrite El in Fp; congruence).
      split; [exact Hq|]. split; [exact Cq|]. split; [lia|]. split; [apply lp_in; exact El|]. split.
      + assert (M : map fst (pobs q0) = icells (ei ea)).
        { apply (load_cells p N T R l q0); [exact Hq|]. destruct Kq as [K0|(wl & K0)]; eauto. }
        rewrite <- M. unfold partobs in Rx. rewrite Hq in Rx. exact Rx.
      + split; [reflexivity|exact Kq].
    - rewrite Wr in Jx. destruct (esp ea) as [s9|] eqn:Es; [|destruct Jx].
      apply in_map_iff in Jx. destruct Jx as (z & Ez & Iz). injection Ez as -> ->.
      assert (Ks : exists q0, nth_error T s0 = Some q0 /\ pctx q0 = c /\
                 ((exists vs, pkd q0 = KSt (icells (ei ea)) vs /\ elp ea = None) \/
                  (exists vs l, pkd q0 = KCs (icells (ei ea)) vs l true /\ elp ea = Some l))).
      { destruct (ev_St p c T N ea Lk Ie) as (_ & Hs & _). destruct (Hs _ Es) as (q0 & Hq & Cq & _).
        exists q0. split; [exact Hq|]. split; [exact Cq|]. rewrite Ei0 in Iz.
        destruct (ins p c (eslot ea) (rg_ (St p c T (eslot ea)))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I.
        - destruct (sh_ld _ _ _ _ _ _ _ Sh _ _ _ I) as (_ & H & _). congruence.
        - destruct (sh_st _ _ _ _ _ _ _ Sh _ _ _ _ I) as (H0 & _ & H). rewrite Es in H. symmetry in H.
          destruct (take_spec _ _ _ _ _ H) as (q1 & Hq1 & _ & Sg & _). rewrite Hq in Hq1. injection Hq1 as <-.
          left. apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg; destruct (pkd q0) as [|ys vs| | |]; intros Sg; cbn in Sg; try discriminate. apply andb_true_iff in Sg.
          destruct Sg as [S1a _]. apply lst_eqb_eq in S1a. subst. exists vs. rewrite Ei0. split; [reflexivity|exact H0].
        - assert (Ic : is_cas (ei ea) = true) by (rewrite Ei0; reflexivity).
          destruct (stored p N T W R Fin c ea s0 Ie Ic Es) as (qs & l0 & Hqs & Kq & El0).
          rewrite Hq in Hqs. injection Hqs as <-. right.
          assert (Ok : eok ea = true) by (unfold real in Rl9; rewrite Hq, Kq in Rl9; exact Rl9).
          rewrite Ok in Kq. eauto.
        - rewrite (sh_i _ _ _ _ _ _ _ Sh), I in Isa. discriminate.
        - destruct Iz. }
      destruct Ks as (q0 & Hq & Cq & Kq). exists s0, q0. split; [exact Hq|]. split; [exact Cq|]. split; [exact Le_|].
      split; [apply sp_in; exact Es|]. split; [exact Iz|].
      destruct Kq as [(vs & K0 & El)|(vs & l & K0 & El)]; [left; exists vs|right; exists vs, l]; auto. }
  destruct Part as (n & y & Hy & Cy & Ln_ & Pn & Ix & Ky).
  pose proof (Fa n Pn) as An.
  assert (NL : n < length T) by (apply nth_error_Some; congruence).
  (* tau is a time of the execution *)
  assert (NotP : below_hole p N T tau c (aslot t) -> aid t < tau -> False).
  { intros B A. apply NtL. apply MemA. split; [exact It|]. split; [exact A|exact B]. }
  assert (TL : tau < length T).
  { destruct (le_lt_dec (length T) tau) as [G|]; [|assumption]. exfalso. apply NotP; [|lia].
    intros e0 He0 _. apply Comp; [|exact He0]. intros e He i Pi.
    assert (In i (used_ (St p c T N))).
    { rewrite used_parts by exact Lk. apply in_flat_map. exists e. auto. }
    pose proof (used_lt p c T N i Lk H). lia. }
  destruct (nth_error T tau) as [xp|] eqn:Hxp; [|apply nth_error_None in Hxp; lia].
  destruct (HW p N T wo W Cf Bd Ad tau TL Mb L sl s K Re Is Ma MemA Hcf xp Hxp c Lc Rv s1 S1 Own Le1)
    as [Ra|(ext & s2 & S2 & Own2 & Le2 & Stop & ro & Rg2 & At)]; [left; exact Ra|right].
  exists ext, s2. split; [exact S2|]. split; [exact Own2|]. split; [exact Le2|].
  set (t0 := firstn tau T) in *.
  set (cnt := ccnt t0 c ++ (if Nat.eqb (pctx xp) c then pcnt xp else [])) in *.
  set (rel := crel t0 c ++ (if Nat.eqb (pctx xp) c then own_rel p (firstn tau T) xp N else [])) in *.
  set (rs := run_syms p c s2) in *. set (nu := nur rs ro) in *.
  assert (Rt0 : run p N t0).
  { apply (run_prefix p N t0 (skipn tau T)). unfold t0. rewrite firstn_skipn. exact R. }
  assert (Lt0 : length t0 = tau) by (unfold t0; rewrite length_firstn; lia).
  assert (FT : from_T T c rel cnt).
  { unfold rel, cnt, t0. destruct (Nat.eqb_spec (pctx xp) c) as [E|E]; [exact (from_own p N T R tau xp c Hxp E)|].
    rewrite !app_nil_r. destruct (firstn_snoc T tau xp Hxp) as (_ & E2 & _). split.
    - intros j I. rewrite E2. unfold ccnt. rewrite flat_map_app. apply in_or_app. left. exact I.
    - intros k b H. unfold relfind in H. destruct (find _ _) as [[k' b']|] eqn:F; [|discriminate]. injection H as ->.
      apply find_some in F. destruct F as [I Q]. cbn [fst] in Q. left. exists k'. split; [exact Q|].
      rewrite E2. unfold crel. rewrite flat_map_app. apply in_or_app. left. exact I. }
  (* the replayed slots *)
  destruct (others_keep p c s Rv s1 S1) as [Sp1 Sr1]; [intros e He; apply Own; exact He|].
  destruct Is as (_ & Ps & Rs9).
  set (k0 := sp s1 c).
  assert (K0 : k0 = nxtn c L) by (unfold k0; rewrite Sp1; apply Ps).
  destruct (steps_mono p s1 ext s2 S2 c) as [Mono Keep]. fold k0 in Mono, Keep.
  assert (Reg : forall j, j < k0 -> sr s2 c j = rg_ (St p c T (S j)) j).
  { intros j Lj. rewrite Keep by exact Lj. rewrite Sr1, Rs9, <- K0. destruct (Nat.ltb_spec j k0); [|lia].
    unfold rf. apply rg_stable. pose proof (Le2 c). lia. }
  assert (NodeAt : forall j, j < k0 -> sync p N T c j -> exists m, In m L /\ nc m = c /\ nk m = j).
  { intros j Lj Sy. destruct (nxtn_last c L) as [Z|(h1 & z & h2 & El & Cz & Nz & _)]; [lia|].
    destruct (Nat.eq_dec j (nk z)) as [->|Ne].
    - exists z. split; [rewrite El; apply in_or_app; right; left; reflexivity|auto].
    - destruct (no_po _ _ _ _ _ K h1 z h2 El j ltac:(lia) ltac:(rewrite Cz; exact Sy)) as (m & Im & Cm & Nm).
      exists m. split; [rewrite El; apply in_or_app; left; exact Im|]. split; [congruence|exact Nm]. }
  assert (NodeLt : forall m, In m L -> nc m = c -> nk m < k0).
  { intros m Im Cm. destruct (In_nth_error _ _ Im) as (i & Hi). destruct (nxtn_last c L) as [Z|(h1 & z & h2 & El & Cz & Nz & Af)].
    - exfalso. clear - Z Im Cm. unfold nxtn in Z. revert Z. induction L as [|a l IH] using rev_ind; [destruct Im|].
      rewrite fold_left_app. cbn [fold_left]. apply in_app_iff in Im. destruct (Nat.eqb_spec (nc a) c) as [|Na]; [discriminate|].
      intros Z. destruct Im as [Im|[<-|[]]]; [exact (IH Im Z)|congruence].
    - assert (Im' := Im). rewrite El in Im'. apply in_app_iff in Im'. destruct Im' as [I1|[<-|I2]].
      + apply in_split in I1. destruct I1 as (u1 & u2 & Eu).
        assert (Hm : nth_error L (length u1) = Some m).
        { rewrite El, Eu. rewrite <- app_assoc. cbn [app]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
        assert (Hz : nth_error L (length h1) = Some z) by (rewrite El, nth_error_app2, Nat.sub_diag by lia; reflexivity).
        pose proof (order_slots p N T W tau L (length u1) (length h1) m z K Hm Hz
                      ltac:(rewrite Eu, length_app; cbn; lia) ltac:(congruence)). lia.
      + lia.
      + exfalso. exact (Af m I2 Cm). }
  (* the access at an evaluation of the execution *)
  assert (Ge : In ea (fin p N T c)) by exact Ie.
  assert (Sync : forall e, In e (fin p N T c) -> isacc (ei e) = true \/ isw p c (rf p N T c) (eslot e) = true -> sync p N T c (eslot e)).
  { intros e He Kd. destruct (ev_ins p N T W c e He) as (Ex & Xx & _). unfold rf in Ex, Xx. split.
    - unfold rf. rewrite <- Ex. exact Xx.
    - destruct Kd as [Kd|Kd]; [left; unfold rf; rewrite <- Ex; exact Kd|right; exact Kd]. }
  assert (NotRep : aslot t < k0 -> False).
  { intros Lq. rewrite Sl in Lq. destruct (NodeAt (eslot ea) Lq (Sync ea Ie (or_introl Isa))) as (m & Im & Cm & Nm).
    pose proof (no_ok _ _ _ _ _ K m Im) as Ok. destruct m as [a9|c9 k9]; cbn [okn nc nk] in Ok, Cm, Nm.
    - destruct (acc_of p N T a9 Ok) as (e9 & [_ Ie9] & Mk9). rewrite Cm in Ie9, Mk9.
      change (outs (St p c T N)) with (fin p N T c) in Ie9.
      destruct (fields T _ _ _ Mk9) as (_ & _ & _ & Sl9 & _).
      assert (e9 = ea) by (apply (outs_one p c T N e9 ea Ie9 Ie); congruence). subst e9.
      assert (a9 = t).
      { unfold mkacc in Mk, Mk9. destruct (negb _); [destruct Mk|]. destruct (match elp ea with Some _ => _ | None => _ end); [|destruct Mk].
        destruct Mk as [Mk|[]]. destruct Mk9 as [Mk9|[]]. congruence. }
      subst a9. exact (NtL Im).
    - destruct Ok as (Lk9 & _ & Kg). rewrite Cm, Nm in Kg.
      destruct (ev_ins p N T W c ea Ie) as (Ex & _).
      destruct (isw_fn _ _ _ _ Kg) as [Kg'|Kg']; rewrite <- Ex in Kg'; rewrite Kg' in Isa; discriminate. }
  (* the walk of the prefix is the execution as long as the run adds no load of its own *)
  assert (State : forall K9, K9 <= sp s2 c ->
     (forall e, In e (fin p N T c) -> k0 <= eslot e < K9 -> is_load (ei e) = false /\ is_cas (ei e) = false) ->
     (forall j, rg_ (walk p c t0 cnt rel false nu K9) j = rg_ (St p c T K9) j) /\
     (forall k, k <= K9 -> used_ (walk p c t0 cnt rel false nu k) = below tau (used_ (St p c T k))) /\
     (forall j, j < K9 -> sr s2 c j = rg_ (St p c T K9) j)).
  { intros K9 LK9 NoL.
    assert (Ag : forall e, In e (fin p N T c) -> eslot e < K9 ->
               (is_load (ei e) = true -> rs (eslot e) = esym e) /\ (is_cas (ei e) = true -> ro (eslot e) = eok e)).
    { intros e He Le9. destruct (lt_dec (eslot e) k0) as [Lj|Ge9].
      2:{ destruct (NoL e He ltac:(lia)) as [N1 N2]. split; intros Q; congruence. }
      destruct (ev_pushed p c T N e He) as (Lk9 & Pu & Eo & _).
      destruct (step_shape p T c (eslot e) e Eo) as (Sh & _ & Rg).
      pose proof (sh_i _ _ _ _ _ _ _ Sh) as Ei9.
      assert (Ins : ins p c (eslot e) (sr s2 c) = ins p c (eslot e) (rg_ (St p c T (eslot e))) /\
                    ieval (ins p c (eslot e) (rg_ (St p c T (eslot e)))) (sr s2 c)
                    = ieval (ins p c (eslot e) (rg_ (St p c T (eslot e)))) (rg_ (St p c T (eslot e)))).
      { destruct (W c (eslot e) (rg_ (St p c T (eslot e))) (sr s2 c)) as [E1 E2].
        - intros i Li. rewrite Reg by lia. rewrite (rg_stable p c T i (eslot e)) by lia. reflexivity.
        - split; symmetry; assumption. }
      destruct Ins as [Ins Ie2]. unfold rs, run_syms. rewrite Ins, <- Ei9, (Reg _ Lj), Rg, <- Ei9.
      assert (Len : is_load (ei e) = true -> projs (length (icells (ei e))) (enc (esym e)) = esym e).
      { intros Ld. rewrite Ei9 in Ld. pose proof (sh_nsym _ _ _ _ _ _ _ Sh Ld) as Q. rewrite <- Ei9 in Q.
        rewrite <- Q. destruct (esym e); [reflexivity|]. apply projs_enc. discriminate. }
      split.
      - intros Q. destruct (ei e) eqn:I; cbn [is_load is_cas] in *; try discriminate Q.
        + exact (Len eq_refl).
        + rewrite vv_vd. exact (Len eq_refl).
      - intros Ic. assert (X : executes (ins p c (eslot e) (sr s2 c)) (sr s2 c) = true).
        { rewrite Ins. unfold pushes in Pu. apply andb_true_iff in Pu. destruct Pu as [Pu _].
          unfold executes, icond in Pu |- *. rewrite Ie2. exact Pu. }
        assert (Ic' : is_cas (ins p c (eslot e) (sr s2 c)) = true) by (rewrite Ins, <- Ei9; exact Ic).
        destruct (At (eslot e) ltac:(lia)) as [A _]. rewrite (A Ic' X), (Reg _ Lj), Rg, <- Ei9.
        destruct (ei e); cbn [is_cas] in Ic; try discriminate Ic. apply vok_vd. }
    destruct (below_walk p N T W R Fin c tau cnt rel rs ro K9 ltac:(lia) ltac:(pose proof (Le2 c); lia) FT Ag)
      as (_ & Brg & Bus). fold t0 nu in Brg, Bus. split; [exact Brg|]. split; [exact Bus|].
    intros j Lj. transitivity (rg_ (walk p c t0 cnt rel false nu (sp s2 c)) j); [symmetry; exact (Rg2 j)|].
    transitivity (rg_ (walk p c t0 cnt rel false nu K9) j); [exact (walk_rg_later p c t0 cnt rel false nu K9 (sp s2 c) j Lj LK9)|apply Brg]. }
  assert (K02 : forall K9, K9 <= k0 ->
     forall e, In e (fin p N T c) -> k0 <= eslot e < K9 -> is_load (ei e) = false /\ is_cas (ei e) = false)
    by (intros K9 L9 e _ B; lia).
  (* the same instruction, on equal registers *)
  assert (SameI : forall k r r', (forall j, j < k -> r j = r' j) ->
     ins p c k r' = ins p c k r /\ executes (ins p c k r') r' = executes (ins p c k r) r).
  { intros k r r' A. destruct (W c k r r' A) as [E1 E2]. split; [symmetry; exact E1|].
    rewrite <- E1. unfold executes, icond. rewrite E2. reflexivity. }
  (* a guard() of the execution whose time has come is a replayed one, and everything up to it is complete *)
  assert (Guard : forall i g gt, gd p N T c g gt -> eslot g = i -> gt < tau ->
     i < k0 /\ (forall e, In e (fin p N T c) -> eslot e <= i -> complete_at p N T tau c e)).
  { intros i g gt Gg Eg Lq.
    assert (NGi : In (NG c i) L).
    { apply (no_g _ _ _ _ _ K). exists gt. split; [|exact Lq]. exists g. split; [exact Gg|exact Eg]. }
    split; [exact (NodeLt _ NGi eq_refl)|]. intros e He Le9.
    destruct (Nat.eq_dec (eslot e) i) as [Ei9|Ne].
    - assert (e = g) by (apply (outs_one p c T N e g He (proj1 Gg)); congruence). subst e.
      apply (complete_gd p N T wo W Ad tau c g gt Gg). exact Lq.
    - apply (complete_before p N T wo W Ad tau c g gt e Gg He); lia. }
  (* a guard() of the run up to a slot below which the run has added no load is one of the execution *)
  assert (RunIns : forall K9, K9 <= sp s2 c -> K9 < N ->
     (forall e, In e (fin p N T c) -> k0 <= eslot e < K9 -> is_load (ei e) = false /\ is_cas (ei e) = false) ->
     forall j, j <= K9 -> ins p c j (sr s2 c) = ins p c j (rf p N T c)).
  { intros K9 LK9 LN NoL j Lj. destruct (State K9 LK9 NoL) as (_ & _ & Rgs).
    destruct (slot_ins p N T W c j ltac:(lia)) as [E1 _]. rewrite E1.
    apply (SameI j). intros h Lh. rewrite (Rgs h ltac:(lia)). symmetry. rewrite (rg_stable p c T h j), (rg_stable p c T h K9) by lia.
    reflexivity. }
  assert (IswN : forall i r, isw p c r i = true -> i < N).
  { intros i r H. destruct (lt_dec i N) as [|G]; [assumption|]. exfalso.
    destruct (isw_fn _ _ _ _ H) as [Q|Q]; rewrite (Bd c i r ltac:(lia)) in Q; discriminate. }
  (* the slot where the run has y's access; if nothing has separated them yet, t is there *)
  assert (Goal : exists j, k0 <= j /\ j < sp s2 c /\
      executes (ins p c j (sr s2 c)) (sr s2 c) = true /\ isacc (ins p c j (sr s2 c)) = true /\
      In x (icells (ins p c j (sr s2 c))) /\
      (w = true -> match ins p c j (sr s2 c) with ISt _ _ _ _ => true | ICas _ _ _ _ _ => vok (sr s2 c j) | _ => false end = true) /\
      (~ below_hole p N T tau c (aslot t) ->
       forall ext2 g, steps p s2 ext2 g -> ~ between_walls p c (sr g c) j)).
  2:{ destruct Goal as (j & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      destruct (event_at p c s1 ext s2 S2 W ltac:(intros e He; apply Own2; exact He) j A1 A2) as (ev_ & Iv & Cv & Kv & Sv).
      exists ev_. split; [exact Iv|]. split.
      - do 2 eexists. split; [exact (Sv A3 A4)|]. split; [exact A5|exact A6].
      - intros Nb ext2 g S3. rewrite Cv, Kv. exact (A7 Nb ext2 g S3). }
  assert (Rn : run p N (firstn n T ++ [y])).
  { destruct (firstn_snoc T n y Hy) as (_ & E2 & _).
    apply (run_prefix p N _ (skipn (S n) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
  destruct (run_inv _ _ _ _ Rn) as [Rn0 (_ & _ & [[Io Nc]|[Nio (_ & _ & _ & C4 & _)]])].
  - (* y is in order: t is the access at the hole, and the run comes to it *)
    destruct (inorder_at p N T R c n y Hy Cy Io) as (m & Lm & ES & Dn & em & Eom & Pm & _).
    assert (Iem : In em (fin p N T c)).
    { apply (in_fin p N T c (S m)); [lia|]. rewrite Eom. left. reflexivity. }
    assert (em = ea) by (apply (one p N T R c em ea n); auto). subst em.
    assert (Sm : eslot ea = m).
    { destruct (walk_shape p c T [] [] true nuact m) as [Q|(e9 & Q & Es8 & _)].
      - change (wrun p c T [] [] true nuact (S m)) with (St p c T (S m)) in Q.
        change (wrun p c T [] [] true nuact m) with (St p c T m) in Q. rewrite Q in Eom.
        apply (f_equal (@length _)) in Eom. cbn in Eom. lia.
      - change (wrun p c T [] [] true nuact (S m)) with (St p c T (S m)) in Q.
        change (wrun p c T [] [] true nuact m) with (St p c T m) in Q. rewrite Q in Eom. injection Eom as ->. exact Es8. }
    assert (Bef : forall e, In e (fin p N T c) -> eslot e < m -> forall z, In z (parts_of e) -> z < n).
    { intros e He Le9 z Pz. assert (Ie' : In e (outs (St p c (firstn n T) m))).
      { rewrite <- ES. destruct (outs_ext p c T m N ltac:(lia)) as (l9 & El9 & B9).
        unfold fin in He. rewrite El9 in He. apply in_app_iff in He. destruct He as [He|He]; [|exact He].
        pose proof (B9 e He). lia. }
      assert (Lkn : linked (firstn n T)) by exact (run_linked _ _ _ Rn0).
      assert (In z (used_ (St p c (firstn n T) m))) by (rewrite used_parts by exact Lkn; apply in_flat_map; eauto).
      pose proof (used_lt p c (firstn n T) m z Lkn H). rewrite length_firstn in H0. lia. }
    assert (Bh : below_hole p N T tau c (aslot t)).
    { rewrite Sl, Sm. exact (complete_of_all p N T wo W Ad tau c m n Bef Ln_). }
    assert (Ex : aid t = tau /\ n = tau).
    { destruct (le_lt_dec tau (aid t)) as [G|G]; [lia|]. exfalso. exact (NotP Bh G). }
    destruct Ex as [At_ Nt].
    assert (M0 : k0 <= m).
    { destruct (le_lt_dec k0 m) as [|G]; [assumption|]. exfalso. apply NotRep. lia. }
    assert (NoL : forall K9, K9 <= m -> forall e, In e (fin p N T c) -> k0 <= eslot e < K9 ->
                  is_load (ei e) = false /\ is_cas (ei e) = false).
    { intros K9 LK9 e He B. assert (Ac : isacc (ei e) = false).
      { destruct (isacc (ei e)) eqn:I; [|reflexivity]. exfalso.
        (* an access before the hole would be in L *)
        destruct (mk_acc p N T Fin c e Lc He I) as (a9 & Ia9 & Ca9 & Sa9 & Fa9).
        assert (InP9 : inP p N T tau a9).
        { split; [exact Ia9|]. split.
          - assert (In (aid a9) (parts_of e)).
            { unfold first_part in Fa9. unfold parts_of. apply in_or_app. destruct (elp e); [right; left; congruence|].
              destruct (esp e); [left; left; congruence|discriminate]. }
            pose proof (Bef e He ltac:(lia) _ H). lia.
          - rewrite Ca9, Sa9. intros e' He' Le'. apply (complete_of_all p N T wo W Ad tau c m n Bef Ln_ e' He'). lia. }
        apply MemA in InP9. pose proof (NodeLt _ InP9 Ca9) as H. cbn [nk] in H. lia. }
      destruct (ei e); cbn [isacc] in Ac; try discriminate Ac; auto. }
    assert (M2 : m < sp s2 c).
    { destruct (le_lt_dec (sp s2 c) m) as [G|]; [|assumption]. exfalso.
      destruct Stop as [SN|Ig]; [lia|]. set (g := sp s2 c) in *.
      assert (Iw : isw p c (rf p N T c) g = true).
      { rewrite <- Ig. symmetry. apply isw_ext. exact (RunIns g (le_n _) ltac:(lia) (NoL g G)). }
      destruct (guard_eval p N T W Fin c g ltac:(lia) Iw) as (gg & gt & Gg & Es8).
      destruct (Nat.eq_dec g m) as [Eq|Ne].
      - assert (gg = ea) by (apply (outs_one p c T N gg ea (proj1 Gg) Ie); congruence). subst gg.
        rewrite (gd_noacc p N T W Fin c ea gt Gg) in Isa. discriminate.
      - assert (gt < tau).
        { apply (complete_gd p N T wo W Ad tau c gg gt Gg). apply (complete_of_all p N T wo W Ad tau c m n Bef Ln_ gg (proj1 Gg)). lia. }
        destruct (Guard g gg gt Gg Es8 H) as [G2 _]. lia. }
    destruct (State m ltac:(lia) (NoL m (le_n _))) as (_ & _ & Rgm).
    destruct (ev_pushed p c T N ea Ie) as (_ & Pu & _ & Eie). rewrite Sm in Pu, Eie.
    destruct (SameI m (rg_ (St p c T m)) (sr s2 c) ltac:(intros j Lj; symmetry; apply Rgm; exact Lj)) as [E1 E2].
    assert (Xm : executes (ins p c m (sr s2 c)) (sr s2 c) = true).
    { rewrite E2. unfold pushes in Pu. apply andb_true_iff in Pu. exact (proj1 Pu). }
    assert (Im : ins p c m (sr s2 c) = ei ea) by (rewrite E1; symmetry; exact Eie).
    exists m. split; [exact M0|]. split; [exact M2|]. split; [exact Xm|]. rewrite Im.
    split; [exact Isa|]. split; [exact Ix|]. split; [|intros Nb; contradiction].
    intros Ew. rewrite Ew in Ky. destruct Ky as [(vs & _ & El & Es)|(vs & l & _ & El & Es)].
    + destruct (ev_pushed p c T N ea Ie) as (_ & _ & Eo9 & _).
      destruct (step_shape p T c (eslot ea) ea Eo9) as (Sh & _ & _).
      pose proof (sh_i _ _ _ _ _ _ _ Sh) as E9. destruct (ei ea) eqn:I9; try reflexivity.
      * destruct (sh_ld _ _ _ _ _ _ _ Sh _ _ _ (eq_sym E9)) as (_ & H9 & _). congruence.
      * exfalso. destruct (final_ev p N T Fin c ea Ie) as [Cm _]. unfold complete in Cm. rewrite I9, El in Cm. discriminate.
      * cbn in Isa. discriminate.
      * cbn in Isa. discriminate.
    + exfalso. pose proof (Ls ea l n Ie El Es). pose proof (Fa l (lp_in _ _ El)). lia.
  - (* y is early: under the run's own valuation *)
    specialize (C4 nu). unfold with_x in C4. rewrite Cy in C4.
    set (cnt9 := ccnt (firstn n T) c ++ pcnt y) in *. set (rel9 := crel (firstn n T) c ++ prel y ++ ownsh y) in *.
    set (tn := firstn n T) in *.
    assert (Ftn : firstn n t0 = tn).
    { unfold t0, tn. rewrite firstn_firstn. f_equal. lia. }
    assert (Sub : (exists mc, cnt = cnt9 ++ mc) /\
                  ((exists mr, rel = rel9 ++ mr) \/
                   (nth_error t0 n = Some y /\ exists mr, rel = (crel tn c ++ prel y) ++ mr))).
    { destruct (Nat.eq_dec n tau) as [Ent|Nnt].
      - assert (y = xp) by congruence. subst y. unfold cnt, rel, cnt9, rel9, tn, t0. unfold tn in Nio. rewrite Ent in Nio |- *.
        rewrite Cy, Nat.eqb_refl. unfold own_rel. rewrite Nio. split; [exists []|left; exists []]; rewrite app_nil_r; reflexivity.
      - assert (Hy0 : nth_error t0 n = Some y).
        { unfold t0. rewrite nth_error_firstn. destruct (Nat.ltb_spec n tau); [exact Hy|lia]. }
        destruct (nth_error_split t0 n Hy0) as (a1 & a2 & Es & La).
        assert (a1 = tn).
        { rewrite <- Ftn, Es, firstn_app, La, Nat.sub_diag, firstn_O, app_nil_r. rewrite <- La. symmetry. apply firstn_all. }
        subst a1. unfold cnt, rel, cnt9. rewrite Es. unfold ccnt, crel. rewrite !flat_map_app. cbn [flat_map].
        rewrite Cy, Nat.eqb_refl. split; [eexists; rewrite <- !app_assoc; reflexivity|].
        right. split; [rewrite <- Es; exact Hy0|]. eexists; rewrite <- !app_assoc; reflexivity. }
    destruct Sub as ((mc & Ec) & Er).
    (* the walk of the whole prefix under this valuation *)
    assert (Slot : forall k, k < sp s2 c ->
              takes p c rs ro t0 cnt rel false nu k /\ run_ok p c rs ro t0 cnt rel k).
    { intros k Lk9. destruct (At k Lk9) as (_ & A & B & _). auto. }
    assert (WR : forall k, k <= sp s2 c -> forall j, j < k -> rg_ (walk p c t0 cnt rel false nu k) j = sr s2 c j).
    { intros k Lk9 j Lj. transitivity (rg_ (walk p c t0 cnt rel false nu (sp s2 c)) j); [|exact (Rg2 j)].
      symmetry. exact (walk_rg_later p c t0 cnt rel false nu k (sp s2 c) j Lj Lk9). }
    assert (Rsub : forall R9 mr, rel = R9 ++ mr -> relied_ok p c rs ro t0 cnt rel (sp s2 c) cnt9 R9).
    { intros R9 mr E9. split.
      - intros j M. apply memn_in in M. apply memn_in. rewrite Ec. apply in_or_app. left. exact M.
      - intros k b Lk9 Ic X. unfold wT in *.
        destruct (SameI k (sr s2 c) (rg_ (walk p c t0 cnt rel false nu k))
                    ltac:(intros j Lj; symmetry; apply WR; [lia|exact Lj])) as [E1 E2].
        change (walk p c t0 cnt rel false (nur rs ro) k) with (walk p c t0 cnt rel false nu k) in *.
        rewrite E1 in Ic. rewrite E2 in X. destruct (At k Lk9) as (_ & _ & _ & RS9).
        specialize (RS9 Ic X). split.
        + intros H. apply RS9. left. change (relfind rel (RS k) = Some b). rewrite E9. apply relfind_app. exact H.
        + destruct (walk p c t0 cnt rel false nu k) as [[r9 u9] o9] eqn:Wk. intros q9 Tq H. apply RS9. right.
          exists q9. split; [|match goal with |- relfind _ ?kk = Some ?bb => change (relfind rel kk = Some bb) end; rewrite E9; apply relfind_app; exact H].
          unfold rg_ in E1. cbn [fst] in E1. rewrite E1 in Tq.
          match goal with |- take _ _ _ ?uu = _ => change uu with (used_ (walk p c t0 cnt rel false nu k)) end. rewrite Wk. exact Tq. }
    assert (Rl : relied_ok p c rs ro t0 cnt rel (sp s2 c) cnt9 rel9).
    { destruct Er as [(mr & Er)|(Hy0 & mr & Er)]; [exact (Rsub _ _ Er)|]. unfold rel9. rewrite app_assoc.
      apply (relied_shown p c rs ro t0 cnt rel (sp s2 c) cnt9 _ y); [intros k Lk9; apply Slot; exact Lk9| |exact (Rsub _ _ Er)].
      intros l ok Sh. unfold ownsh in Sh. destruct (pkd y) as [| | |xs vs l0 ok0|] eqn:K9; try discriminate Sh.
      injection Sh as <- <-. exists n. exact (store_once p N t0 Rt0 n y xs vs l0 ok0 Hy0 K9). }
    assert (WP : forall g, g <= sp s2 c ->
              let v := walk p c tn cnt9 rel9 false nu g in
              (forall j, rg_ v j = rg_ (walk p c t0 cnt rel false nu g) j) /\
              used_ v = below n (used_ (walk p c t0 cnt rel false nu g)) /\
              outs v = map (trunc n) (outs (walk p c t0 cnt rel false nu g))).
    { intros g Lg. rewrite <- Ftn. apply (walk_prefix p N c rs ro t0 cnt rel W Rt0 n cnt9 rel9 g); [lia| | |].
      - destruct Rl as [A B]. split; [exact A|]. intros k b Lk9. apply B. lia.
      - intros k Lk9. apply Slot. lia.
      - intros k Lk9. apply Slot. lia. }
    (* the part of a fence that the walk takes at a slot is held, in the execution, by such a fence, and
       not below a slot up to which the run has added no load *)
    assert (Owner : forall h f gt, h <= sp s2 c ->
              take t0 c (KF f, opT ty0) (used_ (walk p c t0 cnt rel false nu h)) = Some gt ->
              exists ge, In ge (fin p N T c) /\ ei ge = IFn f /\ esp ge = Some gt /\ gt < tau /\
                forall h0, h0 <= h -> (forall e, In e (fin p N T c) -> k0 <= eslot e < h0 -> is_load (ei e) = false /\ is_cas (ei e) = false) ->
                  h0 <= eslot ge).
    { intros h f gt Lh Tk.
      destruct (take_spec _ _ _ _ _ Tk) as (qg & Hq & Cq & Sg & Nu9).
      assert (Lq : gt < tau) by (assert (nth_error t0 gt <> None) by congruence; apply nth_error_Some in H; lia).
      assert (HqT : nth_error T gt = Some qg).
      { unfold t0 in Hq. rewrite nth_error_firstn in Hq. destruct (Nat.ltb_spec gt tau); [exact Hq|lia]. }
      assert (Kq : pkd qg = KF f).
      { apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg; destruct (pkd qg) as [| | | |f9]; intros Sg; cbn in Sg; try discriminate.
        apply fk_eqb_eq in Sg. congruence. }
      destruct (fin_part p N T c gt qg Fin Lc HqT Cq) as (ge & Ige & Pge).
      destruct (guard_holds p N T c ge gt qg f R Ige Pge HqT Kq) as [Kge Sge].
      exists ge. split; [exact Ige|]. split; [exact Kge|]. split; [exact Sge|]. split; [exact Lq|].
      intros h0 L0 NoL. destruct (le_lt_dec h0 (eslot ge)) as [|G]; [assumption|]. exfalso. apply Nu9.
      destruct (State h0 ltac:(lia) NoL) as (_ & Bus & _).
      assert (In gt (used_ (walk p c t0 cnt rel false nu h0))).
      { rewrite (Bus h0 (le_n _)). unfold below. apply filter_In. split; [|apply Nat.ltb_lt; exact Lq].
        rewrite used_parts by exact Lk. apply in_flat_map. exists ge. split; [|exact Pge].
        destruct (ev_pushed p c T N ge Ige) as (_ & _ & Eo9 & _).
        apply (outs_mono p c T (S (eslot ge)) h0); [lia|]. rewrite Eo9. left. reflexivity. }
      exact (proj1 (val_later p c t0 cnt rel false nu h0 h L0) gt H). }
    (* the first evaluation that lacks y *)
    destruct (cond4_first _ _ _ C4) as (l1 & e1 & l2 & El & Lke & _ & Hap).
    unfold perform in El. change (snd (wrun p c tn cnt9 rel9 false nu N)) with (outs (walk p c tn cnt9 rel9 false nu N)) in El.
    assert (El2 : outs (walk p c tn cnt9 rel9 false nu N) = rev l2 ++ e1 :: rev l1).
    { apply (f_equal (@rev _)) in El. rewrite rev_involutive, rev_app_distr in El. cbn [rev] in El.
      rewrite <- app_assoc in El. exact El. }
    destruct (walk_split p c tn cnt9 rel9 false nu N _ _ _ El2) as (j & LjN & Oj & Rj).
    change (wrun p c tn cnt9 rel9 false nu) with (walk p c tn cnt9 rel9 false nu) in Oj, Rj.
    assert (Tied : forall a, In a (outs (walk p c tn cnt9 rel9 false nu j)) -> tiedb (ei a) (ei e1) = true ->
                   happened a = true).
    { intros a Ia Ta. apply Hap; [|exact Ta]. rewrite <- Rj in Ia. apply in_rev. exact Ia. }
    assert (Acc : isacc (ei e1) = true /\ In x (icells (ei e1)) /\ icells (ei e1) = icells (ei ea)).
    { assert (Cl : icells (ei e1) = icells (ei ea) /\ isacc (ei e1) = true).
      { apply lacks_kcv_of in Lke. cbn [fst psig] in Lke. unfold lacks_kcv in Lke. destruct w.
        - destruct Ky as [(vs & K0y & _)|(vs & l & K0y & _)]; rewrite K0y in Lke; destruct (ei e1); try discriminate Lke;
            repeat (apply andb_true_iff in Lke; destruct Lke as [Lke ?]);
            match goal with H : lst_eqb (icells _) _ = true |- _ => apply lst_eqb_eq in H end; auto.
        - destruct Ky as (_ & [K0y|(wl & K0y)]); rewrite K0y in Lke; destruct (ei e1); try discriminate Lke;
            apply andb_true_iff in Lke; destruct Lke as [_ Lke]; apply lst_eqb_eq in Lke; auto. }
      destruct Cl as [Cl Ia]. split; [exact Ia|]. split; [rewrite Cl; exact Ix|exact Cl]. }
    destruct Acc as (Ae1 & Xe1 & Ce1).
    (* a fence of the run before slot j and tied to the access there has its part *)
    assert (Taken : forall h f, h < j -> h <= sp s2 c -> ins p c h (sr s2 c) = IFn f -> tiedb (IFn f) (ei e1) = true ->
               exists gt, take t0 c (KF f, opT ty0) (used_ (walk p c t0 cnt rel false nu h)) = Some gt).
    { intros i f Lij Li Gi Ti. destruct (WP i Li) as (Rgp & Up & _).
      destruct (SameI i (sr s2 c) (rg_ (walk p c tn cnt9 rel9 false nu i))) as [E1 E2].
      { intros h Lh. symmetry. rewrite Rgp. apply WR; [exact Li|exact Lh]. }
      rewrite Gi in E1.
      destruct (walk_push p c tn cnt9 rel9 false nu i) as (gv & Eg & Es8 & Ei8).
      { change (wrun p c tn cnt9 rel9 false nu i) with (walk p c tn cnt9 rel9 false nu i). rewrite E2, Gi. reflexivity. }
      { change (wrun p c tn cnt9 rel9 false nu i) with (walk p c tn cnt9 rel9 false nu i). rewrite E1. discriminate. }
      destruct (push_parts p c tn cnt9 rel9 false nu i gv Eg) as (_ & _ & _ & Pp).
      change (wrun p c tn cnt9 rel9 false nu i) with (walk p c tn cnt9 rel9 false nu i) in Eg, Ei8, Pp.
      change (wrun p c tn cnt9 rel9 false nu (S i)) with (walk p c tn cnt9 rel9 false nu (S i)) in Eg.
      rewrite E1 in Ei8, Pp. destruct Pp as [_ Sgv].
      assert (Igv : In gv (outs (walk p c tn cnt9 rel9 false nu j))).
      { apply (walk_mono p c tn cnt9 rel9 false nu (S i) j); [lia|]. 
        change (wrun p c tn cnt9 rel9 false nu (S i)) with (walk p c tn cnt9 rel9 false nu (S i)). rewrite Eg. left. reflexivity. }
      assert (Hp : happened gv = true).
      { apply Tied; [exact Igv|]. rewrite Ei8. exact Ti. }
      unfold happened in Hp. rewrite Ei8, Sgv, Up, <- Ftn, take_cut in Hp. unfold cut in Hp.
      destruct (take t0 c (KF f, opT ty0) (used_ (walk p c t0 cnt rel false nu i))) as [gt|]; [eauto|discriminate]. }
    (* a run guard() before slot j is one of the replayed ones *)
    assert (Gd : forall i, i < j -> i <= sp s2 c -> isw p c (sr s2 c) i = true ->
                 i < k0 /\ (forall e, In e (fin p N T c) -> eslot e <= i -> complete_at p N T tau c e)).
    { intros i Lij Li Gi. pose proof (IswN i _ Gi) as LiN.
      (* an access that is complete with all before it is a replayed one *)
      assert (NoAc : forall h, (forall e, In e (fin p N T c) -> eslot e < h -> complete_at p N T tau c e) ->
                 forall e, In e (fin p N T c) -> k0 <= eslot e < h -> is_load (ei e) = false /\ is_cas (ei e) = false).
      { intros h Cb e He B. assert (Ac : isacc (ei e) = false).
        { destruct (isacc (ei e)) eqn:Ia; [|reflexivity]. exfalso.
          destruct (mk_acc p N T Fin c e Lc He Ia) as (a9 & Ia9 & Ca9 & Sa9 & Fa9).
          assert (InP9 : inP p N T tau a9).
          { split; [exact Ia9|]. split.
            - exact (comp_eff p N T tau c e (aid a9) He Ia (Cb e He ltac:(lia)) (first_eff p N T Fin c e _ He Fa9)).
            - rewrite Ca9, Sa9. intros e' He' Le'. apply (Cb e' He'). lia. }
          apply MemA in InP9. pose proof (NodeLt _ InP9 Ca9) as H. cbn [nk] in H. lia. }
        destruct (ei e); cbn [isacc] in Ac; try discriminate Ac; auto. }
      destruct (hole_or p N T tau c i) as [All|(eh & Ieh & Leh & Nc & Bh)].
      - (* all that stands up to it is complete *)
        split; [|exact All].
        assert (Iw : isw p c (rf p N T c) i = true).
        { rewrite <- Gi. symmetry. apply isw_ext. apply (RunIns i Li LiN). apply NoAc. intros e He Le9. apply All; [exact He|lia]. }
        destruct (guard_eval p N T W Fin c i LiN Iw) as (gg & gt & Gg & Es8).
        apply (Guard i gg gt Gg Es8). apply (complete_gd p N T wo W Ad tau c gg gt Gg). apply All; [exact (proj1 Gg)|lia].
      - (* or it is past the hole, and one of its evaluations has no part *)
        exfalso.
        destruct (barrier p N T wo W Ad tau c eh (sr s2 c) i (ei e1) Ieh Nc
                    (RunIns (eslot eh) ltac:(lia) ltac:(lia) (NoAc _ Bh)) Leh Gi Ae1)
          as (h & f & h0 & L1 & L2 & L3 & If & Ti & None_).
        destruct (Taken h f ltac:(lia) ltac:(lia) If Ti) as (gt & Tk).
        destruct (Owner h f gt ltac:(lia) Tk) as (ge & Ige & Kge & Sge & Lq & Up).
        apply (None_ ge gt Ige); auto. apply Up; [exact L1|]. apply NoAc. intros e He Le9. apply Bh; [exact He|lia]. }
    (* slot j is before the guard() the run stops at *)
    destruct (push_parts p c tn cnt9 rel9 false nu j e1 Oj) as (Se1 & Ie1 & Xx1 & Pp1).
    change (wrun p c tn cnt9 rel9 false nu j) with (walk p c tn cnt9 rel9 false nu j) in Ie1, Xx1, Pp1.
    assert (Lj : j < sp s2 c).
    { destruct (le_lt_dec (sp s2 c) j) as [G|]; [|assumption]. exfalso.
      destruct Stop as [SN|Ig]; [lia|]. set (g := sp s2 c) in *.
      destruct (WP g (le_n _)) as (Rgp & Up & _).
      destruct (SameI g (sr s2 c) (rg_ (walk p c tn cnt9 rel9 false nu g))) as [E1 E2].
      { intros h Lh. symmetry. rewrite Rgp. apply WR; [lia|exact Lh]. }
      destruct (Nat.eq_dec g j) as [Eq|Ne].
      - rewrite <- Eq in Ie1. destruct (isw_fn _ _ _ _ Ig) as [Q|Q]; rewrite E1, Q in Ie1; rewrite Ie1 in Ae1; discriminate.
      - destruct (Gd g ltac:(lia) (le_n _) Ig) as [G2 _]. lia. }
    destruct (WP j ltac:(lia)) as (Rgj & Uj & _).
    destruct (SameI j (sr s2 c) (rg_ (walk p c tn cnt9 rel9 false nu j))) as [Ej1 Ej2].
    { intros h Lh. symmetry. rewrite Rgj. apply WR; [lia|exact Lh]. }
    assert (Irun : ei e1 = ins p c j (sr s2 c)) by (rewrite Ie1; exact Ej1).
    assert (Xrun : executes (ins p c j (sr s2 c)) (sr s2 c) = true).
    { rewrite <- Ej2, Ej1, <- Irun. exact Xx1. }
    (* if the run has added no evaluation of the execution's since the replay, t is not after slot j *)
    assert (AtT : (forall e, In e (fin p N T c) -> k0 <= eslot e < j -> False) -> aslot t <= j).
    { intros NoE.
      destruct (State j ltac:(lia) ltac:(intros e He B; destruct (NoE e He B))) as (Brg & Bus & Rgs).
      destruct (le_lt_dec (aslot t) j) as [|G]; [assumption|]. exfalso.
      destruct (SameI j (sr s2 c) (rg_ (St p c T j)) Rgs) as [E1 E2].
      destruct (walk_push p c T [] [] true nuact j) as (ej & Eg & Es8 & Ei8).
      { change (wrun p c T [] [] true nuact j) with (St p c T j). rewrite E2. exact Xrun. }
      { change (wrun p c T [] [] true nuact j) with (St p c T j). rewrite E1, <- Irun. intros Q. rewrite Q in Ae1. discriminate. }
      destruct (push_parts p c T [] [] true nuact j ej Eg) as (_ & _ & _ & Pe).
      change (wrun p c T [] [] true nuact (S j)) with (St p c T (S j)) in Eg.
      change (wrun p c T [] [] true nuact j) with (St p c T j) in Eg, Ei8, Pe. rewrite E1, <- Irun in Ei8, Pe.
      assert (Iej : In ej (fin p N T c)).
      { apply (in_fin p N T c (S j)); [pose proof (Le2 c); lia|]. rewrite Eg. left. reflexivity. }
      assert (Nej : ej <> ea) by (intros ->; lia).
      assert (Nu9 : ~ In n (used_ (St p c T j))).
      { intros I. rewrite used_parts in I by exact Lk. apply in_flat_map in I. destruct I as (a & Ia & Pa).
        assert (a = ea).
        { apply (one p N T R c a ea n); auto. apply (in_fin p N T c j); [pose proof (Le2 c); lia|exact Ia]. }
        subst a. pose proof (outs_slot p c T j ea Ia). lia. }
      assert (Upre : used_ (walk p c tn cnt9 rel9 false nu j) = below n (used_ (St p c T j))).
      { rewrite Uj, (Bus j (le_n _)). unfold below. clear - Ln_. induction (used_ (St p c T j)) as [|a l IH]; [reflexivity|].
        cbn [filter]. destruct (Nat.ltb_spec a tau); cbn [filter]; rewrite ?IH; destruct (Nat.ltb_spec a n); try reflexivity; lia. }
      assert (Take : forall s9, samesig (psig y) s9 = true -> take tn c s9 (below n (used_ (St p c T j))) = None ->
                     take T c s9 (used_ (St p c T j)) = Some n).
      { intros s9 Sg H. destruct (taken c T s9 (used_ (St p c T j)) n y Hy Cy Sg H) as [Q|Q]; [contradiction|exact Q]. }
      assert (InEj : forall z, In z (parts_of ej) -> In z (parts_of ea) -> False).
      { intros z A B. apply Nej. exact (one p N T R c ej ea z Iej Ie A B). }
      rewrite Upre in Pp1.
      assert (Regs : forall h, h < j -> rg_ (walk p c tn cnt9 rel9 false nu j) h = rg_ (St p c T j) h).
      { intros h Lh. rewrite Rgj, (WR j ltac:(lia) h Lh). apply Rgs. exact Lh. }
      destruct (W c j (rg_ (walk p c tn cnt9 rel9 false nu j)) (rg_ (St p c T j)) Regs) as [_ Iev].
      rewrite <- Ie1 in Iev, Pp1.
      unfold lacks, psig, lacks_kcv, sameops in Lke. cbn [fst snd] in Lke.
      destruct (ei e1) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I1; try discriminate Ae1.
      - (* a load *)
        destruct (pkd y) as [ys| | | |] eqn:Ky9; try discriminate Lke. apply andb_prop in Lke. destruct Lke as [Lke Lo]. apply andb_true_iff in Lke. destruct Lke as [L1 L2].
        destruct Pp1 as [P1 _]. destruct Pe as [Pe _]. rewrite P1 in L1.
        destruct (take tn c (KLd (dd xs), opT md) (below n (used_ (St p c T j)))) eqn:T9; [discriminate L1|].
        rewrite (Take (KLd (dd xs), opT md)) in Pe; [|apply samesig_part; rewrite Ky9; [cbn [same_kcv]; cbn [tyof icells] in L2; apply lst_eqb_eq in L2; rewrite <- L2; apply lst_refl|exact Lo]|exact T9].
        apply (InEj n); [apply lp_in; exact Pe|exact Pn].
      - (* a store *)
        destruct (pkd y) as [|ys vs| | |] eqn:Ky9; try discriminate Lke.
        apply andb_prop in Lke. destruct Lke as [Lke Lo].
        repeat (apply andb_true_iff in Lke; destruct Lke as [Lke ?]). rename H into Lv, H0 into Lc9.
        destruct Pp1 as (_ & Pv & P1). destruct Pe as (_ & Pv2 & Pe). rewrite P1 in Lke.
        destruct (take tn c (KSt (dd xs) (evs e1), opT md) (below n (used_ (St p c T j)))) eqn:T9; [discriminate Lke|].
        assert (Eq9 : evs ej = evs e1) by (rewrite Pv, Pv2; cbn [ieval] in Iev; injection Iev as _ Iev; rewrite Iev; reflexivity).
        rewrite Eq9 in Pe.
        rewrite (Take (KSt (dd xs) (evs e1), opT md)) in Pe;
          [|apply samesig_part; rewrite Ky9; [cbn [same_kcv]; cbn [tyof icells] in Lc9; apply lst_eqb_eq in Lc9, Lv; rewrite <- Lc9, <- Lv, !lst_refl; reflexivity|exact Lo]|exact T9].
        apply (InEj n); [apply sp_in; exact Pe|exact Pn].
      - (* a joint access *) destruct Pp1 as [Pp1 _]. destruct Pe as [Pe _].
        destruct (pkd y) as [| |ys wl|ys vs l ok|] eqn:Ky9; try discriminate Lke.
        + apply andb_prop in Lke. destruct Lke as [Lke Lo]. apply andb_prop in Lo. destruct Lo as [Lo _].
          apply andb_true_iff in Lke. destruct Lke as [L1 L2]. rewrite Pp1 in L1.
          destruct (take tn c (KCl (dd xs) true, opT md) (below n (used_ (St p c T j)))) eqn:T9; [discriminate L1|].
          rewrite (Take (KCl (dd xs) true, opT md)) in Pe; [|apply samesig_part; rewrite Ky9; [cbn [same_kcv]; cbn [tyof icells] in L2; apply lst_eqb_eq in L2; rewrite <- L2; apply lst_refl|exact Lo]|exact T9].
          apply (InEj n); [apply lp_in; exact Pe|exact Pn].
        + repeat (apply andb_true_iff in Lke; destruct Lke as [Lke ?]).
          rewrite Pp1 in Lke. destruct (take tn c (KCl (dd xs) true, opT md) (below n (used_ (St p c T j)))) as [l9|] eqn:T9; [|discriminate Lke].
          apply Nat.eqb_eq in Lke. subst l9. unfold tn in T9. rewrite take_cut in T9. unfold cut in T9.
          destruct (take T c (KCl (dd xs) true, opT md) (used_ (St p c T j))) as [l8|] eqn:T8; [|discriminate].
          destruct (l8 <? n); [|discriminate]. injection T9 as ->.
          assert (Elea : elp ea = Some l).
          { destruct w.
            - destruct Ky as [(vs0 & K0y & _)|(vs0 & l0 & K0y & El0 & _)]; [discriminate K0y|]. injection K0y as _ _ <- _. exact El0.
            - destruct Ky as (_ & [K0y|(wl0 & K0y)]); discriminate K0y. }
          apply (InEj l); [apply lp_in; exact Pe|apply lp_in; exact Elea]. }
    (* slot j is after the replay *)
    assert (Kj : k0 <= j).
    { destruct (le_lt_dec k0 j) as [|G]; [assumption|]. exfalso. apply NotRep.
      assert (aslot t <= j) by (apply AtT; intros e He B; lia). lia. }
    exists j. split; [exact Kj|]. split; [exact Lj|]. split; [exact Xrun|]. rewrite <- Irun.
    split; [exact Ae1|]. split; [exact Xe1|]. split.
    + intros Ew. rewrite Ew in Ky. destruct Ky as [(vs & K0y & _)|(vs & l & K0y & _)]; apply lacks_kcv_of in Lke; cbn [fst psig] in Lke; rewrite K0y in Lke;
        unfold lacks_kcv in Lke; destruct (ei e1) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I1; try discriminate Lke; try reflexivity.
      (* a joint access that stores: the run's outcome is the walk's *)
      repeat (apply andb_true_iff in Lke; destruct Lke as [Lke ?]).
      match goal with H : Bool.eqb (eok e1) true = true |- _ => apply eqb_prop in H; rename H into Ok1 end.
      destruct (WP (S j) ltac:(lia)) as (_ & _ & Os). destruct (WP j ltac:(lia)) as (_ & _ & Oj0).
      rewrite Os in Oj. rewrite Oj0 in Oj.
      destruct (walk_shape p c t0 cnt rel false nu j) as [Q|(e2 & Q & _)];
        change (wrun p c t0 cnt rel false nu) with (walk p c t0 cnt rel false nu) in Q;
        rewrite Q in Oj; [apply (f_equal (@length _)) in Oj; cbn in Oj; lia|].
      cbn [map] in Oj. injection Oj as E12.
      assert (Ij : ins p c j (rg_ (walk p c t0 cnt rel false nu j)) = ICas md xs g en_ nw).
      { destruct (SameI j (sr s2 c) (rg_ (walk p c t0 cnt rel false nu j))) as [F1 _].
        - intros h Lh. symmetry. apply WR; [lia|exact Lh].
        - rewrite F1, <- Irun. reflexivity. }
      assert (Gj : g (rg_ (walk p c t0 cnt rel false nu j)) = true).
      { destruct (SameI j (sr s2 c) (rg_ (walk p c t0 cnt rel false nu j))) as [F1 F2].
        - intros h Lh. symmetry. apply WR; [lia|exact Lh].
        - rewrite F1, <- Irun in F2. unfold executes, icond in F2. cbn in F2. rewrite F2.
          rewrite <- Irun in Xrun. unfold executes, icond in Xrun. cbn in Xrun. exact Xrun. }
      pose proof (takes_eok p c rs ro t0 cnt rel j e2 md xs g en_ nw (proj1 (Slot j Lj)) Ij Gj Q) as Te.
      assert (Ro : ro j = true).
      { rewrite <- Te, <- Ok1, <- E12. reflexivity. }
      destruct (At j Lj) as (A & _). rewrite <- (A ltac:(rewrite <- Irun; reflexivity) Xrun). exact Ro.
    + (* not immediately between two guard() *)
      intros Nb ext2 g9 S3 [(i & Li & Gi & Nbw) _].
      destruct (steps_mono p s2 ext2 g9 S3 c) as [_ Keep2].
      assert (Ins9 : forall h, h <= j -> ins p c h (sr g9 c) = ins p c h (sr s2 c) /\
                     executes (ins p c h (sr g9 c)) (sr g9 c) = executes (ins p c h (sr s2 c)) (sr s2 c)).
      { intros h Lh. apply SameI. intros m Lm9. symmetry. apply Keep2. lia. }
      rewrite (proj1 (isw_ext p c (sr g9 c) (sr s2 c) i (fun h Lh => proj1 (Ins9 h ltac:(lia))))) in Gi.
      destruct (Gd i Li ltac:(lia) Gi) as [Ik Cpi].
      assert (NoE : forall m, i < m -> m < j -> forall e, In e (fin p N T c) -> eslot e = m -> False).
      { intros m. induction m as [m IHm] using lt_wf_ind. intros Lim Lmj e He Em.
        assert (NoL : forall e9, In e9 (fin p N T c) -> k0 <= eslot e9 < m -> False).
        { intros e9 He9 B. exact (IHm (eslot e9) ltac:(lia) ltac:(lia) ltac:(lia) e9 He9 eq_refl). }
        destruct (State m ltac:(lia) ltac:(intros e9 He9 B; destruct (NoL e9 He9 B))) as (_ & _ & Rgs).
        destruct (ev_ins p N T W c e He) as (Ex9 & Xx9 & _).
        destruct (ev_pushed p c T N e He) as (Lm9 & Pu9 & _ & Eie). rewrite Em in Pu9, Eie.
        destruct (SameI m (rg_ (St p c T m)) (sr s2 c) ltac:(intros h Lh; symmetry; apply Rgs; exact Lh)) as [E1 E2].
        apply (Nbw m); [lia|]. destruct (Ins9 m ltac:(lia)) as [F1 F2]. unfold evaluated. split.
        - rewrite F2, E2. unfold pushes in Pu9. apply andb_true_iff in Pu9. exact (proj1 Pu9).
        - rewrite F1, E1. unfold pushes in Pu9. apply andb_true_iff in Pu9. destruct Pu9 as [_ Pu9].
          intros Q. rewrite Q in Pu9. discriminate. }
      assert (At_ : aslot t = j).
      { assert (A : aslot t <= j).
        { apply AtT. intros e He B. exact (NoE (eslot e) ltac:(lia) ltac:(lia) e He eq_refl). }
        destruct (Nat.eq_dec (aslot t) j) as [|Ne]; [assumption|]. exfalso.
        destruct (le_lt_dec k0 (aslot t)) as [G|G]; [|exact (NotRep G)].
        exact (NoE (aslot t) ltac:(lia) ltac:(lia) ea Ie (eq_sym Sl)). }
      apply Nb. rewrite At_. intros e He Le9. apply Cpi; [exact He|].
      destruct (le_lt_dec (eslot e) i) as [|G]; [assumption|]. exfalso. exact (NoE (eslot e) G Le9 e He eq_refl).
Qed.
End Thm.
