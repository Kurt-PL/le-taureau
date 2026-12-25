(* For H_run: what a load above the point where its context stopped reads in a run.

   l = the replay, then guard-free steps.  The load is the access m of the execution.  Look at the last
   write to its cell in l.  Where that write is in the guard-free steps, or no guard() orders it before
   the load, and it is another context's, the two are a race.  Where guards do order it before the
   load, it is the write m observed. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended RunsRace.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.

(* the event e writes x *)
Definition wev (x : cell) (e : sev) : bool :=
  match sacc e with Some (xs, true) => memn x xs | _ => false end.
Lemma last_split : forall (f : sev -> bool) l, (forall e, In e l -> f e = false) \/
  exists l1 e l2, l = l1 ++ e :: l2 /\ f e = true /\ forall e', In e' l2 -> f e' = false.
Proof.
  intros f l. induction l as [|a l IH] using rev_ind; [left; intros e []|].
  destruct (f a) eqn:F.
  - right. exists l, a, []. split; [reflexivity|]. split; [exact F|]. intros e' [].
  - destruct IH as [H|(l1 & e & l2 & -> & Fe & H)].
    + left. intros e I. apply in_app_iff in I. destruct I as [I|[<-|[]]]; auto.
    + right. exists l1, e, (l2 ++ [a]). split; [rewrite <- app_assoc; reflexivity|]. split; [exact Fe|].
      intros e' I. apply in_app_iff in I. destruct I as [I|[<-|[]]]; auto.
Qed.
(* a step that does not write x leaves it *)
Lemma steps_keep : forall p s ext s' x, steps p s ext s' -> (forall e, In e ext -> wev x e = false) -> sm s' x = sm s x.
Proof.
  intros p s ext s' x H. induction H as [s|s ext s1 e s2 H IH S_]; intros No; [reflexivity|].
  rewrite <- IH by (intros e' I; apply No; apply in_or_app; auto).
  assert (Ne : wev x e = false) by (apply No; apply in_or_app; right; left; reflexivity).
  assert (Mu : forall m ys vs, memn x ys = false -> mupd m ys vs x = m x).
  { intros m ys vs Q. unfold mupd. unfold memn in Q. rewrite Q. reflexivity. }
  destruct S_; cbn [sm]; try reflexivity; unfold wev in Ne; cbn [sacc] in Ne.
  - apply Mu. exact Ne.
  - destruct ok eqn:O; [|reflexivity]. apply Mu. exact Ne.
Qed.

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
Variables (L : list node) (sl : list sev) (s : sst).
Hypotheses (K : nodes_ok p N T tau L) (Rs : reach p sl s)
           (Ist : is_state p N T (M T (accof L)) (fun c => nxtn c L) s)
           (F2 : Forall2 (matches p N T) L (filter shown sl)).
Hypothesis MemA : forall a, In (NA a) L <-> inP p N T tau a.
Hypothesis HcfL : forall u v tu tv, cf p N T wo u v tu tv -> In u (accof L) -> In v (accof L) -> before (accof L) u v.

(* ---------- the storage the replay leaves ---------- *)
Lemma sub_L : forall b, In b (accof L) -> In b A.
Proof. intros b I. apply accof_in, MemA in I. exact (proj1 I). Qed.
Lemma nd_L : NoDup (accof L).
Proof. apply accof_nodup. exact (no_nd _ _ _ _ _ K). Qed.
(* programme order among the listed accesses is kept *)
Lemma po_L : forall a b, In a (accof L) -> In b (accof L) -> actx a = actx b -> aslot a < aslot b -> before (accof L) a b.
Proof.
  intros a b Ia Ib Ec Ls. pose proof Ib as Ib0. apply in_split in Ib0. destruct Ib0 as (h & t & E).
  destruct (accof_split L h b t E) as (hn & tn & En & Ha).
  assert (In (NA a) hn).
  { apply accof_in in Ia. rewrite En in Ia. apply in_app_iff in Ia. destruct Ia as [Ia|[Ia|Ia]]; auto.
    - injection Ia as ->. lia.
    - exfalso. apply in_split in Ia. destruct Ia as (t1 & t2 & Et).
      (* a after b in the list, below it in slot *)
      assert (E2 : L = (hn ++ NA b :: t1) ++ NA a :: t2) by (rewrite En, Et, <- app_assoc; reflexivity).
      assert (In (NA b) (hn ++ NA b :: t1)) by (apply in_or_app; right; left; reflexivity).
      destruct (nth_error L (length hn)) as [n1|] eqn:H1; [|rewrite En in H1; rewrite nth_error_app2, Nat.sub_diag in H1 by lia; discriminate].
      assert (n1 = NA b) by (rewrite En, nth_error_app2, Nat.sub_diag in H1 by lia; injection H1; auto). subst n1.
      assert (H2 : nth_error L (length (hn ++ NA b :: t1)) = Some (NA a)).
      { rewrite E2 at 1. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
      pose proof (order_slots p N T W tau L _ _ _ _ K H1 H2 ltac:(rewrite length_app; cbn [length]; lia) (eq_sym Ec)) as Q.
      cbn [nk] in Q. lia. }
  assert (Ih : In a h) by (rewrite <- Ha; apply accof_in; exact H).
  apply in_split in Ih. destruct Ih as (h1 & h2 & ->). exists h1, h2, t. rewrite E, <- app_assoc. reflexivity.
Qed.
Lemma values_L : forall h a t x, accof L = h ++ a :: t -> reads a x -> M T h x = osym T (areads a) x.
Proof.
  intros h a t x E Rx. destruct (accof_split L h a t E) as (hn & tn & En & Ha).
  (* the list is the one a replay was given: its loads read what they read in the execution *)
  apply (prefix_values p N T wo W Ad (accof L) nd_L sub_L) with (t := t) (a := a); auto.
  - intros b y s0 cc Ib Ry Oq Icc Jc. apply accof_in. apply MemA. apply accof_in, MemA in Ib.
    exact (writer_inP p N T wo W Ad tau Mb b y s0 cc Ib Ry Oq Icc Jc).
  - exact po_L.
Qed.
(* where u is the last of the list to write x really, the storage holds what u wrote *)
Lemma last_value : forall h u t x su, accof L = h ++ u :: t -> In (x, su) (awrites u) -> real T su = true ->
  (forall b sb, In b t -> In (x, sb) (awrites b) -> real T sb = false) -> M T (accof L) x = wval T su x.
Proof.
  intros h u t x su E Ju Re No.
  assert (G : forall t1 t2, t = t1 ++ t2 -> M T (h ++ u :: t1) x = wval T su x).
  { induction t1 as [|b t1 IH] using rev_ind; intros t2 Et.
    - rewrite M_snoc. unfold updm.
      assert (Iu : In u A) by (apply sub_L; rewrite E; apply in_or_app; right; left; reflexivity).
      destruct (find (fun w => fst w =? x) (awrites u)) as [(y, s0)|] eqn:Fd.
      + apply find_some in Fd. destruct Fd as [I0 E0]. cbn [fst] in E0. apply Nat.eqb_eq in E0. subst y. cbn [snd].
        rewrite (wf_one _ _ Wfa u x su s0 Iu Ju I0). reflexivity.
      + pose proof (find_none _ _ Fd _ Ju) as Q. cbn [fst] in Q. rewrite Nat.eqb_refl in Q. discriminate.
    - assert (Et2 : t = t1 ++ b :: t2) by (rewrite Et, <- app_assoc; reflexivity).
      specialize (IH _ Et2). replace (h ++ u :: t1 ++ [b]) with ((h ++ u :: t1) ++ [b]) by (rewrite <- app_assoc; reflexivity).
      assert (Ib : In b t) by (rewrite Et2; apply in_or_app; right; left; reflexivity).
      assert (Ab : In b A) by (apply sub_L; rewrite E; apply in_or_app; right; right; exact Ib).
      rewrite M_snoc. unfold updm. destruct (find (fun w => fst w =? x) (awrites b)) as [(y, sb)|] eqn:Fd; [|exact IH].
      apply find_some in Fd. destruct Fd as [I0 E0]. cbn [fst] in E0. apply Nat.eqb_eq in E0. subst y. cbn [snd].
      (* a store back writes what is there *)
      destruct (write_facts p N T wo W Ad b x sb Ab I0) as [_ [Q|(vs & l & _ & Ra & Rx & Vw)]].
      { rewrite (No b sb Ib I0) in Q. discriminate. }
      rewrite Vw, <- Ra, <- IH. symmetry.
      apply (values_L (h ++ u :: t1) b t2 x); [|exact Rx]. rewrite E, Et2, <- app_assoc. reflexivity. }
  rewrite E. exact (G t [] (eq_sym (app_nil_r _))).
Qed.

(* ---------- the lemma ---------- *)
(* m: a load of the execution above its context's hole; its observed write, where it is its own
   context's, is in the list *)
Variables (m : acc) (x : cell).
Hypotheses (Im : In m A) (Lm : aid m < tau) (Nm : ~ In (NA m) L) (Rm : reads m x).
Hypothesis Own : forall s0 d, orig T (obsat (areads m) x) x = Some s0 -> In d A -> In (x, s0) (awrites d) ->
  actx d = actx m -> In (NA d) L.

(* the writer of what m observed is in the list *)
Lemma obs_listed : forall s0 d, orig T (obsat (areads m) x) x = Some s0 -> In d A -> In (x, s0) (awrites d) -> In (NA d) L.
Proof.
  intros s0 d Oq Id Jd. destruct (Nat.eq_dec (actx d) (actx m)) as [Ec|Ec]; [exact (Own s0 d Oq Id Jd Ec)|].
  apply MemA. assert (Ix : In x (tcells A)) by exact (wf_rc _ _ Wfa m x Im Rm).
  destruct (orig_spec p N T wo W Ad x Ix m Im Rm) as [_ Sp].
  destruct (obsat (areads m) x) as [w|] eqn:Ob; [|discriminate]. destruct Sp as [Iw [_ Sh]]. rewrite Oq in Sh.
  destruct Sh as (Is & Res & _).
  pose proof (orig_le p N T wo W Ad x Ix _ w s0 Iw Oq) as Le. pose proof (reads_obs p N T wo Ad m x w Im Ob) as Lo.
  pose proof (aid_le_write p N T wo W Ad d x s0 Id Jd) as Ld.
  split; [exact Id|]. split; [lia|]. intros h Ih Lh.
  destruct (completeb p N T tau (actx d) h) eqn:Al; [apply (completeb_spec p N T tau); exact Al|]. exfalso.
  assert (Ncm : ~ complete_at p N T tau (actx d) h) by (intros H; apply (completeb_spec p N T tau) in H; congruence).
  assert (Nbd : ~ between p N T d).
  { apply (above_not_between p N T wo W Ad tau d Id ltac:(lia)). intros H. exact (Ncm (H h Ih Lh)). }
  assert (C : cf p N T wo d m s0 (aid m)).
  { split; auto. split; auto. split; [exact Ec|]. exists x, (wplace T wo x s0), (S (wplace T wo x s0)), true, false.
    split; [apply it_w; auto|]. split; [|auto]. pose proof (it_r T wo m x Rm) as H. unfold rplace in H.
    rewrite Ob, Oq in H. exact H. }
  pose proof (Mb d m s0 (aid m) C ltac:(lia) Lm ltac:(tauto)) as H.
  exact (Ncm (hb_comp p N T wo W Ad tau d m h H ltac:(lia) Ih ltac:(lia))).
Qed.

(* a write of the replay that guards order before m is what m observed, unless something of the list
   writes x after it *)
Theorem read_listed : forall h u t su, accof L = h ++ u :: t -> In (x, su) (awrites u) -> real T su = true ->
  (forall b sb, In b t -> In (x, sb) (awrites b) -> real T sb = false) ->
  (actx u <> actx m /\ hb_ p N T u m) \/ (actx u = actx m /\ aslot u < aslot m) ->
  M T (accof L) x = osym T (areads m) x.
Proof.
  intros h u t su E Ju Re No Ord_.
  pose proof obs_listed as Listed.
  assert (Ix : In x (tcells A)) by exact (wf_rc _ _ Wfa m x Im Rm).
  assert (Iu : In u A) by (apply sub_L; rewrite E; apply in_or_app; right; left; reflexivity).
  destruct (orig_spec p N T wo W Ad x Ix m Im Rm) as [V Sp]. rewrite (last_value h u t x su E Ju Re No), <- V.
  assert (Rmi : item T wo m x (rplace T wo x (obsat (areads m) x)) (aid m) false) by (apply it_r; exact Rm).
  pose proof (it_w T wo u x su Ju Re) as Wu.
  assert (Lt : wplace T wo x su < rplace T wo x (obsat (areads m) x)).
  { destruct (le_lt_dec (rplace T wo x (obsat (areads m) x)) (wplace T wo x su)) as [Q|]; auto. exfalso.
    assert (Od : exists k, rplace T wo x (obsat (areads m) x) = 2 * k + 1).
    { unfold rplace, wplace. destruct (orig T _ x) as [s9|]; [|exists 0; reflexivity].
      exists (S (index s9 (filter (real T) (wo x)))). lia. }
    destruct Od as (k & Ek).
    assert (Ev : exists j, wplace T wo x su = 2 * j + 2) by (unfold wplace; eauto). destruct Ev as (j & Ej).
    destruct Ord_ as [[Nc Hb_]|[Ec Ls]].
    - apply (cf_not_hb p N T wo W CF Ad m u (aid m) su); [|exact Hb_].
      split; auto. split; auto. split; [congruence|]. exists x, (rplace T wo x (obsat (areads m) x)), (wplace T wo x su), false, true.
      split; auto. split; auto. split; [lia|reflexivity].
    - assert (Num : m <> u) by (intros ->; lia).
      pose proof (cell_po p N T wo W Ad x u m _ _ _ _ _ _ Iu Im (eq_sym Ec) Num Rmi Wu ltac:(lia) eq_refl). lia. }
  unfold rplace in Lt. destruct (orig T (obsat (areads m) x) x) as [s0|] eqn:Oq; cbn [val_of].
  2:{ unfold wplace in Lt. lia. }
  destruct (obsat (areads m) x) as [w|] eqn:Ob; [|discriminate]. destruct Sp as [Iw [_ Sh]]. rewrite Oq in Sh.
  destruct Sh as (Is & Res & _).
  destruct (proj1 (O_in p N T wo Ad x Ix s0) Is) as (d & Id & Jd).
  assert (Isu : In su (wo x)) by (apply (O_in p N T wo Ad x Ix); eauto).
  destruct (Nat.eq_dec (wplace T wo x su) (wplace T wo x s0)) as [Q|Q].
  { assert (su = s0).
    { unfold wplace in Q. apply (index_inj (filter (real T) (wo x))); [apply filter_In; auto|apply filter_In; auto|lia]. }
    subst s0. reflexivity. }
  exfalso.
  (* what m observed stands after u's write: it is listed, so after u in the list *)
  assert (Ld : In (NA d) L). { apply (Listed s0 d); auto. }
  assert (Ldl : In d (accof L)) by (apply accof_in; exact Ld).
  assert (Lul : In u (accof L)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (Nud : u <> d).
  { intros ->. apply Q. rewrite (wf_one _ _ Wfa d x su s0 Id Ju Jd). reflexivity. }
  assert (B : before (accof L) u d).
  { destruct (Nat.eq_dec (actx u) (actx d)) as [Ec|Ec].
    - apply po_L; auto.
      apply (cell_po p N T wo W Ad x d u _ _ _ _ _ _ Id Iu Ec Nud Wu (it_w T wo d x s0 Jd Res)); [lia|reflexivity].
    - apply (HcfL u d su s0); auto. split; auto. split; auto. split; auto.
      exists x, (wplace T wo x su), (wplace T wo x s0), true, true.
      split; auto. split; [apply it_w; auto|]. split; [lia|reflexivity]. }
  assert (Idt : In d t).
  { destruct B as (l1 & l2 & l3 & Eb). rewrite E in Eb. pose proof nd_L as Nd9. rewrite E in Nd9.
    clear - Eb Nd9. revert l1 Eb Nd9. induction h as [|y h IH]; intros l1 Eb Nd9.
    - cbn [app] in Eb, Nd9. apply NoDup_cons_iff in Nd9. destruct Nd9 as [Ni _].
      destruct l1 as [|z l1]; cbn in Eb.
      + assert (E2 : t = l2 ++ d :: l3) by congruence. rewrite E2. apply in_or_app. right. left. reflexivity.
      + assert (E2 : t = l1 ++ u :: l2 ++ d :: l3) by congruence.
        exfalso. apply Ni. rewrite E2. apply in_or_app. right. left. reflexivity.
    - cbn [app] in Eb, Nd9. apply NoDup_cons_iff in Nd9. destruct Nd9 as [Ni Nd9]. destruct l1 as [|z l1]; cbn in Eb.
      + assert (E1 : y = u) by congruence. exfalso. apply Ni. rewrite E1. apply in_or_app. right. left. reflexivity.
      + assert (E2 : h ++ u :: t = l1 ++ u :: l2 ++ d :: l3) by congruence. exact (IH l1 E2 Nd9). }
  rewrite (No d s0 Idt Jd) in Res. discriminate.
Qed.

(* ---------- the three origins, as one ---------- *)
(* After the replay and guard-free steps in which m's context has not written x, it performs a load
   of x that is followed by no guard(): it reads what m observed, or a completion has a race.  The
   last write to x is from the guard-free steps (a race at once), from the list and not ordered
   before by guards (a race), or ordered before (the write m observed). *)
Theorem read_or_race : forall ext s1 e s2 xs f,
  steps p s ext s1 -> (forall e0, In e0 ext -> sg e0 = false) ->
  (forall e0, In e0 ext -> sx e0 = actx m -> wev x e0 = false) ->
  sstep p s1 e s2 -> sx e = actx m -> sg e = false -> sacc e = Some (xs, f) -> In x xs ->
  (forall c, sp s2 c <= N) ->
  (forall ext2 g, steps p s2 ext2 g -> ~ between_walls p (sx e) (sr g (sx e)) (sk e)) ->
  sm s1 x = osym T (areads m) x \/ exists l g, complete_run p N init l g /\ race p l g.
Proof.
  intros ext s1 e s2 xs f Sx NoG Own_ S9 Xe Ge Ae Ix_ Le Nb.
  pose proof obs_listed as Listed.
  assert (Ix : In x (tcells A)) by exact (wf_rc _ _ Wfa m x Im Rm).
  destruct (complete_all p N s2 Le) as (fin_ & g & Sf & Done).
  set (l := (sl ++ ext) ++ [e] ++ fin_).
  assert (Cr : complete_run p N init l g).
  { split; [|exact Done]. unfold l. rewrite app_assoc. apply (reach_steps p _ s2); [|exact Sf].
    exact (sriS p init _ _ _ _ (reach_steps p _ _ _ _ Rs Sx) S9). }
  set (j := length (sl ++ ext)).
  assert (Hj : nth_error l j = Some e).
  { unfold l, j. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  (* a write event of another context that no guard() orders before e gives the race *)
  assert (Race : forall i ei_, i < j -> nth_error l i = Some ei_ -> wev x ei_ = true -> sx ei_ <> actx m ->
            ~ gsync l i j (sx ei_) (actx m) -> exists l0 g0, complete_run p N init l0 g0 /\ race p l0 g0).
  { intros i ei_ Li Hi Wi Nc Ng. exists l, g. split; [exact Cr|].
    unfold wev in Wi. destruct (sacc ei_) as [(ys, [|])|] eqn:Ai; try discriminate.
    apply memn_in in Wi.
    assert (N1 : i <> j) by lia.
    assert (N2 : sx ei_ <> sx e) by (intros Q; apply Nc; rewrite Q; exact Xe).
    assert (N3 : ~ (between_walls p (sx ei_) (sr g (sx ei_)) (sk ei_) /\ between_walls p (sx e) (sr g (sx e)) (sk e)))
      by (intros [_ B]; exact (Nb fin_ g Sf B)).
    assert (N4 : i < j -> ~ gsync l i j (sx ei_) (sx e)) by (intros _; rewrite Xe; exact Ng).
    assert (N5 : j < i -> ~ gsync l j i (sx e) (sx ei_)) by (intros Q; exfalso; lia).
    exact (race_of p l g i j ei_ e x ys true xs f N1 Hi Hj N2 Ai Ae Wi Ix_ eq_refl N3 N4 N5). }
  destruct (last_split (wev x) (sl ++ ext)) as [None_|(l1 & ew & l2 & El & We & After)].
  - (* nothing has written x *)
    left. assert (Sm1 : sm s1 x = sm s x).
    { apply (steps_keep p s ext s1 x Sx). intros e0 I0. apply None_. apply in_or_app. auto. }
    rewrite Sm1. destruct Ist as (Smem & _ & _). rewrite Smem.
    (* so the list has no real write of x, and m observed none *)
    assert (NoW : forall b sb, In b (accof L) -> In (x, sb) (awrites b) -> real T sb = false).
    { intros b sb Ib Jb. destruct (real T sb) eqn:Re; auto. exfalso.
      assert (In (NA b) L) by (apply accof_in; exact Ib).
      destruct (in_split _ _ H) as (h9 & t9 & EL).
      assert (Ev : exists e9, In e9 (filter shown sl) /\ matches p N T (NA b) e9).
      { assert (G : forall K1 l9, Forall2 (matches p N T) K1 l9 -> In (NA b) K1 -> exists e9, In e9 l9 /\ matches p N T (NA b) e9).
        { intros K1 l9 F. induction F as [|x0 y0 X Y M9 F IH]; intros I9; [destruct I9|]. destruct I9 as [->|I9].
          - exists y0. split; [left; reflexivity|exact M9].
          - destruct (IH I9) as (e9 & Ie & Me). exists e9. split; [right; exact Ie|exact Me]. }
        apply (G L); auto. }
      destruct Ev as (e9 & Ie & (X9 & K9 & _ & A9)). apply filter_In in Ie. destruct Ie as [Ie _].
      pose proof (None_ e9 (in_or_app _ _ _ (or_introl Ie))) as W9. unfold wev in W9. rewrite A9 in W9.
      assert (Ab : In b A) by (apply sub_L; exact Ib).
      destruct (item_event p N T wo W Ad b x _ _ _ Ab (it_w T wo b x sb Jb Re)) as [Xb Fb].
      cbn [nc nk] in W9. rewrite (Fb eq_refl) in W9.
      assert (memn x (icells (ins p (actx b) (aslot b) (rf p N T (actx b)))) = true) by (apply memn_in; exact Xb).
      congruence. }
    assert (MI : M T (accof L) x = init x).
    { assert (G : forall h t, accof L = h ++ t -> M T h x = init x).
      { induction h as [|b h IH] using rev_ind; intros t E; [reflexivity|].
        assert (E' : accof L = h ++ b :: t) by (rewrite E, <- app_assoc; reflexivity).
        rewrite M_snoc. unfold updm. destruct (find (fun w => fst w =? x) (awrites b)) as [(y, sb)|] eqn:Fd; [|exact (IH _ E')].
        apply find_some in Fd. destruct Fd as [I0 E0]. cbn [fst] in E0. apply Nat.eqb_eq in E0. subst y. cbn [snd].
        assert (Ib : In b (accof L)) by (rewrite E'; apply in_or_app; right; left; reflexivity).
        destruct (write_facts p N T wo W Ad b x sb (sub_L b Ib) I0) as [_ [Q|(vs & ll & _ & Ra & Rx & Vw)]].
        { rewrite (NoW b sb Ib I0) in Q. discriminate. }
        rewrite Vw, <- Ra, <- (values_L h b t x E' Rx). exact (IH _ E'). }
      exact (G (accof L) [] (eq_sym (app_nil_r _))). }
    rewrite MI. destruct (orig_spec p N T wo W Ad x Ix m Im Rm) as [V Sp]. rewrite <- V.
    destruct (orig T (obsat (areads m) x) x) as [s0|] eqn:Oq; [|reflexivity]. exfalso.
    destruct (obsat (areads m) x) as [w|] eqn:Ob; [|discriminate]. destruct Sp as [Iw [_ Sh]]. rewrite Oq in Sh.
    destruct Sh as (Is & Res & _). destruct (proj1 (O_in p N T wo Ad x Ix s0) Is) as (d & Id & Jd).
    assert (Ld : In (NA d) L) by exact (Listed s0 d eq_refl Id Jd).
    rewrite (NoW d s0 (proj2 (accof_in L d) Ld) Jd) in Res. discriminate.
  - destruct (le_lt_dec (length sl) (length l1)) as [Lg|Ls].
    + (* the last write is from the guard-free steps *)
      assert (Iew : In ew ext).
      { assert (H : nth_error (sl ++ ext) (length l1) = Some ew).
        { rewrite El, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
        rewrite nth_error_app2 in H by lia. exact (nth_error_In _ _ H). }
      assert (Nc : sx ew <> actx m) by (intros Q; rewrite (Own_ ew Iew Q) in We; discriminate).
      right. apply (Race (length l1) ew); auto.
      * unfold j. rewrite El, length_app. cbn [length]. lia.
      * unfold l. rewrite El, <- app_assoc, nth_error_app2, Nat.sub_diag by lia. reflexivity.
      * intros (i' & j' & f1 & f2 & A1 & A2 & A3 & H1 & H2 & G1 & G2 & C1 & C2).
        (* a guard() between them would be one of the guard-free steps, or e *)
        assert (Q : sg f1 = false); [|congruence].
        destruct (lt_dec i' j) as [Lj|Lj].
        -- unfold l in H1. rewrite nth_error_app1 in H1 by (unfold j in Lj; exact Lj).
           rewrite nth_error_app2 in H1 by lia. exact (NoG _ (nth_error_In _ _ H1)).
        -- assert (i' = j) by lia. subst i'. rewrite Hj in H1. injection H1 as <-. exact Ge.
    + (* the last write is of the list *)
      assert (Esl : exists l2a, sl = l1 ++ ew :: l2a /\ l2 = l2a ++ ext).
      { clear - El Ls. revert l1 El Ls. induction sl as [|a sl0 IH]; intros l1 El Ls; [cbn in Ls; lia|].
        destruct l1 as [|b l1]; cbn [app] in El.
        - exists sl0. assert (a = ew) by congruence. subst a. split; [reflexivity|congruence].
        - assert (a = b) by congruence. subst b. destruct (IH l1) as (l2a & E1 & E2); [congruence|cbn in Ls; lia|].
          exists l2a. split; [cbn; congruence|exact E2]. }
      destruct Esl as (l2a & Esl & E2).
      assert (Sm1 : sm s1 x = M T (accof L) x).
      { rewrite (steps_keep p s ext s1 x Sx) by (intros e0 I0; apply After; rewrite E2; apply in_or_app; auto).
        destruct Ist as (Smem & _ & _). apply Smem. }
      assert (Sh : shown ew = true).
      { unfold shown. unfold wev in We. destruct (sacc ew); [reflexivity|discriminate]. }
      assert (Hw : nth_error sl (length l1) = Some ew) by (rewrite Esl, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      destruct (pos_node p N T L sl (length l1) ew F2 Hw Sh) as (n & Hn & (Xn & Kn & Mn)).
      assert (Wx : exists u su, n = NA u /\ In u A /\ In (x, su) (awrites u) /\ real T su = true).
      { destruct n as [u|c0 k0].
        2:{ destruct Mn as [_ Q]. unfold wev in We. rewrite Q in We. discriminate. }
        assert (Iu : In u A) by (apply sub_L; apply accof_in; exact (nth_error_In _ _ Hn)).
        destruct Mn as [_ Q]. unfold wev in We. rewrite Q in We. cbn [nc nk] in We.
        destruct (wflag p N T (actx u) (aslot u)) eqn:Wf9; [|discriminate]. apply memn_in in We.
        destruct (acc_of p N T u Iu) as (ev0 & (Lc & Iev) & Ma). destruct (fields T _ _ _ Ma) as (Ac & _ & _ & Sa & _ & Wa_ & _).
        destruct (ev_ins p N T W (actx u) ev0 Iev) as (Ei & _ & _). rewrite <- Sa in Ei.
        unfold rf in We, Wf9. unfold rf in Ei. rewrite <- Ei in We. unfold wflag, rf in Wf9. rewrite <- Ei in Wf9.
        assert (Es : exists su, esp ev0 = Some su /\ real T su = true).
        { destruct (ei ev0) eqn:I9; try discriminate Wf9.
          - pose proof (outs_vals p N T W R Fin (actx u) ev0 Iev) as Vv. unfold ev_vals in Vv. rewrite <- Sa in Vv.
            unfold rf in Vv. rewrite <- Ei in Vv. cbv zeta in Vv. destruct Vv as (_ & su & qs & Es & Hs & Ks).
            exists su. split; auto. unfold real. rewrite Hs, Ks. reflexivity.
          - unfold eokat in Wf9. rewrite Sa in Wf9. change (outs (St p (actx u) T N)) with (fin p N T (actx u)) in Wf9.
            rewrite (find_slot p N T (actx u) ev0 Iev) in Wf9.
            destruct (final_ev p N T Fin (actx u) ev0 Iev) as [Cm _]. unfold complete in Cm. rewrite I9 in Cm.
            destruct (elp ev0) as [ll|] eqn:Ell; [|discriminate]. destruct (esp ev0) as [su|] eqn:Es.
            + exists su. split; auto. destruct (stored p N T W R Fin (actx u) ev0 su Iev) as (qs & l0 & Hs & Ks & _); [rewrite I9; reflexivity|exact Es|].
              unfold real. rewrite Hs, Ks. exact Wf9.
            + exfalso. cbn [isSome orb] in Cm. apply negb_true_iff in Cm.
              destruct (ev_pushed p (actx u) T N ev0 Iev) as (_ & _ & Eo & Ei2).
              destruct (step_shape p T (actx u) (eslot ev0) ev0 Eo) as (S_ & _ & _).
              rewrite I9 in Ei2. destruct (sh_cas _ _ _ _ _ _ _ S_ _ _ _ _ _ (eq_sym Ei2)) as (_ & _ & _ & H9).
              destruct (H9 ll Ell) as (_ & Sp9 & Ok9). rewrite Wf9 in Ok9. rewrite Es in Sp9.
              destruct (storeof ll 0 T) as [[q9 o9]|]; [discriminate|discriminate]. }
        destruct Es as (su & Es & Re). exists u, su. split; auto. split; auto. split; [|exact Re].
        rewrite Wa_, Es. apply in_map_iff. exists x. auto. }
      destruct Wx as (u & su & -> & Iu & Ju & Re). cbn [nc nk] in Xn, Kn.
      (* u is the last of the list to write x really *)
      destruct (nth_split_ L _ _ Hn) as [EL ELn].
      set (hL := firstn (pos sl (length l1)) L) in *. set (tL := skipn (S (pos sl (length l1))) L) in *.
      assert (Ea : accof L = accof hL ++ u :: accof tL) by (rewrite EL at 1; unfold accof; rewrite flat_map_app; reflexivity).
      assert (No : forall b sb, In b (accof tL) -> In (x, sb) (awrites b) -> real T sb = false).
      { intros b sb Ib Jb. destruct (real T sb) eqn:Rb; auto. exfalso. apply accof_in in Ib.
        assert (Ft : Forall2 (matches p N T) tL (filter shown l2a)).
        { pose proof F2 as F9. rewrite Esl in F9 at 1. rewrite filter_app in F9. cbn [filter] in F9. rewrite Sh in F9.
          apply Forall2_app_inv_r in F9. destruct F9 as (k1 & k2 & F1 & F3 & Ek).
          assert (length k1 = pos sl (length l1)).
          { rewrite (Forall2_length F1). unfold pos. rewrite Esl, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. reflexivity. }
          inversion F3 as [|n9 e9 k3 r9 M9 F4 Q1 Q2].
          assert (k3 = tL).
          { unfold tL. rewrite Ek, <- Q1, <- H, skipn_app. rewrite skipn_all2 by lia.
            replace (S (length k1) - length k1) with 1 by lia. reflexivity. }
          subst k3. exact F4. }
        assert (Ev : exists e9, In e9 l2a /\ matches p N T (NA b) e9).
        { assert (G : forall K1 l9, Forall2 (matches p N T) K1 l9 -> In (NA b) K1 -> exists e9, In e9 l9 /\ matches p N T (NA b) e9).
          { intros K1 l9 F. induction F as [|x0 y0 X Y M9 F IH]; intros I9; [destruct I9|]. destruct I9 as [->|I9].
            - exists y0. split; [left; reflexivity|exact M9].
            - destruct (IH I9) as (e9 & Ie & Me). exists e9. split; [right; exact Ie|exact Me]. }
          destruct (G _ _ Ft Ib) as (e9 & Ie & Me). apply filter_In in Ie. exists e9. tauto. }
        destruct Ev as (e9 & Ie & (X9 & K9 & _ & A9)).
        pose proof (After e9 ltac:(rewrite E2; apply in_or_app; auto)) as W9. unfold wev in W9. rewrite A9 in W9.
        assert (Ab : In b A) by (apply sub_L; apply accof_in; rewrite EL; apply in_or_app; right; right; exact Ib).
        destruct (item_event p N T wo W Ad b x _ _ _ Ab (it_w T wo b x sb Jb Rb)) as [Xb Fb].
        cbn [nc nk] in W9. rewrite (Fb eq_refl) in W9.
        assert (memn x (icells (ins p (actx b) (aslot b) (rf p N T (actx b)))) = true) by (apply memn_in; exact Xb).
        congruence. }
      assert (Good : (actx u <> actx m /\ hb_ p N T u m) \/ (actx u = actx m /\ aslot u < aslot m) ->
                     sm s1 x = osym T (areads m) x).
      { intros Q. rewrite Sm1. exact (read_listed (accof hL) u (accof tL) su Ea Ju Re No Q). }
      destruct (Nat.eq_dec (actx u) (actx m)) as [Ec|Ec].
      * (* its own context's, below the hole *)
        left. apply Good. right. split; auto.
        assert (Lu : In (NA u) L) by exact (nth_error_In _ _ Hn). apply MemA in Lu. destruct Lu as (_ & _ & Bh).
        destruct (lt_eq_lt_dec (aslot u) (aslot m)) as [[Q|Q]|Q]; auto; exfalso.
        -- apply Nm. assert (u = m) by (apply (acc_slot_eq p N T wo Ad); auto). subst u. exact (nth_error_In _ _ Hn).
        -- apply Nm. apply MemA. split; [exact Im|]. split; [exact Lm|]. intros h9 I9 L9. rewrite <- Ec. apply Bh; [rewrite Ec; exact I9|lia].
      * assert (Ij : length l1 < j) by (unfold j; rewrite El, length_app; cbn [length]; lia).
        assert (Hl : nth_error l (length l1) = Some ew).
        { unfold l. rewrite El, <- app_assoc, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
        destruct (hbb p N T u m) eqn:Hbu.
        -- left. apply Good. left. split; auto. apply (hbb_spec p N T u m Iu Im). exact Hbu.
        -- right. apply (Race (length l1) ew); auto; [congruence|]. rewrite Xn. intros G.
           assert (H : hb_ p N T u m).
           { apply (sync_hb p N T W tau L sl (ext ++ [e] ++ fin_) u m (length l1) j ew e K F2 Iu Im Ec Ij).
             - unfold l in Hl. rewrite <- app_assoc in Hl. exact Hl.
             - unfold l in Hj. rewrite <- app_assoc in Hj. exact Hj.
             - intros k0 e0 H0 Lk0. unfold j in Lk0. rewrite length_app in Lk0.
               destruct (lt_dec k0 (length ext)) as [Q|Q].
               + rewrite nth_error_app1 in H0 by exact Q. exact (NoG _ (nth_error_In _ _ H0)).
               + assert (k0 = length ext) by lia. subst k0. rewrite nth_error_app2, Nat.sub_diag in H0 by lia.
                 injection H0 as <-. exact Ge.
             - intros _. split.
               + unfold wev in We. unfold matches in Mn. apply Mn.
               + split; [exact Sh|exact Hn].
             - right. intros k9 t9 Gd9 Lt9.
               destruct (lt_eq_lt_dec k9 (aslot m)) as [[Q|Q]|Q]; auto; exfalso.
               + destruct (acc_eval p N T W m Im) as (ez & Iez & Sez & _ & Acz & _). destruct Gd9 as (gg & Gd9 & Eg).
                 assert (gg = ez) by (apply (outs_one p (actx m) T N); [exact (proj1 Gd9)|exact Iez|congruence]).
                 subst gg. rewrite (gd_noacc p N T W Fin (actx m) ez t9 Gd9) in Acz. discriminate.
               + apply Nm. apply MemA. destruct Gd9 as (gg & Gd9 & Eg).
                 split; [exact Im|]. split; [exact Lm|]. intros h9 Ih9 Lh9.
                 apply (complete_before p N T wo W Ad tau (actx m) gg t9 h9 Gd9 Ih9); lia.
             - exact Ge.
             - unfold l in G. rewrite <- app_assoc in G. exact G. }
           apply (hbb_spec p N T u m Iu Im) in H. congruence.
Qed.
End Main.
End WithInit.
