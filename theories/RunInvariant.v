(* Towards H_run.  Parts and accesses come in the same order for one context and cell: parts alike go
   to evaluations in order, and an early part was asked, at its time, to have everything tied before
   its evaluation happened, under every valuation, of which the walk under nu is one.  (A failing
   joint access counts as happened before its store part has; its store part writes what is there.)

   Then the invariant over the slots of the run. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence RunWalk GuardOrder Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended RunsRace.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.
Lemma rev_case : forall {X} (l : list X), l = [] \/ exists l' z, l = l' ++ [z].
Proof. intros X l. induction l as [|a l _] using rev_ind; [left; reflexivity|right; eauto]. Qed.
Section Order.
Variables (p : prog) (N c : nat) (rs : nat -> list val) (ro : nat -> bool).
Variables (t : trace) (cnt : list nat) (rel : list (rkey * bool)).
Hypotheses (W : wf p) (R : run p N t).
Hypotheses (Tk : forall k, k < N -> takes p c rs ro t cnt rel false (nur rs ro) k)
           (Okr : forall k, k < N -> run_ok p c rs ro t cnt rel k).

Notation w n := (wT p c rs ro t cnt rel n).

(* a store part is taken only with its load part *)
Lemma walk_inv : forall n i q ys vs l o, In i (used_ (w n)) -> nth_error t i = Some q -> pkd q = KCs ys vs l o ->
  In l (used_ (w n)).
Proof.
  induction n as [|n IH]; intros i q ys vs l o Ii Hq Kq; [destruct Ii|].
  assert (S9 : w (S n) = vstep p c t cnt rel false (nur rs ro) (w n) n) by apply wrun_S_nu.
  rewrite S9 in *. destruct (w n) as [[r u] out]. unfold vstep, used_ in *. cbn [fst snd] in *.
  destruct (negb (executes (ins p c n r) r)); cbn [fst snd] in *; [eauto|].
  assert (Kind : forall s0 j, take t c s0 u = Some j -> nth_error t i = nth_error t j ->
                   match fst s0 with KCs _ _ _ _ => True | _ => False end).
  { intros s0 j H E. destruct (take_spec _ _ _ _ _ H) as (q0 & Hq0 & _ & Sg & _). rewrite <- E, Hq in Hq0. injection Hq0 as <-.
    apply samesig_kcv in Sg. rewrite Kq in Sg. destruct (fst s0); cbn in Sg; try discriminate; exact I. }
  destruct (ins p c n r) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; cbn [fst snd icells] in *; [| | | |eauto].
  - destruct (take t c (KLd (dd xs), opT md) u) as [j|] eqn:T9; [|eauto].
    cbn [In] in Ii. destruct Ii as [<-|Ii]; [exfalso; exact (Kind _ _ T9 eq_refl)|right; eauto].
  - destruct (take t c (KSt (dd xs) (projs (length (dd xs)) (v r)), opT md) u) as [j|] eqn:T9; [|eauto].
    cbn [In] in Ii. destruct Ii as [<-|Ii]; [exfalso; exact (Kind _ _ T9 eq_refl)|right; eauto].
  - destruct (take t c (KCl (dd xs) true, opT md) u) as [l0|] eqn:T9; cbn [fst snd] in *; [|eauto].
    destruct (storeof l0 0 t) as [[s9 o9]|] eqn:So; cbn [fst snd] in *.
    + cbn [In] in Ii. destruct Ii as [<-|[<-|Ii]].
      * destruct (storeof_spec _ _ _ _ _ So) as (a0 & ys0 & vs0 & Ha & _ & Ka). rewrite Nat.sub_0_r, Hq in Ha.
        injection Ha as <-. rewrite Kq in Ka. injection Ka as _ _ <- _. right. left. reflexivity.
      * exfalso; exact (Kind _ _ T9 eq_refl).
      * right. right. eauto.
    + cbn [In] in Ii. destruct Ii as [<-|Ii]; [exfalso; exact (Kind _ _ T9 eq_refl)|right; eauto].
  - destruct (take t c (KF f, opT ty0) u) as [j|] eqn:T9; [|eauto].
    cbn [In] in Ii. destruct Ii as [<-|Ii]; [exfalso; exact (Kind _ _ T9 eq_refl)|right; eauto].
Qed.

(* what one slot of the walk adds *)
Lemma walk_slot : forall n, let w0 := w n in let w1 := w (S n) in
  (outs w1 = outs w0 /\ used_ w1 = used_ w0) \/
  exists e, outs w1 = e :: outs w0 /\ used_ w1 = parts_of e ++ used_ w0 /\ eslot e = n /\
            NoDup (parts_of e) /\ (forall i, In i (parts_of e) -> ~ In i (used_ w0)) /\
            (is_load (ei e) = true -> is_cas (ei e) = false -> esp e = None) /\
            (is_load (ei e) = false -> elp e = None).
Proof.
  intros n w0 w1.
  assert (S9 : w1 = vstep p c t cnt rel false (nur rs ro) w0 n) by apply wrun_S_nu.
  pose proof (walk_inv n) as Inv. fold w0 in Inv.
  rewrite S9. destruct w0 as [[r u] o]. unfold vstep, outs, used_ in *. cbn [fst snd] in *.
  destruct (negb (executes (ins p c n r) r)); [left; auto|].
  assert (New : forall s i, take t c s u = Some i -> ~ In i u).
  { intros s i H. destruct (take_spec _ _ _ _ _ H) as (q & _ & _ & _ & H9). exact H9. }
  (* NoDup and freshness of one part, or of none *)
  assert (One : forall i, ~ In i u -> NoDup [i] /\ forall j, In j [i] -> ~ In j u).
  { intros i H. split; [constructor; [intros []|constructor]|intros j [<-|[]]; exact H]. }
  assert (Zero : NoDup (@nil nat) /\ forall j, In j (@nil nat) -> ~ In j u).
  { split; [constructor|intros j []]. }
  assert (Shape : forall e u1, eslot e = n -> u1 = parts_of e ++ u ->
            NoDup (parts_of e) /\ (forall i, In i (parts_of e) -> ~ In i u) ->
            (is_load (ei e) = true -> is_cas (ei e) = false -> esp e = None) -> (is_load (ei e) = false -> elp e = None) ->
            exists e0, e :: o = e0 :: o /\ u1 = parts_of e0 ++ u /\ eslot e0 = n /\ NoDup (parts_of e0) /\
              (forall i, In i (parts_of e0) -> ~ In i u) /\
              (is_load (ei e0) = true -> is_cas (ei e0) = false -> esp e0 = None) /\ (is_load (ei e0) = false -> elp e0 = None)).
  { intros e u1 E1 E2 [E3 E4] E5 E6. exists e. auto 10. }
  destruct (ins p c n r) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; cbn [tyof icells]; [| | | |left; auto]; right.
  - destruct (take t c (KLd (dd xs), opT md) u) as [l|] eqn:T9.
    + apply Shape; cbn [eslot ei esp elp is_load is_cas parts_of app]; auto; unfold parts_of; cbn [esp elp app]; auto.
      try (apply One; exact (New _ _ T9)). all: intros; discriminate.
    + apply Shape; cbn [eslot ei esp elp is_load is_cas parts_of app]; auto.
  - destruct (take t c (KSt (dd xs) (projs (length (dd xs)) (v r)), opT md) u) as [s9|] eqn:T9.
    + apply Shape; cbn [eslot ei esp elp is_load is_cas]; auto; try (intros; discriminate).
      all: try (unfold parts_of; cbn [esp elp app]; apply One; exact (New _ _ T9)). all: intros; discriminate.
    + apply Shape; cbn [eslot ei esp elp is_load is_cas]; auto; intros; discriminate.
  - destruct (take t c (KCl (dd xs) true, opT md) u) as [l|] eqn:T9.
    2:{ apply Shape; cbn [eslot ei esp elp is_load is_cas]; auto; intros; discriminate. }
    destruct (storeof l 0 t) as [[s9 o9]|] eqn:So.
    2:{ apply Shape; cbn [eslot ei esp elp is_load is_cas]; auto; try (intros; discriminate).
        all: try (unfold parts_of; cbn [esp elp app]; apply One; exact (New _ _ T9)). all: intros; discriminate. }
    destruct (storeof_spec _ _ _ _ _ So) as (a0 & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
    assert (Ne : s9 <> l).
    { intros ->. destruct (take_spec _ _ _ _ _ T9) as (q & Hq & _ & Sg & _). rewrite Ha in Hq. injection Hq as <-.
      apply samesig_kcv in Sg. rewrite Ka in Sg. cbn in Sg. discriminate. }
    assert (Ns : ~ In s9 u).
    { intros Is. exact (New _ _ T9 (Inv _ _ _ _ _ _ Is Ha Ka)). }
    apply Shape; cbn [eslot ei esp elp is_load is_cas]; auto; try (intros; discriminate).
    unfold parts_of; cbn [esp elp app]. split.
    + constructor; [intros [E|[]]; congruence|constructor; [intros []|constructor]].
    + intros i [<-|[<-|[]]]; [exact Ns|exact (New _ _ T9)].
  - destruct (take t c (KF f, opT ty0) u) as [s9|] eqn:T9.
    + apply Shape; cbn [eslot ei esp elp is_load is_cas]; auto; try (intros; discriminate).
      all: try (unfold parts_of; cbn [esp elp app]; apply One; exact (New _ _ T9)). all: intros; discriminate.
    + apply Shape; cbn [eslot ei esp elp is_load is_cas]; auto; intros; discriminate.
Qed.
(* distinct evaluations hold distinct parts *)
Lemma walk_used : forall n i, (exists e, In e (outs (w n)) /\ In i (parts_of e)) -> In i (used_ (w n)).
Proof.
  induction n as [|n IH]; intros i (e & Ie & Pi); [destruct Ie|].
  destruct (walk_slot n) as [[Eo Eu]|(e0 & Eo & Eu & _)].
  - rewrite Eu. apply IH. rewrite Eo in Ie. eauto.
  - rewrite Eu. apply in_or_app. rewrite Eo in Ie. destruct Ie as [<-|Ie]; [left; exact Pi|right; apply IH; eauto].
Qed.

(* cond4 takes the first evaluation that lacks the part *)
Lemma cond4_first : forall x rest before, cond4 x before rest = true ->
  exists l1 e l2, rest = l1 ++ e :: l2 /\ lacks x e = true /\ (forall a, In a l1 -> lacks x a = false) /\
    forall a, In a l1 -> tiedb (ei a) (ei e) = true -> happened a = true.
Proof.
  intros x rest. induction rest as [|a rest IH]; intros before_ H; [discriminate|]. cbn [cond4] in H.
  destruct (lacks x a) eqn:Lk.
  - exists [], a, rest. split; [reflexivity|]. split; [exact Lk|]. split; [intros b []|intros b []].
  - assert (G : forall rest0 before0, cond4 x before0 rest0 = true ->
              exists l1 e l2, rest0 = l1 ++ e :: l2 /\ lacks x e = true /\ (forall a0, In a0 l1 -> lacks x a0 = false) /\
                forall a0, In a0 (l1 ++ before0) -> tiedb (ei a0) (ei e) = true -> happened a0 = true).
    { induction rest0 as [|b rest0 IH0]; intros before0 H0; [discriminate|]. cbn [cond4] in H0. destruct (lacks x b) eqn:Lb.
      - exists [], b, rest0. split; [reflexivity|]. split; [exact Lb|]. split; [intros a0 []|]. cbn [app].
        rewrite forallb_forall in H0. intros a0 I0 T0. specialize (H0 a0 I0). rewrite T0 in H0. exact H0.
      - destruct (IH0 _ H0) as (l1 & e & l2 & -> & Le & No & Hp). exists (b :: l1), e, l2. split; [reflexivity|].
        split; [exact Le|]. split; [intros a0 [<-|I0]; auto|]. intros a0 I0. apply Hp. apply in_or_app.
        cbn [app] in I0. destruct I0 as [<-|I0]; [right; left; reflexivity|]. apply in_app_iff in I0.
        destruct I0; [left; assumption|right; right; assumption]. }
    destruct (G rest (a :: before_) H) as (l1 & e & l2 & -> & Le & No & Hp). exists (a :: l1), e, l2.
    split; [reflexivity|]. split; [exact Le|]. split; [intros a0 [<-|I0]; auto|]. intros a0 I0. apply Hp.
    apply in_or_app. destruct I0 as [<-|I0]; [right; left; reflexivity|left; exact I0].
Qed.

(* ---------- piece 2 ---------- *)

End Order.
End WithInit.

(* what the walk asks of a joint slot: the reliances on it, by slot or by the load part it takes,
   are the run's outcome *)
Definition relied_slot {Ini : Init} (p : prog) (c : nat) (t : trace) (rel : list (rkey * bool)) (w : wstate)
    (i : instr) (k : nat) (o : bool) : Prop :=
  forall b, relfind rel (RS k) = Some b \/
            (exists q, take t c (KCl (icells i) true, opT (tyof i)) (used_ w) = Some q /\ relfind rel (RT q) = Some b) -> o = b.

(* ---------- the invariant over the slots of the run ----------
   From the replay and guard-free steps of others, context c runs, guard-free, to the end or to its
   next guard(); at every slot passed the walk of the parts before x takes what the run has, or some
   completion has a race.  H_run follows: a part before x by RunWalk.part_taken, x itself by condition
   1 of 2.3.1 under this nu.  (With x in the trace the statement is false: x's own load can be where
   its context stops and between guards, and read another value with no race.) *)
Section Invariant.
Context {Ini : Init}.
(* the symbols the run observed at slot k, read back from the register *)
Definition run_syms (p : prog) (c : nat) (s : sst) (k : nat) : list val :=
  let i := ins p c k (sr s c) in
  projs (length (icells i)) (if is_cas i then vv (sr s c k) else sr s c k).
Definition H_walk : Prop := forall p N T wo, wf p -> cellful p -> bounded p N -> admissible p N T wo ->
  forall tau, tau < length T -> Mbelow p N T wo tau -> forall L sl s, nodes_ok p N T tau L ->
  reach p sl s -> is_state p N T (M T (accof L)) (fun c => nxtn c L) s -> Forall2 (matches p N T) L (filter shown sl) ->
  (forall a, In (NA a) L <-> inP p N T tau a) ->
  (forall u v tu tv, cf p N T wo u v tu tv -> In u (accof L) -> In v (accof L) -> before (accof L) u v) ->
  (* x: the newest part; the walk is that of the parts before it, with x's own commitments *)
  forall x, nth_error T tau = Some x -> forall c, c < length p -> forall Rv s1, steps p s Rv s1 -> (forall e, In e Rv -> sg e = false /\ sx e <> c) ->
  (forall d, sp s1 d <= N) ->
  (exists l g, complete_run p N init l g /\ race p l g) \/
  exists ext s2, steps p s1 ext s2 /\ (forall e, In e ext -> sg e = false /\ sx e = c) /\ (forall d, sp s2 d <= N) /\
    (sp s2 c = N \/ isw p c (sr s2 c) (sp s2 c) = true) /\
    exists ro, let t := firstn tau T in
      (forall j, fst (fst (walk p c t (ccnt t c ++ (if Nat.eqb (pctx x) c then pcnt x else []))
                  (crel t c ++ (if Nat.eqb (pctx x) c then own_rel p (firstn tau T) x N else [])) false (nur (run_syms p c s2) ro) (sp s2 c))) j
                 = sr s2 c j) /\
      let cnt := ccnt t c ++ (if Nat.eqb (pctx x) c then pcnt x else []) in
      let rel := crel t c ++ (if Nat.eqb (pctx x) c then own_rel p (firstn tau T) x N else []) in
      forall k, k < sp s2 c ->
        (is_cas (ins p c k (sr s2 c)) = true -> executes (ins p c k (sr s2 c)) (sr s2 c) = true -> ro k = vok (sr s2 c k)) /\
        takes p c (run_syms p c s2) ro t cnt rel false (nur (run_syms p c s2) ro) k /\
        run_ok p c (run_syms p c s2) ro t cnt rel k /\
        (is_cas (ins p c k (sr s2 c)) = true -> executes (ins p c k (sr s2 c)) (sr s2 c) = true ->
         relied_slot p c t rel (walk p c t cnt rel false (nur (run_syms p c s2) ro) k) (ins p c k (sr s2 c)) k (ro k)).
End Invariant.
