(* The executions of §2.3.1 and §2.3.4, admissible_text: runs of a context as finite sequences, the
   parts an evaluation takes, what an open read yields, "certain to come to" (cert), and what is asked
   of a part that happens early.  A happened store part is taken with the load part of its joint access;
   that an early store part is alike, type and expected value included, is asked in
   takes (lacks).  Model.v walks slot by slot and
   the proofs use those walks, which are shown here to be the runs. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements AccessFacts Courses Persistence.
Import ListNotations.

(* ---------- at a point of the order of happening: the parts t, a context c, what is assumed ---------- *)
Section Point.
Context {Ini : Init}.
Variables (p : prog) (S0 : val -> Prop) (t : trace) (c : nat) (cnt : list nat) (rel : list (rkey * bool)).

(* M.2.2.3 a run: the evaluations performed, the last first; the local state is what they yield *)
Definition local (e : ev) (r : regs) : regs :=
  match ei e with
  | ILd _ _ _ => upd r (eslot e) (enc (esym e))
  | ICas _ _ _ _ _ => upd r (eslot e) (vd (eok e) (enc (esym e)))
  | _ => r
  end.
Definition regs_of (g : list ev) : regs := fold_right local (fun _ => 0) g.
Definition taken (e : ev) : list nat :=
  match elp e with Some a => [a] | None => [] end ++ match esp e with Some a => [a] | None => [] end.
Definition used_of (g : list ev) : list nat := flat_map taken g.
(* the programme point after the last evaluation; a point where nothing is performed is passed *)
Definition after (g : list ev) : nat := match g with [] => 0 | e :: _ => S (eslot e) end.
Definition silent (r : regs) (k : nat) : bool :=
  negb (executes (ins p c k r) r) || match ins p c k r with INop => true | _ => false end.
Definition next_point (g : list ev) (k : nat) : Prop :=
  after g <= k /\ (forall j, after g <= j < k -> silent (regs_of g) j = true) /\ silent (regs_of g) k = false.

(* M.2.2.4, M.2.2.10: a read that takes no part that has observed yields symbols of S, and at a point
   about which a load assumption is made those of the last tied evaluation *)
Definition read_yields (g : list ev) (i : instr) (k : nat) (sup : list val) : list val :=
  if memn k cnt then counted_sym g i sup else sup.
Definition assumed (lp : option nat) (k : nat) : option bool :=
  match match lp with Some q => relfind rel (RT q) | None => None end with
  | Some b => Some b
  | None => relfind rel (RS k)
  end.
(* the evaluation performed at point k, the open read yielding from sup, the open joint access doing o *)
Definition evaluation (g : list ev) (k : nat) (sup : list val) (o : bool) : ev :=
  let r := regs_of g in
  let i := ins p c k r in
  let xs := icells i in
  let n := length xs in
  let u := used_of g in
  match i with
  | ILd a _ _ =>
      let lp := take t c (KLd xs, opT a) u in
      let sym := match lp with Some q => map (osym t (partobs t q)) xs | None => read_yields g i k sup end in
      mkE_ k i sym [] [] false lp None
  | ISt a _ _ v => let vs := projs n (v r) in mkE_ k i [] vs [] false None (take t c (KSt xs vs, opT a) u)
  | ICas a _ _ e nw =>
      let lp := take t c (KCl xs true, opT a) u in
      let sym := match lp with Some q => map (osym t (partobs t q)) xs | None => read_yields g i k sup end in
      let ex := projs n (e r) in
      let nv := projs n (nw r) in
      (* M.2.5.3 closed *)
      let st := match lp with Some q => storeof q 0 t | None => None end in
      let ok := match st with Some (_, b) => b | None => match assumed lp k with Some b => b | None => o end end in
      let sp := match st with Some (s, _) => Some s | None => None end in
      mkE_ k i sym nv ex ok lp sp
  | IFn f => mkE_ k i [] [] [] false None (take t c (KF f, opT ty0) u)
  | INop => mkE_ k i [] [] [] false None None
  end.
(* M.2.5.1: an open joint access succeeds only where the value permits *)
Definition permitted (x : ev) (o : bool) : Prop := o = true -> fits_exp (eexp x) (esym x) = true.
(* one of the ways the context can go *)
Definition goes (g : list ev) (x : ev) : Prop :=
  exists k sup o, next_point g k /\ length sup = length (icells (ins p c k (regs_of g))) /\ Forall S0 sup /\
    permitted (evaluation g k sup o) o /\ x = evaluation g k sup o.
Inductive runs : list ev -> Prop :=
| runs_nil : runs []
| runs_next : forall g x, runs g -> goes g x -> runs (x :: g).

(* M.2.2.5 *)
(* (Q is a test, so "Q or certain" is "certain where not Q") *)
Inductive cert (Q : list ev -> ev -> bool) : list ev -> Prop :=
| certain : forall g, (exists x, goes g x) -> (forall x, goes g x -> Q g x = false -> cert Q (x :: g)) -> cert Q g.
End Point.

(* M.2.2.6 x takes p, p being the last to happen: x is alike p and has no such part yet, and no
   evaluation before it was; done(z) is Model.happened *)
Definition takes (x : sig) (g : list ev) (e : ev) : bool := lacks x e && forallb (fun z => negb (lacks x z)) g.
Definition tied_done (g : list ev) (e : ev) : bool := forallb (fun z => negb (tiedb (ei z) (ei e)) || happened z) g.

Section Items.
Context {Ini : Init}.
Variables (p : prog) (S0 : val -> Prop) (N : nat) (whole : trace).

(* the store part of a joint access that fails: the operand values of the joint access of p *)
Definition operands (x : part) (e : ev) : bool :=
  match pkd x with
  | KCs _ _ l false =>
      forallb (fun a => match elp a with
                        | Some l' => negb (Nat.eqb l' l) || lst_eqb (eexp e) (eexp a) && lst_eqb (evs e) (evs a)
                        | None => true end) (actual p whole (pctx x) N)
  | _ => true
  end.
Definition ready (x : part) (g : list ev) (e : ev) : bool :=
  takes (psig x) g e && tied_done g e && operands x e.
Definition failing (R : list (rkey * bool)) (e : ev) : bool := existsb (fun kb => keyed (fst kb) e && negb (snd kb)) R.
(* what an outcome assumption is certain to come to *)
Definition joint (key : rkey) (b : bool) (u : list val) (counted : list nat) (g : list ev) (e : ev) : bool :=
  keyed key e && lst_eqb (esym e) u && (negb b || fits_exp (eexp e) u)
  && (negb (memn (eslot e) counted) || negb (isSome (elp e)) && negb (isSome (esp e))).

Variables (t : trace) (x : part).
Let c := pctx x.
Definition cnt0 := ccnt t c.
Definition cnt1 := ccnt t c ++ pcnt x.
Definition rel0 := crel t c.
Definition rel1 := crel t c ++ prel x.

Record early_items : Prop := mk_early_items {
  (* the form of the parts: guard() is never early, a joint access has one store part, an assumption
     is recorded once *)
  en_form : early_static t x = true;
  en_once : match pkd x with KCs _ _ l _ => storeof l 0 t = None | _ => True end;
  en_place : cert p S0 t c cnt1 rel1 (ready x) [];
  en_fail : match pkd x with
            | KCl _ _ => cert p S0 t c cnt1 rel1 (fun g e => ready x g e && failing rel1 e) []
                         \/ cert p S0 t c cnt1 rel1 (fun g e => ready x g e && negb (failing rel1 e)) []
            | _ => True end;
  en_load : forall k, In k (pcnt x) -> exists g j, runs p S0 t c cnt0 rel0 g /\ goes p S0 t c cnt0 rel0 g j /\
            eslot j = k /\ is_load (ei j) = true /\ (elp j = None \/ exists z, In z g /\ happened z = false);
  en_outcome : forall key b, In (key, b) (prel x) -> exists u, cert p S0 t c cnt1 rel0 (joint key b u cnt1) [];
  en_holds : forall g, runs p S0 t c cnt1 rel1 g -> Model.consistent rel1 g = true }.
End Items.

(* an execution: finitely many evaluations, N of slots; the items of 2.3.2 to 2.3.4 on it are those of
   Model.v; early parts by the items above; what is assumed holds wherever a context can come to *)
Definition admissible_text {Ini : Init} (p : prog) (S0 : val -> Prop) (t : trace) (wo : cell -> list wid) : Prop :=
  exists N, (forall c k, N <= k -> ins p c k (actregs p t c N) = INop) /\
    finishedb p N t = true /\ ordered (tcells (accs p N t)) (accs p N t) wo /\ symbols p S0 /\
    (forall n x, nth_error t n = Some x ->
       pctx x < length p /\ shape_okb (firstn n t) x = true /\
       ((inorder p (firstn n t) x N = true /\ nocommit x = true) \/
        (inorder p (firstn n t) x N = false /\ early_items p S0 N t (firstn n t) x))) /\
    (forall m c g, runs p S0 (firstn m t) c (ccnt (firstn m t) c) (crel (firstn m t) c) g ->
       Model.consistent (crel (firstn m t) c) g = true).

(* ---------- the walks of Model.v are the runs ---------- *)
Section Bridge.
Context {Ini : Init}.
Variables (p : prog) (S0 : val -> Prop) (t : trace) (c : nat) (cnt : list nat) (rel : list (rkey * bool)).
Hypothesis Sym : symbols p S0.

(* a taken store part of a joint access is never looked for again *)
Definition same_used (u u' : list nat) : Prop :=
  forall i q, nth_error t i = Some q -> (forall xs vs l o, pkd q <> KCs xs vs l o) -> memn i u = memn i u'.
Lemma take_same : forall s u u', (forall xs vs l o, fst s <> KCs xs vs l o) -> same_used u u' -> take t c s u = take t c s u'.
Proof.
  intros s u u' Ns H. unfold take.
  assert (G : forall l i, (forall j q, nth_error l j = Some q -> nth_error t (i + j) = Some q) ->
              takepart t c s u i l = takepart t c s u' i l).
  { induction l as [|a l IH]; intros i At; [reflexivity|]. cbn [takepart].
    assert (Ha : nth_error t i = Some a) by (rewrite <- (Nat.add_0_r i); apply At; reflexivity).
    assert (Q : (pctx a =? c) && samesig (psig a) s && negb (memn i u) =
                (pctx a =? c) && samesig (psig a) s && negb (memn i u')).
    { destruct (samesig (psig a) s) eqn:Sg; [|rewrite !andb_false_r; reflexivity].
      rewrite (H i a Ha); [reflexivity|]. intros xs vs l0 o K. apply samesig_kcv in Sg. rewrite K in Sg. destruct (fst s); discriminate Sg. }
    rewrite Q. assert (R : takepart t c s u (S i) l = takepart t c s u' (S i) l).
    2:{ rewrite R. reflexivity. }
    apply IH. intros j q Hj.
    rewrite Nat.add_succ_comm. apply At. exact Hj. }
  apply G. intros j q Hj. exact Hj.
Qed.

(* what corresponds: the run is the walk's evaluations, with the same local state and parts taken *)
Definition corr (w : wstate) (g : list ev) : Prop :=
  g = snd w /\ fst (fst w) = regs_of g /\ same_used (snd (fst w)) (used_of g).

Lemma memn_app : forall i a b, memn i (a ++ b) = memn i a || memn i b.
Proof. intros i a b. unfold memn. apply existsb_app. Qed.

Lemma silent_step : forall w nu k, silent p c (fst (fst w)) k = true ->
  vstep p c t cnt rel false nu w k = w.
Proof.
  intros [[r u] o] nu k H. unfold silent in H. cbn [fst] in H. unfold vstep.
  destruct (negb _); [reflexivity|]. cbn [orb] in H. destruct (ins p c k r); try discriminate H. reflexivity.
Qed.

Lemma open_in_S : forall n v, Forall S0 (projs n (fill n v)).
Proof. destruct Sym as (_ & _ & A & _). exact A. Qed.

Lemma step_way : forall w g nu k, corr w g -> after g <= k -> silent p c (fst (fst w)) k = false ->
  let o := vg nu k && fits_exp (eexp (evaluation p t c cnt rel g k (projs (length (icells (ins p c k (regs_of g))))
                                (fill (length (icells (ins p c k (regs_of g)))) (vf nu k))) false)) (esym (evaluation p t c cnt rel g k (projs (length (icells (ins p c k (regs_of g))))
                                (fill (length (icells (ins p c k (regs_of g)))) (vf nu k))) false)) in
  let sup := projs (length (icells (ins p c k (regs_of g)))) (fill (length (icells (ins p c k (regs_of g)))) (vf nu k)) in
  corr (vstep p c t cnt rel false nu w k) (evaluation p t c cnt rel g k sup o :: g).
Proof.
  intros [[r u] l] g nu k (Eg & Er & Eu) La Ns. cbv zeta. cbn [fst snd] in Eg, Er, Eu, Ns. subst r.
  set (n := length (icells (ins p c k (regs_of g)))).
  set (sup := projs n (fill n (vf nu k))).
  assert (Cn : forall i s, counted_sym g i s = counted_sym l i s).
  { intros i s. subst g. unfold counted_sym. clear. induction l as [|a l IH]; [reflexivity|]. cbn [map find].
    destruct (tiedb (ei a) i) eqn:T; [|exact IH].
    apply map_ext. intros xv. unfold has_cell, gives, stores. reflexivity. }
  unfold silent in Ns. apply orb_false_iff in Ns. destruct Ns as [Ex Ni]. apply negb_false_iff in Ex.
  unfold vstep. rewrite Ex. cbn [negb]. fold n. fold sup.
  destruct (ins p c k (regs_of g)) as [md xs gd|md xs gd v|md xs gd en nv|f|] eqn:I; try discriminate Ni.
  - (* load *)
    assert (Tk : take t c (KLd (dd xs), opT md) u = take t c (KLd (dd xs), opT md) (used_of g))
      by (apply take_same; [discriminate|exact Eu]).
    cbn [icells] in *. unfold evaluation. rewrite I. cbv zeta. cbn [icells]. fold n. rewrite <- Tk.
    unfold read_yields. rewrite Cn. unfold corr. cbn [fst snd]. split; [|split].
    + subst g. reflexivity.
    + reflexivity.
    + intros i q Hq Nq. unfold used_of. cbn [flat_map]. unfold taken at 1. cbn [elp esp].
      destruct (take t c (KLd (dd xs), opT md) u) as [a|]; cbn [app]; [|exact (Eu i q Hq Nq)].
      unfold memn. cbn [existsb]. f_equal. exact (Eu i q Hq Nq).
  - assert (Tk : forall vs, take t c (KSt (dd xs) vs, opT md) u = take t c (KSt (dd xs) vs, opT md) (used_of g))
      by (intros; apply take_same; [discriminate|exact Eu]).
    cbn [icells] in *. unfold evaluation. rewrite I. cbv zeta. cbn [icells]. fold n. rewrite <- Tk.
    unfold corr. cbn [fst snd]. split; [|split].
    + subst g. destruct (take t c _ u); reflexivity.
    + reflexivity.
    + intros i q Hq Nq. unfold used_of. cbn [flat_map]. unfold taken at 1. cbn [elp esp app].
      destruct (take t c (KSt (dd xs) (projs n (v (regs_of g))), opT md) u) as [a|]; cbn [app]; [|exact (Eu i q Hq Nq)].
      unfold memn. cbn [existsb]. f_equal. exact (Eu i q Hq Nq).
  - assert (Tk : take t c (KCl (dd xs) true, opT md) u = take t c (KCl (dd xs) true, opT md) (used_of g))
      by (apply take_same; [discriminate|exact Eu]).
    cbn [icells] in *. unfold evaluation. rewrite I. cbv zeta. cbn [icells]. fold n. rewrite <- Tk.
    unfold read_yields. rewrite !Cn. cbn [esym eexp].
    set (lp := take t c (KCl (dd xs) true, opT md) u).
    set (sym := match lp with Some q => map (osym t (partobs t q)) (dd xs) | None => _ end).
    set (ex := projs n (en (regs_of g))). set (new := projs n (nv (regs_of g))).
    set (st := match lp with Some q => storeof q 0 t | None => None end).
    set (ok := match st with
               | Some (_, b) => b
               | None => match assumed rel lp k with Some b => b | None => vg nu k && fits_exp ex sym end
               end).
    assert (Old : (match st with
                  | Some (_, o) => o
                  | None =>
                      match match lp with Some q => relfind rel (RT q) | None => None end with
                      | Some b => b
                      | None => match relfind rel (RS k) with Some b => b | None => vg nu k && fits_exp ex sym end
                      end
                  end) = ok).
    { unfold ok, assumed. destruct st as [[? ?]|]; [reflexivity|].
      destruct (match lp with Some q => relfind rel (RT q) | None => None end); reflexivity. }
    rewrite Old.
    unfold corr. cbn [fst snd]. split; [|split].
    + subst g. reflexivity.
    + reflexivity.
    + intros i q Hq Nq. unfold used_of. cbn [flat_map]. unfold taken at 1. cbn [elp esp].
      assert (M : forall a, nth_error t i = Some q -> st = Some (a, ok) \/ (exists b, st = Some (a, b)) -> (i =? a) = false).
      { intros a _ H. destruct (Nat.eqb_spec i a) as [->|]; [|reflexivity]. exfalso.
        assert (exists b, st = Some (a, b)) as (b & Sb) by (destruct H; eauto). unfold st in Sb.
        destruct lp as [l0|]; [|discriminate]. destruct (storeof_spec _ _ _ _ _ Sb) as (a0 & ys & vs & Ha & _ & Ka).
        rewrite Nat.sub_0_r in Ha. rewrite Hq in Ha. injection Ha as <-. exact (Nq _ _ _ _ Ka). }
      assert (Base : memn i (match lp with Some q0 => q0 :: u | None => u end) =
                     memn i (match lp with Some a => [a] | None => [] end ++ used_of g)).
      { destruct lp; cbn [app]; unfold memn; cbn [existsb]; [f_equal|]; exact (Eu i q Hq Nq). }
      destruct st as [[s b]|] eqn:St.
      * assert (Ms : (i =? s) = false) by (apply (M s Hq); right; eauto).
        rewrite !memn_app. unfold memn at 1. cbn [existsb]. rewrite Ms. cbn [orb].
        fold (memn i (match lp with Some q0 => q0 :: u | None => u end)). rewrite Base, memn_app.
        unfold memn at 4; cbn [existsb]; rewrite ?Ms, ?orb_false_r; reflexivity.
      * rewrite app_nil_r. exact Base.
  - assert (Tk : take t c (KF f, opT ty0) u = take t c (KF f, opT ty0) (used_of g)) by (apply take_same; [discriminate|exact Eu]).
    unfold evaluation. rewrite I. cbv zeta. cbn [icells]. rewrite <- Tk. unfold corr. cbn [fst snd]. split; [|split].
    + subst g. destruct (take t c _ u); reflexivity.
    + reflexivity.
    + intros i q Hq Nq. unfold used_of. cbn [flat_map]. unfold taken at 1. cbn [elp esp app].
      destruct (take t c (KF f, opT ty0) u) as [a|]; cbn [app]; [|exact (Eu i q Hq Nq)].
      unfold memn. cbn [existsb]. f_equal. exact (Eu i q Hq Nq).
Qed.

Lemma evaluation_slot : forall g k sup o, eslot (evaluation p t c cnt rel g k sup o) = k.
Proof. intros. unfold evaluation. destruct (ins p c k (regs_of g)); reflexivity. Qed.
Lemma evaluation_o : forall g k sup o o', esym (evaluation p t c cnt rel g k sup o) = esym (evaluation p t c cnt rel g k sup o')
  /\ eexp (evaluation p t c cnt rel g k sup o) = eexp (evaluation p t c cnt rel g k sup o').
Proof. intros. unfold evaluation. destruct (ins p c k (regs_of g)); split; reflexivity. Qed.

Definition silent_from (g : list ev) (n : nat) : Prop :=
  after g <= n /\ forall j, after g <= j < n -> silent p c (regs_of g) j = true.

(* every walk is a run *)
Lemma walk_runs : forall nu n, exists g, runs p S0 t c cnt rel g /\ corr (walk_to p t c cnt rel nu n) g /\ silent_from g n.
Proof.
  intros nu n. induction n as [|n (g & R & C & La & Si)].
  - exists []. split; [constructor|]. split; [|split; [cbn; lia|intros j L; cbn in L; lia]].
    split; [reflexivity|]. split; [reflexivity|]. intros i q _ _. reflexivity.
  - rewrite walk_to_S. set (w := walk_to p t c cnt rel nu n) in *.
    assert (Er : fst (fst w) = regs_of g) by apply C.
    destruct (silent p c (fst (fst w)) n) eqn:Sl.
    + rewrite silent_step by exact Sl. exists g. split; [exact R|]. split; [exact C|]. split; [lia|].
      intros j L. destruct (Nat.eq_dec j n) as [->|]; [rewrite <- Er; exact Sl|apply Si; lia].
    + pose proof (step_way w g nu n C La Sl) as St. cbv zeta in St.
      set (sup := projs _ _) in St. set (o := vg nu n && _) in St.
      exists (evaluation p t c cnt rel g n sup o :: g).
      split; [|split; [exact St|]].
      * constructor; [exact R|]. exists n, sup, o. split.
        { split; [exact La|]. split; [exact Si|]. rewrite <- Er. exact Sl. }
        split; [apply projs_length|]. split; [apply open_in_S|]. split; [|reflexivity].
        intros H. unfold o in H. apply andb_true_iff in H. destruct H as [_ H].
        destruct (evaluation_o g n sup o false) as [A B]. rewrite A, B. exact H.
      * split; cbn [after]; rewrite evaluation_slot; [lia|]. intros j L. lia.
Qed.

Lemma walk_later : forall nu n m, n <= m -> exists l, snd (walk_to p t c cnt rel nu m) = l ++ snd (walk_to p t c cnt rel nu n) /\
  (forall e, In e l -> n <= eslot e < m) /\ (forall e, In e (snd (walk_to p t c cnt rel nu n)) -> eslot e < n).
Proof.
  assert (Below : forall nu n e, In e (snd (walk_to p t c cnt rel nu n)) -> eslot e < n).
  { intros nu n. induction n as [|n IH]; intros e I; [destruct I|].
    destruct (walk_step p t c cnt rel nu n) as [E|(y & E & Sy)]; rewrite E in I.
    - pose proof (IH e I). lia.
    - destruct I as [<-|I]; [lia|pose proof (IH e I); lia]. }
  intros nu n m L. induction L as [|m L (l & E & A & B)].
  - exists []. split; [reflexivity|]. split; [intros e []|apply Below].
  - destruct (walk_step p t c cnt rel nu m) as [E'|(y & E' & Sy)].
    + exists l. split; [congruence|]. split; [|exact B]. intros e I. specialize (A e I). lia.
    + exists (y :: l). split; [rewrite E', E; reflexivity|]. split; [|exact B].
      intros e [<-|I]; [lia|specialize (A e I); lia].
Qed.
Lemma walk_is : forall nu n g, g = snd (walk_to p t c cnt rel nu n) -> corr (walk_to p t c cnt rel nu n) g.
Proof. intros nu n g E. destruct (walk_runs nu n) as (g' & _ & C & _). assert (g = g') by (rewrite E; symmetry; apply C). subst g'. exact C. Qed.
(* the walk up to the point of the last evaluation of g has what came before it *)
Lemma walk_before : forall nu n x g, n <= eslot x -> (forall e, In e g -> eslot e < n) ->
  x :: g = snd (walk_to p t c cnt rel nu (S (eslot x))) -> g = snd (walk_to p t c cnt rel nu n).
Proof.
  intros nu n x g L Bg E. destruct (walk_later nu n (S (eslot x)) ltac:(lia)) as (l & El & A & B).
  rewrite El in E.
  destruct l as [|a l].
  - exfalso. cbn [map app] in E.
    assert (I : In x (snd (walk_to p t c cnt rel nu n))) by (rewrite <- E; left; reflexivity).
    specialize (B x I). lia.
  - cbn [map app] in E. injection E as Ex Eg. destruct l as [|b l]; [exact Eg|]. exfalso. cbn [map app] in Eg.
    assert (Sm : eslot b < n) by (apply Bg; rewrite Eg; left; reflexivity).
    specialize (A b (or_intror (or_introl eq_refl))). lia.
Qed.

(* and every way on is a step of a walk that agrees so far *)
Definition vset (nu : valu) (k : nat) (v : val) (o : bool) : valu :=
  mkV (fun j => if j =? k then v else vf nu j) (fun j => if j =? k then o else vg nu j).
Lemma walk_below : forall nu k v o n, n <= k -> walk_to p t c cnt rel (vset nu k v o) n = walk_to p t c cnt rel nu n.
Proof.
  intros nu k v o n L. apply walk_to_local. intros j Lj. unfold vset. cbn [vf vg].
  destruct (Nat.eqb_spec j k); [lia|auto].
Qed.
Lemma walk_silent : forall nu g n m, corr (walk_to p t c cnt rel nu n) g -> n <= m ->
  (forall j, n <= j < m -> silent p c (regs_of g) j = true) -> walk_to p t c cnt rel nu m = walk_to p t c cnt rel nu n.
Proof.
  intros nu g n m C L. induction L as [|m L IH]; intros H; [reflexivity|].
  rewrite walk_to_S, IH by (intros; apply H; lia). apply silent_step.
  destruct C as (_ & Er & _). rewrite Er. apply H. lia.
Qed.
Lemma way_walk : forall g x nu n, corr (walk_to p t c cnt rel nu n) g -> silent_from g n -> goes p S0 t c cnt rel g x ->
  exists nu', walk_to p t c cnt rel nu' n = walk_to p t c cnt rel nu n /\
              corr (walk_to p t c cnt rel nu' (S (eslot x))) (x :: g) /\ n <= eslot x /\ silent_from (x :: g) (S (eslot x)).
Proof.
  intros g x nu n C (La & Si) (k & sup & o & (Ak & Sk & Nk) & Len & InS & Per & ->). rewrite evaluation_slot.
  assert (Lk : n <= k).
  { destruct (le_lt_dec n k) as [|G]; [assumption|]. rewrite (Si k) in Nk by lia. discriminate. }
  set (w := length (icells (ins p c k (regs_of g)))) in *.
  set (nu' := vset nu k (enc sup) o). exists nu'.
  assert (Same : walk_to p t c cnt rel nu' n = walk_to p t c cnt rel nu n) by (apply walk_below; exact Lk).
  split; [exact Same|].
  assert (At : walk_to p t c cnt rel nu' k = walk_to p t c cnt rel nu n).
  { rewrite <- Same. apply (walk_silent nu' g n k); [rewrite Same; exact C|exact Lk|]. intros j L. apply Sk. lia. }
  assert (Ck : corr (walk_to p t c cnt rel nu' k) g) by (rewrite At; exact C).
  assert (Ns : silent p c (fst (fst (walk_to p t c cnt rel nu' k))) k = false).
  { destruct Ck as (_ & Er & _). rewrite Er. exact Nk. }
  pose proof (step_way _ g nu' k Ck Ak Ns) as St. cbv zeta in St. rewrite <- walk_to_S in St.
  assert (Vf : vf nu' k = enc sup) by (unfold nu', vset; cbn [vf]; rewrite Nat.eqb_refl; reflexivity).
  assert (Vg : vg nu' k = o) by (unfold nu', vset; cbn [vg]; rewrite Nat.eqb_refl; reflexivity).
  assert (Fl : projs w (fill w (enc sup)) = sup).
  { destruct Sym as (_ & _ & _ & Fx). rewrite (Fx w sup Len InS). destruct w as [|m] eqn:W.
    - destruct sup; [reflexivity|discriminate Len].
    - rewrite <- Len. apply projs_enc. destruct sup; [discriminate Len|discriminate]. }
  fold w in St. rewrite Vf, Vg, Fl in St.
  assert (O : evaluation p t c cnt rel g k sup
                (o && fits_exp (eexp (evaluation p t c cnt rel g k sup false)) (esym (evaluation p t c cnt rel g k sup false)))
              = evaluation p t c cnt rel g k sup o).
  { destruct o; [|reflexivity]. specialize (Per eq_refl). destruct (evaluation_o g k sup true false) as [A B].
    rewrite A, B in Per. rewrite Per. cbn [andb].
    reflexivity. }
  rewrite O in St. split; [exact St|]. split; [exact Lk|]. split; cbn [after]; rewrite evaluation_slot; [lia|].
  intros j L. lia.
Qed.

Lemma runs_walk : forall g, runs p S0 t c cnt rel g -> exists nu n, corr (walk_to p t c cnt rel nu n) g /\ silent_from g n.
Proof.
  intros g R. induction R as [|g x R (nu & n & C & Si) G].
  - exists nuact, 0. split; [|split; [cbn; lia|intros j L; cbn in L; lia]].
    split; [reflexivity|]. split; [reflexivity|]. intros i q _ _. reflexivity.
  - destruct (way_walk g x nu n C Si G) as (nu' & _ & C' & _ & Si'). exists nu', (S (eslot x)). auto.
Qed.

(* what is asked of every run is asked of every walk, and back *)
Lemma consistent_runs : forall R, (forall g, runs p S0 t c cnt rel g -> Model.consistent R g = true) <->
  (forall nu n, Model.consistent R (perform p c t cnt rel false nu n) = true).
Proof.
  intros R. assert (Rv : forall l, Model.consistent R (rev l) = Model.consistent R l).
  { intros l. unfold Model.consistent. induction l as [|a l IH]; [reflexivity|]. cbn [rev].
    rewrite forallb_app, IH. cbn [forallb]. rewrite andb_true_r. apply andb_comm. }
  split.
  - intros H nu n. destruct (walk_runs nu n) as (g & Rg & (Eg & _) & _).
    specialize (H g Rg). rewrite Eg in H. unfold perform. rewrite Rv. exact H.
  - intros H g Rg. destruct (runs_walk g Rg) as (nu & n & (Eg & _) & _).
    rewrite Eg. specialize (H nu n). unfold perform in H. rewrite Rv in H. exact H.
Qed.

(* ---------- certain to come to, and the walks ---------- *)
Section Cert.
Variable Q : list ev -> ev -> bool.
Fixpoint scan (before l : list ev) : bool :=
  match l with [] => false | a :: l' => Q before a || scan (a :: before) l' end.
Definition found (nu : valu) (n : nat) : bool := scan [] (perform p c t cnt rel false nu n).
Lemma scan_app : forall l r b, scan b l = true -> scan b (l ++ r) = true.
Proof.
  induction l as [|a l IH]; intros r b H; [discriminate|]. cbn [app scan] in *.
  apply orb_true_iff in H. destruct H as [H|H]; apply orb_true_iff; [left; exact H|right; apply IH; exact H].
Qed.
Lemma scan_snoc : forall l x b, scan b (l ++ [x]) = scan b l || Q (rev l ++ b) x.
Proof.
  induction l as [|a l IH]; intros x b; cbn [app scan rev]; [rewrite orb_false_r; reflexivity|].
  rewrite IH, orb_assoc, <- app_assoc. reflexivity.
Qed.
(* where no evaluation of a run answers yet *)
Fixpoint quiet (g : list ev) : bool :=
  match g with [] => true | x :: g' => quiet g' && negb (Q g' x) end.
Lemma scan_quiet : forall l, scan [] (rev l) = negb (quiet l).
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn [rev quiet]. rewrite scan_snoc, IH, rev_involutive, app_nil_r.
  rewrite negb_andb, negb_involutive. reflexivity.
Qed.

(* one length for all walks makes every run certain: no finiteness *)
Lemma bound_cert : forall N, (forall nu, found nu N = true) -> cert p S0 t c cnt rel Q [].
Proof.
  intros N H.
  assert (G : forall d g nu n, N <= n + d -> g = snd (walk_to p t c cnt rel nu n) -> silent_from g n ->
              quiet g = true -> (forall nu', g = snd (walk_to p t c cnt rel nu' n) -> found nu' N = true) ->
              cert p S0 t c cnt rel Q g).
  { induction d as [d IH] using lt_wf_ind. intros g nu n L Eg0 Si Qg All.
    pose proof (walk_is nu n g Eg0) as C.
    (* some walk goes on from g before N *)
    assert (Hit : forall nu', g = snd (walk_to p t c cnt rel nu' n) -> n < N).
    { intros nu' E. destruct (le_lt_dec N n) as [G|]; [|assumption]. exfalso. specialize (All nu' E).
      assert (F : found nu' n = false).
      { unfold found, perform. change (wrun p c t cnt rel false nu' n) with (walk_to p t c cnt rel nu' n).
        rewrite scan_quiet, <- E, Qg. reflexivity. }
      assert (M : found nu' n = true).
      { apply (walked_longer p t c cnt rel (scan []) (fun l r H0 => scan_app l r [] H0) nu' N n G). exact All. }
      rewrite M in F. discriminate. }
    assert (Ex : exists x, goes p S0 t c cnt rel g x).
    { pose proof (Hit nu Eg0) as Ln.
      (* the walk of length N has one more evaluation than g *)
      assert (Some : exists k, n <= k < N /\ silent p c (regs_of g) k = false).
      { assert (D : (forall k, n <= k < N -> silent p c (regs_of g) k = true) \/
                    exists k, n <= k < N /\ silent p c (regs_of g) k = false).
        { clear. induction N as [|m IHm]; [left; intros; lia|]. destruct IHm as [A|(k & Lk & B)]; [|right; exists k; split; [lia|exact B]].
          destruct (le_lt_dec n m) as [Lm|Gm]; [|left; intros; lia].
          destruct (silent p c (regs_of g) m) eqn:S; [left|right; exists m; split; [lia|exact S]].
          intros k Lk. destruct (Nat.eq_dec k m) as [->|]; [exact S|apply A; lia]. }
        destruct D as [A|E]; [|exact E]. exfalso. specialize (All nu Eg0).
        pose proof (walk_silent nu g n N C ltac:(lia) A) as W.
        unfold found, perform in All. change (wrun p c t cnt rel false nu N) with (walk_to p t c cnt rel nu N) in All.
        rewrite W, scan_quiet, <- Eg0, Qg in All. discriminate. }
      destruct Some as (k & Lk & Sk).
      assert (First : forall m, n <= m -> silent p c (regs_of g) m = false ->
                exists k0, n <= k0 <= m /\ silent p c (regs_of g) k0 = false /\ forall j, n <= j < k0 -> silent p c (regs_of g) j = true).
      { induction m as [m IHm] using lt_wf_ind. intros Lm Sm.
        assert (D : (forall j, n <= j < m -> silent p c (regs_of g) j = true) \/
                    exists j, n <= j < m /\ silent p c (regs_of g) j = false).
        { clear. induction m as [|b IHb]; [left; intros; lia|]. destruct IHb as [A|(j & Lj & B)]; [|right; exists j; split; [lia|exact B]].
          destruct (le_lt_dec n b) as [Lb|Gb]; [|left; intros; lia].
          destruct (silent p c (regs_of g) b) eqn:S; [left|right; exists b; split; [lia|exact S]].
          intros j Lj. destruct (Nat.eq_dec j b) as [->|]; [exact S|apply A; lia]. }
        destruct D as [A|(j & Lj & Sj)]; [exists m; split; [lia|]; split; assumption|].
        destruct (IHm j ltac:(lia) ltac:(lia) Sj) as (k0 & Lk0 & A & B). exists k0. split; [lia|]. split; assumption. }
      destruct (First k ltac:(lia) Sk) as (k0 & Lk0 & Nk0 & Bef). destruct Si as (La & Sl).
      set (w := length (icells (ins p c k0 (regs_of g)))).
      set (sup := projs w (fill w 0)).
      exists (evaluation p t c cnt rel g k0 sup false), k0, sup, false.
      split. { split; [lia|]. split; [|exact Nk0]. intros j Lj. destruct (le_lt_dec n j); [apply Bef; lia|apply Sl; lia]. }
      split; [apply projs_length|]. split; [apply open_in_S|]. split; [intros Z; discriminate Z|reflexivity]. }
    constructor; [exact Ex|]. intros x Gx Qx.
    destruct (way_walk g x nu n C Si Gx) as (nu' & E & C' & Lx & Si').
    assert (En : g = snd (walk_to p t c cnt rel nu' n)) by (rewrite E; exact Eg0).
    pose proof (Hit nu' En) as Ln.
    apply (IH (N - S (eslot x)) ltac:(lia) (x :: g) nu' (S (eslot x))).
    - lia.
    - apply C'.
    - exact Si'.
    - cbn [quiet]. rewrite Qg, Qx. reflexivity.
    - intros nu2 E2. apply All. apply (walk_before nu2 n x g Lx); [|exact E2].
      intros e I. destruct (walk_later nu n n (le_n _)) as (_ & _ & _ & B). rewrite Eg0 in I.
      exact (B e I). }
  apply (G N [] nuact 0); [lia| | | |].
  - reflexivity.
  - split; [cbn; lia|intros j L; cbn in L; lia].
  - reflexivity.
  - intros nu' _. apply H.
Qed.
End Cert.
End Bridge.
