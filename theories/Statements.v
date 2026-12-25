(* The statements about Model.v: what the proofs need of a programme, interleavings, races, and what
   an execution has of an interleaving. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model.
Import ListNotations.

(* N bounds the slots: every context is over at N *)
Definition bounded (p : prog) (N : nat) : Prop := fin p (fun _ => N).

(* M.2.6.5 "evaluations": slot j of context c is evaluated, under the registers r *)
Definition evaluated (p : prog) (c : nat) (r : regs) (j : nat) : Prop :=
  executes (ins p c j r) r = true /\ ins p c j r <> INop.
(* stand immediately between two evaluations of guard() in the programme order: a slot that is
   not evaluated does not stand between *)
Definition between_guards (p : prog) (c : nat) (r : regs) (k : nat) : Prop :=
  (exists i, i < k /\ ins p c i r = IFn FFull /\ forall j, i < j < k -> ~ evaluated p c r j) /\
  (exists i, k < i /\ ins p c i r = IFn FFull /\ forall j, k < j < i -> ~ evaluated p c r j).
(* the same between two guard()s, however each is written (Programmes.isw): with no evaluation between the
   slot and the last evaluation of the one before, nor between it and the first of the one after *)
Definition between_walls (p : prog) (c : nat) (r : regs) (k : nat) : Prop :=
  (exists i, i < k /\ isw p c r i = true /\ forall j, i < j < k -> ~ evaluated p c r j) /\
  (exists i, k < wst p c r i /\ isw p c r i = true /\ forall j, k < j < wst p c r i -> ~ evaluated p c r j).
(* what stands between two that are one evaluation each does stand between two *)
Lemma isw_one : forall p c r k, ins p c k r = IFn FFull -> isw p c r k = true /\ wst p c r k = k.
Proof. intros p c r k H. unfold isw, wst. rewrite H. auto. Qed.
Lemma between_guards_walls : forall p c r k, between_guards p c r k -> between_walls p c r k.
Proof.
  intros p c r k [(i & L & G & A) (i2 & L2 & G2 & B)].
  destruct (isw_one p c r i G) as [E _]. destruct (isw_one p c r i2 G2) as [E2 F2]. split.
  - exists i. auto.
  - exists i2. rewrite F2. auto.
Qed.
(* ---------- statements on the model, for any initial values ---------- *)
(* M.2.6.4: S contains the initial symbol of each cell, and the operations of the programme do not
   leave it: where the values the EVALUATED slots before yielded lie in S, what an evaluated slot
   places and yields lies in S.  Nothing is said of the register of a slot that is not evaluated *)
Definition closed_in (p : prog) (V : val -> Prop) : Prop := forall c k r,
  (forall j, j < k -> evaluated p c r j -> kV V (ins p c j r) (r j)) -> evaluated p c r k -> cl V (ins p c k r) r.
Section Symbols.
Context {Ini : Init}.
Variable p : prog.

(* M.2.1.5, M.2.2.3 "a symbol": S is the set of symbols that storage holds (Γ, §1.2).  The initial
   symbols are in it, the operations do not leave it, and the symbols a valuation fills in are all of
   it and nothing else *)
Definition symbols (S : val -> Prop) : Prop :=
  (forall x, S (init x)) /\ closed_in p S /\
  (forall n v, Forall S (projs n (fill n v))) /\
  (forall n l, length l = n -> Forall S l -> fill n (enc l) = enc l).

(* where every number is a symbol and fill is the identity *)
Lemma all_symbols : (forall n v, fill n v = v) -> symbols (fun _ => True).
Proof.
  intros F. split; [auto|]. split; [|split; [intros n v; apply Forall_forall; auto|intros n l _ _; apply F]].
  intros c k r _ _. split; [apply Forall_forall; auto|]. intros w l _ _. apply Forall_forall. auto.
Qed.

End Symbols.

(* a well formed programme, with what its valuations fill in: a set of symbols that holds the initial
   ones, that the operations do not leave, and that fill keeps.  With fill the identity it is all
   numbers and this is Programmes.wf *)
Record wf {I0 : Init} (p : prog) : Prop := mkwf {
  wfm : Programmes.wf p;
  wfG : exists G : val -> Prop, (forall x, G (init x)) /\ closed_in p G /\ (forall c k r l, isacc (ins p c k r) = true -> length l = length (icells (ins p c k r)) -> Forall G l ->
                fill (length (icells (ins p c k r))) (enc l) = enc l) }.

Definition wf_fun {I0 : Init} (p : prog) (H : wf p) : forall c k r r', (forall j, j < k -> r j = r' j) ->
  ins p c k r = ins p c k r' /\ ieval (ins p c k r) r = ieval (ins p c k r) r' := wfm p H.
Coercion wf_fun : wf >-> Funclass.
(* every number a symbol: Programmes.wf is enough *)
Lemma wf_id : forall {I0 : Init} p, (forall n v, fill n v = v) -> Programmes.wf p -> wf p.
Proof.
  intros I0 p F W. split; [exact W|]. exists (fun _ => True). split; [auto|]. split; [|intros c k r l _ _ _; apply F].
  intros c k r _ _. split; [apply Forall_forall; auto|]. intros w l _ _. apply Forall_forall. auto.
Qed.

(* no part makes a load assumption or an outcome assumption *)
Definition no_assumption (t : trace) : Prop :=
  forall n x, nth_error t n = Some x -> pcnt x = [] /\ prel x = [].

(* interleavings that start from the initial values *)
Definition ssinit_of (m : cell -> val) : sst := mkSS (fun _ => 0) (fun _ _ => 0) m.
Inductive srunI (p : prog) (m : cell -> val) : list sev -> sst -> Prop :=
| sri0 : srunI p m [] (ssinit_of m)
| sriS : forall l s e s', srunI p m l s -> sstep p s e s' -> srunI p m (l ++ [e]) s'.

(* an access performed by an interleaving is an access of its context under the registers it ends
   with: a step writes only the register of the slot it performs *)
Lemma performed_access : forall p m l g, Programmes.wf p -> srunI p m l g -> forall e, In e l ->
  sk e < sp g (sx e) /\ (forall xs w, sacc e = Some (xs, w) -> isacc (ins p (sx e) (sk e) (sr g (sx e))) = true).
Proof.
  intros p m l g Wf Run. induction Run as [|l s e s' Run IH St]; intros e0 I; [destruct I|].
  assert (Step : sx e = sx e /\ sk e = sp s (sx e) /\ sp s' (sx e) = S (sp s (sx e)) /\
                 (forall c, c <> sx e -> sp s' c = sp s c /\ sr s' c = sr s c) /\
                 (forall j, j <> sp s (sx e) -> sr s' (sx e) j = sr s (sx e) j) /\
                 (forall xs w, sacc e = Some (xs, w) -> isacc (ins p (sx e) (sk e) (sr s (sx e))) = true)).
  { inversion St as [s0 c i H Ac Co|s0 c md xs cnd H Co|s0 c md xs cnd v H Co|s0 c md xs cnd e1 n b H Co ok|s0 c fk0 H|s0 c H];
      subst; cbn [sx sk sacc sp sr];
      (split; [reflexivity|]); (split; [reflexivity|]);
      (split; [unfold upd; rewrite Nat.eqb_refl; reflexivity|]);
      (split; [intros c0 Ne; unfold upd; destruct (Nat.eqb_spec c0 c); [contradiction|split; reflexivity]|]);
      (split; [intros j Ne; try reflexivity; solve [unfold upd; rewrite Nat.eqb_refl; destruct (Nat.eqb j (sp s c)) eqn:Q;
               [apply Nat.eqb_eq in Q; contradiction|reflexivity]]|]);
      intros xs0 w0 A; try discriminate A; rewrite H; reflexivity. }
  destruct Step as (_ & Sk & Sp & Oth & Keep & Acc).
  assert (Same : forall c k, k < sp s c -> ins p c k (sr s' c) = ins p c k (sr s c)).
  { intros c k L. destruct (Nat.eq_dec c (sx e)) as [->|Q]; [|rewrite (proj2 (Oth c Q)); reflexivity].
    apply (Wf (sx e) k). intros j Lj. apply Keep. lia. }
  apply in_app_iff in I. destruct I as [I|[<-|[]]].
  - destruct (IH e0 I) as [L A]. split.
    + destruct (Nat.eq_dec (sx e0) (sx e)) as [Q|Q]; [rewrite Q in *; lia|rewrite (proj1 (Oth _ Q)); exact L].
    + intros xs w E. rewrite (Same _ _ L). exact (A xs w E).
  - split; [lia|]. intros xs w E.
    assert (R : ins p (sx e) (sk e) (sr s' (sx e)) = ins p (sx e) (sk e) (sr s (sx e))).
    { apply (Wf (sx e) (sk e)). intros j Lj. apply Keep. lia. }
    rewrite R. exact (Acc xs w E).
Qed.

(* the interleaving l, ending in g, has the registers and storage of the execution *)
Definition as_interleaving {I0 : Init} (p : prog) (N : nat) (t : trace) (wo : cell -> list wid) : Prop :=
  exists l g, srunI p init l g /\ (forall c, c < length p -> sp g c = N) /\
    (forall c j, c < length p -> j < N -> sr g c j = outreg p N t c j) /\ (forall x, sm g x = outmem t wo x).

(* fully fenced: every access that is evaluated stands between two guard() *)
Definition fencedx (p : prog) : Prop :=
  forall c k r, isacc (ins p c k r) = true -> executes (ins p c k r) r = true -> between_guards p c r k.

(* M.2.6.5 of the specification's annex, over the interleavings from the initial values: two accesses
   of different execution contexts conflict where they name a cell in common and one of them writes;
   they are ordered by guards where a guard() of the first context is performed after the first, and a
   guard() of the second after that guard() and before the second; a race is a pair that conflicts,
   not both immediately between two guard()s, and not ordered by guards.  gsync asks of the two
   guard()s only that the last evaluation of the first is performed no later than that of the second: two
   accesses it leaves unordered are unordered however "performed after" is read of four evaluations
   (Walls.v), so a programme has the fewest races here. *)
(* l: a complete interleaving ending in g *)
Definition race (p : prog) (l : list sev) (g : sst) : Prop :=
  exists i j e1 e2 x xs1 xs2 w1 w2,
    i < j /\ nth_error l i = Some e1 /\ nth_error l j = Some e2 /\
    sx e1 <> sx e2 /\                                          (* of different execution contexts *)
    sacc e1 = Some (xs1, w1) /\ sacc e2 = Some (xs2, w2) /\
    In x xs1 /\ In x xs2 /\ orb w1 w2 = true /\                (* conflict *)
    ~ (between_walls p (sx e1) (sr g (sx e1)) (sk e1) /\
       between_walls p (sx e2) (sr g (sx e2)) (sk e2)) /\
    ~ gsync l i j (sx e1) (sx e2).                             (* not ordered by guards *)

Definition complete_run (p : prog) (N : nat) (m : cell -> val) (l : list sev) (g : sst) : Prop :=
  srunI p m l g /\ forall c, c < length p -> sp g c = N.
Definition race_free (p : prog) (N : nat) (m : cell -> val) : Prop :=
  forall l g, complete_run p N m l g -> ~ race p l g.

(* M.2.6.6 *)
Definition II_race_free_sc : Prop := forall (I0 : Init) p N, wf p -> cellful p -> bounded p N ->
  race_free p N init -> forall t wo, admissible p N t wo -> as_interleaving p N t wo.
