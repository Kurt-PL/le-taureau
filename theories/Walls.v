(* guard() as the four evaluations of a fence with all four ordering properties.  A WALL of a context
   is a slot that holds guard(), or four slots in a row that hold those evaluations.  Races are read
   over walls as M.2.6.5 has it: every evaluation of the first guard() is performed before every one of
   the second.  M.2.6.6 and M.2.6.7 are here for that race (race_free_walls_sc, race_free_walls_text,
   write_back_walls, write_back_walls_text), and with it for a programme whose guard() are one
   evaluation each (race_free_one_sc).  The proof is that of race_free_sc: a race of Statements.v, in
   which two guard()s are in order as soon as their last evaluations are, is a race here. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements.
From LeTaureau Require Certain Unbounded WriteBack Textual.
Import ListNotations.

(* a wall of c whose first slot is k and which has n slots *)
Definition wall (p : prog) (c : nat) (r : regs) (k n : nat) : Prop :=
  (n = 1 /\ ins p c k r = IFn FFull) \/ (n = 4 /\ forall j, j < 4 -> ins p c (k + j) r = IFn (four j)).
(* between two walls, with no evaluation between a wall and the slot *)
Definition between_walls (p : prog) (c : nat) (r : regs) (k : nat) : Prop :=
  (exists i n, i + n <= k /\ wall p c r i n /\ forall j, i + n <= j < k -> ~ evaluated p c r j) /\
  (exists i n, k < i /\ wall p c r i n /\ forall j, k < j < i -> ~ evaluated p c r j).
(* every slot of the wall is performed at a place of l from i up to but not j *)
Definition performed (l : list sev) (c k n i j : nat) : Prop :=
  forall h, h < n -> exists q e, i <= q < j /\ nth_error l q = Some e /\ sx e = c /\ sk e = k + h.
(* ordered by walls: a wall of the first context is performed after the first access, and a wall of
   the second after that wall and before the second access *)
Definition wsync (p : prog) (g : sst) (l : list sev) (i j ci cj : nat) : Prop :=
  exists m k1 n1 k2 n2, wall p ci (sr g ci) k1 n1 /\ wall p cj (sr g cj) k2 n2 /\
    performed l ci k1 n1 i m /\ performed l cj k2 n2 m (S j).
Definition race_walls (p : prog) (l : list sev) (g : sst) : Prop :=
  exists i j e1 e2 x xs1 xs2 w1 w2,
    i < j /\ nth_error l i = Some e1 /\ nth_error l j = Some e2 /\
    sx e1 <> sx e2 /\ sacc e1 = Some (xs1, w1) /\ sacc e2 = Some (xs2, w2) /\
    In x xs1 /\ In x xs2 /\ orb w1 w2 = true /\
    ~ (between_walls p (sx e1) (sr g (sx e1)) (sk e1) /\ between_walls p (sx e2) (sr g (sx e2)) (sk e2)) /\
    ~ wsync p g l i j (sx e1) (sx e2).
Definition race_free_walls (p : prog) (m : cell -> val) : Prop := forall l g, srunI p m l g -> ~ race_walls p l g.

(* ---------- a race of Statements.v is a race here ---------- *)
(* the event of a slot says of it whether it is the last of a wall *)
Lemma sg_isw : forall p m l g, Programmes.wf p -> srunI p m l g -> forall e, In e l ->
  sk e < sp g (sx e) /\ sg e = isw p (sx e) (sr g (sx e)) (sk e).
Proof.
  intros p m l g Wf Run. induction Run as [|l s e s' Run IH St]; intros e0 I; [destruct I|].
  assert (Step : sk e = sp s (sx e) /\ sp s' (sx e) = S (sp s (sx e)) /\
                 (forall c, c <> sx e -> sp s' c = sp s c /\ sr s' c = sr s c) /\
                 (forall j, j <> sp s (sx e) -> sr s' (sx e) j = sr s (sx e) j) /\
                 sg e = isw p (sx e) (sr s (sx e)) (sk e)).
  { inversion St as [s0 c i H Ac Co|s0 c md xs cnd H Co|s0 c md xs cnd v H Co|s0 c md xs cnd e1 n b H Co ok|s0 c fk0 H|s0 c H];
      subst; cbn [sx sk sg sp sr];
      (split; [reflexivity|]);
      (split; [unfold upd; rewrite Nat.eqb_refl; reflexivity|]);
      (split; [intros c0 Ne; unfold upd; destruct (Nat.eqb_spec c0 c); [contradiction|split; reflexivity]|]);
      (split; [intros j Ne; try reflexivity; solve [unfold upd; rewrite Nat.eqb_refl; destruct (Nat.eqb j (sp s c)) eqn:Q;
               [apply Nat.eqb_eq in Q; contradiction|reflexivity]]|]);
      try reflexivity; symmetry; unfold isw; try (rewrite H; reflexivity).
    destruct (ins p c (sp s c) (sr s c)); try discriminate Ac; reflexivity. }
  destruct Step as (Sk & Sp & Oth & Keep & Sg).
  assert (Same : forall c k, k < sp s c \/ (c = sx e /\ k = sp s c) -> isw p c (sr s' c) k = isw p c (sr s c) k).
  { intros c k L. apply isw_ext. intros j Lj. destruct (Nat.eq_dec c (sx e)) as [->|Q]; [|rewrite (proj2 (Oth c Q)); reflexivity].
    apply (Wf (sx e) j). intros h Lh. apply Keep. destruct L as [L|[_ L]]; lia. }
  apply in_app_iff in I. destruct I as [I|[<-|[]]].
  - destruct (IH e0 I) as [L E]. split.
    + destruct (Nat.eq_dec (sx e0) (sx e)) as [Q|Q]; [rewrite Q in *; lia|rewrite (proj1 (Oth _ Q)); exact L].
    + rewrite E. symmetry. apply Same. auto.
  - split; [lia|]. rewrite Sg. symmetry. apply Same. auto.
Qed.
(* a wall, by its last slot *)
Lemma wall_isw : forall p c r k n, wall p c r k n -> isw p c r (k + n - 1) = true /\ wst p c r (k + n - 1) = k /\ 1 <= n.
Proof.
  intros p c r k n [[-> H]|[-> H]].
  - replace (k + 1 - 1) with k by lia. unfold isw, wst. rewrite H. auto.
  - pose proof (H 0 ltac:(lia)) as H0. pose proof (H 1 ltac:(lia)) as H1. pose proof (H 2 ltac:(lia)) as H2.
    pose proof (H 3 ltac:(lia)) as H3. rewrite Nat.add_0_r in H0.
    unfold isw, wst. replace (k + 4 - 1) with (k + 3) by lia. rewrite H3. cbn [four].
    replace (k + 3 - 3) with k by lia. replace (k + 3 - 2) with (k + 1) by lia. replace (k + 3 - 1) with (k + 2) by lia.
    rewrite H0, H1, H2. destruct (Nat.leb_spec 3 (k + 3)); [|lia]. repeat split; lia.
Qed.
Lemma between_last : forall p c r k, between_walls p c r k -> Statements.between_walls p c r k.
Proof.
  intros p c r k [(i & n & L & Wl & A) (i2 & n2 & L2 & Wl2 & B)].
  destruct (wall_isw _ _ _ _ _ Wl) as (E1 & _ & N1). destruct (wall_isw _ _ _ _ _ Wl2) as (E2 & F2 & N2). split.
  - exists (i + n - 1). split; [lia|]. split; [exact E1|]. intros j H. apply A. lia.
  - exists (i2 + n2 - 1). rewrite F2. auto.
Qed.
Lemma wsync_last : forall p m l g i j ci cj, Programmes.wf p -> srunI p m l g -> wsync p g l i j ci cj -> gsync l i j ci cj.
Proof.
  intros p m l g i j ci cj Wf Run (a & k1 & n1 & k2 & n2 & W1 & W2 & P1 & P2).
  destruct (wall_isw _ _ _ _ _ W1) as (E1 & _ & N1). destruct (wall_isw _ _ _ _ _ W2) as (E2 & _ & N2).
  destruct (P1 (n1 - 1) ltac:(lia)) as (q1 & f1 & L1 & H1 & C1 & K1).
  destruct (P2 (n2 - 1) ltac:(lia)) as (q2 & f2 & L2 & H2 & C2 & K2).
  pose proof (proj2 (sg_isw p m l g Wf Run f1 (nth_error_In _ _ H1))) as G1.
  pose proof (proj2 (sg_isw p m l g Wf Run f2 (nth_error_In _ _ H2))) as G2.
  rewrite C1, K1, Nat.add_sub_assoc, E1 in G1 by lia. rewrite C2, K2, Nat.add_sub_assoc, E2 in G2 by lia.
  exists q1, q2, f1, f2. repeat split; auto; lia.
Qed.
Theorem race_race_walls : forall p m l g, Programmes.wf p -> srunI p m l g -> race p l g -> race_walls p l g.
Proof.
  intros p m l g Wf Run (i & j & e1 & e2 & x & x1 & x2 & w1 & w2 & L & H1 & H2 & Ne & S1 & S2 & I1 & I2 & O & Nb & Ns).
  exists i, j, e1, e2, x, x1, x2, w1, w2. do 9 (split; [assumption|]). split.
  - intros [B1 B2]. apply Nb. split; apply between_last; assumption.
  - intros S. apply Ns. exact (wsync_last p m l g i j _ _ Wf Run S).
Qed.
Lemma race_free_walls_all : forall p m, Programmes.wf p -> race_free_walls p m -> Unbounded.race_free_all p m.
Proof. intros p m Wf F l g Run Ra. exact (F l g Run (race_race_walls p m l g Wf Run Ra)). Qed.

(* ---------- M.2.6.6 for programmes that write guard() as the four ---------- *)
Definition II_race_free_walls : Prop := forall (I0 : Init) p N, wf p -> cellful p -> bounded p N ->
  race_free_walls p init -> forall t wo, admissible p N t wo -> as_interleaving p N t wo.

Theorem race_free_walls_sc : II_race_free_walls.
Proof.
  intros I0 p N W Cf Bd F t wo Ad. apply (Unbounded.race_free_sc I0 p N W Cf Bd); [|exact Ad].
  intros l g [Run _]. exact (race_free_walls_all p init (wfm p W) F l g Run).
Qed.
(* the theorem of the annex: the executions of the text, no bound on the slots *)
Theorem race_free_walls_text : forall {I0 : Init} (p : prog) (S0 : val -> Prop) (L0 : list val), symbols p S0 -> (forall v, S0 v -> In v L0) ->
  forall t wo, wf p -> cellful p -> Certain.admissible_text p S0 t wo -> race_free_walls p init ->
  exists N, Unbounded.ends p N t /\ Unbounded.as_interleaving_at p N t wo.
Proof.
  intros I0 p S0 L0 Sy Ls t wo W Cf Ad F.
  exact (Textual.race_free_sc_text p S0 L0 Sy Ls t wo W Cf Ad (race_free_walls_all p init (wfm p W) F)).
Qed.

(* the same where every guard() is one evaluation, FFull: the race as it is read there.  Complete
   interleavings alone are asked *)
Definition race_one (p : prog) (l : list sev) (g : sst) : Prop :=
  exists i j e1 e2 x xs1 xs2 w1 w2,
    i < j /\ nth_error l i = Some e1 /\ nth_error l j = Some e2 /\
    sx e1 <> sx e2 /\ sacc e1 = Some (xs1, w1) /\ sacc e2 = Some (xs2, w2) /\
    In x xs1 /\ In x xs2 /\ orb w1 w2 = true /\
    ~ (between_guards p (sx e1) (sr g (sx e1)) (sk e1) /\ between_guards p (sx e2) (sr g (sx e2)) (sk e2)) /\
    ~ (exists i' j' f1 f2, i <= i' /\ i' <= j' /\ j' <= j /\ nth_error l i' = Some f1 /\ nth_error l j' = Some f2 /\
         sx f1 = sx e1 /\ sx f2 = sx e2 /\ ins p (sx f1) (sk f1) (sr g (sx f1)) = IFn FFull /\
         ins p (sx f2) (sk f2) (sr g (sx f2)) = IFn FFull).
Lemma race_race_one : forall p m l g, Programmes.wf p -> srunI p m l g -> race p l g -> race_one p l g.
Proof.
  intros p m l g Wf Run (i & j & e1 & e2 & x & x1 & x2 & w1 & w2 & L & H1 & H2 & Ne & S1 & S2 & I1 & I2 & O & Nb & Ns).
  exists i, j, e1, e2, x, x1, x2, w1, w2. do 9 (split; [assumption|]). split.
  - intros [B1 B2]. apply Nb. split; apply between_guards_walls; assumption.
  - intros (i' & j' & f1 & f2 & L1 & L2 & L3 & N1 & N2 & C1 & C2 & G1 & G2). apply Ns.
    exists i', j', f1, f2. do 5 (split; [assumption|]).
    split; [rewrite (proj2 (sg_isw p m l g Wf Run f1 (nth_error_In _ _ N1))); exact (proj1 (isw_one _ _ _ _ G1))|].
    split; [rewrite (proj2 (sg_isw p m l g Wf Run f2 (nth_error_In _ _ N2))); exact (proj1 (isw_one _ _ _ _ G2))|auto].
Qed.
Theorem race_free_one_sc : forall (I0 : Init) p N, wf p -> cellful p -> bounded p N ->
  (forall l g, complete_run p N init l g -> ~ race_one p l g) ->
  forall t wo, admissible p N t wo -> as_interleaving p N t wo.
Proof.
  intros I0 p N W Cf Bd F t wo Ad. apply (Unbounded.race_free_sc I0 p N W Cf Bd); [|exact Ad].
  intros l g Cr Ra. exact (F l g Cr (race_race_one p init l g (wfm p W) (proj1 Cr) Ra)).
Qed.

(* M.2.6.7 asks nothing more of walls than M.2.6.6 does: an execution that has the registers and
   storage of an interleaving has one beside it, with the same result, in which no failing compare
   and swap stores.  An interleaving is admissible whatever fences its programme is written with *)
Theorem write_back_of_interleaving : forall {I0 : Init} p N t wo, wf p -> cellful p -> bounded p N ->
  as_interleaving p N t wo ->
  exists t' wo', admissible p N t' wo' /\ no_assumption t' /\
    (forall n q xs vs l, nth_error t' n = Some q -> pkd q <> KCs xs vs l false) /\
    (forall c j, c < length p -> j < N -> outreg p N t' c j = outreg p N t c j) /\
    (forall x, outmem t' wo' x = outmem t wo x).
Proof.
  intros I0 p N t wo W Cf Bd (l & g & R & Sp & Sr & Sm).
  assert (Over : forall c k, c < length p -> N <= k -> ins p c k (sr g c) = INop).
  { intros c k _ Lk. apply Bd. exact Lk. }
  destruct (WriteBack.interleaving_admitted p N W Cf l g R Sp Over) as (t' & wo' & Ad & Na & _ & Nb & Sr' & Sm' & _).
  exists t', wo'. split; [exact Ad|]. split; [exact Na|]. split; [exact Nb|]. split.
  - intros c j L Lj. rewrite <- (Sr' c j L Lj). exact (Sr c j L Lj).
  - intros x. rewrite <- (Sm' x). apply Sm.
Qed.
Theorem write_back_walls : forall (I0 : Init) p N, wf p -> cellful p -> bounded p N -> race_free_walls p init ->
  forall t wo, admissible p N t wo ->
  exists t' wo', admissible p N t' wo' /\ no_assumption t' /\
    (forall n q xs vs l, nth_error t' n = Some q -> pkd q <> KCs xs vs l false) /\
    (forall c j, c < length p -> j < N -> outreg p N t' c j = outreg p N t c j) /\
    (forall x, outmem t' wo' x = outmem t wo x).
Proof.
  intros I0 p N W Cf Bd F t wo Ad. apply write_back_of_interleaving; auto. exact (race_free_walls_sc I0 p N W Cf Bd F t wo Ad).
Qed.

Theorem write_back_walls_text : forall {I0 : Init} (p : prog) (S0 : val -> Prop) (L0 : list val), symbols p S0 -> (forall v, S0 v -> In v L0) ->
  forall t wo, wf p -> cellful p -> race_free_walls p init -> Certain.admissible_text p S0 t wo ->
  exists N t' wo', Unbounded.ends p N t /\ Certain.admissible_text p S0 t' wo' /\ no_assumption t' /\ Unbounded.ends p N t' /\
    (forall n q xs vs l, nth_error t' n = Some q -> pkd q <> KCs xs vs l false) /\
    (forall c j, c < length p -> j < N -> outreg p N t' c j = outreg p N t c j) /\
    (forall x, outmem t' wo' x = outmem t wo x).
Proof.
  intros I0 p S0 L0 Sy Ls t wo W Cf F Ad.
  exact (Textual.write_back_text p S0 L0 Sy Ls t wo W Cf (race_free_walls_all p init (wfm p W) F) Ad).
Qed.

(* a programme each of whose accesses is between walls has no race, however it is performed *)
Theorem walled_race_free : forall p m, Programmes.wf p ->
  (forall c k r, isacc (ins p c k r) = true -> between_walls p c r k) -> race_free_walls p m.
Proof.
  intros p m Wf B l g Run (i & j & e1 & e2 & x & x1 & x2 & w1 & w2 & _ & H1 & H2 & _ & S1 & S2 & _ & _ & _ & Nb & _).
  apply Nb. split; apply B.
  - exact (proj2 (performed_access p m l g Wf Run e1 (nth_error_In _ _ H1)) x1 w1 S1).
  - exact (proj2 (performed_access p m l g Wf Run e2 (nth_error_In _ _ H2)) x2 w2 S2).
Qed.

(* ---------- examples: the programmes written with the four ---------- *)
Definition W4 (j : nat) : instr := IFn (four j).
Definition stv (x v : nat) : instr := ISt ty0 [x] (fun _ => true) (fun _ => v).
Definition ldv (x : nat) : instr := ILd ty0 [x] (fun _ => true).
Definition of_list (l : list instr) : nat -> regs -> instr := fun k _ => nth k l INop.
Definition fenced_one (a : instr) : list instr := [W4 0; W4 1; W4 2; W4 3; a].
Definition close : list instr := [W4 0; W4 1; W4 2; W4 3].
(* a; guard(); b between two more, each guard() written as the four *)
Definition two (a b : instr) : nat -> regs -> instr := of_list (fenced_one a ++ fenced_one b ++ close).
Definition sb : prog := [two (stv 0 1) (ldv 1); two (stv 1 1) (ldv 0)].
Definition ww : prog := [two (stv 0 1) (stv 1 2); two (stv 1 1) (stv 0 2)].

Lemma two_between : forall a b c r k, isacc a = true -> isacc b = true ->
  isacc (two a b k r) = true -> forall p, (forall j, ins p c j r = two a b j r) -> between_walls p c r k.
Proof.
  intros a b c r k Aa Ab Ac p E.
  assert (K : k = 4 \/ k = 9).
  { unfold two, of_list, fenced_one, close in Ac. cbn [app] in Ac.
    do 14 (destruct k as [|k]; [cbn in Ac; try discriminate Ac; auto|]). destruct k; discriminate Ac. }
  assert (Wl : forall i, i = 0 \/ i = 5 \/ i = 10 -> wall p c r i 4).
  { intros i Hi. right. split; [reflexivity|]. intros j Lj. rewrite E.
    destruct Hi as [->|[->| ->]]; do 4 (destruct j as [|j]; [reflexivity|]); lia. }
  destruct K as [->| ->]; split.
  - exists 0, 4. split; [lia|]. split; [apply Wl; auto|]. intros j H. lia.
  - exists 5, 4. split; [lia|]. split; [apply Wl; auto|]. intros j H. lia.
  - exists 5, 4. split; [lia|]. split; [apply Wl; auto|]. intros j H. lia.
  - exists 10, 4. split; [lia|]. split; [apply Wl; auto|]. intros j H. lia.
Qed.
(* an instruction that reads no register *)
Definition closed_instr (i : instr) : Prop := forall r r', ieval i r = ieval i r'.
Lemma closed_ld : forall x, closed_instr (ldv x).
Proof. intros x r r'. reflexivity. Qed.
Lemma closed_st : forall x v, closed_instr (stv x v).
Proof. intros x v r r'. reflexivity. Qed.
Lemma two_closed : forall a b k r r', closed_instr a -> closed_instr b -> ieval (two a b k r) r = ieval (two a b k r) r'.
Proof.
  intros a b k r r' Ca Cb. unfold two, of_list. destruct (nth_in_or_default k (fenced_one a ++ fenced_one b ++ close) INop) as [I| ->]; [|reflexivity].
  unfold fenced_one, close in I |- *. cbn [app In] in I |- *.
  repeat match type of I with _ \/ _ => destruct I as [I|I] | False => destruct I end;
    rewrite <- I; try reflexivity; first [apply Ca|apply Cb].
Qed.
Lemma two_race_free : forall a b c d m, isacc a = true -> isacc b = true -> isacc c = true -> isacc d = true ->
  closed_instr a -> closed_instr b -> closed_instr c -> closed_instr d -> race_free_walls [two a b; two c d] m.
Proof.
  intros a b c d m Ha Hb Hc Hd Ca Cb Cc Cd. apply walled_race_free.
  { intros c0 k r r' _. split; [destruct c0 as [|[|[|c1]]]; reflexivity|].
    destruct c0 as [|[|c0]].
    - exact (two_closed a b k r r' Ca Cb).
    - exact (two_closed c d k r r' Cc Cd).
    - unfold ins, code. cbn [nth]. destruct c0; reflexivity. }
  intros c0 k r Ac. destruct c0 as [|[|c0]].
  - apply (two_between a b 0 r k Ha Hb Ac). reflexivity.
  - apply (two_between c d 1 r k Hc Hd Ac). reflexivity.
  - unfold ins, code in Ac. cbn [nth] in Ac. destruct c0; discriminate Ac.
Qed.
Theorem sb_race_free : forall m, race_free_walls sb m.
Proof. intros m. apply two_race_free; try reflexivity; first [apply closed_st|apply closed_ld]. Qed.
Theorem ww_race_free : forall m, race_free_walls ww m.
Proof. intros m. apply two_race_free; try reflexivity; first [apply closed_st|apply closed_ld]. Qed.

(* the lock of §8.4 of the specification, one round, the counter a plain store, every guard() written
   as the four: lock is cell 0, count cell 1 *)
Definition lk4 : nat -> regs -> instr := fun k r => match k with
  | 4 => ICas ty0 [0] (fun _ => true) (fun _ => onerep 0) (fun _ => 1)
  | 9 => if vok (r 4) then stv 1 1 else INop
  | 14 => if vok (r 4) then stv 0 0 else INop
  | _ => nth k (close ++ [INop] ++ close ++ [INop] ++ close ++ [INop] ++ close) INop
  end.
Definition lock4 : prog := [lk4; lk4].
Theorem lock4_race_free : forall m, race_free_walls lock4 m.
Proof.
  intros m. apply walled_race_free.
  - intros c k r r' H.
    assert (E : ins lock4 c k r = ins lock4 c k r' /\ forall a b, ieval a r = ieval b r -> True) by
      (split; [|auto]; unfold ins, code, lock4; destruct c as [|[|[|c]]]; cbn [nth]; try reflexivity;
       unfold lk4; do 15 (destruct k as [|k]; [try reflexivity; rewrite (H 4) by lia; reflexivity|]); reflexivity).
    split; [exact (proj1 E)|]. rewrite (proj1 E). unfold ins, code, lock4.
    destruct c as [|[|[|c]]]; cbn [nth]; try reflexivity;
      unfold lk4; do 15 (destruct k as [|k]; [try reflexivity; destruct (vok (r' 4)); reflexivity|]);
      do 8 (destruct k as [|k]; [reflexivity|]); reflexivity.
  - intros c k r Ac.
    assert (Lk : forall c0, (c0 = 0 \/ c0 = 1) -> isacc (lk4 k r) = true -> between_walls lock4 c0 r k).
    { intros c0 Hc A.
      assert (E : forall j, ins lock4 c0 j r = lk4 j r) by (destruct Hc as [->| ->]; reflexivity).
      assert (K : k = 4 \/ k = 9 \/ k = 14).
      { unfold lk4 in A. do 19 (destruct k as [|k]; [cbn in A; try discriminate A; auto|]). destruct k; discriminate A. }
      assert (Wl : forall i, i = 0 \/ i = 5 \/ i = 10 \/ i = 15 -> wall lock4 c0 r i 4).
      { intros i Hi. right. split; [reflexivity|]. intros j Lj. rewrite E.
        destruct Hi as [->|[->|[->| ->]]]; do 4 (destruct j as [|j]; [reflexivity|]); lia. }
      destruct K as [->|[->| ->]]; split.
      - exists 0, 4. split; [lia|]. split; [apply Wl; auto|]. intros j H. lia.
      - exists 5, 4. split; [lia|]. split; [apply Wl; auto|]. intros j H. lia.
      - exists 5, 4. split; [lia|]. split; [apply Wl; auto|]. intros j H. lia.
      - exists 10, 4. split; [lia|]. split; [apply Wl; auto 6|]. intros j H. lia.
      - exists 10, 4. split; [lia|]. split; [apply Wl; auto 6|]. intros j H. lia.
      - exists 15, 4. split; [lia|]. split; [apply Wl; auto 6|]. intros j H. lia. }
    destruct c as [|[|c]]; [apply Lk; auto|apply Lk; auto|].
    unfold ins, code, lock4 in Ac. destruct c; discriminate Ac.
Qed.

(* so every execution of the lock is an interleaving, whatever parts of its guard()s happen early *)
Lemma lock4_wf : Programmes.wf lock4.
Proof.
  intros c k r r' H.
  assert (E : ins lock4 c k r = ins lock4 c k r').
  { unfold ins, code, lock4. destruct c as [|[|[|c]]]; cbn [nth]; try reflexivity;
      unfold lk4; do 15 (destruct k as [|k]; [try reflexivity; rewrite (H 4) by lia; reflexivity|]); reflexivity. }
  split; [exact E|]. rewrite E. unfold ins, code, lock4.
  destruct c as [|[|[|c]]]; cbn [nth]; try reflexivity;
    unfold lk4; do 15 (destruct k as [|k]; [try reflexivity; destruct (vok (r' 4)); reflexivity|]);
    do 8 (destruct k as [|k]; [reflexivity|]); reflexivity.
Qed.
Lemma lock4_cellful : cellful lock4.
Proof.
  intros c k r. unfold ins, code, lock4. destruct c as [|[|[|c]]]; cbn [nth]; try discriminate;
    unfold lk4; do 15 (destruct k as [|k]; [try discriminate; try (destruct (vok (r 4)); discriminate)|]);
    do 8 (destruct k as [|k]; [discriminate|]); discriminate.
Qed.
Lemma lock4_bounded : bounded lock4 19.
Proof.
  intros c k r L. unfold ins, code, lock4. do 19 (destruct k as [|k]; [lia|]).
  destruct c as [|[|[|c]]]; cbn [nth]; try reflexivity; unfold lk4; cbn; destruct k; reflexivity.
Qed.
Theorem lock4_sc : forall {I0 : Init}, (forall n v, fill n v = v) ->
  forall t wo, admissible lock4 19 t wo -> as_interleaving lock4 19 t wo.
Proof.
  intros I0 Fi t wo Ad. apply (race_free_walls_sc I0 lock4 19); [exact (wf_id lock4 Fi lock4_wf)|exact lock4_cellful| | |exact Ad].
  - exact lock4_bounded.
  - exact (lock4_race_free init).
Qed.

(* and the control: without the walls there is a race *)
Definition bare : prog := [of_list [stv 0 1]; of_list [ldv 0]].
Theorem bare_races : exists l g, srunI bare (fun _ => 0) l g /\ race_walls bare l g.
Proof.
  pose (s0 := ssinit_of (fun _ => 0)).
  assert (A : sstep bare s0 (mkE 0 0 (Some ([0], true)) false)
                (mkSS (upd (sp s0) 0 1) (sr s0) (mupd (sm s0) [0] [1]))).
  { exact (ss_st bare s0 0 ty0 [0] (fun _ => true) (fun _ => 1) eq_refl eq_refl). }
  set (s1 := mkSS (upd (sp s0) 0 1) (sr s0) (mupd (sm s0) [0] [1])) in *.
  assert (B : sstep bare s1 (mkE 1 0 (Some ([0], false)) false)
                (mkSS (upd (sp s1) 1 1) (upd (sr s1) 1 (upd (sr s1 1) 0 (enc [sm s1 0]))) (sm s1))).
  { exact (ss_ld bare s1 1 ty0 [0] (fun _ => true) eq_refl eq_refl). }
  pose proof (sriS bare _ _ _ _ _ (sriS bare (fun _ => 0) [] _ _ _ (sri0 _ _) A) B) as Run.
  eexists. eexists. split; [exact Run|].
  exists 0, 1. do 2 eexists. exists 0. do 4 eexists.
  split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|].
  split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [left; reflexivity|].
  split; [reflexivity|]. split.
  - intros [[(i & n & L & Wl & _) _] _]. cbn [sk] in L. destruct Wl as [[-> _]|[-> _]]; lia.
  - intros (m & k1 & n1 & k2 & n2 & Wl & _). cbn [sx] in Wl. destruct Wl as [[_ H]|[-> H]].
    + unfold ins, code in H. cbn in H. destruct k1 as [|[|k1]]; discriminate H.
    + specialize (H 0 ltac:(lia)). rewrite Nat.add_0_r in H. unfold ins, code in H. cbn in H.
      destruct k1 as [|[|k1]]; discriminate H.
Qed.
