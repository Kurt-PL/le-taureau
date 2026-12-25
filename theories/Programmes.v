(* Programmes, fences, ties between instructions, and the interleaving machine. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From Stdlib Require Arith.Cantor.
Import ListNotations.

Definition val := nat.
Definition cell := nat.
Definition regs := nat -> val.
(* the type that a load or a store names; 2.3.4 makes it an operand of the parts.  Nothing is used of a
   type but whether two are the same (2.3.1 "alike"); ty0 is one of them.  A joint access names one *)
Definition atype := nat.
Definition ty0 : atype := 0.
(* fences: guard() (tied to everything), and the four atoms. FLl relays loads
   (earlier loads before later loads), FSs relays stores, FLs withholds stores
   (earlier loads before later stores), FSl withholds loads (earlier stores
   before later loads). A fence with several atoms is its atoms as
   independent slots, untied to each other. *)
(* FNone o: an evaluation that accesses nothing and is no fence (a literal, an operator, an access of no
   cell, the entry of a context with its signal, its last return).  o is the code of its operation,
   its operand values and whether it is a σ operation, which is all 2.3.1 "alike" asks.  It is in
   this type because, like a fence, it is a part with no cell; it has no ordering property *)
(* FW p: the evaluation for the property p of a fence that also withholds loads *)
Inductive fk := FLl | FSs | FLs | FSl | FFull | FNone (o : nat) | FW (p : fk).
Definition strip_fk (f : fk) : fk := match f with FW FLl => FLl | FW FSs => FSs | FW FLs => FLs | _ => f end.
Definition withholds (f : fk) : bool := match f with FSl | FW _ => true | _ => false end.
(* an access covers a list of cells; one cell is the list of one.  a: the type it names, of which the
   sequential execution (sstep) makes no use *)
Inductive instr :=
| ILd (m : atype) (xs : list cell) (c : regs -> bool)
| ISt (m : atype) (xs : list cell) (c : regs -> bool) (v : regs -> val)
| ICas (m : atype) (xs : list cell) (c : regs -> bool) (e n : regs -> val)
| IFn (f : fk)
| INop.
Definition prog := list (nat -> regs -> instr).
Definition code (p : prog) (c : nat) : nat -> regs -> instr := nth c p (fun _ _ => INop).
Definition ins (p : prog) (c k : nat) (r : regs) : instr := code p c k r.
(* the cells an access covers, each once *)
Definition dd (xs : list cell) : list cell := nodup Nat.eq_dec xs.
Definition icells (i : instr) : list cell :=
  match i with
  | ILd _ xs _ | ISt _ xs _ _ | ICas _ xs _ _ _ => dd xs
  | IFn _ | INop => []
  end.
Definition isacc (i : instr) : bool :=
  match i with ILd _ _ _ | ISt _ _ _ _ | ICas _ _ _ _ _ => true | _ => false end.
Definition is_load (i : instr) : bool :=
  match i with ILd _ _ _ | ICas _ _ _ _ _ => true | _ => false end.
Definition is_store (i : instr) : bool :=
  match i with ISt _ _ _ _ | ICas _ _ _ _ _ => true | _ => false end.
Definition is_cas (i : instr) : bool := match i with ICas _ _ _ _ _ => true | _ => false end.
(* the instruction tied to everything: guard() *)
Definition gop (i : instr) : bool :=
  match i with IFn FFull => true | _ => false end.
(* the same atom, as two fence instructions *)
Definition strip (i : instr) : instr := match i with IFn f => IFn (strip_fk f) | _ => i end.
Definition sameatom (a b : instr) : bool :=
  match a, b with
  | IFn FLl, IFn FLl | IFn FSs, IFn FSs | IFn FLs, IFn FLs | IFn FSl, IFn FSl => true
  | _, _ => false
  end.
(* the tie between an earlier instruction a and a later instruction b: a
   common cell; guard(); an access and an atom that
   orders it (a load before ll or ls, a store before ss or sl; ll or sl
   before a load, ss or ls before a store); two fences of the same atom *)
Definition tied0 (a b : instr) : Prop :=
  (exists x, In x (icells a) /\ In x (icells b))
  \/ gop a = true \/ gop b = true
  \/ (is_load a = true /\ (b = IFn FLl \/ b = IFn FLs))
  \/ (is_store a = true /\ (b = IFn FSs \/ b = IFn FSl))
  \/ ((a = IFn FLl \/ a = IFn FSl) /\ is_load b = true)
  \/ ((a = IFn FSs \/ a = IFn FLs) /\ is_store b = true)
  \/ sameatom a b = true.
(* a property of a fence with withholds loads ties as the property alone does *)
Definition tied (a b : instr) : Prop := tied0 (strip a) (strip b).
(* the ties by role, so that proofs name the rule they use *)
Lemma tied_cell : forall a b x, In x (icells a) -> In x (icells b) -> tied a b.
Proof. intros a b x A B. left. exists x. destruct a, b; auto. Qed.
Lemma tied_gop_l : forall a b, gop a = true -> tied a b.
Proof. intros a b G. right; left. destruct a as [| | |[]|]; try discriminate G. reflexivity. Qed.
Definition ieval (i : instr) (r : regs) : bool * val * val :=
  match i with
  | ILd _ _ c => (c r, 0, 0)
  | ISt _ _ c v => (c r, v r, 0)
  | ICas _ _ c e n => (c r, e r, n r)
  | IFn _ | INop => (true, 0, 0)
  end.
Definition icond (i : instr) (r : regs) : bool := fst (fst (ieval i r)).
(* an instruction that comes: an access whose condition holds, or any other *)
Definition executes (i : instr) (r : regs) : bool :=
  if isacc i then icond i r else true.
(* the result of a compare and swap is a verdict (Kurt specification, §8.6): a success bit and the
   value read, in one register value *)
Definition vd (b : bool) (v : val) : val := Nat.b2n b + 2 * v.
Definition vok (a : val) : bool := Nat.odd a.
Definition vv (a : val) : val := Nat.div2 a.
Lemma vok_vd : forall b v, vok (vd b v) = b.
Proof.
  intros [] v; unfold vok, vd; simpl Nat.b2n.
  - rewrite Nat.add_1_l, Nat.odd_succ, Nat.even_mul. reflexivity.
  - rewrite Nat.add_0_l, <- Nat.negb_even, Nat.even_mul. reflexivity.
Qed.
Lemma vv_vd : forall b v, vv (vd b v) = v.
Proof.
  intros [] v; unfold vv, vd; simpl Nat.b2n.
  - rewrite Nat.add_1_l. apply Nat.div2_succ_double.
  - rewrite Nat.add_0_l. apply Nat.div2_double.
Qed.
(* the register of an access that read v: a CAS's is its verdict *)
Definition areg (i : instr) (w : bool) (v : val) : val := match i with ICas _ _ _ _ _ => vd w v | _ => v end.
(* a value of several cells is one value: enc packs the cells' values,
   projs unpacks them, exactly (Cantor pairing: a bijection between lists of
   a given length and values); for one cell both are the identity *)
Fixpoint enc (l : list val) : val :=
  match l with [] => 0 | [v] => v | v :: r => Cantor.to_nat (v, enc r) end.
Fixpoint projs (n : nat) (V : val) : list val :=
  match n with 0 => [] | S 0 => [V] | S n' => fst (Cantor.of_nat V) :: projs n' (snd (Cantor.of_nat V)) end.
Lemma projs_length : forall n V, length (projs n V) = n.
Proof. induction n as [|[|n] IH]; intros V; simpl; auto. f_equal. apply IH. Qed.
Lemma projs_enc : forall vs, vs <> [] -> projs (length vs) (enc vs) = vs.
Proof.
  induction vs as [|v [|w r] IH]; intros N; [congruence|reflexivity|].
  change (projs (S (length (w :: r))) (Cantor.to_nat (v, enc (w :: r))) = v :: w :: r).
  cbn [projs length]. rewrite Cantor.cancel_of_to. simpl. f_equal. apply IH. discriminate.
Qed.
Lemma enc_projs : forall n V, 1 <= n -> enc (projs n V) = V.
Proof.
  induction n as [|[|n] IH]; intros V L; [lia|reflexivity|].
  change (projs (S (S n)) V) with (fst (Cantor.of_nat V) :: projs (S n) (snd (Cantor.of_nat V))).
  destruct (Cantor.of_nat V) as [a b] eqn:E. cbn [fst snd].
  assert (Ne : projs (S n) b <> []) by (destruct n; simpl; discriminate).
  destruct (projs (S n) b) as [|y l] eqn:P; [congruence|].
  change (Cantor.to_nat (a, enc (y :: l)) = V). rewrite <- P, IH by lia.
  transitivity (Cantor.to_nat (Cantor.of_nat V)); [rewrite E; reflexivity|apply Cantor.cancel_to_of].
Qed.
(* the value of cell x among the cells xs with values vs *)
Fixpoint cval (xs : list cell) (vs : list val) (x : cell) : val :=
  match xs, vs with
  | y :: xs', v :: vs' => if Nat.eqb x y then v else cval xs' vs' x
  | _, _ => 0
  end.
(* 8.6, 05.md: the condition of a compare and swap is on the VALUE its load part observes, and
   several Γ sequences can represent one value.  The expected operand of the model is the code V of
   a value: which sequences (each packed by enc) represent it, any finite list, none included *)
Definition reps (V : val) : list val := let (n, c) := Cantor.of_nat V in projs n c.
Definition vcode (l : list val) : val := Cantor.to_nat (length l, enc l).
Definition onerep (v : val) : val := vcode [v].       (* a value that one sequence represents *)
Definition represents (V u : val) : bool := existsb (Nat.eqb u) (reps V).
(* the expected operand ex and the symbols sy the load part observed, cell by cell *)
Definition fits_exp (ex sy : list val) : bool := represents (enc ex) (enc sy).
Lemma reps_code : forall l, reps (vcode l) = l.
Proof.
  intros l. unfold reps, vcode. rewrite Cantor.cancel_of_to.
  destruct l as [|v l]; [reflexivity|]. apply projs_enc. discriminate.
Qed.
Lemma represents_code : forall l u, represents (vcode l) u = true <-> In u l.
Proof.
  intros l u. unfold represents. rewrite reps_code, existsb_exists. split.
  - intros (x & I & E). apply Nat.eqb_eq in E. subst. exact I.
  - intros I. exists u. split; [exact I|apply Nat.eqb_refl].
Qed.
Definition upd {A} (f : nat -> A) (k : nat) (v : A) : nat -> A :=
  fun k' => if Nat.eqb k' k then v else f k'.
(* ---------- decidable tie ---------- *)
Fixpoint fk_eqb (f g : fk) {struct f} : bool :=
  match f, g with
  | FLl, FLl | FSs, FSs | FLs, FLs | FSl, FSl | FFull, FFull => true
  | FNone a, FNone b => Nat.eqb a b
  | FW a, FW b => fk_eqb a b
  | _, _ => false
  end.
Definition isfn (f : fk) (i : instr) : bool :=
  match i with IFn g => fk_eqb g f | _ => false end.
Definition meetb (xs ys : list cell) : bool := existsb (fun x => existsb (Nat.eqb x) ys) xs.
Lemma meetb_spec : forall xs ys, meetb xs ys = true <-> exists x, In x xs /\ In x ys.
Proof.
  intros xs ys. unfold meetb. rewrite existsb_exists. split.
  - intros (x & I & E). apply existsb_exists in E. destruct E as (y & J & Q). apply Nat.eqb_eq in Q. subst. eauto.
  - intros (x & I & J). exists x. split; auto. apply existsb_exists. exists x. split; auto. apply Nat.eqb_refl.
Qed.
Definition tiedb0 (a b : instr) : bool :=
  meetb (icells a) (icells b)
  || gop a || gop b
  || (is_load a && (isfn FLl b || isfn FLs b)) || (is_store a && (isfn FSs b || isfn FSl b))
  || ((isfn FLl a || isfn FSl a) && is_load b) || ((isfn FSs a || isfn FLs a) && is_store b)
  || sameatom a b.
Definition tiedb (a b : instr) : bool := tiedb0 (strip a) (strip b).
Lemma fk_eqb_eq : forall f g, fk_eqb f g = true <-> f = g.
Proof.
  induction f as [| | | | |a|p IH]; intros [| | | | |b|q]; simpl; split; intros H; try discriminate; try reflexivity; try (inversion H; fail).
  - apply Nat.eqb_eq in H. congruence.
  - injection H as ->. apply Nat.eqb_refl.
  - apply IH in H. congruence.
  - injection H as ->. apply IH. reflexivity.
Qed.
Lemma isfn_eq : forall f i, isfn f i = true <-> i = IFn f.
Proof.
  intros f [m x c|m x c v|m x c e n|g|]; simpl; split; intros H; try discriminate; try (inversion H; fail).
  - apply fk_eqb_eq in H. subst. reflexivity.
  - injection H as ->. apply fk_eqb_eq. reflexivity.
Qed.
Lemma tied_b : forall a b, tied a b -> tiedb a b = true.
Proof.
  intros a b H. unfold tied in H. unfold tiedb. revert H. generalize (strip a) (strip b). clear a b. intros a b H. unfold tiedb0. repeat rewrite orb_true_iff. repeat rewrite andb_true_iff.
  repeat rewrite orb_true_iff. rewrite !isfn_eq.
  destruct H as [M|[H|[H|[H|[H|[H|[H|H]]]]]]]; [apply meetb_spec in M|..]; tauto.
Qed.
Lemma tiedb_gop_r : forall a b, gop b = true -> tiedb a b = true.
Proof.
  intros a b G. destruct b as [| | |[]|]; try discriminate G. unfold tiedb, tiedb0. cbn [strip strip_fk gop].
  rewrite !orb_true_r. reflexivity.
Qed.
Lemma tiedb_gop_l : forall a b, gop a = true -> tiedb a b = true.
Proof. intros a b G. apply tied_b. unfold tied. apply tied_gop_l. destruct a as [| | |[]|]; try discriminate G. reflexivity. Qed.
Lemma tiedb_cells : forall a b x, In x (icells a) -> In x (icells b) -> tiedb a b = true.
Proof. intros a b x A B. apply tied_b. exact (tied_cell a b x A B). Qed.
Lemma untied_b : forall a b, tiedb a b = false -> ~ tied a b.
Proof. intros a b H T. apply tied_b in T. congruence. Qed.
(* ---------- decidable forms ---------- *)
Fixpoint lst_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && lst_eqb a' b'
  | _, _ => false
  end.
Definition fin (p : prog) (n : nat -> nat) : Prop := forall c k r, n c <= k -> ins p c k r = INop.
(* ---------- sequential executions (interleavings) ---------- *)
Record sst := mkSS { sp : nat -> nat; sr : nat -> regs; sm : cell -> val }.
(* guard() is a fence with all four ordering properties, one evaluation for each.  A WALL is guard() as the
   programme writes it: the four evaluations in the order of 2.3.2, in four slots in a row, or the one
   slot that holds FFull.  isw p c r k: slot k is the last slot of a wall of c *)
Definition four (j : nat) : fk := match j with 0 => FW FLl | 1 => FW FSs | 2 => FW FLs | _ => FSl end.
Definition isw (p : prog) (c : nat) (r : regs) (k : nat) : bool :=
  match ins p c k r with
  | IFn FFull => true
  | IFn FSl => Nat.leb 3 k && isfn (four 0) (ins p c (k - 3) r) && isfn (four 1) (ins p c (k - 2) r)
               && isfn (four 2) (ins p c (k - 1) r)
  | _ => false
  end.
(* its first slot *)
Definition wst (p : prog) (c : nat) (r : regs) (k : nat) : nat :=
  match ins p c k r with IFn FFull => k | _ => k - 3 end.
Lemma isw_cases : forall p c r k, isw p c r k = true ->
  (ins p c k r = IFn FFull /\ wst p c r k = k) \/
  (3 <= k /\ wst p c r k = k - 3 /\ ins p c (k - 3) r = IFn (four 0) /\ ins p c (k - 2) r = IFn (four 1) /\
   ins p c (k - 1) r = IFn (four 2) /\ ins p c k r = IFn (four 3)).
Proof.
  intros p c r k H. unfold isw in H. unfold wst. destruct (ins p c k r) as [| | |[]|] eqn:E; try discriminate H; [right|left; auto].
  rewrite !andb_true_iff, !isfn_eq in H. destruct H as [[[L A] B] C]. apply Nat.leb_le in L. auto 10.
Qed.
Lemma isw_fn : forall p c r k, isw p c r k = true -> ins p c k r = IFn FFull \/ ins p c k r = IFn FSl.
Proof. intros p c r k H. destruct (isw_cases p c r k H) as [[H1 _]|(_ & _ & _ & _ & _ & H1)]; auto. Qed.
Lemma wst_le : forall p c r k, wst p c r k <= k.
Proof. intros p c r k. unfold wst. destruct (ins p c k r) as [| | |[]|]; lia. Qed.
(* every slot of a wall holds a fence *)
Lemma wall_fn : forall p c r k j, isw p c r k = true -> wst p c r k <= j <= k -> exists f, ins p c j r = IFn f.
Proof.
  intros p c r k j H L. destruct (isw_cases p c r k H) as [[E Q]|(L3 & Q & E0 & E1 & E2 & E3)]; rewrite Q in L.
  - assert (j = k) by lia. subst. eauto.
  - assert (C : j = k - 3 \/ j = k - 2 \/ j = k - 1 \/ j = k) by lia. destruct C as [->|[->|[->| ->]]]; eauto.
Qed.
(* a wall is a matter of the registers below its last slot *)
Lemma isw_ext : forall p c r r' k, (forall j, j <= k -> ins p c j r = ins p c j r') ->
  isw p c r k = isw p c r' k /\ wst p c r k = wst p c r' k.
Proof.
  intros p c r r' k H. unfold isw, wst. rewrite (H k), (H (k - 3)), (H (k - 2)), (H (k - 1)) by lia. auto.
Qed.
(* sacc: cells, whether it writes; sg: the last slot of guard(), which is over with it *)
Record sev := mkE { sx : nat; sk : nat; sacc : option (list cell * bool); sg : bool }.
(* the memory with the cells xs set to the values vs *)
Definition mupd (m : cell -> val) (xs : list cell) (vs : list val) : cell -> val :=
  fun y => if existsb (Nat.eqb y) xs then cval xs vs y else m y.
Inductive sstep (p : prog) : sst -> sev -> sst -> Prop :=
| ss_skip : forall s c i, ins p c (sp s c) (sr s c) = i -> isacc i = true ->
    icond i (sr s c) = false ->
    sstep p s (mkE c (sp s c) None false)
      (mkSS (upd (sp s) c (S (sp s c))) (sr s) (sm s))
| ss_ld : forall s c md xs cnd, ins p c (sp s c) (sr s c) = ILd md xs cnd ->
    cnd (sr s c) = true ->
    sstep p s (mkE c (sp s c) (Some (dd xs, false)) false)
      (mkSS (upd (sp s) c (S (sp s c)))
            (upd (sr s) c (upd (sr s c) (sp s c) (enc (map (sm s) (dd xs))))) (sm s))
| ss_st : forall s c md xs cnd v, ins p c (sp s c) (sr s c) = ISt md xs cnd v ->
    cnd (sr s c) = true ->
    sstep p s (mkE c (sp s c) (Some (dd xs, true)) false)
      (mkSS (upd (sp s) c (S (sp s c))) (sr s)
            (mupd (sm s) (dd xs) (projs (length (dd xs)) (v (sr s c)))))
| ss_cas : forall s c md xs cnd e n (b : bool), ins p c (sp s c) (sr s c) = ICas md xs cnd e n ->
    cnd (sr s c) = true ->
    let ok := fits_exp (projs (length (dd xs)) (e (sr s c))) (map (sm s) (dd xs)) && b in
    sstep p s (mkE c (sp s c) (Some (dd xs, ok)) false)
      (mkSS (upd (sp s) c (S (sp s c)))
            (upd (sr s) c (upd (sr s c) (sp s c) (vd ok (enc (map (sm s) (dd xs))))))
            (if ok then mupd (sm s) (dd xs) (projs (length (dd xs)) (n (sr s c))) else sm s))
| ss_fn : forall s c f, ins p c (sp s c) (sr s c) = IFn f ->
    sstep p s (mkE c (sp s c) None (isw p c (sr s c) (sp s c)))
      (mkSS (upd (sp s) c (S (sp s c))) (sr s) (sm s))
| ss_nop : forall s c, ins p c (sp s c) (sr s c) = INop ->
    sstep p s (mkE c (sp s c) None false)
      (mkSS (upd (sp s) c (S (sp s c))) (sr s) (sm s)).
Definition gsync (l : list sev) (i j : nat) (ci cj : nat) : Prop :=
  exists i' j' f1 f2, i <= i' /\ i' <= j' /\ j' <= j /\
    nth_error l i' = Some f1 /\ nth_error l j' = Some f2 /\
    sg f1 = true /\ sg f2 = true /\ sx f1 = ci /\ sx f2 = cj.
Definition wf (p : prog) : Prop :=
  forall c k r r', (forall j, j < k -> r j = r' j) ->
    ins p c k r = ins p c k r' /\ ieval (ins p c k r) r = ieval (ins p c k r) r'.

(* ---------- values and lists ---------- *)
Definition wval (i : instr) (r : regs) : val :=
  match i with ISt _ _ _ v => v r | ICas _ _ _ _ n => n r | _ => 0 end.
(* the values per cell an access writes *)
Definition wvals (i : instr) (r : regs) : list val := projs (length (icells i)) (wval i r).
Lemma lst_eqb_eq : forall a b, lst_eqb a b = true <-> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b]; simpl; split; intros H; try discriminate; auto.
  - apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. apply IH in H2. subst. auto.
  - injection H as -> ->. rewrite Nat.eqb_refl. simpl. apply IH. auto.
Qed.

(* Programmes whose every access names a cell. *)
(* cellful: every access names at least one cell. An access of a zero-size
   referent covers no cell, and is modelled as INop *)
Definition cellful (p : prog) : Prop := forall c k r, isacc (ins p c k r) = true ->
  icells (ins p c k r) <> [].

(* Sets of values that the operations of a programme do not leave. *)
(* the value a slot of the registers holds, read back as the symbols of the cells the access spanned *)
Definition dec (i : instr) (a : val) : list val :=
  match i with
  | ILd _ xs _ => projs (length (dd xs)) a
  | ICas _ xs _ _ _ => Nat.b2n (vok a) :: projs (length (dd xs)) (vv a)
  | ISt _ _ _ _ | IFn _ | INop => []
  end.
(* the number a slot holds decodes, by the type of its slot, to symbols in V *)
Definition kV (V : val -> Prop) (i : instr) (a : val) : Prop := Forall V (dec i a).
(* what an instruction leaves in its register, from symbols in V read at its cells, decodes to symbols in V *)
Definition clr (V : val -> Prop) (i : instr) : Prop :=
  forall w l, length l = length (icells i) -> Forall V l -> kV V i (areg i w (enc l)).
(* what an instruction computes from registers typed in V is in V: the symbol it writes at each of its
   cells, and what it leaves in its register *)
Definition cl (V : val -> Prop) (i : instr) (r : regs) : Prop := Forall V (wvals i r) /\ clr V i.
