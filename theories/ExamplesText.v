(* For each test of Checker.v on an early part an execution that Model.admissible takes and that is not
   one of the text, and a near one that is (text_refused, text_checks_sound).  The symbols are 0 and 1,
   so the valuations of a programme are finitely many and the tests decide every statement by
   computation. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Checker CheckerSound AccessFacts Certain.
Import ListNotations.

Definition bit (v : val) : Prop := v = 0 \/ v = 1.
#[local] Instance bits : Init :=
  mkInit (fun _ => 0) (fun n v => enc (map (fun x => x mod 2) (projs n v))).

Lemma projs_enc_len : forall n (l : list val), length l = n -> projs n (enc l) = l.
Proof. intros n l <-. destruct l as [|a l]; [reflexivity|]. apply projs_enc. discriminate. Qed.

Lemma bit_symbols : forall p,
  (forall c k r, (forall j, j < k -> evaluated p c r j -> kV bit (ins p c j r) (r j)) -> evaluated p c r k ->
                 Forall bit (wvals (ins p c k r) r)) ->
  symbols p bit.
Proof.
  intros p W. split; [intros x; left; reflexivity|]. split; [|split].
  - intros c k r Before Ev. split; [exact (W c k r Before Ev)|]. intros w l L F. unfold kV.
    destruct (ins p c k r) as [md xs g|md xs g v|md xs g e nw|f|]; cbn [dec areg]; cbn [icells] in L; try constructor.
    + rewrite (projs_enc_len _ l L). exact F.
    + rewrite vok_vd. destruct w; [right|left]; reflexivity.
    + rewrite vv_vd, (projs_enc_len _ l L). exact F.
  - intros n v. change (Forall bit (projs n (enc (map (fun x => x mod 2) (projs n v))))).
    rewrite projs_enc_len by (rewrite length_map; apply projs_length).
    apply Forall_forall. intros x I. apply in_map_iff in I. destruct I as (y & <- & _).
    unfold bit. pose proof (Nat.mod_upper_bound y 2). lia.
  - intros n l L F. change (enc (map (fun x => x mod 2) (projs n (enc l))) = enc l).
    rewrite (projs_enc_len n l L). f_equal. rewrite <- (map_id l) at 2. apply map_ext_in. intros x I.
    rewrite Forall_forall in F. destruct (F x I) as [->| ->]; reflexivity.
Qed.

(* nothing else is a symbol: fill takes each cell modulo 2 *)
Lemma bit_listed : forall p S, symbols p S -> forall v, S v -> In v [0; 1].
Proof.
  intros p S (_ & _ & _ & Keep) v Sv. specialize (Keep 1 [v] eq_refl (Forall_cons v Sv (Forall_nil S))).
  change (enc (map (fun x => x mod 2) (projs 1 (enc [v]))) = enc [v]) in Keep.
  rewrite (projs_enc_len 1 [v] eq_refl) in Keep. apply (f_equal (projs 1)) in Keep.
  rewrite !projs_enc_len in Keep by reflexivity. injection Keep as E.
  assert (B : v < 2) by (rewrite <- E; change (v mod 2 < 2); apply Nat.mod_upper_bound; discriminate).
  destruct v as [|[|n]]; [left; reflexivity|right; left; reflexivity|lia].
Qed.

Definition V (N : nat) : list valu := all_valuations N [0; 1].
Lemma V_stands : forall p N, (forall c k r, length (icells (ins p c k r)) <= 1) -> stands_for p N (V N).
Proof.
  intros p N Width. apply (all_stand_for p N 1 [0; 1] Width). intros v. exists (v mod 2). split.
  - pose proof (Nat.mod_upper_bound v 2). destruct (v mod 2) as [|[|n]]; cbn; auto. lia.
  - intros n L. destruct n as [|[|n]]; [reflexivity| |lia].
    change (enc [(v mod 2) mod 2] = enc [v mod 2]). rewrite Nat.Div0.mod_mod. reflexivity.
Qed.

(* the five conditions at part n of t, computed: open_ok, uniform_fail, assumable, counted_free,
   back_operands *)
Definition verdicts (p : prog) (N : nat) (t : trace) (n : nat) : list bool :=
  match nth_error t n with
  | Some x => let t0 := firstn n t in
      [ open_okb p (V N) N t0 x; uniform_failb p (V N) N t0 x; assumableb p (V N) N t0 x;
        counted_freeb p (V N) N t0 x; back_operandsb p (V N) N t t0 x ]
  | None => []
  end.

Section Decide.
Variables (p : prog) (N : nat) (t : trace).
Hypothesis Width : forall c k r, length (icells (ins p c k r)) <= 1.

Lemma wide_by : runb p (V N) N t = true -> finishedb p N t = true -> orders p N t <> [] ->
  exists wo, admissible p N t wo.
Proof.
  intros R F O. destruct (orders p N t) as [|ch l] eqn:E; [congruence|]. exists (wofun ch).
  apply (checks_sound p N (V N) (V_stands p N Width) t ch R F). rewrite E. left. reflexivity.
Qed.
Lemma text_by : bounded p N -> symbols p bit -> runb p (V N) N t = true -> finishedb p N t = true -> orders p N t <> [] ->
  walk_conditionsb p (V N) N t = true -> exists wo, admissible_text p bit t wo.
Proof.
  intros Bd Sy R F O C. destruct (orders p N t) as [|ch l] eqn:E; [congruence|]. exists (wofun ch).
  apply (text_checks_sound p bit Sy N (V N) (V_stands p N Width) Bd t ch R F C). rewrite E. left. reflexivity.
Qed.
Lemma refused_by : bounded p N -> walk_conditionsb p (V N) N t = false -> forall S wo, ~ admissible_text p S t wo.
Proof.
  intros Bd C S wo A. pose proof A as (n & _ & _ & _ & Sy & _).
  exact (text_refused p S Sy [0; 1] (bit_listed p S Sy) N (V N) t Bd (V_stands p N Width) C wo A).
Qed.
End Decide.

(* every course of these programmes ends within its number of slots *)
Ltac ends_within p := intros c k r L; unfold p, ins, code; destruct c as [|[|c]];
  destruct k as [|[|[|[|[|k]]]]]; cbn; try reflexivity; lia.

(* a solved goal about one trace: the checks compute *)
Ltac comp := vm_compute; first [reflexivity | discriminate].

Definition T : regs -> bool := fun _ => true.
Definition ld (c : cell) : instr := ILd ty0 [c] T.
Definition st (c : cell) (v : val) : instr := ISt ty0 [c] T (fun _ => v).

(* ---------- M.2.2.7, M.2.5.4: a store part of a joint access before a load it is not tied to ---------- *)
(* let a = *&atomic y;  *&atomic mut x >.< 0 then 1; *)
Definition pa : prog := [ fun k _ => match k with 0 => ld 1 | 1 => ICas ty0 [0] T (fun _ => onerep 0) (fun _ => 1) | _ => INop end ].
Definition cl0 : part := mkP 0 (KCl [0] true) [(0, None)] [] [] (opT ty0).
Definition lda : part := mkP 0 (KLd [1]) [(1, None)] [] [] (opT ty0).
(* the store part happens before the load of y, with nothing assumed *)
Definition ta_bare : trace := [ cl0; mkP 0 (KCs [0] [1] 0 true) [] [] [] (mkO ty0 [onerep 0]); lda ].
(* the same, assuming that the joint access succeeds *)
Definition ta : trace := [ cl0; mkP 0 (KCs [0] [1] 0 true) [] [] [(RT 0, true)] (mkO ty0 [onerep 0]); lda ].
(* the same, with also a load assumption about the point of the joint access *)
Definition ta_counted : trace := [ cl0; mkP 0 (KCs [0] [1] 0 true) [] [1] [(RT 0, true)] (mkO ty0 [onerep 0]); lda ].

Lemma pa_bounded : bounded pa 2.
Proof. ends_within pa. Qed.
Lemma pa_width : forall c k r, length (icells (ins pa c k r)) <= 1.
Proof. intros c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; lia. Qed.
Lemma pa_symbols : symbols pa bit.
Proof.
  apply bit_symbols. intros c k r _ _. unfold ins, code.
  destruct c as [|[|c]]; destruct k as [|[|k]]; cbn.
  all: repeat apply Forall_cons; try apply Forall_nil; unfold bit; auto.
Qed.

Theorem closing_refused : (exists wo, admissible pa 2 ta_bare wo) /\ (forall S wo, ~ admissible_text pa S ta_bare wo) /\
  verdicts pa 2 ta_bare 1 = [false; true; true; true; true].
Proof.
  split; [apply (wide_by _ _ _ pa_width); comp|]. split; [apply (refused_by _ _ _ pa_width pa_bounded); comp|comp].
Qed.
Theorem closing_admitted : exists wo, admissible_text pa bit ta wo.
Proof. apply (text_by _ _ _ pa_width pa_bounded pa_symbols); comp. Qed.

Theorem counted_refused : (exists wo, admissible pa 2 ta_counted wo) /\ (forall S wo, ~ admissible_text pa S ta_counted wo) /\
  verdicts pa 2 ta_counted 1 = [true; true; true; false; true].
Proof.
  split; [apply (wide_by _ _ _ pa_width); comp|]. split; [apply (refused_by _ _ _ pa_width pa_bounded); comp|comp].
Qed.
(* its near execution is ta, closing_admitted *)

(* ---------- M.2.2.2, M.2.2.7: the operand values of a failing joint access ---------- *)
(* let a = *&atomic y;  *&atomic mut x >.< a then 1; *)
Definition pb : prog := [ fun k r => match k with 0 => ld 1 | 1 => ICas ty0 [0] T (fun _ => onerep (r 0)) (fun _ => 1) | _ => INop end ].
(* it fails, and the store back happens before the load of y *)
Definition tb : trace := [ cl0; mkP 0 (KCs [0] [0] 0 false) [] [] [(RT 0, false)] (opT ty0); lda ].

Lemma pb_bounded : bounded pb 2.
Proof. ends_within pb. Qed.
Lemma pb_width : forall c k r, length (icells (ins pb c k r)) <= 1.
Proof. intros c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; lia. Qed.

Theorem operands_refused : (exists wo, admissible pb 2 tb wo) /\ (forall S wo, ~ admissible_text pb S tb wo) /\
  verdicts pb 2 tb 1 = [true; true; true; true; false].
Proof.
  split; [apply (wide_by _ _ _ pb_width); comp|]. split; [apply (refused_by _ _ _ pb_width pb_bounded); comp|comp].
Qed.
(* the expected value written as 0: the same parts *)
Theorem operands_admitted : exists wo, admissible_text pa bit tb wo.
Proof. apply (text_by _ _ _ pa_width pa_bounded pa_symbols); comp. Qed.

(* ---------- M.2.2.9: something yet to happen ---------- *)
(* let a = *&atomic y;  let b = *&atomic z;  *&atomic mut x = 1; *)
Definition pc : prog := [ fun k _ => match k with 0 => ld 1 | 1 => ld 2 | 2 => st 0 1 | _ => INop end ].
(* the store happens before the load of z, with a load assumption about the load at slot j *)
Definition tc (j : nat) : trace := [ lda; mkP 0 (KSt [0] [1]) [] [j] [] (opT ty0); mkP 0 (KLd [2]) [(2, None)] [] [] (opT ty0) ].

Lemma pc_bounded : bounded pc 3.
Proof. ends_within pc. Qed.
Lemma pc_width : forall c k r, length (icells (ins pc c k r)) <= 1.
Proof. intros c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn; lia. Qed.
Lemma pc_symbols : symbols pc bit.
Proof.
  apply bit_symbols. intros c k r _ _. unfold ins, code.
  destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn.
  all: repeat apply Forall_cons; try apply Forall_nil; unfold bit; auto.
Qed.

(* about the load of y, which has happened *)
Theorem assumption_refused : (exists wo, admissible pc 3 (tc 0) wo) /\ (forall S wo, ~ admissible_text pc S (tc 0) wo) /\
  verdicts pc 3 (tc 0) 1 = [true; true; false; true; true].
Proof.
  split; [apply (wide_by _ _ _ pc_width); comp|]. split; [apply (refused_by _ _ _ pc_width pc_bounded); comp|comp].
Qed.
(* about the load of z, which has not *)
Theorem assumption_admitted : exists wo, admissible_text pc bit (tc 1) wo.
Proof. apply (text_by _ _ _ pc_width pc_bounded pc_symbols); comp. Qed.

(* ---------- M.2.2.8: one truth value of assumed failure ---------- *)
(* let a = *&atomic y;
   *&atomic mut x = 0;
   if a == 0 { *&atomic mut x >.< 0 then 0; }
   *&atomic mut x >.< 0 then 1;
   *&atomic mut z = 1; *)
Definition pd : prog := [ fun k r => match k with
  | 0 => ld 1
  | 1 => st 0 0
  | 2 => if Nat.eqb (r 0) 0 then ICas ty0 [0] T (fun _ => onerep 0) (fun _ => 0) else INop
  | 3 => ICas ty0 [0] T (fun _ => onerep 0) (fun _ => 1)
  | 4 => st 2 1
  | _ => INop end ].
(* the store to z happens first, assuming that the joint access at slot 3 fails, with load
   assumptions about slots 2 and 3; then the store to x; then the load part of the joint access
   at slot 2, before the load of y *)
Definition td (cnt : list nat) (rel : list (rkey * bool)) : trace :=
  [ mkP 0 (KSt [2] [1]) [] cnt rel (opT ty0);
    mkP 0 (KSt [0] [0]) [] [] [] (opT ty0);
    mkP 0 (KCl [0] false) [(0, Some 1)] [] [] (opT ty0);
    lda;
    mkP 0 (KCl [0] false) [(0, Some 1)] [] [] (opT ty0) ].

Lemma pd_bounded : bounded pd 5.
Proof. ends_within pd. Qed.
Lemma pd_width : forall c k r, length (icells (ins pd c k r)) <= 1.
Proof.
  intros c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|[|[|[|k]]]]]; cbn; try lia.
  destruct (r 0 =? 0); cbn; lia.
Qed.
Lemma pd_symbols : symbols pd bit.
Proof.
  apply bit_symbols. intros c k r _ _. unfold ins, code.
  destruct c as [|[|c]]; destruct k as [|[|[|[|[|k]]]]]; cbn; try (destruct (r 0 =? 0); cbn).
  all: repeat apply Forall_cons; try apply Forall_nil; unfold bit; auto.
Qed.

(* under a = 0 the load part at time 2 is that of slot 2, about which nothing is assumed, and
   otherwise that of slot 3, assumed to fail *)
Theorem uniform_refused :
  (exists wo, admissible pd 5 (td [2; 3] [(RS 3, false)]) wo) /\
  (forall S wo, ~ admissible_text pd S (td [2; 3] [(RS 3, false)]) wo) /\
  verdicts pd 5 (td [2; 3] [(RS 3, false)]) 2 = [true; false; true; true; true].
Proof.
  split; [apply (wide_by _ _ _ pd_width); comp|]. split; [apply (refused_by _ _ _ pd_width pd_bounded); comp|comp].
Qed.
(* with nothing assumed by the store to z *)
Theorem uniform_admitted : exists wo, admissible_text pd bit (td [] []) wo.
Proof. apply (text_by _ _ _ pd_width pd_bounded pd_symbols); comp. Qed.

(* ---------- M.2.2.3: every symbol of storage is filled in ---------- *)
(* let a = *&atomic y;  *&atomic mut x = a; *)
Definition pe : prog := [ fun k r => match k with 0 => ld 1 | 1 => ISt ty0 [0] T (fun _ => r 0) | _ => INop end ].
(* let a = *&atomic y;  *&atomic mut x = 0; *)
Definition pf : prog := [ fun k _ => match k with 0 => ld 1 | 1 => st 0 0 | _ => INop end ].
Definition te : trace := [ mkP 0 (KSt [0] [0]) [] [] [] (opT ty0); lda ].

Lemma pe_width : forall c k r, length (icells (ins pe c k r)) <= 1.
Proof. intros c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; lia. Qed.
Lemma pf_bounded : bounded pf 2.
Proof. ends_within pf. Qed.
Lemma pf_width : forall c k r, length (icells (ins pf c k r)) <= 1.
Proof. intros c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; lia. Qed.
Lemma pf_symbols : symbols pf bit.
Proof.
  apply bit_symbols. intros c k r _ _. unfold ins, code.
  destruct c as [|[|c]]; destruct k as [|[|k]]; cbn.
  all: repeat apply Forall_cons; try apply Forall_nil; unfold bit; auto.
Qed.

(* valuations that fill in 0 only: Model.v takes the early store of a.  They are not the valuations
   of a machine whose storage holds 1, and with every symbol filled in the store is not early *)
Definition zero_only : Init := mkInit (fun _ => 0) (fun n _ => enc (repeat 0 n)).
Theorem symbols_refused :
  (exists wo, @admissible zero_only pe 2 te wo) /\
  (forall S wo, S 1 -> ~ @admissible_text zero_only pe S te wo) /\
  ~ run pe 2 te.
Proof.
  split; [|split].
  - assert (Rep : @stands_for zero_only pe 2 (@all_valuations 2 [0])).
    { apply (@all_stand_for zero_only pe 2 1 [0] pe_width). intros v. exists 0. split; [left; reflexivity|reflexivity]. }
    assert (R : @runb zero_only pe (@all_valuations 2 [0]) 2 te = true) by (vm_compute; reflexivity).
    assert (F : @finishedb zero_only pe 2 te = true) by (vm_compute; reflexivity).
    destruct (@orders zero_only pe 2 te) as [|ch l] eqn:E; [vm_compute in E; discriminate E|].
    exists (wofun ch). apply (@checks_sound zero_only pe 2 _ Rep te ch R F). rewrite E. left. reflexivity.
  - intros S wo S1 (n & _ & _ & _ & (_ & _ & _ & Keep) & _).
    specialize (Keep 1 [1] eq_refl (Forall_cons 1 S1 (Forall_nil S))). discriminate Keep.
  - intros R. apply (runb_spec pe 2 (V 2) (V_stands pe 2 pe_width)) in R. vm_compute in R. discriminate R.
Qed.
Theorem symbols_admitted : exists wo, admissible_text pf bit te wo.
Proof. apply (text_by _ _ _ pf_width pf_bounded pf_symbols); comp. Qed.
