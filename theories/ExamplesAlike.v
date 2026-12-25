(* 2.3.1 "alike" asks the operand values, and the type that an access names is one (2.3.4: "The
   operands of the load part are the object and the type that its load names"); of the store part of
   a joint access that succeeds, so is the value that the operation expects ("and, where the joint
   access succeeds, every operand of the operation that performs the joint access").  In each pair
   below two arms of one context access the same cell; the part before the load that chooses the arm
   is of the text where the accesses of the arms are alike, and not where they differ only in the
   type, or only in the value expected.  The text's tests are those of ExamplesText.v. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Checker CheckerSound AccessFacts Certain ExamplesText.
Import ListNotations.

#[local] Existing Instance bits.

(* a type other than ty0 *)
Definition ty1 : atype := 1.

(* let a = *&atomic y;  if a == 0 { load x at type ty0 } else { load x at type b } *)
Definition pt (b : atype) : prog :=
  [ fun k r => match k with 0 => ld 1 | 1 => if Nat.eqb (r 0) 0 then ILd ty0 [0] T else ILd b [0] T | _ => INop end ].
(* the load of x, at type ty0, happens before the load of y *)
Definition early_x : part := mkP 0 (KLd [0]) [(0, None)] [] [] (opT ty0).
Definition tt : trace := [ early_x; lda ].

Lemma pt_bounded : forall b, bounded (pt b) 2.
Proof. intros b c k r L. unfold pt, ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; try reflexivity; lia. Qed.
Lemma pt_width : forall b c k r, length (icells (ins (pt b) c k r)) <= 1.
Proof.
  intros b c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; try lia.
  destruct (r 0 =? 0); cbn; lia.
Qed.
Lemma pt_symbols : forall b, symbols (pt b) bit.
Proof.
  intros b. apply bit_symbols. intros c k r _ _. unfold ins, code.
  unfold wvals. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; try destruct (r 0 =? 0); cbn.
  all: repeat apply Forall_cons; try apply Forall_nil; unfold bit; auto.
Qed.

(* the types differ: the context is not certain to come to an evaluation that takes the part *)
Theorem types_refused : forall S wo, ~ admissible_text (pt ty1) S tt wo.
Proof. apply (refused_by _ _ _ (pt_width ty1) (pt_bounded ty1)). comp. Qed.
(* the same type on both arms: it is *)
Theorem types_admitted : exists wo, admissible_text (pt ty0) bit tt wo.
Proof. apply (text_by _ _ _ (pt_width ty0) (pt_bounded ty0) (pt_symbols ty0)); comp. Qed.

(* let a = *&atomic y;  if a == 0 { *&atomic mut x >.< 0 then 1 } else { *&atomic mut x >.< e then 1 };
   e is the code of the value expected on the second arm *)
Definition pc (e : val) : prog :=
  [ fun k r => match k with
               | 0 => ld 1
               | 1 => if Nat.eqb (r 0) 0 then ICas ty0 [0] T (fun _ => onerep 0) (fun _ => 1)
                      else ICas ty0 [0] T (fun _ => e) (fun _ => 1)
               | _ => INop end ].
(* a value that the symbol 0 represents and that is not the one the first arm expects: the success
   is permitted on both arms, the cells and the value written are the same *)
Definition other : val := vcode [0; 1].
Lemma other_differs : other <> onerep 0 /\ represents other 0 = true /\ represents (onerep 0) 0 = true.
Proof.
  split; [|split].
  - unfold other, onerep. intros H. apply (f_equal reps) in H. rewrite !reps_code in H. discriminate H.
  - apply represents_code. left. reflexivity.
  - apply represents_code. left. reflexivity.
Qed.
(* both parts of the joint access happen before the load of y, the store part assuming success and
   carrying the value expected on the first arm *)
Definition early_load : part := mkP 0 (KCl [0] true) [(0, None)] [] [] (opT ty0).
Definition early_store : part := mkP 0 (KCs [0] [1] 0 true) [] [] [(RT 0, true)] (mkO ty0 [onerep 0]).
Definition tc2 : trace := [ early_load; early_store; lda ].

Lemma pc_bounded : forall e, bounded (pc e) 2.
Proof. intros e c k r L. unfold pc, ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; try reflexivity; lia. Qed.
Lemma pc_width : forall e c k r, length (icells (ins (pc e) c k r)) <= 1.
Proof.
  intros e c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; try lia.
  destruct (r 0 =? 0); cbn; lia.
Qed.
Lemma pc_symbols : forall e, symbols (pc e) bit.
Proof.
  intros e. apply bit_symbols. intros c k r _ _. unfold ins, code.
  unfold wvals. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; try destruct (r 0 =? 0); cbn.
  all: repeat apply Forall_cons; try apply Forall_nil; unfold bit; auto.
Qed.

(* the expected values differ: the store part is not alike *)
Theorem expected_refused : forall S wo, ~ admissible_text (pc other) S tc2 wo.
Proof. apply (refused_by _ _ _ (pc_width other) (pc_bounded other)). comp. Qed.
(* the same expected value on both arms *)
Theorem expected_admitted : exists wo, admissible_text (pc (onerep 0)) bit tc2 wo.
Proof. apply (text_by _ _ _ (pc_width (onerep 0)) (pc_bounded (onerep 0)) (pc_symbols (onerep 0))); comp. Qed.
(* which test refuses each: the one that the evaluation ready for the part be certain to come *)
Theorem alike_verdicts : verdicts (pt ty1) 2 tt 0 = [false; true; true; true; true] /\
  verdicts (pc other) 2 tc2 0 = [true; true; true; true; true] /\
  verdicts (pc other) 2 tc2 1 = [false; true; true; true; true].
Proof. split; [comp|split; comp]. Qed.
