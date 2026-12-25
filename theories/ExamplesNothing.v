(* Evaluations that access nothing and are no fence: IFn (FNone o).  Such an evaluation has a part,
   which shall happen after every part of every evaluation before it (M.2.3.1) and is tied to nothing
   but a guard(); an access that happens before it is early.  o is the code of its operation, its
   operand values and whether it is a σ operation. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Checker CheckerSound Orders AccessFacts Certain Textual ExamplesText.
Import ListNotations.

#[local] Instance zeros : Init := mkInit (fun _ => 0) (fun n v => enc (map (fun x => x mod 2) (projs n v))).

(* it ties nothing: what it is tied to is a guard(), and itself by the programme's order only there *)
Lemma ties_nothing : forall o b, tiedb (IFn (FNone o)) b = gop b.
Proof.
  intros o b. destruct b as [| | |[| | | | | |[]]|]; unfold tiedb, tiedb0; cbn; rewrite ?andb_false_r; reflexivity.
Qed.
Lemma tied_to_nothing : forall a o, tiedb a (IFn (FNone o)) = gop a.
Proof.
  intros a o. unfold tiedb, tiedb0, meetb. assert (E : forall l, existsb (fun x => existsb (Nat.eqb x) []) l = false)
    by (intros l; induction l as [|y l IH]; [reflexivity|exact IH]).
  cbn [icells strip]. destruct a as [| | |[| | | | | |[]]|]; cbn [icells strip strip_fk]; rewrite ?E; cbn; rewrite ?andb_false_r, ?orb_false_r; reflexivity.
Qed.

(* it is never early, in any admissible execution of the text of any programme *)
Theorem never_early : forall (I : Init) p S t wo n x o, @admissible_text I p S t wo ->
  nth_error t n = Some x -> pkd x = KF (FNone o) -> exists N, @inorder I p (firstn n t) x N = true.
Proof.
  intros I p S t wo n x o (N & _ & _ & _ & _ & Parts & _) H K. exists N.
  destruct (Parts n x H) as (_ & _ & [[Io _]|[_ E]]); [exact Io|].
  pose proof (en_form _ _ _ _ _ _ E) as F. unfold early_static in F. rewrite K in F. discriminate F.
Qed.

(* ---------- the entry, then *&atomic mut x = 1; ---------- *)
Definition op (o : nat) : instr := IFn (FNone o).
Definition pe : prog := [ fun k _ => match k with 0 => op 0 | 1 => st 0 1 | _ => INop end ].
(* the store happens before the part of the entry *)
Definition te : trace := [ mkP 0 (KSt [0] [1]) [] [] [] (opT ty0); mkP 0 (KF (FNone 0)) [] [] [] (opT ty0) ].

Lemma pe_bounded : bounded pe 2.
Proof. intros c k r L. unfold pe, ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; try reflexivity; lia. Qed.
Lemma pe_width : forall c k r, length (icells (ins pe c k r)) <= 1.
Proof. intros c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|k]]; cbn; lia. Qed.
Lemma pe_symbols : symbols pe bit.
Proof.
  apply bit_symbols. intros c k r _ _. unfold ins, code.
  destruct c as [|[|c]]; destruct k as [|[|k]]; cbn.
  all: repeat apply Forall_cons; try apply Forall_nil; unfold bit; auto.
Qed.
Theorem before_the_entry : (exists wo, admissible_text pe bit te wo) /\ inorder pe [] (mkP 0 (KSt [0] [1]) [] [] [] (opT ty0)) 2 = false.
Proof.
  split; [apply (text_by _ _ _ pe_width pe_bounded pe_symbols); comp|comp].
Qed.

(* ---------- an operator between two accesses ---------- *)
(* let a = *&atomic y;  (an operator)  *&atomic mut x = 1; *)
Definition po : prog := [ fun k _ => match k with 0 => ld 1 | 1 => op 7 | 2 => st 0 1 | _ => INop end ].
Definition st1 := mkP 0 (KSt [0] [1]) [] [] [] (opT ty0).
Definition ld1 := mkP 0 (KLd [1]) [(1, None)] [] [] (opT ty0).
Definition op1 := mkP 0 (KF (FNone 7)) [] [] [] (opT ty0).
Lemma po_bounded : bounded po 3.
Proof. intros c k r L. unfold po, ins, code. destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn; try reflexivity; lia. Qed.
Lemma po_width : forall c k r, length (icells (ins po c k r)) <= 1.
Proof. intros c k r. unfold ins, code. destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn; lia. Qed.
Lemma po_symbols : symbols po bit.
Proof.
  apply bit_symbols. intros c k r _ _. unfold ins, code.
  destruct c as [|[|c]]; destruct k as [|[|[|k]]]; cbn.
  all: repeat apply Forall_cons; try apply Forall_nil; unfold bit; auto.
Qed.
(* the store happens before both: the operator stands in no tie *)
Theorem store_first : exists wo, admissible_text po bit [st1; ld1; op1] wo.
Proof. apply (text_by _ _ _ po_width po_bounded po_symbols); comp. Qed.
(* the operator cannot happen before the load before it *)
Theorem operator_not_first : forall S wo, ~ admissible_text po S [op1; ld1; st1] wo.
Proof.
  intros S wo A. destruct (never_early _ po S _ wo 0 op1 7 A eq_refl eq_refl) as (N & Io). cbn [firstn pctx op1] in Io.
  assert (No : forall M, inorder po [] op1 M = false).
  { intros [|[|[|M]]]; try reflexivity. unfold inorder, actual, perform.
    change (pctx op1) with 0. rewrite (walk_whole po 3 po_bounded 0 [] [] [] true nuact (Datatypes.S (Datatypes.S (Datatypes.S M)))) by lia.
    reflexivity. }
  rewrite No in Io. discriminate Io.
Qed.
(* and after it, in the order of the programme, every part is in order *)
Theorem operator_between : exists wo, admissible_text po bit [ld1; op1; st1] wo.
Proof. apply (text_by _ _ _ po_width po_bounded po_symbols); comp. Qed.
