(* The tests of the checker (checker/drive.ml, through extraction): the valuations of §2.3.1 and
   §2.3.4, the parts, the cell orders (§2.3.3), and for a part that happens early what the text asks
   to be certain, tested at walks of N slots over a finite list V of valuations.  CheckerSound.v
   proves what the tests accept against admissible_text; the search of the driver is not proved. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.

(* a valuation from lists: symbols of the listed slots, outcomes of the listed slots *)
Definition lk {A} (d : A) (l : list (nat * A)) (k : nat) : A :=
  match find (fun p => Nat.eqb (fst p) k) l with Some (_, a) => a | None => d end.
Fixpoint assigns {A} (dom : nat -> list A) (slots : list nat) : list (list (nat * A)) :=
  match slots with
  | [] => [[]]
  | k :: ks => flat_map (fun a => map (cons (k, a)) (assigns dom ks)) (dom k)
  end.
(* ld: the load slots of the context with their candidate (encoded) symbols; cas: its joint slots *)
Definition valuations (ld : list nat) (dom : nat -> list val) (cas : list nat) : list valu :=
  flat_map (fun f => map (fun g => mkV (lk 0 f) (lk false g)) (assigns (fun _ => [true; false]) cas))
           (assigns dom ld).

Definition earlyb (p : prog) (V : list valu) (t : trace) (x : part) (N : nat) : bool :=
  early_static t x &&
  match V with
  | [] => true
  | nu0 :: _ =>
      let b0 := before_x p t x N nu0 in
      forallb (fun nu => let b := before_x p t x N nu in
                         may_rely_at b (prel x) && same_syms b0 b (prel x)
                         && cond4 (psig x) [] (with_x p t x N nu)
                         && consistent (crel t (pctx x) ++ prel x) (with_x p t x N nu)) V
  end.

Definition part_okb (p : prog) (V : list valu) (N : nat) (t : trace) (x : part) : bool :=
  Nat.ltb (pctx x) (length p) && shape_okb t x && (if inorder p t x N then nocommit x else earlyb p V t x N).

(* 2.3.4: the walks of the parts happened so far stay consistent *)
Definition satisfiableb (p : prog) (V : list valu) (N : nat) (t : trace) : bool :=
  forallb (fun c => forallb (fun nu => consistent (crel t c) (perform p c t (ccnt t c) (crel t c) false nu N)) V)
          (seq 0 (length p)).
(* a whole trace: each part was permitted at its time and left the walks consistent *)
Definition runb (p : prog) (V : list valu) (N : nat) (t : trace) : bool :=
  forallb (fun i => match nth_error t i with
                    | Some x => part_okb p V N (firstn i t) x && satisfiableb p V N (firstn (S i) t)
                    | None => true
                    end) (seq 0 (length t)).

(* ---------- early parts: what admissible_text asks to be certain, on walks ----------
   t is the trace before the part x happens and whole the trace of the execution *)
(* the valuations of M.2.2.7: x has not happened, so a store part closes no joint access; the joint
   access is as assumed, by an earlier part or by x, and otherwise open *)
Definition open_walk (p : prog) (N : nat) (t : trace) (x : part) (nu : valu) : list ev :=
  perform p (pctx x) t (ccnt t (pctx x) ++ pcnt x) (crel t (pctx x) ++ prel x) false nu N.
(* M.2.2.7 (the evaluation that receives x is there and what is tied to it and before it is done) and
   M.2.5.4 (the outcomes assumed are permitted under those valuations) *)
Definition open_okb (p : prog) (V : list valu) (N : nat) (t : trace) (x : part) : bool :=
  forallb (fun nu => let l := open_walk p N t x nu in
                     cond4 (psig x) [] l && consistent (crel t (pctx x) ++ prel x) l) V.
(* M.2.2.8: where x is a load part, either every one of those valuations places it in a joint access
   about which an assumption of failure is made, or none does *)
Definition relied_failing (p : prog) (N : nat) (t : trace) (x : part) (nu : valu) : bool :=
  match find (lacks (psig x)) (open_walk p N t x nu) with
  | Some e => existsb (fun kb => keyed (fst kb) e && negb (snd kb)) (crel t (pctx x) ++ prel x)
  | None => false
  end.
Definition uniform_failb (p : prog) (V : list valu) (N : nat) (t : trace) (x : part) : bool :=
  match pkd x with
  | KCl _ _ => match V with
               | [] => true
               | nu0 :: _ => forallb (fun nu => Bool.eqb (relied_failing p N t x nu0) (relied_failing p N t x nu)) V
               end
  | _ => true
  end.
(* M.2.2.9: a load assumption can be made about j where, under some valuation at the point before x
   happens, the context performs j with its part that reads, or a part of an evaluation before it in
   programme order, yet to happen.  These valuations are subject to the load assumptions of earlier
   parts, not to those that x makes *)
Definition before_y (p : prog) (N : nat) (t : trace) (x : part) (nu : valu) : list ev :=
  perform p (pctx x) t (ccnt t (pctx x)) (crel t (pctx x)) false nu N.
Definition yetb (l : list ev) (j : ev) : bool :=
  negb (isSome (elp j)) || existsb (fun e => Nat.ltb (eslot e) (eslot j) && negb (happened e)) l.
Definition assumableb (p : prog) (V : list valu) (N : nat) (t : trace) (x : part) : bool :=
  forallb (fun k => existsb (fun nu => let l := before_y p N t x nu in
                                       existsb (fun j => Nat.eqb (eslot j) k && is_load (ei j) && yetb l j) l) V)
          (pcnt x).
(* M.2.5.4: where a load assumption is made about the load part of the joint access that an outcome
   assumption of x is about, every part that has happened belongs to another evaluation.  Both kinds *)
Definition counted_freeb (p : prog) (V : list valu) (N : nat) (t : trace) (x : part) : bool :=
  forallb (fun nu => forallb (fun kb => forallb (fun e =>
             negb (keyed (fst kb) e && memn (eslot e) (ccnt t (pctx x) ++ pcnt x))
             || negb (isSome (elp e)) && negb (isSome (esp e))) (before_x p t x N nu)) (prel x)) V.
(* all but the operand values of a failing joint access, which need the whole execution *)
Definition exact_partb (p : prog) (V : list valu) (N : nat) (t : trace) (x : part) : bool :=
  open_okb p V N t x && uniform_failb p V N t x && assumableb p V N t x && counted_freeb p V N t x.
(* M.2.2.2, M.2.2.7: where x is the store part of a joint access that fails, the joint access of the
   evaluation that receives it has the operand values of the joint access of x, which is the one of
   the execution that has x's load part *)
Definition back_operandsb (p : prog) (V : list valu) (N : nat) (whole t : trace) (x : part) : bool :=
  match pkd x with
  | KCs _ _ l false =>
      forallb (fun nu =>
        match find (lacks (psig x)) (open_walk p N t x nu) with
        | Some e => forallb (fun a => match elp a with
                                      | Some l' => negb (Nat.eqb l' l) || lst_eqb (eexp e) (eexp a) && lst_eqb (evs e) (evs a)
                                      | None => true end) (actual p whole (pctx x) N)
        | None => true
        end) V
  | _ => true
  end.
Definition walk_conditionsb (p : prog) (V : list valu) (N : nat) (t : trace) : bool :=
  forallb (fun n => match nth_error t n with
                    | Some x => inorder p (firstn n t) x N
                                || exact_partb p V N (firstn n t) x && back_operandsb p V N t (firstn n t) x
                    | None => true end) (seq 0 (length t)).

(* ---------- orders ---------- *)
Definition nodes (l : list (nat * nat)) : list nat := nodup Nat.eq_dec (flat_map (fun e => [fst e; snd e]) l).
(* remove the nodes without a predecessor among those left *)
Fixpoint peel (n : nat) (l : list (nat * nat)) (ns : list nat) : bool :=
  match n with
  | 0 => match ns with [] => true | _ => false end
  | S n' =>
      let ns' := filter (fun b => existsb (fun e => Nat.eqb (snd e) b && memn (fst e) ns) l) ns in
      if Nat.eqb (length ns') (length ns) then Nat.eqb (length ns) 0 else peel n' l ns'
  end.
Definition acyclicb (l : list (nat * nat)) : bool := peel (length (nodes l)) l (nodes l).

Fixpoint inserts {A} (a : A) (l : list A) : list (list A) :=
  match l with
  | [] => [[a]]
  | b :: l' => (a :: l) :: map (cons b) (inserts a l')
  end.
Fixpoint perms {A} (l : list A) : list (list A) :=
  match l with [] => [[]] | a :: l' => flat_map (inserts a) (perms l') end.

Definition cell_orders (A : list acc) (x : cell) : list (list wid) :=
  filter (fun o => forallb (atomicb A x o) A && acyclicb (celledges A x o)) (perms (writes_on A x)).

(* the choices of one cell order per cell *)
Fixpoint choices (A : list acc) (cells : list cell) : list (list (cell * list wid)) :=
  match cells with
  | [] => [[]]
  | x :: xs => flat_map (fun o => map (cons (x, o)) (choices A xs)) (cell_orders A x)
  end.
Definition wofun (l : list (cell * list wid)) (x : cell) : list wid := lk [] l x.
Definition orders (p : prog) (N : nat) (t : trace) : list (list (cell * list wid)) :=
  let A := accs p N t in
  let cs := tcells A in
  filter (fun ch => acyclicb (comedges cs A (wofun ch))) (choices A cs).
End WithInit.
