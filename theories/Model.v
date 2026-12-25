(* The model of §2.3 of the Kurt specification ("The ordering of τ"), sentence by sentence.  "2.3.x"
   below is the subclause of that section.

   The comments use the model's names.  The specification's terms are: "held" = conveyed to the
   context; "bound" = its antecedents; "load-bound" = its load antecedents; "conveys" (conv) and
   "store-bound" = its store antecedents and what its writes convey; "counts on" (pcnt) = makes a
   load assumption; "relies on" (prel) = makes an outcome assumption; "stores back" = a failing
   joint access has a store part.

   The whole state is the trace: the parts in the order of happening.  Everything else (who observed
   what, what is conveyed, published, antecedent, which evaluation a part belongs to) is a function
   of the trace.

   Programmes are those of Programmes.prog: slot k of a context holds the instruction the registers
   of the slots before it choose.  The slot is the programme point and the number of times the context
   has occupied it.  An atomic access of several cells is one instruction; any other access of
   several cells is several instructions.  The only joint access of the model is the compare and
   swap, whose condition is equality with the expected value. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
Import ListNotations.

(* ---------- 2.3 An evaluation happens in parts. A joint access has a load part and can then
   have a store part, and every other evaluation has one part. ---------- *)
Definition wid := nat.          (* a write is named by the time of its store part *)

Inductive pk : Type :=
| KLd (xs : list cell)                                  (* the part of a load *)
| KSt (xs : list cell) (vs : list val)                  (* the part of a store *)
| KCl (xs : list cell) (will : bool)                    (* load part of a joint access; will: it has a
                                                           store part (2.3.4 "one that fails can have a
                                                           store part"; 8.6 says whether it does) *)
| KCs (xs : list cell) (vs : list val) (l : nat) (ok : bool)
                                                        (* store part of the joint access whose load part
                                                           is at time l; ok: it stores the new value,
                                                           otherwise it stores back *)
| KF (f : fk).                                          (* a fence with one property; FFull is guard() *)

Inductive rkey : Type := RT (t : nat) | RS (k : nat).   (* 2.3.4: a load part that happened (time) or one
                                                           counted on (slot) *)
(* The operands of a part that its kind, cells and values written do not show.  2.3.4: "The operands
   of the load part are the object and the type that its load names. The operands of the store part
   are the object, the type, and the value that its store names, and, where the joint access
   succeeds, every operand of the operation that performs the joint access."  oty: the type the load or
   store names (of a fence's part: not read).  oex: of the store part of a joint access that
   succeeds, the value the operation expects, cell by cell (of every other part: not read) *)
Record opx : Type := mkO { oty : atype; oex : list val }.
Definition opT (a : atype) : opx := mkO a [].

Record part : Type := mkP {
  pctx : nat;
  pkd : pk;
  pobs : list (cell * option wid);     (* a load part: the write observed in each cell, None = initial *)
  pcnt : list nat;                     (* 2.3.1: the slots of the loads it counts on *)
  prel : list (rkey * bool);           (* 2.3.4: the outcomes it relies on *)
  pop  : opx }.                        (* its other operands *)

(* the type that an access names *)
Definition tyof (i : instr) : atype :=
  match i with ILd a _ _ | ISt a _ _ _ | ICas a _ _ _ _ => a | IFn _ | INop => ty0 end.

(* what 2.3.1 "alike" compares of a part: its kind, cells and values written (pk), and opx *)
Definition sig : Type := (pk * opx)%type.
Definition psig (x : part) : sig := (pkd x, pop x).

Definition trace := list part.

(* what the initial write of each cell places *)
(* the initial symbols; and what a valuation's symbols are: fill takes any number to one of them
   (the identity: every number is one).  2.3.1 Any symbol can be filled in: a symbol of the cell,
   and a cell holds one of finitely many. *)
Class Init := mkInit { init : cell -> val; fill : nat -> val -> val }.
Section Init.
Context {Ini : Init}.

(* ---------- what a write stores ---------- *)
Definition wval (t : trace) (w : wid) (x : cell) : val :=
  match nth_error t w with
  | Some q => match pkd q with KSt xs vs => cval xs vs x | KCs xs vs _ _ => cval xs vs x | _ => 0 end
  | None => 0
  end.
Definition wcells (k : pk) : list cell :=
  match k with KSt xs _ | KCs xs _ _ _ => xs | _ => [] end.

Fixpoint obsat (o : list (cell * option wid)) (x : cell) : option wid :=
  match o with
  | [] => None
  | (y, w) :: o' => if Nat.eqb x y then w else obsat o' x
  end.
Definition osym (t : trace) (o : list (cell * option wid)) (x : cell) : val :=
  match obsat o x with Some w => wval t w x | None => init x end.

(* ---------- 2.3.1 "Valuation": the evaluations of one context under a valuation ---------- *)
Record ev : Type := mkE_ {
  eslot : nat;
  ei : instr;
  esym : list val;          (* a load: the symbol at each of its cells (dd of its cells) *)
  evs : list val;           (* a store: the stored values; a joint access: the new value *)
  eexp : list val;          (* a joint access: the expected value *)
  eok : bool;               (* a joint access: it succeeds *)
  elp : option nat;         (* time of its load part *)
  esp : option nat }.       (* time of its store part, or of the fence *)


(* 2.3.1 "alike": "Both are of fences with the same ordering properties." / "Both are of accesses and
   have the same kinds, cells, and operand values."  The type is an operand value of every access
   (2.3.4), so it is compared.  samesig: for the parts that are looked for by take; the store part of
   a joint access is found from its load part (storeof), and lacks asks that it be alike *)
Definition same_kcv (a b : pk) : bool :=
  match a, b with
  | KLd x, KLd y => lst_eqb x y
  | KSt x v, KSt y w => lst_eqb x y && lst_eqb v w
  | KCl x _, KCl y _ => lst_eqb x y
  | KF f, KF g => fk_eqb f g
  | _, _ => false
  end.
Definition samesig (a b : sig) : bool :=
  same_kcv (fst a) (fst b) && match fst a with KF _ => true | _ => Nat.eqb (oty (snd a)) (oty (snd b)) end.
(* for the proofs: the kinds, cells and values written of parts alike are the same *)
Lemma samesig_kcv : forall x b, samesig (psig x) b = true -> same_kcv (pkd x) (fst b) = true.
Proof. intros x b H. apply andb_prop in H. exact (proj1 H). Qed.

Definition memn (n : nat) (l : list nat) : bool := existsb (Nat.eqb n) l.

(* 2.3.1 Of the parts alike, the first in the order of happening belongs to the first evaluation,
   in programme order, that has such a part, the second to the second, and so on: walking the
   evaluations in programme order, each takes the earliest part alike that none before it took *)
Fixpoint takepart (t : trace) (c : nat) (s : sig) (used : list nat) (i : nat) (l : trace) : option nat :=
  match l with
  | [] => None
  | q :: l' =>
      if Nat.eqb (pctx q) c && samesig (psig q) s && negb (memn i used) then Some i
      else takepart t c s used (S i) l'
  end.
Definition take (t : trace) (c : nat) (s : sig) (used : list nat) : option nat := takepart t c s used 0 t.

(* 2.3.1 the store part of a joint access goes with the evaluation that takes its load part *)
Fixpoint storeof (l : nat) (i : nat) (q : trace) : option (nat * bool) :=
  match q with
  | [] => None
  | a :: q' => match pkd a with
               | KCs _ _ l' ok => if Nat.eqb l l' then Some (i, ok) else storeof l (S i) q'
               | _ => storeof l (S i) q'
               end
  end.

Definition partobs (t : trace) (i : nat) : list (cell * option wid) :=
  match nth_error t i with Some q => pobs q | None => [] end.
Definition partwill (t : trace) (i : nat) : bool :=
  match nth_error t i with Some q => match pkd q with KCl _ w => w | _ => false end | None => false end.

(* ---------- 2.3.1 "tied" ----------
   Programmes.tiedb is the five cases of 2.3.1 (the last: "either is a guard()").  INop is no
   evaluation and never appears among the evaluations. *)

(* ---------- 2.3.1 "count on": let y be the last evaluation before j in programme order that is
   tied to j. At each cell that j reads and y accesses, j counted on observes the write y makes
   there or, where y makes none, the write y observes there. ---------- *)
Definition stores (e : ev) : bool :=
  match ei e with
  | ISt _ _ _ _ => true
  | ICas _ _ _ _ _ => eok e
  | _ => false
  end.
Definition has_cell (e : ev) (x : cell) : bool := memn x (icells (ei e)).
(* the symbol y gives at x: its write there or, where it makes none, what it observes *)
Definition gives (y : ev) (x : cell) : val :=
  if stores y then cval (icells (ei y)) (evs y) x else cval (icells (ei y)) (esym y) x.
(* before: the evaluations before, the last first *)
Definition counted_sym (before : list ev) (i : instr) (sup : list val) : list val :=
  match find (fun y => tiedb (ei y) i) before with
  | None => sup
  | Some y => map (fun xv => if has_cell y (fst xv) then gives y (fst xv) else snd xv)
                  (combine (icells i) sup)
  end.

Definition rkey_eqb (a b : rkey) : bool :=
  match a, b with
  | RT x, RT y => Nat.eqb x y
  | RS x, RS y => Nat.eqb x y
  | _, _ => false
  end.
Definition relfind (rel : list (rkey * bool)) (k : rkey) : option bool :=
  match find (fun p => rkey_eqb (fst p) k) rel with Some (_, b) => Some b | None => None end.

(* A valuation: a symbol for each slot (the encoded value of all its cells) and an outcome *)
Record valu : Type := mkV { vf : nat -> val; vg : nat -> bool }.

(* 2.3.1 The programme then determines what the context performs: one slot.
   act = true: no supposition, the outcome is the one the parts give (the execution itself). *)
Definition wstate : Type := (regs * list nat * list ev)%type.    (* registers, parts taken, evaluations (last first) *)

Definition vstep (p : prog) (c : nat) (t : trace) (cnt : list nat) (rel : list (rkey * bool))
    (act : bool) (nu : valu) (w : wstate) (k : nat) : wstate :=
  let '(r, used, out) := w in
  let i := ins p c k r in
  if negb (executes i r) then w else
  let xs := icells i in
  let n := length xs in
  let supposed := let s := projs n (fill n (vf nu k)) in if memn k cnt then counted_sym out i s else s in
  match i with
  | ILd a _ _ =>
      let lp := take t c (KLd xs, opT a) used in
      let sym := match lp with Some q => map (osym t (partobs t q)) xs | None => supposed end in
      (upd r k (enc sym), match lp with Some q => q :: used | None => used end,
       mkE_ k i sym [] [] false lp None :: out)
  | ISt a _ _ v =>
      let vs := projs n (v r) in
      let sp := take t c (KSt xs vs, opT a) used in
      (r, match sp with Some q => q :: used | None => used end, mkE_ k i [] vs [] false None sp :: out)
  | ICas a _ _ e nw =>
      let lp := take t c (KCl xs true, opT a) used in
      let sym := match lp with Some q => map (osym t (partobs t q)) xs | None => supposed end in
      let ex := projs n (e r) in
      let st := match lp with Some q => storeof q 0 t | None => None end in
      (* 2.3.4: whether a joint access succeeds is open until its store part happens or a part makes
         an outcome assumption about it *)
      let ok := match st with
                | Some (_, o) => o
                | None =>
                    if act then false else
                    match match lp with Some q => relfind rel (RT q) | None => None end with
                    | Some b => b
                    | None => match relfind rel (RS k) with
                              | Some b => b
                              | None => vg nu k && fits_exp ex sym    (* an outcome that the value observed permits *)
                              end
                    end
                end in
      let sp := match st with Some (q, _) => Some q | None => None end in
      let used1 := match lp with Some q => q :: used | None => used end in
      (upd r k (vd ok (enc sym)), match sp with Some q => q :: used1 | None => used1 end,
       mkE_ k i sym (projs n (nw r)) ex ok lp sp :: out)
  | IFn f =>
      let sp := take t c (KF f, opT ty0) used in
      (r, match sp with Some q => q :: used | None => used end, mkE_ k i [] [] [] false None sp :: out)
  | INop => w
  end.

Definition wrun (p : prog) (c : nat) (t : trace) cnt rel act nu (N : nat) : wstate :=
  fold_left (vstep p c t cnt rel act nu) (seq 0 N) ((fun _ => 0), [], []).
(* the evaluations in programme order *)
Definition perform p c t cnt rel act nu N : list ev := rev (snd (wrun p c t cnt rel act nu N)).

Definition nuact : valu := mkV (fun _ => 0) (fun _ => false).
(* the execution itself (meaningful up to the first evaluation that lacks a load part) *)
Definition actual (p : prog) (t : trace) (c N : nat) : list ev := perform p c t [] [] true nuact N.
Definition actregs (p : prog) (t : trace) (c N : nat) : regs := fst (fst (wrun p c t [] [] true nuact N)).

(* ---------- which parts an evaluation still awaits ---------- *)
(* 2.3.1 "done": a joint access: its load part has happened, and it has failed under the
   valuation or its store part has happened; any other: its part has happened *)
Definition isSome {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition happened (e : ev) : bool :=
  match ei e with
  | ILd _ _ _ => isSome (elp e)
  | ICas _ _ _ _ _ => isSome (elp e) && (isSome (esp e) || negb (eok e))
  | _ => isSome (esp e)
  end.
(* in the execution: no further part will come (the choice "will") *)
Definition complete (t : trace) (e : ev) : bool :=
  match ei e with
  | ILd _ _ _ => isSome (elp e)
  | ICas _ _ _ _ _ => match elp e with Some l => isSome (esp e) || negb (partwill t l) | None => false end
  | _ => isSome (esp e)
  end.

(* e has x, x placed last (x not yet happened): 2.3.1 "an evaluation can take x too, as the last
   part in the order of happening" *)
Definition lacks_kcv (x : pk) (e : ev) : bool :=
  match ei e, x with
  | ILd _ _ _, KLd xs => negb (isSome (elp e)) && lst_eqb (icells (ei e)) xs
  | ISt _ _ _ _, KSt xs vs => negb (isSome (esp e)) && lst_eqb (icells (ei e)) xs && lst_eqb (evs e) vs
  | ICas _ _ _ _ _, KCl xs _ => negb (isSome (elp e)) && lst_eqb (icells (ei e)) xs
  | ICas _ _ _ _ _, KCs xs vs l ok =>
      match elp e with Some l' => Nat.eqb l l' | None => false end && negb (isSome (esp e))
      && lst_eqb (icells (ei e)) xs && Bool.eqb (eok e) ok && lst_eqb vs (if ok then evs e else esym e)
      (* a success is one that the value the load part observed permits (2.3.4) *)
      && (negb ok || fits_exp (eexp e) (esym e))
  | IFn f, KF g => negb (isSome (esp e)) && fk_eqb f g
  | _, _ => false
  end.
(* 2.3.1 "alike", the operand values that lacks_kcv does not compare (2.3.4): the type that the load or
   store of e names and, of a store part that succeeds, the value that e's operation expects.  Of
   two parts of which one is of a store that succeeds and one of a store back, lacks_kcv has already
   asked the outcomes to be equal *)
Definition sameops (x : pk) (o : opx) (e : ev) : bool :=
  match ei e with
  | ILd a _ _ | ISt a _ _ _ => Nat.eqb (oty o) a
  | ICas a _ _ _ _ =>
      Nat.eqb (oty o) a && match x with KCs _ _ _ true => lst_eqb (oex o) (eexp e) | _ => true end
  | IFn _ | INop => true
  end.
Definition lacks (s : sig) (e : ev) : bool := lacks_kcv (fst s) e && sameops (fst s) (snd s) e.
(* for the proofs *)
Lemma samesig_intro : forall k a k' a', same_kcv k k' = true ->
  match k with KF _ => true | _ => Nat.eqb a a' end = true -> samesig (k, opT a) (k', opT a') = true.
Proof. intros k a k' a' H H'. unfold samesig. cbn [fst snd opT oty]. rewrite H. exact H'. Qed.
Lemma samesig_part : forall x k a, same_kcv (pkd x) k = true ->
  match pkd x with KF _ => true | _ => Nat.eqb (oty (pop x)) a end = true -> samesig (psig x) (k, opT a) = true.
Proof. intros x k a H H'. unfold samesig, psig. cbn [fst snd opT oty]. rewrite H. exact H'. Qed.
Lemma lacks_kcv_of : forall s e, lacks s e = true -> lacks_kcv (fst s) e = true.
Proof. intros s e H. apply andb_prop in H. exact (proj1 H). Qed.

(* 2.3.1 "ready": the evaluation that takes x is there, and everything before it that is tied to it
   is done *)
Fixpoint cond4 (x : sig) (before rest : list ev) : bool :=
  match rest with
  | [] => false
  | e :: rest' =>
      if lacks x e then forallb (fun a => negb (tiedb (ei a) (ei e)) || happened a) before
      else cond4 x (e :: before) rest'
  end.

(* ---------- 2.3.4 "rely on" ---------- *)
Definition keyed (k : rkey) (e : ev) : bool :=
  is_cas (ei e) && match k with
                   | RT l => match elp e with Some l' => Nat.eqb l l' | None => false end
                   | RS j => Nat.eqb (eslot e) j
                   end.

(* ---------- 2.3.2 "holds", "conveys", "published", "bound" ----------
   "A write in this subclause is a write that an evaluation makes": the sets hold times of store parts,
   never the initial write (None). *)
Definition set := list wid.
Definition add (a b : set) : set := fold_left (fun s w => if memn w s then s else s ++ [w]) b a.

Record know : Type := mkK {
  held : nat -> set; conv : nat -> set; bnd : nat -> set; lbnd : nat -> set;
  pub : set;
  wconv : list set;       (* at time w: what the write made at time w conveys (empty: no write) *)
  atB : list set;         (* the bound writes of the part's context when the part happened *)
  atLB : list set;       (* the load-bound writes, likewise *)
  atSB : list set }.     (* the store-bound writes, likewise (conv is the set of them) *)

Definition k0 : know := mkK (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => []) [] [] [] [] [].

Definition own (t : trace) (c : nat) (w : wid) : bool :=
  match nth_error t w with Some q => Nat.eqb (pctx q) c | None => false end.
(* the writes c has made among the first n parts *)
Definition made (t : trace) (c n : nat) : set :=
  filter (fun w => match nth_error t w with
                   | Some q => Nat.eqb (pctx q) c && negb (Nat.eqb (length (wcells (pkd q))) 0)
                   | None => false end) (seq 0 n).

(* 2.3.2 When a guard() happens, the context takes in every published write; then it publishes
   every write it holds, adds each to what it conveys, and makes each bound.  (The four table rows
   are not applied: what it holds includes what it has made.) *)
Definition guardk (c : nat) (K : know) : know :=
  let H := add (held K c) (pub K) in
  mkK (upd (held K) c H) (upd (conv K) c (add (conv K c) H)) (upd (bnd K) c (add (bnd K c) H))
      (upd (lbnd K) c (add (lbnd K c) H)) (add (pub K) H) (wconv K) (atB K) (atLB K) (atSB K).

(* the table of 2.3.2, one property *)
Definition prop1 (t : trace) (c n : nat) (f : fk) (K : know) : know :=
  let H := held K c in
  match f with
  | FLl => (* relays loads: load-bound every held write that is published or another made *)
      mkK (held K) (conv K) (bnd K)
          (upd (lbnd K) c (add (lbnd K c) (filter (fun w => memn w (pub K) || negb (own t c w)) H)))
          (pub K) (wconv K) (atB K) (atLB K) (atSB K)
  | FSs => (* relays stores: conveys every write it has made *)
      mkK (held K) (upd (conv K) c (add (conv K c) (made t c n))) (bnd K) (lbnd K) (pub K) (wconv K) (atB K) (atLB K) (atSB K)
  | FLs => (* withholds stores: conveys every held write another made *)
      mkK (held K) (upd (conv K) c (add (conv K c) (filter (fun w => negb (own t c w)) H))) (bnd K) (lbnd K)
          (pub K) (wconv K) (atB K) (atLB K) (atSB K)
  (* withholds loads, and every evaluation of a fence that has it: what guard() does, whole *)
  | FSl | FW _ => guardk c K
  | FFull | FNone _ => K
  end.

(* what a store back repeats: the writes its load part observed and what they convey *)
Definition repeated (t : trace) (K : know) (k : pk) : set :=
  match k with
  | KCs _ _ l false => flat_map (fun xw => match snd xw with
                                          | Some w => w :: nth w (wconv K) []
                                          | None => [] end) (partobs t l)
  | _ => []
  end.

Definition kstep (t : trace) (K : know) (n : nat) : know :=
  match nth_error t n with
  | None => K
  | Some q =>
      let c := pctx q in
      let K := mkK (held K) (conv K) (bnd K) (lbnd K) (pub K) (wconv K)
                   (atB K ++ [bnd K c]) (atLB K ++ [lbnd K c]) (atSB K ++ [conv K c]) in
      let nowr K := mkK (held K) (conv K) (bnd K) (lbnd K) (pub K) (wconv K ++ [[]]) (atB K) (atLB K) (atSB K) in
      match pkd q with
      | KLd _ | KCl _ _ =>
          (* those it has observed, those that the writes it observed convey *)
          let got := flat_map (fun xw => match snd xw with
                                         | Some w => w :: nth w (wconv K) []
                                         | None => [] end) (pobs q) in
          nowr (mkK (upd (held K) c (add (held K c) got)) (conv K) (bnd K) (lbnd K) (pub K) (wconv K) (atB K) (atLB K) (atSB K))
      | KSt _ _ | KCs _ _ _ _ =>
          (* holds it; a write conveys itself together with the set its context conveys, and a write
             that stores back conveys also what the writes its load part observed convey (themselves
             included) *)
          mkK (upd (held K) c (add (held K c) [n])) (conv K) (bnd K) (lbnd K) (pub K)
              (wconv K ++ [add (add (conv K c) [n]) (repeated t K (pkd q))]) (atB K) (atLB K) (atSB K)
      | KF FFull => nowr (guardk c K)
      | KF f => nowr (prop1 t c n f K)
      end
  end.

Definition knows (t : trace) : know := fold_left (kstep t) (seq 0 (length t)) k0.


Definition obs_okb (t : trace) (xs : list cell) (o : list (cell * option wid)) : bool :=
  lst_eqb (map fst o) xs &&
  forallb (fun xw => match snd xw with
                     | None => true
                     | Some w => match nth_error t w with Some q => memn (fst xw) (wcells (pkd q)) | None => false end
                     end) o.

(* the parts of the right shape *)
Definition shape_okb (t : trace) (x : part) : bool :=
  match pkd x with
  | KLd xs | KCl xs _ => obs_okb t xs (pobs x)
  | _ => match pobs x with [] => true | _ => false end
  end.

(* the commitments already made by context c *)
Definition ccnt (t : trace) (c : nat) : list nat := flat_map (fun q => if Nat.eqb (pctx q) c then pcnt q else []) t.
Definition crel (t : trace) (c : nat) : list (rkey * bool) :=
  flat_map (fun q => if Nat.eqb (pctx q) c then prel q else []) t.

(* not early: x is a part of the first evaluation that is not complete *)
Definition inorder (p : prog) (t : trace) (x : part) (N : nat) : bool :=
  match find (fun e => negb (complete t e)) (actual p t (pctx x) N) with
  | Some e => match pkd x with
              | KCs xs vs l ok =>                    (* its outcome is not yet in e: it is x that gives it *)
                  is_cas (ei e) && match elp e with Some l' => Nat.eqb l l' | None => false end
                  && negb (isSome (esp e)) && lst_eqb (icells (ei e)) xs
                  && lst_eqb vs (if ok then evs e else esym e)
                  && partwill t l && (negb ok || fits_exp (eexp e) (esym e))
                  && sameops (pkd x) (pop x) e
              | _ => lacks (psig x) e
              end
  | None => false
  end.


(* 2.3.4 l is the load part of a joint access the context performs; l observes the same symbols;
   and the value they represent permits that outcome: e is the evaluation found under one
   valuation *)
Definition relies_at (k : rkey) (b : bool) (l : list ev) : option (list val) :=
  match find (keyed k) l with
  | Some e => if negb b || fits_exp (eexp e) (esym e) then Some (esym e) else None
  | None => None
  end.

(* a slot key names a load counted on, not yet happened *)
Definition key_ok (t : trace) (cnt : list nat) (k : rkey) : bool :=
  match k with
  | RT l => match nth_error t l with Some q => match pkd q with KCl _ _ => true | _ => false end | None => false end
  | RS j => memn j cnt
  end.

(* everything the text demands under one valuation *)
Definition may_rely_at (l : list ev) (R : list (rkey * bool)) : bool :=
  forallb (fun kb => isSome (relies_at (fst kb) (snd kb) l)) R.

Definition same_syms (a b : list ev) (R : list (rkey * bool)) : bool :=
  forallb (fun kb => match relies_at (fst kb) (snd kb) a, relies_at (fst kb) (snd kb) b with
                     | Some u, Some v => lst_eqb u v
                     | _, _ => false
                     end) R.

(* a joint access that has a store part has a load part that says so *)
Definition store_loaded (t : trace) (x : part) : bool :=
  match pkd x with KCs _ _ l _ => partwill t l | _ => true end.

Definition early_static (t : trace) (x : part) : bool :=
  negb (match pkd x with KF FFull | KF (FNone _) => true | _ => false end)   (* 2.3.2: neither guard() nor an
                                                      evaluation that accesses nothing and is no fence is early *)
  && store_loaded t x
  && forallb (fun kb => key_ok t (ccnt t (pctx x) ++ pcnt x) (fst kb)
                        && negb (isSome (relfind (crel t (pctx x)) (fst kb)))) (prel x).

(* the evaluations of the context of x at this point under nu, without and with the outcomes x
   relies on *)
Definition before_x p (t : trace) (x : part) N nu :=
  perform p (pctx x) t (ccnt t (pctx x) ++ pcnt x) (crel t (pctx x)) false nu N.
(* with x placed, the outcome of its joint access is the one its store part shows *)
Definition ownsh (x : part) : list (rkey * bool) := match pkd x with KCs _ _ l ok => [(RT l, ok)] | _ => [] end.
Definition with_x p (t : trace) (x : part) N nu :=
  perform p (pctx x) t (ccnt t (pctx x) ++ pcnt x) (crel t (pctx x) ++ prel x ++ ownsh x) false nu N.

(* 2.3.4 From the point at which x happens on, ... each valuation gives that joint access the
   outcome relied on; and under each of them the value it observes shall permit that outcome, and
   every reliance on it shall be on that outcome.  In a walk, every outcome that applies to a joint
   access (a happened store part's, a reliance) is the one the walk gives it, and a success RELIED ON
   is permitted.  A happened store part shows its outcome whatever the value the load part observes
   under the valuation; an open outcome is filled in permitted (the walk).  No valuation is dropped:
   every walk of every context must be so, after every part.  A reliance on a counted load stays with
   the joint access at that programme point. *)
Definition consistent (R : list (rkey * bool)) (l : list ev) : bool :=
  forallb (fun e => negb (is_cas (ei e)) ||
     (forallb (fun kb => negb (keyed (fst kb) e) || Bool.eqb (snd kb) (eok e)) R
      && (negb (eok e) || negb (existsb (fun kb => keyed (fst kb) e) R) || fits_exp (eexp e) (esym e)))) l.
Definition early (p : prog) (t : trace) (x : part) (N : nat) : Prop :=
  early_static t x = true /\
  (forall nu, may_rely_at (before_x p t x N nu) (prel x) = true) /\
  (forall nu nu', same_syms (before_x p t x N nu) (before_x p t x N nu') (prel x) = true) /\
  (forall nu, cond4 (psig x) [] (with_x p t x N nu) = true) /\
  (* the valuations of 2.3.1 for x included *)
  (forall nu, consistent (crel t (pctx x) ++ prel x) (with_x p t x N nu) = true).

(* ---------- the order of happening: one part ---------- *)
Definition nocommit (x : part) : bool :=
  match pcnt x, prel x with [], [] => true | _, _ => false end.

Definition part_ok (p : prog) (N : nat) (t : trace) (x : part) : Prop :=
  pctx x < length p /\ shape_okb t x = true /\
  ((inorder p t x N = true /\ nocommit x = true) \/ (inorder p t x N = false /\ early p t x N)).
(* A part that happens early can count on ... rely on: only such a part does *)

(* for the proofs: what a walk of the context of x takes as given once x is to happen: the reliances
   of x and, where x is early, the outcome x shows *)
Definition own_rel (p : prog) (t : trace) (x : part) (N : nat) : list (rkey * bool) :=
  prel x ++ (if inorder p t x N then [] else ownsh x).

Definition satisfiable (p : prog) (t : trace) (N : nat) : Prop :=
  forall c nu, consistent (crel t c) (perform p c t (ccnt t c) (crel t c) false nu N) = true.

Inductive run (p : prog) (N : nat) : trace -> Prop :=
| run0 : run p N []
| runS : forall t x, run p N t -> part_ok p N t x -> satisfiable p (t ++ [x]) N -> run p N (t ++ [x]).

(* a programme with no joint access has nothing to satisfy *)
Lemma no_cas_satisfiable : forall p t N, (forall c k r, is_cas (ins p c k r) = false) -> satisfiable p t N.
Proof.
  intros p t N H c nu. unfold consistent, perform, wrun. apply forallb_forall. intros e Ie. apply in_rev in Ie.
  assert (S : forall w k, (forall e0, In e0 (snd w) -> is_cas (ei e0) = false) ->
              forall e1, In e1 (snd (vstep p c t (ccnt t c) (crel t c) false nu w k)) -> is_cas (ei e1) = false).
  { intros [[r u] o] k Hw e1 I1. unfold vstep in I1. destruct (negb _); [exact (Hw _ I1)|].
    pose proof (H c k r) as Hk. destruct (ins p c k r); cbn [snd] in I1; try discriminate Hk;
      try (destruct I1 as [<-|I1]; [reflexivity|exact (Hw _ I1)]); exact (Hw _ I1). }
  assert (G : forall l w, (forall e0, In e0 (snd w) -> is_cas (ei e0) = false) ->
              forall e0, In e0 (snd (fold_left (vstep p c t (ccnt t c) (crel t c) false nu) l w)) -> is_cas (ei e0) = false).
  { induction l as [|k l IH]; intros w Hw e0 I; [auto|]. cbn [fold_left] in I. exact (IH _ (S w k Hw) e0 I). }
  assert (Z : forall e0, In e0 (snd ((fun _ : nat => 0), @nil nat, @nil ev)) -> is_cas (ei e0) = false) by (intros e0 []).
  rewrite (G _ _ Z e Ie). reflexivity.
Qed.


Definition used_all (t : trace) (c : nat) (l : list ev) : bool :=
  let u := flat_map (fun e => match elp e with Some a => [a] | None => [] end
                             ++ match esp e with Some a => [a] | None => [] end) l in
  forallb (fun n => match nth_error t n with
                    | Some q => negb (Nat.eqb (pctx q) c) || memn n u
                    | None => true end) (seq 0 (length t)).

(* 2.3.1 j, when it happens, shall observe at each such cell the write that y has then made there
   or, where y has made none, the write y observed there *)
Definition ylast (t : trace) (y j : ev) (x : cell) : option (option wid) :=
  let lj := match elp j with Some a => a | None => 0 end in
  match esp y with
  | Some s => if Nat.ltb s lj then Some (Some s)
              else match elp y with Some a => if Nat.ltb a lj then Some (obsat (partobs t a) x) else None | None => None end
  | None => match elp y with Some a => if Nat.ltb a lj then Some (obsat (partobs t a) x) else None | None => None end
  end.
Definition oeqb (a b : option nat) : bool :=
  match a, b with None, None => true | Some x, Some y => Nat.eqb x y | _, _ => false end.
Definition counted_okb (t : trace) (cnt : list nat) (before : list ev) (j : ev) : bool :=
  if negb (memn (eslot j) cnt && is_load (ei j)) then true else
  match find (fun y => tiedb (ei y) (ei j)) before with
  | None => true
  | Some y => forallb (fun x => negb (has_cell y x) ||
                 match ylast t y j x, elp j with
                 | Some w, Some a => oeqb (obsat (partobs t a) x) w
                 | _, _ => false
                 end) (icells (ei j))
  end.
Fixpoint chk (t : trace) (cnt : list nat) (before rest : list ev) : bool :=
  match rest with
  | [] => true
  | e :: rest' =>
      complete t e
      && (negb (is_cas (ei e) && eok e) || fits_exp (eexp e) (esym e))     (* 2.3.4 the storing condition *)
      && counted_okb t cnt before e
      && chk t cnt (e :: before) rest'
  end.

Definition ctx_finished (p : prog) (N : nat) (t : trace) (c : nat) : bool :=
  let l := actual p t c N in
  chk t (ccnt t c) [] l && used_all t c l
  (* 2.3.4 the joint access that l turns out to belong to shall have that outcome *)
  && forallb (fun kb => match find (keyed (fst kb)) l with
                        | Some e => Bool.eqb (eok e) (snd kb)
                        | None => false end) (crel t c).

Definition finishedb (p : prog) (N : nat) (t : trace) : bool :=
  forallb (ctx_finished p N t) (seq 0 (length p)).

(* ---------- 2.3.3 "Cell order and common order": one node per evaluation that accesses ---------- *)
Record acc : Type := mkA {
  aid : nat;                             (* the time of its first part *)
  actx : nat;
  aslot : nat;
  areads : list (cell * option wid);
  awrites : list (cell * wid);
  abnd : set;                            (* what it "follows" (2.3.2) *)
  apre : set }.                          (* item 6 *)

Definition mkacc (t : trace) (K : know) (c : nat) (e : ev) : list acc :=
  if negb (isacc (ei e)) then [] else
  match match elp e with Some l => Some l | None => esp e end with
  | None => []
  | Some f =>
      let rd := match elp e with Some l => partobs t l | None => [] end in
      let wr := match esp e with Some s => map (fun x => (x, s)) (icells (ei e)) | None => [] end in
      let bd := match elp e with Some l => nth l (atLB K) [] | None => nth f (atB K) [] end in
      (* 2.3.2 the prior writes of a store: in addition those store-bound when its store part happens *)
      let sb := match esp e with Some s => nth s (atSB K) [] | None => [] end in
      let seen := flat_map (fun xw => match snd xw with
                                      | Some w => if negb (own t c w) || memn w bd then [w] else []
                                      | None => [] end) rd in
      [mkA f c (eslot e) rd wr (add bd sb) (add (nth f (atB K) []) seen)]
  end.

Definition accs (p : prog) (N : nat) (t : trace) : list acc :=
  let K := knows t in
  flat_map (fun c => flat_map (mkacc t K c) (actual p t c N)) (seq 0 (length p)).

(* the accesses of cell x; a write of x is named by its store part *)
Definition oncell (x : cell) (a : acc) : bool :=
  memn x (map fst (areads a)) || memn x (map fst (awrites a)).
Definition writer (A : list acc) (x : cell) (w : wid) : option nat :=
  match find (fun a => existsb (fun xw => Nat.eqb (fst xw) x && Nat.eqb (snd xw) w) (awrites a)) A with
  | Some a => Some (aid a) | None => None end.
Definition writes_on (A : list acc) (x : cell) : list wid :=
  flat_map (fun a => flat_map (fun xw => if Nat.eqb (fst xw) x then [snd xw] else []) (awrites a)) A.

(* A cell order is given by the order wo x of the writes of x, the initial write first: each load
   stands after the write it observes and before the next one (item 3) *)
Fixpoint nextw (o : list wid) (w : option wid) : option wid :=
  match w with
  | None => match o with [] => None | a :: _ => Some a end
  | Some v => match o with
              | [] => None
              | a :: o' => if Nat.eqb a v then match o' with [] => None | b :: _ => Some b end else nextw o' w
              end
  end.
Fixpoint chain (A : list acc) (x : cell) (o : list wid) : list (nat * nat) :=
  match o with
  | a :: ((b :: _) as o') =>
      match writer A x a, writer A x b with Some u, Some v => [(u, v)] | _, _ => [] end ++ chain A x o'
  | _ => []
  end.

(* after its observed write and before the next: the edge to the next write *)
Definition fr (A : list acc) (x : cell) (o : list wid) (a : acc) : list (nat * nat) :=
  if negb (memn x (map fst (areads a))) then [] else
  match nextw o (obsat (areads a) x) with
  | Some n => match writer A x n with
              | Some v => if Nat.eqb v (aid a) then [] else [(aid a, v)]
              | None => [] end
  | None => []
  end.
(* a joint access that stores stands at one place: the write before it is the one it observes *)
Definition atomicb (A : list acc) (x : cell) (o : list wid) (a : acc) : bool :=
  negb (memn x (map fst (areads a)) && memn x (map fst (awrites a))) ||
  match nextw o (obsat (areads a) x) with
  | Some n => match writer A x n with Some v => Nat.eqb v (aid a) | None => false end
  | None => false
  end.

(* the demands of the cell order of x *)
Definition celledges (A : list acc) (x : cell) (o : list wid) : list (nat * nat) :=
  let on := filter (oncell x) A in
  chain A x o
  ++ flat_map (fr A x o) on
  ++ flat_map (fun a => match obsat (areads a) x with                 (* item 3: after what it observes *)
                        | Some w => match writer A x w with
                                    | Some u => if Nat.eqb u (aid a) then [] else [(u, aid a)]
                                    | None => [] end
                        | None => [] end) on
  ++ flat_map (fun a => flat_map (fun b =>                            (* item 2 *)
                  if Nat.eqb (actx a) (actx b) && Nat.ltb (aslot a) (aslot b) then [(aid a, aid b)] else []) on) on
  ++ flat_map (fun a => flat_map (fun w => match writer A x w with     (* item 4 *)
                                           | Some u => if Nat.eqb u (aid a) then [] else [(u, aid a)]
                                           | None => [] end) (abnd a)) on.

(* item 6: a write id is the time of its store part; its access is the one that writes it *)
Definition writer_any (A : list acc) (w : wid) : option nat :=
  match find (fun a => memn w (map snd (awrites a))) A with Some a => Some (aid a) | None => None end.
Definition edges6 (A : list acc) : list (nat * nat) :=
  flat_map (fun a => flat_map (fun w => match writer_any A w with
                                        | Some u => if Nat.eqb u (aid a) then [] else [(u, aid a)]
                                        | None => [] end) (apre a)) A.
(* items 5 and 6 *)
Definition comedges (cells : list cell) (A : list acc) (wo : cell -> list wid) : list (nat * nat) :=
  flat_map (fun x => chain A x (wo x) ++ flat_map (fr A x (wo x)) (filter (oncell x) A)) cells
  ++ edges6 A.

Definition erel (l : list (nat * nat)) (a b : nat) : Prop := In (a, b) l.
Definition acyclic (l : list (nat * nat)) : Prop := forall a, ~ clos_trans nat (erel l) a a.

Definition is_perm (o ws : list wid) : Prop := NoDup o /\ forall w, In w o <-> In w ws.

(* "There shall be ... one order": for a finished (finite) execution *)
Definition ordered (cells : list cell) (A : list acc) (wo : cell -> list wid) : Prop :=
  (forall x, ~ In x cells -> wo x = []) /\
  (forall x, In x cells -> is_perm (wo x) (writes_on A x)) /\
  (forall x, In x cells -> forall a, In a A -> atomicb A x (wo x) a = true) /\
  (forall x, In x cells -> acyclic (celledges A x (wo x))) /\
  acyclic (comedges cells A wo).

(* ---------- 2.3 "An execution is admissible where it meets every requirement" ---------- *)
(* A notion of the proofs, wider than the executions of the text (admissible_text, Certain.v): it asks
   less of the parts that happen early and nothing of the symbols that valuations fill in *)
Definition tcells (A : list acc) : list cell :=
  nodup Nat.eq_dec (flat_map (fun a => map fst (areads a) ++ map fst (awrites a)) A).
Definition admissible (p : prog) (N : nat) (t : trace) (wo : cell -> list wid) : Prop :=
  run p N t /\ finishedb p N t = true /\ ordered (tcells (accs p N t)) (accs p N t) wo.

(* what is observed of a finished admissible execution *)
Definition outreg (p : prog) (N : nat) (t : trace) (c k : nat) : val := actregs p t c N k.
Definition outmem (t : trace) (wo : cell -> list wid) (x : cell) : val :=
  match rev (wo x) with [] => init x | w :: _ => wval t w x end.
End Init.
