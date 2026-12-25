(* Exhaustive search over the executions of the text (theories/Certain.v, admissible_text) through the
   extracted checks.  The search proposes parts; the extracted part_okb, finishedb and orders judge
   them, and for a part that happens early exact_partb and back_operandsb (theories/Checker.v, proved
   in theories/CheckerSound.v).  The search itself, its pruning, its choice of the symbols that its
   valuations fill in and its test that the walks stay consistent are not proved.
   The walks go to nN, the largest number of slots of a context.  mkins gives no operation from there
   on, so every course ends within nN and the walks are whole (theories/CheckerSound.v, text_checks_sound).  With --wide it
   searches the wider notion Model.admissible, without the last two checks.
   Usage: drive [--limit SEC] [--wide] [--il] [--full] [--nomemo] [--noprune] [--stats] FILE.jsonl
   Output: one line per programme, {"id":..,"outcomes":[[registers of each context.., storage]..]}. *)
open Model
module J = Yojson.Safe
module U = Yojson.Safe.Util

(* the initial value of each cell: the programme's optional "init" list, else 0 *)
let ini : (int -> int) ref = ref (fun _ -> 0)
let mi () = { Model.init0 = !ini; Model.fill = (fun _ v -> v) }
let actual p t c n = Model.actual (mi ()) p t c n
let actregs p t c n = Model.actregs (mi ()) p t c n
let perform p c t cn rel a nu n = Model.perform (mi ()) p c t cn rel a nu n
let inorder p t x n = Model.inorder (mi ()) p t x n
let wide = ref false
let earlyb p v t x n =
  Model.earlyb (mi ()) p v t x n && (!wide || Model.exact_partb (mi ()) p v n t x)
let back_operandsb p v n whole t x = Model.back_operandsb (mi ()) p v n whole t x
let finishedb p n t = Model.finishedb (mi ()) p n t
let accs p n t = Model.accs (mi ()) p n t
let orders p n t = Model.orders (mi ()) p n t
let outmem t wo x = Model.outmem (mi ()) t wo x

(* the operands of a part beyond its kind, cells and values written (theories/Model.v, opx): the type
   of the evaluation e and, of a store part that succeeds, the value e expects *)
let opof e k = { oty = tyof e.ei; oex = (match k with KCs (_, _, _, true) -> e.eexp | _ -> []) }

type ex = C of int | R of int | A of ex * ex
type stm =
  | Ld of int * int list
  | St of (int * ex) list
  | Cas of int * int list * ex list * ex list * int option   (* the sixth item, if any: a register for success *)
  | Casb of int * int list * ex list * ex list   (* "casb": the register receives 1 on success, 0 on failure *)
  | F of fk
  | Sld of int
  | If of ex * int * stm list * stm list
  | Mv of int * ex

let consts = ref [0]
let addc v = if not (List.mem v !consts) then consts := v :: !consts

let parse ctx_json =
  let mr = ref (-1) in
  let reg r = if r > !mr then mr := r in
  let rec ex j =
    match U.to_list j with
    | [`String "c"; v] -> let v = U.to_int v mod 8 in addc v; C v
    | [`String "r"; v] -> let v = U.to_int v in reg v; R v
    | [_; a; b] -> A (ex a, ex b)
    | _ -> failwith "expr" in
  let ints j = match j with `List l -> List.map U.to_int l | j -> [U.to_int j] in
  let rec stm j : stm list =
    match U.to_list j with
    | [`String "ld"; r; cs] ->
        let r = U.to_int r and cs = ints cs in reg (r + List.length cs - 1); [Ld (r, cs)]
    | [`String "st"; cs; es] ->
        [St (List.stable_sort (fun a b -> compare (fst a) (fst b)) (List.combine (ints cs) (List.map ex (U.to_list es))))]
    | [`String "casb"; r; c; e; n] ->
        let r = U.to_int r in reg r;
        let es j = match c with `List _ -> List.map ex (U.to_list j) | _ -> [ex j] in
        [Casb (r, ints c, es e, es n)]
    | (`String "cas") :: r :: c :: e :: n :: more ->
        let r = U.to_int r in reg r;
        let ok = match more with [] -> None | o :: _ -> let o = U.to_int o in reg o; Some o in
        let es j = match c with `List _ -> List.map ex (U.to_list j) | _ -> [ex j] in
        [Cas (r, ints c, es e, es n, ok)]
    | [`String "f"; ps] ->
        let ps = List.map U.to_string (U.to_list ps) in
        let wl = List.mem "sl" ps in    (* 2.3.2: every evaluation of a fence that withholds loads *)
        List.map (fun p -> F (match p with
          | "ll" -> if wl then FW FLl else FLl | "ss" -> if wl then FW FSs else FSs
          | "ls" -> if wl then FW FLs else FLs | "sl" -> FSl | _ -> failwith "prop")) ps
    | [`String "guard"] -> [F FFull]
    | [`String "op"; n] -> [F (FNone (U.to_int n))]    (* accesses nothing, is no fence *)
    | [`String "if"; e; k; a; b] ->
        let e = ex e in let k = U.to_int k mod 8 in addc k; [If (e, k, block a, block b)]
    | [`String "mv"; r; e] -> let r = U.to_int r in reg r; [Mv (r, ex e)]
    | _ -> failwith "stm"
  and block j = List.concat_map stm (U.to_list j) in
  let b = block ctx_json in (b, !mr)

let rec nslots b = List.fold_left (fun n s -> n + match s with
  | Ld _ | St _ | Cas _ | Casb _ | F _ | Sld _ -> 1 | If (_, _, a, b) -> nslots a + nslots b | Mv _ -> 0) 0 b

let rec eval env = function C v -> v | R i -> env.(i) | A (a, b) -> (eval env a + eval env b) mod 8

let pos x l = let rec go i = function [] -> failwith "pos" | y :: l -> if x = y then i else go (i+1) l in go 0 l

(* walks the structured code; stops with the instruction of slot k, or runs to the end (k = -1) *)
exception Found of instr
let walk body nreg (r : int -> int) (k : int) : int array =
  let env = Array.make (max 1 nreg) 0 in
  let slot = ref 0 in
  let rec go live = function
    | Mv (x, e) -> if live then env.(x) <- eval env e
    | If (e, v, a, b) ->
        let t = live && eval env e = v and f = live && eval env e <> v in
        List.iter (go t) a; List.iter (go f) b
    | s ->
        let j = !slot in incr slot;
        if j = k then raise (Found (
          if not live then (match s with F _ -> INop
            | _ -> ILd (ty0, [], (fun _ -> false)))
          else match s with
            | Ld (_, cs) -> ILd (ty0, List.sort compare cs, (fun _ -> true))
            | St l -> let vs = List.map (fun (_, e) -> eval env e) l in
                ISt (ty0, List.map fst l, (fun _ -> true), (fun _ -> enc vs))
            | Cas (_, cs, es, ns, _) | Casb (_, cs, es, ns) ->
                let e = enc (List.map (eval env) es) and n = enc (List.map (eval env) ns) in
                ICas (ty0, cs, (fun _ -> true), (fun _ -> onerep e), (fun _ -> n))
            | F f -> IFn f
            | _ -> INop));
        if live then (match s with
          | Ld (x, cs) ->
              let vs = Array.of_list (projs (List.length cs) (r j)) in
              let sorted = List.sort compare cs in
              List.iteri (fun i c -> env.(x + i) <- vs.(pos c sorted)) cs
          | Cas (x, cs, _, _, ok) -> env.(x) <- List.hd (projs (List.length cs) (vv (r j)));
              (match ok with Some o -> env.(o) <- r j mod 2 | None -> ())
          | Casb (x, _, _, _) -> env.(x) <- r j mod 2
          | _ -> ())
  and vv a = a / 2 in
  List.iter (go true) body; env

let mkins body nreg : int -> (int -> int) -> instr =
  fun k r -> try ignore (walk body nreg r k); INop with Found i -> i

let rec flat b = List.concat_map (function If (_, _, a, b) -> flat a @ flat b | Mv _ -> [] | s -> [s]) b


exception Timeout
type info = { body : stm list; nreg : int; flat : stm array }
(* --nomemo, --full, --il *)
let nomemo = ref false
let full = ref false
let ilflag = ref false
let il_count : (string, int) Hashtbl.t = Hashtbl.create 8
let bump k = Hashtbl.replace il_count k (1 + try Hashtbl.find il_count k with Not_found -> 0)
let shape_okb (t : trace) (x : part) =
  match x.pkd with KLd _ | KCl _ -> true | _ -> x.pobs = []
let entries rel key = List.filter_map (fun (k, b) -> if k = key then Some b else None) rel

let run_prog ~limit ~prune (d : J.t) =
  consts := [0];
  let ctxs = List.map parse (U.to_list (U.member "ctx" d)) in
  let inits = match U.member "init" d with `List l -> List.map (fun v -> U.to_int v mod 8) l | _ -> [] in
  List.iter addc inits;
  ini := (fun x -> match List.nth_opt inits x with Some v -> v | None -> 0);
  let infos = Array.of_list (List.map (fun (b, mr) -> { body = b; nreg = mr + 1; flat = Array.of_list (flat b) }) ctxs) in
  if !full then consts := [0;1;2;3;4;5;6;7];
  let fresh = List.filter (fun v -> not (List.mem v !consts)) [0;1;2;3;4;5;6;7] in
  let univ = List.sort compare !consts @ (match fresh with v :: _ -> [v] | [] -> []) in
  let p : prog = Array.to_list (Array.map (fun i -> mkins i.body i.nreg) infos) in
  let nctx = Array.length infos in
  let nN = Array.fold_left (fun m i -> max m (Array.length i.flat)) 0 infos in
  let rec tuples n = if n = 0 then [[]] else List.concat_map (fun v -> List.map (fun t -> v :: t) (tuples (n-1))) univ in
  let vals = Array.map (fun i ->
    let ld = ref [] and cas = ref [] and dom = Hashtbl.create 8 in
    Array.iteri (fun k s -> match s with
      | Ld (_, cs) -> ld := k :: !ld; Hashtbl.replace dom k (List.map enc (tuples (List.length cs)))
      | Cas (_, cs, _, _, _) | Casb (_, cs, _, _) -> ld := k :: !ld; cas := k :: !cas; Hashtbl.replace dom k (List.map enc (tuples (List.length cs)))
      | _ -> ()) i.flat;
    valuations (List.rev !ld) (fun k -> Hashtbl.find dom k) (List.rev !cas)) infos in
  let t0 = Unix.gettimeofday () in
  let check_time () = if Unix.gettimeofday () -. t0 > limit then raise Timeout in
  let outs = Hashtbl.create 16 in
  let memo = Hashtbl.create 4096 in
  let states = ref 0 in

  let writes t x =
    List.filteri (fun _ _ -> true) (List.mapi (fun i q -> (i, q)) t)
    |> List.filter_map (fun (i, q) -> if List.mem x (wcells q.pkd) then Some i else None) in
  let obs_choices t xs =
    List.fold_right (fun x acc ->
      List.concat_map (fun w -> List.map (fun o -> (x, w) :: o) acc)
        (None :: List.map (fun i -> Some i) (writes t x))) xs [[]] in

  let rec subsets = function [] -> [[]] | a :: l -> let s = subsets l in s @ List.map (fun t -> a :: t) s in
  let rec rels = function
    | [] -> [[]]
    | k :: l -> let s = rels l in
        s @ List.map (fun t -> (k, true) :: t) s @ List.map (fun t -> (k, false) :: t) s in
  let subset a b = List.for_all (fun x -> List.mem x b) a in

  (* the candidate kinds of part an evaluation can still take *)
  let kinds t e =
    let cs = icells e.ei in
    List.map (fun k -> (k, opof e k)) @@ match e.ei with
    | ILd _ -> if e.elp = None then [KLd cs] else []
    | ISt _ -> if e.esp = None then [KSt (cs, e.evs)] else []
    | ICas _ ->
        (match e.elp with
         | None -> [KCl (cs, true); KCl (cs, false)]
         | Some l -> if e.esp = None && partwill t l
             then [KCs (cs, e.evs, l, true); KCs (cs, e.esym, l, false)] else [])
    | IFn f -> if e.esp = None then [KF f] else []
    | INop -> [] in

  let moves_raw t c =
    let cnt = ccnt t c and rel = crel t c in
    let v = vals.(c) in
    let act = actual p t c nN in
    let front = List.find_opt (fun e -> not (complete t e)) act in
    let found = ref [] in   (* (kind, J, R) accepted, minimal *)
    (match front with
     | None -> ()
     | Some e ->
         List.iter (fun (k, o) ->
           let x = { pctx = c; pkd = k; pobs = []; pcnt = []; prel = []; pop = o } in
           if inorder p t x nN then found := ((k, o), [], []) :: !found) (kinds t e));
    let perf cn nu = perform p c t cn rel false nu nN in
    let pend = List.sort_uniq compare (List.concat_map (fun nu ->
      List.filter_map (fun e -> if is_load e.ei && e.elp = None && not (List.mem e.eslot cnt) then Some e.eslot else None)
        (perf cnt nu)) v) in
    let js = List.stable_sort (fun a b -> compare (List.length a) (List.length b)) (subsets pend) in
    List.iter (fun jj ->
      check_time ();
      let cn = cnt @ jj in
      let cands = List.sort_uniq compare (List.concat_map (fun nu -> List.concat_map (kinds t) (perf cn nu)) v) in
      let keys =
        List.concat (List.mapi (fun i q -> match q.pkd with
          | KCl _ when q.pctx = c && storeof i 0 t = None && relfind rel (RT i) = None -> [RT i]
          | _ -> []) t)
        @ List.filter_map (fun k -> match infos.(c).flat.(k) with
            | Cas _ when relfind rel (RS k) = None -> Some (RS k) | _ -> None) cn in
      let rs = List.stable_sort (fun a b -> compare (List.length a) (List.length b)) (rels keys) in
      List.iter (fun r ->
        List.iter (fun ((kd, o) as k) ->
          if not (List.exists (fun (k', j', r') -> k' = k && subset j' jj && subset r' r) !found) then begin
            let x = { pctx = c; pkd = kd; pobs = []; pcnt = jj; prel = r; pop = o } in
            (* shape (the observed writes) does not enter the condition: checked by obs_choices *)
            if earlyb p v t x nN then (check_time (); found := (k, jj, r) :: !found)
          end) cands) rs) js;
    !found in

  (* the accepted (kind, J, R) of a context depend only on that context's parts and the values they
     observed: cache them, with times renamed to indices among the context's parts *)
  let cache = Hashtbl.create 4096 in
  let satisfiable t' =
    List.for_all (fun c ->
      let cn = ccnt t' c and rel = crel t' c in
      rel = [] || List.for_all (fun nu ->
        List.for_all (fun e -> match e.ei with
          | ICas _ ->
              let bs = entries rel (RS e.eslot) @ (match e.elp with Some l -> entries rel (RT l) | None -> []) in
              let st = match e.elp with Some l -> (match storeof l 0 t' with Some (_, o) -> [o] | None -> []) | None -> [] in
              List.for_all (fun b -> b = e.eok) (bs @ st) && (not e.eok || bs = [] || fits_exp e.eexp e.esym)
          | _ -> true) (perform p c t' cn rel false nu nN)) vals.(c))
      (List.init nctx Fun.id) in
  let moves t c =
    let mine = List.filter (fun (_, q) -> q.pctx = c) (List.mapi (fun i q -> (i, q)) t) in
    let glob = Array.of_list (List.map fst mine) in
    let loc g = let rec go i = if glob.(i) = g then i else go (i + 1) in go 0 in
    let rkey f = function RT l -> RT (f l) | k -> k in
    let kind f = function KCs (a, b, l, ok) -> KCs (a, b, f l, ok) | k -> k in
    let key = Marshal.to_string (c, List.map (fun (_, q) ->
      (kind loc q.pkd, List.map (fun (x, w) -> (x, (match w with None -> -1 | Some w -> wval t w x), w <> None)) q.pobs,
       q.pcnt, List.map (fun (k, b) -> (rkey loc k, b)) q.prel, q.pop)) mine) [Marshal.No_sharing] in
    let found = match Hashtbl.find_opt cache key with
      | Some l -> List.map (fun ((k, o), j, r) -> ((kind (Array.get glob) k, o), j, List.map (fun (k, b) -> (rkey (Array.get glob) k, b)) r)) l
      | None ->
          let l = moves_raw t c in
          Hashtbl.add cache key (List.map (fun ((k, o), j, r) -> ((kind loc k, o), j, List.map (fun (k, b) -> (rkey loc k, b)) r)) l);
          l in
    List.concat_map (fun ((k, op), jj, r) ->
      let mk o = [ { pctx = c; pkd = k; pobs = o; pcnt = jj; prel = r; pop = op } ] in
      match k with
      | KLd xs | KCl (xs, _) -> List.concat_map mk (obs_choices t xs)
      | _ -> mk []) found in

  (* the parts of t with the trace before each *)
  let before t = let rec go pre = function [] -> [] | q :: l -> (List.rev pre, q) :: go (q :: pre) l in go [] t in
  (* the one condition of an early part that needs the whole execution *)
  let back_ok t = !wide || List.for_all (fun (t0, x) ->
    inorder p t0 x nN || back_operandsb p vals.(x.pctx) nN t t0 x) (before t) in

  (* canonical form: times renamed to (context, index within the context) *)
  let key t =
    let tbl = Hashtbl.create 16 and count = Array.make nctx 0 in
    List.iteri (fun i q -> Hashtbl.replace tbl i (q.pctx * 64 + count.(q.pctx)); count.(q.pctx) <- count.(q.pctx) + 1) t;
    let ren i = Hashtbl.find tbl i in
    let rset s = List.sort compare (List.map ren s) in
    let kn = knows t in
    let wc = Array.of_list kn.wconv and ab = Array.of_list kn.atB and al = Array.of_list kn.atLB in
    let parts = List.mapi (fun i q ->
      let pk = match q.pkd with KCs (a, b, l, ok) -> KCs (a, b, ren l, ok) | k -> k in
      (ren i, (pk, q.pop), List.map (fun (x, w) -> (x, Option.map ren w)) q.pobs, List.sort compare q.pcnt,
       List.sort compare (List.map (fun (k, b) -> ((match k with RT l -> RT (ren l) | k -> k), b)) q.prel),
       rset wc.(i), rset ab.(i), rset al.(i))) t in
    let ctxk = List.init nctx (fun c -> (rset (kn.held c), rset (kn.conv c), rset (kn.bnd c), rset (kn.lbnd c))) in
    (* which store backs were early: back_ok asks for it at the end *)
    let early_back = if !wide then [] else
      List.concat (List.mapi (fun i (t0, q) -> match q.pkd with
        | KCs (_, _, _, false) when not (inorder p t0 q nN) -> [ren i]
        | _ -> []) (before t)) in
    Marshal.to_string (List.sort compare parts, ctxk, rset kn.pub, List.sort compare early_back) [Marshal.No_sharing] in

  let finish t =
    if finishedb p nN t && back_ok t then
      List.iter (fun ch ->
        let wo = wofun ch in
        let regs = List.init nctx (fun c ->
          let r = actregs p t c nN in
          let env = walk infos.(c).body infos.(c).nreg r (-1) in
          List.init infos.(c).nreg (fun i -> env.(i))) in
        let mem = List.init (U.to_int (U.member "cells" d)) (fun x -> outmem t wo x) in
        Hashtbl.replace outs (regs @ [mem]) ()) (orders p nN t) in

  let rec dfs t =
    let k = key t in
    if !nomemo || not (Hashtbl.mem memo k) then begin
      Hashtbl.add memo k ();
      incr states;
      check_time ();
      if !states > 1_500_000 then raise Timeout;
      let done_ = List.for_all (fun c -> List.for_all (complete t) (actual p t c nN)) (List.init nctx Fun.id) in
      if done_ then finish t;
      for c = 0 to nctx - 1 do
        List.iter (fun x ->
          if shape_okb t x && satisfiable (t @ [x]) then begin
            let t' = t @ [x] in
            let isacc = match x.pkd with KF _ -> false | _ -> true in
            if not (prune && isacc && orders p nN t' = []) then dfs t'
          end) (moves t c)
      done
    end in
  let given l =
    let part_of t j =
      let num f = U.to_int (U.member f j) and ints f = match U.member f j with `Null -> [] | a -> List.map U.to_int (U.to_list a) in
      let flag f = (match U.member f j with `Null -> true | b -> U.to_bool b) in
      let pk = match U.to_string (U.member "k" j) with
        | "ld" -> KLd (ints "x") | "st" -> KSt (ints "x", ints "v") | "cl" -> KCl (ints "x", flag "will")
        | "cs" -> KCs (ints "x", ints "v", num "l", flag "ok")
        | "guard" -> KF FFull | s -> failwith ("part " ^ s) in
      let obs = match U.member "obs" j with `Null -> [] | a ->
        List.map (fun p -> match U.to_list p with
          | [x; w] -> (U.to_int x, let w = U.to_int w in if w < 0 then None else Some w)
          | _ -> failwith "obs") (U.to_list a) in
      let rel = match U.member "rel" j with `Null -> [] | a ->
        List.map (fun p -> match U.to_list p with
          | [`String kd; k; b] -> ((if kd = "RS" then RS (U.to_int k) else RT (U.to_int k)), U.to_bool b)
          | _ -> failwith "rel") (U.to_list a) in
      let c = num "c" and cnt = ints "cnt" in
      let mk oex = { pctx = c; pkd = pk; pobs = obs; pcnt = cnt; prel = rel; pop = { oty = ty0; oex } } in
      match pk with
      | KCs (_, _, l, true) ->
          let expected = List.sort_uniq compare (List.concat_map (fun nu ->
            List.filter_map (fun e -> if e.elp = Some l && is_cas e.ei then Some e.eexp else None)
              (perform p c t (ccnt t c @ cnt) (crel t c @ rel) false nu nN)) vals.(c)) in
          let fits x = (inorder p t x nN || earlyb p vals.(c) t x nN) && satisfiable (t @ [x]) in
          (match List.find_opt fits (List.map mk expected) with Some x -> x | None -> mk [])
      | _ -> mk [] in
    let t = List.fold_left (fun t j ->
      let x = part_of t j in
      let io = inorder p t x nN && x.pcnt = [] && x.prel = [] in
      let ea = not (inorder p t x nN) && earlyb p vals.(x.pctx) t x nN in
      if not (shape_okb t x && (io || ea) && satisfiable (t @ [x])) then
        failwith (Printf.sprintf "part %d refused (shape %b)" (List.length t) (shape_okb t x));
      t @ [x]) [] l in
    if not (finishedb p nN t) then failwith "not finished";
    if not (back_ok t) then failwith "operand values of an early store back";
    finish t in
  (* the step of M.2.6.10 as a test: every interleaving (weak compare and swap included, with and
     without a store back), each access performed as a whole, is an admissible execution *)
  let il_run () =
    let seen = Hashtbl.create 4096 in
    let io_ok t x = shape_okb t x && inorder p t x nN && satisfiable (t @ [x]) in
    let rec go (t : trace) (pc : int array) (regs : int array array) =
      let key = Marshal.to_string (t, pc) [Marshal.No_sharing] in
      if not (Hashtbl.mem seen key) then begin
        Hashtbl.add seen key (); check_time ();
        if Array.for_all (fun k -> k >= nN) pc then begin
          bump "il_runs";
          if not (finishedb p nN t) then bump "FAIL_il_notfinished"
          else if orders p nN t = [] then bump "FAIL_il_noorder"
        end else
          Array.iteri (fun c k ->
            if k < nN then begin
              let r = regs.(c) in
              let rf j = if j < Array.length r then r.(j) else 0 in
              let i = ins p c k rf in
              let adv parts v =
                let rec add t = function
                  | [] -> Some t
                  | x :: l -> if io_ok t x then add (t @ [x]) l else None in
                match add t parts with
                | None -> bump "FAIL_il_refused"
                | Some t' ->
                    let pc' = Array.copy pc and regs' = Array.map Array.copy regs in
                    pc'.(c) <- k + 1; (match v with Some v -> regs'.(c).(k) <- v | None -> ());
                    go t' pc' regs' in
              let mk kd obs = { pctx = c; pkd = kd; pobs = obs; pcnt = []; prel = []; pop = { oty = tyof i; oex = [] } } in
              let lastw x =
                let res = ref None in
                List.iteri (fun n q -> match q.pkd with
                  | KSt (xs, _) | KCs (xs, _, _, _) -> if List.mem x xs then res := Some n
                  | _ -> ()) t; !res in
              let value x = match lastw x with
                | None -> outmem [] (fun _ -> []) x
                | Some w -> outmem t (fun _ -> [w]) x in
              let obs xs = List.map (fun x -> (x, lastw x)) xs in
              if not (executes i rf) then adv [] None else
              match i with
              | ILd (_, xs, _) -> adv [mk (KLd xs) (obs xs)] (Some (enc (List.map value xs)))
              | ISt (_, xs, _, v) -> adv [mk (KSt (xs, projs (List.length xs) (v rf))) []] None
              | ICas (_, xs, _, e, n) ->
                  let vs = List.map value xs in
                  let m = fits_exp (projs (List.length xs) (e rf)) vs in
                  let l = List.length t in
                  let res ok = Some (2 * enc vs + if ok then 1 else 0) in
                  let won = mk (KCs (xs, projs (List.length xs) (n rf), l, true)) [] in
                  let won = { won with pop = { oty = tyof i; oex = projs (List.length xs) (e rf) } } in
                  if m then adv [mk (KCl (xs, true)) (obs xs); won] (res true);
                  adv [mk (KCl (xs, false)) (obs xs)] (res false);
                  adv [mk (KCl (xs, true)) (obs xs); mk (KCs (xs, vs, l, false)) []] (res false)
              | IFn f -> adv [mk (KF f) []] None
              | INop -> adv [] None
            end) pc
      end in
    go [] (Array.make nctx 0) (Array.init nctx (fun _ -> Array.make (max 1 nN) 0)) in
  let ok = try (match U.member "trace" d with
      | `Null -> if !ilflag then il_run () else dfs []
      | l -> given (U.to_list l)); true with
    | Timeout | Stack_overflow -> false
    | Failure m -> Printf.eprintf "TRACE %s: %s\n%!" (J.to_string (U.member "id" d)) m; false in
  (ok, Hashtbl.fold (fun k () l -> k :: l) outs [], !states)


let () =
  let limit = ref 10. and prune = ref true and files = ref [] and stats = ref false in
  let rec args = function
    | "--limit" :: v :: l -> limit := float_of_string v; args l
    | "--il" :: l -> ilflag := true; args l
    | "--wide" :: l -> wide := true; args l
    | "--nomemo" :: l -> nomemo := true; args l
    | "--full" :: l -> full := true; args l
    | "--noprune" :: l -> prune := false; args l
    | "--stats" :: l -> stats := true; args l
    | f :: l -> files := f :: !files; args l
    | [] -> () in
  args (List.tl (Array.to_list Sys.argv));
  List.iter (fun f ->
    let ic = open_in f in
    (try while true do
      let line = input_line ic in
      if String.trim line <> "" then begin
        let d = J.from_string line in
        let id = U.member "id" d in
        let t0 = Unix.gettimeofday () in
        let ok, outs, n = run_prog ~limit:!limit ~prune:!prune d in
        let j = if ok then
            `Assoc ["id", id; "outcomes", `List (List.map (fun o ->
              `List (List.map (fun l -> `List (List.map (fun v -> `Int v) l)) o)) (List.sort compare outs))]
          else `Assoc ["id", id; "outcomes", `Null; "unfinished", `Bool true] in
        print_endline (J.to_string j);
        if !ilflag then begin
          Printf.eprintf "IL %s%s\n%!" (J.to_string id) (Hashtbl.fold (fun k v a -> a ^ Printf.sprintf " %s=%d" k v) il_count "");
          Hashtbl.reset il_count end;
        if !stats then Printf.eprintf "# %s %.3fs states=%d\n%!" (J.to_string id) (Unix.gettimeofday () -. t0) n;
        flush stdout
      end
    done with End_of_file -> ());
    close_in ic) (List.rev !files)
