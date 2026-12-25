(* The walk under nu equals the run, for every prefix of the execution's trace, and therefore every
   part of the context has an evaluation in the walk of the whole trace.

   The run: at slot k the context observes rs k and a joint access succeeds as ro k says.  nu is
   what the run defines.  A walk is the run where each slot takes the run's values.
   Here: if that holds for the whole trace, it holds for every prefix, with any of the
   commitments made by then (Persistence.agree for an arbitrary valuation), and the requirement the
   text makes of an early part at its own time therefore finds its evaluation in the whole walk. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence.
Import ListNotations.

(* ---------- the reference ----------
   A walk of one context under a valuation, against a REFERENCE: what the context does when slot k
   observes rs k and a joint access there succeeds as ro k says (an interleaving is such a thing,
   and so is the execution).  The walk is the reference as long as, at every slot, the symbols and
   the outcome it takes, from the parts of the trace where it has them and from the valuation where
   not, are the reference's. *)
Section Ref.
Context {Ini : Init}.
Variables (p : prog) (c : nat) (rs : nat -> list val) (ro : nat -> bool).
Variables (t : trace) (cnt : list nat) (rel : list (rkey * bool)) (act : bool) (nu : valu).

Definition walk (N : nat) := wrun p c t cnt rel act nu N.

(* what the walk takes at slot k is what the reference has there *)
Definition takes (k : nat) : Prop :=
  let '(r, used, out) := walk k in
  let i := ins p c k r in
  executes i r = true ->
  let xs := icells i in
  let supposed := let s := projs (length xs) (fill (length xs) (vf nu k)) in if memn k cnt then counted_sym out i s else s in
  match i with
  | ILd m _ _ =>
      match take t c (KLd xs, opT m) used with Some q => map (osym t (partobs t q)) xs | None => supposed end = rs k
  | ICas m _ _ e _ =>
      let lp := take t c (KCl xs true, opT m) used in
      let sym := match lp with Some q => map (osym t (partobs t q)) xs | None => supposed end in
      sym = rs k /\
      match match lp with Some q => storeof q 0 t | None => None end with
      | Some (_, o) => o
      | None => if act then false else
                match match lp with Some q => relfind rel (RT q) | None => None end with
                | Some b => b
                | None => match relfind rel (RS k) with Some b => b | None => vg nu k && fits_exp (projs (length xs) (e r)) sym end
                end
      end = ro k
  | _ => True
  end.

End Ref.

Section Run.
Context {Ini : Init}.
Variables (p : prog) (N c : nat) (rs : nat -> list val) (ro : nat -> bool).
Variables (t : trace) (cnt : list nat) (rel : list (rkey * bool)).
Hypotheses (W : wf p) (R : run p N t).

Definition nur : valu := mkV (fun k => enc (rs k)) ro.
Definition wT (n : nat) : wstate := walk p c t cnt rel false nur n.

(* what the run is at slot k, stated on the walk of the whole trace below k *)
Definition run_ok (k : nat) : Prop :=
  let '(r, used, out) := wT k in
  let i := ins p c k r in
  executes i r = true ->
  (is_load i = true -> projs (length (icells i)) (fill (length (icells i)) (enc (rs k))) = rs k) /\       (* one symbol per cell *)
  (is_load i = true -> memn k cnt = true -> counted_sym out i (rs k) = rs k) /\ (* a counted load *)
  match i with
  | ICas _ _ _ e _ => ro k = true -> fits_exp (projs (length (icells i)) (e r)) (rs k) = true    (* success is permitted *)
  | _ => True
  end.
(* a list of reliances that the run satisfies *)
Definition relied_ok (n : nat) (cnt' : list nat) (rel' : list (rkey * bool)) : Prop :=
  (forall j, memn j cnt' = true -> memn j cnt = true) /\
  forall k b, k < n ->
    (* asked only where slot k is a joint access that executes: elsewhere nothing is read *)
    is_cas (ins p c k (rg_ (wT k))) = true -> executes (ins p c k (rg_ (wT k))) (rg_ (wT k)) = true ->
    (relfind rel' (RS k) = Some b -> ro k = b) /\
    (forall q, let '(r, used, out) := wT k in
       take t c (KCl (icells (ins p c k r)) true, opT (tyof (ins p c k r))) used = Some q -> relfind rel' (RT q) = Some b -> ro k = b).

(* the outcome a happened store part shows is one the run has: the walk took it from the part *)
Lemma relied_shown : forall n cnt' rel' y, (forall k, k < n -> takes p c rs ro t cnt rel false nur k) ->
  (forall l ok, ownsh y = [(RT l, ok)] -> exists s, storeof l 0 t = Some (s, ok)) ->
  relied_ok n cnt' rel' -> relied_ok n cnt' (rel' ++ ownsh y).
Proof.
  intros n cnt' rel' y Tk So [Sub Rel]. split; [exact Sub|]. intros k b Lk Ic X.
  destruct (Rel k b Lk Ic X) as [A B].
  assert (F : forall key, relfind (rel' ++ ownsh y) key = Some b ->
            relfind rel' key = Some b \/ exists l, key = RT l /\ ownsh y = [(RT l, b)]).
  { intros key H. unfold relfind in *. clear - H. induction rel' as [|[k0 b0] R9 IH]; cbn [app find fst] in *.
    - right. unfold ownsh in *. destruct (pkd y) as [| | |xs vs l ok|]; cbn [find fst] in H; try discriminate H.
      destruct key as [j|j]; cbn [rkey_eqb] in H; [|discriminate H]. destruct (Nat.eqb_spec l j) as [->|]; [|discriminate H].
      injection H as ->. exists j. auto.
    - destruct (rkey_eqb k0 key); [auto|exact (IH H)]. }
  split.
  - intros H. destruct (F _ H) as [H1|(l & Q & _)]; [exact (A H1)|discriminate Q].
  - specialize (Tk k Lk). unfold takes in Tk. unfold wT in *.
    destruct (walk p c t cnt rel false nur k) as [[r u] o]. unfold rg_ in Ic, X. cbn [fst] in Ic, X.
    intros q Tq H. destruct (F _ H) as [H1|(l & Q & Sh)]; [exact (B q Tq H1)|]. injection Q as ->.
    destruct (So l b Sh) as (s & St_). specialize (Tk X). destruct (ins p c k r) as [| |md xs g e nw| |]; try discriminate Ic.
    cbv zeta in Tk. cbn [tyof icells] in Tk, Tq. destruct Tk as [_ Tk]. rewrite Tq, St_ in Tk. symmetry. exact Tk.
Qed.

Lemma counted_trunc : forall m out i sup, counted_sym (map (trunc m) out) i sup = counted_sym out i sup.
Proof.
  intros. unfold counted_sym. rewrite find_trunc. destruct (find _ out) as [y|]; reflexivity.
Qed.

Theorem walk_prefix : forall m cnt' rel' n, m <= length t -> relied_ok n cnt' rel' ->
  (forall k, k < n -> takes p c rs ro t cnt rel false nur k) -> (forall k, k < n -> run_ok k) ->
  let v := walk p c (firstn m t) cnt' rel' false nur n in
  (forall j, rg_ v j = rg_ (wT n) j) /\ used_ v = below m (used_ (wT n)) /\ outs v = map (trunc m) (outs (wT n)).
Proof.
  intros m cnt' rel' n Lm [Sub Rel] Tk Ok. cbv zeta.
  assert (G : forall k, k <= n ->
    let v := walk p c (firstn m t) cnt' rel' false nur k in
    (forall j, rg_ v j = rg_ (wT k) j) /\ used_ v = below m (used_ (wT k)) /\ outs v = map (trunc m) (outs (wT k)));
    [|exact (G n (le_n _))].
  induction k as [|k IH]; intros Lk; [repeat split|]. cbv zeta.
  destruct (IH ltac:(lia)) as (Er & Eu & Eo). clear IH.
  specialize (Tk k ltac:(lia)). specialize (Ok k ltac:(lia)).
  unfold takes in Tk. unfold run_ok in Ok. pose proof (fun b => Rel k b ltac:(lia)) as Rk.
  assert (ST : wT (S k) = vstep p c t cnt rel false nur (wT k) k) by apply wrun_S_nu.
  assert (SP : walk p c (firstn m t) cnt' rel' false nur (S k)
             = vstep p c (firstn m t) cnt' rel' false nur (walk p c (firstn m t) cnt' rel' false nur k) k) by apply wrun_S_nu.
  rewrite ST, SP. unfold wT in *. clear ST SP.
  set (vT := walk p c t cnt rel false nur k) in *. set (vP := walk p c (firstn m t) cnt' rel' false nur k) in *.
  clearbody vT vP. destruct vT as [[r u] o]. destruct vP as [[r' u'] o']. unfold rg_, used_, outs in Er, Eu, Eo |- *.
  cbn [fst snd] in Er, Eu, Eo. subst u' o'.
  assert (Ei : ins p c k r' = ins p c k r /\ ieval (ins p c k r) r' = ieval (ins p c k r) r).
  { destruct (W c k r r') as [E1 E2]; [intros j _; symmetry; apply Er|]. split; auto. }
  destruct Ei as [Ei Ev].
  assert (X : executes (ins p c k r) r' = executes (ins p c k r) r).
  { unfold executes, icond. rewrite Ev. reflexivity. }
  unfold vstep. rewrite Ei, X. destruct (executes (ins p c k r) r) eqn:Ex; cbn [negb]; [|cbn [fst snd]; auto].
  specialize (Tk eq_refl). specialize (Ok eq_refl). cbv zeta in Tk. destruct Ok as (Len & Cn & Per).
  assert (Upd : forall (a : val) j, upd r' k a j = upd r k a j).
  { intros a j. unfold upd. destruct (Nat.eqb j k); auto. }
  assert (Obs : forall q, q < m -> forall xs, map (osym (firstn m t) (partobs (firstn m t) q)) xs = map (osym t (partobs t q)) xs).
  { intros q Lq xs. apply map_ext. intros y.
    transitivity (osym (firstn m t ++ skipn m t) (partobs (firstn m t ++ skipn m t) q) y).
    - symmetry. apply osym_app.
      + exact (run_obs p N _ (run_prefix p N _ (skipn m t) ltac:(rewrite firstn_skipn; exact R))).
      + rewrite length_firstn. lia.
    - rewrite firstn_skipn. reflexivity. }
  (* what a load part or a supposition gives in the prefix *)
  assert (Sym : forall xs lp, is_load (ins p c k r) = true -> xs = icells (ins p c k r) ->
     match lp with Some q => map (osym t (partobs t q)) xs
       | None => if memn k cnt then counted_sym o (ins p c k r) (projs (length xs) (fill (length xs) (vf nur k))) else projs (length xs) (fill (length xs) (vf nur k)) end = rs k ->
     match cut m lp with Some q => map (osym (firstn m t) (partobs (firstn m t) q)) xs
       | None => if memn k cnt' then counted_sym (map (trunc m) o) (ins p c k r) (projs (length xs) (fill (length xs) (vf nur k)))
                 else projs (length xs) (fill (length xs) (vf nur k)) end = rs k).
  { intros xs lp Ld Exs H. assert (P : projs (length xs) (fill (length xs) (vf nur k)) = rs k) by (cbn [nur vf]; rewrite Exs; exact (Len Ld)).
    assert (Open : (if memn k cnt' then counted_sym (map (trunc m) o) (ins p c k r) (projs (length xs) (fill (length xs) (vf nur k)))
                    else projs (length xs) (fill (length xs) (vf nur k))) = rs k).
    { rewrite P, counted_trunc. destruct (memn k cnt') eqn:M; [exact (Cn Ld (Sub _ M))|reflexivity]. }
    destruct lp as [q|]; unfold cut; [|exact Open]. destruct (Nat.ltb_spec q m); [|exact Open].
    rewrite Obs by assumption. exact H. }
  destruct (ins p c k r) as [md xs g|md xs g w|md xs g e nw|f|] eqn:I.
  - (* a load *)
    cbn [tyof icells] in *. rewrite take_cut.
    pose proof (Sym (dd xs) (take t c (KLd (dd xs), opT md) u) eq_refl eq_refl Tk) as S9.
    rewrite S9, Tk. cbn [fst snd map]. split; [intros j; apply Upd|]. split; [|reflexivity].
    unfold cut. destruct (take t c (KLd (dd xs), opT md) u) as [q|]; [|reflexivity].
    unfold below. cbn [filter]. destruct (Nat.ltb q m); reflexivity.
  - (* a store *)
    assert (Ew : w r' = w r) by (cbn [ieval] in Ev; injection Ev as _ Ev; exact Ev).
    rewrite Ew, take_cut. cbn [tyof icells fst snd map]. split; [exact Er|]. split; [|reflexivity].
    unfold cut. destruct (take t c (KSt (dd xs) (projs (length (dd xs)) (w r)), opT md) u) as [q|]; [|reflexivity]. unfold below. cbn [filter]. destruct (Nat.ltb q m); reflexivity.
  - (* a joint access *)
    cbn [tyof icells] in *.
    assert (Een : e r' = e r /\ nw r' = nw r) by (cbn [ieval] in Ev; injection Ev as _ E1 E2; auto).
    rewrite (proj1 Een), (proj2 Een), take_cut.
    destruct Tk as [Ts Tok].
    pose proof (Sym (dd xs) (take t c (KCl (dd xs) true, opT md) u) eq_refl eq_refl Ts) as S9.
    rewrite S9. rewrite Ts in Tok |- *. set (lp := take t c (KCl (dd xs) true, opT md) u) in *.
    set (st := match lp with Some q => storeof q 0 t | None => None end) in *.
    (* the store part is after the load part *)
    assert (After : forall q s o0, lp = Some q -> storeof q 0 t = Some (s, o0) -> q < s).
    { intros q s o0 _ So. destruct (storeof_spec _ _ _ _ _ So) as (a0 & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
      assert (Rq : run p N (firstn (S s) t)) by exact (run_prefix p N _ (skipn (S s) t) ltac:(rewrite firstn_skipn; exact R)).
      destruct (run_linked p N _ Rq s a0 ys vs q o0) as (q' & w' & Hq' & _ & Kq); [|exact Ka|].
      { rewrite nth_error_firstn. destruct (Nat.ltb_spec s (S s)); [exact Ha|lia]. }
      rewrite nth_error_firstn in Hq'. destruct (Nat.ltb_spec q (S s)) as [L9|]; [|discriminate].
      destruct (Nat.eq_dec q s) as [E9|]; [|lia]. rewrite E9, Ha in Hq'. injection Hq' as <-. rewrite Ka in Kq. discriminate. }
    assert (Stp : match cut m lp with Some q => storeof q 0 (firstn m t) | None => None end
                  = match st with Some (s, o0) => if Nat.ltb s m then Some (s, o0) else None | None => None end).
    { unfold st. destruct lp as [q|] eqn:L; [|reflexivity]. unfold cut. destruct (Nat.ltb_spec q m).
      - rewrite storeof_cut. cbn [Nat.add]. reflexivity.
      - destruct (storeof q 0 t) as [[s o0]|] eqn:So; [|reflexivity]. pose proof (After q s o0 eq_refl So).
        destruct (Nat.ltb_spec s m); [lia|reflexivity]. }
    rewrite Stp.
    (* the outcome in the prefix *)
    assert (Okp : match match st with Some (s, o0) => if Nat.ltb s m then Some (s, o0) else None | None => None end with
                  | Some (_, o0) => o0
                  | None => match match cut m lp with Some q => relfind rel' (RT q) | None => None end with
                            | Some b => b
                            | None => match relfind rel' (RS k) with Some b => b
                                      | None => vg nur k && fits_exp (projs (length (dd xs)) (e r)) (rs k) end
                            end
                  end = ro k).
    { assert (Rk' : forall b, (relfind rel' (RS k) = Some b -> ro k = b) /\
                  (forall q, lp = Some q -> relfind rel' (RT q) = Some b -> ro k = b)).

      { intros b. apply Rk; unfold rg_; cbn [fst]; rewrite ?I; [reflexivity|exact Ex]. }
      clear Rk. rename Rk' into Rk.
assert (Open : match match cut m lp with Some q => relfind rel' (RT q) | None => None end with
                     | Some b => b
                     | None => match relfind rel' (RS k) with Some b => b
                               | None => vg nur k && fits_exp (projs (length (dd xs)) (e r)) (rs k) end
                     end = ro k).
      { assert (Base : match relfind rel' (RS k) with Some b => b
                       | None => vg nur k && fits_exp (projs (length (dd xs)) (e r)) (rs k) end = ro k).
        { destruct (relfind rel' (RS k)) as [b|] eqn:Rr; [symmetry; exact (proj1 (Rk b) eq_refl)|]. cbn [nur vg].
          destruct (ro k) eqn:O; [|reflexivity]. cbn [andb]. exact (Per eq_refl). }
        destruct lp as [q|] eqn:L; [|exact Base]. unfold cut. destruct (q <? m); [|exact Base].
        destruct (relfind rel' (RT q)) as [b|] eqn:Rr; [|exact Base].
        symmetry. pose proof (proj2 (Rk b) q) as H9. rewrite ?I in H9. exact (H9 eq_refl Rr). }
      destruct st as [[s o0]|] eqn:S_; [|exact Open]. destruct (s <? m); [exact Tok|exact Open]. }
    rewrite Okp. rewrite Tok. cbn [fst snd map]. split; [intros j; apply Upd|]. split.
    + unfold cut, below. unfold st. destruct lp as [q|] eqn:L; [|reflexivity].
      destruct (storeof q 0 t) as [[s o0]|] eqn:So.
      * pose proof (After q s o0 eq_refl So).
        destruct (Nat.ltb_spec q m), (Nat.ltb_spec s m); try lia; cbn [filter];
          destruct (Nat.ltb_spec s m), (Nat.ltb_spec q m); try lia; reflexivity.
      * destruct (Nat.ltb_spec q m); cbn [filter]; destruct (Nat.ltb_spec q m); try lia; reflexivity.
    + f_equal. unfold trunc. cbn [eslot ei esym evs eexp eok elp esp]. f_equal. unfold cut, st.
      destruct lp as [q|] eqn:L; [|reflexivity]. destruct (storeof q 0 t) as [[s o0]|] eqn:So.
      * pose proof (After q s o0 eq_refl So). destruct (Nat.ltb_spec q m), (Nat.ltb_spec s m); try lia; reflexivity.
      * destruct (Nat.ltb_spec q m); reflexivity.
  - (* a fence *)
    rewrite take_cut. cbn [fst snd map]. split; [exact Er|]. split; [|reflexivity].
    unfold cut. destruct (take t c (KF f, opT ty0) u) as [q|]; [|reflexivity]. unfold below. cbn [filter]. destruct (Nat.ltb q m); reflexivity.
  - cbn [fst snd]. auto.
Qed.

Lemma lst_refl : forall a, lst_eqb a a = true.
Proof. intros. apply lst_eqb_eq. reflexivity. Qed.
(* a part alike that is not used is taken now or an earlier one is *)
Lemma take_some : forall s u m x, nth_error t m = Some x -> pctx x = c -> samesig (psig x) s = true -> ~ In m u ->
  exists q, take t c s u = Some q /\ q <= m.
Proof.
  intros s u m x Hx Cx Sx Nu. destruct (take t c s u) as [q|] eqn:E.
  - exists q. split; auto. exact (take_first t c s u q m x E Hx Cx Sx Nu).
  - exfalso. destruct (firstn_snoc t m x Hx) as (_ & E2 & Ln).
    assert (Tn : take (firstn m t ++ [x]) c s u <> None).
    { destruct (take (firstn m t) c s u) as [q|] eqn:E0.
      - rewrite (take_app _ [x] _ _ _ _ E0). discriminate.
      - rewrite take_new by exact E0. rewrite Ln, Cx, Nat.eqb_refl, Sx. cbn [andb].
        destruct (memn m u) eqn:M; [apply memn_in in M; contradiction|discriminate]. }
    destruct (take (firstn m t ++ [x]) c s u) as [q|] eqn:E1; [|congruence].
    pose proof (take_app _ (skipn (S m) t) _ _ _ _ E1) as H. rewrite <- app_assoc in H. cbn [app] in H.
    rewrite <- E2 in H. congruence.
Qed.
Lemma taken : forall s u m x, nth_error t m = Some x -> pctx x = c -> samesig (psig x) s = true ->
  take (firstn m t) c s (below m u) = None -> In m u \/ take t c s u = Some m.
Proof.
  intros s u m x Hx Cx Sx H. destruct (in_dec Nat.eq_dec m u) as [I|Nu]; [auto|]. right.
  destruct (take_some s u m x Hx Cx Sx Nu) as (q & E & L). rewrite take_cut, E in H. unfold cut in H.
  destruct (Nat.ltb_spec q m); [discriminate|]. replace q with m in E by lia. exact E.
Qed.
Lemma storeof_some : forall l m x xs vs ok, nth_error t m = Some x -> pkd x = KCs xs vs l ok ->
  exists s o, storeof l 0 t = Some (s, o) /\ s <= m.
Proof.
  intros l m x xs vs ok Hx K.
  assert (G : forall q i j y, nth_error q j = Some y -> pkd y = KCs xs vs l ok ->
            exists s o, storeof l i q = Some (s, o) /\ s <= i + j).
  { induction q as [|a q IH]; intros i j y H Ky; [destruct j; discriminate|]. cbn [storeof]. destruct j as [|j].
    - injection H as ->. rewrite Ky, Nat.eqb_refl. exists i, ok. split; [reflexivity|lia].
    - destruct (IH (S i) j y H Ky) as (s & o & E & L).
      destruct (pkd a) as [| | |ys ws l0 o0|]; try (exists s, o; split; [exact E|lia]).
      destruct (Nat.eqb l l0); [exists i, o0; split; [reflexivity|lia]|exists s, o; split; [exact E|lia]]. }
  destruct (G t 0 m x Hx K) as (s & o & E & L). eauto.
Qed.

(* at the slot where the walk of the prefix finds an evaluation that lacks the part, the walk of
   the whole trace has taken it *)
Theorem taken_at : forall m x cnt' rel' j e, nth_error t m = Some x -> pctx x = c -> relied_ok j cnt' rel' ->
  (forall k, k < j -> takes p c rs ro t cnt rel false nur k) -> (forall k, k < j -> run_ok k) -> j < N ->
  outs (walk p c (firstn m t) cnt' rel' false nur (S j)) = e :: outs (walk p c (firstn m t) cnt' rel' false nur j) ->
  lacks (psig x) e = true -> In m (used_ (wT (S j))).
Proof.
  intros m x cnt' rel' j e Hx Cx Rl Tk Ok Lj Eo Lk.
  assert (Lm : m <= length t).
  { assert (nth_error t m <> None) by congruence. apply nth_error_Some in H. lia. }
  destruct (walk_prefix m cnt' rel' j Lm Rl Tk Ok)
    as (Er & Eu & _).
  assert (ST : wT (S j) = vstep p c t cnt rel false nur (wT j) j) by apply wrun_S_nu.
  assert (SP : walk p c (firstn m t) cnt' rel' false nur (S j)
             = vstep p c (firstn m t) cnt' rel' false nur (walk p c (firstn m t) cnt' rel' false nur j) j) by apply wrun_S_nu.
  rewrite SP in Eo. rewrite ST. unfold wT in *. clear ST SP.
  destruct (walk p c t cnt rel false nur j) as [[r u] o]. destruct (walk p c (firstn m t) cnt' rel' false nur j) as [[r' u'] o'].
  unfold rg_, used_, outs in *. cbn [fst snd] in *. subst u'.
  assert (Ei : ins p c j r' = ins p c j r /\ ieval (ins p c j r) r' = ieval (ins p c j r) r).
  { destruct (W c j r r') as [E1 E2]; [intros i _; symmetry; apply Er|]. split; auto. }
  destruct Ei as [Ei Ev].
  assert (X : executes (ins p c j r) r' = executes (ins p c j r) r).
  { unfold executes, icond. rewrite Ev. reflexivity. }
  unfold vstep in Eo |- *. rewrite Ei, X in Eo. destruct (executes (ins p c j r) r); cbn [negb snd fst] in Eo |- *;
    [|apply (f_equal (@length _)) in Eo; cbn in Eo; lia].
  assert (Fin : forall s v, samesig (psig x) s = true -> take (firstn m t) c s (below m u) = None ->
     (forall q, take t c s u = Some q -> In q v) -> incl u v -> In m v).
  { intros s v Sx H Hq Hi. destruct (taken s u m x Hx Cx Sx H) as [I|E]; [apply Hi; exact I|apply Hq; exact E]. }
  destruct (ins p c j r) as [md xs g|md xs g w|md xs g en_ nw|f|] eqn:I; cbn [tyof icells snd fst] in Eo |- *;
    try (apply (f_equal (@length _)) in Eo; cbn in Eo; lia); injection Eo as <-; unfold lacks, psig, lacks_kcv, sameops in Lk; cbn [fst snd ei elp esp evs esym eexp eok] in Lk.
  - (* a load *)
    destruct (pkd x) as [ys| | | |] eqn:K; try discriminate Lk. apply andb_prop in Lk. destruct Lk as [Lk Lo]. apply andb_true_iff in Lk. destruct Lk as [L1 L2].
    destruct (take (firstn m t) c (KLd (dd xs), opT md) (below m u)) eqn:T9; [discriminate L1|].
    apply (Fin (KLd (dd xs), opT md)); [apply samesig_part; rewrite K; [cbn [same_kcv]; cbn [tyof icells] in L2; apply lst_eqb_eq in L2; rewrite <- L2; apply lst_refl|exact Lo]|exact T9| |].
    + intros q ->. left. reflexivity.
    + destruct (take t c (KLd (dd xs), opT md) u); [apply incl_tl|]; apply incl_refl.
  - (* a store *)
    destruct (pkd x) as [|ys vs| | |] eqn:K; try discriminate Lk.
    apply andb_prop in Lk. destruct Lk as [Lk Lo]. apply andb_true_iff in Lk. destruct Lk as [Lk L3]. apply andb_true_iff in Lk. destruct Lk as [L1 L2].
    assert (Ew : w r' = w r) by (cbn [ieval] in Ev; injection Ev as _ Ev; exact Ev).
    rewrite Ew in *. destruct (take (firstn m t) c (KSt (dd xs) (projs (length (dd xs)) (w r)), opT md) (below m u)) eqn:T9; [discriminate L1|].
    apply (Fin (KSt (dd xs) (projs (length (dd xs)) (w r)), opT md)); [|exact T9| |].
    + apply samesig_part; rewrite K; [|exact Lo]. cbn [same_kcv]. cbn [tyof icells] in L2. apply lst_eqb_eq in L2, L3. rewrite <- L2, <- L3, !lst_refl. reflexivity.
    + intros q ->. left. reflexivity.
    + destruct (take t c _ u); [apply incl_tl|]; apply incl_refl.
  - (* a joint access *)
    assert (Een : en_ r' = en_ r /\ nw r' = nw r) by (cbn [ieval] in Ev; injection Ev as _ E1 E2; auto).
    rewrite (proj1 Een), (proj2 Een) in Lk.
    destruct (pkd x) as [| |ys wl|ys vs l ok|] eqn:K; try discriminate Lk.
    + apply andb_prop in Lk. destruct Lk as [Lk Lo]. apply andb_prop in Lo. destruct Lo as [Lo _].
      apply andb_true_iff in Lk. destruct Lk as [L1 L2].
      destruct (take (firstn m t) c (KCl (dd xs) true, opT md) (below m u)) eqn:T9; [discriminate L1|].
      apply (Fin (KCl (dd xs) true, opT md)); [apply samesig_part; rewrite K; [cbn [same_kcv]; cbn [tyof icells] in L2; apply lst_eqb_eq in L2; rewrite <- L2; apply lst_refl|exact Lo]|exact T9| |].
      * intros q ->. destruct (storeof q 0 t) as [[s o0]|]; cbn [In]; auto.
      * intros i Ii. destruct (take t c (KCl (dd xs) true, opT md) u) as [q|]; [|exact Ii].
        destruct (storeof q 0 t) as [[s o0]|]; cbn [In]; auto.
    + repeat (apply andb_true_iff in Lk; destruct Lk as [Lk ?]).
      destruct (take (firstn m t) c (KCl (dd xs) true, opT md) (below m u)) as [l'|] eqn:T9; [|discriminate Lk].
      apply Nat.eqb_eq in Lk. subst l'.
      match goal with H : negb (isSome _) = true |- _ => rename H into Ns end.
      rewrite take_cut in T9. destruct (take t c (KCl (dd xs) true, opT md) u) as [q|] eqn:T0; [|discriminate T9].
      unfold cut in T9. destruct (Nat.ltb_spec q m) as [Lq|]; [|discriminate]. injection T9 as ->.
      destruct (storeof_some l m x ys vs ok Hx K) as (s & o0 & So & Ls). rewrite So.
      rewrite storeof_cut, So in Ns. cbn [Nat.add] in Ns. destruct (Nat.ltb_spec s m); [discriminate Ns|].
      replace s with m by lia. left. reflexivity.
  - (* a fence *)
    destruct (pkd x) as [| | | |g] eqn:K; try discriminate Lk. apply andb_prop in Lk. destruct Lk as [Lk _]. apply andb_true_iff in Lk. destruct Lk as [L1 L2].
    destruct (take (firstn m t) c (KF f, opT ty0) (below m u)) eqn:T9; [discriminate L1|].
    apply (Fin (KF f, opT ty0)); [|exact T9| |].
    + apply samesig_part; rewrite K; [|reflexivity]. cbn [same_kcv]. cbn in L2. apply fk_eqb_eq in L2. subst g. apply fk_eqb_eq. reflexivity.
    + intros q ->. left. reflexivity.
    + destruct (take t c (KF f, opT ty0) u); [apply incl_tl|]; apply incl_refl.
Qed.
End Run.
