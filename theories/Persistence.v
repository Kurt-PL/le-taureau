(* For every finished run, the execution is itself a valuation of every earlier point.  By induction
   on the programme slot k:
     tied     everything tied to an evaluation and before it has happened when any part of it does;
     stored   the store part of a joint access stores what the execution's evaluation says;
     agree    the walk of a prefix of the trace under the execution's own values is the execution,
              with the later parts not yet there. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Values Fenced.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.

Definition cut (n : nat) (o : option nat) : option nat :=
  match o with Some a => if Nat.ltb a n then Some a else None | None => None end.
Definition trunc (n : nat) (e : ev) : ev :=
  mkE_ (eslot e) (ei e) (esym e) (evs e) (eexp e) (eok e) (cut n (elp e)) (cut n (esp e)).
Definition below (n : nat) (l : list nat) : list nat := filter (fun i => Nat.ltb i n) l.

Lemma memn_below : forall i n l, i < n -> memn i (below n l) = memn i l.
Proof.
  intros i n l L. unfold memn, below. induction l as [|a l IH]; [reflexivity|]. cbn [filter existsb].
  destruct (Nat.ltb_spec a n); cbn [existsb]; rewrite IH; auto.
  destruct (Nat.eqb_spec i a); [lia|reflexivity].
Qed.
Lemma takepart_cut : forall m c s u d l i, takepart m c s (below (i + d) u) i (firstn d l) = cut (i + d) (takepart m c s u i l).
Proof.
  intros m c s u d l. revert d. induction l as [|a l IH]; intros d i.
  - rewrite firstn_nil. reflexivity.
  - destruct d as [|d].
    + cbn [firstn]. change (takepart m c s (below (i + 0) u) i []) with (@None nat). rewrite Nat.add_0_r.
      destruct (takepart m c s u i (a :: l)) as [q|] eqn:E; [|reflexivity].
      destruct (takepart_spec _ _ _ _ _ _ _ E) as (_ & _ & Lq & _). unfold cut. destruct (Nat.ltb_spec q i); [lia|reflexivity].
    + cbn [firstn takepart]. rewrite (memn_below i) by lia.
      destruct (Nat.eqb (pctx a) c && samesig (psig a) s && negb (memn i u)).
      * unfold cut. destruct (Nat.ltb_spec i (i + S d)); [reflexivity|lia].
      * replace (i + S d) with (S i + d) by lia. apply IH.
Qed.
Lemma take_cut : forall T n c s u, take (firstn n T) c s (below n u) = cut n (take T c s u).
Proof.
  intros. unfold take. rewrite (takepart_indep c s (below n u) (firstn n T) T). exact (takepart_cut T c s u n T 0).
Qed.
Lemma storeof_cut : forall l d q i,
  storeof l i (firstn d q) = match storeof l i q with Some (a, o) => if Nat.ltb a (i + d) then Some (a, o) else None | None => None end.
Proof.
  intros l d q. revert d. induction q as [|a q IH]; intros d i; [rewrite firstn_nil; reflexivity|].
  destruct d as [|d].
  - cbn [firstn]. change (storeof l i []) with (@None (nat * bool)).
    destruct (storeof l i (a :: q)) as [[s o]|] eqn:E; [|reflexivity].
    destruct (storeof_spec _ _ _ _ _ E) as (? & ? & ? & _ & Ls & _). destruct (Nat.ltb_spec s (i + 0)); [lia|reflexivity].
  - cbn [firstn storeof]. replace (i + S d) with (S i + d) by lia.
    destruct (pkd a) as [| | |xs vs l0 ok|]; try apply IH. destruct (Nat.eqb l l0); [|apply IH].
    destruct (Nat.ltb_spec i (S i + d)); [reflexivity|lia].
Qed.

Lemma wrun_S_nu : forall p c t cnt rel act nu k,
  wrun p c t cnt rel act nu (S k) = vstep p c t cnt rel act nu (wrun p c t cnt rel act nu k) k.
Proof. intros. unfold wrun. rewrite seq_S, fold_left_app. reflexivity. Qed.

Lemma find_trunc : forall n i ys, find (fun y => tiedb (ei y) i) (map (trunc n) ys)
  = option_map (trunc n) (find (fun y => tiedb (ei y) i) ys).
Proof.
  intros n i ys. induction ys as [|y ys IH]; [reflexivity|]. cbn [map find trunc ei].
  destruct (tiedb (ei y) i); [reflexivity|exact IH].
Qed.


(* the first part alike that is not used is the one taken *)
Lemma takepart_first : forall m c s u l i q, takepart m c s u i l = Some q ->
  forall j a, i <= j < q -> nth_error l (j - i) = Some a ->
  (Nat.eqb (pctx a) c && samesig (psig a) s && negb (memn j u)) = false.
Proof.
  intros m c s u l. induction l as [|b l IH]; intros i q H j a Lj Ha; [discriminate|]. cbn [takepart] in H.
  destruct (Nat.eqb (pctx b) c && samesig (psig b) s && negb (memn i u)) eqn:E.
  - injection H as <-. lia.
  - destruct (Nat.eq_dec j i) as [->|Ne].
    + rewrite Nat.sub_diag in Ha. injection Ha as <-. exact E.
    + apply (IH (S i) q H j a); [lia|]. replace (j - i) with (S (j - S i)) in Ha by lia. exact Ha.
Qed.
Lemma take_first : forall t c s u q n a, take t c s u = Some q -> nth_error t n = Some a -> pctx a = c ->
  samesig (psig a) s = true -> ~ In n u -> q <= n.
Proof.
  intros t c s u q n a H Ha Pa Sa Nu. destruct (le_lt_dec q n) as [L|L]; auto. exfalso.
  pose proof (takepart_first t c s u t 0 q H n a ltac:(lia) ltac:(rewrite Nat.sub_0_r; exact Ha)) as F.
  rewrite Pa, Nat.eqb_refl, Sa in F. cbn [andb] in F. apply negb_false_iff in F. apply memn_in in F. contradiction.
Qed.

(* ---------- walks under any valuation ---------- *)
Lemma val_shape : forall p c t cnt rel act nu w k,
  if pushes p c w k
  then exists e, outs (vstep p c t cnt rel act nu w k) = e :: outs w /\ eslot e = k /\ ei e = ins p c k (rg_ w)
  else vstep p c t cnt rel act nu w k = w.
Proof.
  intros p c t cnt rel act nu [[r u] o] k. unfold pushes, vstep, rg_, outs. cbn [fst snd].
  destruct (executes (ins p c k r) r) eqn:X; cbn [negb andb]; [|reflexivity].
  destruct (ins p c k r); cbn [snd]; try reflexivity; eexists; repeat split.
Qed.
Lemma val_used_grow : forall p c t cnt rel act nu w k, incl (used_ w) (used_ (vstep p c t cnt rel act nu w k)).
Proof.
  intros p c t cnt rel act nu [[r u] o] k i I. unfold vstep, used_ in *. cbn [fst snd] in *.
  destruct (negb _); [exact I|]. destruct (ins p c k r) as [md xs cnd|md xs cnd v|md xs cnd e n|f|]; cbn [fst snd]; auto.
  - destruct (take _ _ _ _); [right|]; exact I.
  - destruct (take _ _ _ _); [right|]; exact I.
  - destruct (take _ _ _ _) as [q|]; [|exact I]. destruct (storeof q 0 t) as [[s o0]|]; [right; right|right]; exact I.
  - destruct (take _ _ _ _); [right|]; exact I.
Qed.
(* a load part taken after a state has used it is another *)
Lemma val_later : forall p c t cnt rel act nu a b, a <= b ->
  let w := wrun p c t cnt rel act nu a in
  incl (used_ w) (used_ (wrun p c t cnt rel act nu b)) /\
  exists l, outs (wrun p c t cnt rel act nu b) = l ++ outs w /\
    forall e, In e l -> is_load (ei e) = true -> forall q, elp e = Some q -> ~ In q (used_ w).
Proof.
  intros p c t cnt rel act nu a b L. cbv zeta. induction L as [|b L (Iu & l & El & H)].
  - split; [apply incl_refl|]. exists []. split; [reflexivity|intros e []].
  - rewrite wrun_S_nu. set (w := wrun p c t cnt rel act nu b) in *. split.
    + eapply incl_tran; [exact Iu|apply val_used_grow].
    + unfold vstep, outs, used_ in El, Iu |- *. destruct w as [[r u] o]. cbn [fst snd] in *.
      destruct (negb _); [exists l; auto|].
      destruct (ins p c b r) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I; cbn [snd]; [| | | |exists l; auto];
        (eexists (_ :: l); split; [cbn [app]; rewrite El; reflexivity|]; intros e [<-|J]; [|exact (H e J)]; cbn [ei elp is_load];
         intros Ld q Hq; try discriminate Ld; intros Iq;
         destruct (take_spec _ _ _ _ _ Hq) as (_ & _ & _ & _ & N9); exact (N9 (Iu _ Iq))).
Qed.

(* fill keeps what the finished execution's loads yielded *)
Lemma esym_fill : forall p N T c e, wf p -> run p N T -> finishedb p N T = true ->
  In e (outs (St p c T N)) -> is_load (ei e) = true \/ is_cas (ei e) = true ->
  fill (length (icells (ei e))) (enc (esym e)) = enc (esym e).
Proof.
  intros p N T c e W R Fin Ie K. destruct (wfG p W) as (G & Gi & Gc & Gf).
  assert (GfL : forall xs (md : Programmes.atype) l, (exists md9 g9, ins p c (eslot e) (rf p N T c) = ILd md9 xs g9) \/
                 (exists md9 g9 e9 n9, ins p c (eslot e) (rf p N T c) = ICas md9 xs g9 e9 n9) ->
                 length l = length (dd xs) -> Forall G l -> fill (length (dd xs)) (enc l) = enc l).
  { intros xs _ l H Ll Fa.
    assert (Ci : icells (ins p c (eslot e) (rf p N T c)) = dd xs /\ isacc (ins p c (eslot e) (rf p N T c)) = true).
    { destruct H as [(md9 & g9 & Q)|(md9 & g9 & e9 & n9 & Q)]; rewrite Q; split; reflexivity. }
    destruct Ci as [Ci Ac]. rewrite <- Ci. apply (Gf c (eslot e) (rf p N T c) l Ac); [rewrite Ci; exact Ll|exact Fa]. }
  destruct (ev_pushed p c T N e Ie) as (Lk & P & _ & Ei).
  pose proof (proj2 (values_gen _ p N G W Gi Gc T R) Fin c (eslot e) Lk) as V.
  pose proof (outs_vals p N T W R Fin c e Ie) as Ov. unfold ev_vals in Ov.
  assert (Rg : rf p N T c = actregs p T c N) by reflexivity.
  destruct (ev_ins p N T W c e Ie) as (Ex & Xx & _).
  assert (Xs : evaluated p c (actregs p T c N) (eslot e)).
  { change (actregs p T c N) with (rf p N T c). split; rewrite <- Ex; [exact Xx|].
    intros Q. rewrite Q in K. destruct K as [K|K]; discriminate K. }
  specialize (V Xs). rewrite <- Rg in V. unfold kV in V.
  assert (Ie9 : is_load (ins p c (eslot e) (rf p N T c)) = true \/ is_cas (ins p c (eslot e) (rf p N T c)) = true).
  { rewrite <- Ex. exact K. }
  destruct (ins p c (eslot e) (rf p N T c)) as [md xs g|md xs g v|md xs g ex nw|f|] eqn:I9;
    try (exfalso; destruct Ie9 as [Q|Q]; discriminate Q).
  - destruct Ov as (A & _ & q & ql & _ & _ & _ & Sy). cbn [dec] in V. rewrite A in V.
    rewrite Ex, ?I9. cbn [icells]. apply (GfL xs md (esym e) ltac:(left; eauto) ltac:(rewrite Sy; cbn [icells]; apply length_map)).
    destruct (esym e) as [|v0 l] eqn:E; [constructor|]. rewrite <- E in *.
    assert (L : length (esym e) = length (dd xs)) by (rewrite Sy; cbn [icells]; apply length_map).
    rewrite <- L, projs_enc in V; [exact V|rewrite E; discriminate].
  - destruct Ov as (A & _ & _ & (q & _ & Sy) & _). cbn [dec] in V. rewrite A, vv_vd in V. inversion V as [|? ? _ V9]; subst.
    rewrite Ex, ?I9. cbn [icells]. apply (GfL xs md (esym e) ltac:(right; eauto 6) ltac:(rewrite Sy; cbn [icells]; apply length_map)).
    destruct (esym e) as [|v0 l] eqn:E; [constructor|]. rewrite <- E in *.
    assert (L : length (esym e) = length (dd xs)) by (rewrite Sy; cbn [icells]; apply length_map).
    rewrite <- L, projs_enc in V9; [exact V9|rewrite E; discriminate].
Qed.

Section Main.
Variables (p : prog) (N : nat) (T : trace).
Hypotheses (W : wf p) (Bd : bounded p N).
Hypotheses (R : run p N T) (Fin : finishedb p N T = true).
Let Lk : linked T := run_linked _ _ _ R.
Let Ob : obs_w T := run_obs _ _ _ R.
Definition fin (c : nat) : list ev := outs (St p c T N).

Definition nuT (c : nat) : valu :=
  mkV (fun j => match find (fun e => Nat.eqb (eslot e) j) (fin c) with Some e => enc (esym e) | None => 0 end)
      (fun j => match find (fun e => Nat.eqb (eslot e) j) (fin c) with Some e => eok e | None => false end).

Lemma in_fin : forall c k e, k <= N -> In e (outs (St p c T k)) -> In e (fin c).
Proof.
  intros c k e L I. unfold fin. destruct (outs_ext p c T k N L) as (l & -> & _). apply in_or_app. auto.
Qed.
Lemma find_slot : forall c e, In e (fin c) -> find (fun e' => Nat.eqb (eslot e') (eslot e)) (fin c) = Some e.
Proof.
  intros c e I. destruct (find _ (fin c)) as [e'|] eqn:F.
  - apply find_some in F. destruct F as [I' E]. apply Nat.eqb_eq in E. f_equal. exact (outs_one p c T N e' e I' I E).
  - pose proof (find_none _ _ F e I) as H. cbn beta in H. rewrite Nat.eqb_refl in H. discriminate.
Qed.

(* ---------- facts of the execution's evaluations ---------- *)
Lemma evk : forall c e, In e (fin c) -> evok_ T c e.
Proof. intros c e I. exact (ev_St p c T N e Lk I). Qed.
Lemma one : forall c a b i, In a (fin c) -> In b (fin c) -> In i (parts_of a) -> In i (parts_of b) -> a = b.
Proof.
  intros c a b i Ia Ib Pa Pb. exact (flat_once _ _ parts_of i _ (parts_nodup p c T N Lk) a b Ia Ib Pa Pb).
Qed.
Lemma lp_in : forall e n, elp e = Some n -> In n (parts_of e).
Proof. intros e n H. unfold parts_of. rewrite H. apply in_or_app. right. left. reflexivity. Qed.
Lemma sp_in : forall e n, esp e = Some n -> In n (parts_of e).
Proof. intros e n H. unfold parts_of. rewrite H. apply in_or_app. left. left. reflexivity. Qed.

(* the values of an evaluation of the execution, from the state it was made in *)
Record shape (c : nat) (k : nat) (r0 : regs) (u0 : list nat) (e : ev) : Prop := {
  sh_i : ei e = ins p c k r0;
  sh_slot : eslot e = k;
  sh_nsym : is_load (ins p c k r0) = true -> length (esym e) = length (icells (ins p c k r0));
  sh_ld : forall md xs cnd, ins p c k r0 = ILd md xs cnd ->
     elp e = take T c (KLd (dd xs), opT md) u0 /\ esp e = None /\
     (forall q, elp e = Some q -> esym e = map (osym T (partobs T q)) (dd xs));
  sh_st : forall md xs cnd v, ins p c k r0 = ISt md xs cnd v ->
     elp e = None /\ evs e = projs (length (dd xs)) (v r0) /\ esp e = take T c (KSt (dd xs) (evs e), opT md) u0;
  sh_cas : forall md xs cnd en nw, ins p c k r0 = ICas md xs cnd en nw ->
     elp e = take T c (KCl (dd xs) true, opT md) u0 /\ eexp e = projs (length (dd xs)) (en r0) /\
     evs e = projs (length (dd xs)) (nw r0) /\
     (forall q, elp e = Some q -> esym e = map (osym T (partobs T q)) (dd xs) /\
        esp e = match storeof q 0 T with Some (s, _) => Some s | None => None end /\
        eok e = match storeof q 0 T with Some (_, o) => o | None => false end);
  sh_fn : forall f, ins p c k r0 = IFn f -> elp e = None /\ esp e = take T c (KF f, opT ty0) u0 }.
Lemma step_shape : forall c k e, outs (St p c T (S k)) = e :: outs (St p c T k) ->
  shape c k (rg_ (St p c T k)) (used_ (St p c T k)) e /\ executes (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k)) = true /\
  rg_ (St p c T (S k)) k = match ins p c k (rg_ (St p c T k)) with
                           | ILd _ _ _ => enc (esym e) | ICas _ _ _ _ _ => vd (eok e) (enc (esym e)) | _ => 0 end.
Proof.
  intros c k e E. assert (Z : rg_ (St p c T k) k = 0) by (apply rg_above; lia).
  rewrite St_S in E |- *. unfold stp, vstep, outs, rg_, used_ in *. destruct (St p c T k) as [[r0 u0] o0]. cbn [fst snd] in *.
  destruct (executes (ins p c k r0) r0) eqn:X; cbn [negb] in E |- *;
    [|apply (f_equal (@length _)) in E; cbn in E; lia].
  destruct (ins p c k r0) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I; cbn [snd fst] in E |- *;
    try (apply (f_equal (@length _)) in E; cbn in E; lia); injection E as <-.
  - split; [|split; [reflexivity|unfold upd; rewrite Nat.eqb_refl; reflexivity]].
    constructor; cbn [ei eslot esym evs eexp eok elp esp]; rewrite ?I; try (intros; discriminate); auto.
    + intros _. cbn [icells]. destruct (take T c _ u0); [apply length_map|apply projs_length].
    + intros md0 xs0 c0 H. injection H as <- <- <-. split; [reflexivity|]. split; [reflexivity|].
      intros q H. rewrite H. reflexivity.
  - split; [|split; [reflexivity|exact Z]].
    constructor; cbn [ei eslot esym evs eexp eok elp esp]; rewrite ?I; try (intros; discriminate); auto.
    + intros md0 xs0 c0 v0 H. injection H as <- <- <- <-. auto.
  - split; [|split; [reflexivity|unfold upd; rewrite Nat.eqb_refl; reflexivity]].
    constructor; cbn [ei eslot esym evs eexp eok elp esp]; rewrite ?I; try (intros; discriminate); auto.
    + intros _. cbn [icells]. destruct (take T c _ u0); [apply length_map|apply projs_length].
    + intros md0 xs0 c0 e0 n0 H. injection H as <- <- <- <- <-. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. intros q H. rewrite H. split; [reflexivity|]. split; [reflexivity|].
      destruct (storeof q 0 T) as [[s o]|]; reflexivity.
  - split; [|split; [reflexivity|exact Z]].
    constructor; cbn [ei eslot esym evs eexp eok elp esp]; rewrite ?I; try (intros; discriminate); auto.
    + intros f0 H. injection H as <-. auto.
Qed.

Definition stores_i (i : instr) (ok : bool) : bool := match i with ISt _ _ _ _ => true | ICas _ _ _ _ _ => ok | _ => false end.

(* ---------- the three statements ---------- *)
Definition tied_at (c k : nat) : Prop := forall e n a, In e (fin c) -> eslot e = k -> In n (parts_of e) ->
  In a (outs (St p c T k)) -> tiedb (ei a) (ei e) = true -> happened (trunc n a) = true.
Definition stored_at (c k : nat) : Prop := forall e s, In e (fin c) -> eslot e = k -> is_cas (ei e) = true ->
  esp e = Some s -> exists qs l, nth_error T s = Some qs /\
     pkd qs = KCs (icells (ei e)) (if eok e then evs e else esym e) l (eok e) /\ elp e = Some l.

(* counts and reliances taken from the execution *)
Definition from_T (c : nat) (rel : list (rkey * bool)) (cnt : list nat) : Prop :=
  (forall j, In j cnt -> In j (ccnt T c)) /\
  (forall k b, relfind rel k = Some b ->
     (exists k', rkey_eqb k' k = true /\ In (k', b) (crel T c)) \/
     (exists l s, k = RT l /\ storeof l 0 T = Some (s, b))).

Definition agree (n c : nat) (cnt : list nat) (rel : list (rkey * bool)) (k : nat) : Prop :=
  let v := wrun p c (firstn n T) cnt rel false (nuT c) k in
  outs v = map (trunc n) (outs (St p c T k)) /\ used_ v = below n (used_ (St p c T k)) /\
  forall j, rg_ v j = rg_ (St p c T k) j.

(* chk looks at one evaluation with those before it *)
Lemma chk_at : forall t cnt l1 before e l2, chk t cnt before (l1 ++ e :: l2) = true ->
  counted_okb t cnt (rev l1 ++ before) e = true.
Proof.
  intros t cnt l1. induction l1 as [|a l1 IH]; intros before_ e l2 H; cbn [app chk] in H.
  - repeat (apply andb_true_iff in H; destruct H as [H ?]). assumption.
  - repeat (apply andb_true_iff in H; destruct H as [H ?]).
    match goal with X : chk _ _ _ _ = true |- _ => apply IH in X; cbn [rev]; rewrite <- app_assoc; exact X end.
Qed.
Lemma counted_fin : forall c k e, k < N -> outs (St p c T (S k)) = e :: outs (St p c T k) ->
  counted_okb T (ccnt T c) (outs (St p c T k)) e = true.
Proof.
  intros c k e L E.
  assert (Lc : c < length p).
  { destruct (lt_dec c (length p)); auto. rewrite (no_code p c T (S k)) in E by lia. discriminate. }
  pose proof (finished_ctx p N T Fin c Lc) as F. unfold ctx_finished in F.
  apply andb_true_iff in F. destruct F as [F _]. apply andb_true_iff in F. destruct F as [F _].
  rewrite actual_outs in F. destruct (outs_ext p c T (S k) N L) as (l & El & _). rewrite El, E in F.
  rewrite rev_app_distr in F. cbn [rev] in F. rewrite <- app_assoc in F. cbn [app] in F.
  apply chk_at in F. rewrite rev_involutive, app_nil_r in F. exact F.
Qed.

(* a reliance taken from the execution is its outcome *)
Lemma rel_outcome : forall c rel cnt key b e, from_T c rel cnt -> relfind rel key = Some b -> In e (fin c) ->
  keyed key e = true -> eok e = b.
Proof.
  intros c rel cnt key b e [_ H] Rf Ie Ke.
  assert (Lc : c < length p).
  { destruct (lt_dec c (length p)); auto. unfold fin in Ie. rewrite (no_code p c T N) in Ie by lia. destruct Ie. }
  destruct (H key b Rf) as [(k' & Q & I)|(l & s & -> & So)].
  2:{ (* what a store part shows *)
    unfold keyed in Ke. apply andb_true_iff in Ke. destruct Ke as [Ic Ke].
    destruct (elp e) as [l'|] eqn:El; [|discriminate]. apply Nat.eqb_eq in Ke. subst l'.
    destruct (ev_pushed p c T N e Ie) as (_ & _ & Eo & _).
    destruct (step_shape c (eslot e) e Eo) as (Sh & _ & _). pose proof (sh_i _ _ _ _ _ Sh) as Ei. rewrite Ei in Ic.
    destruct (ins p c (eslot e) (rg_ (St p c T (eslot e)))) as [| |md xs g ex nw| |] eqn:I9; try discriminate Ic.
    destruct (sh_cas _ _ _ _ _ Sh _ _ _ _ _ I9) as (_ & _ & _ & H9). destruct (H9 l El) as (_ & _ & Ok9).
    rewrite So in Ok9. exact Ok9. }
  destruct (final_rel p N T Fin c k' b Lc I) as (e' & F & O). apply find_some in F. destruct F as [I' K'].
  rewrite actual_outs in I'. apply in_rev in I'.
  assert (e = e').
  { unfold keyed in Ke, K'. apply andb_true_iff in Ke, K'. destruct Ke as [_ Ke], K' as [_ K'].
    destruct k' as [t0|j0], key as [t1|j1]; cbn in Q; try discriminate; apply Nat.eqb_eq in Q; subst.
    - destruct (elp e) as [l|] eqn:El; [|discriminate]. destruct (elp e') as [l'|] eqn:El'; [|discriminate].
      apply Nat.eqb_eq in Ke, K'. subst l l'. exact (one c e e' t1 Ie I' (lp_in _ _ El) (lp_in _ _ El')).
    - apply Nat.eqb_eq in Ke, K'. apply (outs_one p c T N e e' Ie I'). congruence. }
  subst e'. exact O.
Qed.

(* a load counted on, in the execution: counting on gives it what it observes.  (On the outputs
   cut at any n, which changes nothing.) *)
Lemma counted_core : forall c k n e l, k < N -> In e (fin c) -> eslot e = k ->
  shape c k (rg_ (St p c T k)) (used_ (St p c T k)) e ->
  is_load (ins p c k (rg_ (St p c T k))) = true -> elp e = Some l -> memn k (ccnt T c) = true ->
  counted_okb T (ccnt T c) (outs (St p c T k)) e = true ->
  tied_at c k -> (forall j, j < k -> stored_at c j) ->
  counted_sym (map (trunc n) (outs (St p c T k))) (ins p c k (rg_ (St p c T k))) (esym e)
    = esym e.
Proof.
  intros c k n e l Lk_ Ie Es S_ Ld El Mk CF Tie Sto.
  set (r0 := rg_ (St p c T k)) in *.
  assert (Ec : is_load (ins p c k r0) = true /\ memn k (ccnt T c) = true) by auto.
    unfold counted_sym. set (i := ins p c k r0) in *.
    pose proof (find_trunc n i (outs (St p c T k))) as Fd.
    rewrite Fd. destruct (find _ (outs (St p c T k))) as [y|] eqn:F; [|reflexivity]. cbn [option_map].
    pose proof F as Fy.
    change (has_cell (trunc n y)) with (has_cell y). change (gives (trunc n y)) with (gives y).
    apply find_some in F. destruct F as [Iy Ty].
    unfold counted_okb in CF.
    assert (Ei_ : ei e = i) by exact (sh_i _ _ _ _ _ S_).
    rewrite Es, Ei_ in CF. rewrite (proj2 Ec), (proj1 Ec) in CF. cbn [andb negb] in CF.
    rewrite Fy in CF. rewrite forallb_forall in CF.
    assert (Obs : esym e = map (osym T (partobs T l)) (icells i)).
    { assert (Ei2 : i = ins p c k r0) by reflexivity. destruct i as [md xs cnd|md xs cnd w|md xs cnd en nw|f|] eqn:I; try discriminate Ld.
      - destruct (sh_ld _ _ _ _ _ S_ md xs cnd (eq_sym Ei2)) as (_ & _ & H). exact (H l El).
      - destruct (sh_cas _ _ _ _ _ S_ md xs cnd en nw (eq_sym Ei2)) as (_ & _ & _ & H). exact (proj1 (H l El)). }
    rewrite Obs. set (g := osym T (partobs T l)).
    assert (Comb : forall (xs : list cell),
             map (fun xv : cell * val => if has_cell y (fst xv) then gives y (fst xv) else snd xv) (combine xs (map g xs))
             = map (fun x => if has_cell y x then gives y x else g x) xs).
    { induction xs as [|z zs IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
    rewrite Comb. apply map_ext_in. intros x Ix. destruct (has_cell y x) eqn:Hc; [|reflexivity].
    specialize (CF x Ix). rewrite Hc in CF. cbn [negb orb] in CF. rewrite El in CF.
    destruct (ylast T y e x) as [w|] eqn:Yl; [|discriminate].
    assert (Ow : obsat (partobs T l) x = w).
    { destruct (obsat (partobs T l) x), w; cbn in CF; try discriminate; auto. apply Nat.eqb_eq in CF. congruence. }
    unfold g, osym. rewrite Ow. clear CF Ow g Comb Obs.
    (* y's side *)
    assert (Iyf : In y (fin c)) by (apply (in_fin c k); [lia|exact Iy]).
    assert (Ky : eslot y < k) by exact (outs_slot p c T k y Iy).
    destruct (ev_pushed p c T k y Iy) as (_ & _ & Eyo & _). destruct (step_shape c (eslot y) y Eyo) as (Sy & _ & _).
    set (iy := ins p c (eslot y) (rg_ (St p c T (eslot y)))) in *.
    assert (Hap : happened (trunc l y) = true).
    { apply (Tie e l y Ie Es (lp_in _ _ El) Iy). rewrite Ei_. exact Ty. }
    assert (Cx : In x (icells (ei y))). { unfold has_cell in Hc. apply memn_in in Hc. exact Hc. }
    unfold gives, stores. rewrite (sh_i _ _ _ _ _ Sy). fold iy.
    unfold ylast in Yl. rewrite El in Yl. unfold happened in Hap. cbn [trunc ei elp esp eok] in Hap.
    rewrite (sh_i _ _ _ _ _ Sy) in Hap, Cx. fold iy in Hap, Cx.
    assert (Obsy : forall q, elp y = Some q -> is_load iy = true -> esym y = map (osym T (partobs T q)) (icells iy)).
    { intros q Hq Ly. destruct iy as [md xs cnd|md xs cnd w0|md xs cnd en nw|f|] eqn:I; try discriminate Ly.
      - destruct (sh_ld _ _ _ _ _ Sy md xs cnd I) as (_ & _ & H). exact (H q Hq).
      - destruct (sh_cas _ _ _ _ _ Sy md xs cnd en nw I) as (_ & _ & _ & H). exact (proj1 (H q Hq)). }
    assert (Cvm : forall (h : cell -> val) xs, In x xs -> cval xs (map h xs) x = h x).
    { intros h xs. induction xs as [|z zs IH]; intros J; [destruct J|]. cbn [map cval].
      destruct (Nat.eqb_spec x z) as [->|Ne]; [reflexivity|]. destruct J as [J|J]; [congruence|exact (IH J)]. }
    (* what a part of y stores there *)
    assert (Stv : forall s, esp y = Some s -> wval T s x = cval (icells iy)
              (if is_cas iy then (if eok y then evs y else esym y) else evs y) x).
    { intros s Hs. unfold wval. destruct iy as [md xs cnd|md xs cnd w0|md xs cnd en nw|f|] eqn:I; cbn [tyof is_cas icells] in Cx |- *.
      - destruct (sh_ld _ _ _ _ _ Sy md xs cnd I) as (_ & H & _). congruence.
      - destruct (sh_st _ _ _ _ _ Sy md xs cnd w0 I) as (_ & _ & H). rewrite Hs in H. symmetry in H.
        destruct (take_spec _ _ _ _ _ H) as (qs & Hq & _ & Sg & _). rewrite Hq.
        apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg; destruct (pkd qs) as [|ys vs| | |]; intros Sg; cbn in Sg; try discriminate. apply andb_true_iff in Sg.
        destruct Sg as [S1 S2]. apply lst_eqb_eq in S1, S2. subst. reflexivity.
      - assert (Cy : is_cas (ei y) = true) by (rewrite (sh_i _ _ _ _ _ Sy); fold iy; rewrite I; reflexivity).
        destruct (Sto (eslot y) Ky y s Iyf eq_refl Cy Hs) as (qs & l0 & Hq & Kq & _).
        rewrite Hq, Kq. rewrite (sh_i _ _ _ _ _ Sy). fold iy. rewrite I. reflexivity.
      - destruct Cx.
      - destruct Cx. }
    destruct (esp y) as [s|] eqn:Sy_.
    + destruct (Nat.ltb_spec s l) as [Ls|Ls].
      * injection Yl as <-. rewrite (Stv s eq_refl).
        destruct iy as [md xs cnd|md xs cnd w0|md xs cnd en nw|f|] eqn:I; cbn [is_cas]; try reflexivity.
        -- destruct (sh_ld _ _ _ _ _ Sy md xs cnd I) as (_ & H & _). congruence.
        -- destruct (eok y); reflexivity.
      * destruct (elp y) as [q|] eqn:Ly; [|discriminate]. destruct (Nat.ltb_spec q l); [|discriminate].
        injection Yl as <-.
        assert (Q : is_load iy = true /\ (is_cas iy = true -> eok y = false)).
        { destruct iy as [md xs cnd|md xs cnd w0|md xs cnd en nw|f|] eqn:I; cbn [is_load is_cas].
          - split; auto. discriminate.
          - destruct (sh_st _ _ _ _ _ Sy md xs cnd w0 I) as (H0 & _). congruence.
          - split; auto. intros _. unfold cut in Hap.
            destruct (Nat.ltb_spec s l); [lia|]. destruct (eok y); auto. destruct (Nat.ltb q l); cbn in Hap; discriminate.
          - destruct Cx.
          - destruct Cx. }
        destruct Q as [Qa Qb].
        assert (G : (if stores_i iy (eok y) then cval (icells iy) (evs y) x else cval (icells iy) (esym y) x)
                    = cval (icells iy) (esym y) x).
        { destruct iy; cbn [stores_i is_load is_cas] in *; try discriminate; try reflexivity. rewrite (Qb eq_refl). reflexivity. }
        unfold stores_i in G. rewrite G, (Obsy q eq_refl Qa), (Cvm _ _ Cx). reflexivity.
    + destruct (elp y) as [q|] eqn:Ly; [|discriminate]. destruct (Nat.ltb_spec q l); [|discriminate].
      injection Yl as <-.
      assert (Q : is_load iy = true /\ (is_cas iy = true -> eok y = false)).
      { destruct iy as [md xs cnd|md xs cnd w0|md xs cnd en nw|f|] eqn:I; cbn [is_load is_cas].
        - split; auto. discriminate.
        - destruct (sh_st _ _ _ _ _ Sy md xs cnd w0 I) as (H0 & _). congruence.
        - split; auto. intros _. destruct (sh_cas _ _ _ _ _ Sy md xs cnd en nw I) as (_ & _ & _ & H9).
          destruct (H9 q Ly) as (_ & Sp & Okk). rewrite Sy_ in Sp. rewrite Okk.
          destruct (storeof q 0 T) as [[s o]|]; [discriminate|reflexivity].
        - destruct Cx.
        - destruct Cx. }
      destruct Q as [Qa Qb].
      assert (G : (if stores_i iy (eok y) then cval (icells iy) (evs y) x else cval (icells iy) (esym y) x)
                  = cval (icells iy) (esym y) x).
      { destruct iy; cbn [stores_i is_load is_cas] in *; try discriminate; try reflexivity. rewrite (Qb eq_refl). reflexivity. }
      unfold stores_i in G. rewrite G, (Obsy q eq_refl Qa), (Cvm _ _ Cx). reflexivity. 
Qed.

(* ---------- agree at slot k, from the statements below and tied at k ---------- *)
Lemma agree_step : forall n c cnt rel k, n <= length T -> k < N -> from_T c rel cnt ->
  agree n c cnt rel k -> (forall j, j < k -> stored_at c j) -> tied_at c k -> agree n c cnt rel (S k).
Proof.
  intros n c cnt rel k Ln Lk_ FT (Ao & Au & Ar) Sto Tie.
  set (v := wrun p c (firstn n T) cnt rel false (nuT c) k) in *.
  unfold agree. rewrite wrun_S_nu. fold v.
  assert (Ev : ins p c k (rg_ v) = ins p c k (rg_ (St p c T k)) /\
               ieval (ins p c k (rg_ (St p c T k))) (rg_ v) = ieval (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k))).
  { destruct (W c k (rg_ (St p c T k)) (rg_ v)) as [E1 E2]; [intros j _; symmetry; apply Ar|]. split; auto. }
  destruct Ev as [Ei Ev].
  pose proof (stp_shape p c T true [] [] (St p c T k) k) as Sh.
  assert (Pv : pushes p c v k = pushes p c (St p c T k) k).
  { unfold pushes. rewrite Ei. unfold executes, icond. rewrite Ev. reflexivity. }
  rewrite <- St_S in Sh. assert (Shv : if pushes p c v k
                  then exists e, outs (vstep p c (firstn n T) cnt rel false (nuT c) v k) = e :: outs v /\ eslot e = k /\ ei e = ins p c k (rg_ v)
                  else vstep p c (firstn n T) cnt rel false (nuT c) v k = v).
  { unfold pushes, vstep, rg_, outs. destruct v as [[r1 u1] o1]. cbn [fst snd].
    destruct (executes (ins p c k r1) r1) eqn:X1; cbn [negb andb]; [|reflexivity].
    destruct (ins p c k r1); cbn [snd]; try reflexivity; eexists; repeat split. }
  rewrite Pv in Shv.
  destruct (pushes p c (St p c T k) k) eqn:P.
  2:{ assert (E : St p c T (S k) = St p c T k) by exact Sh.
      rewrite Shv, E. auto. }
  destruct Sh as (e & Eo & Es & _).
  destruct (step_shape c k e Eo) as (S_ & X & Rg). set (r0 := rg_ (St p c T k)) in *. set (u0 := used_ (St p c T k)) in *.
  assert (Ie : In e (fin c)). { apply (in_fin c (S k)); [lia|]. rewrite Eo. left. reflexivity. }
  destruct (final_ev p N T Fin c e Ie) as [Cm Cs].
  assert (CF : counted_okb T (ccnt T c) (outs (St p c T k)) e = true) by (apply counted_fin; auto).
  rewrite St_S in Eo, Rg |- *.
  assert (Fs : find (fun e' => Nat.eqb (eslot e') k) (fin c) = Some e) by (rewrite <- Es; apply find_slot; exact Ie).
  assert (Sv : projs (length (icells (ins p c k r0))) (fill (length (icells (ins p c k r0))) (vf (nuT c) k)) = esym e \/ is_load (ins p c k r0) = false).
  { destruct (is_load (ins p c k r0)) eqn:L; [left|auto]. unfold nuT. cbn [vf]. rewrite Fs.
    pose proof (esym_fill p N T c e W R Fin Ie ltac:(left; rewrite (sh_i _ _ _ _ _ S_); exact L)) as Fx9.
    rewrite (sh_i _ _ _ _ _ S_) in Fx9. rewrite Fx9.
    rewrite <- (sh_nsym _ _ _ _ _ S_ L). destruct (esym e); [reflexivity|]. apply projs_enc. discriminate. }
  assert (Vg : vg (nuT c) k = eok e) by (unfold nuT; cbn [vg]; rewrite Fs; reflexivity).
  (* a load that is counted on and has not happened in the prefix still gets the execution's symbols *)
  assert (Cnt : is_load (ins p c k r0) = true -> forall l, elp e = Some l -> n <= l -> memn k cnt = true ->
             counted_sym (map (trunc n) (outs (St p c T k))) (ins p c k r0) (esym e) = esym e).
  { intros Ld l El Ll Mk.
    apply (counted_core c k n e l Lk_ Ie Es S_ Ld El); auto. apply memn_in. apply (proj1 FT). apply memn_in. exact Mk. }
  (* the step itself *)
  clear Shv.
  unfold r0, u0 in *. clear r0 u0.
  destruct v as [[r1 u1] o1]. unfold outs, used_, rg_ in Ao, Au, Ar. cbn [fst snd] in Ao, Au, Ar.
  unfold rg_ in Ei, Ev, X, Pv. cbn [fst] in Ei, Ev, Pv.
  unfold stp, vstep, outs, used_, rg_ in Eo |- *. unfold rg_, used_ in S_, Sv, Cnt, Rg.
  unfold stp, vstep, outs, used_, rg_ in Cnt, Sv, S_, Rg.
  destruct (St p c T k) as [[rf uf] of_] eqn:Sk. cbn [fst snd] in *. subst o1 u1.
  assert (X1 : executes (ins p c k r1) r1 = true).
  { rewrite Ei. unfold executes, icond. rewrite Ev. exact X. }
  rewrite Ei in X1 |- *. rewrite X1. rewrite X in Eo |- *. cbn [negb].
  assert (Upd : forall (a : val) j, upd r1 k a j = upd rf k a j).
  { intros a j. unfold upd. destruct (Nat.eqb j k); auto. }
  destruct (ins p c k rf) as [md xs cnd|md xs cnd w|md xs cnd en nw|f|] eqn:I;
    cbn [fst snd] in Eo |- *; try (apply (f_equal (@length _)) in Eo; cbn in Eo; lia).
  - (* a load *)
    cbn [icells] in *. injection Eo as Ee.
    rewrite take_cut.
    assert (Elp : elp e = take T c (KLd (dd xs), opT md) uf) by (rewrite <- Ee; reflexivity).
    rewrite <- Elp.
    assert (Elc : exists l, elp e = Some l).
    { unfold complete in Cm. rewrite (sh_i _ _ _ _ _ S_) in Cm. try rewrite I in Cm. destruct (elp e); [eauto|cbn in Cm; discriminate]. }
    destruct Elc as (l & El). rewrite El. unfold cut.
    assert (Sy : esym e = map (osym T (partobs T l)) (dd xs)).
    { destruct (sh_ld _ _ _ _ _ S_ md xs cnd I) as (_ & _ & H). exact (H l El). }
    assert (Sp_ : projs (length (dd xs)) (fill (length (dd xs)) (vf (nuT c) k)) = esym e).
    { destruct Sv as [H|H]; [exact H|discriminate]. }
    assert (Fe : e = mkE_ k (ILd md xs cnd) (esym e) [] [] false (Some l) None).
    { rewrite <- El. rewrite <- Ee. cbn. reflexivity. }
    assert (Sym : match (if Nat.ltb l n then Some l else None) with
                  | Some q => map (osym (firstn n T) (partobs (firstn n T) q)) (dd xs)
                  | None => if memn k cnt
                            then counted_sym (map (trunc n) of_) (ILd md xs cnd) (projs (length (dd xs)) (fill (length (dd xs)) (vf (nuT c) k)))
                            else projs (length (dd xs)) (fill (length (dd xs)) (vf (nuT c) k))
                  end = esym e).
    { destruct (Nat.ltb_spec l n) as [Ll|Ll].
      - rewrite Sy. apply map_ext. intros y.
        transitivity (osym (firstn n T ++ skipn n T) (partobs (firstn n T ++ skipn n T) l) y).
        + symmetry. apply osym_app.
          * exact (run_obs p N _ (run_prefix p N _ (skipn n T) ltac:(rewrite firstn_skipn; exact R))).
          * rewrite length_firstn. lia.
        + rewrite firstn_skipn. reflexivity.
      - rewrite Sp_. destruct (memn k cnt) eqn:Mk; [|reflexivity]. exact (Cnt eq_refl l El Ll eq_refl). }
    cbn [icells].
    rewrite Sym. split; [|split].
    + cbn [map]. f_equal. unfold trunc. rewrite <- Ee. cbn [eslot ei esym evs eexp eok elp esp]. unfold cut. rewrite <- ?Sym. rewrite <- Elp, El. reflexivity.
    + unfold below. destruct (Nat.ltb l n) eqn:Ln_; cbn [filter]; rewrite ?Ln_; reflexivity.
    + intros j. cbn [fst]. rewrite <- Sy. apply Upd.
  - (* a store *)
    cbn [icells] in *. injection Eo as Ee.
    assert (Ew : w r1 = w rf).
    { cbn [ieval] in Ev. injection Ev as _ Ev. exact Ev. }
    rewrite Ew, take_cut.
    assert (Fe : e = mkE_ k (ISt md xs cnd w) [] (projs (length (dd xs)) (w rf)) [] false None
                       (take T c (KSt (dd xs) (projs (length (dd xs)) (w rf)), opT md) uf)) by (symmetry; exact Ee).
    destruct (take T c (KSt (dd xs) (projs (length (dd xs)) (w rf)), opT md) uf) as [q|] eqn:Tk.
    2:{ exfalso. unfold complete in Cm. rewrite Fe in Cm. cbn in Cm. discriminate. }
    unfold cut. split; [|split].
    + cbn [map]. f_equal. all: try (rewrite Fe; unfold trunc, cut; reflexivity).
    + unfold below. destruct (Nat.ltb q n) eqn:Qn; cbn [filter]; rewrite ?Qn; reflexivity.
    + intros j. cbn [fst]. apply Ar.
  - (* a joint access *)
    cbn [icells] in *. injection Eo as Ee.
    assert (Een : en r1 = en rf /\ nw r1 = nw rf).
    { cbn [ieval] in Ev. injection Ev as _ E1 E2. auto. }
    rewrite (proj1 Een), (proj2 Een), take_cut.
    assert (Elp : elp e = take T c (KCl (dd xs) true, opT md) uf) by (rewrite <- Ee; reflexivity).
    rewrite <- Elp.
    assert (Elc : exists l, elp e = Some l).
    { unfold complete in Cm. rewrite (sh_i _ _ _ _ _ S_) in Cm. try rewrite I in Cm. destruct (elp e); [eauto|cbn in Cm; discriminate]. }
    destruct Elc as (l & El). rewrite El.
    destruct (sh_cas _ _ _ _ _ S_ md xs cnd en nw I) as (_ & Eex & _ & H).
    destruct (H l El) as (Sy & Esp & Eok). clear H.
    assert (Sp_ : projs (length (dd xs)) (fill (length (dd xs)) (vf (nuT c) k)) = esym e).
    { destruct Sv as [H|H]; [exact H|discriminate]. }
    assert (Fe : e = mkE_ k (ICas md xs cnd en nw) (esym e) (projs (length (dd xs)) (nw rf))
                       (projs (length (dd xs)) (en rf)) (eok e) (Some l) (esp e)).
    { rewrite <- El, <- Eex. rewrite <- Ee. cbn. reflexivity. }
    assert (Sym : match cut n (Some l) with
                  | Some q => map (osym (firstn n T) (partobs (firstn n T) q)) (dd xs)
                  | None => if memn k cnt
                            then counted_sym (map (trunc n) of_) (ICas md xs cnd en nw) (projs (length (dd xs)) (fill (length (dd xs)) (vf (nuT c) k)))
                            else projs (length (dd xs)) (fill (length (dd xs)) (vf (nuT c) k))
                  end = esym e).
    { unfold cut. destruct (Nat.ltb_spec l n) as [Ll|Ll].
      - rewrite Sy. apply map_ext. intros y.
        transitivity (osym (firstn n T ++ skipn n T) (partobs (firstn n T ++ skipn n T) l) y).
        + symmetry. apply osym_app.
          * exact (run_obs p N _ (run_prefix p N _ (skipn n T) ltac:(rewrite firstn_skipn; exact R))).
          * rewrite length_firstn. lia.
        + rewrite firstn_skipn. reflexivity.
      - rewrite Sp_. destruct (memn k cnt) eqn:Mk; [|reflexivity]. exact (Cnt eq_refl l El Ll eq_refl). }
    (* its outcome in the prefix is the execution's *)
    assert (Okm : eok e = true -> fits_exp (projs (length (dd xs)) (en rf)) (esym e) = true).
    { intros Ok. rewrite <- Eex. apply Cs; [rewrite (sh_i _ _ _ _ _ S_), I; reflexivity|exact Ok]. }
    assert (Key : forall key b, relfind rel key = Some b -> keyed key e = true -> eok e = b).
    { intros key b Hr Ke. exact (rel_outcome c rel cnt key b e FT Hr Ie Ke). }
    assert (Kt : keyed (RT l) e = true).
    { unfold keyed. rewrite (sh_i _ _ _ _ _ S_), I, El, Nat.eqb_refl. reflexivity. }
    assert (Ks : keyed (RS k) e = true).
    { unfold keyed. rewrite (sh_i _ _ _ _ _ S_), I, (sh_slot _ _ _ _ _ S_), Nat.eqb_refl. reflexivity. }
    assert (Ste : match match cut n (Some l) with Some q => storeof q 0 (firstn n T) | None => None end with
                  | Some (q, _) => Some q | None => None end = cut n (esp e) /\
                  match match cut n (Some l) with Some q => storeof q 0 (firstn n T) | None => None end with
                  | Some (_, o) => o
                  | None => match match cut n (Some l) with Some q => relfind rel (RT q) | None => None end with
                            | Some b => b
                            | None => match relfind rel (RS k) with
                                      | Some b => b
                                      | None => vg (nuT c) k && fits_exp (projs (length (dd xs)) (en rf)) (esym e)
                                      end
                            end
                  end = eok e).
    { assert (Open : match relfind rel (RS k) with
                     | Some b => b
                     | None => vg (nuT c) k && fits_exp (projs (length (dd xs)) (en rf)) (esym e)
                     end = eok e).
      { destruct (relfind rel (RS k)) as [b|] eqn:Rr; [symmetry; exact (Key _ _ Rr Ks)|]. rewrite Vg.
        destruct (eok e) eqn:Ok; [|reflexivity]. cbn [andb]. exact (Okm eq_refl). }
      unfold cut at 1 3 4. destruct (Nat.ltb_spec l n) as [Ll|Ll].
      - rewrite storeof_cut. cbn [Nat.add]. rewrite Esp, Eok.
        destruct (storeof l 0 T) as [[q o]|] eqn:So.
        + unfold cut. destruct (Nat.ltb q n); [auto|]. split; [reflexivity|].
          destruct (relfind rel (RT l)) as [b|] eqn:Rr; [rewrite <- Eok; symmetry; exact (Key _ _ Rr Kt)|].
          rewrite <- Eok. exact Open.
        + split; [reflexivity|]. destruct (relfind rel (RT l)) as [b|] eqn:Rr; [rewrite <- Eok; symmetry; exact (Key _ _ Rr Kt)|].
          rewrite <- Eok. exact Open.
      - split; [|exact Open]. rewrite Esp. destruct (storeof l 0 T) as [[q o]|] eqn:So; [|reflexivity].
        unfold cut. destruct (Nat.ltb_spec q n); [|reflexivity]. exfalso.
        destruct (storeof_spec _ _ _ _ _ So) as (a0 & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
        (* a store part is after its load part *)
        assert (Rq : run p N (firstn (S q) T)) by exact (run_prefix p N _ (skipn (S q) T) ltac:(rewrite firstn_skipn; exact R)).
        assert (Lq : q < length T) by (apply nth_error_Some; congruence).
        destruct (run_linked p N _ Rq q a0 ys vs l o) as (q' & w' & Hq' & _); [|exact Ka|].
        { rewrite nth_error_firstn. destruct (Nat.ltb_spec q (S q)); [exact Ha|lia]. }
        rewrite nth_error_firstn in Hq'. destruct (Nat.ltb_spec l (S q)) as [Lq'|]; [|discriminate].
        lia. }
    destruct Ste as [S1 S2].
    rewrite Sym, S1, S2. split; [|split].
    + cbn [map]. f_equal. unfold trunc. cbn [eslot ei esym evs eexp eok elp esp]. rewrite <- Sy, <- Eok, <- Esp. reflexivity.
    + unfold below, cut. rewrite Esp. destruct (storeof l 0 T) as [[q o]|]; cbn [filter];
        destruct (Nat.ltb l n) eqn:Ln_; try (destruct (Nat.ltb q n) eqn:Qn); cbn [filter]; rewrite ?Ln_, ?Qn; reflexivity.
    + intros j. cbn [fst]. rewrite <- Eok, <- Sy. apply Upd.
  - (* a fence *)
    cbn [icells] in *. injection Eo as Ee. rewrite take_cut.
    assert (Fe : e = mkE_ k (IFn f) [] [] [] false None (take T c (KF f, opT ty0) uf)) by (symmetry; exact Ee).
    destruct (take T c (KF f, opT ty0) uf) as [q|] eqn:Tk.
    2:{ exfalso. unfold complete in Cm. rewrite Fe in Cm. cbn in Cm. discriminate. }
    unfold cut. split; [|split].
    + cbn [map]. f_equal. all: try (rewrite Fe; unfold trunc, cut; reflexivity).
    + unfold below. destruct (Nat.ltb q n) eqn:Qn; cbn [filter]; rewrite ?Qn; reflexivity.
    + intros j. cbn [fst]. apply Ar.
Qed.

Lemma lp_kind : forall c k e l x, k < N -> In e (fin c) -> eslot e = k ->
  outs (St p c T (S k)) = e :: outs (St p c T k) -> elp e = Some l -> nth_error T l = Some x ->
  match pkd x with KLd _ | KCl _ _ => True | _ => False end.
Proof.
  intros c k e l x Lk_ Ie Es Ek El Hx. destruct (step_shape c k e Ek) as (S_ & Xk & _).
  set (r0 := rg_ (St p c T k)) in *.
  assert (G : forall s0 u, take T c s0 u = Some l -> (exists ys, fst s0 = KLd ys) \/ (exists ys w, fst s0 = KCl ys w) ->
              match pkd x with KLd _ | KCl _ _ => True | _ => False end).
  { intros s0 u H K. destruct (take_spec _ _ _ _ _ H) as (q & Hq & _ & Sg & _). rewrite Hx in Hq. injection Hq as <-.
    apply samesig_kcv in Sg. destruct K as [(ys & K)|(ys & w & K)]; rewrite K in Sg; revert Sg; destruct (pkd x); intros Sg; cbn in Sg; try discriminate; exact I. }
  destruct (ins p c k r0) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I9.
  - destruct (sh_ld _ _ _ _ _ S_ _ _ _ I9) as (H & _). rewrite El in H. symmetry in H. apply (G _ _ H). cbn [fst]. first [left; eexists; reflexivity | right; do 2 eexists; reflexivity].
  - destruct (sh_st _ _ _ _ _ S_ _ _ _ _ I9) as (H & _). congruence.
  - destruct (sh_cas _ _ _ _ _ S_ _ _ _ _ _ I9) as (H & _). rewrite El in H. symmetry in H. apply (G _ _ H). cbn [fst]. first [left; eexists; reflexivity | right; do 2 eexists; reflexivity].
  - destruct (sh_fn _ _ _ _ _ S_ _ I9) as (H & _). congruence.
  - exfalso. assert (ei e = INop) by (rewrite (sh_i _ _ _ _ _ S_); exact I9).
    destruct (ev_pushed p c T N e Ie) as (_ & P9 & _). unfold pushes in P9. rewrite Es in P9. fold r0 in P9.
    rewrite I9 in P9. cbn in P9. discriminate.
Qed.

(* ---------- tied and stored at slot k ---------- *)
(* one store part to a load part *)
Lemma walk_esp : forall c t cnt rel act nu n e l, In e (outs (wrun p c t cnt rel act nu n)) -> is_cas (ei e) = true ->
  elp e = Some l -> esp e = match storeof l 0 t with Some (s, _) => Some s | None => None end.
Proof.
  intros c t cnt rel act nu n. induction n as [|n IH]; intros e l Ie Ic El; [destruct Ie|].
  rewrite wrun_S_nu in Ie. destruct (wrun p c t cnt rel act nu n) as [[r u] o]. unfold outs in *. cbn [snd] in IH.
  unfold vstep in Ie. destruct (negb _); [exact (IH e l Ie Ic El)|].
  destruct (ins p c n r) as [md xs g|md xs g v|md xs g ex nw|f|]; cbn [snd] in Ie;
    try (destruct Ie as [<-|Ie]; [discriminate Ic|exact (IH e l Ie Ic El)]); [|exact (IH e l Ie Ic El)].
  destruct Ie as [<-|Ie]; [|exact (IH e l Ie Ic El)]. cbn [elp esp] in *. rewrite El.
  destruct (storeof l 0 t) as [[s o0]|]; reflexivity.
Qed.
Lemma store_once : forall t, run p N t -> forall s y xs vs l ok, nth_error t s = Some y -> pkd y = KCs xs vs l ok ->
  storeof l 0 t = Some (s, ok).
Proof.
  intros t Rt. induction Rt as [|t x Rt IH P Sa]; intros s y xs vs l ok Hy Ky; [destruct s; discriminate|].
  destruct (lt_dec s (length t)) as [L|L].
  - rewrite nth_error_app1 in Hy by exact L. apply storeof_app. exact (IH s y xs vs l ok Hy Ky).
  - rewrite nth_error_app2 in Hy by lia. destruct (s - length t) as [|d] eqn:D; [|destruct d; discriminate].
    injection Hy as ->. assert (Es : s = length t) by lia.
    assert (No : storeof l 0 t = None).
    { assert (G : forall e, (forall z, In e (outs (wrun p (pctx y) t (ccnt t (pctx y) ++ pcnt y) z false nuact N)) -> True) -> True) by auto.
      clear G. assert (Ev : exists cnt rel act nu e, In e (outs (wrun p (pctx y) t cnt rel act nu N)) /\ is_cas (ei e) = true /\
                        elp e = Some l /\ esp e = None).
      { destruct P as (_ & _ & [[Io _]|[_ (_ & _ & _ & C4 & _)]]).
        - unfold inorder in Io. destruct (find _ (actual p t (pctx y) N)) as [e|] eqn:F; [|discriminate].
          apply find_some in F. destruct F as [Ie _]. unfold actual, perform in Ie. apply in_rev in Ie.
          rewrite Ky in Io. repeat (apply andb_true_iff in Io; destruct Io as [Io ?]).
          exists [], [], true, nuact, e. split; [exact Ie|]. split; [exact Io|].
          destruct (elp e) as [l'|]; [|discriminate]. split.
          + match goal with H : Nat.eqb l l' = true |- _ => apply Nat.eqb_eq in H; subst; reflexivity end.
          + destruct (esp e); [|reflexivity]. match goal with H : negb (isSome (Some _)) = true |- _ => discriminate H end.
        - specialize (C4 nuact). apply cond4_in in C4. destruct C4 as (e & Ie & Le). unfold with_x, perform in Ie.
          apply in_rev in Ie. apply lacks_kcv_of in Le. cbn [fst psig] in Le. rewrite Ky in Le. unfold lacks_kcv in Le. destruct (ei e) eqn:Ei; try discriminate Le.
          repeat (apply andb_true_iff in Le; destruct Le as [Le ?]).
          eexists _, _, _, _, e. split; [exact Ie|]. split; [rewrite Ei; reflexivity|].
          destruct (elp e) as [l'|]; [|discriminate]. split.
          + apply Nat.eqb_eq in Le. subst. reflexivity.
          + destruct (esp e); [|reflexivity]. match goal with H : negb (isSome (Some _)) = true |- _ => discriminate H end. }
      destruct Ev as (cnt & rel & act & nu & e & Ie & Ic & El & Ep).
      pose proof (walk_esp (pctx y) t cnt rel act nu N e l Ie Ic El) as Q. rewrite Ep in Q.
      destruct (storeof l 0 t) as [[s9 o9]|]; [discriminate|reflexivity]. }
    rewrite storeof_new by exact No. rewrite Ky, Nat.eqb_refl. cbn [plus]. rewrite Es. reflexivity.
Qed.
(* the outcome a store part of the execution shows *)
Lemma from_T_shown : forall c rel cnt s y, from_T c rel cnt -> nth_error T s = Some y -> from_T c (rel ++ ownsh y) cnt.
Proof.
  intros c rel cnt s y [A B] Hy. split; [exact A|]. intros k b H.
  assert (G : relfind rel k = Some b \/ exists l, k = RT l /\ In (RT l, b) (ownsh y)).
  { clear - H. unfold relfind in *. induction rel as [|[k0 b0] R9 IH]; cbn [app find fst] in *.
    - right. unfold ownsh in *. destruct (pkd y) as [| | |xs vs l ok|]; cbn [find fst] in H; try discriminate H.
      destruct k as [j|j]; cbn [rkey_eqb] in H; [|discriminate H]. destruct (Nat.eqb_spec l j) as [->|]; [|discriminate H].
      injection H as ->. exists j. split; [reflexivity|left; reflexivity].
    - destruct (rkey_eqb k0 k); [auto|exact (IH H)]. }
  destruct G as [G|(l & -> & I)]; [exact (B k b G)|]. right. unfold ownsh in I.
  destruct (pkd y) as [| | |xs vs l0 ok|] eqn:K; cbn [In] in I; try contradiction. destruct I as [I|[]].
  injection I as <- <-. exists l0, s. split; [reflexivity|]. exact (store_once T R s y xs vs l0 ok Hy K).
Qed.

Lemma from_prefix : forall n x c, nth_error T n = Some x -> pctx x = c ->
  from_T c (crel (firstn n T) c ++ prel x) (ccnt (firstn n T) c ++ pcnt x).
Proof.
  intros n x c Hx Cx. destruct (firstn_snoc T n x Hx) as (_ & E2 & _).
  assert (A : forall t1 t2, ccnt (t1 ++ t2) c = ccnt t1 c ++ ccnt t2 c) by (intros; apply flat_map_app).
  assert (B : forall t1 t2, crel (t1 ++ t2) c = crel t1 c ++ crel t2 c) by (intros; apply flat_map_app).
  split.
  - intros j I. rewrite E2. change (x :: skipn (S n) T) with ([x] ++ skipn (S n) T). rewrite !A.
    unfold ccnt at 2. cbn [flat_map]. rewrite Cx, Nat.eqb_refl, app_nil_r. rewrite !in_app_iff in *. tauto.
  - intros k b H. unfold relfind in H. destruct (find _ _) as [[k' b']|] eqn:F; [|discriminate]. injection H as ->.
    apply find_some in F. destruct F as [I Q]. cbn [fst] in Q. left. exists k'. split; auto.
    rewrite E2. change (x :: skipn (S n) T) with ([x] ++ skipn (S n) T). rewrite !B.
    unfold crel at 2. cbn [flat_map]. rewrite Cx, Nat.eqb_refl, app_nil_r. rewrite !in_app_iff in *. tauto.
Qed.

(* one evaluation of a walk at most takes a given load part *)
Lemma lp_once : forall c t cnt rel act nu n e0 e1 q, linked t ->
  In e0 (outs (wrun p c t cnt rel act nu n)) -> In e1 (outs (wrun p c t cnt rel act nu n)) ->
  elp e0 = Some q -> elp e1 = Some q -> e0 = e1.
Proof.
  intros c t cnt rel act nu n e0 e1 q Lk9 I0 I1 E0 E1.
  assert (Wv : winv t c (wrun p c t cnt rel act nu n)).
  { clear - Lk9. induction n as [|n IH]; [cbn; repeat split; auto; constructor|].
    rewrite wrun_S_nu. apply vstep_winv_act; auto. }
  assert (Nd : NoDup (flat_map parts_of (outs (wrun p c t cnt rel act nu n)))).
  { unfold winv, outs in *. destruct (wrun p c t cnt rel act nu n) as [[r u] o]. cbn [snd].
    destruct Wv as (E & H & _). rewrite <- E. exact H. }
  apply (flat_once _ _ parts_of q _ Nd e0 e1 I0 I1); apply lp_in; assumption.
Qed.

(* the outcome x shows is consistent with any walk that lacks x: one evaluation at most took the load
   part, the first lacking one did, and it has that outcome, a success permitted *)
Lemma consistent_shown : forall c t cnt rel Rq act nu n x, linked t ->
  cond4 (psig x) [] (outs (wrun p c t cnt rel act nu n)) = true \/
  cond4 (psig x) [] (rev (outs (wrun p c t cnt rel act nu n))) = true ->
  Model.consistent Rq (rev (outs (wrun p c t cnt rel act nu n))) = true ->
  Model.consistent (Rq ++ ownsh x) (rev (outs (wrun p c t cnt rel act nu n))) = true.
Proof.
  intros c t cnt rel Rq act nu n x Lk9 C4 C.
  set (w := wrun p c t cnt rel act nu n) in *.
  assert (Wv : winv t c w).
  { unfold w. clear - Lk9. induction n as [|n IH]; [cbn; repeat split; auto; constructor|].
    rewrite wrun_S_nu. apply vstep_winv_act; auto. }
  assert (Nd : NoDup (flat_map parts_of (outs w))).
  { unfold winv, outs in *. destruct w as [[r u] o]. cbn [snd]. destruct Wv as (E & H & _). rewrite <- E. exact H. }
  assert (E0 : exists e0, In e0 (outs w) /\ lacks (psig x) e0 = true).
  { destruct C4 as [H|H]; apply cond4_in in H; destruct H as (e & I & L); exists e; split; auto. apply in_rev. exact I. }
  destruct E0 as (e0 & I0 & L0).
  unfold Model.consistent in *. apply forallb_forall. intros e Ie. rewrite forallb_forall in C. specialize (C e Ie).
  apply in_rev in Ie. apply orb_true_iff in C. apply orb_true_iff. destruct C as [C|C]; [left; exact C|].
  destruct (is_cas (ei e)) eqn:Ic; [right|left; reflexivity].
  apply andb_true_iff in C. destruct C as [C1 C2].
  assert (K : forall kb, In kb (ownsh x) -> keyed (fst kb) e = true ->
            snd kb = eok e /\ (eok e = true -> fits_exp (eexp e) (esym e) = true)).
  { intros kb Ik Ke. unfold ownsh in Ik. destruct (pkd x) as [| | |xs vs l ok|] eqn:Kx; cbn [In] in Ik; try contradiction.
    destruct Ik as [Ik|[]]. subst kb. cbn [fst snd] in *. unfold keyed in Ke. rewrite Ic in Ke. cbn [andb] in Ke.
    destruct (elp e) as [l'|] eqn:El; [|discriminate]. apply Nat.eqb_eq in Ke. subst l'.
    apply lacks_kcv_of in L0. cbn [fst psig] in L0. rewrite Kx in L0. unfold lacks_kcv in L0. destruct (ei e0) eqn:Ei0; try discriminate L0.
    repeat (apply andb_true_iff in L0; destruct L0 as [L0 ?]).
    destruct (elp e0) as [l0|] eqn:El0; [|discriminate]. apply Nat.eqb_eq in L0. subst l0.
    assert (e0 = e).
    { apply (flat_once _ _ parts_of l _ Nd e0 e I0 Ie); apply lp_in; assumption. }
    subst e0.
    match goal with H : Bool.eqb _ ok = true |- _ => apply Bool.eqb_prop in H; rewrite H end.
    split; [reflexivity|]. intros Ok. subst ok.
    match goal with H : negb true || _ = true |- _ => exact H end || (rewrite Ok in *; assumption). }
  apply andb_true_iff. split.
  - rewrite forallb_app. apply andb_true_iff. split; [exact C1|]. apply forallb_forall. intros kb Ik.
    destruct (keyed (fst kb) e) eqn:Ke; [|reflexivity]. destruct (K kb Ik Ke) as [Q _]. rewrite Q, Bool.eqb_reflx. reflexivity.
  - destruct (eok e) eqn:Ok; [|reflexivity]. cbn [negb orb] in *.
    destruct (existsb (fun kb => keyed (fst kb) e) (Rq ++ ownsh x)) eqn:Ex; [|reflexivity]. cbn [negb orb].
    rewrite existsb_app in Ex. apply orb_true_iff in Ex. destruct Ex as [Ex|Ex].
    + rewrite Ex in C2. cbn [negb orb] in C2. exact C2.
    + apply existsb_exists in Ex. destruct Ex as (kb & Ik & Ke). destruct (K kb Ik Ke) as [_ Q]. exact (Q eq_refl).
Qed.

Lemma from_own : forall n x c, nth_error T n = Some x -> pctx x = c ->
  from_T c (crel (firstn n T) c ++ own_rel p (firstn n T) x N) (ccnt (firstn n T) c ++ pcnt x).
Proof.
  intros n x c Hx Cx. pose proof (from_prefix n x c Hx Cx) as F. unfold own_rel.
  destruct (inorder p (firstn n T) x N).
  - rewrite app_nil_r. exact F.
  - rewrite app_assoc. exact (from_T_shown c _ _ n x F Hx).
Qed.

Definition vals_at (e : ev) (x : part) : Prop :=
  match pkd x with KCs _ vs _ ok => ok = eok e /\ vs = (if eok e then evs e else esym e) | _ => True end.

(* an in-order part goes, in the execution, to the evaluation at the first slot that was not complete
   when it happened; everything before that slot had happened *)
Lemma inorder_at : forall c n x, nth_error T n = Some x -> pctx x = c -> inorder p (firstn n T) x N = true ->
  exists m, m < N /\ St p c T m = St p c (firstn n T) m /\
    (forall a, In a (outs (St p c (firstn n T) m)) -> complete (firstn n T) a = true) /\
    exists em, outs (St p c T (S m)) = em :: outs (St p c T m) /\ In n (parts_of em) /\ vals_at em x.
Proof.
  intros c n x Hx Cx Io.
  destruct (firstn_snoc T n x Hx) as (_ & E2 & Ln).
  set (t := firstn n T) in *. set (rest := skipn (S n) T) in *.
  assert (Rtx : run p N (t ++ [x])).
  { apply (run_prefix p N _ rest). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
  destruct (run_inv _ _ _ _ Rtx) as [Rt _].
  assert (Obt : obs_w t) by exact (run_obs _ _ _ Rt).
  assert (Lkt_ : linked t) by exact (run_linked _ _ _ Rt).
  assert (Lnt : n < length T) by (apply nth_error_Some; congruence).
  rewrite inorder_fits, Cx in Io.
  destruct (front_exists p N c t 0 ltac:(lia)) as (m & _ & Fr); [intros ? []|].
  rewrite (front_find p N c t m Fr) in Io. destruct (Nat.ltb_spec m N) as [Lm|Lm]; [|discriminate].
  pose proof Fr as (_ & Dn & F). destruct (F Lm) as (et & Eot & Cet).
  rewrite Eot in Io. cbn [rev] in Io. rewrite nth_error_app2 in Io by (rewrite length_rev; lia).
  rewrite length_rev, Nat.sub_diag in Io. cbn in Io.
  assert (Fr_ : front p N (pctx x) t m) by (rewrite Cx; exact Fr).
  destruct (St_T p N T R t x rest m E2 Fr_) as [ES DS]. rewrite Cx in ES, DS.
  (* the execution's evaluation at slot m takes x *)
  assert (At : exists em, outs (St p c T (S m)) = em :: outs (St p c T m) /\ In n (parts_of em) /\
                 (vals_at em x)).
  { rewrite St_S in Eot |- *. unfold stp, vstep, outs in Eot |- *. rewrite ES.
    assert (Uo : ~ In n (used_ (St p c t m))). { intros I. pose proof (used_lt p c t m n Lkt_ I). lia. }
    unfold used_ in Uo. destruct (St p c t m) as [[r1 u1] o1]. cbn [fst snd] in *.
    destruct (negb _); [apply (f_equal (@length _)) in Eot; cbn in Eot; lia|].
    assert (New : forall s0, take t c s0 u1 = None -> samesig (psig x) s0 = true -> take T c s0 u1 = Some n).
    { intros s0 H Sg. rewrite E2. change (x :: rest) with ([x] ++ rest). rewrite app_assoc. apply take_app.
      rewrite take_new by exact H. rewrite Cx, Nat.eqb_refl, Sg, Ln. cbn [andb].
      destruct (memn n u1) eqn:M; [|reflexivity]. apply memn_in in M. contradiction. }
    destruct (ins p c m r1) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I; cbn [snd] in Eot |- *;
      try (apply (f_equal (@length _)) in Eot; cbn in Eot; lia);
      injection Eot as Et; rewrite <- Et in Io; unfold fits, lacks, psig, lacks_kcv, sameops in Io; cbn [fst snd ei elp esp evs esym eexp icells] in Io;
      unfold vals_at; destruct (pkd x) as [ys|ys vs|ys w|ys vs l ok|h] eqn:K; try discriminate Io;
      eexists; (split; [reflexivity|]); unfold parts_of; cbn [esp elp evs esym eok icells].
    + apply andb_prop in Io. destruct Io as [Io Fo]. apply andb_true_iff in Io. destruct Io as [I1 I2].
      destruct (take t c (KLd (dd xs), opT md) u1) eqn:Tk; [cbn in I1; discriminate|].
      rewrite (New _ Tk); [|apply samesig_part; rewrite K; [cbn [same_kcv]; rewrite lst_eqb_sym; exact I2|exact Fo]]. split; [left; reflexivity|exact Logic.I].
    + apply andb_prop in Io. destruct Io as [Io Fo]. repeat (apply andb_true_iff in Io; destruct Io as [Io ?]).
      destruct (take t c (KSt _ _, opT md) u1) eqn:Tk; [cbn in Io; discriminate|].
      rewrite (New _ Tk); [split; [left; reflexivity|exact Logic.I]|].
      apply samesig_part; rewrite K; [|exact Fo]. cbn [same_kcv]. apply andb_true_iff. split; rewrite lst_eqb_sym; assumption.
    + apply andb_prop in Io. destruct Io as [Io Fo]. apply andb_prop in Fo. destruct Fo as [Fo _].
      apply andb_true_iff in Io. destruct Io as [I1 I2].
      destruct (take t c (KCl (dd xs) true, opT md) u1) eqn:Tk; [cbn in I1; discriminate|].
      rewrite (New _ Tk); [|apply samesig_part; rewrite K; [cbn [same_kcv]; rewrite lst_eqb_sym; exact I2|exact Fo]].
      split; [apply in_or_app; right; left; reflexivity|exact Logic.I].
    + repeat (apply andb_true_iff in Io; destruct Io as [Io ?]).
      destruct (take t c (KCl (dd xs) true, opT md) u1) as [q|] eqn:Tk; [|cbn in *; discriminate].
      match goal with H : Nat.eqb l q = true |- _ => apply Nat.eqb_eq in H; subst q end.
      destruct (storeof l 0 t) as [[s0 o0]|] eqn:So; [cbn in *; discriminate|].
      assert (TkT : take T c (KCl (dd xs) true, opT md) u1 = Some l) by (rewrite E2; apply take_app; exact Tk).
      assert (SoT : storeof l 0 T = Some (n, ok)).
      { rewrite E2. change (x :: rest) with ([x] ++ rest). rewrite app_assoc. apply storeof_app.
        rewrite storeof_new by exact So. rewrite K, Nat.eqb_refl, Ln. reflexivity. }
      rewrite TkT, SoT. split; [left; reflexivity|]. split; [reflexivity|].
      match goal with H : lst_eqb vs _ = true |- _ => apply lst_eqb_eq in H; rewrite H end. cbn [evs esym].
      destruct ok; [reflexivity|]. apply map_ext. intros y.
      pose proof (take_lt _ _ _ _ _ Tk) as Ll.
      transitivity (osym (t ++ x :: rest) (partobs (t ++ x :: rest) l) y).
      * symmetry. apply osym_app; auto.
      * rewrite <- E2. reflexivity.
    + apply andb_prop in Io. destruct Io as [Io _]. apply andb_true_iff in Io. destruct Io as [I1 I2].
      destruct (take t c (KF f, opT ty0) u1) eqn:Tk; [cbn in I1; discriminate|].
      rewrite (New _ Tk); [split; [left; reflexivity|exact Logic.I]|].
      apply samesig_part; rewrite K; [|reflexivity]. cbn [same_kcv]. apply fk_eqb_eq in I2. subst h. apply fk_eqb_eq. reflexivity. }
  exists m. split; [exact Lm|]. split; [exact ES|]. split; [exact Dn|exact At].
Qed.

Lemma slot_step : forall c k e n x, k < N -> In e (fin c) -> eslot e = k -> In n (parts_of e) ->
  nth_error T n = Some x ->
  (forall m cnt rel, m <= length T -> from_T c rel cnt -> agree m c cnt rel k) ->
  (forall a, In a (outs (St p c T k)) -> tiedb (ei a) (ei e) = true -> happened (trunc n a) = true) /\ vals_at e x.
Proof.
  intros c k e n x Lk_ Ie Es Pn Hx Agr.
  destruct (firstn_snoc T n x Hx) as (_ & E2 & Ln).
  set (t := firstn n T) in *. set (rest := skipn (S n) T) in *.
  assert (Rtx : run p N (t ++ [x])).
  { apply (run_prefix p N _ rest). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
  destruct (run_inv _ _ _ _ Rtx) as [Rt Px].
  assert (Obt : obs_w t) by exact (run_obs _ _ _ Rt).
  assert (Lkt_ : linked t) by exact (run_linked _ _ _ Rt).
  assert (Lnt : n < length T) by (apply nth_error_Some; congruence).
  (* e belongs to c, and so does x *)
  destruct (evk c e Ie) as (Hl & Hs & _).
  assert (Cx : pctx x = c).
  { unfold parts_of in Pn. apply in_app_iff in Pn. destruct Pn as [Pn|Pn].
    - destruct (esp e) as [s|]; [|destruct Pn]. destruct Pn as [<-|[]]. destruct (Hs _ eq_refl) as (q & Hq & P & _). congruence.
    - destruct (elp e) as [l|]; [|destruct Pn]. destruct Pn as [<-|[]]. destruct (Hl _ eq_refl) as (q & Hq & P & _). congruence. }
  assert (Ek : outs (St p c T (S k)) = e :: outs (St p c T k)).
  { pose proof (ev_pushed p c T N e Ie) as (_ & _ & H & _). rewrite Es in H. exact H. }
  destruct (step_shape c k e Ek) as (S_ & Xk & Rg).
  set (r0 := rg_ (St p c T k)) in *. set (u0 := used_ (St p c T k)) in *.
  (* the parts before slot k are not those of e *)
  assert (Nu : forall i, In i (parts_of e) -> ~ In i u0).
  { intros i Pi I. unfold u0 in I. rewrite used_parts in I by exact Lk. apply in_flat_map in I.
    destruct I as (a & Ia & Pa). assert (a = e) by (apply (one c a e i); auto; apply (in_fin c k); [lia|exact Ia]).
    subst a. pose proof (outs_slot p c T k e Ia). lia. }
  destruct Px as (_ & _ & [[Io _]|[_ (Est & _ & _ & C4 & _)]]).
  - (* in order *)
    destruct (inorder_at c n x Hx Cx Io) as (m & Lm & ES & Dn & At). fold t in ES, Dn.
    destruct At as (em & Eom & Pm & Vm).
    assert (Iem : In em (fin c)). { apply (in_fin c (S m)); [lia|]. rewrite Eom. left. reflexivity. }
    assert (em = e) by (apply (one c em e n); auto). subst em.
    assert (m = k).
    { destruct (ev_pushed p c T (S m) e) as (_ & _ & _ & _). { rewrite Eom. left. reflexivity. }
      rewrite St_S in Eom. pose proof (stp_shape p c T true [] [] (St p c T m) m) as H.
      destruct (pushes p c (St p c T m) m).
      - destruct H as (e9 & E9 & Es9 & _). rewrite E9 in Eom. injection Eom as ->. congruence.
      - rewrite H in Eom. apply (f_equal (@length _)) in Eom. cbn in Eom. lia. }
    subst m. split; [|exact Vm].
    intros a Ia _. rewrite ES in Ia. pose proof (Dn a Ia) as Ca.
    assert (IaT : In a (fin c)). { apply (in_fin c k); [lia|]. rewrite ES. exact Ia. }
    destruct (ev_St p c t k a Lkt_ Ia) as (Hla & Hsa & _).
    assert (Below_ : forall i, In i (parts_of a) -> i < n).
    { intros i Pi. rewrite <- Ln. apply (used_lt p c t k i Lkt_). rewrite used_parts by exact Lkt_.
      apply in_flat_map. eauto. }
    assert (Cl : forall l, elp a = Some l -> cut n (elp a) = Some l).
    { intros l El. rewrite El. unfold cut. assert (l < n) by (apply Below_; apply lp_in; exact El).
      destruct (Nat.ltb_spec l n); [reflexivity|lia]. }
    assert (Cs_ : forall s0, esp a = Some s0 -> cut n (esp a) = Some s0).
    { intros s0 El. rewrite El. unfold cut. assert (s0 < n) by (apply Below_; apply sp_in; exact El).
      destruct (Nat.ltb_spec s0 n); [reflexivity|lia]. }
    unfold happened, trunc. cbn [ei elp esp eok]. unfold complete in Ca.
    destruct (ei a) eqn:Eia.
    + destruct (elp a) as [l|]; [rewrite (Cl l eq_refl); reflexivity|discriminate].
    + destruct (esp a) as [s0|]; [rewrite (Cs_ s0 eq_refl); reflexivity|discriminate].
    + destruct (elp a) as [l|] eqn:El; [|discriminate]. rewrite (Cl l eq_refl). cbn [isSome andb].
      destruct (esp a) as [s0|] eqn:Esa; [rewrite (Cs_ s0 eq_refl); reflexivity|]. cbn [isSome orb] in Ca |- *.
      unfold cut. cbn [isSome orb]. destruct (eok a) eqn:Oa; [|reflexivity]. exfalso.
      (* it succeeds in the execution, so its load part is marked to have a store part *)
      apply negb_true_iff in Ca.
      destruct (ev_pushed p c T N a IaT) as (La & _ & Eoa & _). destruct (step_shape c (eslot a) a Eoa) as (Sa & _ & _).
      assert (Ia_ : exists md xs cnd en nw, ins p c (eslot a) (rg_ (St p c T (eslot a))) = ICas md xs cnd en nw).
      { pose proof (sh_i _ _ _ _ _ Sa) as H. rewrite Eia in H. destruct (ins p c (eslot a) _); try discriminate.
        do 5 eexists. reflexivity. }
      destruct Ia_ as (md9 & xs9 & cnd9 & en9 & nw9 & I9).
      destruct (sh_cas _ _ _ _ _ Sa _ _ _ _ _ I9) as (_ & _ & _ & H9). destruct (H9 l El) as (_ & _ & Ok9).
      rewrite Oa in Ok9. destruct (storeof l 0 T) as [[s9 o9]|] eqn:So9; [|discriminate]. subst o9.
      destruct (storeof_spec _ _ _ _ _ So9) as (a9 & ys & vs & Ha9 & _ & Ka9). rewrite Nat.sub_0_r in Ha9.
      assert (Rs : run p N (firstn s9 T ++ [a9])).
      { destruct (firstn_snoc T s9 a9 Ha9) as (_ & E9 & _).
        apply (run_prefix p N _ (skipn (S s9) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E9. exact R. }
      destruct (run_inv _ _ _ _ Rs) as [Rs0 Ps].
      pose proof (will_x p N (firstn s9 T ++ a9 :: skipn (S s9) T) ltac:(rewrite <- (proj1 (proj2 (firstn_snoc T s9 a9 Ha9))); exact R)
                   (firstn s9 T) a9 (skipn (S s9) T) eq_refl) as Wi.
      pose proof (Wi _ _ _ _ Ka9) as W9.
      assert (Ll : l < n) by (apply Below_; apply lp_in; exact El).
      destruct (run_linked p N _ Rs s9 a9 ys vs l true) as (q9 & w9 & Hq9 & _); [|exact Ka9|].
      { rewrite nth_error_app2; rewrite length_firstn; [|lia].
        assert (s9 < length T) by (apply nth_error_Some; congruence). replace (s9 - Nat.min s9 (length T)) with 0 by lia. reflexivity. }
      assert (Lq : l < s9).
      { assert (partwill (firstn s9 T) l = true) by exact W9. unfold partwill in H.
        destruct (nth_error (firstn s9 T) l) eqn:E; [|discriminate].
        assert (l < length (firstn s9 T)) by (apply nth_error_Some; congruence). rewrite length_firstn in H0. lia. }
      assert (PT : partwill T l = true).
      { rewrite <- (firstn_skipn s9 T). rewrite partwill_app; [exact W9|]. rewrite length_firstn.
        assert (s9 < length T) by (apply nth_error_Some; congruence). lia. }
      assert (partwill t l = partwill T l).
      { rewrite E2. symmetry. apply partwill_app. lia. }
      congruence.
    + destruct (esp a) as [s0|]; [rewrite (Cs_ s0 eq_refl); reflexivity|discriminate].
    + destruct (esp a) as [s0|]; [rewrite (Cs_ s0 eq_refl); reflexivity|discriminate].
  - (* early: under the execution's own valuation *)
    specialize (C4 (nuT c)).
    set (cnt := ccnt t c ++ pcnt x) in *. set (rel := crel t c ++ prel x ++ ownsh x) in *.
    assert (FT : from_T c rel cnt).
    { unfold rel. rewrite app_assoc. exact (from_T_shown c _ cnt n x (from_prefix n x c Hx Cx) Hx). }
    unfold with_x in C4. rewrite Cx in C4. fold cnt rel in C4. unfold perform in C4.
    change (snd (wrun p c t cnt rel false (nuT c) N)) with (outs (wrun p c t cnt rel false (nuT c) N)) in C4.
    destruct (Agr n cnt rel ltac:(lia) FT) as (Ao & Au & Ar). fold t in Ao, Au, Ar.
    set (v := wrun p c t cnt rel false (nuT c) k) in *.
    destruct (val_later p c t cnt rel false (nuT c) (S k) N Lk_) as (_ & lv & Ev_ & Later). cbv zeta in Ev_, Later.
    rewrite Ev_, rev_app_distr in C4.
    (* the evaluation the valuation puts at slot k *)
    assert (Iv : ins p c k (rg_ v) = ins p c k r0 /\ ieval (ins p c k r0) (rg_ v) = ieval (ins p c k r0) r0).
    { destruct (W c k r0 (rg_ v)) as [A B]; [intros j _; symmetry; apply Ar|]. auto. }
    destruct Iv as [Ivi Ivv].
    assert (Pv : pushes p c v k = true).
    { unfold pushes. rewrite Ivi. assert (Ex : executes (ins p c k r0) (rg_ v) = executes (ins p c k r0) r0)
        by (unfold executes, icond; rewrite Ivv; reflexivity). rewrite Ex, Xk. cbn [andb].
      destruct (ins p c k r0) eqn:I; try reflexivity. exfalso.
      assert (ei e = INop) by (rewrite (sh_i _ _ _ _ _ S_); exact I). destruct (ev_pushed p c T N e Ie) as (_ & P9 & _ & Ei9).
      unfold pushes in P9. rewrite Es in P9. fold r0 in P9. rewrite I in P9. cbn in P9. discriminate. }
    pose proof (val_shape p c t cnt rel false (nuT c) v k) as Sh. rewrite Pv in Sh. destruct Sh as (ev_ & Eov & Esv & Eiv).
    assert (Ev1 : outs (wrun p c t cnt rel false (nuT c) (S k)) = ev_ :: map (trunc n) (outs (St p c T k))).
    { rewrite wrun_S_nu. fold v. rewrite Eov, Ao. reflexivity. }
    rewrite Ev1 in C4. cbn [rev] in C4. rewrite <- app_assoc in C4. cbn [app] in C4.
    (* nothing before slot k lacks x *)
    assert (Before : forall a, In a (outs (St p c T k)) -> lacks (psig x) (trunc n a) = false).
    { intros a Ia. assert (IaT : In a (fin c)) by (apply (in_fin c k); [lia|exact Ia]).
      destruct (lacks (psig x) (trunc n a)) eqn:L; [|reflexivity]. exfalso.
      assert (Ka : eslot a < k) by exact (outs_slot p c T k a Ia).
      assert (Ne : a <> e) by (intros ->; lia).
      destruct (final_ev p N T Fin c a IaT) as [Cma _].
      destruct (ev_pushed p c T k a Ia) as (_ & _ & Eoa & _). destruct (step_shape c (eslot a) a Eoa) as (Sa & _ & _).
      set (ra := rg_ (St p c T (eslot a))) in *. set (ua := used_ (St p c T (eslot a))) in *.
      assert (Na : ~ In n ua).
      { intros I. apply (Nu n Pn). unfold u0, ua in *. exact (used_mono p c T (eslot a) k ltac:(lia) n I). }
      assert (Take : forall s0 q, take T c s0 ua = Some q -> samesig (psig x) s0 = true -> n <= q -> In q (parts_of a) -> False).
      { intros s0 q Tk Sg Lq Pq. pose proof (take_first T c s0 ua q n x Tk Hx Cx Sg Na).
        assert (q = n) by lia. subst q. apply Ne. exact (one c a e n IaT Ie Pq Pn). }
      assert (Cn : forall o, isSome (cut n o) = false -> forall q, o = Some q -> n <= q).
      { intros o H q ->. unfold cut in H. destruct (Nat.ltb_spec q n); [discriminate|lia]. }
      unfold lacks, trunc, psig, lacks_kcv, sameops in L. cbn [fst snd ei elp esp evs esym eok] in L. rewrite (sh_i _ _ _ _ _ Sa) in L.
      unfold complete in Cma. rewrite (sh_i _ _ _ _ _ Sa) in Cma.
      destruct (ins p c (eslot a) ra) as [md xs cnd|md xs cnd w|md xs cnd en nw|f|] eqn:Ia_;
        destruct (pkd x) as [ys|ys vs|ys wl|ys vs l ok|h] eqn:K; try discriminate L.
      + apply andb_prop in L. destruct L as [L Lo]. apply andb_true_iff in L. destruct L as [L1 L2]. apply negb_true_iff in L1.
        destruct (elp a) as [q|] eqn:El; [|discriminate].
        destruct (sh_ld _ _ _ _ _ Sa md xs cnd Ia_) as (Tk & _ & _). rewrite El in Tk. symmetry in Tk.
        refine (Take _ q Tk _ (Cn _ L1 q eq_refl) (lp_in _ _ El)).
        apply samesig_part; rewrite K; [cbn [same_kcv]; rewrite lst_eqb_sym; exact L2|exact Lo].
      + apply andb_prop in L. destruct L as [L Lo]. repeat (apply andb_true_iff in L; destruct L as [L ?]). apply negb_true_iff in L.
        destruct (esp a) as [q|] eqn:El; [|discriminate].
        destruct (sh_st _ _ _ _ _ Sa md xs cnd w Ia_) as (_ & _ & Tk). rewrite El in Tk. symmetry in Tk.
        refine (Take _ q Tk _ (Cn _ L q eq_refl) (sp_in _ _ El)).
        apply samesig_part; rewrite K; [|exact Lo]. cbn [same_kcv]. apply andb_true_iff. split; rewrite lst_eqb_sym; assumption.
      + apply andb_prop in L. destruct L as [L Lo]. apply andb_prop in Lo. destruct Lo as [Lo _].
        apply andb_true_iff in L. destruct L as [L1 L2]. apply negb_true_iff in L1.
        destruct (elp a) as [q|] eqn:El; [|discriminate].
        destruct (sh_cas _ _ _ _ _ Sa md xs cnd en nw Ia_) as (Tk & _). rewrite El in Tk. symmetry in Tk.
        refine (Take _ q Tk _ (Cn _ L1 q eq_refl) (lp_in _ _ El)).
        apply samesig_part; rewrite K; [cbn [same_kcv]; rewrite lst_eqb_sym; exact L2|exact Lo].
      + repeat (apply andb_true_iff in L; destruct L as [L ?]).
        destruct (cut n (elp a)) as [q|] eqn:Ec; [|discriminate]. apply Nat.eqb_eq in L. subst q.
        unfold cut in Ec. destruct (elp a) as [q|] eqn:El; [|discriminate]. destruct (q <? n); [|discriminate].
        injection Ec as ->.
        (* e's load part is l too *)
        assert (Ee : elp e = Some l).
        { assert (Ks : is_cas (ei e) = true /\ esp e = Some n).
          { unfold parts_of in Pn. apply in_app_iff in Pn. destruct Pn as [P9|P9].
            - destruct (esp e) as [s9|] eqn:Es9; [|destruct P9]. destruct P9 as [<-|[]]. split; [|reflexivity].
              destruct (Hs _ eq_refl) as (q9 & Hq9 & _ & Wc). rewrite Hx in Hq9. injection Hq9 as <-.
              destruct (ev_pushed p c T N e Ie) as (_ & _ & _ & Ei9). destruct (isacc (ei e)) eqn:Ac.
              + specialize (Wc eq_refl). destruct (step_shape c k e Ek) as (S9 & _ & _). rewrite K in Wc. cbn [wcells] in Wc.
                rewrite (sh_i _ _ _ _ _ S_) in Ac |- *. destruct (ins p c k r0) as [m9 x9 c9|m9 x9 c9 v9|m9 x9 c9 e9 n9|f9|] eqn:I9; try discriminate Ac; try reflexivity.
                * destruct (sh_ld _ _ _ _ _ S_ _ _ _ I9) as (_ & H9 & _). congruence.
                * destruct (sh_st _ _ _ _ _ S_ _ _ _ _ I9) as (_ & _ & H9). rewrite Es9 in H9. symmetry in H9.
                  destruct (take_spec _ _ _ _ _ H9) as (q8 & Hq8 & _ & Sg & _). rewrite Hx in Hq8. injection Hq8 as <-.
                  apply samesig_kcv in Sg. cbn [fst] in Sg. rewrite K in Sg. discriminate.
              + exfalso. rewrite (sh_i _ _ _ _ _ S_) in Ac.
                destruct (ins p c k r0) as [m9 x9 c9|m9 x9 c9 v9|m9 x9 c9 e9 n9|f9|] eqn:I9; try discriminate Ac.
                * destruct (sh_fn _ _ _ _ _ S_ _ I9) as (_ & H9). rewrite Es9 in H9. symmetry in H9.
                  destruct (take_spec _ _ _ _ _ H9) as (q8 & Hq8 & _ & Sg & _). rewrite Hx in Hq8. injection Hq8 as <-.
                  apply samesig_kcv in Sg. cbn [fst] in Sg. rewrite K in Sg. discriminate.
                * assert (ei e = INop) by (rewrite (sh_i _ _ _ _ _ S_); exact I9).
                  destruct (ev_pushed p c T N e Ie) as (_ & P8 & _). unfold pushes in P8. rewrite Es in P8. fold r0 in P8.
                  rewrite I9 in P8. cbn in P8. discriminate.
            - destruct (elp e) as [l9|] eqn:El9; [|destruct P9]. destruct P9 as [<-|[]]. exfalso.
              pose proof (lp_kind c k e l9 x Lk_ Ie Es Ek El9 Hx) as Kk. rewrite K in Kk. destruct Kk. }
          destruct Ks as [Ks Es9]. rewrite (sh_i _ _ _ _ _ S_) in Ks.
          destruct (ins p c k r0) as [m9 x9 c9|m9 x9 c9 v9|m9 x9 c9 e9 n9|f9|] eqn:I9; try discriminate Ks.
          destruct (sh_cas _ _ _ _ _ S_ _ _ _ _ _ I9) as (Tk9 & _ & _ & H9).
          destruct (elp e) as [l9|] eqn:El9.
          - destruct (H9 l9 eq_refl) as (_ & Sp9 & _). rewrite Es9 in Sp9.
            destruct (storeof l9 0 T) as [[s9 o9]|] eqn:So9; [|discriminate]. injection Sp9 as <-.
            destruct (storeof_spec _ _ _ _ _ So9) as (a9 & y9 & v9_ & Ha9 & _ & Ka9). rewrite Nat.sub_0_r, Hx in Ha9.
            injection Ha9 as <-. rewrite K in Ka9. injection Ka9 as _ _ <- _. reflexivity.
          - exfalso. destruct (final_ev p N T Fin c e Ie) as [Cme _]. unfold complete in Cme.
            rewrite (sh_i _ _ _ _ _ S_), I9, El9 in Cme. discriminate. }
        apply Ne. exact (one c a e l IaT Ie (lp_in _ _ El) (lp_in _ _ Ee)).
      + apply andb_prop in L. destruct L as [L _]. apply andb_true_iff in L. destruct L as [L1 L2]. apply negb_true_iff in L1.
        destruct (esp a) as [q|] eqn:El; [|discriminate].
        destruct (sh_fn _ _ _ _ _ Sa f Ia_) as (_ & Tk). rewrite El in Tk. symmetry in Tk.
        refine (Take _ q Tk _ (Cn _ L1 q eq_refl) (sp_in _ _ El)).
        apply samesig_part; rewrite K; [|reflexivity]. cbn [same_kcv]. apply fk_eqb_eq in L2. subst h. apply fk_eqb_eq. reflexivity. }
    rewrite cond4_skip in C4.
    2:{ intros y Iy. apply in_rev in Iy. apply in_map_iff in Iy. destruct Iy as (a & <- & Ia). exact (Before a Ia). }
    rewrite rev_involutive, app_nil_r in C4.
    (* the evaluation at slot k, as the valuation performs it *)
    assert (Fields : ei ev_ = ei e /\
              (lacks (psig x) ev_ = true /\ vals_at e x \/
               lacks (psig x) ev_ = false /\ exists xs vs l ok, pkd x = KCs xs vs l ok /\
                  In l (used_ (wrun p c t cnt rel false (nuT c) (S k))))).
    { rewrite wrun_S_nu. fold v. unfold vstep, outs, used_ in Eov |- *.
      destruct v as [[r1 u1] o1]. unfold outs, used_, rg_ in Ao, Au, Ar, Ivi, Ivv. cbn [fst snd] in Ao, Au, Ar, Ivi, Ivv.
      fold u0 in Au.
      assert (X1 : executes (ins p c k r1) r1 = true).
      { rewrite Ivi. unfold executes, icond. rewrite Ivv. exact Xk. }
      rewrite Ivi in X1, Eov |- *. rewrite X1 in Eov |- *. cbn [negb] in Eov |- *. rewrite (sh_i _ _ _ _ _ S_). subst u1.
      destruct (ins p c k r0) as [md xs cnd|md xs cnd w|md xs cnd en nw|f|] eqn:I; cbn [snd] in Eov |- *;
        [| | | |apply (f_equal (@length _)) in Eov; cbn in Eov; lia];
        injection Eov as Eov; rewrite <- Eov; (split; [reflexivity|]); unfold lacks, vals_at, psig; cbn [fst snd]; unfold lacks_kcv, sameops; cbn [ei elp esp evs esym eexp eok icells];
        rewrite ?I; subst t.
      - destruct (sh_ld _ _ _ _ _ S_ md xs cnd I) as (Elp & Esp & _).
        assert (En : elp e = Some n).
        { unfold parts_of in Pn. rewrite Esp in Pn. destruct (elp e) as [q|]; [|destruct Pn]. destruct Pn as [<-|[]]. reflexivity. }
        rewrite En in Elp. symmetry in Elp. destruct (take_spec _ _ _ _ _ Elp) as (q9 & Hq9 & _ & Sg & _).
        rewrite Hx in Hq9. injection Hq9 as <-. pose proof (proj2 (andb_prop _ _ Sg)) as Ty. cbn [fst snd psig opT oty] in Ty.
        apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg Ty; destruct (pkd x) as [ys| | | |] eqn:K; intros Sg Ty; cbn in Sg; try discriminate.
        left. split; [|exact Logic.I]. apply andb_true_iff. split; [|exact Ty]. change (snd (fst (St p c T k))) with u0. change (snd (fst (St p c T k))) with u0. rewrite take_cut, Elp. unfold cut. rewrite Nat.ltb_irrefl. cbn [isSome negb andb].
        rewrite lst_eqb_sym. exact Sg.
      - destruct (sh_st _ _ _ _ _ S_ md xs cnd w I) as (Elp & Evs & Esp).
        assert (En : esp e = Some n).
        { unfold parts_of in Pn. rewrite Elp in Pn. rewrite app_nil_r in Pn. destruct (esp e) as [q|]; [|destruct Pn]. destruct Pn as [<-|[]]. reflexivity. }
        assert (Ew : w r1 = w r0). { cbn [ieval] in Ivv. injection Ivv as _ Ew. exact Ew. }
        rewrite En in Esp. symmetry in Esp. destruct (take_spec _ _ _ _ _ Esp) as (q9 & Hq9 & _ & Sg & _).
        rewrite Hx in Hq9. injection Hq9 as <-. pose proof (proj2 (andb_prop _ _ Sg)) as Ty. cbn [fst snd psig opT oty] in Ty.
        apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg Ty; destruct (pkd x) as [|ys vs| | |] eqn:K; intros Sg Ty; cbn in Sg; try discriminate.
        left. split; [|exact Logic.I]. apply andb_true_iff. split; [|exact Ty]. change (snd (fst (St p c T k))) with u0. rewrite Ew, <- Evs, take_cut, Esp. unfold cut. rewrite Nat.ltb_irrefl. cbn [isSome negb andb].
        apply andb_true_iff in Sg. destruct Sg as [S1 S2]. rewrite (lst_eqb_sym (dd xs)), S1, (lst_eqb_sym (evs e)), S2. reflexivity.
      - destruct (sh_cas _ _ _ _ _ S_ md xs cnd en nw I) as (Elp & Eex & Evs & H9).
        assert (Een : en r1 = en r0 /\ nw r1 = nw r0). { cbn [ieval] in Ivv. injection Ivv as _ E81 E82. auto. }
        (* a success is a permitted one *)
        assert (Pm : negb (eok e) || fits_exp (projs (length (dd xs)) (en r1)) (esym e) = true).
        { destruct (eok e) eqn:Ok9; [|reflexivity]. cbn [negb orb]. rewrite (proj1 Een), <- Eex.
          destruct (final_ev p N T Fin c e Ie) as [_ Cs9].
          apply Cs9; [rewrite (sh_i _ _ _ _ _ S_), I; reflexivity|exact Ok9]. }
        unfold parts_of in Pn. apply in_app_iff in Pn. destruct Pn as [Pn|Pn].
        + (* the store part *)
          destruct (esp e) as [q|] eqn:Ese; [|destruct Pn]. destruct Pn as [<-|[]]. rename q into n.
          destruct (elp e) as [l|] eqn:Ele.
          2:{ exfalso. destruct (final_ev p N T Fin c e Ie) as [Cme _]. unfold complete in Cme.
              rewrite (sh_i _ _ _ _ _ S_), I, Ele in Cme. discriminate. }
          destruct (H9 l eq_refl) as (Sy & Sp & Okk).
          destruct (storeof l 0 T) as [[s9 o9]|] eqn:So; [|discriminate]. assert (s9 = n) by congruence. subst s9.
          destruct (storeof_spec _ _ _ _ _ So) as (a9 & ys & vs & Ha9 & _ & Ka9). rewrite Nat.sub_0_r, Hx in Ha9.
          injection Ha9 as <-. rewrite <- Okk in Ka9.
          assert (Kn : nth_error (firstn n T ++ [x]) n = Some x).
          { rewrite nth_error_app2 by lia. replace (n - length (firstn n T)) with 0 by lia. reflexivity. }
          destruct (run_linked p N _ Rtx n x ys vs l (eok e) Kn Ka9) as (q8 & w9 & Hq8 & _ & K8).
          assert (Ll : l < n).
          { assert (B : l < length (firstn n T ++ [x])) by (apply nth_error_Some; congruence).
            rewrite length_app, Ln in B. cbn in B. destruct (Nat.eq_dec l n) as [->|]; [|lia].
            rewrite Kn in Hq8. injection Hq8 as <-. rewrite Ka9 in K8. discriminate. }
          assert (Elp' : take T c (KCl (dd xs) true, opT md) u0 = Some l) by (symmetry; exact Elp).
          assert (Ys : ys = dd xs).
          { destruct (take_spec _ _ _ _ _ Elp') as (ql & Hql & _ & Sg & _).
            rewrite nth_error_app1 in Hq8 by lia. rewrite nth_error_firstn in Hq8.
            destruct (Nat.ltb_spec l n); [|lia]. rewrite Hql in Hq8. injection Hq8 as ->. apply samesig_kcv in Sg. cbn [fst] in Sg. rewrite K8 in Sg.
            cbn in Sg. apply lst_eqb_eq in Sg. exact Sg. }
          assert (Rr : relfind rel (RT l) = Some (eok e)).
          { assert (Is : In (RT l, eok e) rel).
            { unfold rel, ownsh. rewrite Ka9. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
            destruct (relfind rel (RT l)) as [b9|] eqn:F9.
            - f_equal. symmetry. apply (rel_outcome c rel cnt (RT l) b9 e FT F9 Ie).
              unfold keyed. rewrite (sh_i _ _ _ _ _ S_), I, Ele, Nat.eqb_refl. reflexivity.
            - exfalso. unfold relfind in F9. destruct (find (fun p9 => rkey_eqb (fst p9) (RT l)) rel) as [[k9 b9]|] eqn:G9; [discriminate|].
              pose proof (find_none _ _ G9 _ Is) as Q. cbn [fst rkey_eqb] in Q. rewrite Nat.eqb_refl in Q. discriminate Q. }
          assert (Sym : map (osym (firstn n T) (partobs (firstn n T) l)) (dd xs) = esym e).
          { rewrite Sy. apply map_ext. intros y.
            transitivity (osym (firstn n T ++ x :: skipn (S n) T) (partobs (firstn n T ++ x :: skipn (S n) T) l) y).
            - symmetry. apply osym_app; [exact Obt|lia].
            - change (skipn (S n) T) with rest. rewrite <- E2. reflexivity. }
          change (snd (fst (St p c T k))) with u0. rewrite take_cut, Elp'. unfold cut. destruct (Nat.ltb_spec l n) as [_|]; [|lia].
          rewrite storeof_cut. cbn [Nat.add]. rewrite So, Nat.ltb_irrefl. cbn [isSome negb andb].
          rewrite Rr, (proj2 Een), <- Evs, Sym, Ka9, Ys, Nat.eqb_refl, Bool.eqb_reflx.
          rewrite (proj2 (lst_eqb_eq (dd xs) (dd xs)) eq_refl). cbn [andb].
          cbn [eexp]. rewrite ?Pm. cbn [andb].
          (* where x is not alike in its other operands, the valuation's evaluation does not take it *)
          rewrite (proj1 Een), ?andb_true_r.
          destruct (lst_eqb vs (if eok e then evs e else esym e) &&
                    ((oty (pop x) =? md) && (if eok e then lst_eqb (oex (pop x)) (projs (length (dd xs)) (en r0)) else true))) eqn:Vs.
          * left. split; [reflexivity|]. apply andb_prop in Vs. destruct Vs as [Vs _]. apply lst_eqb_eq in Vs. auto.
          * right. split; [reflexivity|]. exists (dd xs), vs, l, (eok e). split; [reflexivity|]. left. reflexivity.
        + (* the load part *)
          destruct (elp e) as [q|] eqn:Ele; [|destruct Pn]. destruct Pn as [<-|[]].
          symmetry in Elp. destruct (take_spec _ _ _ _ _ Elp) as (q9 & Hq9 & _ & Sg & _).
          rewrite Hx in Hq9. injection Hq9 as <-. pose proof (proj2 (andb_prop _ _ Sg)) as Ty. cbn [fst snd psig opT oty] in Ty.
          apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg Ty; destruct (pkd x) as [| |ys wl| |] eqn:K; intros Sg Ty; cbn in Sg; try discriminate.
          left. split; [|exact Logic.I]. apply andb_true_iff. split; [|rewrite Ty; reflexivity]. change (snd (fst (St p c T k))) with u0. rewrite take_cut, Elp. unfold cut. rewrite Nat.ltb_irrefl. cbn [isSome negb andb].
          rewrite lst_eqb_sym. exact Sg.
      - destruct (sh_fn _ _ _ _ _ S_ f I) as (Elp & Esp).
        assert (En : esp e = Some n).
        { unfold parts_of in Pn. rewrite Elp in Pn. rewrite app_nil_r in Pn. destruct (esp e) as [q|]; [|destruct Pn]. destruct Pn as [<-|[]]. reflexivity. }
        rewrite En in Esp. symmetry in Esp. destruct (take_spec _ _ _ _ _ Esp) as (q9 & Hq9 & _ & Sg & _).
        rewrite Hx in Hq9. injection Hq9 as <-. apply samesig_kcv in Sg; cbn [fst] in Sg; revert Sg; destruct (pkd x) as [| | | |h] eqn:K; intros Sg; cbn in Sg; try discriminate.
        left. split; [|exact Logic.I]. apply andb_true_iff. split; [|reflexivity]. change (snd (fst (St p c T k))) with u0; rewrite take_cut, Esp. unfold cut. rewrite Nat.ltb_irrefl. cbn [isSome negb andb].
        apply fk_eqb_eq in Sg. subst h. apply fk_eqb_eq. reflexivity. }
    destruct Fields as (Eie & [[Lv Va]|[Lv (xs & vs & l & ok & K & Il)]]).
    + split; [|exact Va]. intros a Ia Ta. cbn [cond4] in C4. rewrite Lv in C4. rewrite forallb_forall in C4.
      specialize (C4 (trunc n a) (in_map _ _ _ Ia)). cbn [trunc ei] in C4. rewrite Eie, Ta in C4. exact C4.
    + exfalso. cbn [cond4] in C4. rewrite Lv in C4. apply cond4_found in C4.
      destruct C4 as (pre & e9 & post & Er & L9 & _).
      assert (I9 : In e9 lv). { apply in_rev. rewrite Er. apply in_or_app. right. left. reflexivity. }
      apply lacks_kcv_of in L9. cbn [fst psig] in L9. rewrite K in L9. unfold lacks_kcv in L9. destruct (ei e9) eqn:E9; try discriminate.
      repeat (apply andb_true_iff in L9; destruct L9 as [L9 ?]).
      destruct (elp e9) as [l9|] eqn:El9; [|discriminate]. apply Nat.eqb_eq in L9. subst l9.
      exact (Later e9 I9 ltac:(rewrite E9; reflexivity) l El9 Il).
Qed.

(* ---------- the three together, slot by slot ---------- *)
Lemma slot_step_at : forall c k, k < N ->
  (forall n cnt rel, n <= length T -> from_T c rel cnt -> agree n c cnt rel k) -> tied_at c k /\ stored_at c k.
Proof.
  intros c k Lk_ Agr.
  assert (Ex : forall e n, In e (fin c) -> In n (parts_of e) -> exists x, nth_error T n = Some x).
  { intros e n Ie Pn. destruct (evk c e Ie) as (Hl & Hs & _). unfold parts_of in Pn. apply in_app_iff in Pn.
    destruct Pn as [Pn|Pn].
    - destruct (esp e) as [s|]; [|destruct Pn]. destruct Pn as [<-|[]]. destruct (Hs _ eq_refl) as (q & Hq & _). eauto.
    - destruct (elp e) as [l|]; [|destruct Pn]. destruct Pn as [<-|[]]. destruct (Hl _ eq_refl) as (q & Hq & _). eauto. }
  split.
  - intros e n a Ie Es Pn Ia Ta. destruct (Ex e n Ie Pn) as (x & Hx).
    exact (proj1 (slot_step c k e n x Lk_ Ie Es Pn Hx Agr) a Ia Ta).
  - intros e s Ie Es Ic Esp.
    assert (Pn : In s (parts_of e)) by (apply sp_in; exact Esp).
    destruct (Ex e s Ie Pn) as (x & Hx).
    pose proof (proj2 (slot_step c k e s x Lk_ Ie Es Pn Hx Agr)) as V.
    pose proof (ev_pushed p c T N e Ie) as (_ & _ & Eo & _). rewrite Es in Eo.
    destruct (step_shape c k e Eo) as (S_ & _ & _).
    rewrite (sh_i _ _ _ _ _ S_) in Ic.
    destruct (ins p c k (rg_ (St p c T k))) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I; try discriminate Ic.
    destruct (sh_cas _ _ _ _ _ S_ _ _ _ _ _ I) as (_ & _ & _ & H).
    destruct (elp e) as [l|] eqn:El.
    2:{ exfalso. destruct (final_ev p N T Fin c e Ie) as [Cm _]. unfold complete in Cm.
        rewrite (sh_i _ _ _ _ _ S_), I, El in Cm. discriminate. }
    destruct (H l eq_refl) as (_ & Sp & Ok). rewrite Esp in Sp.
    destruct (storeof l 0 T) as [[s9 o]|] eqn:So; [|discriminate]. assert (s9 = s) by congruence. subst s9.
    destruct (storeof_spec _ _ _ _ _ So) as (a9 & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r, Hx in Ha.
    injection Ha as <-. unfold vals_at in V. rewrite Ka in V. destruct V as [V1 V2].
    exists x, l. split; [exact Hx|]. split; [|reflexivity].
    rewrite Ka, V2, V1. rewrite (sh_i _ _ _ _ _ S_), I. cbn [icells]. f_equal.
    (* the cells are those of the load part *)
    destruct (firstn_snoc T s x Hx) as (_ & E2 & Ln).
    assert (Rtx : run p N (firstn s T ++ [x])).
    { apply (run_prefix p N _ (skipn (S s) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
    assert (Kn : nth_error (firstn s T ++ [x]) s = Some x).
    { rewrite nth_error_app2 by lia. replace (s - length (firstn s T)) with 0 by lia. reflexivity. }
    destruct (run_linked p N _ Rtx s x ys vs l o Kn Ka) as (q8 & w9 & Hq8 & _ & K8).
    assert (Ll : l < s).
    { assert (B : l < length (firstn s T ++ [x])) by (apply nth_error_Some; congruence).
      rewrite length_app, Ln in B. cbn in B. destruct (Nat.eq_dec l s) as [->|]; [|lia].
      rewrite Kn in Hq8. injection Hq8 as <-. rewrite Ka in K8. discriminate. }
    destruct (sh_cas _ _ _ _ _ S_ _ _ _ _ _ I) as (Elp & _). rewrite El in Elp. symmetry in Elp.
    destruct (take_spec _ _ _ _ _ Elp) as (ql & Hql & _ & Sg & _).
    rewrite nth_error_app1 in Hq8 by lia. rewrite nth_error_firstn in Hq8. destruct (Nat.ltb_spec l s); [|lia].
    rewrite Hql in Hq8. injection Hq8 as ->. apply samesig_kcv in Sg. cbn [fst] in Sg. rewrite K8 in Sg. cbn in Sg. apply lst_eqb_eq in Sg. exact Sg.
Qed.

Theorem persist : forall c k, k <= N ->
  (forall j, j < k -> tied_at c j /\ stored_at c j) /\
  (forall n cnt rel, n <= length T -> from_T c rel cnt -> agree n c cnt rel k).
Proof.
  intros c k. induction k as [|k IH]; intros L.
  - split; [intros j H; lia|]. intros n cnt rel _ _. repeat split.
  - destruct (IH ltac:(lia)) as (A & B).
    destruct (slot_step_at c k ltac:(lia) B) as [Ti Sto]. split.
    + intros j H. destruct (Nat.eq_dec j k) as [->|]; [auto|]. apply A. lia.
    + intros n cnt rel Ln FT. apply agree_step; [exact Ln|lia|exact FT|apply B; auto|intros j H; apply A; exact H|exact Ti].
Qed.

(* everything tied to an evaluation and before it has happened when any part of it does *)
Theorem tied_order : forall c e a n, In e (fin c) -> In a (fin c) -> eslot a < eslot e ->
  tiedb (ei a) (ei e) = true -> In n (parts_of e) -> happened (trunc n a) = true.
Proof.
  intros c e a n Ie Ia L Ti Pn. destruct (ev_ins p N T W c e Ie) as (_ & _ & Lk_).
  destruct (persist c (S (eslot e)) Lk_) as (A & _). destruct (A (eslot e) ltac:(lia)) as [Tie _].
  apply (Tie e n a Ie eq_refl Pn); [|exact Ti].
  destruct (ev_pushed p c T N a Ia) as (_ & _ & Eo & _).
  apply (outs_mono p c T (S (eslot a)) (eslot e)); [lia|]. rewrite Eo. left. reflexivity.
Qed.
(* the store part of a joint access stores what the execution says *)
Theorem stored : forall c e s, In e (fin c) -> is_cas (ei e) = true -> esp e = Some s ->
  exists qs l, nth_error T s = Some qs /\
    pkd qs = KCs (icells (ei e)) (if eok e then evs e else esym e) l (eok e) /\ elp e = Some l.
Proof.
  intros c e s Ie Ic Es. destruct (ev_ins p N T W c e Ie) as (_ & _ & Lk_).
  destruct (persist c (S (eslot e)) Lk_) as (A & _). destruct (A (eslot e) ltac:(lia)) as [_ Sto].
  exact (Sto e s Ie eq_refl Ic Es).
Qed.
End Main.
End WithInit.
