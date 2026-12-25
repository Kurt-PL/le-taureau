(* Fully fenced programmes are sequentially consistent, storing back included. *)
From Stdlib Require Import Arith Lia List Bool Relations Permutation.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts.
Import ListNotations.

Lemma lst_eqb_sym : forall a b, lst_eqb a b = lst_eqb b a.
Proof.
  induction a as [|x a IH]; intros [|y b]; try reflexivity. cbn. rewrite Nat.eqb_sym, IH. reflexivity.
Qed.

(* a fence with one property: the only parts that may happen out of programme order here *)
Definition atom (k : pk) : bool := match k with KF FFull | KF (FNone _) => false | KF _ => true | _ => false end.

Lemma takepart_app : forall c s used l m n i, takepart m c s used n l = Some i ->
  forall y, takepart m c s used n (l ++ y) = Some i.
Proof.
  intros c s used l m. induction l as [|a l IH]; intros n i H y; [discriminate|]. cbn [takepart app] in *.
  destruct (_ && _); auto.
Qed.
Lemma takepart_cons_none : forall c s used m l n, takepart m c s used n l = None ->
  forall x, takepart m c s used n (l ++ [x]) =
    if Nat.eqb (pctx x) c && samesig (psig x) s && negb (memn (n + length l) used) then Some (n + length l) else None.
Proof.
  intros c s used m. induction l as [|a l IH]; intros n H x.
  - cbn. rewrite Nat.add_0_r. reflexivity.
  - cbn [takepart app length] in *. destruct (_ && _) eqn:E; [discriminate|].
    rewrite (IH (S n) H x). rewrite <- plus_n_Sm. reflexivity.
Qed.
Lemma takepart_indep : forall c s used m m' l n, takepart m c s used n l = takepart m' c s used n l.
Proof. intros c s used m m' l. induction l as [|a l IH]; intros n; [reflexivity|]. cbn. destruct (_ && _); auto. Qed.
Lemma take_app : forall t y c s used i, take t c s used = Some i -> take (t ++ y) c s used = Some i.
Proof. intros. unfold take in *. rewrite (takepart_indep c s used (t ++ y) t). apply takepart_app. exact H. Qed.
Lemma take_new : forall t x c s used, take t c s used = None ->
  take (t ++ [x]) c s used =
    if Nat.eqb (pctx x) c && samesig (psig x) s && negb (memn (length t) used) then Some (length t) else None.
Proof.
  intros. unfold take in *. rewrite (takepart_indep c s used (t ++ [x]) t). apply takepart_cons_none. exact H.
Qed.
Lemma take_lt : forall t c s used i, take t c s used = Some i -> i < length t.
Proof.
  intros t c s used i H. destruct (take_spec _ _ _ _ _ H) as (q & Hq & _). apply nth_error_Some. congruence.
Qed.

Lemma storeof_app : forall l q n r, storeof l n q = Some r -> forall y, storeof l n (q ++ y) = Some r.
Proof.
  intros l q. induction q as [|a q IH]; intros n r H y; [discriminate|]. cbn [storeof app] in *.
  destruct (pkd a); auto. destruct (Nat.eqb l l0); auto.
Qed.
Lemma storeof_new : forall l q n, storeof l n q = None ->
  forall x, storeof l n (q ++ [x]) =
    match pkd x with KCs _ _ l' ok => if Nat.eqb l l' then Some (n + length q, ok) else None | _ => None end.
Proof.
  intros l q. induction q as [|a q IH]; intros n H x.
  - cbn. rewrite Nat.add_0_r. destruct (pkd x); reflexivity.
  - cbn [storeof app length] in *. rewrite <- plus_n_Sm.
    destruct (pkd a) as [| | |xs vs l0 ok|]; try (rewrite (IH (S n) H x); reflexivity).
    destruct (Nat.eqb l l0); [discriminate|]. rewrite (IH (S n) H x). reflexivity.
Qed.

Section WithInit.
Context {Ini : Init}.

Section Walk.
Variables (p : prog) (c N : nat).
Hypothesis W : wf p.

Definition St (t : trace) (k : nat) : wstate := wrun p c t [] [] true nuact k.
Definition rg_ (w : wstate) : regs := fst (fst w).
Definition used_ (w : wstate) : list nat := snd (fst w).
Definition outs (w : wstate) : list ev := snd w.
Definition stp t act cnt rel (w : wstate) k : wstate := vstep p c t cnt rel act nuact w k.
Lemma St_S : forall t k, St t (S k) = stp t true [] [] (St t k) k.
Proof. intros. unfold St, wrun. rewrite seq_S, fold_left_app. reflexivity. Qed.
Lemma wrun_S : forall t cnt rel act k,
  wrun p c t cnt rel act nuact (S k) = stp t act cnt rel (wrun p c t cnt rel act nuact k) k.
Proof. intros. unfold wrun. rewrite seq_S, fold_left_app. reflexivity. Qed.

Definition pushes (w : wstate) (k : nat) : bool :=
  executes (ins p c k (rg_ w)) (rg_ w) && match ins p c k (rg_ w) with INop => false | _ => true end.

(* one slot either adds an evaluation of that slot or leaves the list *)
Lemma stp_shape : forall t act cnt rel w k,
  if pushes w k
  then exists e, outs (stp t act cnt rel w k) = e :: outs w /\ eslot e = k /\ ei e = ins p c k (rg_ w)
  else stp t act cnt rel w k = w.
Proof.
  intros t act cnt rel [[r used] out] k. unfold pushes, stp, vstep, rg_, outs. cbn [fst snd].
  destruct (executes (ins p c k r) r) eqn:X; cbn [negb andb]; [|reflexivity].
  destruct (ins p c k r); cbn [snd]; try reflexivity; eexists; repeat split.
Qed.
Lemma outs_slot : forall t k e, In e (outs (St t k)) -> eslot e < k.
Proof.
  intros t k. induction k as [|k IH]; intros e I; [destruct I|]. rewrite St_S in I.
  pose proof (stp_shape t true [] [] (St t k) k) as H. destruct (pushes (St t k) k).
  - destruct H as (e' & E & Es & _). rewrite E in I. destruct I as [<-|I]; [lia|]. specialize (IH e I). lia.
  - rewrite H in I. specialize (IH e I). lia.
Qed.
Lemma outs_mono : forall t k m, k <= m -> incl (outs (St t k)) (outs (St t m)).
Proof.
  intros t k m L. induction L as [|m L IH]; [apply incl_refl|]. intros e I. rewrite St_S.
  pose proof (stp_shape t true [] [] (St t m) m) as H. destruct (pushes (St t m) m).
  - destruct H as (e' & E & _). rewrite E. right. auto.
  - rewrite H. auto.
Qed.
Lemma outs_below : forall t m e k, In e (outs (St t m)) -> eslot e < k -> k <= m -> In e (outs (St t k)).
Proof.
  intros t m. induction m as [|m IH]; intros e k I Ls L; [destruct I|].
  destruct (Nat.eq_dec k (S m)) as [->|Ne]; [exact I|]. apply IH; auto; [|lia]. rewrite St_S in I.
  pose proof (stp_shape t true [] [] (St t m) m) as H. destruct (pushes (St t m) m).
  - destruct H as (e' & E & Es & _). rewrite E in I. destruct I as [<-|I]; auto. lia.
  - rewrite H in I. exact I.
Qed.

(* registers *)
Lemma stp_rg_other : forall t act cnt rel w k j, j <> k -> rg_ (stp t act cnt rel w k) j = rg_ w j.
Proof.
  intros t act cnt rel [[r used] out] k j Ne. unfold stp, vstep, rg_. cbn [fst].
  destruct (negb _); [reflexivity|]. destruct (ins p c k r); cbn [fst]; try reflexivity;
    unfold upd; destruct (Nat.eqb_spec j k); congruence.
Qed.
Lemma rg_stable : forall t j m, j < m -> rg_ (St t m) j = rg_ (St t (S j)) j.
Proof.
  intros t j m L. induction L as [|m L IH]; [reflexivity|]. rewrite St_S, stp_rg_other by lia. exact IH.
Qed.
Lemma rg_above : forall t k j, k <= j -> rg_ (St t k) j = 0.
Proof.
  intros t k. induction k as [|k IH]; intros j L; [reflexivity|]. rewrite St_S, stp_rg_other by lia. apply IH. lia.
Qed.
(* the instruction of a slot is the same under the registers so far and under all of them *)
Lemma ins_final : forall t k m, k <= m ->
  ins p c k (rg_ (St t m)) = ins p c k (rg_ (St t k)) /\
  ieval (ins p c k (rg_ (St t k))) (rg_ (St t m)) = ieval (ins p c k (rg_ (St t k))) (rg_ (St t k)).
Proof.
  intros t k m L. assert (E : forall j, j < k -> rg_ (St t k) j = rg_ (St t m) j).
  { intros j Lj. rewrite (rg_stable t j m), (rg_stable t j k) by lia. reflexivity. }
  destruct (W c k _ _ E) as [E1 E2]. split; symmetry; assumption.
Qed.

(* ---------- the parts taken ---------- *)
(* which parts a slot takes does not depend on the valuation *)
Lemma used_indep : forall t act act' cnt cnt' rel rel' w k,
  used_ (stp t act cnt rel w k) = used_ (stp t act' cnt' rel' w k).
Proof.
  intros t act act' cnt cnt' rel rel' [[r used] out] k. unfold stp, vstep, used_.
  destruct (negb _); [reflexivity|]. destruct (ins p c k r); cbn [fst snd]; reflexivity.
Qed.
Lemma used_grow : forall t act cnt rel w k, incl (used_ w) (used_ (stp t act cnt rel w k)).
Proof.
  intros t act cnt rel [[r used] out] k i I. unfold stp, vstep, used_ in *. cbn [fst snd] in *.
  destruct (negb _); [exact I|]. destruct (ins p c k r) as [m xs cnd|m xs cnd v|m xs cnd e n|f|]; cbn [fst snd]; auto.
  - destruct (take _ _ _ _); [right|]; exact I.
  - destruct (take _ _ _ _); [right|]; exact I.
  - destruct (take _ _ _ _) as [q|]; [|exact I]. destruct (storeof q 0 t) as [[s o]|]; [right; right|right]; exact I.
  - destruct (take _ _ _ _); [right|]; exact I.
Qed.
Lemma used_app : forall t y w k, incl (used_ (stp t true [] [] w k)) (used_ (stp (t ++ y) true [] [] w k)).
Proof.
  intros t y [[r used] out] k i. unfold stp, vstep, used_.
  destruct (negb _); [auto|]. destruct (ins p c k r) as [m xs cnd|m xs cnd v|m xs cnd e n|f|]; cbn [fst snd]; auto.
  - destruct (take t c _ used) eqn:T; [rewrite (take_app t y _ _ _ _ T); auto|].
    destruct (take (t ++ y) _ _ _); [right|]; auto.
  - destruct (take t c _ used) eqn:T; [rewrite (take_app t y _ _ _ _ T); auto|].
    destruct (take (t ++ y) _ _ _); [right|]; auto.
  - destruct (take t c _ used) as [q|] eqn:T.
    + rewrite (take_app t y _ _ _ _ T). destruct (storeof q 0 t) as [[s o]|] eqn:S.
      * rewrite (storeof_app _ _ _ _ S y). auto.
      * destruct (storeof q 0 (t ++ y)) as [[s o]|]; auto. intros I. right. exact I.
    + intros I. destruct (take (t ++ y) _ _ _) as [q|]; [|exact I].
      destruct (storeof q 0 (t ++ y)) as [[s o]|]; [right; right|right]; exact I.
  - destruct (take t c _ used) eqn:T; [rewrite (take_app t y _ _ _ _ T); auto|].
    destruct (take (t ++ y) _ _ _); [right|]; auto.
Qed.
Lemma used_mono : forall t k m, k <= m -> incl (used_ (St t k)) (used_ (St t m)).
Proof.
  intros t k m L. induction L as [|m L IH]; [apply incl_refl|]. rewrite St_S.
  eapply incl_tran; [exact IH|apply used_grow].
Qed.

(* ---------- stability ---------- *)
(* what appending parts must not break: an observed write is earlier, a store part has its load
   part's mark *)
Definition ext1 (t : trace) (x : part) : Prop :=
  forall xs vs l ok, pkd x = KCs xs vs l ok -> partwill t l = true.
Definition done_upto (t : trace) (m : nat) : Prop := forall e, In e (outs (St t m)) -> complete t e = true.

Lemma wval_app : forall t y w x, w < length t -> wval (t ++ y) w x = wval t w x.
Proof. intros. unfold wval. rewrite nth_error_app1 by assumption. reflexivity. Qed.
Lemma partobs_app : forall t y q, q < length t -> partobs (t ++ y) q = partobs t q.
Proof. intros. unfold partobs. rewrite nth_error_app1 by assumption. reflexivity. Qed.
Lemma partwill_app : forall t y q, q < length t -> partwill (t ++ y) q = partwill t q.
Proof. intros. unfold partwill. rewrite nth_error_app1 by assumption. reflexivity. Qed.
Lemma osym_app : forall t y q x, obs_w t -> q < length t ->
  osym (t ++ y) (partobs (t ++ y) q) x = osym t (partobs t q) x.
Proof.
  intros t y q x Ob L. rewrite partobs_app by exact L. unfold osym.
  destruct (obsat (partobs t q) x) as [w|] eqn:O; [|reflexivity]. apply wval_app.
  unfold partobs in O. destruct (nth_error t q) as [a|] eqn:Ha; [|discriminate].
  exact (proj1 (Ob q a x w Ha O)).
Qed.
(* a slot whose evaluation is complete is walked the same with one more part *)
Lemma stp_done : forall t x w k, obs_w t -> ext1 t x ->
  (pushes w k = true -> forall e, outs (stp t true [] [] w k) = e :: outs w -> complete t e = true) ->
  stp (t ++ [x]) true [] [] w k = stp t true [] [] w k.
Proof.
  intros t x [[r used] out] k Ob Ex C. unfold pushes, stp, vstep, rg_, outs in *. cbn [fst snd] in *.
  destruct (executes (ins p c k r) r) eqn:X; cbn [negb andb] in *; [|reflexivity].
  destruct (ins p c k r) as [m xs cnd|m xs cnd v|m xs cnd e n|f|]; cbn [snd] in *; try reflexivity;
    specialize (C eq_refl _ eq_refl); unfold complete in C; cbn [ei elp esp] in C.
  - destruct (take t c (KLd (icells (ILd m xs cnd)), opT m) used) as [q|] eqn:T; [|discriminate].
    rewrite (take_app t [x] _ _ _ _ T). pose proof (take_lt _ _ _ _ _ T).
    rewrite (map_ext _ _ (fun y => osym_app t [x] q y Ob H)). reflexivity.
  - destruct (take t c (KSt _ _, opT m) used) as [q|] eqn:T; [|discriminate]. rewrite (take_app t [x] _ _ _ _ T). reflexivity.
  - destruct (take t c (KCl (icells (ICas m xs cnd e n)) true, opT m) used) as [q|] eqn:T; [|discriminate].
    rewrite (take_app t [x] _ _ _ _ T). pose proof (take_lt _ _ _ _ _ T) as Lq.
    destruct (storeof q 0 t) as [[s o]|] eqn:S.
    + rewrite (storeof_app _ _ _ _ S [x]). rewrite (map_ext _ _ (fun y => osym_app t [x] q y Ob Lq)). reflexivity.
    + rewrite (storeof_new _ _ _ S x).
      assert (Wq : partwill t q = false).
      { cbn [isSome orb] in C. apply negb_true_iff in C. exact C. }
      destruct (pkd x) as [| | |ys vs l ok|] eqn:K; try (rewrite (map_ext _ _ (fun y => osym_app t [x] q y Ob Lq)); reflexivity).
      destruct (Nat.eqb_spec q l) as [<-|Ne]; [|rewrite (map_ext _ _ (fun y => osym_app t [x] q y Ob Lq)); reflexivity].
      rewrite (Ex _ _ _ _ K) in Wq. discriminate.
  - destruct (take t c (KF f, opT ty0) used) as [q|] eqn:T; [|discriminate]. rewrite (take_app t [x] _ _ _ _ T). reflexivity.
Qed.
Lemma St_done : forall t x m, obs_w t -> ext1 t x -> done_upto t m -> St (t ++ [x]) m = St t m.
Proof.
  intros t x m Ob Ex. induction m as [|m IH]; intros D; [reflexivity|]. rewrite !St_S.
  assert (D' : done_upto t m). { intros e I. apply D. apply (outs_mono t m (S m)); auto. }
  rewrite (IH D'). apply stp_done; auto. intros P e E. apply D. rewrite St_S, E. left. reflexivity.
Qed.
End Walk.

Lemma run_inv : forall p N t x, run p N (t ++ [x]) -> run p N t /\ part_ok p N t x.
Proof.
  intros p N t x H. inversion H as [E|t' x' R P S E].
  - destruct t; discriminate.
  - apply app_inj_tail in E. destruct E as [-> ->]. auto.
Qed.
Lemma run_prefix : forall p N t l, run p N (t ++ l) -> run p N t.
Proof.
  intros p N t l. induction l as [|x l IH] using rev_ind; intros R; [rewrite app_nil_r in R; exact R|].
  rewrite app_assoc in R. apply run_inv in R. apply IH. exact (proj1 R).
Qed.

Section Main.
Variables (p : prog) (N : nat) (T : trace).
Hypotheses (W : wf p) (Bd : bounded p N) (Fz : fencedx p).
Hypotheses (R : run p N T) (Fin : finishedb p N T = true).

(* ---------- the context's walk ---------- *)
Lemma outs_ext : forall c t k m, k <= m -> exists l, outs (St p c t m) = l ++ outs (St p c t k) /\
  forall e, In e l -> k <= eslot e < m.
Proof.
  intros c t k m L. induction L as [|m L IH]; [exists []; split; [reflexivity|intros e []]|].
  destruct IH as (l & E & B). rewrite St_S. pose proof (stp_shape p c t true [] [] (St p c t m) m) as H.
  destruct (pushes p c (St p c t m) m).
  - destruct H as (e & Eo & Es & _). exists (e :: l). rewrite Eo, E. split; [reflexivity|].
    intros e' [<-|I]; [lia|]. specialize (B e' I). lia.
  - rewrite H. exists l. split; auto. intros e I. specialize (B e I). lia.
Qed.
Lemma actual_outs : forall t c, actual p t c N = rev (outs (St p c t N)).
Proof. reflexivity. Qed.

Lemma winv_St : forall c t k, linked t -> winv t c (St p c t k).
Proof.
  intros c t k Lk. induction k as [|k IH]; [cbn; repeat split; auto; constructor|].
  rewrite St_S. apply vstep_winv_act; auto.
Qed.
Lemma used_parts : forall c t k, linked t -> used_ (St p c t k) = flat_map parts_of (outs (St p c t k)).
Proof. intros c t k Lk. pose proof (winv_St c t k Lk) as H. unfold winv, used_, outs in *. destruct (St p c t k) as [[r u] o]. apply H. Qed.
Lemma parts_nodup : forall c t k, linked t -> NoDup (flat_map parts_of (outs (St p c t k))).
Proof.
  intros c t k Lk. rewrite <- used_parts by exact Lk. pose proof (winv_St c t k Lk) as H.
  unfold winv, used_ in *. destruct (St p c t k) as [[r u] o]. apply H.
Qed.
Lemma ev_St : forall c t k e, linked t -> In e (outs (St p c t k)) -> evok_ t c e.
Proof.
  intros c t k e Lk I. pose proof (winv_St c t k Lk) as H. unfold winv, outs in *.
  destruct (St p c t k) as [[r u] o]. destruct H as (_ & _ & F & _). rewrite Forall_forall in F. exact (F e I).
Qed.
Lemma used_lt : forall c t k i, linked t -> In i (used_ (St p c t k)) -> i < length t.
Proof.
  intros c t k i Lk I. rewrite used_parts in I by exact Lk. apply in_flat_map in I. destruct I as (e & Ie & Iz).
  destruct (ev_St c t k e Lk Ie) as (Hl & Hs & _). unfold parts_of in Iz. apply in_app_iff in Iz.
  destruct Iz as [Iz|Iz].
  - destruct (esp e) as [s|]; [|destruct Iz]. destruct Iz as [<-|[]]. destruct (Hs _ eq_refl) as (q & H & _).
    apply nth_error_Some. congruence.
  - destruct (elp e) as [l|]; [|destruct Iz]. destruct Iz as [<-|[]]. destruct (Hl _ eq_refl) as (q & H & _).
    apply nth_error_Some. congruence.
Qed.

(* ---------- a context's parts do not move another's walk ---------- *)
Lemma stp_other : forall c t x w k, obs_w t -> linked (t ++ [x]) -> pctx x <> c ->
  stp p c (t ++ [x]) true [] [] w k = stp p c t true [] [] w k.
Proof.
  intros c t x [[r used] out] k Ob Lk Ne. unfold stp, vstep.
  destruct (negb _); [reflexivity|].
  assert (Tk : forall s u, take (t ++ [x]) c s u = take t c s u).
  { intros s u. destruct (take t c s u) as [q|] eqn:E; [exact (take_app _ _ _ _ _ _ E)|].
    rewrite take_new by exact E. destruct (Nat.eqb_spec (pctx x) c); [contradiction|]. reflexivity. }
  assert (Os : forall s u q y, take t c s u = Some q -> osym (t ++ [x]) (partobs (t ++ [x]) q) y = osym t (partobs t q) y).
  { intros s u q y E. apply osym_app; auto. exact (take_lt _ _ _ _ _ E). }
  destruct (ins p c k r) as [m xs cnd|m xs cnd v|m xs cnd e n|f|]; try reflexivity; rewrite !Tk; try reflexivity.
  - destruct (take t c _ used) as [q|] eqn:E; [|reflexivity].
    rewrite (map_ext _ _ (fun y => Os _ _ q y E)). reflexivity.
  - destruct (take t c _ used) as [q|] eqn:E; [|reflexivity].
    assert (Sq : storeof q 0 (t ++ [x]) = storeof q 0 t).
    { destruct (storeof q 0 t) as [r0|] eqn:S; [exact (storeof_app _ _ _ _ S _)|].
      rewrite storeof_new by exact S. destruct (pkd x) as [| | |ys vs l ok|] eqn:K; try reflexivity.
      destruct (Nat.eqb_spec q l) as [<-|]; [|reflexivity]. exfalso.
      destruct (Lk (length t) x ys vs q ok) as (q' & w' & Hq & P & _);
        [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact K|].
      destruct (take_spec _ _ _ _ _ E) as (q0 & H0 & P0 & _).
      rewrite nth_error_app1 in Hq by (apply nth_error_Some; congruence). rewrite H0 in Hq. injection Hq as <-.
      congruence. }
    rewrite Sq. rewrite (map_ext _ _ (fun y => Os _ _ q y E)). reflexivity.
Qed.
Lemma St_other : forall c t x k, obs_w t -> linked (t ++ [x]) -> pctx x <> c -> St p c (t ++ [x]) k = St p c t k.
Proof.
  intros c t x k Ob Lk Ne. induction k as [|k IH]; [reflexivity|]. rewrite !St_S, IH. apply stp_other; auto.
Qed.

Lemma complete_app : forall c t x k e, linked t -> In e (outs (St p c t k)) -> complete t e = true ->
  complete (t ++ [x]) e = true.
Proof.
  intros c t x k e Lk I H. unfold complete in *. destruct (ei e); auto. destruct (elp e) as [l|] eqn:El; auto.
  destruct (ev_St c t k e Lk I) as (Hl & _). destruct (Hl l El) as (q & Hq & _).
  rewrite partwill_app by (apply nth_error_Some; congruence). exact H.
Qed.
Lemma done_app : forall c t x m, obs_w t -> linked t -> ext1 t x -> done_upto p c t m ->
  St p c (t ++ [x]) m = St p c t m /\ done_upto p c (t ++ [x]) m.
Proof.
  intros c t x m Ob Lk Ex D. pose proof (St_done p c t x m Ob Ex D) as E. split; [exact E|].
  intros e I. rewrite E in I. apply (complete_app c t x m); auto.
Qed.

(* ---------- the finished execution ---------- *)
Lemma chk_all : forall t cnt rest before e, chk t cnt before rest = true -> In e rest ->
  complete t e = true /\ (is_cas (ei e) = true -> eok e = true -> fits_exp (eexp e) (esym e) = true).
Proof.
  intros t cnt rest. induction rest as [|a rest IH]; intros before_ e H I; [destruct I|]. cbn [chk] in H.
  repeat (apply andb_true_iff in H; destruct H as [H ?]). destruct I as [<-|I].
  - split; auto. intros C O. match goal with X : negb _ || _ = true |- _ => rewrite C, O in X; cbn in X; exact X end.
  - eapply IH; eauto.
Qed.
Lemma finished_ctx : forall c, c < length p -> ctx_finished p N T c = true.
Proof. intros c L. unfold finishedb in Fin. rewrite forallb_forall in Fin. apply Fin. apply in_seq. lia. Qed.
Lemma no_code : forall c t k, length p <= c -> outs (St p c t k) = [].
Proof.
  intros c t k L. induction k as [|k IH]; [reflexivity|]. rewrite St_S.
  pose proof (stp_shape p c t true [] [] (St p c t k) k) as H.
  assert (E : ins p c k (rg_ (St p c t k)) = INop) by (unfold ins, code; rewrite nth_overflow by exact L; reflexivity).
  unfold pushes in H. rewrite E in H. cbn in H. rewrite H. exact IH.
Qed.
Lemma final_ev : forall c e, In e (outs (St p c T N)) ->
  complete T e = true /\ (is_cas (ei e) = true -> eok e = true -> fits_exp (eexp e) (esym e) = true).
Proof.
  intros c e I. destruct (lt_dec c (length p)) as [L|L]; [|rewrite no_code in I by lia; destruct I].
  pose proof (finished_ctx c L) as F. unfold ctx_finished in F.
  apply andb_true_iff in F. destruct F as [F _]. apply andb_true_iff in F. destruct F as [F _].
  apply (chk_all T (ccnt T c) (actual p T c N) [] e F). rewrite actual_outs. apply -> in_rev. exact I.
Qed.
Lemma final_rel : forall c k b, c < length p -> In (k, b) (crel T c) ->
  exists e, find (keyed k) (actual p T c N) = Some e /\ eok e = b.
Proof.
  intros c k b L I. pose proof (finished_ctx c L) as F. unfold ctx_finished in F.
  apply andb_true_iff in F. destruct F as [_ F]. rewrite forallb_forall in F. specialize (F _ I). cbn [fst snd] in F.
  destruct (find (keyed k) (actual p T c N)) as [e|]; [|discriminate]. exists e. split; auto. apply Bool.eqb_prop. exact F.
Qed.

(* ---------- the valuation that supposes nothing new agrees with the execution ---------- *)
(* no success is relied on for a joint access that is over without a store *)
Definition no_true (rel : list (rkey * bool)) (e : ev) : Prop :=
  is_cas (ei e) = true -> esp e = None ->
  (forall l, elp e = Some l -> relfind rel (RT l) <> Some true) /\ relfind rel (RS (eslot e)) <> Some true.
Lemma stp_val : forall c t cnt rel w k,
  (forall e, outs (stp p c t true [] [] w k) = e :: outs w -> complete t e = true /\ no_true rel e) ->
  (pushes p c w k = true -> exists e, outs (stp p c t true [] [] w k) = e :: outs w) ->
  stp p c t false cnt rel w k = stp p c t true [] [] w k.
Proof.
  intros c t cnt rel [[r used] out] k H P. unfold pushes, stp, vstep, rg_, outs in *. cbn [fst snd] in *.
  destruct (executes (ins p c k r) r) eqn:X; cbn [negb andb] in *; [|reflexivity].
  destruct (ins p c k r) as [m xs cnd|m xs cnd v|m xs cnd e n|f|] eqn:I; cbn [snd] in *; try reflexivity;
    destruct (H _ eq_refl) as [C Nt]; unfold complete in C; cbn [ei elp esp] in C.
  - destruct (take t c _ used); [reflexivity|discriminate].
  - destruct (take t c (KCl (icells (ICas m xs cnd e n)) true, opT m) used) as [q|]; [|discriminate].
    destruct (storeof q 0 t) as [[s o]|] eqn:S; [reflexivity|].
    destruct (Nt eq_refl eq_refl) as [N1 N2]. cbn [elp eslot] in N1, N2. specialize (N1 q eq_refl).
    destruct (relfind rel (RT q)) as [[|]|]; [congruence|reflexivity|].
    destruct (relfind rel (RS k)) as [[|]|]; [congruence|reflexivity|reflexivity].
Qed.

Lemma cond4_skip : forall x pre before rest, (forall e, In e pre -> lacks x e = false) ->
  cond4 x before (pre ++ rest) = cond4 x (rev pre ++ before) rest.
Proof.
  intros x pre. induction pre as [|e pre IH]; intros before_ rest H; [reflexivity|]. cbn [app cond4 rev].
  rewrite (H e (or_introl eq_refl)). rewrite IH by (intros e' I; apply H; right; exact I).
  rewrite <- app_assoc. reflexivity.
Qed.
Lemma cond4_found : forall x rest before, cond4 x before rest = true ->
  exists pre e post, rest = pre ++ e :: post /\ lacks x e = true /\
    forallb (fun a => negb (tiedb (ei a) (ei e)) || happened a) (rev pre ++ before) = true.
Proof.
  intros x rest. induction rest as [|e rest IH]; intros before_ H; [discriminate|]. cbn [cond4] in H.
  destruct (lacks x e) eqn:L.
  - exists [], e, rest. auto.
  - destruct (IH _ H) as (pre & e' & post & -> & L' & F). exists (e :: pre), e', post. split; [reflexivity|]. split; auto.
    cbn [rev]. rewrite <- app_assoc. exact F.
Qed.

(* the part x fits the evaluation e, the first that is not complete (the body of inorder) *)
Definition fits (t : trace) (s : sig) (e : ev) : bool :=
  match fst s with
  | KCs xs vs l ok =>
      is_cas (ei e) && match elp e with Some l' => Nat.eqb l l' | None => false end
      && negb (isSome (esp e)) && lst_eqb (icells (ei e)) xs
      && lst_eqb vs (if ok then evs e else esym e)
      && partwill t l && (negb ok || fits_exp (eexp e) (esym e))
      && sameops (fst s) (snd s) e
  | _ => lacks s e
  end.
Lemma inorder_fits : forall t x, inorder p t x N =
  match find (fun e => negb (complete t e)) (actual p t (pctx x) N) with Some e => fits t (psig x) e | None => false end.
Proof. intros t x. unfold inorder, fits, psig. cbn [fst snd]. destruct (find _ _); [destruct (pkd x)|]; reflexivity. Qed.

Lemma find_skip : forall (A : Type) (f : A -> bool) l1 l2, (forall a, In a l1 -> f a = false) -> find f (l1 ++ l2) = find f l2.
Proof.
  intros A f l1 l2 H. induction l1 as [|a l1 IH]; [reflexivity|]. cbn. rewrite (H a (or_introl eq_refl)).
  apply IH. intros a' I. apply H. right. exact I.
Qed.

(* the first slot that is not complete *)
Definition front (c : nat) (t : trace) (m : nat) : Prop :=
  m <= N /\ done_upto p c t m /\
  (m < N -> exists e, outs (St p c t (S m)) = e :: outs (St p c t m) /\ complete t e = false).
Lemma front_exists : forall c t m, m <= N -> done_upto p c t m -> exists m', m <= m' /\ front c t m'.
Proof.
  intros c t m. remember (N - m) as d eqn:Ed. revert m Ed. induction d as [|d IH]; intros m Ed L D.
  - exists m. split; auto. repeat split; auto. intros H. lia.
  - assert (Nx : done_upto p c t (S m) -> exists m', m <= m' /\ front c t m').
    { intros D'. destruct (IH (S m)) as (m' & L' & F); auto; try lia. exists m'. split; [lia|exact F]. }
    pose proof (stp_shape p c t true [] [] (St p c t m) m) as H. destruct (pushes p c (St p c t m) m).
    + destruct H as (e & Eo & _). destruct (complete t e) eqn:C.
      * apply Nx. intros e' I. rewrite St_S, Eo in I. destruct I as [<-|I]; auto.
      * exists m. split; auto. repeat split; auto. intros _. exists e. rewrite St_S. auto.
    + apply Nx. intros e' I. rewrite St_S, H in I. auto.
Qed.
Lemma front_find : forall c t m, front c t m ->
  find (fun e => negb (complete t e)) (actual p t c N) =
  if Nat.ltb m N then nth_error (rev (outs (St p c t (S m)))) (length (outs (St p c t m))) else None.
Proof.
  intros c t m (L & D & F). rewrite actual_outs. destruct (Nat.ltb_spec m N) as [Lm|Lm].
  - destruct (F Lm) as (e & Eo & C). destruct (outs_ext c t (S m) N Lm) as (l & El & _).
    rewrite El, rev_app_distr, Eo. cbn [rev]. rewrite <- app_assoc. cbn [app].
    rewrite find_skip. 2:{ intros a I. apply in_rev in I. rewrite (D a I). reflexivity. }
    cbn [find]. rewrite C. cbn [negb]. rewrite nth_error_app2; rewrite length_rev; [|lia].
    rewrite Nat.sub_diag. reflexivity.
  - assert (m = N) by lia. subst m. destruct (find _ _) as [e|] eqn:H; auto. apply find_some in H.
    destruct H as [I C]. apply in_rev in I. rewrite (D e I) in C. discriminate.
Qed.

(* ---------- one step of the run ---------- *)
Definition seen (c : nat) (t : trace) (m : nat) : Prop :=
  forall i q, nth_error t i = Some q -> pctx q = c -> atom (pkd q) = false -> In i (used_ (St p c t (S m))).

Section Step.
Variables (t : trace) (x : part) (rest : trace) (m : nat).
Hypothesis ET : T = t ++ x :: rest.
Hypothesis Fr : front (pctx x) t m.
Hypothesis Sn : seen (pctx x) t m.
Let c := pctx x.

Lemma Rx : run p N (t ++ [x]).
Proof. apply (run_prefix p N (t ++ [x]) rest). rewrite <- app_assoc. cbn [app]. rewrite <- ET. exact R. Qed.
Lemma Rt : run p N t. Proof. exact (proj1 (run_inv _ _ _ _ Rx)). Qed.
Lemma Px : part_ok p N t x. Proof. exact (proj2 (run_inv _ _ _ _ Rx)). Qed.
Lemma Obt : obs_w t. Proof. exact (run_obs _ _ _ Rt). Qed.
Lemma Lkt : linked t. Proof. exact (run_linked _ _ _ Rt). Qed.
Lemma Cp : c < length p. Proof. exact (proj1 Px). Qed.

Lemma will_x : ext1 t x.
Proof.
  intros xs vs l ok K. destruct Px as (_ & _ & [[I _]|[_ (E & _)]]).
  - rewrite inorder_fits in I. unfold fits, psig in I. cbn [fst snd] in I. rewrite K in I. destruct (find _ _); [|discriminate].
    repeat (apply andb_true_iff in I; destruct I as [I ?]). assumption.
  - unfold early_static, store_loaded in E. rewrite K in E.
    repeat (apply andb_true_iff in E; destruct E as [E ?]).
    assumption.
Qed.

(* the finished execution walks the slots before m as t does *)
Lemma St_T : St p c T m = St p c t m /\ done_upto p c T m.
Proof.
  destruct Fr as (_ & D & _). fold c in D.
  assert (H : forall l, run p N (t ++ l) -> St p c (t ++ l) m = St p c t m /\ done_upto p c (t ++ l) m).
  { induction l as [|y l IH] using rev_ind; intros Rl.
    - rewrite app_nil_r. auto.
    - rewrite app_assoc in Rl |- *. pose proof (run_inv _ _ _ _ Rl) as [R0 P0].
      destruct (IH R0) as [E0 D0].
      assert (Ex : ext1 (t ++ l) y).
      { intros xs vs l0 ok K. destruct P0 as (_ & _ & [[I _]|[_ (E & _)]]).
        - rewrite inorder_fits in I. unfold fits, psig in I. cbn [fst snd] in I. rewrite K in I. destruct (find _ _); [|discriminate].
          repeat (apply andb_true_iff in I; destruct I as [I ?]). assumption.
        - unfold early_static, store_loaded in E. rewrite K in E.
          repeat (apply andb_true_iff in E; destruct E as [E ?]).
          assumption. }
      destruct (done_app c (t ++ l) y m (run_obs _ _ _ R0) (run_linked _ _ _ R0) Ex D0) as [E1 D1].
      split; [congruence|exact D1]. }
  rewrite ET. apply H. rewrite <- ET. exact R.
Qed.

(* reliances made so far agree with the joint accesses already over *)
Lemma consistent0 : forall e, In e (outs (St p c t m)) -> no_true (crel t c ++ prel x) e.
Proof.
  intros e I Ca Es.
  destruct St_T as [ET_ DT].
  assert (IT : In e (outs (St p c T N))).
  { destruct Fr as (L & _). destruct (outs_ext c T m N L) as (l & El & _). rewrite El. apply in_or_app. right.
    rewrite ET_. exact I. }
  assert (Ok : eok e = false).
  { (* over without a store: it failed *)
    rewrite <- ET_ in I. clear IT.
    assert (G : forall k e0, In e0 (outs (St p c T k)) -> is_cas (ei e0) = true -> esp e0 = None -> eok e0 = false).
    { induction k as [|k IH]; intros e0 I0 C0 S0; [destruct I0|]. rewrite St_S in I0.
      unfold stp, vstep, outs in I0, IH. destruct (St p c T k) as [[r u] o]. cbn [snd] in IH.
      destruct (negb _); [exact (IH e0 I0 C0 S0)|].
      destruct (ins p c k r) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|]; cbn [snd] in I0;
        try (destruct I0 as [<-|I0]; [discriminate C0|exact (IH e0 I0 C0 S0)]); [|exact (IH e0 I0 C0 S0)].
      destruct I0 as [<-|I0]; [|exact (IH e0 I0 C0 S0)]. cbn [esp eok] in *.
      destruct (take T c _ u) as [q|]; [|reflexivity].
      destruct (storeof q 0 T) as [[s o0]|]; [discriminate S0|reflexivity]. }
    exact (G m e I Ca Es). }
  assert (Pre : forall k b, relfind (crel t c ++ prel x) k = Some b -> exists k', rkey_eqb k' k = true /\ In (k', b) (crel T c)).
  { intros k b H. unfold relfind in H. destruct (find _ (crel t c ++ prel x)) as [[k' b']|] eqn:F; [|discriminate].
    injection H as ->. apply find_some in F. destruct F as [Iin Q]. cbn [fst] in Q. exists k'. split; auto.
    assert (A : forall t1 t2, crel (t1 ++ t2) c = crel t1 c ++ crel t2 c) by (intros; apply flat_map_app).
    rewrite ET. change (x :: rest) with ([x] ++ rest). rewrite !A. unfold crel at 2. cbn [flat_map].
    unfold c at 3. rewrite Nat.eqb_refl, app_nil_r. rewrite !in_app_iff in *. tauto. }
  assert (Uniq : forall e1 l, In e1 (outs (St p c T N)) -> elp e1 = Some l -> elp e = Some l -> e1 = e).
  { intros e1 l I1 E1 E2. apply (flat_once _ _ parts_of l (outs (St p c T N)) (parts_nodup c T N (run_linked _ _ _ R))); auto.
    - unfold parts_of. apply in_or_app. right. rewrite E1. left. reflexivity.
    - unfold parts_of. apply in_or_app. right. rewrite E2. left. reflexivity. }
  assert (Slot : forall e1, In e1 (outs (St p c T N)) -> eslot e1 = eslot e -> e1 = e).
  { intros e1 I1 E1.
    assert (U : forall k e2 e3, In e2 (outs (St p c T k)) -> In e3 (outs (St p c T k)) -> eslot e2 = eslot e3 -> e2 = e3).
    { induction k as [|k IH]; intros e2 e3 I2 I3 E; [destruct I2|]. rewrite St_S in I2, I3.
      pose proof (stp_shape p c T true [] [] (St p c T k) k) as H. destruct (pushes p c (St p c T k) k).
      - destruct H as (en & Eo & Es_ & _). rewrite Eo in I2, I3.
        destruct I2 as [<-|I2], I3 as [<-|I3]; auto.
        + pose proof (outs_slot p c T k e3 I3). lia.
        + pose proof (outs_slot p c T k e2 I2). lia.
      - rewrite H in I2, I3. auto. }
    exact (U N e1 e I1 IT E1). }
  split.
  - intros l El H. destruct (Pre _ _ H) as (k' & Q & Ik). destruct (final_rel c k' true Cp Ik) as (e1 & F & O1).
    apply find_some in F. destruct F as [I1 K1]. rewrite actual_outs in I1. apply in_rev in I1.
    destruct k' as [t0|]; cbn in Q; [|discriminate]. apply Nat.eqb_eq in Q. subst t0.
    unfold keyed in K1. apply andb_true_iff in K1. destruct K1 as [_ K1].
    destruct (elp e1) as [l1|] eqn:El1; [|discriminate]. apply Nat.eqb_eq in K1. subst l1.
    rewrite (Uniq e1 l I1 El1 El) in O1. congruence.
  - intros H. destruct (Pre _ _ H) as (k' & Q & Ik). destruct (final_rel c k' true Cp Ik) as (e1 & F & O1).
    apply find_some in F. destruct F as [I1 K1]. rewrite actual_outs in I1. apply in_rev in I1.
    destruct k' as [|j0]; cbn in Q; [discriminate|]. apply Nat.eqb_eq in Q. subst j0.
    unfold keyed in K1. apply andb_true_iff in K1. destruct K1 as [_ K1]. apply Nat.eqb_eq in K1.
    rewrite (Slot e1 I1 K1) in O1. congruence.
Qed.

(* and with them the outcome x shows: its load part is of no evaluation already over *)
Lemma consistent : forall e, In e (outs (St p c t m)) -> no_true (crel t c ++ prel x ++ ownsh x) e.
Proof.
  intros e I Ca Es. destruct (consistent0 e I Ca Es) as [C1 C2].
  assert (F : forall k, relfind (crel t c ++ prel x ++ ownsh x) k = Some true ->
            relfind (crel t c ++ prel x) k = Some true \/
            (exists xs vs l ok, pkd x = KCs xs vs l ok /\ k = RT l /\ partwill t l = true)).
  { intros k. rewrite app_assoc. unfold relfind. clear C1 C2. induction (crel t c ++ prel x) as [|[k0 b0] R9 IH]; cbn [app find fst].
    - intros H. right. unfold ownsh in H. pose proof will_x as Wx. unfold ext1 in Wx.
      destruct (pkd x) as [| | |xs vs l ok|] eqn:K; cbn [find] in H; try discriminate H.
      destruct k as [j|j]; cbn [rkey_eqb fst] in H; [|discriminate H].
      destruct (Nat.eqb_spec l j) as [->|]; [|discriminate H]. exists xs, vs, j, ok. split; [reflexivity|]. split; [reflexivity|].
      exact (Wx _ _ _ _ eq_refl).
    - destruct (rkey_eqb k0 k); [auto|exact IH]. }
  split; [|intros H; destruct (F _ H) as [H1|(? & ? & ? & ? & _ & Q & _)]; [exact (C2 H1)|discriminate Q]].
  intros l El H. destruct (F _ H) as [H1|(xs & vs & l0 & ok & K & Q & Pw)]; [exact (C1 l El H1)|].
  injection Q as <-. destruct Fr as (_ & D & _). fold c in D. specialize (D e I). unfold complete in D.
  destruct (ei e); try discriminate Ca. rewrite El, Es, Pw in D. discriminate D.
Qed.

Lemma val_prefix : forall cnt k, k <= m ->
  wrun p c t cnt (crel t c ++ prel x ++ ownsh x) false nuact k = St p c t k.
Proof.
  intros cnt k. induction k as [|k IH]; intros L; [reflexivity|]. rewrite wrun_S, (IH ltac:(lia)), St_S.
  destruct Fr as (_ & D & _). fold c in D.
  apply stp_val.
  - intros e E. assert (I : In e (outs (St p c t m))).
    { apply (outs_mono p c t (S k) m L). rewrite St_S, E. left. reflexivity. }
    split; [exact (D e I)|exact (consistent e I)].
  - intros P. pose proof (stp_shape p c t true [] [] (St p c t k) k) as H. rewrite P in H.
    destruct H as (e & E & _). eauto.
Qed.

Lemma not_lacks_done : forall e, In e (outs (St p c t m)) -> lacks (psig x) e = false.
Proof.
  intros e I. destruct Fr as (_ & D & _). fold c in D. pose proof (D e I) as C. unfold complete in C.
  enough (G0 : lacks_kcv (pkd x) e = false) by (unfold lacks; cbn [fst psig]; rewrite G0; reflexivity). unfold lacks_kcv.
  destruct (ei e) eqn:Ei; try reflexivity; destruct (pkd x) as [ys|ys vs|ys w|ys vs l ok|g] eqn:K; try reflexivity.
  - rewrite C. reflexivity.
  - rewrite C. reflexivity.
  - destruct (elp e); [reflexivity|discriminate].
  - destruct (elp e) as [l'|] eqn:El; [|reflexivity]. destruct (Nat.eqb_spec l l') as [<-|]; [|reflexivity].
    destruct (esp e) as [s|]; [reflexivity|]. cbn [isSome orb] in C. apply negb_true_iff in C.
    rewrite (will_x _ _ _ _ K) in C. discriminate.
  - rewrite C. reflexivity.
Qed.
Hypothesis Na : atom (pkd x) = false.

(* the front evaluation and the part *)
Lemma step_in_order : m < N /\ exists e, outs (St p c t (S m)) = e :: outs (St p c t m) /\
  complete t e = false /\ fits t (psig x) e = true.
Proof.
  pose proof Fr as (Lm & D & F). fold c in D, F.
  assert (Acc : forall e, lacks (psig x) e = true -> negb (match pkd x with KF FFull | KF (FNone _) => true | _ => false end) = true ->
                isacc (ei e) = true).
  { intros e L G. apply lacks_kcv_of in L. cbn [fst psig] in L. unfold lacks_kcv in L. destruct (ei e), (pkd x) as [| | | |g] eqn:K; try discriminate; try reflexivity.
    apply andb_true_iff in L. destruct L as [_ L]. apply fk_eqb_eq in L. subst g. cbn in Na, G. destruct f; discriminate. }
  destruct Px as (_ & _ & [[I _]|[I (E & _ & _ & C4 & _)]]).
  - rewrite inorder_fits in I. fold c in I. rewrite (front_find c t m Fr) in I.
    destruct (Nat.ltb_spec m N) as [L|L]; [|discriminate]. split; auto. destruct (F L) as (e & Eo & C).
    exists e. rewrite Eo in I. cbn [rev] in I. rewrite nth_error_app2 in I by (rewrite length_rev; lia).
    rewrite length_rev, Nat.sub_diag in I. cbn in I. auto.
  - exfalso. specialize (C4 nuact).
    assert (Ng : negb (match pkd x with KF FFull | KF (FNone _) => true | _ => false end) = true).
    { unfold early_static in E. repeat (apply andb_true_iff in E; destruct E as [E ?]). exact E. }
    set (cnt := ccnt t c ++ pcnt x). set (rel := crel t c ++ prel x ++ ownsh x).
    change (with_x p t x N nuact) with (rev (snd (wrun p c t cnt rel false nuact N))) in C4.
    (* the walk under the valuation beyond m *)
    assert (Vext : forall k, m <= k -> exists l, snd (wrun p c t cnt rel false nuact k) = l ++ outs (St p c t m) /\
              forall e, In e l -> m <= eslot e < k).
    { intros k Lk. induction Lk as [|k Lk IH].
      - exists []. unfold rel. rewrite val_prefix by lia. split; [reflexivity|intros e []].
      - destruct IH as (l & El & B). rewrite wrun_S.
        pose proof (stp_shape p c t false cnt rel (wrun p c t cnt rel false nuact k) k) as H.
        destruct (pushes p c (wrun p c t cnt rel false nuact k) k).
        + destruct H as (e & Eo & Es & _). exists (e :: l). unfold outs in Eo. rewrite Eo, El. split; [reflexivity|].
          intros e' [<-|I']; [lia|]. specialize (B e' I'). lia.
        + rewrite H. exists l. split; auto. intros e I'. specialize (B e I'). lia. }
    destruct (Vext N Lm) as (lv & Ev & Bv). rewrite Ev, rev_app_distr in C4.
    rewrite cond4_skip in C4. 2:{ intros e Ie. apply in_rev in Ie. exact (not_lacks_done e Ie). }
    rewrite app_nil_r, rev_involutive in C4.
    destruct (cond4_found _ _ _ C4) as (pre & ej & post & Er & Lj & Hap).
    assert (Ij : In ej lv). { apply in_rev. rewrite Er. apply in_or_app. right. left. reflexivity. }
    pose proof (Bv _ Ij) as Bj.
    assert (L : m < N) by lia. destruct (F L) as (e0 & Eo & C0).
    assert (V0 : wrun p c t cnt rel false nuact m = St p c t m) by (unfold rel; apply val_prefix; lia).
    (* the guard just before the evaluation that receives x *)
    assert (Gj : eslot ej <> m -> False).
    { intros Nm.
      (* ej was produced by the walk at its slot *)
      assert (At : forall k, m <= k -> forall e, In e (snd (wrun p c t cnt rel false nuact k)) -> m <= eslot e ->
                 let s := wrun p c t cnt rel false nuact (eslot e) in
                 pushes p c s (eslot e) = true /\ ei e = ins p c (eslot e) (rg_ s) /\
                 snd (wrun p c t cnt rel false nuact (S (eslot e))) = e :: snd s).
      { intros k Lk. induction Lk as [|k Lk IH]; intros e Ie Le.
        - rewrite V0 in Ie. pose proof (outs_slot p c t m e Ie). lia.
        - rewrite wrun_S in Ie. pose proof (stp_shape p c t false cnt rel (wrun p c t cnt rel false nuact k) k) as H.
          destruct (pushes p c (wrun p c t cnt rel false nuact k) k) eqn:P.
          + destruct H as (en & Ev_ & Es & Ei). unfold outs in Ev_. rewrite Ev_ in Ie. destruct Ie as [<-|Ie]; [|exact (IH e Ie Le)].
            cbv zeta. rewrite Es. split; [exact P|]. split; [exact Ei|]. rewrite wrun_S. exact Ev_.
          + rewrite H in Ie. exact (IH e Ie Le). }
      assert (IjN : In ej (snd (wrun p c t cnt rel false nuact N))) by (rewrite Ev; apply in_or_app; auto).
      destruct (At N Lm ej IjN ltac:(lia)) as (Pj & Ej & _).
      set (j := eslot ej) in *. set (sj := wrun p c t cnt rel false nuact j) in *.
      assert (Aj : isacc (ins p c j (rg_ sj)) = true) by (rewrite <- Ej; exact (Acc ej Lj Ng)).
      assert (Xj : executes (ins p c j (rg_ sj)) (rg_ sj) = true).
      { unfold pushes in Pj. apply andb_true_iff in Pj. apply Pj. }
      destruct (Fz c j (rg_ sj) Aj Xj) as [(i & Li & Gr & Nb) _].
      (* registers of the valuation walk below a slot do not change afterwards *)
      assert (Stab : forall a b d, a <= b -> d < a -> rg_ (wrun p c t cnt rel false nuact b) d = rg_ (wrun p c t cnt rel false nuact a) d).
      { intros a b d Lab. induction Lab as [|b Lab IHb]; intros Ld; [reflexivity|]. rewrite wrun_S, stp_rg_other by lia. exact (IHb Ld). }
      assert (Insj : forall d, d <= j -> ins p c d (rg_ (wrun p c t cnt rel false nuact d)) = ins p c d (rg_ sj) /\
                 ieval (ins p c d (rg_ sj)) (rg_ (wrun p c t cnt rel false nuact d)) = ieval (ins p c d (rg_ sj)) (rg_ sj)).
      { intros d Ld. assert (Ea : forall q, q < d -> rg_ sj q = rg_ (wrun p c t cnt rel false nuact d) q).
        { intros q Lq. unfold sj. apply Stab; lia. }
        destruct (W c d _ _ Ea) as [E1 E2]. split; [symmetry; exact E1|]. symmetry. exact E2. }
      assert (Mi : m <= i).
      { destruct (le_lt_dec m i) as [Q|Q]; auto. exfalso. apply (Nb m); [lia|]. unfold evaluated.
        destruct (Insj m ltac:(lia)) as [E1 E2]. rewrite V0 in E1, E2.
        pose proof (stp_shape p c t true [] [] (St p c t m) m) as H. rewrite <- St_S in H.
        destruct (pushes p c (St p c t m) m) eqn:P.
        - unfold pushes in P. apply andb_true_iff in P. destruct P as [X1 X2]. rewrite E1 in X1, X2. split.
          + unfold executes, icond in X1 |- *. rewrite E2 in X1. exact X1.
          + intros H9. rewrite H9 in X2. discriminate.
        - exfalso. rewrite H in Eo. apply (f_equal (@length _)) in Eo. cbn in Eo. lia. }
      set (sg_ := wrun p c t cnt rel false nuact i).
      assert (Gi : ins p c i (rg_ sg_) = IFn FFull) by (unfold sg_; rewrite (proj1 (Insj i ltac:(lia))); exact Gr).
      assert (Pg : pushes p c sg_ i = true) by (unfold pushes; rewrite Gi; reflexivity).
      pose proof (stp_shape p c t false cnt rel sg_ i) as H. rewrite Pg in H.
      destruct H as (eg & Eg & Sg & Ig).
      assert (Sj : wrun p c t cnt rel false nuact (S i) = stp p c t false cnt rel sg_ i).
      { unfold sg_. apply wrun_S. }
      (* it has no part *)
      assert (Hg : happened eg = false).
      { assert (Es : esp eg = take t c (KF FFull, opT ty0) (used_ sg_)).
        { unfold stp, vstep, outs, used_ in Eg |- *. unfold rg_ in Gi. destruct sg_ as [[rg0 ug] og]. cbn [fst snd] in *.
          rewrite Gi in Eg. cbn in Eg. injection Eg as <-. reflexivity. }
        unfold happened. rewrite Ig, Gi. cbn. rewrite Es.
        destruct (take t c (KF FFull, opT ty0) (used_ sg_)) as [g0|] eqn:Tk; [|reflexivity]. exfalso.
        destruct (take_spec _ _ _ _ _ Tk) as (q & Hq & Pq & Sq & Ni).
        assert (Aq : atom (pkd q) = false).
        { apply samesig_kcv in Sq; cbn [fst] in Sq. revert Sq. destruct (pkd q) as [| | | |g]; intros Sq; cbn in Sq; try discriminate. apply fk_eqb_eq in Sq. subst g. reflexivity. }
        pose proof (Sn g0 q Hq Pq Aq) as U. fold c in U.
        destruct (Nat.eq_dec i m) as [Em|Em].
        - (* the guard is the front evaluation itself, which has no part *)
          assert (Us : used_ sg_ = used_ (St p c t m)) by (unfold sg_; rewrite Em, V0; reflexivity).
          assert (Ge : ins p c m (rg_ (St p c t m)) = IFn FFull).
          { pose proof Gi as G0. unfold sg_ in G0. rewrite Em, V0 in G0. exact G0. }
          assert (Ee0 : ei e0 = IFn FFull /\ esp e0 = take t c (KF FFull, opT ty0) (used_ (St p c t m))).
          { pose proof Eo as E1. rewrite St_S in E1. unfold stp, vstep, outs in E1. unfold used_, rg_ in Ge |- *.
            destruct (St p c t m) as [[rg0 um] om]. cbn [fst snd] in *. rewrite Ge in E1. cbn in E1.
            injection E1 as <-. cbn. auto. }
          unfold complete in C0. rewrite (proj1 Ee0), (proj2 Ee0), <- Us, Tk in C0. discriminate.
        - apply Ni. assert (U' : used_ (St p c t (S m)) = used_ (wrun p c t cnt rel false nuact (S m))).
          { rewrite St_S, wrun_S, V0. apply used_indep. }
          rewrite U' in U.
          assert (Mo : forall a b, a <= b -> incl (used_ (wrun p c t cnt rel false nuact a)) (used_ (wrun p c t cnt rel false nuact b))).
          { intros a b Lab. induction Lab as [|b Lab IHb]; [apply incl_refl|]. rewrite wrun_S.
            eapply incl_tran; [exact IHb|apply used_grow]. }
          exact (Mo (S m) i ltac:(lia) _ U). }
      (* and it stands before ej, tied to it *)
      assert (Ig2 : In eg (rev pre ++ rev (rev (outs (St p c t m))) )).
      { rewrite rev_involutive.
        assert (IgN : In eg (snd (wrun p c t cnt rel false nuact j))).
        { assert (I0 : In eg (snd (wrun p c t cnt rel false nuact (S i)))) by (rewrite Sj; unfold outs in Eg; rewrite Eg; left; reflexivity).
          assert (Mono : forall a b, a <= b -> incl (snd (wrun p c t cnt rel false nuact a)) (snd (wrun p c t cnt rel false nuact b))).
          { intros a b Lab. induction Lab as [|b Lab IHb]; [apply incl_refl|]. rewrite wrun_S.
            pose proof (stp_shape p c t false cnt rel (wrun p c t cnt rel false nuact b) b) as H.
            destruct (pushes p c (wrun p c t cnt rel false nuact b) b).
            - destruct H as (en & Ev_ & _). unfold outs in Ev_. rewrite Ev_. eapply incl_tran; [exact IHb|]. intros q Iq. right. exact Iq.
            - rewrite H. exact IHb. }
          exact (Mono (S i) j ltac:(lia) eg I0). }
        destruct (Vext j ltac:(lia)) as (lj & Elj & Blj). rewrite Elj in IgN.
        assert (Ilj : In eg lj).
        { apply in_app_iff in IgN. destruct IgN as [H|H]; auto. pose proof (outs_slot p c t m eg H). lia. }
        apply in_or_app. left. apply -> in_rev.
        (* eg is older than ej in the walk *)
        assert (Old : exists a, lv = a ++ ej :: lj).
        { assert (Mono : forall a b, a <= b -> exists l, snd (wrun p c t cnt rel false nuact b) = l ++ snd (wrun p c t cnt rel false nuact a)).
          { intros a b Lab. induction Lab as [|b Lab IHb]; [exists []; reflexivity|]. destruct IHb as (l & El). rewrite wrun_S.
            pose proof (stp_shape p c t false cnt rel (wrun p c t cnt rel false nuact b) b) as H.
            destruct (pushes p c (wrun p c t cnt rel false nuact b) b).
            - destruct H as (en & Ev_ & _). exists (en :: l). unfold outs in Ev_. rewrite Ev_, El. reflexivity.
            - rewrite H. eauto. }
          destruct (At N Lm ej IjN ltac:(lia)) as (_ & _ & Ej1). fold j in Ej1.
          destruct (Mono (S j) N ltac:(lia)) as (a & Ea). rewrite Ej1, Ev in Ea. fold sj in Ea.
          unfold sj in Ea. rewrite Elj in Ea. exists a.
          apply (app_inv_tail (outs (St p c t m))). rewrite Ea, <- app_assoc. reflexivity. }
        destruct Old as (a & Ea). rewrite Ea, rev_app_distr in Er. cbn [rev] in Er. rewrite <- app_assoc in Er. cbn [app] in Er.
        assert (Nd : NoDup lv).
        { assert (Sl : forall k, m <= k -> forall l, snd (wrun p c t cnt rel false nuact k) = l ++ outs (St p c t m) -> NoDup l).
          { intros k Lk. induction Lk as [|k Lk IHk]; intros l El.
            - rewrite V0 in El. unfold outs in El. apply (f_equal (@length _)) in El. rewrite length_app in El.
              destruct l; [constructor|cbn in El; lia].
            - destruct (Vext k Lk) as (l0 & El0 & B0). rewrite wrun_S in El.
              pose proof (stp_shape p c t false cnt rel (wrun p c t cnt rel false nuact k) k) as H.
              destruct (pushes p c (wrun p c t cnt rel false nuact k) k).
              + destruct H as (en & Ev_ & Es & _). unfold outs in Ev_. rewrite Ev_, El0 in El.
                change (en :: l0 ++ outs (St p c t m)) with ((en :: l0) ++ outs (St p c t m)) in El.
                apply app_inv_tail in El. subst l. constructor; [|apply IHk; exact El0].
                intros I'. specialize (B0 en I'). lia.
              + rewrite H, El0 in El. apply app_inv_tail in El. subst l. apply IHk. exact El0. }
          exact (Sl N Lm lv Ev). }
        assert (Nej : ~ In ej lj). { intros I'. specialize (Blj _ I'). unfold j in Blj. lia. }
        assert (Eq : rev lj = pre).
        { assert (Nr : NoDup (rev lj ++ ej :: rev a)).
          { apply NoDup_rev in Nd. rewrite Ea, rev_app_distr in Nd. cbn [rev] in Nd. rewrite <- app_assoc in Nd. exact Nd. }
          clear - Er Nr Nej. assert (Nl : ~ In ej (rev lj)) by (intros H; apply Nej; apply in_rev; exact H).
          revert pre Er Nl Nr. generalize (rev lj). intros l. induction l as [|h l IH]; intros [|h' pre] Er Nl Nr; cbn in *.
          - reflexivity.
          - injection Er as <- Er. apply NoDup_cons_iff in Nr. destruct Nr as [Nr _]. destruct Nr. rewrite Er. apply in_or_app. right. left. reflexivity.
          - injection Er as -> _. destruct Nl. left. reflexivity.
          - injection Er as -> Er. f_equal. apply NoDup_cons_iff in Nr. apply IH; [exact Er| |apply Nr]. intros H. apply Nl. right. exact H. }
        rewrite <- Eq. apply -> in_rev. exact Ilj. }
      rewrite forallb_forall in Hap. rewrite rev_involutive in Ig2. specialize (Hap eg Ig2). rewrite Hg, orb_false_r in Hap.
      apply negb_true_iff in Hap. apply untied_b in Hap. apply Hap. apply tied_gop_l. rewrite Ig, Gi. reflexivity. }
    assert (Em : eslot ej = m) by (destruct (Nat.eq_dec (eslot ej) m); auto; destruct (Gj n)).
    (* so the part fits the front evaluation: it was in order after all *)
    assert (Ev0 : forall k, m <= k -> forall e, In e (snd (wrun p c t cnt rel false nuact k)) -> eslot e = m ->
              snd (wrun p c t cnt rel false nuact (S m)) = e :: outs (St p c t m)).
    { intros k Lk. induction Lk as [|k Lk IH]; intros e Ie Se.
      - rewrite V0 in Ie. pose proof (outs_slot p c t m e Ie). lia.
      - rewrite wrun_S in Ie. pose proof (stp_shape p c t false cnt rel (wrun p c t cnt rel false nuact k) k) as H.
        destruct (pushes p c (wrun p c t cnt rel false nuact k) k).
        + destruct H as (en & Ev_ & Es & _). unfold outs in Ev_. rewrite Ev_ in Ie. destruct Ie as [<-|Ie]; [|exact (IH e Ie Se)].
          assert (K : m = k) by lia. rewrite wrun_S. pose proof Ev_ as E9. rewrite <- K in E9. rewrite E9, V0. reflexivity.
        + rewrite H in Ie. auto. }
    assert (IjN : In ej (snd (wrun p c t cnt rel false nuact N))) by (rewrite Ev; apply in_or_app; auto).
    pose proof (Ev0 N Lm ej IjN Em) as Sv. rewrite wrun_S, V0 in Sv.
    assert (Fe : fits t (psig x) e0 = true).
    { rewrite St_S in Eo. unfold stp, vstep, outs in Sv, Eo.
      destruct St_T as [ET_ DT].
      (* the finished execution at slot m *)
      assert (Fin_m : forall e, outs (St p c T (S m)) = e :: outs (St p c T m) ->
                is_cas (ei e) = true -> eok e = true -> fits_exp (eexp e) (esym e) = true).
      { intros e Ee. apply (final_ev c e). destruct (outs_ext c T (S m) N L) as (l & El & _). rewrite El.
        apply in_or_app. right. rewrite Ee. left. reflexivity. }
      rewrite St_S, ET_ in Fin_m. unfold stp, vstep, outs in Fin_m.
      assert (WT : partwill t = partwill t) by reflexivity.
      pose proof (will_x) as Wx. unfold ext1 in Wx.
      destruct (St p c t m) as [[rg0 um] om] eqn:Sm. cbn [snd] in *.
      destruct (negb (executes (ins p c m rg0) rg0)) eqn:X.
      { cbn [snd] in Eo. apply (f_equal (@length _)) in Eo. cbn in Eo. lia. }
      destruct (ins p c m rg0) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|] eqn:In_; cbn [snd] in Sv, Eo;
        try (apply (f_equal (@length _)) in Eo; cbn in Eo; lia);
        injection Sv as <-; injection Eo as <-; cbn [eslot] in *; unfold fits, lacks in Lj |- *; unfold psig, lacks_kcv, sameops in Lj |- *; cbn [fst snd ei elp esp evs esym eexp eok] in *;
        destruct (pkd x) as [ys|ys vs|ys w|ys vs l ok|h] eqn:K; try discriminate; try exact Lj.
      (* the store part of a joint access *)
      cbn [is_cas andb].
      apply andb_prop in Lj. destruct Lj as [Lj Lo].
      destruct (take t c (KCl (dd xs) true, opT md) um) as [q|] eqn:Tk; [|cbn in Lj; discriminate].
      repeat (apply andb_true_iff in Lj; destruct Lj as [Lj ?]).
      apply Nat.eqb_eq in Lj. subst q.
      destruct (storeof l 0 t) as [[s o]|] eqn:S; [discriminate|].
      match goal with H : Bool.eqb _ ok = true |- _ => apply Bool.eqb_prop in H end.
      rewrite Nat.eqb_refl. cbn [isSome negb andb].
      rewrite (Wx _ _ _ _ eq_refl).
      repeat match goal with H : ?b = true |- context [?b] => rewrite H end. cbn [andb].
      (* the success is permitted: the store part is alike only where it is *)
      destruct ok; reflexivity. }
    assert (IOt : inorder p t x N = true).
    { rewrite inorder_fits. fold c. rewrite (front_find c t m Fr). destruct (Nat.ltb_spec m N); [|lia].
      rewrite Eo. cbn [rev]. rewrite nth_error_app2 by (rewrite length_rev; lia). rewrite length_rev, Nat.sub_diag. exact Fe. }
    congruence.
Qed.

(* and the part is assigned there *)
Lemma step_assigned : In (length t) (used_ (St p c (t ++ [x]) (S m))).
Proof.
  destruct step_in_order as (L & e & Eo & Ce & Fe). pose proof Fr as (_ & D & _). fold c in D.
  destruct (done_app c t x m Obt Lkt will_x D) as [E1 _].
  rewrite St_S, E1. rewrite St_S in Eo.
  assert (Nu : ~ In (length t) (used_ (St p c t m))).
  { intros I. pose proof (used_lt c t m _ Lkt I). lia. }
  assert (New : forall s u, take t c s u = None -> samesig (psig x) s = true -> ~ In (length t) u ->
                take (t ++ [x]) c s u = Some (length t)).
  { intros s u H S Ni. rewrite take_new by exact H. unfold c at 1. rewrite Nat.eqb_refl, S. cbn [andb].
    destruct (memn (length t) u) eqn:M; [|reflexivity]. destruct Ni. apply memn_in. exact M. }
  unfold stp, vstep, outs, used_ in Eo, Nu |- *.
  destruct (St p c t m) as [[rg0 um] om]. cbn [fst snd] in *.
  destruct (negb (executes (ins p c m rg0) rg0)).
  { apply (f_equal (@length _)) in Eo. cbn in Eo. lia. }
  destruct (ins p c m rg0) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|]; cbn [fst snd] in Eo |- *;
    try (apply (f_equal (@length _)) in Eo; cbn in Eo; lia);
    injection Eo as <-; unfold fits, lacks, psig, lacks_kcv, sameops in Fe; cbn [fst snd ei elp esp evs esym eexp icells] in Fe |- *;
    destruct (pkd x) as [ys|ys vs|ys w|ys vs l ok|h] eqn:K; try discriminate.
  - apply andb_prop in Fe. destruct Fe as [Fe Fo]. apply andb_true_iff in Fe. destruct Fe as [F1 F2].
    destruct (take t c (KLd (dd xs), opT md) um) eqn:Tk; [cbn in *; discriminate|].
    rewrite (New _ um Tk); [left; reflexivity| |exact Nu]. apply samesig_part; rewrite K; [exact (eq_trans (lst_eqb_sym _ _) F2)|exact Fo].
  - apply andb_prop in Fe. destruct Fe as [Fe Fo]. repeat (apply andb_true_iff in Fe; destruct Fe as [Fe ?]).
    destruct (take t c (KSt _ _, opT md) um) eqn:Tk; [cbn in *; discriminate|].
    rewrite (New _ um Tk); [left; reflexivity| |exact Nu]. apply samesig_part; rewrite K; [|exact Fo]. cbn [same_kcv]. apply andb_true_iff. split.
    + rewrite lst_eqb_sym. assumption.
    + rewrite lst_eqb_sym. assumption.
  - apply andb_prop in Fe. destruct Fe as [Fe Fo]. apply andb_prop in Fo. destruct Fo as [Fo _].
    apply andb_true_iff in Fe. destruct Fe as [F1 F2].
    destruct (take t c (KCl (dd xs) true, opT md) um) eqn:Tk; [cbn in *; discriminate|].
    rewrite (New _ um Tk); [|apply samesig_part; rewrite K; [cbn [same_kcv]; rewrite lst_eqb_sym; exact F2|exact Fo]|exact Nu].
    destruct (storeof (length t) 0 (t ++ [x])) as [[s o]|]; [right; left; reflexivity|left; reflexivity].
  - repeat (apply andb_true_iff in Fe; destruct Fe as [Fe ?]).
    destruct (take t c (KCl (dd xs) true, opT md) um) as [q|] eqn:Tk; [|cbn in *; discriminate].
    match goal with H : Nat.eqb l q = true |- _ => apply Nat.eqb_eq in H; subst q end.
    rewrite (take_app t [x] _ _ _ _ Tk).
    destruct (storeof l 0 t) as [[s o]|] eqn:S; [discriminate|].
    rewrite (storeof_new _ _ _ S), K, Nat.eqb_refl. left. reflexivity.
  - apply andb_prop in Fe. destruct Fe as [Fe _]. apply andb_true_iff in Fe. destruct Fe as [F1 F2].
    destruct (take t c (KF g, opT ty0) um) eqn:Tk; [cbn in *; discriminate|].
    rewrite (New _ um Tk); [left; reflexivity| |exact Nu]. apply samesig_part; rewrite K; [|reflexivity]. cbn [same_kcv].
    apply fk_eqb_eq in F2. subst h. apply fk_eqb_eq. reflexivity.
Qed.
End Step.

(* ---------- every access and guard part is in programme order ---------- *)
Lemma firstn_snoc : forall (n : nat) (x : part), nth_error T n = Some x -> firstn (S n) T = firstn n T ++ [x] /\
  T = firstn n T ++ x :: skipn (S n) T /\ length (firstn n T) = n.
Proof.
  intros n x H. destruct (nth_error_split T n H) as (l1 & l2 & E & L). subst n. rewrite E.
  assert (A : firstn (length l1) (l1 ++ x :: l2) = l1) by (rewrite firstn_app, Nat.sub_diag, firstn_all; apply app_nil_r).
  assert (B : firstn (S (length l1)) (l1 ++ x :: l2) = l1 ++ [x]).
  { rewrite firstn_app. replace (S (length l1) - length l1) with 1 by lia. rewrite firstn_all2 by lia. reflexivity. }
  assert (C : skipn (S (length l1)) (l1 ++ x :: l2) = l2).
  { rewrite skipn_app. replace (S (length l1) - length l1) with 1 by lia. rewrite skipn_all2 by lia. reflexivity. }
  rewrite A, B, C. auto.
Qed.

Definition Inv (t : trace) (c : nat) : Prop := exists m, front c t m /\ seen c t m.

Lemma inv_all : forall n c, n <= length T -> Inv (firstn n T) c.
Proof.
  induction n as [|n IH]; intros c L.
  - destruct (front_exists c [] 0) as (m & _ & F); [lia|intros e []|]. exists m. split; auto.
    intros i q H. destruct i; discriminate.
  - destruct (nth_error T n) as [x|] eqn:Hx; [|apply nth_error_None in Hx; lia].
    destruct (firstn_snoc n x Hx) as (E1 & E2 & Ln). rewrite E1. set (t := firstn n T) in *.
    set (rest := skipn (S n) T) in *.
    destruct (IH c ltac:(lia)) as (m & Fr & Sn). fold t in Fr, Sn.
    pose proof (Rx t x rest E2) as Rx_. pose proof (Rt t x rest E2) as Rt_.
    pose proof (Obt t x rest E2) as Ob. pose proof (Lkt t x rest E2) as Lk.
    pose proof (run_linked _ _ _ Rx_) as Lkx.
    destruct (Nat.eq_dec (pctx x) c) as [Ec|Ec].
    + subst c. pose proof (will_x t x rest E2) as Wx.
      pose proof Fr as (Lm & D & F).
      destruct (done_app (pctx x) t x m Ob Lk Wx D) as [Es D'].
      destruct (front_exists (pctx x) (t ++ [x]) m Lm D') as (m' & Lm' & Fr'). exists m'. split; auto.
      intros i q Hq Pq Aq. apply (used_mono p (pctx x) (t ++ [x]) (S m) (S m')); [lia|].
      destruct (lt_dec i (length t)) as [Li|Li].
      * rewrite nth_error_app1 in Hq by exact Li. specialize (Sn i q Hq Pq Aq).
        rewrite St_S, Es. rewrite St_S in Sn. exact (used_app p (pctx x) t [x] _ _ i Sn).
      * rewrite nth_error_app2 in Hq by lia. destruct (i - length t) as [|d] eqn:Ed; [|destruct d; discriminate].
        injection Hq as <-. assert (i = length t) by lia. subst i.
        exact (step_assigned t x rest m E2 Fr Sn Aq).
    + exists m. destruct Fr as (Lm & D & F).
      assert (Es : forall k, St p c (t ++ [x]) k = St p c t k) by (intros; apply St_other; auto).
      assert (Cm : forall k e, In e (outs (St p c t k)) -> complete (t ++ [x]) e = complete t e).
      { intros k e I. unfold complete. destruct (ei e); auto. destruct (elp e) as [l|] eqn:El; auto.
        destruct (ev_St c t k e Lk I) as (Hl & _). destruct (Hl l El) as (q & Hq & _).
        rewrite partwill_app; auto. apply nth_error_Some. congruence. }
      split.
      * split; auto. split.
        -- intros e I. rewrite Es in I. rewrite (Cm m e I). exact (D e I).
        -- intros H. destruct (F H) as (e & Eo & C). exists e. rewrite !Es. split; auto.
           rewrite (Cm (S m) e); auto. rewrite Eo. left. reflexivity.
      * intros i q Hq Pq Aq. rewrite Es. destruct (lt_dec i (length t)) as [Li|Li].
        -- rewrite nth_error_app1 in Hq by exact Li. exact (Sn i q Hq Pq Aq).
        -- rewrite nth_error_app2 in Hq by lia. destruct (i - length t) as [|d]; [|destruct d; discriminate].
           injection Hq as <-. congruence.
Qed.

(* the evaluations of the finished execution *)
Lemma outs_one : forall c t k e1 e2, In e1 (outs (St p c t k)) -> In e2 (outs (St p c t k)) ->
  eslot e1 = eslot e2 -> e1 = e2.
Proof.
  intros c t k. induction k as [|k IH]; intros e2 e3 I2 I3 E; [destruct I2|]. rewrite St_S in I2, I3.
  pose proof (stp_shape p c t true [] [] (St p c t k) k) as H. destruct (pushes p c (St p c t k) k).
  - destruct H as (en & Eo & Es_ & _). rewrite Eo in I2, I3. destruct I2 as [<-|I2], I3 as [<-|I3]; auto.
    + pose proof (outs_slot p c t k e3 I3). lia.
    + pose proof (outs_slot p c t k e2 I2). lia.
  - rewrite H in I2, I3. auto.
Qed.

(* the part i of context c, not a fence with one property, belongs to the evaluation at a slot m before
   which every part is earlier than i; it fitted that evaluation when it happened *)
Lemma part_slot : forall i q, nth_error T i = Some q -> atom (pkd q) = false ->
  exists m e et, m < N /\ outs (St p (pctx q) T (S m)) = e :: outs (St p (pctx q) T m) /\ eslot e = m /\
    In i (parts_of e) /\ (forall j, In j (used_ (St p (pctx q) T m)) -> j < i) /\
    outs (St p (pctx q) (firstn i T) (S m)) = et :: outs (St p (pctx q) (firstn i T) m) /\
    fits (firstn i T) (psig q) et = true /\ St p (pctx q) T m = St p (pctx q) (firstn i T) m.
Proof.
  intros i q Hq Aq. set (c := pctx q). assert (Li : i < length T) by (apply nth_error_Some; congruence).
  destruct (firstn_snoc i q Hq) as (E1 & E2 & Ln). set (t := firstn i T) in *. set (rest := skipn (S i) T) in *.
  destruct (inv_all i c ltac:(lia)) as (m & Fr & Sn). fold t in Fr, Sn.
  assert (Fr_ : front (pctx q) t m) by exact Fr. assert (Sn_ : seen (pctx q) t m) by exact Sn.
  destruct (step_in_order t q rest m E2 Fr_ Sn_ Aq) as (Lm & et & Eot & Cet & Fet). fold c in Eot.
  pose proof (step_assigned t q rest m E2 Fr_ Sn_ Aq) as As. fold c in As. rewrite Ln in As.
  destruct (St_T t q rest m E2 Fr_) as [ES DS]. fold c in ES, DS.
  assert (Lk : linked T) by exact (run_linked _ _ _ R).
  assert (AsT : In i (used_ (St p c T (S m)))).
  { assert (Es : St p c (t ++ [q]) m = St p c t m).
    { destruct Fr as (_ & D & _). exact (proj1 (done_app c t q m (Obt t q rest E2) (Lkt t q rest E2)
        (will_x t q rest E2) D)). }
    assert (Ea : T = (t ++ [q]) ++ rest) by (rewrite <- app_assoc; exact E2).
    rewrite St_S in As |- *. rewrite ES, <- Es. rewrite Ea. apply used_app. exact As. }
  assert (Nu : ~ In i (used_ (St p c T m))).
  { rewrite ES. intros I. pose proof (used_lt c t m i (Lkt t q rest E2) I). lia. }
  pose proof (stp_shape p c T true [] [] (St p c T m) m) as H.
  destruct (pushes p c (St p c T m) m).
  2:{ exfalso. rewrite St_S, H in AsT. exact (Nu AsT). }
  destruct H as (e & Eo & Es_ & _). rewrite <- St_S in Eo.
  exists m, e, et. split; [exact Lm|]. split; [exact Eo|]. split; [exact Es_|]. split.
  { rewrite used_parts in AsT by exact Lk. rewrite Eo in AsT. cbn [flat_map] in AsT. apply in_app_iff in AsT.
    destruct AsT as [H|H]; auto. exfalso. apply Nu. rewrite used_parts by exact Lk. exact H. }
  split; [|split; [exact Eot|split; [exact Fet|exact ES]]].
  intros j I. rewrite ES in I. pose proof (used_lt c t m j (Lkt t q rest E2) I). lia.
Qed.

Lemma in_actual : forall c e, In e (actual p T c N) <-> In e (outs (St p c T N)).
Proof. intros. rewrite actual_outs. symmetry. apply in_rev. Qed.

(* one part belongs to one evaluation *)
Lemma one_eval : forall c e1 e2 i, In e1 (outs (St p c T N)) -> In e2 (outs (St p c T N)) ->
  In i (parts_of e1) -> In i (parts_of e2) -> e1 = e2.
Proof.
  intros c e1 e2 i I1 I2 P1 P2.
  exact (flat_once _ _ parts_of i _ (parts_nodup c T N (run_linked _ _ _ R)) e1 e2 I1 I2 P1 P2).
Qed.

Lemma time_order : forall c a b ia ib q, In a (outs (St p c T N)) -> In b (outs (St p c T N)) -> eslot a < eslot b ->
  In ia (parts_of a) -> In ib (parts_of b) -> nth_error T ib = Some q -> atom (pkd q) = false -> ia < ib.
Proof.
  intros c a b ia ib q Ia Ib Lab Pa Pb Hq Aq.
  assert (Cq : pctx q = c).
  { destruct (ev_St c T N b (run_linked _ _ _ R) Ib) as (Hl & Hs & _). unfold parts_of in Pb. apply in_app_iff in Pb.
    destruct Pb as [Pb|Pb].
    - destruct (esp b) as [s|]; [|destruct Pb]. destruct Pb as [<-|[]]. destruct (Hs _ eq_refl) as (q' & H & P & _). congruence.
    - destruct (elp b) as [l|]; [|destruct Pb]. destruct Pb as [<-|[]]. destruct (Hl _ eq_refl) as (q' & H & P & _). congruence. }
  destruct (part_slot ib q Hq Aq) as (m & e & et & Lm & Eo & Es & Pe & Bef & _). rewrite Cq in *.
  assert (Ie : In e (outs (St p c T N))).
  { destruct (outs_ext c T (S m) N Lm) as (l & El & _). rewrite El. apply in_or_app. right. rewrite Eo. left. reflexivity. }
  assert (e = b) by (eapply one_eval; eauto). subst b.
  apply Bef. rewrite used_parts by exact (run_linked _ _ _ R). apply in_flat_map. exists a. split; auto.
  apply (outs_below p c T N a m Ia); [lia|lia].
Qed.

(* ---------- 2.3.2: what a guard() binds ---------- *)
Lemma run_obs_in : forall n q, nth_error T n = Some q -> forall x w, In (x, Some w) (pobs q) ->
  w < n /\ exists xs, ((exists wl, pkd q = KCl xs wl) \/ pkd q = KLd xs) /\ map fst (pobs q) = xs /\
    exists q', nth_error T w = Some q' /\ In x (wcells (pkd q')).
Proof.
  intros n q Hq x w I. destruct (firstn_snoc n q Hq) as (E1 & E2 & Ln).
  assert (Rn : run p N (firstn n T ++ [q])).
  { apply (run_prefix p N _ (skipn (S n) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
  apply run_inv in Rn. destruct Rn as [_ (_ & Sh & _)]. unfold shape_okb in Sh.
  assert (B : forall xs, obs_okb (firstn n T) xs (pobs q) = true ->
            w < n /\ map fst (pobs q) = xs /\ exists q', nth_error T w = Some q' /\ In x (wcells (pkd q'))).
  { intros xs H. unfold obs_okb in H. apply andb_true_iff in H. destruct H as [H1 H2]. apply lst_eqb_eq in H1.
    rewrite forallb_forall in H2. specialize (H2 _ I). cbn [snd fst] in H2.
    destruct (nth_error (firstn n T) w) as [q'|] eqn:E; [|discriminate].
    assert (Lw : w < n). { rewrite <- Ln. apply nth_error_Some. congruence. }
    split; [exact Lw|]. split; [exact H1|]. exists q'. split; [|apply memn_in; exact H2].
    rewrite E2, nth_error_app1 by lia. exact E. }
  destruct (pkd q) as [xs|xs vs|xs wl|xs vs l ok|f] eqn:K_; try (destruct (pobs q); [destruct I|discriminate]).
  - destruct (B xs Sh) as (A1 & A2 & A3). split; [exact A1|]. exists xs. auto.
  - destruct (B xs Sh) as (A1 & A2 & A3). split; [exact A1|]. exists xs. split; [left; eauto|auto].
Qed.
Definition K (n : nat) : know := fold_left (kstep T) (seq 0 n) k0.
Lemma K_S : forall n, K (S n) = kstep T (K n) n.
Proof. intros. unfold K. rewrite seq_S, fold_left_app. reflexivity. Qed.
Lemma add_in : forall b a x, In x (add a b) <-> In x a \/ In x b.
Proof.
  unfold add. induction b as [|w b IH]; intros a x; cbn [fold_left]; [cbn; tauto|]. rewrite IH.
  destruct (memn w a) eqn:M; cbn [In].
  - apply memn_in in M. split; intros [H|H]; auto. destruct H as [<-|H]; auto.
  - rewrite in_app_iff. cbn. tauto.
Qed.
Definition grows (A B : know) : Prop :=
  (forall c, incl (held A c) (held B c)) /\ (forall c, incl (bnd A c) (bnd B c)).
Lemma grows_refl : forall A, grows A A.
Proof. intros. split; intros; apply incl_refl. Qed.
Lemma grows_trans : forall A B C, grows A B -> grows B C -> grows A C.
Proof. intros A B C [H1 B1] [H2 B2]. split; intros c; eapply incl_tran; eauto. Qed.
Lemma upd_add : forall (f : nat -> set) c v c', incl (f c') (upd f c (add (f c) v) c').
Proof.
  intros f c v c' x I. unfold upd. destruct (Nat.eqb_spec c' c) as [->|]; auto. apply add_in. auto.
Qed.
Lemma guard_grows : forall c A, grows A (guardk c A).
Proof. intros c A. unfold guardk. split; intros c'; cbn [held bnd]; apply upd_add. Qed.
Lemma prop1_grows : forall c n fk_ A, grows A (prop1 T c n fk_ A).
Proof.
  intros c n fk_ A. destruct fk_; cbn [prop1]; try apply guard_grows; split; intros c'; cbn [held bnd]; try apply incl_refl; apply upd_add.
Qed.
Lemma kstep_grows : forall n A, grows A (kstep T A n).
Proof.
  intros n A. unfold kstep. destruct (nth_error T n) as [q|]; [|apply grows_refl].
  set (A1 := mkK (held A) (conv A) (bnd A) (lbnd A) (pub A) (wconv A) (atB A ++ [bnd A (pctx q)]) (atLB A ++ [lbnd A (pctx q)]) (atSB A ++ [conv A (pctx q)])).
  assert (G1 : grows A A1) by (split; intros c; apply incl_refl).
  assert (Nw : forall B, grows B (mkK (held B) (conv B) (bnd B) (lbnd B) (pub B) (wconv B ++ [[]]) (atB B) (atLB B) (atSB B)))
    by (intros B; split; intros c; apply incl_refl).
  assert (Hd : forall (B : know) got, grows B (mkK (upd (held B) (pctx q) (add (held B (pctx q)) got)) (conv B) (bnd B)
             (lbnd B) (pub B) (wconv B) (atB B) (atLB B) (atSB B))).
  { intros B got. split; intros c; cbn [held bnd]; [apply upd_add|apply incl_refl]. }
  apply (grows_trans _ _ _ G1).
  destruct (pkd q) as [xs|xs vs|xs w|xs vs l ok|[]].
  1,3: eapply grows_trans; [apply Hd|apply Nw].
  1,2: split; intros c; cbn [held bnd]; [apply upd_add|apply incl_refl].
  5: eapply grows_trans; [apply guard_grows|apply Nw].
  all: eapply grows_trans; [apply prop1_grows|apply Nw].
Qed.
Lemma K_grows : forall a b, a <= b -> grows (K a) (K b).
Proof.
  intros a b L. induction L as [|b L IH]; [apply grows_refl|]. rewrite K_S. eapply grows_trans; [exact IH|apply kstep_grows].
Qed.
Lemma atB_step : forall n q, nth_error T n = Some q -> atB (K (S n)) = atB (K n) ++ [bnd (K n) (pctx q)].
Proof.
  intros n q H. rewrite K_S. unfold kstep. rewrite H. generalize (K n). intros A.
  destruct (pkd q) as [xs|xs vs|xs w|xs vs l ok|[]]; reflexivity.
Qed.
Lemma atB_len : forall n, n <= length T -> length (atB (K n)) = n.
Proof.
  induction n as [|n IH]; intros L; [reflexivity|].
  destruct (nth_error T n) as [q|] eqn:H; [|apply nth_error_None in H; lia].
  rewrite (atB_step n q H), length_app, IH by lia. cbn. lia.
Qed.
Lemma atB_nth : forall f q n, nth_error T f = Some q -> f < n -> n <= length T -> nth f (atB (K n)) [] = bnd (K f) (pctx q).
Proof.
  intros f q n H Lf. induction Lf as [|n Lf IH]; intros Ln.
  - rewrite (atB_step f q H). rewrite app_nth2; rewrite atB_len by lia; [|lia]. rewrite Nat.sub_diag. reflexivity.
  - destruct (nth_error T n) as [q'|] eqn:H'; [|apply nth_error_None in H'; lia].
    rewrite (atB_step n q' H'), app_nth1 by (rewrite atB_len by lia; lia). apply IH. lia.
Qed.
Lemma held_store : forall w q, nth_error T w = Some q -> wcells (pkd q) <> [] -> In w (held (K (S w)) (pctx q)).
Proof.
  intros w q H Wr. rewrite K_S. unfold kstep. rewrite H.
  destruct (pkd q) as [xs|xs vs|xs wl|xs vs l ok|fk_]; cbn [wcells] in Wr; try congruence;
    cbn [held]; unfold upd; rewrite Nat.eqb_refl; apply add_in; right; left; reflexivity.
Qed.
Lemma held_load : forall l q x w, nth_error T l = Some q -> (exists xs, pkd q = KLd xs) \/ (exists xs wl, pkd q = KCl xs wl) ->
  In (x, Some w) (pobs q) -> In w (held (K (S l)) (pctx q)).
Proof.
  intros l q x w H Ld I. rewrite K_S. unfold kstep. rewrite H.
  assert (G : In w (flat_map (fun xw : cell * option wid => match snd xw with Some w0 => w0 :: nth w0 (wconv (K l)) [] | None => [] end) (pobs q))).
  { apply in_flat_map. exists (x, Some w). split; auto. left. reflexivity. }
  destruct Ld as [(xs & E)|(xs & wl & E)]; rewrite E; cbn [held wconv]; unfold upd; rewrite Nat.eqb_refl;
    apply add_in; right; exact G.
Qed.
(* what a context holds when its guard() happens is bound to it afterwards *)
Lemma guard_binds : forall g q, nth_error T g = Some q -> pkd q = KF FFull ->
  incl (held (K g) (pctx q)) (bnd (K (S g)) (pctx q)).
Proof.
  intros g q H E w I. rewrite K_S. unfold kstep. rewrite H, E. cbn [bnd]. unfold guardk. cbn [bnd held].
  unfold upd. rewrite Nat.eqb_refl. apply add_in. right. apply add_in. auto.
Qed.

Definition Below (n : nat) (A : know) : Prop :=
  (forall c, Forall (fun w => w < n) (held A c) /\ Forall (fun w => w < n) (conv A c) /\
             Forall (fun w => w < n) (bnd A c) /\ Forall (fun w => w < n) (lbnd A c)) /\
  Forall (fun w => w < n) (pub A) /\ Forall (Forall (fun w => w < n)) (wconv A).
Lemma add_F : forall (P : nat -> Prop) a b, Forall P a -> Forall P b -> Forall P (add a b).
Proof.
  intros P a b Ha Hb. rewrite Forall_forall in *. intros x I. apply add_in in I. destruct I; auto.
Qed.
Lemma filter_F : forall (P : nat -> Prop) f l, Forall P l -> Forall P (filter f l).
Proof. intros P f l H. rewrite Forall_forall in *. intros x I. apply filter_In in I. apply H, I. Qed.
Lemma upd_F : forall (P : list nat -> Prop) (f : nat -> set) c v c', (forall d, P (f d)) -> P v -> P (upd f c v c').
Proof. intros P f c v c' H Hv. unfold upd. destruct (Nat.eqb c' c); auto. Qed.
Lemma made_F : forall t c n, Forall (fun w => w < S n) (made t c n).
Proof. intros. apply filter_F. apply Forall_forall. intros x I. apply in_seq in I. lia. Qed.
Lemma guard_below : forall c n A, Below (S n) A -> Below (S n) (guardk c A).
Proof.
  intros c n A (H & P & Wc). unfold guardk, Below. cbn [held conv bnd lbnd pub wconv].
  assert (Hh : Forall (fun w => w < S n) (add (held A c) (pub A))) by (apply add_F; auto; apply H).
  repeat split; auto; try (apply add_F; auto);
    apply (upd_F (Forall (fun w => w < S n))); try (intros d; apply H); try apply add_F; auto; apply H.
Qed.
Lemma prop1_below : forall c n fk_ A, Below (S n) A -> Below (S n) (prop1 T c n fk_ A).
Proof.
  intros c n fk_ A B. pose proof B as (H & P & Wc). pose proof (made_F T c n) as M.
  set (F := Forall (fun w => w < S n)) in *.
  assert (Hh : F (held A c)) by apply H. assert (Hc : F (conv A c)) by apply H.
  assert (Hb : F (bnd A c)) by apply H. assert (Hl : F (lbnd A c)) by apply H.
  assert (Pm : F (add (pub A) (made T c n))) by (apply add_F; auto).
  destruct fk_; cbn [prop1]; try exact (guard_below c n A B); unfold Below; fold F; cbn [held conv bnd lbnd pub wconv]; [| | |exact B|exact B];
    (split; [|split; auto]); intros d; destruct (H d) as (A1 & A2 & A3 & A4); repeat split; auto;
    apply (upd_F F); try (intros e; apply H); apply add_F; auto; apply filter_F; auto.
Qed.
Lemma K_below : forall n, n <= length T -> Below n (K n).
Proof.
  induction n as [|n IH]; intros L.
  - split; [intros c; repeat split; constructor|split; constructor].
  - assert (B : Below (S n) (K n)).
    { destruct (IH ltac:(lia)) as (H & P & Wc).
      assert (M : forall l : list nat, Forall (fun w => w < n) l -> Forall (fun w => w < S n) l).
      { intros l. apply Forall_impl. intros. lia. }
      split; [intros c; destruct (H c) as (A1 & A2 & A3 & A4); auto|split; auto].
      eapply Forall_impl; [|exact Wc]. auto. }
    rewrite K_S. unfold kstep. destruct (nth_error T n) as [q|] eqn:Hq; [|exact B].
    destruct B as (H & P & Wc).
    set (A1 := mkK _ _ _ _ _ _ (atB (K n) ++ _) _ _).
    assert (B1 : Below (S n) A1) by (split; [exact H|split; [exact P|exact Wc]]).
    assert (Nw : forall B, Below (S n) B -> Below (S n) (mkK (held B) (conv B) (bnd B) (lbnd B) (pub B) (wconv B ++ [[]]) (atB B) (atLB B) (atSB B))).
    { intros B (H' & P' & W'). split; [exact H'|split; [exact P'|]]. apply Forall_app. split; auto. }
    assert (Got : Forall (fun w => w < S n) (flat_map (fun xw : cell * option wid => match snd xw with
                    | Some w0 => w0 :: nth w0 (wconv (K n)) [] | None => [] end) (pobs q))).
    { apply Forall_forall. intros w I. apply in_flat_map in I. destruct I as ((x, o) & Ix & I). cbn [snd] in I.
      destruct o as [w0|]; [|destruct I]. destruct I as [<-|I].
      - assert (O : exists y, obsat (pobs q) x = Some y /\ y < n \/ w0 < n).
        { exists w0. right.
          (* every observed write is earlier *)
          destruct (run_obs_in n q Hq x w0 Ix) as [Lw _]. exact Lw. }
        destruct O as (y & [[_ Ly]|Ly]); [|lia]. destruct (run_obs_in n q Hq x w0 Ix). lia.
      - destruct (lt_dec w0 (length (wconv (K n)))) as [Lw|Lw].
        + rewrite Forall_forall in Wc. specialize (Wc _ (nth_In _ [] Lw)). rewrite Forall_forall in Wc. auto.
        + rewrite nth_overflow in I by lia. destruct I. }
    assert (Hd : forall B got, Below (S n) B -> Forall (fun w => w < S n) got -> Below (S n)
                (mkK (upd (held B) (pctx q) (add (held B (pctx q)) got)) (conv B) (bnd B) (lbnd B) (pub B) (wconv B) (atB B) (atLB B) (atSB B))).
    { intros B got (H' & P' & W') G. split; [|split; auto]. intros c. cbn [held conv bnd lbnd].
      split; [|apply H']. apply (upd_F (Forall (fun w => w < S n))); [intros d; apply H'|]. apply add_F; auto. apply H'. }
    assert (One : Forall (fun w => w < S n) [n]) by (repeat constructor).
    assert (Rep : Forall (fun w => w < S n) (repeated T (K n) (pkd q))).
    { destruct (pkd q) as [| | |xs9 vs9 l [|]|] eqn:Kq; cbn [repeated]; try constructor.
      apply Forall_forall. intros w I. apply in_flat_map in I. destruct I as ((x, o) & Ix & I). cbn [snd] in I.
      destruct o as [w0|]; [|destruct I]. unfold partobs in Ix. destruct (nth_error T l) as [ql|] eqn:Hl; [|destruct Ix].
      assert (Ll : l < n).
      { destruct (firstn_snoc n q Hq) as (_ & E2 & Ln).
        assert (Rn : run p N (firstn n T ++ [q])).
        { apply (run_prefix p N _ (skipn (S n) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
        destruct (run_linked p N _ Rn n q xs9 vs9 l false) as (ql' & wl & Hl' & _ & Kl).
        - rewrite nth_error_app2 by lia. rewrite Ln, Nat.sub_diag. reflexivity.
        - exact Kq.
        - assert (l < length (firstn n T ++ [q])) by (apply nth_error_Some; congruence).
          rewrite length_app, Ln in H0. cbn [length] in H0.
          destruct (Nat.eq_dec l n) as [El|]; [|lia]. rewrite nth_error_app2 in Hl' by lia.
          rewrite El, Ln, Nat.sub_diag in Hl'. injection Hl' as <-. congruence. }
      destruct (run_obs_in l ql Hl x w0 Ix) as [Lw _].
      destruct I as [<-|I]; [lia|]. destruct (lt_dec w0 (length (wconv (K n)))) as [Lv|Lv].
      + rewrite Forall_forall in Wc. specialize (Wc _ (nth_In _ [] Lv)). rewrite Forall_forall in Wc. specialize (Wc _ I). lia.
      + rewrite nth_overflow in I by lia. destruct I. }
    destruct (pkd q) as [xs|xs vs|xs wl|xs vs l ok|[]].
    1,3: apply Nw, Hd; auto.
    1,2: split; [|split; [exact P|cbn [wconv]; apply Forall_app; split; [exact Wc|constructor; [apply add_F; [apply add_F; auto; apply H|exact Rep]|constructor]]]];
      intros c; cbn [held conv bnd lbnd]; split; [|apply H];
      apply (upd_F (Forall (fun w => w < S n))); [intros d; apply H|apply add_F; auto; apply H].
    5: apply Nw, guard_below; exact B1.
    all: apply Nw, prop1_below; exact B1.
Qed.

(* ---------- the accesses ---------- *)
Variable wo : cell -> list wid.
Hypothesis CF : cellful p.
Let A := accs p N T.
Hypothesis Ord : ordered (tcells A) A wo.
Let Wfa : awf (tcells A) A := accs_awf p N T R Fin.

Definition rf (c : nat) : regs := rg_ (St p c T N).
Definition actev (c : nat) (e : ev) : Prop := c < length p /\ In e (outs (St p c T N)).

Lemma acc_of : forall a, In a A -> exists e, actev (actx a) e /\ In a (mkacc T (K (length T)) (actx a) e).
Proof.
  intros a H. unfold A, accs in H. apply in_flat_map in H. destruct H as (c & Ic & H). apply in_flat_map in H.
  destruct H as (e & Ie & H). apply in_seq in Ic.
  assert (E : actx a = c).
  { unfold mkacc in H. destruct (negb _); [destruct H|]. destruct (match elp e with Some _ => _ | None => _ end); [|destruct H].
    destruct H as [<-|[]]. reflexivity. }
  exists e. rewrite E. split; [split; [lia|apply in_actual; exact Ie]|exact H].
Qed.
Definition first_part (e : ev) : option nat := match elp e with Some l => Some l | None => esp e end.
Lemma fields : forall c e a, In a (mkacc T (K (length T)) c e) ->
  isacc (ei e) = true /\ first_part e = Some (aid a) /\ actx a = c /\ aslot a = eslot e /\
  areads a = match elp e with Some l => partobs T l | None => [] end /\
  awrites a = match esp e with Some s => map (fun x => (x, s)) (icells (ei e)) | None => [] end /\
  apre a = add (nth (aid a) (atB (K (length T))) [])
     (flat_map (fun xw : cell * option wid => match snd xw with
         | Some w => if negb (own T c w) || memn w (match elp e with Some l => nth l (atLB (K (length T))) [] | None => nth (aid a) (atB (K (length T))) [] end) then [w] else []
         | None => [] end) (areads a)).
Proof.
  intros c e a H. unfold mkacc in H. destruct (isacc (ei e)) eqn:I; [|destruct H]. cbn [negb] in H.
  unfold first_part. destruct (elp e) as [l|]; destruct (esp e) as [s|]; try destruct H as [<-|[]]; try destruct H; cbn; auto 10.
Qed.
Lemma first_part_in : forall e f, first_part e = Some f -> In f (parts_of e).
Proof.
  intros e f H. unfold first_part, parts_of in *. apply in_or_app. destruct (elp e); [right|left];
    [injection H as <-; left; reflexivity|rewrite H; left; reflexivity].
Qed.

(* what the walk put at a slot *)
Lemma ev_pushed : forall c t k e, In e (outs (St p c t k)) ->
  eslot e < k /\ pushes p c (St p c t (eslot e)) (eslot e) = true /\
  outs (St p c t (S (eslot e))) = e :: outs (St p c t (eslot e)) /\ ei e = ins p c (eslot e) (rg_ (St p c t (eslot e))).
Proof.
  intros c t k. induction k as [|k IH]; intros e I; [destruct I|]. rewrite St_S in I.
  pose proof (stp_shape p c t true [] [] (St p c t k) k) as H.
  destruct (pushes p c (St p c t k) k) eqn:P.
  - destruct H as (en & Eo & Es & Ei). rewrite Eo in I. destruct I as [<-|I].
    + rewrite Es. split; [lia|]. split; [exact P|]. split; [rewrite St_S; exact Eo|exact Ei].
    + destruct (IH e I) as (L & R0). split; [lia|exact R0].
  - rewrite H in I. destruct (IH e I) as (L & R0). split; [lia|exact R0].
Qed.
Lemma slot_ins : forall c k, k < N -> ins p c k (rf c) = ins p c k (rg_ (St p c T k)) /\
  ieval (ins p c k (rg_ (St p c T k))) (rf c) = ieval (ins p c k (rg_ (St p c T k))) (rg_ (St p c T k)).
Proof. intros. apply ins_final; [exact W|lia]. Qed.
Lemma ev_ins : forall c e, In e (outs (St p c T N)) ->
  ei e = ins p c (eslot e) (rf c) /\ executes (ei e) (rf c) = true /\ eslot e < N.
Proof.
  intros c e I. destruct (ev_pushed c T N e I) as (L & P & _ & Ei). destruct (slot_ins c (eslot e) L) as [E1 E2].
  rewrite E1. split; [exact Ei|]. split; [|exact L]. unfold pushes in P. apply andb_true_iff in P. destruct P as [P _].
  rewrite Ei. unfold executes, icond. rewrite E2. exact P.
Qed.

(* the parts of an access or guard evaluation are of no fence with one property *)
Definition guarded (i : instr) : bool := isacc i || match i with IFn FFull => true | _ => false end.
Lemma akind : forall c t k e, In e (outs (St p c t k)) -> guarded (ei e) = true ->
  forall i q, In i (parts_of e) -> nth_error t i = Some q -> atom (pkd q) = false.
Proof.
  intros c t k. induction k as [|k IH]; intros e I G i q Pi Hq; [destruct I|].
  unfold St in *. rewrite wrun_S in I. fold (St p c t k) in *.
  unfold stp, vstep, outs in I, IH. destruct (St p c t k) as [[r u] o]. cbn [snd] in IH.
  destruct (negb _); [exact (IH e I G i q Pi Hq)|].
  assert (Tk : forall s ox v j, take t c (s, ox) v = Some j -> (forall h, s = KF h -> h = FFull) ->
               nth_error t j = Some q -> atom (pkd q) = false \/ exists h, s = KF h /\ h <> FFull).
  { intros s ox v j H Ns Hj. destruct (take_spec _ _ _ _ _ H) as (q0 & H0 & _ & S & _). rewrite Hj in H0. injection H0 as <-.
    apply samesig_kcv in S. cbn [fst] in S.
    left. destruct (pkd q) as [| | | |g] eqn:Kq; try reflexivity. destruct s as [| | | |h]; cbn in S; try discriminate.
    apply fk_eqb_eq in S. subst h. rewrite (Ns g eq_refl). reflexivity. }
  assert (Tk' : forall s ox v j, take t c (s, ox) v = Some j -> (forall h, s = KF h -> h = FFull) ->
               nth_error t j = Some q -> atom (pkd q) = false).
  { intros s ox v j H Ns Hj. destruct (Tk s ox v j H Ns Hj) as [|(h & -> & Nh)]; auto. destruct Nh. apply Ns. reflexivity. }
  destruct (ins p c k r) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|] eqn:In_; cbn [snd] in I;
    try (destruct I as [<-|I]; [|exact (IH e I G i q Pi Hq)]); [| | | |exact (IH e I G i q Pi Hq)].
  - unfold parts_of in Pi. cbn [esp elp opt app] in Pi.
    destruct (take t c (KLd _, opT md) u) as [j|] eqn:E; [|destruct Pi]. destruct Pi as [<-|[]].
    apply (Tk' _ _ _ _ E); [intros; discriminate|exact Hq].
  - unfold parts_of in Pi. cbn [esp elp opt] in Pi. rewrite app_nil_r in Pi.
    destruct (take t c (KSt _ _, opT md) u) as [j|] eqn:E; [|destruct Pi]. destruct Pi as [<-|[]].
    apply (Tk' _ _ _ _ E); [intros; discriminate|exact Hq].
  - unfold parts_of in Pi. cbn [esp elp] in Pi.
    destruct (take t c (KCl _ _, opT md) u) as [j|] eqn:E; [|destruct Pi].
    destruct (storeof j 0 t) as [[s o0]|] eqn:S; cbn [opt app] in Pi.
    + destruct Pi as [<-|[<-|[]]].
      * destruct (storeof_spec _ _ _ _ _ S) as (a & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
        rewrite Hq in Ha. injection Ha as <-. rewrite Ka. reflexivity.
      * apply (Tk' _ _ _ _ E); [intros; discriminate|exact Hq].
    + destruct Pi as [<-|[]]. apply (Tk' _ _ _ _ E); [intros; discriminate|exact Hq].
  - cbn [ei guarded isacc orb] in G. destruct g; try discriminate G. unfold parts_of in Pi. cbn [esp elp opt] in Pi.
    rewrite app_nil_r in Pi. destruct (take t c (KF FFull, opT ty0) u) as [j|] eqn:E; [|destruct Pi]. destruct Pi as [<-|[]].
    apply (Tk' _ _ _ _ E); [intros h H; injection H as <-; reflexivity|exact Hq].
Qed.

Lemma earlier : forall c a b ia ib, In a (outs (St p c T N)) -> In b (outs (St p c T N)) -> eslot a < eslot b ->
  guarded (ei b) = true -> In ia (parts_of a) -> In ib (parts_of b) -> ia < ib.
Proof.
  intros c a b ia ib Ia Ib L G Pa Pb.
  assert (Lk : linked T) by exact (run_linked _ _ _ R).
  assert (Hq : exists q, nth_error T ib = Some q).
  { assert (ib < length T).
    { apply (used_lt c T N ib Lk). rewrite used_parts by exact Lk. apply in_flat_map. eauto. }
    destruct (nth_error T ib) eqn:E; eauto. apply nth_error_None in E. lia. }
  destruct Hq as (q & Hq). apply (time_order c a b ia ib q); auto. exact (akind c T N b Ib G ib q Pb Hq).
Qed.

(* two accesses of one context in programme order have a guard() between them, and its part between
   theirs *)
Lemma guard_between : forall c u v, actev c u -> actev c v -> isacc (ei u) = true -> isacc (ei v) = true ->
  eslot u < eslot v -> exists g q, nth_error T g = Some q /\ pkd q = KF FFull /\ pctx q = c /\
    (forall i, In i (parts_of u) -> i < g) /\ (forall j, In j (parts_of v) -> g < j).
Proof.
  intros c u v [Lc Iu] [_ Iv] Au Av L.
  destruct (ev_ins c u Iu) as (Eu & Xu & Nu). destruct (ev_ins c v Iv) as (Ev & Xv & Nv).
  rewrite Eu in Au, Xu. destruct (Fz c (eslot u) (rf c) Au Xu) as [_ (j & Lj & Gj & Nb)].
  assert (Jv : j < eslot v).
  { destruct (lt_dec j (eslot v)) as [Q|Q]; auto. exfalso.
    destruct (Nat.eq_dec j (eslot v)) as [E|E].
    - assert (H : ei v = IFn FFull) by (rewrite Ev, <- E; exact Gj). rewrite H in Av. discriminate.
    - apply (Nb (eslot v)); [lia|]. unfold evaluated. rewrite <- Ev. split; [exact Xv|].
      intros H. rewrite H in Av. discriminate. }
  assert (Gj' : ins p c j (rg_ (St p c T j)) = IFn FFull) by (rewrite <- (proj1 (slot_ins c j ltac:(lia))); exact Gj).
  assert (Pj : pushes p c (St p c T j) j = true) by (unfold pushes; rewrite Gj'; reflexivity).
  pose proof (stp_shape p c T true [] [] (St p c T j) j) as H. rewrite Pj in H. destruct H as (eg & Eg & Sg & Ig).
  rewrite <- St_S in Eg. rewrite Gj' in Ig.
  assert (IgN : In eg (outs (St p c T N))).
  { destruct (outs_ext c T (S j) N ltac:(lia)) as (l & El & _). rewrite El. apply in_or_app. right. rewrite Eg. left. reflexivity. }
  destruct (final_ev c eg IgN) as [Cg _]. unfold complete in Cg. rewrite Ig in Cg.
  destruct (esp eg) as [g|] eqn:Es; [|discriminate].
  destruct (ev_St c T N eg (run_linked _ _ _ R) IgN) as (_ & Hs & _). destruct (Hs g Es) as (q & Hq & Pq & _).
  assert (Kq : pkd q = KF FFull).
  { (* a guard takes a guard part *)
    pose proof Eg as E2. rewrite St_S in E2. unfold stp, vstep, outs in E2.
    pose proof Gj' as Gr. unfold rg_ in Gr.
    destruct (St p c T j) as [[r0 u0] o0]. cbn [fst snd] in *. rewrite Gr in E2. cbn in E2. injection E2 as E2.
    rewrite <- E2 in Es. cbn [esp] in Es. destruct (take_spec _ _ _ _ _ Es) as (q0 & H0 & _ & S & _).
    rewrite Hq in H0. injection H0 as <-. apply samesig_kcv in S; cbn [fst] in S; revert S; destruct (pkd q) as [| | | |h]; intros S; cbn in S; try discriminate.
    apply fk_eqb_eq in S. congruence. }
  exists g, q. split; [exact Hq|]. split; [exact Kq|]. split; [exact Pq|].
  assert (Pg : In g (parts_of eg)) by (unfold parts_of; rewrite Es; left; reflexivity).
  split.
  - intros i Pi. apply (earlier c u eg i g); auto; [rewrite Sg; exact Lj|rewrite Ig; reflexivity].
  - intros k Pk. apply (earlier c eg v g k); auto; [rewrite Sg; exact Jv|].
    unfold guarded. rewrite Av. reflexivity.
Qed.

(* ---------- programme order between accesses ---------- *)
Definition po : list (nat * nat) :=
  flat_map (fun a => flat_map (fun b => if Nat.eqb (actx a) (actx b) && Nat.ltb (aslot a) (aslot b)
                                        then [(aid a, aid b)] else []) A) A.
Lemma po_in : forall u v, In (u, v) po <->
  exists a b, In a A /\ In b A /\ aid a = u /\ aid b = v /\ actx a = actx b /\ aslot a < aslot b.
Proof.
  intros u v. unfold po. split.
  - intros H. apply in_flat_map in H. destruct H as (a & Ia & H). apply in_flat_map in H. destruct H as (b & Ib & H).
    destruct (Nat.eqb_spec (actx a) (actx b)); [|destruct H]. cbn [andb] in H.
    destruct (Nat.ltb_spec (aslot a) (aslot b)); [|destruct H]. destruct H as [H|[]]. injection H as <- <-.
    exists a, b. auto 10.
  - intros (a & b & Ia & Ib & <- & <- & E & L). apply in_flat_map. exists a. split; auto. apply in_flat_map. exists b.
    split; auto. rewrite (proj2 (Nat.eqb_eq _ _) E), (proj2 (Nat.ltb_lt _ _) L). left. reflexivity.
Qed.

(* the first part of an access is a part of its context *)
Lemma first_of : forall c e a, actev c e -> In a (mkacc T (K (length T)) c e) ->
  exists qa, nth_error T (aid a) = Some qa /\ pctx qa = c /\ aid a < length T.
Proof.
  intros c e a Ae Ma. assert (Lk : linked T) by exact (run_linked _ _ _ R).
  destruct (fields _ _ _ Ma) as (_ & Fd & _).
  assert (Ld : aid a < length T).
  { apply (used_lt c T N _ Lk). rewrite used_parts by exact Lk. apply in_flat_map. exists e.
    split; [apply Ae|apply first_part_in; exact Fd]. }
  destruct (nth_error T (aid a)) as [qd|] eqn:Hd; [|apply nth_error_None in Hd; lia].
  exists qd. split; auto. split; auto.
  destruct (ev_St c T N e Lk (proj2 Ae)) as (Hl & Hs' & _). unfold first_part in Fd.
  destruct (elp e) as [l|] eqn:El.
  - injection Fd as Fd. destruct (Hl l eq_refl) as (q' & H & P & _). rewrite Fd, Hd in H. injection H as <-. exact P.
  - destruct (Hs' _ Fd) as (q' & H & P & _). rewrite Hd in H. injection H as <-. exact P.
Qed.

(* one store part, one access *)
Lemma store_acc : forall a b x y s, In a A -> In b A -> In (x, s) (awrites a) -> In (y, s) (awrites b) -> a = b.
Proof.
  intros a b x y s Ia Ib Ja Jb.
  destruct (acc_of a Ia) as (u & Au & Ma). destruct (acc_of b Ib) as (v & Av & Mb).
  destruct (fields _ _ _ Ma) as (_ & Fa & _ & Sa & _ & Wa & _).
  destruct (fields _ _ _ Mb) as (_ & Fb & _ & Sb & _ & Wb & _).
  rewrite Wa in Ja. rewrite Wb in Jb.
  destruct (esp u) as [s1|] eqn:Eu; [|destruct Ja]. destruct (esp v) as [s2|] eqn:Ev; [|destruct Jb].
  apply in_map_iff in Ja, Jb. destruct Ja as (z & E1 & _), Jb as (z2 & E2 & _). injection E1 as _ ->. injection E2 as _ ->.
  assert (Lk : linked T) by exact (run_linked _ _ _ R).
  assert (C : actx a = actx b).
  { destruct (ev_St _ T N u Lk (proj2 Au)) as (_ & Hu & _). destruct (ev_St _ T N v Lk (proj2 Av)) as (_ & Hv & _).
    destruct (Hu s Eu) as (q1 & H1 & P1 & _). destruct (Hv s Ev) as (q2 & H2 & P2 & _). rewrite H1 in H2. injection H2 as <-. congruence. }
  rewrite <- C in Av, Mb.
  assert (u = v). { apply (one_eval (actx a) u v s (proj2 Au) (proj2 Av)); unfold parts_of; [rewrite Eu|rewrite Ev]; left; reflexivity. }
  subst v. apply (same_aid _ _ Wfa); auto. congruence.
Qed.
Lemma writer_any_of : forall a x s, In a A -> In (x, s) (awrites a) -> writer_any A s = Some (aid a).
Proof.
  intros a x s Ia J. unfold writer_any. destruct (find _ A) as [d|] eqn:F.
  - apply find_some in F. destruct F as [Id M]. apply memn_in in M. apply in_map_iff in M.
    destruct M as ((y, s') & E & J'). cbn in E. subst s'. rewrite (store_acc d a y x s Id Ia J' J). reflexivity.
  - pose proof (find_none _ _ F a Ia) as H1. cbn beta in H1.
    assert (M : memn s (map snd (awrites a)) = true) by (apply memn_in; apply in_map_iff; exists (x, s); auto).
    congruence.
Qed.

(* item 6, the write is of an earlier access of the same context *)
Lemma po_store : forall a b, In a A -> In b A -> actx a = actx b -> aslot a < aslot b -> awrites a <> [] ->
  In (aid a, aid b) (edges6 A).
Proof.
  intros a b Ia Ib Ec L Wa.
  destruct (acc_of a Ia) as (u & Au & Ma). destruct (acc_of b Ib) as (v & Av & Mb). rewrite <- Ec in Av, Mb.
  set (c := actx a) in *.
  destruct (fields _ _ _ Ma) as (Acu & Fu & _ & Su & _ & Wu & _).
  destruct (fields _ _ _ Mb) as (Acv & Fv & _ & Sv & _ & _ & Pv).
  destruct (esp u) as [s|] eqn:Es; [|rewrite Wu in Wa; congruence].
  rewrite Su, Sv in L.
  destruct (guard_between c u v Au Av Acu Acv L) as (g & q & Hg & Kg & Pg & Before & After).
  assert (Ps : In s (parts_of u)) by (unfold parts_of; rewrite Es; left; reflexivity).
  pose proof (Before s Ps) as Lsg. pose proof (After _ (first_part_in v _ Fv)) as Lgv.
  destruct (ev_St c T N u (run_linked _ _ _ R) (proj2 Au)) as (_ & Hs' & _). destruct (Hs' s Es) as (qs & Hs & Pqs & Wcs).
  specialize (Wcs Acu).
  assert (Ne : icells (ei u) <> []).
  { destruct (ev_ins c u (proj2 Au)) as (Ei & _ & _). rewrite Ei in Acu |- *. apply CF. exact Acu. }
  destruct (first_of c v b Av Mb) as (qv & Hv & Pqv & Lv).
  assert (In s (apre b)).
  { rewrite Pv. apply add_in. left.
    rewrite (atB_nth _ qv (length T) Hv Lv (le_n _)), Pqv.
    assert (H0 : In s (held (K g) c)).
    { rewrite <- Pqs. apply (proj1 (K_grows (S s) g Lsg)). apply held_store; auto. rewrite Wcs. exact Ne. }
    apply (proj2 (K_grows (S g) (aid b) Lgv)). rewrite <- Pg. apply (guard_binds g q Hg Kg). rewrite Pg. exact H0. }
  unfold edges6. apply in_flat_map. exists b. split; auto. apply in_flat_map. exists s. split; auto.
  destruct (icells (ei u)) as [|x xs] eqn:Ic; [congruence|].
  assert (J : In (x, s) (awrites a)) by (rewrite Wu; left; reflexivity).
  rewrite (writer_any_of a x s Ia J). destruct (Nat.eqb_spec (aid a) (aid b)) as [E|]; [|left; reflexivity].
  exfalso. pose proof (same_aid _ _ Wfa a b Ia Ib E) as Q. subst b.
  assert (v = u).
  { destruct (fields _ _ _ Mb) as (_ & Fv' & _). apply (one_eval c v u (aid a) (proj2 Av) (proj2 Au)); apply first_part_in; congruence. }
  subst v. lia.
Qed.

(* item 6, what an earlier load-only access stands after, the later one stands after too *)
Lemma po_load : forall a b y w, In a A -> In b A -> actx a = actx b -> aslot a < aslot b ->
  In y (apre a) -> writer_any A y = Some w -> In (w, aid b) (edges6 A).
Proof.
  intros a b y w Ia Ib Ec L Iy Wy.
  destruct (acc_of a Ia) as (u & Au & Ma). destruct (acc_of b Ib) as (v & Av & Mb). rewrite <- Ec in Av, Mb.
  set (c := actx a) in *.
  destruct (fields _ _ _ Ma) as (Acu & Fu & _ & Su & Ru & _ & Pu).
  destruct (fields _ _ _ Mb) as (Acv & Fv & _ & Sv & _ & _ & Pv).
  rewrite Su, Sv in L.
  destruct (guard_between c u v Au Av Acu Acv L) as (g & q & Hg & Kg & Pg & Before & After).
  pose proof (Before _ (first_part_in u _ Fu)) as Lug. pose proof (After _ (first_part_in v _ Fv)) as Lgv.
  assert (Lk : linked T) by exact (run_linked _ _ _ R).
  destruct (first_of c u a Au Ma) as (qa & Ha & Pa & La). destruct (first_of c v b Av Mb) as (qb & Hb & Pb & Lb).
  (* y was bound at a, or observed by a: either way it is older than the guard *)
  assert (Y : In y (bnd (K (aid b)) c) /\ y < g).
  { rewrite Pu in Iy. apply add_in in Iy. destruct Iy as [Iy|Iy].
    - rewrite (atB_nth _ qa (length T) Ha La (le_n _)), Pa in Iy. split.
      + apply (proj2 (K_grows (aid a) (aid b) ltac:(lia))). exact Iy.
      + destruct (K_below (aid a) ltac:(lia)) as (B & _). destruct (B c) as (_ & _ & Fb & _).
        rewrite Forall_forall in Fb. specialize (Fb y Iy). lia.
    - apply in_flat_map in Iy. destruct Iy as ((x, o) & Ix & Iy). cbn [snd] in Iy. destruct o as [y0|]; [|destruct Iy].
      assert (y0 = y).
      { match type of Iy with In _ (if ?b then _ else _) => destruct b end; [|destruct Iy]. destruct Iy as [E|[]]. exact E. }
      subst y0. clear Iy. rewrite Ru in Ix. destruct (elp u) as [l|] eqn:El; [|destruct Ix].
      destruct (ev_St c T N u Lk (proj2 Au)) as (Hl & _). destruct (Hl l El) as (ql & Hql & Pql & _).
      assert (Il : In l (parts_of u)) by (unfold parts_of; rewrite El; apply in_or_app; right; left; reflexivity).
      pose proof (Before l Il) as Llg. unfold partobs in Ix. rewrite Hql in Ix.
      destruct (run_obs_in l ql Hql x y Ix) as (Ly & xs & Kl & _).
      assert (H0 : In y (held (K g) c)).
      { rewrite <- Pql. apply (proj1 (K_grows (S l) g Llg)). apply (held_load l ql x y Hql); auto.
        destruct Kl as [(wl & E)|E]; eauto. }
      split; [|lia]. apply (proj2 (K_grows (S g) (aid b) Lgv)). rewrite <- Pg. apply (guard_binds g q Hg Kg).
      rewrite Pg. exact H0. }
  destruct Y as [Yb Lyg].
  unfold edges6. apply in_flat_map. exists b. split; auto. apply in_flat_map. exists y. split.
  { rewrite Pv. apply add_in. left. rewrite (atB_nth _ qb (length T) Hb Lb (le_n _)), Pb. exact Yb. }
  rewrite Wy. destruct (Nat.eqb_spec w (aid b)) as [E|]; [|left; reflexivity].
  (* y is not a write of b: it is older than the guard, b's parts are younger *)
  exfalso. unfold writer_any in Wy. destruct (find _ A) as [d|] eqn:F; [|discriminate]. injection Wy as Wy.
  apply find_some in F. destruct F as [Id M]. assert (d = b) by (apply (same_aid _ _ Wfa); auto; congruence). subst d.
  apply memn_in in M. apply in_map_iff in M. destruct M as ((z, s') & E' & J). cbn in E'. subst s'.
  destruct (fields _ _ _ Mb) as (_ & _ & _ & _ & _ & Wb & _). rewrite Wb in J.
  destruct (esp v) as [s2|] eqn:Es; [|destruct J]. apply in_map_iff in J. destruct J as (z2 & E2 & _). injection E2 as _ E2. subst s2.
  assert (Py : In y (parts_of v)) by (unfold parts_of; rewrite Es; left; reflexivity).
  pose proof (After y Py). lia.
Qed.

(* ---------- the common order and programme order have no cycle together ---------- *)
Definition com : list (nat * nat) := comedges (tcells A) A wo.
Definition writes (u : nat) : Prop := exists a, In a A /\ aid a = u /\ awrites a <> [].
Lemma writer_writes : forall x w u, writer A x w = Some u -> writes u.
Proof.
  intros x w u H. destruct (writer_spec A _ _ _ H) as (a & Ia & E & J). exists a. repeat split; auto.
  intros Q. rewrite Q in J. destruct J.
Qed.
Lemma writer_any_writes : forall w u, writer_any A w = Some u -> writes u.
Proof.
  intros w u H. unfold writer_any in H. destruct (find _ A) as [a|] eqn:F; [|discriminate]. injection H as <-.
  apply find_some in F. destruct F as [Ia M]. exists a. repeat split; auto. intros Q. rewrite Q in M. discriminate.
Qed.
(* into an access that stores nothing only item 6 leads *)
Lemma into_load : forall u v, In (u, v) com ->
  writes v \/ exists a y, In a A /\ aid a = v /\ In y (apre a) /\ writer_any A y = Some u.
Proof.
  intros u v H. unfold com, comedges in H. apply in_app_iff in H. destruct H as [H|H].
  - apply in_flat_map in H. destruct H as (x & _ & H). apply in_app_iff in H. destruct H as [H|H].
    + destruct (chain_inv A _ _ _ _ H) as (o1 & a & b & o2 & _ & _ & Hb). left. eapply writer_writes; eauto.
    + apply in_flat_map in H. destruct H as (a & _ & H). unfold fr in H. destruct (negb _); [destruct H|].
      destruct (nextw _ _) as [s0|]; [|destruct H]. destruct (writer A x s0) as [w|] eqn:E; [|destruct H].
      destruct (Nat.eqb w (aid a)); [destruct H|]. destruct H as [H|[]]. injection H as <- <-. left. eapply writer_writes; eauto.
  - right. unfold edges6 in H. apply in_flat_map in H. destruct H as (a & Ia & H). apply in_flat_map in H.
    destruct H as (y & Iy & H). destruct (writer_any A y) as [w|] eqn:E; [|destruct H].
    destruct (Nat.eqb w (aid a)); [destruct H|]. destruct H as [H|[]]. injection H as <- <-. exists a, y. auto.
Qed.
Lemma e6_com : forall u v, In (u, v) (edges6 A) -> In (u, v) com.
Proof. intros. unfold com, comedges. apply in_or_app. right. exact H. Qed.
Lemma writes_dec : forall u, writes u \/ ~ writes u.
Proof.
  intros u. destruct (existsb (fun a => Nat.eqb (aid a) u && negb (Nat.eqb (length (awrites a)) 0)) A) eqn:E.
  - left. apply existsb_exists in E. destruct E as (a & Ia & E). apply andb_true_iff in E. destruct E as [E1 E2].
    apply Nat.eqb_eq in E1. exists a. repeat split; auto. intros Q. rewrite Q in E2. discriminate.
  - right. intros (a & Ia & Eu & Wa).
    assert (T0 : existsb (fun a => Nat.eqb (aid a) u && negb (Nat.eqb (length (awrites a)) 0)) A = true).
    { apply existsb_exists. exists a. split; auto. rewrite (proj2 (Nat.eqb_eq _ _) Eu).
      destruct (awrites a); [congruence|reflexivity]. }
    congruence.
Qed.

Definition Rl : list (nat * nat) := com ++ po.
Lemma from_write : forall w b, writes w -> clos_trans nat (erel Rl) w b -> clos_trans nat (erel com) w b.
Proof.
  intros w b Ww H. apply clos_trans_tn1 in H.
  assert (Step : forall y z, erel Rl y z -> (y = w \/ clos_trans nat (erel com) w y) -> clos_trans nat (erel com) w z).
  { intros y z E Hy. unfold erel, Rl in E. apply in_app_iff in E. destruct E as [E|E].
    - destruct Hy as [->|Hy]; [apply t_step; exact E|]. eapply t_trans; [exact Hy|apply t_step; exact E].
    - apply po_in in E. destruct E as (a & d & Ia & Id & <- & <- & Ec & L).
      destruct (writes_dec (aid a)) as [Wa|Wa].
      + assert (Ne : awrites a <> []).
        { destruct Wa as (a' & Ia' & E' & N'). rewrite <- (same_aid _ _ Wfa a' a Ia' Ia E'). exact N'. }
        pose proof (e6_com _ _ (po_store a d Ia Id Ec L Ne)) as E6.
        destruct Hy as [<-|Hy]; [apply t_step; exact E6|]. eapply t_trans; [exact Hy|apply t_step; exact E6].
      + destruct Hy as [Q|Hy]; [destruct Wa; rewrite Q; exact Ww|].
        apply clos_trans_tn1 in Hy.
        assert (Last : exists z0, erel com z0 (aid a) /\ (z0 = w \/ clos_trans nat (erel com) w z0)).
        { inversion Hy as [E0|z0 ? E0 H0]; subst.
          - exists w. auto.
          - exists z0. split; auto. right. apply clos_tn1_trans. exact H0. }
        destruct Last as (z0 & E0 & P0). destruct (into_load _ _ E0) as [Q|(a' & y' & Ia' & Ea & Iy & Wy)]; [contradiction|].
        assert (a' = a) by (apply (same_aid _ _ Wfa); auto). subst a'.
        pose proof (e6_com _ _ (po_load a d y' z0 Ia Id Ec L Iy Wy)) as E6.
        destruct P0 as [->|P0]; [apply t_step; exact E6|]. eapply t_trans; [exact P0|apply t_step; exact E6]. }
  induction H as [z E|y z E _ IH].
  - exact (Step w z E (or_introl eq_refl)).
  - exact (Step y z E (or_intror IH)).
Qed.
Definition slot_lt (a b : nat) : Prop :=
  exists x y, In x A /\ In y A /\ aid x = a /\ aid y = b /\ actx x = actx y /\ aslot x < aslot y.
Lemma either : forall a b, clos_trans nat (erel Rl) a b ->
  slot_lt a b \/ exists w, writes w /\ (a = w \/ clos_trans nat (erel Rl) a w) /\ (w = b \/ clos_trans nat (erel Rl) w b).
Proof.
  intros a b H. induction H as [a b E|a b d H1 IH1 H2 IH2].
  - pose proof E as E0. unfold erel, Rl in E. apply in_app_iff in E. destruct E as [E|E].
    + right. destruct (into_load _ _ E) as [Wb|(x & y & _ & _ & _ & Wy)].
      * exists b. split; auto. split; [right; apply t_step; exact E0|auto].
      * exists a. split; [eapply writer_any_writes; eauto|]. split; [auto|right; apply t_step; exact E0].
    + left. apply po_in in E. exact E.
  - destruct IH1 as [L1|(w & Ww & P & Q)].
    + destruct IH2 as [L2|(w & Ww & P & Q)].
      * left. destruct L1 as (x & y & Ix & Iy & Ex & Ey & C1 & S1). destruct L2 as (x2 & y2 & Ix2 & Iy2 & Ex2 & Ey2 & C2 & S2).
        assert (x2 = y) by (apply (same_aid _ _ Wfa); auto; congruence). subst x2.
        exists x, y2. repeat split; auto; [congruence|lia].
      * right. exists w. split; auto. split; auto. right.
        destruct P as [<-|P]; [exact H1|eapply t_trans; eauto].
    + right. exists w. split; auto. split; auto. right. destruct Q as [->|Q]; [exact H2|eapply t_trans; eauto].
Qed.
Lemma Rl_acyclic : acyclic Rl.
Proof.
  intros a H. destruct (either a a H) as [(x & y & Ix & Iy & Ex & Ey & _ & L)|(w & Ww & P & Q)].
  - assert (x = y) by (apply (same_aid _ _ Wfa); auto; congruence). subst y. lia.
  - assert (C : clos_trans nat (erel Rl) w w).
    { destruct Q as [->|Q], P as [E|P].
      - subst. exact H.
      - eapply t_trans; [exact H|exact P].
      - subst a. exact H.
      - eapply t_trans; [exact Q|exact P]. }
    apply from_write in C; auto. destruct Ord as (_ & _ & _ & _ & Ac). exact (Ac w C).
Qed.

(* ---------- one linear order ---------- *)
Lemma line : exists La : list acc, NoDup La /\ (forall a, In a La <-> In a A) /\
  forall a b, In a A -> In b A -> In (aid a, aid b) Rl -> before La a b.
Proof.
  destruct (topo Rl Rl_acyclic (length (map aid A)) (map aid A) (le_n _) (wf_ids _ _ Wfa)) as (o & No & Io & Po).
  set (g := fun u => filter (fun a => Nat.eqb (aid a) u) A).
  assert (Ig : forall u a, In a (g u) <-> In a A /\ aid a = u).
  { intros u a. unfold g. rewrite filter_In, Nat.eqb_eq. tauto. }
  assert (Ng : forall u, NoDup (g u)).
  { intros u. apply NoDup_filter. exact (NoDup_map_inv _ _ (wf_ids _ _ Wfa)). }
  exists (flat_map g o). split; [|split].
  - clear Po Io. induction No as [|u o Nu No IH]; [constructor|]. cbn [flat_map]. apply NoDup_app; auto.
    intros a I J. apply Ig in I. apply in_flat_map in J. destruct J as (v & Iv & J). apply Ig in J.
    apply Nu. destruct I, J. congruence.
  - intros a. rewrite in_flat_map. split.
    + intros (u & _ & I). apply Ig in I. tauto.
    + intros I. exists (aid a). split; [apply Io; apply in_map; exact I|apply Ig; auto].
  - intros a b Ia Ib E.
    assert (B : before o (aid a) (aid b)) by (apply Po; auto using in_map).
    destruct B as (l1 & l2 & l3 & Eo).
    assert (Pa : In a (g (aid a))) by (apply Ig; auto). assert (Pb : In b (g (aid b))) by (apply Ig; auto).
    apply in_split in Pa, Pb. destruct Pa as (a1 & a2 & Ea), Pb as (b1 & b2 & Eb).
    exists (flat_map g l1 ++ a1), (a2 ++ flat_map g l2 ++ b1), (b2 ++ flat_map g l3).
    rewrite Eo, !flat_map_app. cbn [flat_map]. rewrite flat_map_app. cbn [flat_map]. rewrite Ea, Eb.
    repeat (rewrite <- app_assoc; cbn [app]). reflexivity.
Qed.

(* ---------- memory along the line ---------- *)
Definition updm (m : cell -> val) (a : acc) : cell -> val :=
  fun x => match find (fun w => Nat.eqb (fst w) x) (awrites a) with Some w => wval T (snd w) x | None => m x end.
Definition M (l : list acc) : cell -> val := fold_left updm l init.
Lemma M_snoc : forall l a, M (l ++ [a]) = updm (M l) a.
Proof. intros. unfold M. rewrite fold_left_app. reflexivity. Qed.
Definition wr (a : acc) (x : cell) (s : wid) : Prop := In (x, s) (awrites a).
Lemma M_cases : forall l x, (forall a, In a l -> In a A) ->
  (M l x = init x /\ forall b s, In b l -> ~ wr b x s) \/
  (exists k1 b k2 s, l = k1 ++ b :: k2 /\ wr b x s /\ (forall c s', In c k2 -> ~ wr c x s') /\ M l x = wval T s x).
Proof.
  intros l x. induction l as [|a l IH] using rev_ind; intros Sub.
  - left. split; [reflexivity|]. intros b s [].
  - rewrite M_snoc. unfold updm.
    destruct (find (fun w => Nat.eqb (fst w) x) (awrites a)) as [[y s]|] eqn:F.
    + apply find_some in F. destruct F as [I E]. cbn in E. apply Nat.eqb_eq in E. subst y.
      right. exists l, a, [], s. repeat split; auto.
    + assert (Na : forall s, ~ wr a x s).
      { intros s I. pose proof (find_none _ _ F _ I) as H. cbn in H. rewrite Nat.eqb_refl in H. discriminate. }
      destruct IH as [[E H]|(k1 & b & k2 & s & El & Wb & H & E)].
      * intros b I. apply Sub. apply in_or_app. auto.
      * left. split; [exact E|]. intros b s I. apply in_app_iff in I. destruct I as [I|[<-|[]]]; auto.
      * right. exists k1, b, (k2 ++ [a]), s. rewrite El, <- app_assoc. repeat split; auto.
        intros c s' I. apply in_app_iff in I. destruct I as [I|[<-|[]]]; auto. rewrite <- El. exact E.
Qed.

Section Line.
Variable La : list acc.
Hypotheses (Nd : NoDup La) (In_ : forall a, In a La <-> In a A).
Hypothesis Ed : forall a b, In a A -> In b A -> In (aid a, aid b) Rl -> before La a b.

Lemma path_before : forall u v, clos_trans nat (erel Rl) u v -> forall a b, In a A -> In b A -> aid a = u -> aid b = v ->
  before La a b.
Proof.
  assert (Ends : forall u v, erel Rl u v -> (exists a, In a A /\ aid a = u) /\ (exists b, In b A /\ aid b = v)).
  { intros u v E. unfold erel, Rl in E. apply in_app_iff in E. destruct E as [E|E].
    - unfold com, comedges in E. apply in_app_iff in E.
      assert (Wr : forall z, writes z -> exists a, In a A /\ aid a = z) by (intros z (a & Ia & Ez & _); eauto).
      assert (Wx : forall x w z, writer A x w = Some z -> exists a, In a A /\ aid a = z)
        by (intros; apply Wr; eapply writer_writes; eauto).
      destruct E as [E|E].
      + apply in_flat_map in E. destruct E as (x & _ & E). apply in_app_iff in E. destruct E as [E|E].
        * destruct (chain_inv A _ _ _ _ E) as (o1 & a & b & o2 & _ & Ha & Hb). split; eauto.
        * apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia. unfold fr in E.
          destruct (negb _); [destruct E|]. destruct (nextw _ _) as [s0|]; [|destruct E].
          destruct (writer A x s0) as [w|] eqn:H; [|destruct E]. destruct (Nat.eqb w (aid a)); [destruct E|].
          destruct E as [E|[]]. injection E as <- <-. split; [exists a; tauto|eauto].
      + unfold edges6 in E. apply in_flat_map in E. destruct E as (a & Ia & E). apply in_flat_map in E.
        destruct E as (y & _ & E). destruct (writer_any A y) as [w|] eqn:H; [|destruct E].
        destruct (Nat.eqb w (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
        split; [apply Wr; eapply writer_any_writes; eauto|eauto].
    - apply po_in in E. destruct E as (a & b & Ia & Ib & Ea & Eb & _). split; [exists a|exists b]; auto. }
  intros u v H. induction H as [u v E|u v w H1 IH1 H2 IH2]; intros a b Ia Ib Ea Eb.
  - apply Ed; auto. subst. exact E.
  - assert (Md : exists m, In m A /\ aid m = v).
    { clear - H1 Ends. induction H1 as [x y E|x y z _ _ _ IH]; [apply (Ends _ _ E)|exact IH]. }
    destruct Md as (m & Im & Em). eapply before_trans; [exact Nd|apply (IH1 a m)|apply (IH2 m b)]; auto.
Qed.
Lemma com_before : forall x, In x (tcells A) -> forall u v, clos_trans nat (erel (chain A x (wo x))) u v ->
  forall a b, In a A -> In b A -> aid a = u -> aid b = v -> before La a b.
Proof.
  intros x Ix u v H. apply path_before. induction H as [u v E|u v w _ IH1 _ IH2]; [|eapply t_trans; eauto].
  apply t_step. unfold erel, Rl, com, comedges. apply in_or_app. left. apply in_or_app. left.
  apply in_flat_map. exists x. split; auto. apply in_or_app. left. exact E.
Qed.
Lemma irr : forall a b, before La a b -> before La b a -> False.
Proof. intros a b P Q. exact (before_irrefl _ _ a Nd (before_trans _ _ _ _ _ Nd P Q)). Qed.
Lemma after_in : forall k1 b k2 c, La = k1 ++ b :: k2 -> before La b c -> In c k2.
Proof.
  intros k1 b k2 c E (l1 & l2 & l3 & E2).
  assert (N1 : ~ In b k1).
  { pose proof Nd as H. rewrite E in H. apply NoDup_remove_2 in H. intros I. apply H. apply in_or_app. auto. }
  assert (N2 : ~ In b l1).
  { pose proof Nd as H. rewrite E2 in H. apply NoDup_remove_2 in H. intros I. apply H. apply in_or_app. auto. }
  assert (Q : k2 = l2 ++ c :: l3).
  { rewrite E in E2. clear - E2 N1 N2. revert l1 E2 N2. induction k1 as [|h k1 IH]; intros [|h' l1] E N2; cbn in *.
    - injection E as E. exact E.
    - injection E as -> _. destruct N2. left. reflexivity.
    - injection E as -> _. destruct N1. left. reflexivity.
    - injection E as _ E. apply (IH (fun I => N1 (or_intror I)) l1 E). intros I. apply N2. right. exact I. }
  rewrite Q. apply in_or_app. right. left. reflexivity.
Qed.
Lemma split_before : forall l1 a l2 b, La = l1 ++ a :: l2 -> In b l1 -> before La b a.
Proof.
  intros l1 a l2 b E I. apply in_split in I. destruct I as (p1 & p2 & ->). exists p1, p2, l2.
  rewrite E, <- app_assoc. reflexivity.
Qed.

Lemma cell_in : forall a x, In a A -> reads a x -> In x (tcells A).
Proof. intros. eapply wf_rc; eauto. Qed.
Lemma cellw_in : forall a x s, In a A -> wr a x s -> In x (tcells A).
Proof. intros. eapply wf_wc; eauto. Qed.

(* a load stands after what it observes *)
Lemma obs_before : forall a x w b, In a A -> In b A -> reads a x -> obsat (areads a) x = Some w -> wr b x w ->
  before La b a.
Proof.
  intros a x w b Ia Ib Rd Ob Wb. pose proof (cell_in a x Ia Rd) as Ix.
  assert (Hw : writer A x w = Some (aid b)) by (exact (writer_uniq _ _ Wfa x w b Ib Wb)).
  pose proof (obs_not_self _ _ Wfa wo Ord x Ix a w (aid b) Ia Rd Ob Hw) as Ns.
  apply Ed; auto. unfold Rl. apply in_or_app.
  destruct (Nat.eq_dec (actx b) (actx a)) as [Ec|Ec].
  - destruct (acc_of a Ia) as (u & Au & Ma). destruct (acc_of b Ib) as (v & Av & Mb). rewrite Ec in Av, Mb.
    destruct (fields _ _ _ Ma) as (_ & Fu & _ & Su & _). destruct (fields _ _ _ Mb) as (_ & Fv & _ & Sv & _).
    destruct (lt_eq_lt_dec (aslot b) (aslot a)) as [[L|E]|L].
    + right. apply po_in. exists b, a. auto 10.
    + exfalso. assert (v = u) by (apply (outs_one (actx a) T N); [apply Av|apply Au|congruence]). subst v.
      apply Ns. congruence.
    + exfalso. destruct Ord as (_ & _ & _ & Acy & _). apply (Acy x Ix (aid a)).
      apply t_trans with (aid b); apply t_step; unfold erel, celledges; rewrite !in_app_iff.
      * do 3 right. left. apply in_flat_map. exists a.
        assert (Oa : oncell x a = true) by (apply reads_oncell; exact Rd).
        assert (Ob_ : oncell x b = true) by (eapply writes_oncell; exact Wb).
        split; [apply filter_In; auto|]. apply in_flat_map. exists b. split; [apply filter_In; auto|].
        rewrite (proj2 (Nat.eqb_eq _ _) (eq_sym Ec)), (proj2 (Nat.ltb_lt _ _) L). left. reflexivity.
      * do 2 right. left. apply in_flat_map. exists a.
        split; [apply filter_In; split; auto; apply reads_oncell; exact Rd|]. rewrite Ob, Hw.
        destruct (Nat.eqb_spec (aid b) (aid a)); [congruence|]. left. reflexivity.
  - left. apply e6_com. unfold edges6. apply in_flat_map. exists a. split; auto. apply in_flat_map. exists w.
    split.
    + destruct (acc_of a Ia) as (u & Au & Ma). destruct (acc_of b Ib) as (v & Av & Mb).
      destruct (fields _ _ _ Ma) as (_ & _ & _ & _ & _ & _ & Pa). destruct (fields _ _ _ Mb) as (_ & _ & _ & _ & _ & Wv & _).
      rewrite Pa. apply add_in. right. apply in_flat_map. exists (x, Some w).
      split. { apply obsat_in. exact Ob. }
      cbn [snd]. assert (Ow : own T (actx a) w = false).
      { unfold wr in Wb. rewrite Wv in Wb. destruct (esp v) as [s|] eqn:Es; [|destruct Wb].
        apply in_map_iff in Wb. destruct Wb as (z & E & _). injection E as _ ->.
        destruct (ev_St _ T N v (run_linked _ _ _ R) (proj2 Av)) as (_ & Hs & _). destruct (Hs w Es) as (q & Hq & Pq & _).
        unfold own. rewrite Hq. apply Nat.eqb_neq. congruence. }
      rewrite Ow. cbn [negb orb]. left. reflexivity.
    + rewrite (writer_any_of b x w Ib Wb). destruct (Nat.eqb_spec (aid b) (aid a)); [congruence|]. left. reflexivity.
Qed.

(* and no write of the cell stands between *)
Lemma reads_last : forall l1 a l2 x, La = l1 ++ a :: l2 -> reads a x -> M l1 x = osym T (areads a) x.
Proof.
  intros l1 a l2 x E Rd.
  assert (Ia : In a A) by (apply In_; rewrite E; apply in_or_app; right; left; reflexivity).
  assert (Sub : forall b, In b l1 -> In b A) by (intros b I; apply In_; rewrite E; apply in_or_app; auto).
  pose proof (cell_in a x Ia Rd) as Ix.
  assert (Na : ~ In a l1).
  { pose proof Nd as H. rewrite E in H. apply NoDup_remove_2 in H. intros I. apply H. apply in_or_app. auto. }
  assert (Fr_ : forall s0 ws d, nextw (wo x) (obsat (areads a) x) = Some s0 -> writer A x s0 = Some ws -> In d A -> aid d = ws ->
                ws <> aid a -> before La a d).
  { intros s0 ws d Nx Hs Id Ed_ Ne. apply Ed; auto. unfold Rl, com, comedges. apply in_or_app. left.
    apply in_or_app. left. apply in_flat_map. exists x. split; auto. apply in_or_app. right. apply in_flat_map.
    exists a. split; [apply filter_In; split; auto; apply reads_oncell; exact Rd|]. unfold fr.
    assert (Mr : memn x (map fst (areads a)) = true) by (apply memn_in; exact Rd).
    rewrite Mr. cbn [negb]. rewrite Nx, Hs. destruct (Nat.eqb_spec ws (aid a)); [congruence|]. left. rewrite Ed_. reflexivity. }
  (* what follows the observed write stands after a *)
  assert (After : forall w b s, wr b x s -> In b l1 -> In s (wo x) ->
            (match obsat (areads a) x with None => True | Some w0 => before (wo x) w0 w end) -> w = s -> False).
  { intros w b s Wb Ib Is Bf ->. pose proof (Sub b Ib) as IbA.
    assert (Hs : writer A x s = Some (aid b)) by (exact (writer_uniq _ _ Wfa x s b IbA Wb)).
    destruct (next_reaches _ _ wo Ord x Ix (obsat (areads a) x) s (aid b) Is Bf Hs) as (s0 & ws & Nx & Hw & Reach).
    pose proof (split_before l1 a l2 b E Ib) as Bba.
    destruct (writer_spec A _ _ _ Hw) as (d & Id & Ed_ & _).
    assert (Db : ws = aid b \/ before La d b).
    { destruct Reach as [Q|P]; [auto|right]. exact (com_before x Ix _ _ P d b Id IbA Ed_ eq_refl). }
    destruct (Nat.eq_dec ws (aid a)) as [Q|Q].
    - assert (d = a) by (apply (same_aid _ _ Wfa); auto; congruence). subst d.
      destruct Db as [K|K].
      + assert (b = a) by (apply (same_aid _ _ Wfa); auto; congruence). subst b. exact (Na Ib).
      + exact (irr _ _ Bba K).
    - pose proof (Fr_ s0 ws d Nx Hw Id Ed_ Q) as Bad. destruct Db as [K|K].
      + assert (d = b) by (apply (same_aid _ _ Wfa); auto; congruence). subst d. exact (irr _ _ Bba Bad).
      + exact (irr _ _ Bba (before_trans _ _ _ _ _ Nd Bad K)). }
  assert (InWo : forall b s, In b A -> wr b x s -> In s (wo x)).
  { intros b s Ib Wb. apply (wo_in _ _ wo Ord x Ix). apply in_writes_on. eauto. }
  unfold osym. destruct (obsat (areads a) x) as [w0|] eqn:Ob.
  - pose proof (wf_obs _ _ Wfa a x w0 Ia Rd Ob) as Wn. apply in_writes_on in Wn. destruct Wn as (b0 & Ib0 & Wb0).
    pose proof (obs_before a x w0 b0 Ia Ib0 Rd Ob Wb0) as B0.
    assert (I0 : In b0 l1).
    { assert (H : In b0 La) by (apply In_; exact Ib0). rewrite E in H. apply in_app_iff in H.
      destruct H as [H|[H|H]]; auto.
      - subst b0. destruct (before_irrefl _ _ _ Nd B0).
      - exfalso. apply in_split in H. destruct H as (p1 & p2 & H).
        apply (irr _ _ B0). exists l1, p1, p2. rewrite E, H. reflexivity. }
    destruct (M_cases l1 x Sub) as [[_ H]|(k1 & b & k2 & s & El & Wb & Last & Em)]; [destruct (H b0 w0 I0 Wb0)|].
    rewrite Em. destruct (Nat.eq_dec s w0) as [->|Ne]; [reflexivity|]. exfalso.
    assert (Ib : In b l1) by (rewrite El; apply in_or_app; right; left; reflexivity). pose proof (Sub b Ib) as IbA.
    destruct (chain_total _ _ wo Ord x Ix w0 s (aid b0) (aid b) (InWo _ _ Ib0 Wb0) (InWo _ _ IbA Wb)
                (writer_uniq _ _ Wfa x w0 b0 Ib0 Wb0) (writer_uniq _ _ Wfa x s b IbA Wb) ltac:(congruence))
      as [[Bw _]|[_ P]].
    + exact (After s b s Wb Ib (InWo _ _ IbA Wb) Bw eq_refl).
    + pose proof (com_before x Ix _ _ P b b0 IbA Ib0 eq_refl eq_refl) as Q.
      assert (Ela : La = k1 ++ b :: (k2 ++ a :: l2)) by (rewrite E, El, <- app_assoc; reflexivity).
      pose proof (after_in _ _ _ _ Ela Q) as H. apply in_app_iff in H. destruct H as [H|[H|H]].
      * exact (Last b0 w0 H Wb0).
      * subst b0. exact (Na I0).
      * apply (irr _ _ B0). apply in_split in H. destruct H as (p1 & p2 & H).
        exists l1, p1, p2. rewrite E, H. reflexivity.
  - destruct (M_cases l1 x Sub) as [[Em _]|(k1 & b & k2 & s & El & Wb & Last & Em)]; [exact Em|]. exfalso.
    assert (Ib : In b l1) by (rewrite El; apply in_or_app; right; left; reflexivity). pose proof (Sub b Ib) as IbA.
    exact (After s b s Wb Ib (InWo _ _ IbA Wb) I eq_refl).
Qed.

(* the last write of each cell order is the last along the line *)
Lemma last_write : forall x, M La x = outmem T wo x.
Proof.
  intros x. assert (Sub : forall a, In a La -> In a A) by (intros a; apply In_).
  unfold outmem. destruct (M_cases La x Sub) as [[Em H]|(k1 & b & k2 & s & El & Wb & Last & Em)]; rewrite Em.
  - destruct (rev (wo x)) as [|z r] eqn:Er; [reflexivity|]. exfalso.
    assert (Iz : In z (wo x)) by (apply in_rev; rewrite Er; left; reflexivity).
    destruct (in_dec Nat.eq_dec x (tcells A)) as [Ix|Ix].
    + apply (wo_in _ _ wo Ord x Ix) in Iz. apply in_writes_on in Iz. destruct Iz as (b & Ib & Wb).
      exact (H b z (proj2 (In_ b) Ib) Wb).
    + destruct Ord as (O0 & _). rewrite (O0 x Ix) in Iz. destruct Iz.
  - assert (Ib : In b A) by (apply Sub; rewrite El; apply in_or_app; right; left; reflexivity).
    pose proof (cellw_in b x s Ib Wb) as Ix.
    assert (Is : In s (wo x)). { apply (wo_in _ _ wo Ord x Ix). apply in_writes_on. eauto. }
    destruct (rev (wo x)) as [|z r] eqn:Er.
    { apply in_rev in Is. rewrite Er in Is. destruct Is. }
    destruct (Nat.eq_dec s z) as [->|Ne]; [reflexivity|]. exfalso.
    assert (Ew : wo x = rev r ++ [z]) by (rewrite <- (rev_involutive (wo x)), Er; reflexivity).
    assert (Iz : In z (wo x)) by (rewrite Ew; apply in_or_app; right; left; reflexivity).
    pose proof Iz as Iz'. apply (wo_in _ _ wo Ord x Ix) in Iz'. apply in_writes_on in Iz'. destruct Iz' as (d & Id & Wd).
    destruct (chain_total _ _ wo Ord x Ix s z (aid b) (aid d) Is Iz (writer_uniq _ _ Wfa x s b Ib Wb)
                (writer_uniq _ _ Wfa x z d Id Wd) Ne) as [[_ P]|[Bw _]].
    + pose proof (com_before x Ix _ _ P b d Ib Id eq_refl eq_refl) as Q.
      exact (Last d z (after_in _ _ _ _ El Q) Wd).
    + (* z is last, so nothing follows it *)
      pose proof (wo_nodup _ _ wo Ord x Ix) as N0. destruct Bw as (p1 & p2 & p3 & Q). rewrite Ew in N0, Q.
      assert (Nz : ~ In z (rev r)).
      { apply NoDup_remove_2 in N0. rewrite app_nil_r in N0. exact N0. }
      destruct (exists_last (l := p2 ++ s :: p3)) as (q_ & last_ & Es). { destruct p2; discriminate. }
      rewrite Es in Q.
      assert (Q2 : rev r ++ [z] = (p1 ++ z :: q_) ++ [last_]) by (rewrite Q, <- app_assoc; reflexivity).
      apply app_inj_tail in Q2. destruct Q2 as [Q2 _]. apply Nz. rewrite Q2. apply in_or_app. right. left. reflexivity.
Qed.
End Line.

(* ---------- what the finished walk left at a slot ---------- *)
Lemma load_cells : forall q ql xs, nth_error T q = Some ql -> (pkd ql = KLd xs \/ exists w, pkd ql = KCl xs w) ->
  map fst (pobs ql) = xs.
Proof.
  intros q ql xs Hq K_. destruct (firstn_snoc q ql Hq) as (E1 & E2 & Ln).
  assert (Rn : run p N (firstn q T ++ [ql])).
  { apply (run_prefix p N _ (skipn (S q) T)). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
  apply run_inv in Rn. destruct Rn as [_ (_ & Sh & _)]. unfold shape_okb in Sh.
  assert (O : obs_okb (firstn q T) xs (pobs ql) = true).
  { destruct K_ as [E|(w & E)]; rewrite E in Sh; exact Sh. }
  unfold obs_okb in O. apply andb_true_iff in O. apply lst_eqb_eq. apply O.
Qed.

(* the values of the evaluation at a slot *)
Definition ev_vals (c : nat) (e : ev) : Prop :=
  let k := eslot e in let i := ins p c k (rf c) in
  match i with
  | ILd _ _ _ => rf c k = enc (esym e) /\ esp e = None /\
      exists q ql, elp e = Some q /\ nth_error T q = Some ql /\ pkd ql = KLd (icells i) /\
        esym e = map (osym T (partobs T q)) (icells i)
  | ISt _ _ _ v => elp e = None /\
      exists s qs, esp e = Some s /\ nth_error T s = Some qs /\
        pkd qs = KSt (icells i) (projs (length (icells i)) (v (rf c)))
  | ICas _ _ _ ex nw => rf c k = vd (eok e) (enc (esym e)) /\ eexp e = projs (length (icells i)) (ex (rf c)) /\
      evs e = projs (length (icells i)) (nw (rf c)) /\
      (exists q, elp e = Some q /\ esym e = map (osym T (partobs T q)) (icells i)) /\
      (forall s, esp e = Some s -> exists qs vs l, nth_error T s = Some qs /\ pkd qs = KCs (icells i) vs l (eok e)) /\
      (eok e = true -> esp e <> None)
  | _ => True
  end.
Lemma outs_vals : forall c e, In e (outs (St p c T N)) -> ev_vals c e.
Proof.
  intros c e I. destruct (ev_pushed c T N e I) as (L & P & Eo & Ei). destruct (final_ev c e I) as [Cm Cs].
  destruct (slot_ins c (eslot e) L) as [E1 E2]. unfold ev_vals. rewrite E1.
  assert (Rg : rf c (eslot e) = rg_ (St p c T (S (eslot e))) (eslot e)) by (apply rg_stable; exact L).
  rewrite St_S in Eo, Rg. unfold stp, vstep, outs, rg_ in Eo, Rg, E1, E2, Ei, P |- *. unfold pushes, rg_ in P.
  destruct (St p c T (eslot e)) as [[r0 u0] o0]. cbn [fst snd] in *.
  apply andb_true_iff in P. destruct P as [X _]. rewrite X in Eo, Rg. cbn [negb] in Eo, Rg.
  destruct (ins p c (eslot e) r0) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|] eqn:In_; try exact Logic.I;
    cbn [snd fst] in Eo, Rg; injection Eo as Ee; unfold complete in Cm; rewrite Ei in Cm, Cs.
  - cbn [icells]. assert (Lp : elp e = take T c (KLd (dd xs), opT md) u0) by (rewrite <- Ee; reflexivity).
    destruct (take T c (KLd (dd xs), opT md) u0) as [q|] eqn:Tk; [|rewrite Lp in Cm; discriminate].
    assert (Sy : esym e = map (osym T (partobs T q)) (dd xs)) by (rewrite <- Ee; cbn [esym]; reflexivity).
    split; [rewrite Rg; unfold upd; rewrite Nat.eqb_refl; rewrite Sy; cbn [icells]; rewrite ?Tk; reflexivity|].
    split; [rewrite <- Ee; reflexivity|].
    destruct (take_spec _ _ _ _ _ Tk) as (ql & Hq & _ & S & _). exists q, ql. split; [exact Lp|]. split; [exact Hq|].
    split; [|exact Sy]. apply samesig_kcv in S; cbn [fst] in S; revert S; destruct (pkd ql) as [ys| | | |]; intros S; cbn in S; try discriminate. apply lst_eqb_eq in S. congruence.
  - cbn [icells]. split; [rewrite <- Ee; reflexivity|].
    assert (Sp : esp e = take T c (KSt (dd xs) (projs (length (dd xs)) (v r0)), opT md) u0) by (rewrite <- Ee; reflexivity).
    destruct (take T c (KSt _ _, opT md) u0) as [s|] eqn:Tk; [|rewrite Sp in Cm; discriminate].
    destruct (take_spec _ _ _ _ _ Tk) as (qs & Hq & _ & S & _). exists s, qs. split; [exact Sp|]. split; [exact Hq|].
    cbn [ieval] in E2. injection E2 as _ E2. rewrite E2.
    apply samesig_kcv in S; cbn [fst] in S; revert S; destruct (pkd qs) as [|ys vs| | |]; intros S; cbn in S; try discriminate. apply andb_true_iff in S. destruct S as [S1 S2].
    apply lst_eqb_eq in S1, S2. congruence.
  - cbn [icells]. cbn [ieval] in E2. injection E2 as _ Ex En. rewrite Ex, En.
    assert (Lp : elp e = take T c (KCl (dd xs) true, opT md) u0) by (rewrite <- Ee; reflexivity).
    destruct (take T c (KCl (dd xs) true, opT md) u0) as [q|] eqn:Tk; [|rewrite Lp in Cm; discriminate].
    assert (Sy : esym e = map (osym T (partobs T q)) (dd xs)) by (rewrite <- Ee; cbn [esym]; reflexivity).
    split.
    { rewrite Rg. unfold upd. rewrite Nat.eqb_refl. rewrite <- Ee. cbn [eok esym icells]. rewrite ?Tk. reflexivity. }
    split; [rewrite <- Ee; reflexivity|]. split; [rewrite <- Ee; reflexivity|]. split; [eauto|].
    assert (Sp : esp e = match storeof q 0 T with Some (s, _) => Some s | None => None end).
    { rewrite <- Ee. reflexivity. }
    assert (Ok : eok e = match storeof q 0 T with Some (_, o) => o | None => false end).
    { rewrite <- Ee. cbn [eok]. destruct (storeof q 0 T) as [[s o]|]; reflexivity. }
    destruct (storeof q 0 T) as [[s o]|] eqn:S.
    + split.
      * intros s' H. rewrite Sp in H. injection H as <-. destruct (storeof_spec _ _ _ _ _ S) as (a & ys & vs & Ha & _ & Ka).
        rewrite Nat.sub_0_r in Ha. exists a, vs, q. split; [exact Ha|]. rewrite Ok.
        destruct (run_linked _ _ _ R s a ys vs q o Ha Ka) as (q' & w & Hq' & _ & K').
        destruct (take_spec _ _ _ _ _ Tk) as (ql & Hql & _ & Sg & _). rewrite Hq' in Hql. injection Hql as <-.
        apply samesig_kcv in Sg. cbn [fst] in Sg. rewrite K' in Sg. cbn in Sg. apply lst_eqb_eq in Sg. congruence.
      * intros _. rewrite Sp. discriminate.
    + split; [intros s' H; rewrite Sp in H; discriminate|]. intros H. rewrite Ok in H. discriminate.
Qed.

(* and a store part of a joint access stores what its evaluation says *)
Lemma cas_stored : forall c e s qs vs l ok, c < length p -> In e (outs (St p c T N)) -> esp e = Some s ->
  nth_error T s = Some qs -> pkd qs = KCs (icells (ei e)) vs l ok ->
  vs = if ok then evs e else esym e.
Proof.
  intros c e s qs vs l ok Lc I Es Hs Ks. assert (Lk : linked T) by exact (run_linked _ _ _ R).
  assert (Aq : atom (pkd qs) = false) by (rewrite Ks; reflexivity).
  destruct (ev_St c T N e Lk I) as (_ & Hsp & _). destruct (Hsp s Es) as (q' & Hq' & Pq & _).
  rewrite Hs in Hq'. injection Hq' as <-.
  destruct (part_slot s qs Hs Aq) as (m & e' & et & Lm & Eo & Esl & Pe & _ & Eot & Fe & Est). rewrite Pq in *.
  assert (Ie' : In e' (outs (St p c T N))).
  { destruct (outs_ext c T (S m) N Lm) as (l0 & El & _). rewrite El. apply in_or_app. right. rewrite Eo. left. reflexivity. }
  assert (e' = e).
  { apply (one_eval c e' e s Ie' I Pe). unfold parts_of. rewrite Es. left. reflexivity. }
  subst e'. unfold fits, psig in Fe. cbn [fst snd] in Fe. rewrite Ks in Fe. repeat (apply andb_true_iff in Fe; destruct Fe as [Fe ?]).
  match goal with H : lst_eqb vs _ = true |- _ => apply lst_eqb_eq in H; rename H into Ev end.
  destruct (elp et) as [l'|] eqn:Elp; [|discriminate].
  (* the two walks made their evaluations from the same state *)
  assert (Same : evs e = evs et /\ esym e = esym et).
  { destruct (firstn_snoc s qs Hs) as (_ & E2 & _). set (t := firstn s T) in *. set (rest := skipn (S s) T) in *.
    assert (Rtx : run p N (t ++ [qs])).
    { apply (run_prefix p N _ rest). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
    apply run_inv in Rtx. destruct Rtx as [Rt_ _]. pose proof (run_obs _ _ _ Rt_) as Ob.
    rewrite St_S in Eo, Eot. rewrite Est in Eo. unfold stp, vstep, outs in Eo, Eot.
    destruct (St p c t m) as [[r0 u0] o0]. cbn [snd] in Eo, Eot.
    destruct (negb _); [apply (f_equal (@length _)) in Eot; cbn in Eot; lia|].
    destruct (ins p c m r0) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|];
      try (apply (f_equal (@length _)) in Eot; cbn in Eot; lia);
      injection Eot as Et; injection Eo as Ee; rewrite <- Et, <- Ee; cbn [evs esym]; auto;
      rewrite <- Et in Elp; cbn [elp] in Elp; try discriminate Elp.
    + split; [reflexivity|]. rewrite Elp.
      match type of Elp with take _ c ?key u0 = _ =>
        assert (TkT : take T c key u0 = Some l') by (rewrite E2; apply take_app; exact Elp) end.
      cbn [icells] in TkT |- *. rewrite ?TkT.
      apply map_ext. intros y. pose proof (take_lt _ _ _ _ _ Elp) as Ll.
      transitivity (osym (t ++ qs :: rest) (partobs (t ++ qs :: rest) l') y); [rewrite <- E2; reflexivity|].
      apply osym_app; auto.
    + split; [reflexivity|]. rewrite Elp.
      match type of Elp with take _ c ?key u0 = _ =>
        assert (TkT : take T c key u0 = Some l') by (rewrite E2; apply take_app; exact Elp) end.
      cbn [icells] in TkT |- *. rewrite ?TkT.
      apply map_ext. intros y. pose proof (take_lt _ _ _ _ _ Elp) as Ll.
      transitivity (osym (t ++ qs :: rest) (partobs (t ++ qs :: rest) l') y); [rewrite <- E2; reflexivity|].
      apply osym_app; auto. }
  destruct Same as [S1 S2]. rewrite S1, S2. exact Ev.
Qed.

Definition xs_of (i : instr) : list cell := icells i.

(* ---------- the interleaving ---------- *)
Definition nxt (c : nat) (l : list acc) : nat := fold_left (fun n a => if Nat.eqb (actx a) c then S (aslot a) else n) l 0.
Lemma nxt_snoc : forall c l a, nxt c (l ++ [a]) = if Nat.eqb (actx a) c then S (aslot a) else nxt c l.
Proof. intros. unfold nxt. rewrite fold_left_app. reflexivity. Qed.
Lemma nxt_last : forall c l, nxt c l = 0 \/
  exists k1 z k2, l = k1 ++ z :: k2 /\ actx z = c /\ nxt c l = S (aslot z) /\ forall b, In b k2 -> actx b <> c.
Proof.
  intros c l. induction l as [|a l IH] using rev_ind; [left; reflexivity|]. rewrite nxt_snoc.
  destruct (Nat.eqb_spec (actx a) c) as [E|E].
  - right. exists l, a, []. repeat split; auto.
  - destruct IH as [H|(k1 & z & k2 & El & Cz & Nz & H)]; [auto|]. right. exists k1, z, (k2 ++ [a]).
    rewrite El, <- app_assoc. split; [reflexivity|]. split; [exact Cz|]. split; [rewrite <- El; exact Nz|].
    intros b I. apply in_app_iff in I. destruct I as [I|[<-|[]]]; auto.
Qed.

(* the state of the interleaving: memory m, context c next at slot pos c *)
Definition is_state (m : cell -> val) (pos : nat -> nat) (s : sst) : Prop :=
  (forall x, sm s x = m x) /\ (forall c, sp s c = pos c) /\
  (forall c j, sr s c j = if Nat.ltb j (pos c) then rf c j else 0).
Definition reach (l : list sev) (s : sst) : Prop := srunI p init l s.

Lemma sr_ins : forall c k s m pos, is_state m pos s -> pos c = k -> k < N ->
  ins p c k (sr s c) = ins p c k (rf c) /\ ieval (ins p c k (rf c)) (sr s c) = ieval (ins p c k (rf c)) (rf c).
Proof.
  intros c k s m pos (_ & _ & Sr) E L.
  assert (Ag : forall j, j < k -> rf c j = sr s c j).
  { intros j Lj. rewrite Sr, E. destruct (Nat.ltb_spec j k); [reflexivity|lia]. }
  destruct (W c k _ _ Ag) as [E1 E2]. split; auto.
Qed.
Lemma regs_next : forall (f : nat -> val) c k j (v : val), v = rf c k ->
  (forall j, f j = if Nat.ltb j k then rf c j else 0) -> upd f k v j = if Nat.ltb j (S k) then rf c j else 0.
Proof.
  intros f c k j v Ev H. unfold upd. destruct (Nat.eqb_spec j k) as [->|Ne].
  - destruct (Nat.ltb_spec k (S k)); [exact Ev|lia].
  - rewrite H. destruct (Nat.ltb_spec j k), (Nat.ltb_spec j (S k)); try reflexivity; lia.
Qed.
Lemma regs_keep : forall (f : nat -> val) c k j, rf c k = 0 ->
  (forall j, f j = if Nat.ltb j k then rf c j else 0) -> f j = if Nat.ltb j (S k) then rf c j else 0.
Proof.
  intros f c k j Z H. rewrite H. destruct (Nat.ltb_spec j k), (Nat.ltb_spec j (S k)); try reflexivity; try lia.
  assert (j = k) by lia. subst. auto.
Qed.
Lemma upd_at : forall (A : Type) (f : nat -> A) k v, upd f k v k = v.
Proof. intros. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.

(* a slot that is no executing access is passed without touching memory *)
Lemma rf_zero : forall c k, k < N -> (executes (ins p c k (rf c)) (rf c) = false \/
  is_load (ins p c k (rf c)) = false) -> rf c k = 0.
Proof.
  intros c k L H. destruct (slot_ins c k L) as [E1 E2].
  assert (Rg : rf c k = rg_ (St p c T (S k)) k) by (apply rg_stable; exact L).
  assert (Z : rg_ (St p c T k) k = 0) by (apply rg_above; lia).
  rewrite Rg, St_S. unfold stp, vstep, rg_ in Z, E1, E2 |- *. destruct (St p c T k) as [[r0 u0] o0]. cbn [fst snd] in *.
  destruct (executes (ins p c k r0) r0) eqn:X; cbn [negb]; [|exact Z].
  assert (X' : executes (ins p c k (rf c)) (rf c) = true).
  { rewrite E1. unfold executes, icond in X |- *. rewrite E2. exact X. }
  destruct H as [H|H]; [rewrite X' in H; discriminate|]. rewrite E1 in H.
  destruct (ins p c k r0); cbn [is_load] in H; try discriminate; exact Z.
Qed.
Lemma pass_one : forall c l s m pos, reach l s -> is_state m pos s -> pos c < N ->
  ~ (executes (ins p c (pos c) (rf c)) (rf c) = true /\ isacc (ins p c (pos c) (rf c)) = true) ->
  exists l' s', reach l' s' /\ is_state m (upd pos c (S (pos c))) s'.
Proof.
  intros c l s m pos Rs St_ L H. set (k := pos c) in *.
  destruct (sr_ins c k s m pos St_ eq_refl L) as [Ei Ev]. pose proof St_ as (Sm & Sp & Sr).
  assert (Spc : sp s c = k) by apply Sp.
  assert (Go : forall e s', sstep p s e s' -> sm s' = sm s -> (forall d, sp s' d = upd (sp s) c (S k) d) -> sr s' = sr s ->
                rf c k = 0 -> exists l' s', reach l' s' /\ is_state m (upd pos c (S k)) s').
  { intros e s' St1 Em Ep Er Z. exists (l ++ [e]), s'. split; [exact (sriS p init l s e s' Rs St1)|].
    split; [intros x; rewrite Em; apply Sm|]. split.
    - intros d. rewrite Ep. unfold upd. destruct (Nat.eqb_spec d c); [reflexivity|apply Sp].
    - intros d j. rewrite Er. unfold upd. destruct (Nat.eqb_spec d c) as [->|]; [|apply Sr].
      apply regs_keep; [exact Z|]. intros j0. apply Sr. }
  destruct (ins p c k (rf c)) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|] eqn:I.
  1,2,3: assert (X : executes (ins p c k (rf c)) (rf c) = false)
           by (rewrite I; destruct (executes _ (rf c)) eqn:X; auto; destruct H; split; [reflexivity|reflexivity]);
    assert (Z : rf c k = 0) by (apply rf_zero; auto);
    rewrite I in X;
    eapply Go; [apply ss_skip with (i := ins p c k (rf c)) (c := c); rewrite ?Spc; [rewrite Ei, I; reflexivity|rewrite I; reflexivity|
                  rewrite I; unfold icond; rewrite Ev; exact X]
               |reflexivity|intros d; cbn [sp]; rewrite Spc; reflexivity|reflexivity|exact Z].
  - assert (Z : rf c k = 0) by (apply rf_zero; auto; right; rewrite I; reflexivity).
    eapply Go; [apply ss_fn with (c := c) (f := g); rewrite Spc, Ei; reflexivity|reflexivity|
                intros d; cbn [sp]; rewrite Spc; reflexivity|reflexivity|exact Z].
  - assert (Z : rf c k = 0) by (apply rf_zero; auto; right; rewrite I; reflexivity).
    eapply Go; [apply ss_nop with (c := c); rewrite Spc, Ei; reflexivity|reflexivity|
                intros d; cbn [sp]; rewrite Spc; reflexivity|reflexivity|exact Z].
Qed.
Lemma pass_to : forall n c l s m pos, reach l s -> is_state m pos s -> pos c + n <= N ->
  (forall j, pos c <= j < pos c + n -> ~ (executes (ins p c j (rf c)) (rf c) = true /\ isacc (ins p c j (rf c)) = true)) ->
  exists l' s' pos', reach l' s' /\ is_state m pos' s' /\ pos' c = pos c + n /\ forall d, d <> c -> pos' d = pos d.
Proof.
  induction n as [|n IH]; intros c l s m pos Rs St_ L H.
  - exists l, s, pos. split; [exact Rs|]. split; [exact St_|]. split; [apply plus_n_O|]. auto.
  - destruct (pass_one c l s m pos Rs St_ ltac:(lia) (H (pos c) ltac:(lia))) as (l' & s' & Rs' & St').
    set (pos1 := upd pos c (S (pos c))) in *.
    assert (P1 : pos1 c = S (pos c)) by (unfold pos1; apply upd_at).
    destruct (IH c l' s' m pos1 Rs' St') as (l2 & s2 & pos2 & Rs2 & St2 & E2 & O2).
    + lia.
    + intros j Lj. apply H. lia.
    + exists l2, s2, pos2. split; auto. split; auto. split; [lia|].
      intros d Ne. rewrite O2 by exact Ne. unfold pos1, upd. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
Qed.

(* every executing access has its node *)
Lemma node_at : forall c j, j < N -> executes (ins p c j (rf c)) (rf c) = true -> isacc (ins p c j (rf c)) = true ->
  exists a, In a A /\ actx a = c /\ aslot a = j.
Proof.
  intros c j L X Ac.
  assert (Lc : c < length p).
  { destruct (lt_dec c (length p)); auto. unfold ins, code in Ac. rewrite nth_overflow in Ac by lia. discriminate. }
  destruct (slot_ins c j L) as [E1 E2].
  assert (P : pushes p c (St p c T j) j = true).
  { unfold pushes. rewrite E1 in X, Ac. unfold executes, icond in X |- *. rewrite E2 in X. rewrite X.
    destruct (ins p c j (rg_ (St p c T j))); try reflexivity; discriminate. }
  pose proof (stp_shape p c T true [] [] (St p c T j) j) as H. rewrite P in H. destruct H as (e & Eo & Es & Ei).
  rewrite <- St_S in Eo.
  assert (I : In e (outs (St p c T N))).
  { destruct (outs_ext c T (S j) N L) as (l0 & El & _). rewrite El. apply in_or_app. right. rewrite Eo. left. reflexivity. }
  assert (Ae : isacc (ei e) = true) by (rewrite Ei, <- E1; exact Ac).
  destruct (final_ev c e I) as [Cm _].
  assert (F : exists f, first_part e = Some f).
  { unfold first_part, complete in *. destruct (ei e); try discriminate Ae.
    - destruct (elp e); [eauto|discriminate].
    - destruct (elp e); [eauto|]. destruct (esp e); [eauto|discriminate].
    - destruct (elp e); [eauto|discriminate]. }
  destruct F as (f & F).
  assert (Mk : exists a, In a (mkacc T (K (length T)) c e)).
  { unfold mkacc. rewrite Ae. cbn [negb]. unfold first_part in F. rewrite F. eexists. left. reflexivity. }
  destruct Mk as (a & Ma). destruct (fields _ _ _ Ma) as (_ & _ & Ca & Sa & _).
  exists a. split; [|split; [exact Ca|congruence]].
  unfold A, accs. apply in_flat_map. exists c. split; [apply in_seq; lia|]. apply in_flat_map. exists e.
  split; [apply in_actual; exact I|exact Ma].
Qed.

Section Sim_.
Variable La : list acc.
Hypotheses (Nd : NoDup La) (In_ : forall a, In a La <-> In a A).
Hypothesis Ed : forall a b, In a A -> In b A -> In (aid a, aid b) Rl -> before La a b.

(* programme order is kept along the line *)
Lemma line_po : forall a b, In a A -> In b A -> actx a = actx b -> aslot a < aslot b -> before La a b.
Proof. intros a b Ia Ib Ec L. apply Ed; auto. unfold Rl. apply in_or_app. right. apply po_in. exists a, b. auto 10. Qed.
Lemma nxt_above : forall c l1 l2 b, La = l1 ++ l2 -> In b l1 -> actx b = c -> aslot b < nxt c l1.
Proof.
  intros c l1 l2 b E I Cb. destruct (nxt_last c l1) as [H|(k1 & z & k2 & El & Cz & Nz & H)].
  - exfalso. assert (G : forall l, In b l -> nxt c l <> 0).
    { induction l as [|y l IH] using rev_ind; intros J; [destruct J|]. rewrite nxt_snoc.
      destruct (Nat.eqb_spec (actx y) c); [lia|]. apply IH. apply in_app_iff in J. destruct J as [J|[<-|[]]]; auto. contradiction. }
    exact (G l1 I H).
  - rewrite Nz. rewrite El in I. apply in_app_iff in I. destruct I as [I|[<-|I]].
    + destruct (lt_dec (aslot z) (aslot b)) as [L|L]; [|lia]. exfalso.
      assert (Ib : In b A) by (apply In_; rewrite E, El; rewrite !in_app_iff; auto).
      assert (Iz : In z A) by (apply In_; rewrite E, El; rewrite !in_app_iff; cbn; auto).
      pose proof (line_po z b Iz Ib ltac:(congruence) L) as Q.
      apply (irr La Nd b z); auto. apply in_split in I. destruct I as (p1 & p2 & Ek).
      exists p1, p2, (k2 ++ l2). rewrite E, El, Ek. repeat (rewrite <- ?app_assoc; cbn [app]). reflexivity.
    + lia.
    + destruct (H b I Cb).
Qed.

Lemma consume : forall l1 l2, La = l1 ++ l2 -> exists sl s, reach sl s /\ is_state (M l1) (fun c => nxt c l1) s.
Proof.
  intros l1. induction l1 as [|a l1 IH] using rev_ind; intros l2 E.
  - exists [], (ssinit_of init). split; [constructor|]. split; [reflexivity|]. split; [reflexivity|].
    intros c j. reflexivity.
  - assert (E' : La = l1 ++ a :: l2) by (rewrite E, <- app_assoc; reflexivity).
    destruct (IH _ E') as (sl & s & Rs & St_). clear IH.
    set (c := actx a). set (k := aslot a).
    assert (Ia : In a A) by (apply In_; rewrite E'; apply in_or_app; right; left; reflexivity).
    destruct (acc_of a Ia) as (e & Ae & Ma). fold c in Ae, Ma.
    destruct (fields _ _ _ Ma) as (Ac & _ & _ & Sa & Ra & Wa & _). fold k in Sa.
    destruct Ae as [Lc Ie]. destruct (ev_ins c e Ie) as (Ei & Xe & Lk_). rewrite <- Sa in Ei, Lk_.
    assert (Low : nxt c l1 <= k).
    { destruct (nxt_last c l1) as [H|(k1 & z & k2 & El & Cz & Nz & _)]; [lia|]. rewrite Nz.
      assert (Iz : In z l1) by (rewrite El; apply in_or_app; right; left; reflexivity).
      assert (IzA : In z A) by (apply In_; rewrite E'; apply in_or_app; auto).
      pose proof (split_before La l1 a l2 z E' Iz) as Bza.
      destruct (lt_eq_lt_dec (aslot z) k) as [[L|Q]|L]; [lia| |].
      - exfalso. destruct (acc_of z IzA) as (ez & Aez & Mz). rewrite Cz in Aez, Mz.
        destruct (fields _ _ _ Mz) as (_ & Fz_ & _ & Sz & _). destruct (fields _ _ _ Ma) as (_ & Fa & _).
        assert (ez = e). { apply (outs_one c T N); [apply Aez|exact Ie|congruence]. }
        subst ez. assert (z = a) by (apply (same_aid _ _ Wfa); auto; congruence). subst z.
        exact (before_irrefl _ _ _ Nd Bza).
      - exfalso. apply (irr La Nd z a); auto. apply line_po; auto. }
    assert (NoAcc : forall j, nxt c l1 <= j < nxt c l1 + (k - nxt c l1) ->
              ~ (executes (ins p c j (rf c)) (rf c) = true /\ isacc (ins p c j (rf c)) = true)).
    { intros j Lj [X Aj]. destruct (node_at c j ltac:(lia) X Aj) as (b & Ib & Cb & Sb).
      assert (Bba : before La b a) by (apply line_po; auto; lia).
      assert (Ib1 : In b l1).
      { assert (H : In b La) by (apply In_; exact Ib). rewrite E' in H. apply in_app_iff in H.
        destruct H as [H|[H|H]]; auto.
        - subst b. destruct (before_irrefl _ _ _ Nd Bba).
        - exfalso. apply (irr La Nd b a Bba). apply in_split in H. destruct H as (p1 & p2 & H).
          exists l1, p1, p2. rewrite E', H. reflexivity. }
      pose proof (nxt_above c l1 (a :: l2) b E' Ib1 Cb). lia. }
    destruct (pass_to (k - nxt c l1) c sl s (M l1) (fun d => nxt d l1) Rs St_) as (sl1 & s1 & pos1 & Rs1 & St1 & P1 & O1);
      [lia|exact NoAcc|].
    assert (Pc : pos1 c = k) by lia.
    destruct (sr_ins c k s1 (M l1) pos1 St1 Pc Lk_) as [Ri Rv]. pose proof St1 as (Sm & Sp & Sr).
    assert (Spc : sp s1 c = k) by (rewrite Sp; exact Pc).
    assert (Srk : forall j, sr s1 c j = if Nat.ltb j k then rf c j else 0) by (intros j; rewrite <- Pc; apply Sr).
    assert (Xk : executes (ins p c k (rf c)) (rf c) = true) by (rewrite <- Ei; exact Xe).
    assert (Ack : isacc (ins p c k (rf c)) = true) by (rewrite <- Ei; exact Ac).
    (* one step closes the case *)
    assert (Fin_ : forall ev_ s2, sstep p s1 ev_ s2 -> (forall x, sm s2 x = M (l1 ++ [a]) x) ->
              (forall d, sp s2 d = upd (sp s1) c (S k) d) ->
              (forall d j, d <> c -> sr s2 d j = sr s1 d j) ->
              (forall j, sr s2 c j = if Nat.ltb j (S k) then rf c j else 0) ->
              exists sl2 s3, reach sl2 s3 /\ is_state (M (l1 ++ [a])) (fun d => nxt d (l1 ++ [a])) s3).
    { intros ev_ s2 St2 Hm Hp Ho Hr. exists (sl1 ++ [ev_]), s2. split; [exact (sriS p init sl1 s1 ev_ s2 Rs1 St2)|].
      assert (Nx : forall d, nxt d (l1 ++ [a]) = if Nat.eqb d c then S k else nxt d l1).
      { intros d. rewrite nxt_snoc. fold c k. rewrite Nat.eqb_sym. reflexivity. }
      split; [exact Hm|]. split.
      - intros d. rewrite Hp, Nx. unfold upd. destruct (Nat.eqb_spec d c); [reflexivity|]. rewrite Sp. apply O1. assumption.
      - intros d j. rewrite Nx. destruct (Nat.eqb_spec d c) as [->|Ne]; [apply Hr|].
        rewrite Ho by exact Ne. rewrite Sr, O1 by exact Ne. reflexivity. }
    pose proof (outs_vals c e Ie) as V. unfold ev_vals in V. rewrite <- Sa in V. cbv zeta in V.
    assert (Mem : forall q, areads a = partobs T q -> forall xs, (exists ql, nth_error T q = Some ql /\
                    (pkd ql = KLd xs \/ exists w, pkd ql = KCl xs w)) ->
                  map (sm s1) xs = map (osym T (partobs T q)) xs).
    { intros q Eq_ xs (ql & Hql & Kq). apply map_ext_in. intros x Ix. rewrite Sm.
      assert (Rd : reads a x).
      { red. rewrite Eq_. unfold partobs. rewrite Hql. rewrite (load_cells q ql xs Hql Kq). exact Ix. }
      rewrite (reads_last La Nd In_ Ed l1 a l2 x E' Rd). rewrite Eq_. reflexivity. }
    assert (Upd : forall x, M (l1 ++ [a]) x =
               match esp e with
               | Some s0 => if existsb (Nat.eqb x) (icells (ei e)) then wval T s0 x else M l1 x
               | None => M l1 x end).
    { intros x. rewrite M_snoc. unfold updm. rewrite Wa. destruct (esp e) as [s0|]; [|reflexivity].
      clear Wa. induction (icells (ei e)) as [|y ys IHy]; [reflexivity|]. cbn [map find fst existsb].
      rewrite (Nat.eqb_sym y x). destruct (Nat.eqb x y); [reflexivity|]. cbn [orb]. exact IHy. }
    assert (Xs : xs_of (ins p c k (rf c)) = icells (ei e)) by (rewrite Ei; reflexivity).
    destruct (ins p c k (rf c)) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|] eqn:I; try discriminate Ack.
    + destruct V as (Rk & Es & q & ql & El & Hql & Kq & Sy). rewrite El in Ra. cbn [icells] in Kq, Sy.
      assert (Mm : map (sm s1) (dd xs) = esym e).
      { rewrite Sy. apply (Mem q Ra). exists ql. auto. }
      eapply Fin_.
      * apply (ss_ld p s1 c md xs cnd); rewrite ?Spc; [rewrite Ri; reflexivity|].
        cbn [ieval] in Rv. injection Rv as Rv. rewrite Rv. exact Xk.
      * intros x. cbn [sm]. rewrite Upd, Es. apply Sm.
      * intros d. cbn [sp]. rewrite Spc. reflexivity.
      * intros d j Ne. cbn [sr]. unfold upd at 1. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
      * intros j. cbn [sr]. rewrite upd_at, Spc, Mm. apply regs_next; [symmetry; exact Rk|exact Srk].
    + destruct V as (El & s0 & qs & Es & Hs & Ks). cbn [icells] in Ks.
      assert (Ev_ : v (sr s1 c) = v (rf c)) by (cbn [ieval] in Rv; injection Rv as _ Rv; exact Rv).
      assert (Z : rf c k = 0) by (apply rf_zero; auto; right; rewrite I; reflexivity).
      eapply Fin_.
      * apply (ss_st p s1 c md xs cnd v); rewrite ?Spc; [rewrite Ri; reflexivity|].
        cbn [ieval] in Rv. injection Rv as Rv _. rewrite Rv. exact Xk.
      * intros x. cbn [sm]. rewrite Upd, Es, <- Xs. cbn [xs_of]. unfold mupd, wval. rewrite Hs, Ks, Ev_.
        destruct (existsb _ _); [reflexivity|apply Sm].
      * intros d. cbn [sp]. rewrite Spc. reflexivity.
      * intros d j Ne. reflexivity.
      * intros j. cbn [sr]. apply regs_keep; [exact Z|exact Srk].
    + destruct V as (Rk & Ex & Evs_ & (q & El & Sy) & Stp_ & Okp). rewrite El in Ra. cbn [icells] in Ex, Evs_, Sy, Stp_.
      assert (Ice : icells (ei e) = dd xs) by (rewrite <- Xs; reflexivity).
      assert (Xne : dd xs <> []).
      { change (icells (ICas md xs cnd en nw) <> []). rewrite <- I. apply CF. rewrite I. reflexivity. }
      assert (Kq : exists ql, nth_error T q = Some ql /\ (pkd ql = KLd (dd xs) \/ exists w, pkd ql = KCl (dd xs) w)).
      { destruct (ev_St c T N e (run_linked _ _ _ R) Ie) as (Hl & _). destruct (Hl q El) as (ql & Hql & _ & _).
        exists ql. split; [exact Hql|]. right.
        pose proof (perform_lpok p T c [] [] true nuact N) as F. rewrite Forall_forall in F.
        assert (Ip : In e (perform p c T [] [] true nuact N)) by (apply in_actual; exact Ie).
        destruct (F e Ip q El ltac:(rewrite Ei; reflexivity)) as (q' & w & Hq' & _ & K').
        rewrite Hql in Hq'. injection Hq' as <-. rewrite Ice in K'. eauto. }
      assert (Mm : map (sm s1) (dd xs) = esym e) by (rewrite Sy; apply (Mem q Ra); exact Kq).
      assert (Ev1 : en (sr s1 c) = en (rf c) /\ nw (sr s1 c) = nw (rf c)).
      { cbn [ieval] in Rv. injection Rv as _ R1 R2. auto. }
      assert (Ok : fits_exp (projs (length (dd xs)) (en (sr s1 c))) (esym e) && eok e = eok e).
      { destruct (eok e) eqn:Oke; [|apply andb_false_r]. rewrite andb_true_r.
        destruct (final_ev c e Ie) as [_ Cs]. rewrite (proj1 Ev1), <- Ex.
        exact (Cs ltac:(rewrite Ei; reflexivity) Oke). }
      eapply Fin_.
      * apply (ss_cas p s1 c md xs cnd en nw (eok e)); rewrite ?Spc; [rewrite Ri; reflexivity|].
        cbn [ieval] in Rv. injection Rv as Rv _ _. rewrite Rv. exact Xk.
      * intros x. cbv zeta. cbn [sm]. rewrite Mm, Ok, Upd, Ice.
        destruct (eok e) eqn:Oke.
        -- destruct (esp e) as [s0|] eqn:Es; [|destruct (Okp eq_refl eq_refl)].
           destruct (Stp_ s0 eq_refl) as (qs & vs & l0 & Hs & Ks).
           assert (Vs : vs = evs e).
           { apply (cas_stored c e s0 qs vs l0 true Lc Ie Es Hs). rewrite Ice. exact Ks. }
           unfold mupd, wval. rewrite Hs, Ks, Vs, Evs_, (proj2 Ev1).
           destruct (existsb _ _); [reflexivity|apply Sm].
        -- destruct (esp e) as [s0|] eqn:Es; [|apply Sm].
           destruct (Stp_ s0 eq_refl) as (qs & vs & l0 & Hs & Ks).
           assert (Vs : vs = esym e).
           { apply (cas_stored c e s0 qs vs l0 false Lc Ie Es Hs). rewrite Ice. exact Ks. }
           destruct (existsb (Nat.eqb x) (dd xs)) eqn:Mx; [|apply Sm].
           unfold wval. rewrite Hs, Ks, Vs, <- Mm, Sm.
           clear - Mx Sm. induction (dd xs) as [|y ys IHy]; [discriminate|]. cbn [existsb] in Mx. cbn [map cval].
           destruct (Nat.eqb_spec x y) as [Exy|Ne]; [rewrite Exy, Sm; reflexivity|]. exact (IHy Mx).
      * intros d. cbv zeta. cbn [sp]. rewrite Spc. reflexivity.
      * intros d j Ne. cbv zeta. cbn [sr]. unfold upd at 1. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
      * intros j. cbv zeta. cbn [sr]. rewrite upd_at, Spc, Mm, Ok. apply regs_next; [symmetry; exact Rk|exact Srk].
Qed.

(* and the rest of every context *)
Lemma finish_all : forall n l s m pos, reach l s -> is_state m pos s -> (forall c, pos c <= N) ->
  (forall c j, pos c <= j < N -> ~ (executes (ins p c j (rf c)) (rf c) = true /\ isacc (ins p c j (rf c)) = true)) ->
  exists l' s' pos', reach l' s' /\ is_state m pos' s' /\ (forall c, c < n -> pos' c = N) /\ (forall c, pos' c <= N) /\
    (forall c j, pos' c <= j < N -> ~ (executes (ins p c j (rf c)) (rf c) = true /\ isacc (ins p c j (rf c)) = true)).
Proof.
  induction n as [|n IH]; intros l s m pos Rs St_ Le H.
  - exists l, s, pos. split; [exact Rs|]. split; [exact St_|]. split; [intros c Lc; lia|]. split; auto.
  - destruct (IH l s m pos Rs St_ Le H) as (l1 & s1 & pos1 & Rs1 & St1 & D1 & Le1 & H1).
    destruct (pass_to (N - pos1 n) n l1 s1 m pos1 Rs1 St1) as (l2 & s2 & pos2 & Rs2 & St2 & P2 & O2).
    + specialize (Le1 n). lia.
    + intros j Lj. apply H1. specialize (Le1 n). lia.
    + assert (P2' : pos2 n = N) by (specialize (Le1 n); lia).
      exists l2, s2, pos2. split; [exact Rs2|]. split; [exact St2|].
      split; [|split].
      * intros c Lc. destruct (Nat.eq_dec c n) as [->|Ne]; [exact P2'|]. rewrite O2 by exact Ne. apply D1. lia.
      * intros c. destruct (Nat.eq_dec c n) as [->|Ne]; [lia|]. rewrite O2 by exact Ne. apply Le1.
      * intros c j Lj. destruct (Nat.eq_dec c n) as [->|Ne]; [lia|]. apply H1. rewrite <- O2 by exact Ne. exact Lj.
Qed.
End Sim_.

Theorem interleaving : as_interleaving p N T wo.
Proof.
  destruct line as (La & Nd & In_ & Ed).
  destruct (consume La Nd In_ Ed La [] (eq_sym (app_nil_r _))) as (sl & s & Rs & St_).
  assert (Le : forall c, nxt c La <= N).
  { intros c. destruct (nxt_last c La) as [H|(k1 & z & k2 & El & Cz & Nz & _)]; [lia|]. rewrite Nz.
    assert (Iz : In z A) by (apply In_; rewrite El; apply in_or_app; right; left; reflexivity).
    destruct (acc_of z Iz) as (e & Ae & Mz). destruct (fields _ _ _ Mz) as (_ & _ & _ & Sz & _).
    destruct (ev_ins _ e (proj2 Ae)) as (_ & _ & L). lia. }
  assert (No : forall c j, nxt c La <= j < N ->
             ~ (executes (ins p c j (rf c)) (rf c) = true /\ isacc (ins p c j (rf c)) = true)).
  { intros c j Lj [X Ac]. destruct (node_at c j ltac:(lia) X Ac) as (a & Ia & Ca & Sa).
    pose proof (nxt_above La Nd In_ Ed c La [] a (eq_sym (app_nil_r _)) (proj2 (In_ a) Ia) Ca). lia. }
  destruct (finish_all (length p) sl s (M La) _ Rs St_ Le No) as (l' & s' & pos' & Rs' & (Sm & Sp & Sr) & Done & _).
  exists l', s'. split; [exact Rs'|]. split; [|split].
  - intros c Lc. rewrite Sp. apply Done. exact Lc.
  - intros c j Lc Lj. rewrite Sr, (Done c Lc). destruct (Nat.ltb_spec j N); [|lia]. reflexivity.
  - intros x. rewrite Sm. apply (last_write La Nd In_ Ed).
Qed.
End Main.
End WithInit.

Lemma fenced_sc : forall (I0 : Init) p N, wf p -> cellful p -> bounded p N -> fencedx p ->
  forall t wo, admissible p N t wo -> as_interleaving p N t wo.
Proof.
  intros I0 p N W CF Bd Fz t wo (R & Fin & Ord). eapply interleaving; eassumption.
Qed.
