(* Facts on walks, parts and accesses.  The accesses of a finished execution are well formed, so
   Orders.ordered_iff applies to them. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From Stdlib Require Import Permutation.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Orders.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.

Definition opt (o : option nat) : list nat := match o with Some a => [a] | None => [] end.
Definition parts_of (e : ev) : list nat := opt (esp e) ++ opt (elp e).

(* a store part of a joint access belongs with a load part of its context and cells *)
Definition linked (t : trace) : Prop :=
  forall s q xs vs l ok, nth_error t s = Some q -> pkd q = KCs xs vs l ok ->
  exists q' w, nth_error t l = Some q' /\ pctx q' = pctx q /\ pkd q' = KCl xs w.

Lemma takepart_spec : forall c s used l t0 i n, takepart t0 c s used n l = Some i ->
  exists q, nth_error l (i - n) = Some q /\ n <= i /\ pctx q = c /\ samesig (psig q) s = true /\ ~ In i used.
Proof.
  intros c s used l t0. induction l as [|a l IH]; intros i n H; [discriminate|]. cbn [takepart] in H.
  destruct (Nat.eqb (pctx a) c && samesig (psig a) s && negb (memn n used)) eqn:E.
  - injection H as <-. apply andb_true_iff in E. destruct E as [E M]. apply andb_true_iff in E. destruct E as [P S].
    exists a. rewrite Nat.sub_diag. apply Nat.eqb_eq in P. apply negb_true_iff in M.
    repeat split; auto. intros I. unfold memn in M.
    assert (T : existsb (Nat.eqb n) used = true) by (apply existsb_exists; exists n; split; auto; apply Nat.eqb_refl).
    congruence.
  - destruct (IH _ _ H) as (q & N & L & R). exists q. split; [|split; [lia|exact R]].
    replace (i - n) with (S (i - S n)) by lia. exact N.
Qed.
Lemma take_spec : forall t c s used i, take t c s used = Some i ->
  exists q, nth_error t i = Some q /\ pctx q = c /\ samesig (psig q) s = true /\ ~ In i used.
Proof.
  intros t c s used i H. destruct (takepart_spec _ _ _ _ _ _ _ H) as (q & N & _ & R). rewrite Nat.sub_0_r in N. eauto.
Qed.
Lemma storeof_spec : forall l q n i ok, storeof l n q = Some (i, ok) ->
  exists a xs vs, nth_error q (i - n) = Some a /\ n <= i /\ pkd a = KCs xs vs l ok.
Proof.
  intros l q. induction q as [|a q IH]; intros n i ok H; [discriminate|]. cbn [storeof] in H.
  assert (R : storeof l (S n) q = Some (i, ok) ->
              exists a0 xs vs, nth_error (a :: q) (i - n) = Some a0 /\ n <= i /\ pkd a0 = KCs xs vs l ok).
  { intros H'. destruct (IH _ _ _ H') as (a0 & xs & vs & N & L & K). exists a0, xs, vs.
    split; [|split; [lia|exact K]]. replace (i - n) with (S (i - S n)) by lia. exact N. }
  destruct (pkd a) as [| | |xs vs l' ok'|] eqn:K; auto. destruct (Nat.eqb_spec l l') as [<-|N]; auto.
  injection H as <- <-. exists a, xs, vs. rewrite Nat.sub_diag. auto.
Qed.

(* ---------- the walk of the execution ---------- *)
Definition evok_ (t : trace) (c : nat) (e : ev) : Prop :=
  (forall l, elp e = Some l -> exists q, nth_error t l = Some q /\ pctx q = c /\ wcells (pkd q) = []) /\
  (forall s, esp e = Some s -> exists q, nth_error t s = Some q /\ pctx q = c /\
       (isacc (ei e) = true -> wcells (pkd q) = icells (ei e))) /\
  NoDup (icells (ei e)).
Definition winv (t : trace) (c : nat) (w : wstate) : Prop :=
  let '(r, used, out) := w in
  used = flat_map parts_of out /\ NoDup used /\ Forall (evok_ t c) out /\
  (forall s q xs vs l ok, In s used -> nth_error t s = Some q -> pkd q = KCs xs vs l ok -> In l used).

Lemma icells_nodup : forall i, NoDup (icells i).
Proof. intros []; cbn; try apply NoDup_nodup; constructor. Qed.

Lemma vstep_winv_act : forall p t c cnt rel act nu k w, linked t -> winv t c w ->
  winv t c (vstep p c t cnt rel act nu w k).
Proof.
  intros p t c cnt rel act nu k [[r used] out] Lk9 (U & N9 & F & Cl). unfold vstep.
  destruct (negb (executes (ins p c k r) r)); [repeat split; auto|].
  set (xs := icells (ins p c k r)) in *.
  assert (Nx : NoDup xs) by apply icells_nodup.
  (* adding one part that is no store part of a joint access *)
  assert (One : forall e o (r' : regs), parts_of e = opt o -> evok_ t c e ->
            (forall a, o = Some a -> ~ In a used /\ exists q, nth_error t a = Some q /\
                        forall ys vs l ok, pkd q <> KCs ys vs l ok) ->
            winv t c (r', match o with Some a => a :: used | None => used end, e :: out)).
  { intros e o r' Pe Ee Ho. unfold winv. cbn [flat_map]. rewrite Pe, <- U. destruct o as [a|]; cbn [opt app].
    - destruct (Ho a eq_refl) as (Na & qa & Ha & Nk). repeat split; auto; [constructor; auto|].
      intros s q ys vs l ok [<-|I] Hs K.
      + rewrite Ha in Hs. injection Hs as <-. destruct (Nk _ _ _ _ K).
      + right. exact (Cl s q ys vs l ok I Hs K).
    - repeat split; auto. }
  destruct (ins p c k r) as [m ys cnd|m ys cnd v|m ys cnd ex nw|f|] eqn:I.
  - set (lp := take t c (KLd xs, opT m) used).
    apply (One _ lp); [unfold parts_of; cbn; reflexivity| |].
    + split; [|split; [intros s H; discriminate|cbn; exact Nx]]. cbn. intros l H.
      destruct (take_spec _ _ _ _ _ H) as (q & Hq & P & S & _). exists q. repeat split; auto.
      apply samesig_kcv in S; cbn in S; destruct (pkd q); cbn in S; try discriminate; reflexivity.
    + intros a H. destruct (take_spec _ _ _ _ _ H) as (q & Hq & _ & S & Ni). split; auto. exists q. split; auto.
      intros ys0 vs l ok K. apply samesig_kcv in S. cbn in S. rewrite K in S. discriminate.
  - set (sp := take t c (KSt xs (projs (length xs) (v r)), opT m) used).
    apply (One _ sp); [unfold parts_of; cbn; rewrite app_nil_r; reflexivity| |].
    + split; [intros l H; discriminate|]. split; [|cbn; exact Nx]. cbn. intros s H.
      destruct (take_spec _ _ _ _ _ H) as (q & Hq & P & S & _). exists q. repeat split; auto. intros _.
      apply samesig_kcv in S; cbn in S; destruct (pkd q); cbn in S; try discriminate. apply andb_true_iff in S. destruct S as [S _].
      apply lst_eqb_eq in S. exact S.
    + intros a H. destruct (take_spec _ _ _ _ _ H) as (q & Hq & _ & S & Ni). split; auto. exists q. split; auto.
      intros ys0 vs l ok K. apply samesig_kcv in S. cbn in S. rewrite K in S. discriminate.
  - cbv zeta. set (lp := take t c (KCl xs true, opT m) used).
    destruct lp as [l|] eqn:Lp.
    2:{ apply (One _ None); [reflexivity| |intros a H; discriminate].
        split; [intros l H; discriminate|]. split; [intros s H; discriminate|cbn; exact Nx]. }
    destruct (take_spec _ _ _ _ _ Lp) as (q & Hq & P & S & Nl).
    assert (Kq : exists w, pkd q = KCl xs w).
    { apply samesig_kcv in S; cbn in S; destruct (pkd q) as [|?|ys0 w| |] eqn:K; cbn in S; try discriminate. apply lst_eqb_eq in S. subst. eauto. }
    destruct Kq as (wl & Kq).
    assert (El : forall l', Some l = Some l' -> exists q0, nth_error t l' = Some q0 /\ pctx q0 = c /\ wcells (pkd q0) = []).
    { intros l' H. injection H as <-. exists q. rewrite Kq. auto. }
    destruct (storeof l 0 t) as [[s o]|] eqn:St.
    + destruct (storeof_spec _ _ _ _ _ St) as (a & ys0 & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
      destruct (Lk9 s a ys0 vs l o Ha Ka) as (q' & w' & Hq' & P' & K').
      rewrite Hq in Hq'. injection Hq' as <-. rewrite Kq in K'. injection K' as <- _.
      assert (Ns : ~ In s used). { intros J. apply Nl. exact (Cl s a xs vs l o J Ha Ka). }
      assert (Nsl : s <> l). { intros ->. rewrite Hq in Ha. injection Ha as <-. rewrite Kq in Ka. discriminate. }
      unfold winv. cbn [flat_map]. unfold parts_of at 1. cbn [esp elp opt app]. rewrite <- U.
      repeat split; auto.
      * constructor; [intros [J|J]; [congruence|exact (Ns J)]|]. constructor; auto.
      * constructor; auto. split; [exact El|]. split; [|cbn [ei]; exact Nx]. cbn [esp ei]. intros s' H.
        injection H as <-. exists a. rewrite Ka. repeat split; auto. congruence.
      * intros s' q0 zs vs' l' ok' [<-|[<-|J]] Hs K.
        -- rewrite Ha in Hs. injection Hs as <-. rewrite Ka in K. injection K as _ _ <- _. right. left. reflexivity.
        -- rewrite Hq in Hs. injection Hs as <-. rewrite Kq in K. discriminate.
        -- right. right. exact (Cl s' q0 zs vs' l' ok' J Hs K).
    + apply (One _ (Some l)); [reflexivity| |].
      * split; [exact El|]. split; [intros s H; discriminate|cbn; exact Nx].
      * intros a H. injection H as <-. split; auto. exists q. split; auto. intros ? ? ? ? K. rewrite Kq in K. discriminate.
  - set (sp := take t c (KF f, opT ty0) used).
    apply (One _ sp); [unfold parts_of; cbn; rewrite app_nil_r; reflexivity| |].
    + split; [intros l H; discriminate|]. split; [|cbn; constructor]. cbn. intros s H.
      destruct (take_spec _ _ _ _ _ H) as (q & Hq & P & _). exists q. repeat split; auto. intros Q. discriminate.
    + intros a H. destruct (take_spec _ _ _ _ _ H) as (q & Hq & _ & S & Ni). split; auto. exists q. split; auto.
      intros ys0 vs l ok K. apply samesig_kcv in S. cbn in S. rewrite K in S. discriminate.
  - repeat split; auto.
Qed.

Lemma actual_winv : forall p t c N, linked t ->
  NoDup (flat_map parts_of (actual p t c N)) /\ Forall (evok_ t c) (actual p t c N).
Proof.
  intros p t c N Lk. unfold actual, perform, wrun.
  assert (H : winv t c (fold_left (vstep p c t [] [] true nuact) (seq 0 N) (fun _ => 0, [], []))).
  { induction N as [|N IH].
    - cbn. repeat split; auto; constructor.
    - rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. apply vstep_winv_act; auto. }
  destruct (fold_left _ _ _) as [[r used] out]. destruct H as (U & Nd & F & _). cbn [snd]. split.
  - apply (Permutation_NoDup (l := used)); auto. rewrite U. apply Permutation_flat_map, Permutation_rev.
  - apply Forall_rev. exact F.
Qed.

(* ---------- a run links its store parts ---------- *)
Lemma cond4_in : forall x rest before, cond4 x before rest = true -> exists e, In e rest /\ lacks x e = true.
Proof.
  intros x rest. induction rest as [|e rest IH]; intros before H; [discriminate|].
  cbn [cond4] in H. destruct (lacks x e) eqn:L; [exists e; split; [left; reflexivity|exact L]|].
  destruct (IH _ H) as (e' & I & L'). exists e'. split; [right|]; auto.
Qed.
(* the load parts in any walk are load parts of the trace, of the context and cells *)
Definition lpok (t : trace) (c : nat) (e : ev) : Prop :=
  forall l, elp e = Some l -> is_cas (ei e) = true ->
    exists q w, nth_error t l = Some q /\ pctx q = c /\ pkd q = KCl (icells (ei e)) w.
Lemma vstep_lpok : forall p t c cnt rel act nu k w, Forall (lpok t c) (snd w) ->
  Forall (lpok t c) (snd (vstep p c t cnt rel act nu w k)).
Proof.
  intros p t c cnt rel act nu k [[r used] out] F. cbn [snd] in F. unfold vstep.
  destruct (negb (executes (ins p c k r) r)); [exact F|].
  destruct (ins p c k r) as [m ys cnd|m ys cnd v|m ys cnd ex nw|f|] eqn:I; cbn [snd]; auto;
    constructor; auto; intros l H Hc; cbn [elp ei] in *; try discriminate.
  destruct (take_spec _ _ _ _ _ H) as (q & Hq & P & S & _).
  apply samesig_kcv in S; cbn in S; destruct (pkd q) as [|?|zs w0| |] eqn:K; cbn in S; try discriminate. apply lst_eqb_eq in S. subst zs. eauto.
Qed.
Lemma perform_lpok : forall p t c cnt rel act nu N, Forall (lpok t c) (perform p c t cnt rel act nu N).
Proof.
  intros. unfold perform. apply Forall_rev. unfold wrun.
  induction N as [|N IH]; [constructor|]. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. apply vstep_lpok. exact IH.
Qed.

Lemma part_linked : forall p N t x xs vs l ok, part_ok p N t x -> pkd x = KCs xs vs l ok ->
  exists q w, nth_error t l = Some q /\ pctx q = pctx x /\ pkd q = KCl xs w.
Proof.
  intros p N t x xs vs l ok (_ & _ & H) K.
  assert (E : exists cnt rel act nu e, In e (perform p (pctx x) t cnt rel act nu N) /\
              is_cas (ei e) = true /\ elp e = Some l /\ icells (ei e) = xs).
  { destruct H as [[I _]|[_ (_ & _ & _ & C & _)]].
    - unfold inorder in I. destruct (find _ _) as [e|] eqn:F; [|discriminate]. rewrite K in I.
      apply find_some in F. destruct F as [F _]. unfold actual in F.
      repeat (apply andb_true_iff in I; destruct I as [I ?]).
      match goal with H : lst_eqb (icells _) _ = true |- _ => apply lst_eqb_eq in H end.
      destruct (elp e) as [l'|] eqn:El; [|discriminate].
      match goal with H : Nat.eqb l l' = true |- _ => apply Nat.eqb_eq in H; subst l' end.
      do 4 eexists. exists e. split; [exact F|]. auto.
    - specialize (C nuact). apply cond4_in in C. destruct C as (e & In_ & L).
      apply lacks_kcv_of in L. cbn [fst psig] in L. rewrite K in L. unfold lacks_kcv in L. unfold with_x in In_. destruct (ei e) eqn:I; try discriminate.
      repeat (apply andb_true_iff in L; destruct L as [L ?]). destruct (elp e) as [l'|] eqn:El; [|discriminate].
      apply Nat.eqb_eq in L. subst l'.
      match goal with H : lst_eqb (icells _) _ = true |- _ => apply lst_eqb_eq in H end.
      do 4 eexists. exists e. split; [exact In_|]. rewrite I. auto. }
  destruct E as (cnt & rel & act & nu & e & In_ & Ca & El & Ic).
  pose proof (perform_lpok p t (pctx x) cnt rel act nu N) as F. rewrite Forall_forall in F.
  rewrite <- Ic. exact (F e In_ l El Ca).
Qed.

Lemma run_linked : forall p N t, run p N t -> linked t.
Proof.
  intros p N t R. induction R as [|t x R IH S Sat].
  - intros s q xs vs l ok H. destruct s; discriminate.
  - intros s q xs vs l ok H K. destruct (lt_dec s (length t)) as [L|L].
    + rewrite nth_error_app1 in H by exact L. destruct (IH s q xs vs l ok H K) as (q' & w & Hq & P).
      exists q', w. split; auto. rewrite nth_error_app1; auto. apply nth_error_Some. congruence.
    + rewrite nth_error_app2 in H by lia. destruct (s - length t) as [|d]; [|destruct d; discriminate].
      injection H as <-. destruct (part_linked p N t x xs vs l ok S K) as (q' & w & Hq & P).
      exists q', w. split; auto. rewrite nth_error_app1; auto. apply nth_error_Some. congruence.
Qed.

(* a write observed is a write of that cell *)
Definition obs_w (t : trace) : Prop :=
  forall s q x w, nth_error t s = Some q -> obsat (pobs q) x = Some w ->
    w < length t /\ exists q', nth_error t w = Some q' /\ In x (wcells (pkd q')).
Lemma obsat_in : forall o x w, obsat o x = Some w -> In (x, Some w) o.
Proof.
  induction o as [|[y z] o IH]; intros x w H; [discriminate|]. cbn in H.
  destruct (Nat.eqb_spec x y) as [->|N]; [left; congruence|right; auto].
Qed.
Lemma run_obs : forall p N t, run p N t -> obs_w t.
Proof.
  intros p N t R. induction R as [|t x R IH S Sat].
  - intros s q y w H. destruct s; discriminate.
  - intros s q y w H O.
    assert (G : w < length t /\ exists q', nth_error t w = Some q' /\ In y (wcells (pkd q'))).
    { destruct (lt_dec s (length t)) as [L|L].
      - rewrite nth_error_app1 in H by exact L. exact (IH s q y w H O).
      - rewrite nth_error_app2 in H by lia. destruct (s - length t) as [|d]; [|destruct d; discriminate].
        injection H as <-. destruct S as (_ & Sh & _). apply obsat_in in O. unfold shape_okb in Sh.
        assert (B : forall xs, obs_okb t xs (pobs x) = true ->
                  w < length t /\ exists q', nth_error t w = Some q' /\ In y (wcells (pkd q'))).
        { intros xs B. unfold obs_okb in B. apply andb_true_iff in B. destruct B as [_ B].
          rewrite forallb_forall in B. specialize (B _ O). cbn [snd fst] in B.
          destruct (nth_error t w) as [q'|] eqn:E; [|discriminate]. split; [apply nth_error_Some; congruence|].
          exists q'. split; auto. apply memn_in. exact B. }
        destruct (pkd x); try (eapply B; exact Sh); destruct (pobs x); try discriminate; destruct O. }
    destruct G as (L & q' & Hq & I). rewrite length_app. split; [lia|]. exists q'. split; auto.
    rewrite nth_error_app1; auto.
Qed.

(* ---------- the accesses ---------- *)
Lemma flat_one : forall (X Y : Type) (g : X -> list Y) a, flat_map g [a] = g a.
Proof. intros. cbn [flat_map]. apply app_nil_r. Qed.
Lemma over_pairs : forall (X Y : Type) (h : nat -> list X) (g : nat * X -> list Y) l,
  flat_map g (flat_map (fun c => map (fun e => (c, e)) (h c)) l) = flat_map (fun c => flat_map (fun e => g (c, e)) (h c)) l.
Proof.
  intros X Y h g l. induction l as [|c l IH]; [reflexivity|]. cbn [flat_map]. rewrite flat_map_app, IH. f_equal.
  generalize (h c). intros m. induction m as [|e m IHm]; [reflexivity|]. cbn [map flat_map]. f_equal. exact IHm.
Qed.
Lemma mkacc_in : forall t K c e a, In a (mkacc t K c e) ->
  isacc (ei e) = true /\ In (aid a) (parts_of e) /\
  awrites a = match esp e with Some s => map (fun x => (x, s)) (icells (ei e)) | None => [] end /\
  areads a = match elp e with Some l => partobs t l | None => [] end.
Proof.
  intros t K c e a H. unfold mkacc in H. destruct (isacc (ei e)) eqn:I; [|destruct H]. cbn [negb] in H.
  unfold parts_of. destruct (elp e) as [l|]; destruct (esp e) as [s|]; cbn [opt app]; try destruct H as [<-|[]]; try destruct H;
    cbn; auto.
Qed.
Lemma mkacc_one : forall t K c e, length (mkacc t K c e) <= 1.
Proof.
  intros. unfold mkacc. destruct (negb _); [cbn; lia|]. destruct (elp e); destruct (esp e); cbn; lia.
Qed.

Lemma NoDup_disj : forall (a b : list nat) z, NoDup (a ++ b) -> In z a -> In z b -> False.
Proof.
  intros a b z N Ia Ib. apply in_split in Ia. destruct Ia as (p1 & p2 & ->). rewrite <- app_assoc in N.
  cbn [app] in N. apply NoDup_remove_2 in N. apply N. rewrite !in_app_iff. auto.
Qed.

Lemma NoDup_pick : forall (X : Type) (f : X -> list nat) (g : X -> list nat) (l : list X),
  NoDup (flat_map f l) -> (forall e, In e l -> NoDup (g e) /\ incl (g e) (f e)) -> NoDup (flat_map g l).
Proof.
  intros X f g l. induction l as [|e l IH]; intros N H; [constructor|]. cbn [flat_map] in *.
  apply NoDup_app.
  - apply H. left. reflexivity.
  - apply IH; [|intros e' I; apply H; right; exact I].
    clear - N. induction (f e) as [|c r IHr]; [exact N|]. apply IHr. cbn in N. apply NoDup_cons_iff in N. apply N.
  - intros z I J. apply in_flat_map in J. destruct J as (e' & Ie & J).
    apply (NoDup_disj (f e) (flat_map f l) z N).
    + apply H; [left; reflexivity|exact I].
    + apply in_flat_map. exists e'. split; auto. apply H; [right; exact Ie|exact J].
Qed.

Theorem accs_awf : forall p N t, run p N t -> finishedb p N t = true ->
  awf (tcells (accs p N t)) (accs p N t).
Proof.
  intros p N t R Fin. pose proof (run_linked _ _ _ R) as Lk. pose proof (run_obs _ _ _ R) as Ob.
  set (K := knows t).
  set (evs_ := flat_map (fun c => map (fun e => (c, e)) (actual p t c N)) (seq 0 (length p))).
  assert (A_ : accs p N t = flat_map (fun q => mkacc t K (fst q) (snd q)) evs_).
  { unfold accs, evs_. fold K. rewrite over_pairs. reflexivity. }
  assert (In_ev : forall c e, In (c, e) evs_ -> In c (seq 0 (length p)) /\ In e (actual p t c N)).
  { intros c e I. unfold evs_ in I. apply in_flat_map in I. destruct I as (c' & Ic & I). apply in_map_iff in I.
    destruct I as (e' & E & I). injection E as <- <-. auto. }
  assert (Ev : forall c e, In (c, e) evs_ -> evok_ t c e).
  { intros c e I. destruct (In_ev _ _ I) as [_ Ie]. destruct (actual_winv p t c N Lk) as [_ F].
    rewrite Forall_forall in F. auto. }
  (* no part belongs to two evaluations, of one context or of two *)
  assert (All : NoDup (flat_map (fun q => parts_of (snd q)) evs_)).
  { assert (E : flat_map (fun q => parts_of (snd q)) evs_ = flat_map (fun c => flat_map parts_of (actual p t c N)) (seq 0 (length p))).
    { unfold evs_. rewrite over_pairs. reflexivity. }
    rewrite E. clear E.
    assert (Own : forall c z, In z (flat_map parts_of (actual p t c N)) -> own t c z = true).
    { intros c z I. apply in_flat_map in I. destruct I as (e & Ie & Iz). destruct (actual_winv p t c N Lk) as [_ F].
      rewrite Forall_forall in F. destruct (F e Ie) as (Hl & Hs & _). unfold parts_of in Iz. apply in_app_iff in Iz.
      unfold own. destruct Iz as [Iz|Iz].
      - destruct (esp e) as [s|]; [|destruct Iz]. destruct Iz as [<-|[]].
        destruct (Hs s eq_refl) as (q & -> & <- & _). apply Nat.eqb_refl.
      - destruct (elp e) as [l|]; [|destruct Iz]. destruct Iz as [<-|[]].
        destruct (Hl l eq_refl) as (q & -> & <- & _). apply Nat.eqb_refl. }
    pose proof (seq_NoDup (length p) 0) as Ns. revert Ns. generalize (seq 0 (length p)). intros l Ns. induction l as [|c l IH]; [constructor|].
    apply NoDup_cons_iff in Ns. destruct Ns as [Nc Ns]. cbn [flat_map]. apply NoDup_app.
    - apply actual_winv. exact Lk.
    - exact (IH Ns).
    - intros z I J. apply in_flat_map in J. destruct J as (c' & Ic & J). apply Own in I. apply Own in J.
      unfold own in I, J. destruct (nth_error t z) as [q|]; [|discriminate]. apply Nat.eqb_eq in I, J.
      apply Nc. congruence. }
  constructor.
  - rewrite A_. assert (E : forall l, map aid (flat_map (fun q => mkacc t K (fst q) (snd q)) l)
                        = flat_map (fun q => map aid (mkacc t K (fst q) (snd q))) l).
    { induction l as [|q l IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH. reflexivity. }
    rewrite E. apply (NoDup_pick _ (fun q => parts_of (snd q))); [exact All|]. intros [c e] _. cbn [fst snd]. split.
    + pose proof (mkacc_one t K c e) as L. destruct (mkacc t K c e) as [|a [|b r]]; cbn in L |- *; try lia;
        repeat constructor; intros [].
    + intros z I. apply in_map_iff in I. destruct I as (a & <- & I). apply (mkacc_in _ _ _ _ _ I).
  - intros x. unfold writes_on. rewrite A_.
    assert (E : forall (f : acc -> list nat) (l : list (nat * ev)),
              flat_map f (flat_map (fun q => mkacc t K (fst q) (snd q)) l)
              = flat_map (fun q => flat_map f (mkacc t K (fst q) (snd q))) l).
    { intros f. induction l as [|q l IH]; [reflexivity|]. cbn [flat_map]. rewrite flat_map_app, IH. reflexivity. }
    rewrite E. apply (NoDup_pick _ (fun q => parts_of (snd q))); [exact All|]. intros [c e] I. cbn [fst snd].
    assert (W : forall a, In a (mkacc t K c e) ->
              flat_map (fun xw : nat * wid => if Nat.eqb (fst xw) x then [snd xw] else []) (awrites a)
              = match esp e with Some s => if memn x (icells (ei e)) then [s] else [] | None => [] end).
    { intros a Ia. destruct (mkacc_in _ _ _ _ _ Ia) as (_ & _ & -> & _). destruct (esp e) as [s|]; [|reflexivity].
      destruct (Ev _ _ I) as (_ & _ & Nd). induction (icells (ei e)) as [|y l IH]; [reflexivity|].
      apply NoDup_cons_iff in Nd. destruct Nd as [Ny Nd]. cbn [map flat_map fst snd]. rewrite (IH Nd).
      unfold memn. cbn [existsb]. rewrite (Nat.eqb_sym y x). destruct (Nat.eqb_spec x y) as [->|]; [|reflexivity].
      cbn [orb app]. destruct (existsb (Nat.eqb y) l) eqn:M; [|reflexivity].
      apply existsb_exists in M. destruct M as (z & Iz & Q). apply Nat.eqb_eq in Q. subst. contradiction. }
    pose proof (mkacc_one t K c e) as L. destruct (mkacc t K c e) as [|a [|b r]] eqn:M; cbn in L; try lia.
    + split; [constructor|intros z []].
    + rewrite flat_one. rewrite (W a (or_introl eq_refl)).
      
      destruct (esp e) as [s|] eqn:Es; [|split; [constructor|intros z []]].
      destruct (memn x (icells (ei e))); [|split; [constructor|intros z []]].
      split; [repeat constructor; intros []|]. intros z [<-|[]]. unfold parts_of. rewrite Es. left. reflexivity.
  - intros a x w Ia J. unfold tcells. apply nodup_In. apply in_flat_map. exists a. split; auto.
    apply in_or_app. right. apply in_map_iff. exists (x, w). auto.
  - intros a x Ia Rd. unfold tcells. apply nodup_In. apply in_flat_map. exists a. split; auto. apply in_or_app. left. exact Rd.
  - intros a x w Ia Rd O. rewrite A_ in Ia. apply in_flat_map in Ia. destruct Ia as ([c e] & Ie & Ia). cbn [fst snd] in Ia.
    destruct (mkacc_in _ _ _ _ _ Ia) as (_ & _ & _ & Er). rewrite Er in O. destruct (elp e) as [l|]; [|discriminate].
    unfold partobs in O. destruct (nth_error t l) as [q|] eqn:Hq; [|discriminate].
    destruct (Ob l q x w Hq O) as (Lw & q' & Hw & Ix).
    (* the part w belongs to an evaluation, as its store part *)
    unfold finishedb in Fin. rewrite forallb_forall in Fin.
    assert (Ic : In (pctx q') (seq 0 (length p))).
    { apply in_seq. split; [lia|]. cbn.
      clear - R Hw. revert w q' Hw. induction R as [|t x R IH S Sat]; intros w q' Hw; [destruct w; discriminate|].
      destruct (lt_dec w (length t)) as [L|L].
      - rewrite nth_error_app1 in Hw by exact L. exact (IH _ _ Hw).
      - rewrite nth_error_app2 in Hw by lia. destruct (w - length t) as [|d]; [|destruct d; discriminate].
        injection Hw as <-. apply S. }
    specialize (Fin _ Ic). unfold ctx_finished in Fin. apply andb_true_iff in Fin. destruct Fin as [Fin _].
    apply andb_true_iff in Fin. destruct Fin as [_ U]. unfold used_all in U. rewrite forallb_forall in U.
    specialize (U w). rewrite Hw, Nat.eqb_refl in U. cbn [negb orb] in U.
    assert (Iw : In w (seq 0 (length t))) by (apply in_seq; lia). specialize (U Iw). apply memn_in in U.
    apply in_flat_map in U. destruct U as (e' & Ie' & U).
    destruct (actual_winv p t (pctx q') N Lk) as [_ F]. rewrite Forall_forall in F. destruct (F e' Ie') as (Hl & Hs & _).
    assert (Es : esp e' = Some w).
    { apply in_app_iff in U. destruct U as [U|U].
      - destruct (elp e') as [a0|]; [|destruct U]. destruct U as [<-|[]].
        destruct (Hl a0 eq_refl) as (q2 & H2 & _ & Wc). rewrite Hw in H2. injection H2 as <-. rewrite Wc in Ix. destruct Ix.
      - destruct (esp e') as [a0|]; [|destruct U]. destruct U as [<-|[]]. reflexivity. }
    destruct (Hs w Es) as (q2 & H2 & _ & Wc). rewrite Hw in H2. injection H2 as <-.
    assert (Ac : isacc (ei e') = true).
    { destruct (isacc (ei e')) eqn:Q; auto. exfalso.
      (* an evaluation that is no access takes a fence's part, which writes nothing *)
      assert (G : forall c, Forall (fun e => isacc (ei e) = false -> forall s q, esp e = Some s -> nth_error t s = Some q ->
                  wcells (pkd q) = []) (actual p t c N)).
      { intros c0. unfold actual, perform. apply Forall_rev. unfold wrun. clear.
        induction N as [|M IH]; [constructor|]. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add].
        destruct (fold_left _ _ _) as [[r0 used] out]. cbn [snd] in IH. unfold vstep.
        destruct (negb _); [exact IH|]. destruct (ins p c0 M r0); cbn [snd]; auto; constructor; auto;
          intros Hn s0 q0 Es Hq0; cbn [ei isacc esp] in *; try discriminate.
        destruct (take_spec _ _ _ _ _ Es) as (q1 & H1 & _ & S & _). rewrite Hq0 in H1. injection H1 as <-.
        apply samesig_kcv in S; cbn in S; destruct (pkd q0); cbn in S; try discriminate; reflexivity. }
      specialize (G (pctx q')). rewrite Forall_forall in G. rewrite (G e' Ie' Q w q' Es Hw) in Ix. destruct Ix. }
    rewrite (Wc Ac) in Ix. apply in_writes_on.
    assert (Ie2 : In (pctx q', e') evs_).
    { unfold evs_. apply in_flat_map. exists (pctx q'). split; auto. apply in_map. exact Ie'. }
    assert (Ex : exists a0, In a0 (mkacc t K (pctx q') e') /\ In (x, w) (awrites a0)).
    { unfold mkacc. rewrite Ac, Es. cbn [negb]. assert (Iv : In (x, w) (map (fun y => (y, w)) (icells (ei e'))))
        by (apply in_map_iff; exists x; auto).
      destruct (elp e'); eexists; (split; [left; reflexivity|exact Iv]). }
    destruct Ex as (a0 & I0 & J0). exists a0. split; auto. rewrite A_. apply in_flat_map. exists (pctx q', e'). auto.
  - intros a x w w' Ia J J'. rewrite A_ in Ia. apply in_flat_map in Ia. destruct Ia as ([c e] & _ & Ia).
    destruct (mkacc_in _ _ _ _ _ Ia) as (_ & _ & Ew & _). cbn [snd] in Ew. rewrite Ew in J, J'. destruct (esp e) as [s|]; [|simpl in J; destruct J].
    apply in_map_iff in J, J'. destruct J as (y & E & _), J' as (y' & E' & _). congruence.
Qed.

Section Walks.
Variables (p : prog) (N : nat).
(* ---------- what is at a walk of N slots stays in every longer one ---------- *)
Lemma walk_longer : forall c t cnt rel nu n m, n <= m ->
  exists l, perform p c t cnt rel false nu m = perform p c t cnt rel false nu n ++ l.
Proof.
  intros c t cnt rel nu n m L. induction L as [|m L (l & IH)]; [exists []; rewrite app_nil_r; reflexivity|].
  unfold perform, wrun in *. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add].
  destruct (fold_left _ (seq 0 m) _) as [[r u] o]. unfold vstep. destruct (negb _); [exists l; exact IH|].
  cbn [snd] in IH.
  destruct (ins p c m r); cbn [snd rev]; rewrite ?IH; try (eexists (l ++ [_]); apply eq_sym, app_assoc).
  exists l. reflexivity.
Qed.
Lemma run_part : forall t n x, run p N t -> nth_error t n = Some x -> part_ok p N (firstn n t) x.
Proof.
  intros t n x R. induction R as [|t y R IH Ok Sa]; intros H; [destruct n; discriminate|].
  destruct (lt_dec n (length t)) as [L|L].
  - rewrite nth_error_app1 in H by exact L. rewrite firstn_app. replace (n - length t) with 0 by lia.
    rewrite firstn_O, app_nil_r. exact (IH H).
  - rewrite nth_error_app2 in H by lia. destruct (n - length t) as [|m] eqn:D; [|destruct m; discriminate].
    injection H as <-. replace n with (length t) by lia.
    rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r. exact Ok.
Qed.

Lemma crel_none : forall c l, (forall q, In q l -> prel q = []) -> crel l c = [].
Proof.
  intros c l. unfold crel. induction l as [|a l IH]; intros H; [reflexivity|]. cbn [flat_map].
  rewrite (H a (or_introl eq_refl)). destruct (pctx a =? c); cbn [app]; apply IH; intros q I; apply H; right; exact I.
Qed.

End Walks.
End WithInit.

Lemma acyclic_rank : forall (l : list (nat * nat)) (f : nat -> nat),
  forallb (fun e => Nat.ltb (f (fst e)) (f (snd e))) l = true -> acyclic l.
Proof.
  intros l f H a C. assert (M : forall x y, clos_trans nat (erel l) x y -> f x < f y).
  { intros x y T. induction T as [x y Ed|x y z _ IH1 _ IH2]; [|lia].
    unfold erel in Ed. rewrite forallb_forall in H. specialize (H _ Ed). apply Nat.ltb_lt in H. exact H. }
  specialize (M a a C). lia.
Qed.

Lemma nothing : forall l, Model.consistent [] l = true.
Proof.
  intros l. unfold Model.consistent. apply forallb_forall. intros e _. cbn [forallb existsb negb andb].
  rewrite orb_true_r. destruct (is_cas (ei e)); reflexivity.
Qed.
