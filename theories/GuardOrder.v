(* The time of a guard() in a finished admissible execution.  A guard() is four evaluations, tied each to
   its own pair, and has one time all the same: that of the later of the two first evaluations, one of
   the load side and one of the store side (gtm).  Every access before it has happened by then but for
   a store back, and every part of an access after it happens later.  hb a b: a guard() after a
   happened no later than a guard() before b.  What such a pair makes an antecedent is here; that hb
   and the conflicts have no cycle is ConflictOrder.v's.  From that and the key lemma, the conflict
   edges and programme order have no cycle (cf_po_acyclic, stated for any relations with the properties
   used). *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence.
Import ListNotations.

(* ---------- C ---------- *)
Section C.
Variables (po hb cf : nat -> nat -> Prop).
Hypothesis po_trans : forall a b d, po a b -> po b d -> po a d.
Hypothesis po_irr : forall a, ~ po a a.
(* a programme order step has a guard() between, or the first is not followed by one *)
Variable unfollowed : nat -> Prop.
Hypothesis po_split : forall p s, po p s -> hb p s \/ (~ hb p s /\ unfollowed p).
Hypothesis key : forall z p, cf z p -> unfollowed p -> hb z p.            (* the key lemma *)
Hypothesis hb_po : forall z p s, hb z p -> po p s -> hb z s.
Hypothesis base : forall a, ~ clos_trans nat (fun a b => cf a b \/ hb a b) a a.

Let E a b := cf a b \/ po a b \/ hb a b.
Inductive path : nat -> nat -> nat -> Prop :=
| p1 : forall a b, E a b -> path 1 a b
| pS : forall n a x b, path n a x -> E x b -> path (S n) a b.
Lemma path_pos : forall n a b, path n a b -> 1 <= n.
Proof. intros n a b H. induction H; lia. Qed.
Lemma path_app : forall n m a x b, path n a x -> path m x b -> path (n + m) a b.
Proof.
  intros n m a x b H K. induction K as [x b e|m x y b K IH e].
  - rewrite Nat.add_1_r. exact (pS _ _ _ _ H e).
  - rewrite <- plus_n_Sm. exact (pS _ _ _ _ (IH H) e).
Qed.
Let good a b := cf a b \/ hb a b.
Let bad p s := po p s /\ ~ hb p s.
(* a path is made of good edges only, or has a bad one *)
Lemma split_path : forall n a b, path n a b -> clos_trans nat good a b \/
  exists i j p s, bad p s /\ i + j + 1 = n /\ (i = 0 /\ a = p \/ path i a p) /\ (j = 0 /\ s = b \/ path j s b).
Proof.
  intros n a b H.
  assert (One : forall x y, E x y -> good x y \/ bad x y).
  { intros x y [C_|[P|B]]; [left; left; exact C_| |left; right; exact B].
    destruct (po_split x y P) as [B|[N _]]; [left; right; exact B|right; split; auto]. }
  induction H as [a b e|n a x b H IH e].
  - destruct (One _ _ e) as [g|bd]; [left; apply t_step; exact g|]. right. exists 0, 0, a, b.
    split; [exact bd|]. split; [reflexivity|]. split; left; auto.
  - destruct IH as [C_|(i & j & p & s & Bd & L & P & Q)].
    + destruct (One _ _ e) as [g|bd]; [left; exact (t_trans _ _ _ _ _ C_ (t_step _ _ _ _ g))|].
      right. exists n, 0, x, b. split; [exact bd|]. split; [lia|]. split; [right; exact H|left; auto].
    + right. exists i, (S j), p, s. split; [exact Bd|]. split; [lia|]. split; [exact P|]. right.
      destruct Q as [[-> ->]|Q]; [apply p1; exact e|exact (pS _ _ _ _ Q e)].
Qed.
Lemma no_cycle : forall n a, ~ path n a a.
Proof.
  induction n as [n IH] using lt_wf_ind. intros a H.
  destruct (split_path n a a H) as [C_|(i & j & p & s & [Pps Nhb] & L & P & Q)].
  { exact (base a C_). }
  (* rotate: from s round to p *)
  assert (Around : (n = 1 /\ p = s) \/ path (i + j) s p).
  { destruct P as [[-> ->]|P], Q as [[-> ->]|Q].
    - left. split; [lia|reflexivity].
    - right. exact Q.
    - right. rewrite Nat.add_0_r. exact P.
    - right. rewrite Nat.add_comm. exact (path_app _ _ _ _ _ Q P). }
  destruct Around as [[_ ->]|R]; [exact (po_irr _ Pps)|].
  assert (Last : exists z, E z p /\ (i + j = 1 /\ z = s \/ path (i + j - 1) s z)).
  { inversion R as [x y e Hn Hx Hy|m x z y R' e Hn Hx Hy]; subst.
    - exists s. split; [exact e|]. left. auto.
    - exists z. split; [exact e|]. right. assert (Em : i + j - 1 = m) by lia. rewrite ?Em. cbn [Nat.sub]. rewrite ?Nat.sub_0_r. exact R'. }
  destruct Last as (z & Ez & Tail).
  assert (Short : E z s).
  { destruct (po_split p s Pps) as [B|[_ U]]; [contradiction|]. destruct Ez as [Cz|[Pz|Bz]].
    - right. right. exact (hb_po z p s (key z p Cz U) Pps).
    - right. left. exact (po_trans _ _ _ Pz Pps).
    - right. right. exact (hb_po z p s Bz Pps). }
  destruct Tail as [[Hij ->]|Tail].
  - apply (IH 1 ltac:(lia) s). apply p1. exact Short.
  - pose proof (path_pos _ _ _ Tail).
    apply (IH (S (i + j - 1)) ltac:(lia) z). exact (path_app 1 (i + j - 1) z s z (p1 _ _ Short) Tail).
Qed.
Theorem cf_po_acyclic : forall a, ~ clos_trans nat (fun a b => cf a b \/ po a b) a a.
Proof.
  intros a H.
  assert (P : forall x y, clos_trans nat (fun a b => cf a b \/ po a b) x y -> exists n, path n x y).
  { intros x y Q. induction Q as [x y [C_|P]|x y z _ (n & A) _ (m & B)].
    - exists 1. apply p1. left. exact C_.
    - exists 1. apply p1. right. left. exact P.
    - exists (n + m). exact (path_app _ _ _ _ _ A B). }
  destruct (P a a H) as (n & Q). exact (no_cycle n a Q).
Qed.
End C.

(* ---------- G ---------- *)
Section WithInit.
Context {Ini : Init}.
Section Main.
Variables (p : prog) (N : nat) (T : trace).
Hypotheses (W : wf p) (CF : cellful p) (Bd : bounded p N).
Hypotheses (R : run p N T) (Fin : finishedb p N T = true).
Variable wo : cell -> list wid.
Let A := accs p N T.
Hypothesis Ord : ordered (tcells A) A wo.
Let Wfa : awf (tcells A) A := accs_awf p N T R Fin.
Let Lk : linked T := run_linked p N T R.

(* FFull happens after every part of every evaluation before it *)
Definition gs (c : nat) (g : ev) (t : nat) : Prop := In g (fin p N T c) /\ ei g = IFn FFull /\ esp g = Some t.
Lemma single_after : forall c g t u n, gs c g t -> In u (fin p N T c) -> eslot u < eslot g -> In n (parts_of u) -> n < t.
Proof.
  intros c g t u n (Ig & Eg & Sg) Iu L Pn.
  destruct (ev_St p c T N g Lk Ig) as (_ & Hs & _). destruct (Hs t Sg) as (x & Hx & Cx & _).
  destruct (ev_pushed p c T N g Ig) as (_ & _ & Eo & Eig).
  destruct (step_shape p T c (eslot g) g Eo) as (S_ & _ & _).
  assert (Kx : pkd x = KF FFull).
  { assert (Ei : ins p c (eslot g) (rg_ (St p c T (eslot g))) = IFn FFull) by (rewrite <- Eig; exact Eg).
    destruct (sh_fn _ _ _ _ _ _ _ S_ FFull Ei) as (_ & Sp). rewrite Sg in Sp. symmetry in Sp.
    destruct (take_spec _ _ _ _ _ Sp) as (q & Hq & _ & Sig & _). rewrite Hx in Hq. injection Hq as <-.
    apply samesig_kcv in Sig; cbn [fst] in Sig; revert Sig; destruct (pkd x) as [| | | |h]; intros Sig; cbn in Sig; try discriminate. apply fk_eqb_eq in Sig. congruence. }
  destruct (firstn_snoc T t x Hx) as (_ & E2 & Ln). set (t0 := firstn t T) in *. set (rest := skipn (S t) T) in *.
  assert (Rtx : run p N (t0 ++ [x])).
  { apply (run_prefix p N _ rest). rewrite <- app_assoc. cbn [app]. rewrite <- E2. exact R. }
  destruct (run_inv _ _ _ _ Rtx) as [Rt Px].
  destruct Px as (_ & _ & [[Io _]|[_ (Es & _)]]).
  2:{ unfold early_static in Es. rewrite Kx in Es. cbn in Es. discriminate. }
  rewrite inorder_fits, Cx in Io.
  destruct (front_exists p N c t0 0 ltac:(lia)) as (m & _ & Fr); [intros ? []|].
  rewrite (front_find p N c t0 m Fr) in Io. destruct (Nat.ltb_spec m N) as [Lm|Lm]; [|discriminate].
  pose proof Fr as (_ & Dn & F). destruct (F Lm) as (et & Eot & _).
  rewrite Eot in Io. cbn [rev] in Io. rewrite nth_error_app2 in Io by (rewrite length_rev; lia).
  rewrite length_rev, Nat.sub_diag in Io. cbn in Io. unfold fits, psig in Io. cbn [fst snd] in Io. rewrite Kx in Io.
  assert (Fr_ : front p N (pctx x) t0 m) by (rewrite Cx; exact Fr).
  destruct (St_T p N T R t0 x rest m E2 Fr_) as [ES _]. rewrite Cx in ES.
  (* the execution's evaluation at slot m takes the guard part *)
  assert (At : exists em, outs (St p c T (S m)) = em :: outs (St p c T m) /\ In t (parts_of em)).
  { rewrite St_S in Eot |- *. unfold stp, vstep, outs in Eot |- *. rewrite ES.
    pose proof (run_linked _ _ _ Rt) as Lkt_.
    assert (Uo : ~ In t (used_ (St p c t0 m))). { intros I. pose proof (used_lt p c t0 m t Lkt_ I). lia. }
    unfold used_ in Uo. destruct (St p c t0 m) as [[r1 u1] o1]. cbn [fst snd] in *.
    destruct (negb _); [apply (f_equal (@length _)) in Eot; cbn in Eot; lia|].
    destruct (ins p c m r1) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I; cbn [snd] in Eot |- *;
      try (apply (f_equal (@length _)) in Eot; cbn in Eot; lia);
      injection Eot as Et; rewrite <- Et in Io; unfold lacks, lacks_kcv, sameops in Io; cbn [fst snd ei elp esp] in Io; try discriminate Io.
    apply andb_prop in Io. destruct Io as [Io _]. apply andb_true_iff in Io. destruct Io as [I1 I2]. apply fk_eqb_eq in I2. subst f.
    eexists. split; [reflexivity|]. unfold parts_of. cbn [esp elp].
    destruct (take t0 c (KF FFull, opT ty0) u1) eqn:Tk; [cbn in I1; discriminate|].
    assert (TT : take T c (KF FFull, opT ty0) u1 = Some t).
    { rewrite E2. change (x :: rest) with ([x] ++ rest). rewrite app_assoc. apply take_app.
      rewrite take_new by exact Tk. rewrite Cx, Nat.eqb_refl, Ln.
      rewrite (samesig_part x (KF FFull) ty0) by (rewrite Kx; reflexivity). cbn [andb].
      destruct (memn t u1) eqn:M; [|reflexivity]. apply memn_in in M. contradiction. }
    rewrite TT. left. reflexivity. }
  destruct At as (em & Eom & Pm).
  assert (Iem : In em (fin p N T c)).
  { apply (in_fin p N T c (S m)); [lia|]. rewrite Eom. left. reflexivity. }
  assert (em = g).
  { apply (one p N T R c em g t Iem Ig Pm). apply (sp_in g t Sg). }
  subst em.
  assert (Sm : eslot g = m).
  { pose proof (stp_shape p c T true [] [] (St p c T m) m) as H. rewrite St_S in Eom.
    destruct (pushes p c (St p c T m) m).
    - destruct H as (e9 & E9 & Es9 & _). rewrite E9 in Eom. injection Eom as ->. exact Es9.
    - rewrite H in Eom. apply (f_equal (@length _)) in Eom. cbn in Eom. lia. }
  assert (Iu0 : In u (outs (St p c t0 m))).
  { rewrite <- ES. destruct (ev_pushed p c T N u Iu) as (_ & _ & Eu & _).
    apply (outs_mono p c T (S (eslot u)) m); [lia|]. rewrite Eu. left. reflexivity. }
  rewrite <- Ln. apply (used_lt p c t0 m n (run_linked _ _ _ Rt)).
  rewrite used_parts by exact (run_linked _ _ _ Rt). apply in_flat_map. eauto.
Qed.
(* ---------- a fence with all four properties, as its four evaluations ---------- *)
Lemma happened_mono : forall a b (u : ev), a <= b -> happened (trunc a u) = true -> happened (trunc b u) = true.
Proof.
  intros a b u L H. unfold happened, trunc, cut in *. cbn [ei elp esp eok] in *.
  assert (M : forall o : option nat, isSome (match o with Some l => if Nat.ltb l a then Some l else None | None => None end) = true ->
              isSome (match o with Some l => if Nat.ltb l b then Some l else None | None => None end) = true).
  { intros [l|]; [|auto]. destruct (Nat.ltb_spec l a); [|discriminate]. destruct (Nat.ltb_spec l b); [auto|lia]. }
  destruct (ei u); auto. apply andb_true_iff in H. destruct H as [H1 H2]. apply andb_true_iff. split; [auto|].
  apply orb_true_iff in H2. apply orb_true_iff. destruct H2; auto.
Qed.
(* the evaluation at a later slot, tied to an earlier one, happens after it *)
Lemma tied_after : forall c g t v n, In g (fin p N T c) -> In v (fin p N T c) -> eslot g < eslot v ->
  tiedb (ei g) (ei v) = true -> esp g = Some t -> isacc (ei g) = false -> In n (parts_of v) ->
  happened (trunc n g) = true.
Proof. intros c g t v n Ig Iv L Ti _ _ Pn. exact (tied_order p N T W R Fin c v g n Iv Ig L Ti Pn). Qed.
Lemma fence_happened : forall n f (g : ev) t, ei g = IFn f -> esp g = Some t -> happened (trunc n g) = true -> t < n.
Proof.
  intros n f g t E S H. unfold happened, trunc, cut in H. cbn [ei elp esp eok] in H. rewrite E, S in H.
  destruct (Nat.ltb_spec t n); [assumption|discriminate].
Qed.

(* where the four stand in one guard(): the later of the two first evaluations, one of the load side
   and one of the store side.  Every access before the four has happened by then, every part of an
   access after them happens later, and it is the time of one of the four *)
Theorem four_position : forall c gll gls gss gsl tll tls tss tsl,
  In gll (fin p N T c) -> In gls (fin p N T c) -> In gss (fin p N T c) -> In gsl (fin p N T c) ->
  ei gll = IFn (FW FLl) -> ei gls = IFn (FW FLs) -> ei gss = IFn (FW FSs) -> ei gsl = IFn FSl ->
  esp gll = Some tll -> esp gls = Some tls -> esp gss = Some tss -> esp gsl = Some tsl ->
  let t := Nat.max (Nat.min tll tls) (Nat.min tss tsl) in
  (t = tll \/ t = tls \/ t = tss \/ t = tsl) /\
  (forall u, In u (fin p N T c) -> isacc (ei u) = true ->
     eslot u < eslot gll -> eslot u < eslot gls -> eslot u < eslot gss -> eslot u < eslot gsl ->
     happened (trunc (S t) u) = true) /\
  (forall v n, In v (fin p N T c) -> isacc (ei v) = true ->
     eslot gll < eslot v -> eslot gls < eslot v -> eslot gss < eslot v -> eslot gsl < eslot v ->
     In n (parts_of v) -> t < n).
Proof.
  intros c gll gls gss gsl tll tls tss tsl Ill Ils Iss Isl Ell Els Ess Esl Sll Sls Sss Ssl t.
  split; [unfold t; lia|].
  (* an earlier access has happened by the time of a fence evaluation it is tied to *)
  assert (Bef : forall u g f tg, In u (fin p N T c) -> In g (fin p N T c) -> ei g = IFn f -> esp g = Some tg ->
                eslot u < eslot g -> tiedb (ei u) (ei g) = true -> happened (trunc tg u) = true).
  { intros u g f tg Iu Ig Eg Sg L Ti. exact (tied_order p N T W R Fin c g u tg Ig Iu L Ti (sp_in g tg Sg)). }
  split.
  - intros u Iu Ac L1 L2 L3 L4.
    assert (Side : is_load (ei u) = true \/ is_store (ei u) = true) by (destruct (ei u); cbn in Ac |- *; auto; discriminate Ac).
    destruct Side as [Ld|St].
    + assert (Fst : happened (trunc tll u) = true).
      { apply (Bef u gll (FW FLl) tll); auto. apply tied_b. unfold tied. destruct (ei u); try discriminate Ld; rewrite Ell; do 3 right; left; split; auto. }
      assert (Snd : happened (trunc tls u) = true).
      { apply (Bef u gls (FW FLs) tls); auto. apply tied_b. unfold tied. destruct (ei u); try discriminate Ld; rewrite Els; do 3 right; left; split; auto. }
      apply (happened_mono (Nat.min tll tls)); [unfold t; lia|].
      destruct (Nat.min_spec tll tls) as [[_ ->]|[_ ->]]; assumption.
    + assert (Fst : happened (trunc tss u) = true).
      { apply (Bef u gss (FW FSs) tss); auto. apply tied_b. unfold tied. destruct (ei u); try discriminate St; rewrite Ess; do 4 right; left; split; auto. }
      assert (Snd : happened (trunc tsl u) = true).
      { apply (Bef u gsl FSl tsl); auto. apply tied_b. unfold tied. destruct (ei u); try discriminate St; rewrite Esl; do 4 right; left; split; auto. }
      apply (happened_mono (Nat.min tss tsl)); [unfold t; lia|].
      destruct (Nat.min_spec tss tsl) as [[_ ->]|[_ ->]]; assumption.
  - intros v n Iv Ac L1 L2 L3 L4 Pn.
    assert (Aft : forall g f tg, In g (fin p N T c) -> ei g = IFn f -> esp g = Some tg -> eslot g < eslot v ->
                  tiedb (ei g) (ei v) = true -> tg < n).
    { intros g f tg Ig Eg Sg L Ti. apply (fence_happened n f g tg Eg Sg). exact (tied_order p N T W R Fin c v g n Iv Ig L Ti Pn). }
    assert (Side : is_load (ei v) = true \/ is_store (ei v) = true) by (destruct (ei v); cbn in Ac |- *; auto; discriminate Ac).
    destruct Side as [Ld|St].
    + assert (Fst : tll < n).
      { apply (Aft gll (FW FLl) tll); auto. apply tied_b. unfold tied. rewrite Ell. destruct (ei v); try discriminate Ld; do 5 right; left; split; auto. }
      assert (Snd : tsl < n).
      { apply (Aft gsl FSl tsl); auto. apply tied_b. unfold tied. rewrite Esl. destruct (ei v); try discriminate Ld; do 5 right; left; split; auto. }
      unfold t. lia.
    + assert (Fst : tss < n).
      { apply (Aft gss (FW FSs) tss); auto. apply tied_b. unfold tied. rewrite Ess. destruct (ei v); try discriminate St; do 6 right; left; split; auto. }
      assert (Snd : tls < n).
      { apply (Aft gls (FW FLs) tls); auto. apply tied_b. unfold tied. rewrite Els. destruct (ei v); try discriminate St; do 6 right; left; split; auto. }
      unfold t. lia.
Qed.

(* two guard()s of a context, each written as the four, stand in the order of the programme *)
Theorem four_order : forall c (g : nat -> ev) (h : nat -> ev) (s r : nat -> nat),
  (forall j, j < 4 -> In (g j) (fin p N T c) /\ In (h j) (fin p N T c) /\ eslot (g j) < eslot (h j) /\
     ei (g j) = ei (h j) /\ (ei (g j) = IFn (FW FLl) \/ ei (g j) = IFn (FW FLs) \/ ei (g j) = IFn (FW FSs) \/ ei (g j) = IFn FSl) /\
     esp (g j) = Some (s j) /\ esp (h j) = Some (r j)) ->
  Nat.max (Nat.min (s 0) (s 1)) (Nat.min (s 2) (s 3)) < Nat.max (Nat.min (r 0) (r 1)) (Nat.min (r 2) (r 3)).
Proof.
  intros c g h s r H.
  assert (L : forall j, j < 4 -> s j < r j).
  { intros j Lj. destruct (H j Lj) as (Ig & Ih & Ls & E & K & Sg & Sh).
    assert (Ti : tiedb (ei (g j)) (ei (h j)) = true).
    { rewrite <- E. destruct K as [K|[K|[K|K]]]; rewrite K; reflexivity. }
    pose proof (tied_order p N T W R Fin c (h j) (g j) (r j) Ih Ig Ls Ti (sp_in (h j) (r j) Sh)) as Q.
    destruct K as [K|[K|[K|K]]]; eapply fence_happened; eauto. }
  pose proof (L 0 ltac:(lia)). pose proof (L 1 ltac:(lia)). pose proof (L 2 ltac:(lia)). pose proof (L 3 ltac:(lia)). lia.
Qed.

(* ---------- the time of a guard() ---------- *)
Definition stm (c j : nat) : option nat :=
  match find (fun e => Nat.eqb (eslot e) j) (fin p N T c) with Some e => esp e | None => None end.
(* k: the last slot of a guard() *)
Definition gtm (c k : nat) : option nat :=
  if isw p c (rf p N T c) k then
    match ins p c k (rf p N T c) with
    | IFn FFull => stm c k
    | _ => match stm c (k - 3), stm c (k - 2), stm c (k - 1), stm c k with
           | Some a, Some b, Some d, Some e => Some (Nat.max (Nat.min a d) (Nat.min b e))
           | _, _, _, _ => None end
    end
  else None.
Definition gd (c : nat) (g : ev) (t : nat) : Prop := In g (fin p N T c) /\ gtm c (eslot g) = Some t.
Definition hb (a b : acc) : Prop :=
  In a A /\ In b A /\ exists g1 g2 t1 t2, gd (actx a) g1 t1 /\ gd (actx b) g2 t2 /\
    aslot a < eslot g1 /\ eslot g2 < aslot b /\ t1 <= t2.

Lemma stm_ev : forall c e, In e (fin p N T c) -> stm c (eslot e) = esp e.
Proof. intros c e Ie. unfold stm. rewrite (find_slot p N T c e Ie). reflexivity. Qed.
(* every fence slot of the execution has its evaluation, and that has its part *)
Lemma fence_eval : forall c i f, i < N -> ins p c i (rf p N T c) = IFn f ->
  exists g t, In g (fin p N T c) /\ eslot g = i /\ ei g = IFn f /\ esp g = Some t.
Proof.
  intros c i f Li Gi.
  destruct (slot_ins p N T W c i Li) as [E1 _].
  assert (Gi' : ins p c i (rg_ (St p c T i)) = IFn f) by (etransitivity; [symmetry; exact E1|exact Gi]).
  assert (Pi : pushes p c (St p c T i) i = true) by (unfold pushes; rewrite Gi'; reflexivity).
  pose proof (stp_shape p c T true [] [] (St p c T i) i) as H. rewrite Pi in H.
  destruct H as (g & Eo & Es & Eg). rewrite <- St_S in Eo.
  assert (Ig : In g (fin p N T c)).
  { apply (in_fin p N T c (S i)); [lia|]. rewrite Eo. left. reflexivity. }
  assert (Kg : ei g = IFn f) by (rewrite Eg; exact Gi').
  destruct (final_ev p N T Fin c g Ig) as [Cm _]. unfold complete in Cm. rewrite Kg in Cm.
  destruct (esp g) as [t|] eqn:St_; [|discriminate]. exists g, t. auto.
Qed.
Lemma gd_isw : forall c g t, gd c g t -> isw p c (rf p N T c) (eslot g) = true.
Proof. intros c g t [_ H]. unfold gtm in H. destruct (isw _ _ _ _); [reflexivity|discriminate]. Qed.
(* a guard() of the execution is one evaluation, or four *)
Definition g4 (c : nat) (g : ev) (t : nat) : Prop := exists g0 g1 g2 t0 t1 t2 t3,
  In g0 (fin p N T c) /\ In g1 (fin p N T c) /\ In g2 (fin p N T c) /\ In g (fin p N T c) /\
  3 <= eslot g /\ eslot g0 = eslot g - 3 /\ eslot g1 = eslot g - 2 /\ eslot g2 = eslot g - 1 /\
  ei g0 = IFn (FW FLl) /\ ei g1 = IFn (FW FSs) /\ ei g2 = IFn (FW FLs) /\ ei g = IFn FSl /\
  esp g0 = Some t0 /\ esp g1 = Some t1 /\ esp g2 = Some t2 /\ esp g = Some t3 /\
  t = Nat.max (Nat.min t0 t2) (Nat.min t1 t3).
Lemma gd_cases : forall c g t, gd c g t -> gs c g t \/ g4 c g t.
Proof.
  intros c g t Gd. pose proof (gd_isw c g t Gd) as Iw. destruct Gd as [Ig Tm].
  destruct (ev_ins p N T W c g Ig) as (Eg & _ & Lg).
  unfold gtm in Tm. rewrite Iw in Tm. destruct (isw_cases _ _ _ _ Iw) as [[H _]|(L3 & _ & H0 & H1 & H2 & H3)].
  - left. rewrite H in Tm, Eg. rewrite (stm_ev c g Ig) in Tm. split; auto.
  - right. rewrite H3 in Tm, Eg. cbn [four] in *.
    destruct (fence_eval c (eslot g - 3) _ ltac:(lia) H0) as (g0 & t0 & I0 & S0 & E0 & P0).
    destruct (fence_eval c (eslot g - 2) _ ltac:(lia) H1) as (g1 & t1 & I1 & S1 & E1 & P1).
    destruct (fence_eval c (eslot g - 1) _ ltac:(lia) H2) as (g2 & t2 & I2 & S2 & E2 & P2).
    destruct (fence_eval c (eslot g) _ ltac:(lia) H3) as (g3 & t3 & I3 & S3 & E3 & P3).
    assert (g3 = g) by (apply (outs_one p c T N); auto). subst g3.
    pose proof (stm_ev c g0 I0) as Q0. pose proof (stm_ev c g1 I1) as Q1. pose proof (stm_ev c g2 I2) as Q2.
    rewrite S0, P0 in Q0. rewrite S1, P1 in Q1. rewrite S2, P2 in Q2.
    rewrite Q0, Q1, Q2, (stm_ev c g Ig), P3 in Tm. injection Tm as <-.
    exists g0, g1, g2, t0, t1, t2, t3. repeat (split; [solve [auto]|]). reflexivity.
Qed.
Lemma guard_eval : forall c i, i < N -> isw p c (rf p N T c) i = true -> exists g t, gd c g t /\ eslot g = i.
Proof.
  intros c i Li Iw. unfold gd. destruct (isw_cases _ _ _ _ Iw) as [[H _]|(L3 & _ & H0 & H1 & H2 & H3)].
  - destruct (fence_eval c _ _ Li H) as (g & t & Ig & Sg & Eg & Pg). exists g, t. split; [|exact Sg]. split; [exact Ig|].
    unfold gtm. rewrite Sg, Iw, H, <- Sg, (stm_ev c g Ig). exact Pg.
  - destruct (fence_eval c (i - 3) _ ltac:(lia) H0) as (g0 & t0 & I0 & S0 & E0 & P0).
    destruct (fence_eval c (i - 2) _ ltac:(lia) H1) as (g1 & t1 & I1 & S1 & E1 & P1).
    destruct (fence_eval c (i - 1) _ ltac:(lia) H2) as (g2 & t2 & I2 & S2 & E2 & P2).
    destruct (fence_eval c (i) _ ltac:(lia) H3) as (g3 & t3 & I3 & S3 & E3 & P3).
    pose proof (stm_ev c g0 I0) as Q0. pose proof (stm_ev c g1 I1) as Q1. pose proof (stm_ev c g2 I2) as Q2.
    pose proof (stm_ev c g3 I3) as Q3.
    rewrite S0, P0 in Q0. rewrite S1, P1 in Q1. rewrite S2, P2 in Q2. rewrite S3, P3 in Q3.
    eexists g3, _. split; [|exact S3]. split; [exact I3|]. unfold gtm. rewrite S3, Iw, H3. cbn [four].
    rewrite Q0, Q1, Q2, Q3. reflexivity.
Qed.
Lemma gd_fn : forall c g t, gd c g t -> exists f, ei g = IFn f.
Proof. intros c g t G. destruct (gd_cases c g t G) as [(_ & E & _)|(g0 & g1 & g2 & t0 & t1 & t2 & t3 & H)]; [eauto|]. exists FSl. tauto. Qed.
Lemma gd_noacc : forall c g t, gd c g t -> isacc (ei g) = false.
Proof. intros c g t G. destruct (gd_fn c g t G) as (f & ->). reflexivity. Qed.
Lemma gd_fun : forall c g t t', gd c g t -> gd c g t' -> t = t'.
Proof. intros c g t t' [_ H] [_ H']. congruence. Qed.

(* the parts of an access that a guard() after it waits for: all but a store back *)
Definition eff (e : ev) (n : nat) : Prop :=
  In n (parts_of e) /\ (is_cas (ei e) = true -> eok e = false -> elp e = Some n).
Lemma happened_eff : forall c e m n, In e (fin p N T c) -> isacc (ei e) = true -> happened (trunc m e) = true ->
  eff e n -> n < m.
Proof.
  intros c e m n Ie Ac Hp [Pn Ef].
  destruct (ev_pushed p c T N e Ie) as (_ & _ & Eo & Ei).
  destruct (step_shape p T c (eslot e) e Eo) as (Sh & _ & _).
  assert (Ct : forall o, isSome (cut m o) = true -> forall i, o = Some i -> i < m).
  { intros o H i ->. unfold cut in H. destruct (Nat.ltb_spec i m); [assumption|discriminate]. }
  unfold happened, trunc in Hp. cbn [ei elp esp eok] in Hp. unfold parts_of in Pn. apply in_app_iff in Pn.
  assert (Q : esp e = Some n \/ elp e = Some n).
  { destruct Pn as [Pn|Pn]; [left; destruct (esp e)|right; destruct (elp e)]; cbn in Pn; try contradiction;
      destruct Pn as [<-|[]]; reflexivity. }
  rewrite Ei in Hp, Ac, Ef.
  destruct (ins p c (eslot e) (rg_ (St p c T (eslot e)))) as [md xs g|md xs g v|md xs g en_ nw|f|] eqn:I; try discriminate Ac.
  - destruct (sh_ld _ _ _ _ _ _ _ Sh _ _ _ I) as (_ & E0 & _). destruct Q as [Q|Q]; [congruence|exact (Ct _ Hp n Q)].
  - destruct (sh_st _ _ _ _ _ _ _ Sh _ _ _ _ I) as (E0 & _). destruct Q as [Q|Q]; [exact (Ct _ Hp n Q)|congruence].
  - apply andb_true_iff in Hp. destruct Hp as [H1 H2]. destruct (eok e) eqn:O.
    + cbn [negb] in H2. rewrite orb_false_r in H2. destruct Q as [Q|Q]; [exact (Ct _ H2 n Q)|exact (Ct _ H1 n Q)].
    + exact (Ct _ H1 n (Ef eq_refl eq_refl)).
Qed.
Lemma first_eff : forall c e f, In e (fin p N T c) -> first_part e = Some f -> eff e f.
Proof.
  intros c e f Ie F. split; [exact (first_part_in _ _ F)|]. intros C _.
  destruct (final_ev p N T Fin c e Ie) as [Cm _]. unfold complete in Cm. unfold first_part in F.
  destruct (ei e); try discriminate C. destruct (elp e); [exact F|discriminate Cm].
Qed.
Lemma lp_eff : forall e l, elp e = Some l -> eff e l.
Proof. intros e l E. split; [apply lp_in; exact E|auto]. Qed.
Lemma sp_eff : forall e s, esp e = Some s -> (is_cas (ei e) = true -> eok e = true) -> eff e s.
Proof. intros e s E H. split; [apply sp_in; exact E|]. intros C O. specialize (H C). congruence. Qed.

(* an access before a guard() has happened by its time, but for a store back *)
Lemma guard_after : forall c g t u n, gd c g t -> In u (fin p N T c) -> isacc (ei u) = true -> eslot u < eslot g ->
  eff u n -> n < t.
Proof.
  intros c g t u n Gd Iu Ac L En. destruct (gd_cases c g t Gd) as [G|G].
  - exact (single_after c g t u n G Iu L (proj1 En)).
  - destruct G as (g0 & g1 & g2 & t0 & t1 & t2 & t3 & I0 & I1 & I2 & I3 & L3 & S0 & S1 & S2 & E0 & E1 & E2 & E3 & P0 & P1 & P2 & P3 & Et).
    assert (Ne : forall h f, In h (fin p N T c) -> ei h = IFn f -> eslot u <> eslot h).
    { intros h f Ih Eh Q. assert (u = h) by (apply (outs_one p c T N); auto). subst h. rewrite Eh in Ac. discriminate. }
    pose proof (Ne g0 _ I0 E0). pose proof (Ne g1 _ I1 E1). pose proof (Ne g2 _ I2 E2).
    destruct (four_position c g0 g2 g1 g t0 t2 t1 t3 I0 I2 I1 I3 E0 E2 E1 E3 P0 P2 P1 P3) as (Wh & Bf & _).
    cbv zeta in Wh, Bf. rewrite <- Et in Wh, Bf.
    pose proof (happened_eff c u (S t) n Iu Ac (Bf u Iu Ac ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) En).
    assert (n <> t); [|lia]. intros ->. destruct En as [Pt _].
    assert (Ow : forall h f, In h (fin p N T c) -> ei h = IFn f -> esp h = Some t -> False).
    { intros h f Ih Eh Sh. assert (u = h) by (apply (one p N T R c u h t Iu Ih Pt); apply sp_in; exact Sh).
      subst h. rewrite Eh in Ac. discriminate. }
    destruct Wh as [Q|[Q|[Q|Q]]]; rewrite Q in *; eauto.
Qed.
(* and every part of an access after it happens later *)
Lemma guard_before : forall c g t v n, gd c g t -> In v (fin p N T c) -> isacc (ei v) = true -> eslot g < eslot v ->
  In n (parts_of v) -> t < n.
Proof.
  intros c g t v n Gd Iv Ac L Pn. destruct (gd_cases c g t Gd) as [(Ig & Eg & Sg)|G].
  - assert (Ti : tiedb (ei g) (ei v) = true).
    { rewrite Eg. apply tied_b. apply tied_gop_l. reflexivity. }
    apply (fence_happened n FFull g t Eg Sg). exact (tied_order p N T W R Fin c v g n Iv Ig L Ti Pn).
  - destruct G as (g0 & g1 & g2 & t0 & t1 & t2 & t3 & I0 & I1 & I2 & I3 & L3 & S0 & S1 & S2 & E0 & E1 & E2 & E3 & P0 & P1 & P2 & P3 & Et).
    destruct (four_position c g0 g2 g1 g t0 t2 t1 t3 I0 I2 I1 I3 E0 E2 E1 E3 P0 P2 P1 P3) as (_ & _ & Af).
    cbv zeta in Af. rewrite <- Et in Af. apply (Af v n Iv Ac); auto; lia.
Qed.
(* two guard()s of a context stand in the order of the programme *)
Lemma guard_guard : forall c g t h t', gd c g t -> gd c h t' -> eslot g < eslot h -> t < t'.
Proof.
  intros c g t h t' Gg Gh L.
  assert (Tie : forall a b f f' ta tb, In a (fin p N T c) -> In b (fin p N T c) -> ei a = IFn f -> ei b = IFn f' ->
            tiedb (IFn f) (IFn f') = true -> esp a = Some ta -> esp b = Some tb -> eslot a < eslot b -> ta < tb).
  { intros a b f f' ta tb Ia Ib Ea Eb Ti Sa Sb Lab. apply (fence_happened tb f a ta Ea Sa).
    apply (tied_order p N T W R Fin c b a tb Ib Ia Lab); [rewrite Ea, Eb; exact Ti|apply sp_in; exact Sb]. }
  assert (Ne : forall a b f f', In a (fin p N T c) -> In b (fin p N T c) -> ei a = IFn f -> ei b = IFn f' -> f <> f' -> eslot a <> eslot b).
  { intros a b f f' Ia Ib Ea Eb Nf Q. assert (a = b) by (apply (outs_one p c T N); auto). subst b. congruence. }
  destruct (gd_cases c h t' Gh) as [G|G].
  - destruct (gd_cases c g t Gg) as [(Ig & Eg & Sg)|G2].
    + exact (single_after c h t' g t G Ig L (sp_in g t Sg)).
    + destruct G2 as (g0 & g1 & g2 & t0 & t1 & t2 & t3 & I0 & I1 & I2 & I3 & L3 & S0 & S1 & S2 & E0 & E1 & E2 & E3 & P0 & P1 & P2 & P3 & Et).
      pose proof (single_after c h t' g0 t0 G I0 ltac:(lia) (sp_in _ _ P0)).
      pose proof (single_after c h t' g1 t1 G I1 ltac:(lia) (sp_in _ _ P1)). lia.
  - destruct G as (g0 & g1 & g2 & t0 & t1 & t2 & t3 & I0 & I1 & I2 & I3 & L3 & S0 & S1 & S2 & E0 & E1 & E2 & E3 & P0 & P1 & P2 & P3 & Et).
    destruct (gd_cases c g t Gg) as [(Ig & Eg & Sg)|G2].
    + pose proof (Ne g g0 _ _ Ig I0 Eg E0 ltac:(discriminate)). pose proof (Ne g g1 _ _ Ig I1 Eg E1 ltac:(discriminate)).
      pose proof (Ne g g2 _ _ Ig I2 Eg E2 ltac:(discriminate)).
      pose proof (Tie g g0 _ _ t t0 Ig I0 Eg E0 eq_refl Sg P0 ltac:(lia)).
      pose proof (Tie g g1 _ _ t t1 Ig I1 Eg E1 eq_refl Sg P1 ltac:(lia)).
      pose proof (Tie g g2 _ _ t t2 Ig I2 Eg E2 eq_refl Sg P2 ltac:(lia)).
      pose proof (Tie g h _ _ t t3 Ig I3 Eg E3 eq_refl Sg P3 ltac:(lia)). lia.
    + destruct G2 as (h0 & h1 & h2 & r0 & r1 & r2 & r3 & J0 & J1 & J2 & J3 & M3 & U0 & U1 & U2 & F0 & F1 & F2 & F3 & Q0 & Q1 & Q2 & Q3 & Eu).
      pose proof (Ne g g0 _ _ J3 I0 F3 E0 ltac:(discriminate)). pose proof (Ne g g1 _ _ J3 I1 F3 E1 ltac:(discriminate)).
      pose proof (Ne g g2 _ _ J3 I2 F3 E2 ltac:(discriminate)).
      pose proof (Tie h0 g0 _ _ r0 t0 J0 I0 F0 E0 eq_refl Q0 P0 ltac:(lia)).
      pose proof (Tie h1 g1 _ _ r1 t1 J1 I1 F1 E1 eq_refl Q1 P1 ltac:(lia)).
      pose proof (Tie h2 g2 _ _ r2 t2 J2 I2 F2 E2 eq_refl Q2 P2 ltac:(lia)).
      pose proof (Tie g h _ _ r3 t3 J3 I3 F3 E3 eq_refl Q3 P3 ltac:(lia)). lia.
Qed.
Lemma gd_time : forall c g h t, gd c g t -> gd c h t -> g = h.
Proof.
  intros c g h t G H. destruct (lt_eq_lt_dec (eslot g) (eslot h)) as [[Q|Q]|Q].
  - pose proof (guard_guard c g t h t G H Q). lia.
  - apply (outs_one p c T N); [exact (proj1 G)|exact (proj1 H)|exact Q].
  - pose proof (guard_guard c h t g t H G Q). lia.
Qed.

(* ---------- what a guard() does with what is held and published ---------- *)
Notation K_ := (K T).
Lemma guardk_pub : forall c (B : know), incl (pub B) (pub (guardk c B)).
Proof. intros c B y I. unfold guardk. cbn [pub]. apply add_in. auto. Qed.
Lemma guardk_bnd : forall c (B : know), (forall c0, incl (bnd B c0) (pub B)) ->
  forall c0, incl (bnd (guardk c B) c0) (pub (guardk c B)).
Proof.
  intros c B H c0 y I. unfold guardk in *. cbn [bnd pub] in *. unfold upd in I. destruct (Nat.eqb c0 c).
  - apply add_in in I. destruct I as [I|I]; apply add_in; [left; exact (H _ y I)|right; exact I].
  - apply add_in. left. exact (H _ y I).
Qed.
Lemma pub_grows : forall n A0, incl (pub A0) (pub (kstep T A0 n)).
Proof.
  intros n A0. unfold kstep. destruct (nth_error T n) as [q|]; [|apply incl_refl].
  assert (P1 : forall c f B, incl (pub B) (pub (prop1 T c n f B))).
  { intros c f B. destruct f; cbn [prop1]; try apply guardk_pub; cbn [pub]; apply incl_refl. }
  destruct (pkd q) as [xs|xs vs|xs w|xs vs l ok|f]; cbn [pub]; try apply incl_refl.
  destruct f; cbn [pub]; try apply incl_refl; (eapply incl_tran; [|first [apply guardk_pub | apply P1]]); cbn [pub]; apply incl_refl.
Qed.
Lemma pub_mono : forall a b, a <= b -> incl (pub (K_ a)) (pub (K_ b)).
Proof.
  intros a b L. induction L as [|b L IH]; [apply incl_refl|]. rewrite K_S. eapply incl_tran; [exact IH|apply pub_grows].
Qed.
Lemma bnd_pub : forall n c, incl (bnd (K_ n) c) (pub (K_ n)).
Proof.
  induction n as [|n IH]; intros c; [intros y []|]. rewrite K_S. unfold kstep.
  destruct (nth_error T n) as [q|]; [|apply IH].
  assert (P1 : forall d f B0, (forall c0, incl (bnd B0 c0) (pub B0)) -> forall c0, incl (bnd (prop1 T d n f B0) c0) (pub (prop1 T d n f B0))).
  { intros d f B0 H0 c0. destruct f; cbn [prop1]; try (apply guardk_bnd; exact H0); cbn [bnd pub]; apply H0. }
  cbv zeta.
  destruct (pkd q) as [xs|xs vs|xs w|xs vs l ok|f]; try exact (IH c).
  destruct f; try (cbn [bnd pub]; apply P1; intros c0; exact (IH c0));
    cbn [bnd pub]; apply guardk_bnd; intros c0; exact (IH c0).
Qed.
(* the kinds of a part that has the effect of a fence that withholds loads *)
Definition gkind (k : pk) : bool := match k with KF FFull | KF FSl | KF (FW _) => true | _ => false end.
Lemma kstep_guard : forall g q, nth_error T g = Some q -> gkind (pkd q) = true ->
  held (K_ (S g)) = held (guardk (pctx q) (K_ g)) /\ bnd (K_ (S g)) = bnd (guardk (pctx q) (K_ g)) /\
  pub (K_ (S g)) = pub (guardk (pctx q) (K_ g)).
Proof.
  intros g q H E. rewrite K_S. unfold kstep. rewrite H. destruct (pkd q) as [| | | |f]; try discriminate E.
  destruct f; try discriminate E; cbn [prop1]; repeat split.
Qed.
Lemma guard_publishes : forall g q, nth_error T g = Some q -> gkind (pkd q) = true ->
  incl (held (K_ g) (pctx q)) (pub (K_ (S g))).
Proof.
  intros g q H E y I. rewrite (proj2 (proj2 (kstep_guard g q H E))). unfold guardk. cbn [pub held].
  apply add_in. right. apply add_in. auto.
Qed.
Lemma guard_takes : forall g q, nth_error T g = Some q -> gkind (pkd q) = true ->
  incl (pub (K_ g)) (bnd (K_ (S g)) (pctx q)).
Proof.
  intros g q H E y I. rewrite (proj1 (proj2 (kstep_guard g q H E))). unfold guardk. cbn [bnd held pub].
  unfold upd. rewrite Nat.eqb_refl. apply add_in. right. apply add_in. right. exact I.
Qed.
Lemma guard_holds_bound : forall g q, nth_error T g = Some q -> gkind (pkd q) = true ->
  incl (held (K_ g) (pctx q)) (bnd (K_ (S g)) (pctx q)).
Proof.
  intros g q H E y I. rewrite (proj1 (proj2 (kstep_guard g q H E))). unfold guardk. cbn [bnd held pub].
  unfold upd. rewrite Nat.eqb_refl. apply add_in. right. apply add_in. left. exact I.
Qed.

(* the part of a fence evaluation *)
Lemma fence_part : forall c g f t, In g (fin p N T c) -> ei g = IFn f -> esp g = Some t ->
  exists q, nth_error T t = Some q /\ pkd q = KF f /\ pctx q = c.
Proof.
  intros c g f t Ig Eg Sg. destruct (ev_pushed p c T N g Ig) as (_ & _ & Eo & Eig).
  destruct (step_shape p T c (eslot g) g Eo) as (S_ & _ & _).
  assert (Ei : ins p c (eslot g) (rg_ (St p c T (eslot g))) = IFn f) by (rewrite <- Eig; exact Eg).
  destruct (sh_fn _ _ _ _ _ _ _ S_ f Ei) as (_ & Sp). rewrite Sg in Sp. symmetry in Sp.
  destruct (take_spec _ _ _ _ _ Sp) as (q & Hq & Pq & Sig & _). exists q. split; [exact Hq|]. split; [|exact Pq].
  apply samesig_kcv in Sig; cbn [fst] in Sig; revert Sig; destruct (pkd q) as [| | | |h]; intros Sig; cbn in Sig; try discriminate. apply fk_eqb_eq in Sig. congruence.
Qed.
(* the part at the time of a guard(): it has the whole effect, and is of a fence of the context *)
Lemma gd_owner : forall c g t, gd c g t -> exists h f, In h (fin p N T c) /\ ei h = IFn f /\ esp h = Some t /\ gkind (KF f) = true /\ eslot h <= eslot g.
Proof.
  intros c g t G. destruct (gd_cases c g t G) as [(Ig & Eg & Sg)|(g0 & g1 & g2 & t0 & t1 & t2 & t3 & I0 & I1 & I2 & I3 & L3 & S0 & S1 & S2 & E0 & E1 & E2 & E3 & P0 & P1 & P2 & P3 & Et)].
  - exists g, FFull. auto 6.
  - assert (Q : t = t0 \/ t = t1 \/ t = t2 \/ t = t3) by lia.
    destruct Q as [->|[->|[->| ->]]]; [exists g0, (FW FLl)|exists g1, (FW FSs)|exists g2, (FW FLs)|exists g, FSl]; repeat split; auto; lia.
Qed.
Lemma gd_part : forall c g t, gd c g t -> exists q, nth_error T t = Some q /\ gkind (pkd q) = true /\ pctx q = c.
Proof.
  intros c g t G. destruct (gd_owner c g t G) as (h & f & Ih & Eh & Sh & Kf & _).
  destruct (fence_part c h f t Ih Eh Sh) as (q & Hq & Kq & Cq). exists q. rewrite Kq. auto.
Qed.
Lemma gd_not_acc : forall c g t e, gd c g t -> In e (fin p N T c) -> isacc (ei e) = true -> In t (parts_of e) -> False.
Proof.
  intros c g t e G Ie Ac Pt. destruct (gd_owner c g t G) as (h & f & Ih & Eh & Sh & _).
  assert (e = h) by (apply (one p N T R c e h t Ie Ih Pt); apply sp_in; exact Sh). subst h. rewrite Eh in Ac. discriminate.
Qed.

(* what is held or published when the first guard happens is bound after the second *)
Lemma deliver : forall c1 g1 t1 c2 g2 t2 y, gd c1 g1 t1 -> gd c2 g2 t2 -> t1 <= t2 ->
  In y (held (K_ t1) c1) \/ In y (pub (K_ t1)) -> In y (bnd (K_ (S t2)) c2).
Proof.
  intros c1 g1 t1 c2 g2 t2 y G1 G2 L H.
  destruct (gd_part _ _ _ G1) as (q1 & H1 & E1 & P1). destruct (gd_part _ _ _ G2) as (q2 & H2 & E2 & P2).
  rewrite <- P2. destruct (Nat.eq_dec t1 t2) as [->|Ne].
  - rewrite H1 in H2. injection H2 as <-. destruct H as [H|H].
    + apply (guard_holds_bound t2 q1 H1 E1). rewrite P1. exact H.
    + apply (guard_takes t2 q1 H1 E1). exact H.
  - apply (guard_takes t2 q2 H2 E2). destruct H as [H|H].
    + apply (pub_mono (S t1) t2); [lia|]. apply (guard_publishes t1 q1 H1 E1). rewrite P1. exact H.
    + apply (pub_mono t1 t2); [lia|exact H].
Qed.

(* ---------- hb ---------- *)
Lemma hb_times : forall a b i j, hb a b -> (forall e, In e (fin p N T (actx a)) -> In a (mkacc T (K T (length T)) (actx a) e) ->
    eff e i) -> (forall e, In e (fin p N T (actx b)) -> In b (mkacc T (K T (length T)) (actx b) e) ->
    In j (parts_of e)) -> i < j.
Proof.
  intros a b i j (Ia & Ib & g1 & g2 & t1 & t2 & G1 & G2 & L1 & L2 & L) Pi Pj.
  destruct (acc_of p N T a Ia) as (u & (_ & Iu) & Ma). destruct (acc_of p N T b Ib) as (v & (_ & Iv) & Mb).
  destruct (fields T _ _ _ Ma) as (Aa & _ & _ & Sa & _). destruct (fields T _ _ _ Mb) as (Ab & _ & _ & Sb & _).
  pose proof (guard_after _ _ _ u i G1 Iu Aa ltac:(lia) (Pi u Iu Ma)).
  pose proof (guard_before _ _ _ v j G2 Iv Ab ltac:(lia) (Pj v Iv Mb)). lia.
Qed.
Lemma part_of_acc : forall a e, In a A -> In e (fin p N T (actx a)) -> In a (mkacc T (K T (length T)) (actx a) e) ->
  eff e (aid a).
Proof. intros a e _ Ie M. destruct (fields T _ _ _ M) as (_ & F & _). exact (first_eff _ e _ Ie F). Qed.
Lemma hb_aid : forall a b, hb a b -> aid a < aid b.
Proof.
  intros a b H. apply (hb_times a b _ _ H); intros e Ie M; destruct H as (Ia & Ib & _);
    [exact (part_of_acc a e Ia Ie M)|exact (proj1 (part_of_acc b e Ib Ie M))].
Qed.
Lemma hb_trans : forall a b d, hb a b -> hb b d -> hb a d.
Proof.
  intros a b d (Ia & Ib & g1 & g2 & t1 & t2 & G1 & G2 & L1 & L2 & L) (_ & Id & g3 & g4 & t3 & t4 & G3 & G4 & L3 & L4 & L').
  split; auto. split; auto. exists g1, g4, t1, t4. repeat (split; [solve [auto]|]).
  pose proof (guard_guard _ _ _ _ _ G2 G3 ltac:(lia)). lia.
Qed.

(* what the context of a holds when its guard() happens is an antecedent of b *)
Lemma hb_bound : forall a b y, hb a b -> (forall t, (exists g, gd (actx a) g t /\ aslot a < eslot g) -> In y (held (K_ t) (actx a)) /\ y < t) ->
  In y (apre b) /\ forall w, writer_any A y = Some w -> w <> aid b.
Proof.
  intros a b y (Ia & Ib & g1 & g2 & t1 & t2 & G1 & G2 & L1 & L2 & L) Hd.
  destruct (Hd t1 ltac:(eauto)) as [Hy Ly].
  destruct (acc_of p N T b Ib) as (v & Av & Mb).
  destruct (fields T _ _ _ Mb) as (Acv & Fv & _ & Sv & _ & Wb & Pv).
  pose proof (guard_before _ _ _ v (aid b) G2 (proj2 Av) Acv ltac:(lia) (first_part_in _ _ Fv)) as Lgv.
  destruct (first_of p N T R (actx b) v b Av Mb) as (qb & Hb & Pb & Lb). split.
  - rewrite Pv. apply add_in. left. rewrite (atB_nth T _ qb (length T) Hb Lb (le_n _)), Pb.
    apply (proj2 (K_grows T (S t2) (aid b) Lgv)). exact (deliver _ _ _ _ _ _ y G1 G2 L (or_introl Hy)).
  - intros w Wy E. unfold writer_any in Wy. destruct (find _ A) as [d|] eqn:F; [|discriminate]. injection Wy as Wy.
    apply find_some in F. destruct F as [Id M]. assert (d = b) by (apply (same_aid _ _ Wfa); auto; congruence). subst d.
    apply memn_in in M. apply in_map_iff in M. destruct M as ((z, s') & E' & J). cbn in E'. subst s'.
    rewrite Wb in J. destruct (esp v) as [s2|] eqn:Es; [|destruct J]. apply in_map_iff in J. destruct J as (z2 & E2 & _).
    injection E2 as _ E2. subst s2.
    pose proof (guard_before _ _ _ v y G2 (proj2 Av) Acv ltac:(lia) (sp_in v y Es)). lia.
Qed.
Lemma e6_of : forall b y w, In b A -> In y (apre b) -> writer_any A y = Some w -> w <> aid b -> In (w, aid b) (edges6 A).
Proof.
  intros b y w Ib Iy Wy Ne. unfold edges6. apply in_flat_map. exists b. split; auto. apply in_flat_map. exists y. split; auto.
  rewrite Wy. destruct (Nat.eqb_spec w (aid b)); [contradiction|left; reflexivity].
Qed.
(* item 6: what the earlier stores, unless it is a store back *)
Lemma hb_store : forall a b x s, hb a b -> In (x, s) (awrites a) ->
  (forall e, In e (fin p N T (actx a)) -> esp e = Some s -> is_cas (ei e) = true -> eok e = true) ->
  In (aid a, aid b) (edges6 A).
Proof.
  intros a b x s H J Re. pose proof H as (Ia & Ib & _).
  destruct (acc_of p N T a Ia) as (u & Au & Ma).
  destruct (fields T _ _ _ Ma) as (Acu & Fu & _ & Su & _ & Wu & _).
  assert (Es : esp u = Some s).
  { rewrite Wu in J. destruct (esp u) as [s0|]; [|destruct J]. apply in_map_iff in J. destruct J as (y & E & _). injection E as _ E. rewrite E. reflexivity. }
  destruct (ev_St p (actx a) T N u Lk (proj2 Au)) as (_ & Hs' & _). destruct (Hs' s Es) as (qs & Hs & Pqs & Wcs).
  specialize (Wcs Acu).
  assert (Ne : icells (ei u) <> []).
  { destruct (ev_ins p N T W (actx a) u (proj2 Au)) as (Ei & _ & _). rewrite Ei in Acu |- *. apply CF. exact Acu. }
  destruct (hb_bound a b s H) as [Iy Nw].
  { intros t (g & G & Lg).
    pose proof (guard_after _ _ _ u s G (proj2 Au) Acu ltac:(lia) (sp_eff u s Es (Re u (proj2 Au) Es))) as Lsg.
    split; [|exact Lsg]. rewrite <- Pqs. apply (proj1 (K_grows T (S s) t Lsg)). apply held_store; auto. rewrite Wcs. exact Ne. }
  assert (Wy : writer_any A s = Some (aid a)) by exact (writer_any_of p N T R Fin a x s Ia J).
  exact (e6_of b s _ Ib Iy Wy (Nw _ Wy)).
Qed.
(* and what it observes *)
Lemma hb_obs : forall a b x y w, hb a b -> obsat (areads a) x = Some y -> writer_any A y = Some w ->
  In (w, aid b) (edges6 A).
Proof.
  intros a b x y w H Ob Wy. pose proof H as (Ia & Ib & _). apply obsat_in in Ob.
  destruct (acc_of p N T a Ia) as (u & Au & Ma).
  destruct (fields T _ _ _ Ma) as (Acu & Fu & _ & Su & Ru & _ & Pu).
  rewrite Ru in Ob. destruct (elp u) as [l|] eqn:El; [|destruct Ob].
  destruct (ev_St p (actx a) T N u Lk (proj2 Au)) as (Hl & _). destruct (Hl l El) as (ql & Hql & Pql & _).
  unfold partobs in Ob. rewrite Hql in Ob.
  destruct (run_obs_in p N T R l ql Hql x y Ob) as (Ly & xs & Kl & _).
  destruct (hb_bound a b y H) as [Iy Nw]; [|exact (e6_of b y w Ib Iy Wy (Nw w Wy))].
  intros t (g & G & Lg).
  pose proof (guard_after _ _ _ u l G (proj2 Au) Acu ltac:(lia) (lp_eff u l El)) as Llg. split; [|lia].
  rewrite <- Pql. apply (proj1 (K_grows T (S l) t Llg)). apply (held_load T l ql x y Hql); auto.
  destruct Kl as [(wl & E)|E]; eauto.
Qed.
End Main.
End WithInit.
