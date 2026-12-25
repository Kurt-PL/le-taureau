(* 2.3.3 There shall be, for each cell, one order of the evaluations that access it, its cell
   order, and one order of the evaluations that access any cell, the common order against
   Model.ordered (an order of the writes of each cell and two acyclic edge lists).

   ordered_iff: for a well-formed list of accesses, the two say the same. *)
From Stdlib Require Import Arith Lia List Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model.
Import ListNotations.

(* ---------- finite orders ---------- *)
Definition before {X} (o : list X) (a b : X) : Prop :=
  exists l1 l2 l3, o = l1 ++ a :: l2 ++ b :: l3.

Lemma before_cons : forall X (y : X) o a b, before o a b -> before (y :: o) a b.
Proof. intros X y o a b (l1 & l2 & l3 & ->). exists (y :: l1), l2, l3. reflexivity. Qed.
Lemma before_head : forall X (a : X) o b, In b o -> before (a :: o) a b.
Proof. intros X a o b I. apply in_split in I. destruct I as (l2 & l3 & ->). exists [], l2, l3. reflexivity. Qed.
Lemma before_inv : forall X (y : X) o a b, before (y :: o) a b -> (y = a /\ In b o) \/ before o a b.
Proof.
  intros X y o a b ([|z l1] & l2 & l3 & E); cbn in E; injection E as -> ->.
  - left. split; auto. apply in_or_app. right. left. reflexivity.
  - right. exists l1, l2, l3. reflexivity.
Qed.
Lemma before_in : forall X o (a b : X), before o a b -> In a o /\ In b o.
Proof.
  intros X o a b (l1 & l2 & l3 & ->). split; apply in_or_app; right.
  - left. reflexivity.
  - right. apply in_or_app. right. left. reflexivity.
Qed.
Lemma before_irrefl : forall X (o : list X) a, NoDup o -> ~ before o a a.
Proof.
  induction o as [|y o IH]; intros a N B.
  - destruct (before_in _ _ _ _ B) as [[] _].
  - inversion N; subst. destruct (before_inv _ _ _ _ _ B) as [[-> I]|B']; [contradiction|]. exact (IH a H2 B').
Qed.
Lemma before_trans : forall X (o : list X) a b c, NoDup o -> before o a b -> before o b c -> before o a c.
Proof.
  induction o as [|y o IH]; intros a b d N B1 B2.
  - destruct (before_in _ _ _ _ B1) as [[] _].
  - inversion N; subst. destruct (before_inv _ _ _ _ _ B1) as [[-> Ib]|B1'].
    + destruct (before_inv _ _ _ _ _ B2) as [[-> _]|B2']; [contradiction|].
      apply before_head. exact (proj2 (before_in _ _ _ _ B2')).
    + destruct (before_inv _ _ _ _ _ B2) as [[-> _]|B2'].
      * destruct (before_in _ _ _ _ B1') as [_ I]. contradiction.
      * apply before_cons. exact (IH _ _ _ H2 B1' B2').
Qed.
Lemma before_total : forall X (o : list X) a b, In a o -> In b o -> a <> b -> before o a b \/ before o b a.
Proof.
  induction o as [|y o IH]; intros a b Ia Ib N; [destruct Ia|].
  destruct Ia as [->|Ia], Ib as [->|Ib]; try congruence.
  - left. apply before_head. exact Ib.
  - right. apply before_head. exact Ia.
  - destruct (IH a b Ia Ib N); [left|right]; apply before_cons; assumption.
Qed.

(* ---------- a finite acyclic relation has a linear extension ---------- *)
Section Topo.
Variable l : list (nat * nat).
Hypothesis Ac : acyclic l.

Definition pred_in (ns : list nat) (b : nat) : option nat :=
  find (fun a => existsb (fun e => Nat.eqb (fst e) a && Nat.eqb (snd e) b) l) ns.
Lemma pred_some : forall ns a b, pred_in ns b = Some a -> In a ns /\ erel l a b.
Proof.
  intros ns a b H. apply find_some in H. destruct H as [I E]. split; auto.
  apply existsb_exists in E. destruct E as ((x, y) & J & Q). cbn in Q. apply andb_true_iff in Q.
  destruct Q as [Q1 Q2]. apply Nat.eqb_eq in Q1, Q2. subst. exact J.
Qed.
Lemma pred_none : forall ns b, pred_in ns b = None -> forall a, In a ns -> ~ erel l a b.
Proof.
  intros ns b H a I E. pose proof (find_none _ _ H a I) as F. cbn beta in F.
  assert (T : existsb (fun e => Nat.eqb (fst e) a && Nat.eqb (snd e) b) l = true).
  { apply existsb_exists. exists (a, b). split; [exact E|]. cbn. rewrite !Nat.eqb_refl. reflexivity. }
  congruence.
Qed.

(* some node of a non-empty set has no predecessor in it: else walk back for ever *)
Lemma minimal : forall ns, ns <> [] -> exists m, In m ns /\ forall a, In a ns -> ~ erel l a m.
Proof.
  intros ns NE.
  assert (W : forall k x seen, length ns - length seen = k -> In x ns -> NoDup (x :: seen) -> incl (x :: seen) ns ->
              (forall y, In y seen -> clos_trans nat (erel l) x y) ->
              exists m, In m ns /\ forall a, In a ns -> ~ erel l a m).
  { induction k as [|k IH]; intros x seen Lk Ix Nd In_ Pth.
    - pose proof (NoDup_incl_length Nd In_). cbn in H. lia.
    - destruct (pred_in ns x) as [a|] eqn:P.
      + destruct (pred_some _ _ _ P) as [Ia E].
        assert (Fr : ~ In a (x :: seen)).
        { intros [<-|I]; [exact (Ac x (t_step _ _ _ _ E))|].
          exact (Ac a (t_trans _ _ _ _ _ (t_step _ _ _ _ E) (Pth a I))). }
        apply (IH a (x :: seen)); auto.
        * cbn. lia.
        * constructor; auto.
        * intros y [<-|I]; auto.
        * intros y [<-|I]; [apply t_step; exact E|].
          exact (t_trans _ _ _ _ _ (t_step _ _ _ _ E) (Pth y I)).
      + exists x. split; auto. exact (pred_none _ _ P). }
  destruct ns as [|x r]; [congruence|].
  apply (W (length (x :: r)) x []).
  - cbn. lia.
  - left. reflexivity.
  - constructor; [intros []|constructor].
  - intros y [<-|[]]. left. reflexivity.
  - intros y [].
Qed.

Lemma topo : forall n ns, length ns <= n -> NoDup ns ->
  exists o, NoDup o /\ (forall a, In a o <-> In a ns) /\
    forall a b, erel l a b -> In a ns -> In b ns -> before o a b.
Proof.
  induction n as [|n IH]; intros ns Ln Nd.
  - destruct ns; [|cbn in Ln; lia]. exists []. split; [constructor|]. split; [tauto|]. intros a b _ [].
  - destruct ns as [|x r] eqn:E; [exists []; split; [constructor|]; split; [tauto|]; intros a b _ []|].
    rewrite <- E in *. assert (NE : ns <> []) by (rewrite E; discriminate).
    destruct (minimal ns NE) as (m & Im & Mn).
    pose proof (in_split _ _ Im) as (l1 & l2 & Q).
    assert (Nd' : NoDup (l1 ++ l2)) by (rewrite Q in Nd; exact (NoDup_remove_1 _ _ _ Nd)).
    assert (Nm : ~ In m (l1 ++ l2)) by (rewrite Q in Nd; exact (NoDup_remove_2 _ _ _ Nd)).
    assert (Ln' : length (l1 ++ l2) <= n).
    { rewrite Q in Ln. rewrite length_app in *. cbn in Ln. lia. }
    destruct (IH _ Ln' Nd') as (o & No & Io & Po).
    assert (Mem : forall a, In a ns <-> a = m \/ In a (l1 ++ l2)).
    { intros a. rewrite Q, !in_app_iff. cbn. split; intros H; intuition. }
    exists (m :: o). split; [constructor; auto; rewrite Io; exact Nm|]. split.
    + intros a. cbn. rewrite Io, Mem. split; intros [H|H]; auto.
    + intros a b Er Ia Ib. apply Mem in Ia, Ib.
      destruct Ib as [->|Ib].
      * destruct (Mn a); auto. apply Mem. exact Ia.
      * destruct Ia as [->|Ia]; [apply before_head; apply Io; exact Ib|].
        apply before_cons. apply Po; auto.
Qed.
End Topo.

Lemma acyclic_of : forall l (o : list nat), NoDup o -> (forall a b, erel l a b -> before o a b) -> acyclic l.
Proof.
  intros l o N H a C.
  assert (P : forall x y, clos_trans nat (erel l) x y -> before o x y).
  { intros x y Q. induction Q; [auto|eapply before_trans; eauto]. }
  exact (before_irrefl _ _ _ N (P _ _ C)).
Qed.

(* an element that occurs once in a flat map comes from one place *)
Lemma flat_once : forall (X Y : Type) (f : X -> list Y) (z : Y) (L : list X), NoDup (flat_map f L) ->
  forall a b, In a L -> In b L -> In z (f a) -> In z (f b) -> a = b.
Proof.
  intros X Y f z L. induction L as [|y L IH]; intros N a b Ia Ib Za Zb; [destruct Ia|].
  cbn [flat_map] in N.
  assert (D : In z (f y) -> In z (flat_map f L) -> False).
  { intros P Q. apply in_split in P. destruct P as (p1 & p2 & P). rewrite P, <- app_assoc in N. cbn [app] in N.
    apply NoDup_remove_2 in N. apply N. rewrite !in_app_iff. auto. }
  assert (T : NoDup (flat_map f L)).
  { clear - N. induction (f y) as [|c l IH]; [exact N|]. apply IH. cbn in N. apply NoDup_cons_iff in N. apply N. }
  destruct Ia as [->|Ia], Ib as [->|Ib]; auto.
  - destruct D; auto. apply in_flat_map. eauto.
  - destruct D; auto. apply in_flat_map. eauto.
Qed.

(* ---------- the orders, as the text words them ---------- *)
(* in a cell order, None is the initial write *)
Definition writes_at (A : list acc) (x : cell) (u : nat) : Prop :=
  exists a w, In a A /\ aid a = u /\ In (x, w) (awrites a).
Definition cnode (A : list acc) (x : cell) (n : option nat) : Prop :=
  match n with None => True | Some u => exists a, In a A /\ aid a = u /\ oncell x a = true end.
(* n is the node of the observed write *)
Definition obsnode (A : list acc) (x : cell) (w : option wid) : option nat :=
  match w with None => None | Some w => writer A x w end.
Definition iswrite (A : list acc) (x : cell) (n : option nat) : Prop :=
  match n with None => True | Some u => writes_at A x u end.
Definition reads (a : acc) (x : cell) : Prop := In x (map fst (areads a)).

Record text_orders (cells : list cell) (A : list acc) (co : cell -> list (option nat)) (com : list nat) : Prop := {
  co_perm : forall x, In x cells -> NoDup (co x) /\ forall n, In n (co x) <-> cnode A x n;
  com_perm : NoDup com /\ forall u, In u com <-> In u (map aid A);
  item1 : forall x, In x cells -> forall n, In n (co x) -> n <> None -> before (co x) None n;
  item2 : forall x, In x cells -> forall a b, In a A -> In b A -> oncell x a = true -> oncell x b = true ->
            actx a = actx b -> aslot a < aslot b -> before (co x) (Some (aid a)) (Some (aid b));
  item3 : forall x, In x cells -> forall a, In a A -> reads a x ->
            let w := obsnode A x (obsat (areads a) x) in
            iswrite A x w /\ before (co x) w (Some (aid a)) /\
            forall n, iswrite A x n -> before (co x) w n -> before (co x) n (Some (aid a)) -> False;
  item4 : forall x, In x cells -> forall a w u, In a A -> oncell x a = true -> In w (abnd a) ->
            writer A x w = Some u -> u <> aid a -> before (co x) (Some u) (Some (aid a));
  item5 : forall x, In x cells -> forall u v, before (co x) (Some u) (Some v) -> writes_at A x v -> before com u v;
  item6 : forall a w u, In a A -> In w (apre a) -> writer_any A w = Some u -> u <> aid a -> before com u (aid a) }.

(* what the accesses of an execution satisfy *)
Record awf (cells : list cell) (A : list acc) : Prop := {
  wf_ids : NoDup (map aid A);
  wf_w : forall x, NoDup (writes_on A x);
  wf_wc : forall a x w, In a A -> In (x, w) (awrites a) -> In x cells;
  wf_rc : forall a x, In a A -> reads a x -> In x cells;
  wf_obs : forall a x w, In a A -> reads a x -> obsat (areads a) x = Some w -> In w (writes_on A x);
  wf_one : forall a x w w', In a A -> In (x, w) (awrites a) -> In (x, w') (awrites a) -> w = w' }.

Section Eq.
Variables (cells : list cell) (A : list acc).
Hypothesis W : awf cells A.

Lemma memn_in : forall n l, memn n l = true <-> In n l.
Proof.
  intros n l. unfold memn. rewrite existsb_exists. split.
  - intros (x & I & E). apply Nat.eqb_eq in E. subst. exact I.
  - intros I. exists n. split; auto. apply Nat.eqb_refl.
Qed.
Lemma inj_on : forall (L : list acc), NoDup (map aid L) -> forall a b, In a L -> In b L -> aid a = aid b -> a = b.
Proof.
  induction L as [|y L IH]; intros N a b Ia Ib E; [destruct Ia|].
  cbn in N. apply NoDup_cons_iff in N. destruct N as [Ny N].
  destruct Ia as [->|Ia], Ib as [->|Ib]; auto.
  - destruct Ny. rewrite E. apply in_map. exact Ib.
  - destruct Ny. rewrite <- E. apply in_map. exact Ia.
Qed.
Lemma same_aid : forall a b, In a A -> In b A -> aid a = aid b -> a = b.
Proof. exact (inj_on A (wf_ids _ _ W)). Qed.
Lemma writer_spec : forall x w u, writer A x w = Some u ->
  exists a, In a A /\ aid a = u /\ In (x, w) (awrites a).
Proof.
  intros x w u H. unfold writer in H. destruct (find _ A) as [a|] eqn:F; [|discriminate]. injection H as <-.
  apply find_some in F. destruct F as [I E]. apply existsb_exists in E. destruct E as ((y, v) & J & Q).
  cbn in Q. apply andb_true_iff in Q. destruct Q as [Q1 Q2]. apply Nat.eqb_eq in Q1, Q2. subst. eauto.
Qed.
Lemma in_writes_on : forall x w, In w (writes_on A x) <-> exists a, In a A /\ In (x, w) (awrites a).
Proof.
  intros x w. unfold writes_on. rewrite in_flat_map. split.
  - intros (a & I & J). apply in_flat_map in J. destruct J as ((y, v) & J & K). cbn in K.
    destruct (Nat.eqb_spec y x); [|destruct K]. destruct K as [<-|[]]. subst. eauto.
  - intros (a & I & J). exists a. split; auto. apply in_flat_map. exists (x, w). split; auto. cbn.
    rewrite Nat.eqb_refl. left. reflexivity.
Qed.
Lemma writer_in : forall x w, In w (writes_on A x) -> exists u, writer A x w = Some u.
Proof.
  intros x w I. apply in_writes_on in I. destruct I as (a & Ia & J). unfold writer.
  destruct (find _ A) as [b|] eqn:F; eauto. pose proof (find_none _ _ F a Ia) as H. cbn beta in H.
  assert (T : existsb (fun xw => Nat.eqb (fst xw) x && Nat.eqb (snd xw) w) (awrites a) = true).
  { apply existsb_exists. exists (x, w). split; auto. cbn. rewrite !Nat.eqb_refl. reflexivity. }
  congruence.
Qed.
(* a write of x is made by one access, and once *)
Lemma writer_uniq : forall x w a, In a A -> In (x, w) (awrites a) -> writer A x w = Some (aid a).
Proof.
  intros x w a Ia J. destruct (writer_in x w) as (u & H); [apply in_writes_on; eauto|].
  rewrite H. f_equal. destruct (writer_spec _ _ _ H) as (b & Ib & <- & K).
  destruct (Nat.eq_dec (aid b) (aid a)) as [E|N]; auto. exfalso.
  pose proof (wf_w _ _ W x) as Nd. unfold writes_on in Nd.
  assert (Ne : a <> b) by (intros ->; congruence). clear H N.
  set (f := fun a0 : acc => flat_map (fun xw : cell * wid => if Nat.eqb (fst xw) x then [snd xw] else []) (awrites a0)) in Nd.
  assert (Fa : In w (f a)) by (apply in_flat_map; exists (x, w); split; auto; cbn; rewrite Nat.eqb_refl; left; reflexivity).
  assert (Fb : In w (f b)) by (apply in_flat_map; exists (x, w); split; auto; cbn; rewrite Nat.eqb_refl; left; reflexivity).
  apply Ne. symmetry. exact (flat_once _ _ f w A Nd b a Ib Ia Fb Fa).
Qed.

Lemma nextw_split : forall o1 v o2, ~ In v o1 -> nextw (o1 ++ v :: o2) (Some v) = match o2 with [] => None | b :: _ => Some b end.
Proof.
  induction o1 as [|a o1 IH]; intros v o2 N; cbn [app nextw].
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec a v) as [->|]; [destruct N; left; reflexivity|].
    apply IH. intros H. apply N. right. exact H.
Qed.
Lemma chain_step : forall x o1 a b o2 u v, writer A x a = Some u -> writer A x b = Some v ->
  In (u, v) (chain A x (o1 ++ a :: b :: o2)).
Proof.
  induction o1 as [|c o1 IH]; intros a b o2 u v Ha Hb; cbn [app chain].
  - rewrite Ha, Hb. left. reflexivity.
  - destruct (o1 ++ a :: b :: o2) as [|d r] eqn:E; [destruct o1; discriminate|].
    apply in_or_app. right. rewrite <- E. apply IH; assumption.
Qed.
Lemma chain_inv : forall x o u v, In (u, v) (chain A x o) ->
  exists o1 a b o2, o = o1 ++ a :: b :: o2 /\ writer A x a = Some u /\ writer A x b = Some v.
Proof.
  induction o as [|a [|b o] IH]; intros u v H; try destruct H.
  change (chain A x (a :: b :: o)) with
    (match writer A x a, writer A x b with Some u0, Some v0 => [(u0, v0)] | _, _ => [] end ++ chain A x (b :: o)) in H.
  apply in_app_iff in H. destruct H as [H|H].
  - destruct (writer A x a) as [u'|] eqn:Ea; [|destruct H]. destruct (writer A x b) as [v'|] eqn:Eb; [|destruct H].
    destruct H as [H|[]]. injection H as -> ->. exists [], a, b, o. auto.
  - destruct (IH u v H) as (o1 & a' & b' & o2 & E & Ha & Hb). exists (a :: o1), a', b', o2. rewrite E. auto.
Qed.
(* along the chain one gets from a write to every later one *)
Lemma chain_path : forall x o a b u v, (forall w, In w o -> exists u, writer A x w = Some u) ->
  before o a b -> writer A x a = Some u -> writer A x b = Some v ->
  clos_trans nat (erel (chain A x o)) u v.
Proof.
  intros x o a b u v All (l1 & l2 & l3 & E). revert l1 a u E.
  induction l2 as [|c l2 IH]; intros l1 a u E Ha Hb.
  - apply t_step. red. rewrite E. apply chain_step; assumption.
  - cbn [app] in E. destruct (All c) as (uc & Hc).
    { rewrite E, in_app_iff. right. right. left. reflexivity. }
    apply t_trans with uc.
    + apply t_step. red. rewrite E. apply chain_step; assumption.
    + apply (IH (l1 ++ [a]) c uc); auto. rewrite <- app_assoc. cbn. exact E.
Qed.

(* ---------- ordered => the orders exist ---------- *)
Lemma nodes_nodup : forall (f : acc -> bool), NoDup (map aid (filter f A)).
Proof.
  intros f. pose proof (wf_ids _ _ W) as N. revert N. generalize A. intros L0.
  induction L0 as [|y L IH]; intros N; [constructor|]. cbn in N. apply NoDup_cons_iff in N. destruct N as [Ny N].
  cbn [filter]. destruct (f y); auto. cbn [map]. constructor; auto. intros I. apply Ny.
  apply in_map_iff in I. destruct I as (a & E & Ia). apply filter_In in Ia. apply in_map_iff. exists a. tauto.
Qed.
Definition onids (x : cell) : list nat := map aid (filter (oncell x) A).
Lemma onids_in : forall x u, In u (onids x) <-> exists a, In a A /\ aid a = u /\ oncell x a = true.
Proof.
  intros x u. unfold onids. rewrite in_map_iff. split.
  - intros (a & E & I). apply filter_In in I. exists a. tauto.
  - intros (a & I & E & O). exists a. split; auto. apply filter_In. auto.
Qed.
Lemma writes_oncell : forall x a w, In (x, w) (awrites a) -> oncell x a = true.
Proof.
  intros x a w I. unfold oncell. apply orb_true_iff. right. apply memn_in. apply in_map_iff. exists (x, w). auto.
Qed.
Lemma reads_oncell : forall x a, reads a x -> oncell x a = true.
Proof. intros x a R. unfold oncell. apply orb_true_iff. left. apply memn_in. exact R. Qed.
Lemma writer_on : forall x w u, writer A x w = Some u -> In u (onids x).
Proof.
  intros x w u H. destruct (writer_spec _ _ _ H) as (a & Ia & E & J). apply onids_in. exists a.
  repeat split; auto. exact (writes_oncell _ _ _ J).
Qed.

Section Fwd.
Variable wo : cell -> list wid.
Hypothesis O : ordered cells A wo.
Variable x : cell.
Hypothesis Ix : In x cells.

Lemma wo_nodup : NoDup (wo x).
Proof. destruct O as (_ & P & _). apply (P x Ix). Qed.
Lemma wo_in : forall w, In w (wo x) <-> In w (writes_on A x).
Proof. destruct O as (_ & P & _). apply (P x Ix). Qed.
Lemma wo_writer : forall w, In w (wo x) -> exists u, writer A x w = Some u.
Proof. intros w I. apply writer_in. apply wo_in. exact I. Qed.
(* two writes of x, two accesses: along the chain one reaches the other *)
Lemma chain_total : forall w w' u v, In w (wo x) -> In w' (wo x) -> writer A x w = Some u -> writer A x w' = Some v ->
  w <> w' -> (before (wo x) w w' /\ clos_trans nat (erel (chain A x (wo x))) u v) \/
             (before (wo x) w' w /\ clos_trans nat (erel (chain A x (wo x))) v u).
Proof.
  intros w w' u v I I' H H' N. destruct (before_total _ (wo x) w w' I I' N) as [B|B].
  - left. split; auto. exact (chain_path x (wo x) w w' u v wo_writer B H H').
  - right. split; auto. exact (chain_path x (wo x) w' w v u wo_writer B H' H).
Qed.
(* the write after the observed one is w or leads to it *)
Lemma next_reaches : forall o w v, In w (wo x) -> (match o with None => True | Some w0 => before (wo x) w0 w end) ->
  writer A x w = Some v ->
  exists s ws, nextw (wo x) o = Some s /\ writer A x s = Some ws /\ (ws = v \/ clos_trans nat (erel (chain A x (wo x))) ws v).
Proof.
  intros o w v I B H.
  assert (K : exists s, nextw (wo x) o = Some s /\ In s (wo x) /\ (s = w \/ before (wo x) s w)).
  { destruct o as [w0|].
    - destruct B as (l1 & l2 & l3 & E). pose proof wo_nodup as N. rewrite E in N.
      assert (N1 : ~ In w0 l1).
      { apply NoDup_remove_2 in N. intros J. apply N. apply in_or_app. auto. }
      rewrite E, (nextw_split l1 w0 _ N1). destruct l2 as [|b l2]; cbn [app].
      + exists w. split; auto. split; auto. rewrite !in_app_iff. right. right. left. reflexivity.
      + exists b. split; auto. split.
        * rewrite in_app_iff. right. right. left. reflexivity.
        * right. exists (l1 ++ [w0]), l2, l3. rewrite <- app_assoc. reflexivity.
    - destruct (wo x) as [|a r] eqn:E; [destruct I|]. exists a. split; [reflexivity|]. split; [left; reflexivity|].
      destruct I as [->|I]; [left; reflexivity|right; apply before_head; exact I]. }
  destruct K as (s0 & Nx & Is & C). destruct (wo_writer _ Is) as (ws & Hs). exists s0, ws. split; auto. split; auto.
  destruct C as [->|C]; [left; congruence|right]. exact (chain_path x (wo x) s0 w ws v wo_writer C Hs H).
Qed.

Lemma acyc_cell : acyclic (celledges A x (wo x)).
Proof. destruct O as (_ & _ & _ & P & _). exact (P x Ix). Qed.

Lemma atomic_a : forall a, In a A -> atomicb A x (wo x) a = true.
Proof. destruct O as (_ & _ & P & _). exact (P x Ix). Qed.

(* a load does not observe its own write *)
Lemma obs_not_self : forall a w u, In a A -> reads a x -> obsat (areads a) x = Some w -> writer A x w = Some u -> u <> aid a.
Proof.
  intros a w u Ia R Ob H E. destruct (writer_spec _ _ _ H) as (b & Ib & Eb & J).
  assert (b = a) by (apply same_aid; auto; congruence). subst b.
  pose proof (atomic_a a Ia) as At. unfold atomicb in At.
  assert (M : memn x (map fst (areads a)) && memn x (map fst (awrites a)) = true).
  { apply andb_true_iff. split; apply memn_in; [exact R|]. apply in_map_iff. exists (x, w). auto. }
  rewrite M in At. cbn [negb orb] in At. rewrite Ob in At.
  destruct (nextw (wo x) (Some w)) as [s0|] eqn:Nx; [|discriminate].
  destruct (writer A x s0) as [v|] eqn:Hs; [|discriminate]. apply Nat.eqb_eq in At.
  destruct (writer_spec _ _ _ Hs) as (b & Ib' & Eb' & J').
  assert (b = a) by (apply same_aid; auto; congruence). subst b.
  assert (s0 = w) by exact (wf_one _ _ W a x s0 w Ia J' J). subst s0.
  assert (Iw : In w (wo x)). { apply wo_in. apply in_writes_on. eauto. }
  apply in_split in Iw. destruct Iw as (o1 & o2 & Eo). pose proof wo_nodup as N. rewrite Eo in N, Nx.
  apply NoDup_remove_2 in N. rewrite nextw_split in Nx by (intros K; apply N; apply in_or_app; auto).
  destruct o2 as [|b r]; [discriminate|]. injection Nx as ->. apply N. apply in_or_app. right. left. reflexivity.
Qed.
End Fwd.

Lemma orders_of : forall wo, ordered cells A wo -> exists co com, text_orders cells A co com.
Proof.
  intros wo O.
  assert (T : forall x, In x cells -> exists o, NoDup o /\ (forall a, In a o <-> In a (onids x)) /\
      forall a b, erel (celledges A x (wo x)) a b -> In a (onids x) -> In b (onids x) -> before o a b).
  { intros x Ix. apply (topo _ (acyc_cell wo O x Ix) (length (onids x))); [lia|apply nodes_nodup]. }
  (* choose the cell orders *)
  assert (C : forall l, incl l cells -> exists co : cell -> list nat, forall x, In x l ->
      NoDup (co x) /\ (forall a, In a (co x) <-> In a (onids x)) /\
      forall a b, erel (celledges A x (wo x)) a b -> In a (onids x) -> In b (onids x) -> before (co x) a b).
  { induction l as [|y l IH]; intros In_; [exists (fun _ => []); intros x []|].
    destruct IH as (co & Hco); [intros z Iz; apply In_; right; exact Iz|].
    destruct (T y) as (o & Ho); [apply In_; left; reflexivity|].
    exists (fun z => if Nat.eqb z y then o else co z). intros x I.
    destruct (Nat.eqb_spec x y) as [->|N]; [exact Ho|]. destruct I as [->|I]; [congruence|exact (Hco x I)]. }
  destruct (C cells (incl_refl _)) as (co & Hco).
  assert (Acm : acyclic (comedges cells A wo)) by (destruct O as (_ & _ & _ & _ & H); exact H).
  destruct (topo _ Acm (length (map aid A)) (map aid A) (le_n _) (wf_ids _ _ W)) as (com & Ncom & Icom & Pcom).
  exists (fun x => if memn x cells then None :: map Some (co x) else []), com.
  assert (Map : forall (o : list nat) a b, before o a b -> before (None :: map Some o) (Some a) (Some b)).
  { intros o a b (l1 & l2 & l3 & ->). apply before_cons. exists (map Some l1), (map Some l2), (map Some l3).
    rewrite map_app. cbn [map]. rewrite map_app. reflexivity. }
  assert (Sm : forall x, In x cells -> memn x cells = true) by (intros x Ix; apply memn_in; exact Ix).
  assert (Cm : forall x, In x cells -> NoDup (None :: map Some (co x))).
  { intros x Ix. constructor; [rewrite in_map_iff; intros (? & E & _); discriminate|].
    apply NoDup_map_NoDup_ForallPairs; [intros a b _ _ E; congruence|apply Hco; exact Ix]. }
  assert (Sub : forall x, In x cells -> forall a b, erel (celledges A x (wo x)) a b -> In a (onids x) -> In b (onids x) ->
                before (None :: map Some (co x)) (Some a) (Some b)).
  { intros x Ix a b E Ia Ib. apply Map. apply Hco; auto. }
  (* paths of the cell's edges between its accesses *)
  assert (Ends : forall x u v, erel (celledges A x (wo x)) u v -> In u (onids x) /\ In v (onids x)).
  { intros x u v E. unfold erel, celledges in E. rewrite !in_app_iff in E. destruct E as [E|[E|[E|[E|E]]]].
    - destruct (chain_inv _ _ _ _ E) as (o1 & a & b & o2 & _ & Ha & Hb). split; eapply writer_on; eauto.
    - apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia. unfold fr in E.
      destruct (negb _); [destruct E|]. destruct (nextw _ _) as [s0|]; [|destruct E].
      destruct (writer A x s0) as [w|] eqn:H; [|destruct E]. destruct (Nat.eqb w (aid a)); [destruct E|].
      destruct E as [E|[]]. injection E as <- <-. split; [apply onids_in; exists a; tauto|eapply writer_on; eauto].
    - apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia.
      destruct (obsat _ _) as [w|]; [|destruct E]. destruct (writer A x w) as [w'|] eqn:H; [|destruct E].
      destruct (Nat.eqb w' (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
      split; [eapply writer_on; eauto|apply onids_in; exists a; tauto].
    - apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia.
      apply in_flat_map in E. destruct E as (b & Ib & E). apply filter_In in Ib.
      destruct (_ && _); [|destruct E]. destruct E as [E|[]]. injection E as <- <-.
      split; apply onids_in; [exists a|exists b]; tauto.
    - apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia.
      apply in_flat_map in E. destruct E as (w & _ & E). destruct (writer A x w) as [w'|] eqn:H; [|destruct E].
      destruct (Nat.eqb w' (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
      split; [eapply writer_on; eauto|apply onids_in; exists a; tauto]. }
  assert (Path : forall x, In x cells -> forall u v, clos_trans nat (erel (celledges A x (wo x))) u v ->
                 before (co x) u v /\ In u (onids x) /\ In v (onids x)).
  { intros x Ix u v P. induction P as [u v E|u v w P1 IH1 P2 IH2].
    - destruct (Ends _ _ _ E). split; auto. apply Hco; auto.
    - destruct IH1 as (B1 & U & V), IH2 as (B2 & _ & Wn). split; auto. eapply before_trans; eauto. apply Hco. exact Ix. }
  assert (Irr : forall x, In x cells -> forall u v, before (co x) u v -> ~ before (co x) v u).
  { intros x Ix u v B1 B2. apply (before_irrefl _ (co x) u); [apply Hco; exact Ix|].
    eapply before_trans; eauto. apply Hco. exact Ix. }
  assert (ChainSub : forall x u v, clos_trans nat (erel (chain A x (wo x))) u v ->
                     clos_trans nat (erel (celledges A x (wo x))) u v).
  { intros x u v P. induction P as [u v E|u v w _ IH1 _ IH2]; [|eapply t_trans; eauto].
    apply t_step. unfold erel, celledges. rewrite !in_app_iff. left. exact E. }
  assert (Back : forall x, In x cells -> forall u v, before (None :: map Some (co x)) (Some u) (Some v) -> before (co x) u v).
  { intros x Ix u v B. destruct (before_inv _ _ _ _ _ B) as [[E _]|B']; [discriminate|].
    assert (Iu : In u (co x) /\ In v (co x)).
    { destruct (before_in _ _ _ _ B') as [P Q]. rewrite in_map_iff in P, Q.
      destruct P as (p & P1 & P2), Q as (q & Q1 & Q2). injection P1 as ->. injection Q1 as ->. auto. }
    destruct (Nat.eq_dec u v) as [->|N].
    { exfalso. exact (before_irrefl _ _ _ (Cm x Ix) B). }
    destruct (before_total _ (co x) u v (proj1 Iu) (proj2 Iu) N) as [P|P]; auto.
    exfalso. apply Map in P. apply (before_irrefl _ _ (Some u) (Cm x Ix)). exact (before_trans _ _ _ _ _ (Cm x Ix) B P). }
  assert (Fr : forall x a s0 ws, In a A -> reads a x -> nextw (wo x) (obsat (areads a) x) = Some s0 ->
               writer A x s0 = Some ws -> ws <> aid a -> In (aid a, ws) (fr A x (wo x) a)).
  { intros x a s0 ws Ia R Nx Hs N. unfold fr.
    assert (M : memn x (map fst (areads a)) = true) by (apply memn_in; exact R).
    rewrite M. cbn [negb]. rewrite Nx, Hs. destruct (Nat.eqb_spec ws (aid a)); [congruence|]. left. reflexivity. }
  assert (FrE : forall x a e, In a A -> reads a x -> In e (fr A x (wo x) a) -> In e (celledges A x (wo x))).
  { intros x a e Ia R E. unfold celledges. rewrite !in_app_iff. right. left. apply in_flat_map. exists a.
    split; auto. apply filter_In. split; auto. apply reads_oncell. exact R. }
  split.
  - intros x Ix. rewrite (Sm x Ix). split; [apply Cm; exact Ix|]. intros [u|]; cbn [cnode].
    + split.
      * intros [E|I]; [discriminate|]. apply in_map_iff in I. destruct I as (v & E & I). injection E as ->.
        apply onids_in. apply (Hco x Ix). exact I.
      * intros H. right. apply in_map. apply (Hco x Ix). apply onids_in. exact H.
    + split; auto. intros _. left. reflexivity.
  - split; auto.
  - intros x Ix n I N. rewrite (Sm x Ix) in *. destruct I as [E|I]; [congruence|]. apply before_head. exact I.
  - intros x Ix a b Ia Ib Oa Ob Ec Lt. rewrite (Sm x Ix). apply Sub; auto; [|apply onids_in; exists a; auto|apply onids_in; exists b; auto].
    unfold erel, celledges. rewrite !in_app_iff. do 3 right. left. apply in_flat_map. exists a.
    split; [apply filter_In; auto|]. apply in_flat_map. exists b. split; [apply filter_In; auto|].
    rewrite (proj2 (Nat.eqb_eq _ _) Ec), (proj2 (Nat.ltb_lt _ _) Lt). left. reflexivity.
  - intros x Ix a Ia R. cbv zeta. rewrite (Sm x Ix).
    assert (Ian : In (aid a) (onids x)) by (apply onids_in; exists a; repeat split; auto; apply reads_oncell; exact R).
    assert (NoBetween : forall (o : option wid) v, (match o with None => True | Some w0 => forall wv, writer A x wv = Some v -> In wv (wo x) -> before (wo x) w0 wv end) ->
              o = obsat (areads a) x -> writes_at A x v -> before (co x) v (aid a) -> False).
    { intros o v Aft -> (b & wv & Ib & Eb & J) Bv.
      assert (Hv : writer A x wv = Some v) by (rewrite (writer_uniq x wv b Ib J), Eb; reflexivity).
      assert (Iv : In wv (wo x)). { apply (wo_in wo O x Ix). apply in_writes_on. eauto. }
      destruct (next_reaches wo O x Ix (obsat (areads a) x) wv v Iv) as (s0 & ws & Nx & Hs & Reach); auto.
      { destruct (obsat (areads a) x); auto. }
      destruct (Nat.eq_dec ws (aid a)) as [E|N].
      - subst ws. destruct Reach as [Q|P].
        + rewrite Q in Bv. exact (before_irrefl _ _ _ (proj1 (Hco x Ix)) Bv).
        + apply (Irr x Ix _ _ Bv). exact (proj1 (Path x Ix _ _ (ChainSub _ _ _ P))).
      - assert (E : clos_trans nat (erel (celledges A x (wo x))) (aid a) ws).
        { apply t_step. exact (FrE x a _ Ia R (Fr x a s0 ws Ia R Nx Hs N)). }
        assert (Q : clos_trans nat (erel (celledges A x (wo x))) (aid a) v).
        { destruct Reach as [<-|P]; [exact E|]. exact (t_trans _ _ _ _ _ E (ChainSub _ _ _ P)). }
        exact (Irr x Ix _ _ Bv (proj1 (Path x Ix _ _ Q))). }
    destruct (obsat (areads a) x) as [w|] eqn:Ob; cbn [obsnode].
    + pose proof (wf_obs _ _ W a x w Ia R Ob) as Wn. destruct (writer_in x w Wn) as (u & Hu). rewrite Hu.
      pose proof (obs_not_self wo O x Ix a w u Ia R Ob Hu) as Nu.
      assert (Bu : before (co x) u (aid a)).
      { apply Hco; auto; [|eapply writer_on; eauto]. unfold erel, celledges. rewrite !in_app_iff. do 2 right. left.
        apply in_flat_map. exists a. split; [apply filter_In; split; auto; apply reads_oncell; exact R|].
        rewrite Ob, Hu. destruct (Nat.eqb_spec u (aid a)); [congruence|]. left. reflexivity. }
      split; [|split].
      * cbn [iswrite]. destruct (writer_spec _ _ _ Hu) as (b & Ib & Eb & J). exists b, w. auto.
      * apply Map. exact Bu.
      * intros [v|] Wv B1 B2.
        -- apply Back in B1; auto. apply Back in B2; auto. cbn [iswrite] in Wv.
           apply (NoBetween (Some w) v); auto. intros wv Hv Iv.
           assert (Iw : In w (wo x)) by (apply (wo_in wo O x Ix); exact Wn).
           destruct (Nat.eq_dec w wv) as [->|N].
           { exfalso. assert (u = v) by congruence. subst v. exact (before_irrefl _ _ _ (proj1 (Hco x Ix)) B1). }
           destruct (chain_total wo O x Ix w wv u v Iw Iv Hu Hv N) as [[Bw _]|[_ P]]; auto.
           exfalso. exact (Irr x Ix _ _ B1 (proj1 (Path x Ix _ _ (ChainSub _ _ _ P)))).
        -- destruct (before_inv _ _ _ _ _ B1) as [[E _]|B']; [discriminate|].
           destruct (before_in _ _ _ _ B') as [_ Q]. rewrite in_map_iff in Q. destruct Q as (? & E & _). discriminate.
    + split; [exact I|split].
      * apply before_head. apply in_map. apply (Hco x Ix). exact Ian.
      * intros [v|] Wv B1 B2.
        -- apply Back in B2; auto. exact (NoBetween None v I eq_refl Wv B2).
        -- exact (before_irrefl _ _ _ (Cm x Ix) B1).
  - intros x Ix a w u Ia Oa Ib H N. rewrite (Sm x Ix).
    assert (Ian : In (aid a) (onids x)) by (apply onids_in; exists a; auto).
    apply Sub; auto; [|eapply writer_on; eauto]. unfold erel, celledges. rewrite !in_app_iff. do 4 right.
    apply in_flat_map. exists a. split; [apply filter_In; auto|]. apply in_flat_map. exists w. split; auto.
    rewrite H. destruct (Nat.eqb_spec u (aid a)); [congruence|]. left. reflexivity.
  - intros x Ix u v B (b & wv & Ib & Eb & J). rewrite (Sm x Ix) in B. apply Back in B; auto.
    assert (Hv : writer A x wv = Some v) by (rewrite (writer_uniq x wv b Ib J), Eb; reflexivity).
    assert (Iv : In wv (wo x)). { apply (wo_in wo O x Ix). apply in_writes_on. eauto. }
    assert (Iu : In u (onids x)) by (apply (Hco x Ix); exact (proj1 (before_in _ _ _ _ B))).
    assert (Ivn : In v (onids x)) by (eapply writer_on; eauto).
    (* a path of the chain and fr edges from u to v *)
    assert (P : clos_trans nat (erel (comedges cells A wo)) u v).
    { assert (Cc : forall p q, clos_trans nat (erel (chain A x (wo x))) p q -> clos_trans nat (erel (comedges cells A wo)) p q).
      { intros p q Q. induction Q as [p q E|p q r _ IH1 _ IH2]; [|eapply t_trans; eauto].
        apply t_step. unfold erel, comedges. apply in_or_app. left. apply in_flat_map. exists x. split; auto.
        apply in_or_app. left. exact E. }
      apply onids_in in Iu. destruct Iu as (a & Ia & Ea & Oa).
      unfold oncell in Oa. apply orb_true_iff in Oa.
      destruct (in_dec Nat.eq_dec x (map fst (awrites a))) as [Wa|Wa].
      - apply in_map_iff in Wa. destruct Wa as ((y, wa) & Ey & Ja). cbn in Ey. subst y.
        assert (Ha : writer A x wa = Some u) by (rewrite (writer_uniq x wa a Ia Ja), Ea; reflexivity).
        assert (Iwa : In wa (wo x)). { apply (wo_in wo O x Ix). apply in_writes_on. eauto. }
        destruct (Nat.eq_dec wa wv) as [->|N].
        { exfalso. match type of B with before _ _ ?z => assert (Q : u = z) by congruence; rewrite Q in B end.
          exact (before_irrefl _ _ _ (proj1 (Hco x Ix)) B). }
        destruct (chain_total wo O x Ix wa wv u v Iwa Iv Ha Hv N) as [[_ Q]|[_ Q]]; [exact (Cc _ _ Q)|].
        exfalso. exact (Irr x Ix _ _ B (proj1 (Path x Ix _ _ (ChainSub _ _ _ Q)))).
      - assert (R : reads a x).
        { destruct Oa as [Oa|Oa]; [apply memn_in; exact Oa|]. destruct Wa. apply memn_in. exact Oa. }
        assert (Aft : match obsat (areads a) x with None => True | Some w0 => before (wo x) w0 wv end).
        { destruct (obsat (areads a) x) as [w0|] eqn:Ob; auto.
          pose proof (wf_obs _ _ W a x w0 Ia R Ob) as Wn. destruct (writer_in x w0 Wn) as (u0 & H0).
          assert (B0 : before (co x) u0 u).
          { apply Hco; auto; [|eapply writer_on; eauto|apply onids_in; exists a; repeat split; auto; apply reads_oncell; exact R].
            unfold erel, celledges. rewrite !in_app_iff. do 2 right. left. apply in_flat_map. exists a.
            split; [apply filter_In; split; auto; apply reads_oncell; exact R|]. rewrite Ob, H0.
            pose proof (obs_not_self wo O x Ix a w0 u0 Ia R Ob H0).
            destruct (Nat.eqb_spec u0 (aid a)); [congruence|]. left. rewrite Ea. reflexivity. }
          assert (Iw0 : In w0 (wo x)) by (apply (wo_in wo O x Ix); exact Wn).
          destruct (Nat.eq_dec w0 wv) as [->|N].
          { exfalso. match type of B with before _ _ ?z => assert (Q : u0 = z) by congruence; rewrite Q in B0 end.
            exact (Irr x Ix _ _ B B0). }
          destruct (chain_total wo O x Ix w0 wv u0 v Iw0 Iv H0 Hv N) as [[Bw _]|[_ Q]]; auto.
          exfalso. pose proof (proj1 (Path x Ix _ _ (ChainSub _ _ _ Q))) as Q'.
          apply (Irr x Ix _ _ B). exact (before_trans _ _ _ _ _ (proj1 (Hco x Ix)) Q' B0). }
        destruct (next_reaches wo O x Ix (obsat (areads a) x) wv v Iv Aft Hv) as (s0 & ws & Nx & Hs & Reach).
        assert (Nws : ws <> aid a).
        { intros E. apply Wa. destruct (writer_spec _ _ _ Hs) as (b' & Ib' & Eb' & J').
          assert (b' = a) by (apply same_aid; auto; congruence). subst b'. apply in_map_iff. exists (x, s0). auto. }
        assert (E : clos_trans nat (erel (comedges cells A wo)) u ws).
        { apply t_step. unfold erel, comedges. apply in_or_app. left. apply in_flat_map. exists x. split; auto.
          apply in_or_app. right. apply in_flat_map. exists a. split; [apply filter_In; split; auto; apply reads_oncell; exact R|].
          rewrite <- Ea. exact (Fr x a s0 ws Ia R Nx Hs Nws). }
        destruct Reach as [<-|Q]; [exact E|]. exact (t_trans _ _ _ _ _ E (Cc _ _ Q)). }
    assert (Ends2 : forall p q, clos_trans nat (erel (comedges cells A wo)) p q -> In p (map aid A) -> In q (map aid A) -> before com p q).
    { assert (E2 : forall p q, erel (comedges cells A wo) p q -> In p (map aid A) /\ In q (map aid A)).
      { assert (On : forall y p, In p (onids y) -> In p (map aid A)).
        { intros y p I. apply onids_in in I. destruct I as (a & Ia & <- & _). apply in_map. exact Ia. }
        intros p q E. unfold erel, comedges in E. apply in_app_iff in E. destruct E as [E|E].
        - apply in_flat_map in E. destruct E as (y & _ & E).
          assert (E' : erel (celledges A y (wo y)) p q).
          { unfold erel, celledges. rewrite !in_app_iff. apply in_app_iff in E. tauto. }
          destruct (Ends _ _ _ E'). split; eapply On; eauto.
        - unfold edges6 in E. apply in_flat_map in E. destruct E as (a & Ia & E). apply in_flat_map in E.
          destruct E as (w & _ & E). destruct (writer_any A w) as [w'|] eqn:H; [|destruct E].
          destruct (Nat.eqb w' (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
          split; [|apply in_map; exact Ia]. unfold writer_any in H. destruct (find _ A) as [b9|] eqn:F; [|discriminate].
          injection H as <-. apply in_map. apply find_some in F. tauto. }
      intros p q Q _ _. induction Q as [p q E|p q r _ IH1 _ IH2].
      - destruct (E2 _ _ E). apply Pcom; auto.
      - eapply before_trans; eauto. }
    apply Ends2; auto.
    + apply onids_in in Iu. destruct Iu as (a & Ia & <- & _). apply in_map. exact Ia.
    + rewrite <- Eb. apply in_map. exact Ib.
  - intros a w u Ia Iw H N.
    apply Pcom.
    + unfold erel, comedges. apply in_or_app. right. unfold edges6. apply in_flat_map. exists a. split; auto.
      apply in_flat_map. exists w. split; auto. rewrite H. destruct (Nat.eqb_spec u (aid a)); [congruence|]. left. reflexivity.
    + unfold writer_any in H. destruct (find _ A) as [b9|] eqn:F; [|discriminate]. injection H as <-.
      apply in_map. apply find_some in F. tauto.
    + apply in_map. exact Ia.
Qed.

(* ---------- the orders exist => ordered ---------- *)
Definition wof (x : cell) (n : option nat) : list wid :=
  match n with
  | None => []
  | Some u => match find (fun a => Nat.eqb (aid a) u) A with
              | Some a => flat_map (fun xw => if Nat.eqb (fst xw) x then [snd xw] else []) (awrites a)
              | None => [] end
  end.
Lemma wof_in : forall x n w, In w (wof x n) <-> exists u a, n = Some u /\ In a A /\ aid a = u /\ In (x, w) (awrites a).
Proof.
  intros x n w. unfold wof. split.
  - destruct n as [u|]; [|intros []]. destruct (find _ A) as [a|] eqn:F; [|intros []].
    apply find_some in F. destruct F as [Ia E]. apply Nat.eqb_eq in E. intros I. apply in_flat_map in I.
    destruct I as ((y, v) & J & K). cbn in K. destruct (Nat.eqb_spec y x); [|destruct K]. destruct K as [<-|[]].
    subst y. exists u, a. auto.
  - intros (u & a & -> & Ia & E & J). destruct (find _ A) as [b|] eqn:F.
    + apply find_some in F. destruct F as [Ib Eb]. apply Nat.eqb_eq in Eb.
      assert (b = a) by (apply same_aid; auto; congruence). subst b. apply in_flat_map. exists (x, w).
      split; auto. cbn. rewrite Nat.eqb_refl. left. reflexivity.
    + pose proof (find_none _ _ F a Ia) as H. cbn beta in H. rewrite E, Nat.eqb_refl in H. discriminate.
Qed.
Lemma wof_nodup : forall x n, NoDup (wof x n).
Proof.
  intros x [u|]; [|constructor]. unfold wof. destruct (find _ A) as [a|] eqn:F; [|constructor].
  apply find_some in F. destruct F as [Ia _]. pose proof (wf_w _ _ W x) as N. unfold writes_on in N.
  revert N Ia. generalize A. intros L0. induction L0 as [|y L IH]; intros N Ia; [destruct Ia|].
  cbn [flat_map] in N. destruct Ia as [->|Ia].
  - exact (NoDup_app_remove_r _ _ N).
  - apply IH; auto. exact (NoDup_app_remove_l _ _ N).
Qed.

Lemma NoDup_flat : forall (X : Type) (f : X -> list wid) l, NoDup l -> (forall n, NoDup (f n)) ->
  (forall n m w, In w (f n) -> In w (f m) -> n = m) -> NoDup (flat_map f l).
Proof.
  intros X f l N Nf D. induction l as [|y l IH]; [constructor|]. apply NoDup_cons_iff in N. destruct N as [Ny N].
  cbn [flat_map]. apply NoDup_app; auto. intros w I J. apply in_flat_map in J. destruct J as (m & Im & J).
  apply Ny. rewrite (D y m w I J). exact Im.
Qed.
Lemma before_flat : forall (X : Type) (f : X -> list wid) l n m p q, before l n m -> In p (f n) -> In q (f m) ->
  before (flat_map f l) p q.
Proof.
  intros X f l n m p q (l1 & l2 & l3 & ->) Ip Iq. apply in_split in Ip, Iq. destruct Ip as (a & b & Ep), Iq as (c & d & Eq).
  exists (flat_map f l1 ++ a), (b ++ flat_map f l2 ++ c), (d ++ flat_map f l3).
  rewrite !flat_map_app. cbn [flat_map]. rewrite flat_map_app. cbn [flat_map]. rewrite Ep, Eq.
  repeat (rewrite <- app_assoc; cbn [app]). reflexivity.
Qed.

Lemma ordered_of : forall co com, text_orders cells A co com -> exists wo, ordered cells A wo.
Proof.
  intros co com [Cp Mp I1 I2 I3 I4 I5 I6].
  exists (fun x => if memn x cells then flat_map (wof x) (co x) else []).
  assert (Sm : forall x, In x cells -> memn x cells = true) by (intros x Ix; apply memn_in; exact Ix).
  assert (Wdis : forall x n m w, In w (wof x n) -> In w (wof x m) -> n = m).
  { intros x n m w P Q. apply wof_in in P, Q. destruct P as (u & a & -> & Ia & <- & Ja), Q as (v & b & -> & Ib & <- & Jb).
    pose proof (writer_uniq x w a Ia Ja). pose proof (writer_uniq x w b Ib Jb). congruence. }
  assert (Nd : forall x, In x cells -> NoDup (flat_map (wof x) (co x))).
  { intros x Ix. apply NoDup_flat; [apply Cp; exact Ix|apply wof_nodup|apply Wdis]. }
  assert (Mem : forall x w, In x cells -> (In w (flat_map (wof x) (co x)) <-> In w (writes_on A x))).
  { intros x w Ix. rewrite in_flat_map, in_writes_on. split.
    - intros (n & _ & J). apply wof_in in J. destruct J as (u & a & _ & Ia & _ & J). eauto.
    - intros (a & Ia & J). exists (Some (aid a)). split.
      + apply (Cp x Ix). cbn. exists a. repeat split; auto. exact (writes_oncell _ _ _ J).
      + apply wof_in. exists (aid a), a. auto. }
  assert (Node : forall x a w, In x cells -> In a A -> In (x, w) (awrites a) -> In (Some (aid a)) (co x) /\ In w (wof x (Some (aid a)))).
  { intros x a w Ix Ia J. split.
    - apply (Cp x Ix). cbn. exists a. repeat split; auto. exact (writes_oncell _ _ _ J).
    - apply wof_in. exists (aid a), a. auto. }
  assert (On : forall x a, In x cells -> In a A -> oncell x a = true -> In (Some (aid a)) (co x)).
  { intros x a Ix Ia Oa. apply (Cp x Ix). cbn. exists a. auto. }
  (* the order of the writes is that of their accesses in the cell order *)
  assert (WO : forall x p q u v, In x cells -> before (flat_map (wof x) (co x)) p q ->
               writer A x p = Some u -> writer A x q = Some v -> u <> v -> before (co x) (Some u) (Some v)).
  { intros x p q u v Ix B Hp Hq N. destruct (writer_spec _ _ _ Hp) as (a & Ia & <- & Ja).
    destruct (writer_spec _ _ _ Hq) as (b & Ib & <- & Jb).
    destruct (Node x a p Ix Ia Ja) as [Ca Pa], (Node x b q Ix Ib Jb) as [Cb Qb].
    assert (Ne : Some (aid a) <> Some (aid b)) by congruence.
    destruct (before_total _ (co x) _ _ Ca Cb Ne) as [H|H]; auto. exfalso.
    pose proof (before_flat _ (wof x) (co x) _ _ q p H Qb Pa) as H'.
    exact (before_irrefl _ _ _ (Nd x Ix) (before_trans _ _ _ _ _ (Nd x Ix) B H')). }
  assert (ChainE : forall x u v, In x cells -> In (u, v) (chain A x (flat_map (wof x) (co x))) ->
                   before (co x) (Some u) (Some v) /\ before com u v).
  { intros x u v Ix E. destruct (chain_inv _ _ _ _ E) as (o1 & p & q & o2 & Eo & Hp & Hq).
    assert (B : before (flat_map (wof x) (co x)) p q) by (exists o1, [], o2; exact Eo).
    assert (N : u <> v).
    { intros ->. destruct (writer_spec _ _ _ Hp) as (a & Ia & Ea & Ja). destruct (writer_spec _ _ _ Hq) as (b & Ib & Eb & Jb).
      assert (a = b) by (apply same_aid; auto; congruence). subst b.
      pose proof (wf_one _ _ W a x p q Ia Ja Jb). subst q. exact (before_irrefl _ _ _ (Nd x Ix) B). }
    pose proof (WO x p q u v Ix B Hp Hq N) as H. split; auto. apply (I5 x Ix); auto.
    destruct (writer_spec _ _ _ Hq) as (b & Ib & Eb & Jb). exists b, q. auto. }
  (* reads: after what is observed, before the next write *)
  assert (Obs : forall x a, In x cells -> In a A -> reads a x ->
                let w := obsat (areads a) x in
                (match w with None => True
                 | Some w0 => exists u, writer A x w0 = Some u /\ before (co x) (Some u) (Some (aid a)) end) /\
                (forall s0 v, nextw (flat_map (wof x) (co x)) w = Some s0 -> writer A x s0 = Some v -> v <> aid a ->
                   before (co x) (Some (aid a)) (Some v) /\ before com (aid a) v)).
  { intros x a Ix Ia R. cbv zeta. destruct (I3 x Ix a Ia R) as (Iw & Bw & Nb). split.
    - destruct (obsat (areads a) x) as [w0|] eqn:Ob; auto.
      pose proof (wf_obs _ _ W a x w0 Ia R Ob) as Wn. destruct (writer_in x w0 Wn) as (u & Hu).
      exists u. cbn [obsnode] in Bw. rewrite Hu in Bw. auto.
    - intros s0 v Nx Hs N. assert (Wv : writes_at A x v).
      { destruct (writer_spec _ _ _ Hs) as (b & Ib & Eb & Jb). exists b, s0. auto. }
      assert (Cv : In (Some v) (co x)).
      { destruct (writer_spec _ _ _ Hs) as (b & Ib & <- & Jb). exact (proj1 (Node x b s0 Ix Ib Jb)). }
      assert (Ca : In (Some (aid a)) (co x)) by (apply On; auto; apply reads_oncell; exact R).
      assert (H : before (co x) (Some (aid a)) (Some v)).
      { assert (Ne : Some (aid a) <> Some v) by congruence.
        destruct (before_total _ (co x) _ _ Ca Cv Ne) as [H|H]; auto. exfalso.
        apply (Nb (Some v) Wv); auto.
        (* v's write is after the observed one *)
        destruct (writer_spec _ _ _ Hs) as (b & Ib & Eb & Jb).
        destruct (Node x b s0 Ix Ib Jb) as [_ Sv]. rewrite Eb in Sv.
        destruct (obsat (areads a) x) as [w0|] eqn:Ob; cbn [obsnode].
        - pose proof (wf_obs _ _ W a x w0 Ia R Ob) as Wn. destruct (writer_in x w0 Wn) as (u & Hu). rewrite Hu in *.
          assert (Nuv : u <> v).
          { intros ->. destruct (writer_spec _ _ _ Hu) as (b2 & Ib2 & Eb2 & J2).
            assert (b2 = b) by (apply same_aid; auto; congruence). subst b2.
            pose proof (wf_one _ _ W b x w0 s0 Ib J2 Jb). subst s0.
            pose proof (Nd x Ix) as N0. apply (Mem x w0 Ix) in Wn. apply in_split in Wn. destruct Wn as (o1 & o2 & Eo).
            rewrite Eo in N0, Nx. apply NoDup_remove_2 in N0.
            rewrite nextw_split in Nx by (intros K; apply N0; apply in_or_app; auto).
            destruct o2; [discriminate|]. injection Nx as ->. apply N0. apply in_or_app. right. left. reflexivity. }
          apply (WO x w0 s0 u v Ix); auto.
          apply (Mem x w0 Ix) in Wn. pose proof Wn as Wn'. apply in_split in Wn'. destruct Wn' as (o1 & o2 & Eo).
          pose proof (Nd x Ix) as N0. rewrite Eo in N0, Nx |- *. apply NoDup_remove_2 in N0.
          rewrite nextw_split in Nx by (intros K; apply N0; apply in_or_app; auto).
          destruct o2 as [|y r]; [discriminate|]. injection Nx as ->. exists o1, [], r. reflexivity.
        - apply before_in in H. destruct (co x) as [|h r] eqn:Ec; [destruct Cv|].
          assert (h = None).
          { assert (Nn : In None (h :: r)) by (rewrite <- Ec; apply (Cp x Ix); exact I).
            destruct Nn as [Q|Q]; auto. destruct h as [h|]; auto. exfalso.
            assert (B1 : before (co x) None (Some h)) by (apply (I1 x Ix); [rewrite Ec; left; reflexivity|discriminate]).
            rewrite Ec in B1. destruct (before_inv _ _ _ _ _ B1) as [[E _]|B2]; [discriminate|].
            destruct (before_in _ _ _ _ B2) as [_ K]. pose proof (proj1 (Cp x Ix)) as N0. rewrite Ec in N0.
            apply NoDup_cons_iff in N0. exact (proj1 N0 K). }
          subst h. destruct Cv as [Q|Q]; [discriminate|]. apply before_head. exact Q. }
      split; auto. apply (I5 x Ix); auto. }
  assert (Edge : forall x, In x cells -> forall u v, erel (celledges A x (flat_map (wof x) (co x))) u v -> before (co x) (Some u) (Some v)).
  { intros x Ix u v E. unfold erel, celledges in E. rewrite !in_app_iff in E. destruct E as [E|[E|[E|[E|E]]]].
    - apply (ChainE x u v Ix E).
    - apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia. destruct Ia as [Ia _]. unfold fr in E.
      destruct (memn x (map fst (areads a))) eqn:M; [|destruct E]. cbn [negb] in E.
      destruct (nextw _ _) as [s0|] eqn:Nx; [|destruct E]. destruct (writer A x s0) as [w|] eqn:H; [|destruct E].
      destruct (Nat.eqb_spec w (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
      apply memn_in in M. exact (proj1 (proj2 (Obs x a Ix Ia M) s0 w Nx H n)).
    - apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia. destruct Ia as [Ia Oa].
      destruct (obsat (areads a) x) as [w|] eqn:Ob; [|destruct E]. destruct (writer A x w) as [w'|] eqn:H; [|destruct E].
      destruct (Nat.eqb_spec w' (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
      assert (R : reads a x).
      { red. clear - Ob. induction (areads a) as [|[y z] l IH]; [discriminate|]. cbn in *.
        destruct (Nat.eqb_spec x y); [left; auto|right; auto]. }
      pose proof (proj1 (Obs x a Ix Ia R)) as Q. cbv beta zeta in Q. rewrite Ob in Q. destruct Q as (u & Hu & B).
      rewrite H in Hu. injection Hu as <-. exact B.
    - apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia. destruct Ia as [Ia Oa].
      apply in_flat_map in E. destruct E as (b & Ib & E). apply filter_In in Ib. destruct Ib as [Ib Ob].
      destruct (Nat.eqb_spec (actx a) (actx b)); [|destruct E]. cbn [andb] in E.
      destruct (Nat.ltb_spec (aslot a) (aslot b)); [|destruct E]. destruct E as [E|[]]. injection E as <- <-.
      apply (I2 x Ix); auto.
    - apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia. destruct Ia as [Ia Oa].
      apply in_flat_map in E. destruct E as (w & Iw & E). destruct (writer A x w) as [w'|] eqn:H; [|destruct E].
      destruct (Nat.eqb_spec w' (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
      apply (I4 x Ix a w w'); auto. }
  split; [|split; [|split; [|split]]].
  - intros x N. destruct (memn x cells) eqn:M; auto. apply memn_in in M. contradiction.
  - intros x Ix. rewrite (Sm x Ix). split; [apply Nd; exact Ix|]. intros w. apply Mem. exact Ix.
  - intros x Ix a Ia. rewrite (Sm x Ix). unfold atomicb.
    destruct (memn x (map fst (areads a))) eqn:Mr; [|reflexivity].
    destruct (memn x (map fst (awrites a))) eqn:Mw; [|reflexivity]. cbn [andb negb orb].
    apply memn_in in Mr, Mw. apply in_map_iff in Mw. destruct Mw as ((y, wa) & Ey & J). cbn in Ey. subst y.
    destruct (Node x a wa Ix Ia J) as [Ca Sa].
    (* the write after the observed one exists and is this access's *)
    destruct (I3 x Ix a Ia Mr) as (Iw & Bw & Nb).
    assert (Iwa : In wa (flat_map (wof x) (co x))) by (apply in_flat_map; eauto).
    assert (Aft : match obsat (areads a) x with None => True | Some w0 => before (flat_map (wof x) (co x)) w0 wa end).
    { destruct (obsat (areads a) x) as [w0|] eqn:Ob; auto. cbn [obsnode] in *.
      pose proof (wf_obs _ _ W a x w0 Ia Mr Ob) as Wn. destruct (writer_in x w0 Wn) as (u & Hu). rewrite Hu in *.
      destruct (writer_spec _ _ _ Hu) as (b & Ib & Eb & Jb). destruct (Node x b w0 Ix Ib Jb) as [_ Sb].
      exact (before_flat _ (wof x) (co x) _ _ w0 wa Bw ltac:(rewrite Eb in Sb; exact Sb) Sa). }
    assert (Nx : exists s0, nextw (flat_map (wof x) (co x)) (obsat (areads a) x) = Some s0 /\
                 In s0 (flat_map (wof x) (co x)) /\ (s0 = wa \/ before (flat_map (wof x) (co x)) s0 wa)).
    { destruct (obsat (areads a) x) as [w0|].
      - destruct Aft as (l1 & l2 & l3 & E). pose proof (Nd x Ix) as N0. rewrite E in N0 |- *.
        apply NoDup_remove_2 in N0. rewrite nextw_split by (intros K; apply N0; apply in_or_app; auto).
        destruct l2 as [|b l2]; cbn [app].
        + exists wa. repeat split; auto. rewrite !in_app_iff. right. right. left. reflexivity.
        + exists b. split; auto. split; [rewrite in_app_iff; right; right; left; reflexivity|].
          right. exists (l1 ++ [w0]), l2, l3. rewrite <- app_assoc. reflexivity.
      - destruct (flat_map (wof x) (co x)) as [|h r] eqn:E; [destruct Iwa|]. exists h.
        split; [reflexivity|]. split; [left; reflexivity|].
        destruct Iwa as [->|Q]; [left; reflexivity|right; apply before_head; exact Q]. }
    destruct Nx as (s0 & Nx & Is & C). rewrite Nx.
    destruct (writer_in x s0 (proj1 (Mem x s0 Ix) Is)) as (v & Hv). rewrite Hv. apply Nat.eqb_eq.
    destruct (Nat.eq_dec v (aid a)) as [Q|N]; auto. exfalso.
    pose proof (proj1 (proj2 (Obs x a Ix Ia Mr) s0 v Nx Hv N)) as B1.
    destruct C as [->|C].
    + rewrite (writer_uniq x wa a Ia J) in Hv. congruence.
    + assert (B2 : before (co x) (Some v) (Some (aid a))).
      { apply (WO x s0 wa v (aid a) Ix C Hv (writer_uniq x wa a Ia J) N). }
      exact (before_irrefl _ _ _ (proj1 (Cp x Ix)) (before_trans _ _ _ _ _ (proj1 (Cp x Ix)) B1 B2)).
  - intros x Ix. rewrite (Sm x Ix). intros a P.
    assert (H : forall u v, clos_trans nat (erel (celledges A x (flat_map (wof x) (co x)))) u v -> before (co x) (Some u) (Some v)).
    { intros u v Q. induction Q as [u v E|u v r _ IH1 _ IH2]; [exact (Edge x Ix u v E)|].
      exact (before_trans _ _ _ _ _ (proj1 (Cp x Ix)) IH1 IH2). }
    exact (before_irrefl _ _ _ (proj1 (Cp x Ix)) (H _ _ P)).
  - apply (acyclic_of _ com (proj1 Mp)). intros u v E. unfold erel, comedges in E. apply in_app_iff in E.
    destruct E as [E|E].
    + apply in_flat_map in E. destruct E as (x & Ix & E). rewrite (Sm x Ix) in E. apply in_app_iff in E. destruct E as [E|E].
      * apply (ChainE x u v Ix E).
      * apply in_flat_map in E. destruct E as (a & Ia & E). apply filter_In in Ia. destruct Ia as [Ia _]. unfold fr in E.
        destruct (memn x (map fst (areads a))) eqn:M; [|destruct E]. cbn [negb] in E.
        destruct (nextw _ _) as [s0|] eqn:Nx; [|destruct E]. destruct (writer A x s0) as [w|] eqn:H; [|destruct E].
        destruct (Nat.eqb_spec w (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
        apply memn_in in M. exact (proj2 (proj2 (Obs x a Ix Ia M) s0 w Nx H n)).
    + unfold edges6 in E. apply in_flat_map in E. destruct E as (a & Ia & E). apply in_flat_map in E.
      destruct E as (w & Iw & E). destruct (writer_any A w) as [w'|] eqn:H; [|destruct E].
      destruct (Nat.eqb_spec w' (aid a)); [destruct E|]. destruct E as [E|[]]. injection E as <- <-.
      exact (I6 a w w' Ia Iw H n).
Qed.

(* 2.3.3 "There shall be ... one order": Model.ordered says exactly that the orders exist *)
Theorem ordered_iff : (exists wo, ordered cells A wo) <-> (exists co com, text_orders cells A co com).
Proof.
  split.
  - intros (wo & O). exact (orders_of wo O).
  - intros (co & com & T). exact (ordered_of co com T).
Qed.
End Eq.
