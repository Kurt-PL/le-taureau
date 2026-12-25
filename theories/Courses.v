(* Walks.  The valuations of a context form a tree: at each slot the course walked so far says how
   wide the next read is, and a storage of finitely many symbols gives it finitely many
   continuations.  What stays once it holds comes to hold along every branch exactly where one length
   of walk serves all valuations (settled_iff_common), by plain induction.  Then: an execution that
   ends at E, with the places of its early parts within M, is an execution of Model.v of length M
   (lengthened). *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements AccessFacts.
Import ListNotations.

Section Walks.
Context {Ini : Init}.
Variables (p : prog) (t : trace) (c : nat) (cnt : list nat) (rel : list (rkey * bool)).

Definition walk_to (nu : valu) (n : nat) : wstate := wrun p c t cnt rel false nu n.

(* a course: what the valuation gives at each slot walked so far *)
Definition course := list (val * bool).
Definition along (l : course) : valu :=
  mkV (fun k => fst (nth k l (0, false))) (fun k => snd (nth k l (0, false))).
Definition prefix (f : nat -> val * bool) (n : nat) : course := map f (seq 0 n).
Definition of_path (f : nat -> val * bool) : valu := mkV (fun k => fst (f k)) (fun k => snd (f k)).

Lemma walk_to_S : forall nu n, walk_to nu (S n) = vstep p c t cnt rel false nu (walk_to nu n) n.
Proof. intros nu n. unfold walk_to, wrun. rewrite seq_S, fold_left_app. reflexivity. Qed.
(* a slot pushes at most one evaluation, its own *)
Lemma walk_step : forall nu n, snd (walk_to nu (S n)) = snd (walk_to nu n) \/
  exists e, snd (walk_to nu (S n)) = e :: snd (walk_to nu n) /\ eslot e = n.
Proof.
  intros nu n. rewrite walk_to_S. destruct (walk_to nu n) as [[r u] o]. unfold vstep.
  destruct (negb _); [left; reflexivity|]. destruct (ins p c n r); cbv zeta; cbn [snd]; eauto.
Qed.
Lemma walk_to_local : forall nu nu' n, (forall k, k < n -> vf nu k = vf nu' k /\ vg nu k = vg nu' k) ->
  walk_to nu n = walk_to nu' n.
Proof.
  intros nu nu' n. induction n as [|n IH]; intros H; [reflexivity|].
  rewrite !walk_to_S, IH by (intros; apply H; lia). unfold vstep. destruct (H n ltac:(lia)) as [A B].
  rewrite A, B. reflexivity.
Qed.

Lemma prefix_length : forall f n, length (prefix f n) = n.
Proof. intros f n. unfold prefix. rewrite length_map, length_seq. reflexivity. Qed.
Lemma prefix_S : forall f n, prefix f (S n) = prefix f n ++ [f n].
Proof. intros f n. unfold prefix. rewrite seq_S, map_app. reflexivity. Qed.
Definition extends (f : nat -> val * bool) (l : course) : Prop := prefix f (length l) = l.
Lemma nth_prefix : forall f n k d, k < n -> nth k (prefix f n) d = f k.
Proof.
  intros f n k d L. unfold prefix. rewrite (nth_indep _ d (f 0)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.
Lemma walk_extends : forall f l, extends f l -> walk_to (of_path f) (length l) = walk_to (along l) (length l).
Proof.
  intros f l E. apply walk_to_local. intros k L. unfold of_path, along. cbn [vf vg].
  assert (Q : nth k l (0, false) = f k) by (rewrite <- E; apply nth_prefix; exact L).
  rewrite Q. auto.
Qed.

(* ---------- the continuations of a course ---------- *)
Variable F : list val.                     (* the symbols, listed *)

Fixpoint words (n : nat) : list (list val) :=
  match n with 0 => [[]] | S n => flat_map (fun a => map (cons a) (words n)) F end.
Lemma in_words : forall l, Forall (fun v => In v F) l -> In l (words (length l)).
Proof.
  intros l H. induction H as [|a l Ia H IH]; [left; reflexivity|]. cbn [length words].
  apply in_flat_map. exists a. split; [exact Ia|]. apply in_map. exact IH.
Qed.
(* how many cells the next slot reads, on the course walked so far *)
Definition width (r : regs) (k : nat) : nat := length (icells (ins p c k r)).
Definition next (l : course) : list (val * bool) :=
  list_prod (map enc (words (width (fst (fst (walk_to (along l) (length l)))) (length l)))) [true; false].
Definition follows (f : nat -> val * bool) : Prop := forall k, In (f k) (next (prefix f k)).

(* what is asked of the evaluations walked; it stays once it holds *)
Variable P : list ev -> bool.
Hypothesis Stays : forall l r, P l = true -> P (l ++ r) = true.

Definition walked (nu : valu) (n : nat) : list ev := perform p c t cnt rel false nu n.
Lemma walked_longer : forall nu n m, n <= m -> P (walked nu n) = true -> P (walked nu m) = true.
Proof.
  intros nu n m L H. induction L as [|m L IH]; [exact H|].
  assert (G : exists r, walked nu (S m) = walked nu m ++ r).
  { unfold walked, perform. change (wrun p c t cnt rel false nu (S m)) with (walk_to nu (S m)).
    change (wrun p c t cnt rel false nu m) with (walk_to nu m). rewrite walk_to_S.
    destruct (walk_to nu m) as [[r u] o]. unfold vstep. destruct (negb _); [exists []; rewrite app_nil_r; reflexivity|].
    destruct (ins p c m r); cbn [snd rev]; try (eexists; reflexivity). exists []. rewrite app_nil_r. reflexivity. }
  destruct G as (r & ->). apply Stays. exact IH.
Qed.

(* the course stands, or it goes on and every continuation is settled *)
Inductive settled : course -> Prop :=
| stands : forall l, P (walked (along l) (length l)) = true -> settled l
| goes : forall l, (forall a, In a (next l) -> settled (l ++ [a])) -> settled l.

Lemma settled_paths : forall l, settled l ->
  exists N, forall f, extends f l -> follows f -> P (walked (of_path f) N) = true.
Proof.
  intros l H. induction H as [l H|l _ IH].
  - exists (length l). intros f E _. unfold walked, perform.
    change (wrun p c t cnt rel false (of_path f) (length l)) with (walk_to (of_path f) (length l)).
    rewrite (walk_extends f l E). exact H.
  - assert (All : forall T, incl T (next l) ->
              exists N, forall a f, In a T -> extends f (l ++ [a]) -> follows f -> P (walked (of_path f) N) = true).
    { induction T as [|a T IHT]; intros Inc; [exists 0; intros a f []|].
      destruct IHT as (N & A); [intros x I; apply Inc; right; exact I|].
      destruct (IH a (Inc a (or_introl eq_refl))) as (M & B). exists (Nat.max N M). intros b f [<-|I] E W.
      - apply (walked_longer _ M); [lia|]. apply B; assumption.
      - apply (walked_longer _ N); [lia|]. apply (A b); assumption. }
    destruct (All (next l) (incl_refl _)) as (N & A). exists N. intros f E W.
    apply (A (f (length l))).
    + pose proof (W (length l)) as Q. rewrite E in Q. exact Q.
    + unfold extends in *. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, prefix_S, E. reflexivity.
    + exact W.
Qed.

(* one length for all valuations settles every course: nothing about the symbols is used *)
Lemma common_settles : forall N, (forall nu, P (walked nu N) = true) -> settled [].
Proof.
  intros N H.
  assert (G : forall d l, N <= length l + d -> settled l).
  { induction d as [|d IH]; intros l L.
    - apply stands. apply (walked_longer _ N); [lia|apply H].
    - apply goes. intros a _. apply IH. rewrite length_app. cbn [length]. lia. }
  exact (G N [] ltac:(cbn; lia)).
Qed.

(* finitely many symbols: every valuation walks as some path of the tree does *)
Variable S0 : val -> Prop.
Hypothesis Sym : symbols p S0.
Hypothesis Listed : forall v, S0 v -> In v F.

Definition read (n : nat) (v : val) : val := enc (projs n (fill n v)).
Lemma read_back : forall n v, projs n (fill n (read n v)) = projs n (fill n v).
Proof.
  intros n v. unfold read. destruct Sym as (_ & _ & All & Fix_).
  rewrite (Fix_ n (projs n (fill n v)) (projs_length _ _) (All n v)).
  destruct n; [reflexivity|]. pose proof (projs_length (S n) (fill (S n) v)) as L.
  rewrite <- L at 1. apply projs_enc. destruct (projs (S n) (fill (S n) v)); [discriminate L|discriminate].
Qed.
Definition path_of (nu : valu) (k : nat) : val * bool :=
  (read (width (fst (fst (walk_to nu k))) k) (vf nu k), vg nu k).
Lemma walk_path : forall nu n, walk_to (of_path (path_of nu)) n = walk_to nu n.
Proof.
  intros nu n. induction n as [|n IH]; [reflexivity|]. rewrite !walk_to_S, IH.
  destruct (walk_to nu n) as [[r u] o] eqn:E. unfold vstep, of_path, path_of, width. cbn [vf vg fst snd].
  rewrite E. cbn [fst]. rewrite read_back. reflexivity.
Qed.
Lemma path_follows : forall nu, follows (path_of nu).
Proof.
  intros nu k. unfold next. rewrite prefix_length.
  assert (W : walk_to (along (prefix (path_of nu) k)) k = walk_to nu k).
  { assert (Q : walk_to (of_path (path_of nu)) (length (prefix (path_of nu) k)) =
                walk_to (along (prefix (path_of nu) k)) (length (prefix (path_of nu) k))).
    { apply walk_extends. unfold extends. rewrite prefix_length. reflexivity. }
    rewrite prefix_length in Q. rewrite <- Q. apply walk_path. }
  rewrite W. unfold path_of. apply in_prod; [|destruct (vg nu k); cbn; auto].
  unfold read. apply in_map. set (w := width _ _).
  assert (I : In (projs w (fill w (vf nu k))) (words (length (projs w (fill w (vf nu k)))))).
  { apply in_words. destruct Sym as (_ & _ & All & _). eapply Forall_impl; [|apply All]. exact Listed. }
  rewrite projs_length in I. exact I.
Qed.

Theorem settled_iff_common : settled [] <-> exists N, forall nu, P (walked nu N) = true.
Proof.
  split.
  - intros H. destruct (settled_paths [] H) as (N & A). exists N. intros nu.
    specialize (A (path_of nu) eq_refl (path_follows nu)). unfold walked, perform in *.
    change (wrun p c t cnt rel false (of_path (path_of nu)) N) with (walk_to (of_path (path_of nu)) N) in A.
    rewrite walk_path in A. exact A.
  - intros (N & H). exact (common_settles N H).
Qed.
End Walks.

(* ---------- an execution that ends at E, with the places of its early parts within M ---------- *)
Section Lengthen.
Context {Ini : Init}.
Variables (p : prog) (t : trace) (E M : nat).
Hypothesis Le : E <= M.
Hypothesis Ends : forall c k, E <= k -> ins p c k (actregs p t c E) = INop.

Lemma longer_walk : forall c t' cnt rel act nu,
  (forall k, E <= k -> ins p c k (fst (fst (wrun p c t' cnt rel act nu E))) = INop) ->
  wrun p c t' cnt rel act nu M = wrun p c t' cnt rel act nu E.
Proof.
  intros c t' cnt rel act nu H.
  assert (G : forall m, E <= m -> wrun p c t' cnt rel act nu m = wrun p c t' cnt rel act nu E); [|exact (G M Le)].
  intros m L. induction L as [|m L IH]; [reflexivity|]. unfold wrun in *.
  rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. rewrite IH.
  destruct (fold_left _ (seq 0 E) _) as [[r u] o]. unfold vstep. cbn [fst] in H. rewrite (H m L). reflexivity.
Qed.
Lemma longer_actual : forall c, wrun p c t [] [] true nuact M = wrun p c t [] [] true nuact E.
Proof. intros c. apply longer_walk. exact (Ends c). Qed.

(* the parts before time n: up to the first evaluation that is not complete they walk as all do *)
Variable n : nat.
Let t0 := firstn n t.
Hypothesis Obs : forall q a x w, q < n -> nth_error t q = Some a -> obsat (pobs a) x = Some w -> w < n.
Hypothesis Will : forall l s o, storeof l 0 t = Some (s, o) -> l < n -> partwill t0 l = true.

Lemma takepart_app : forall c s u i l r q, takepart t0 c s u i l = Some q -> takepart t c s u i (l ++ r) = Some q.
Proof.
  intros c s u i l r q. revert i. induction l as [|a l IH]; intros i H; [discriminate|]. cbn [app takepart] in *.
  destruct (_ && _ && _); [exact H|apply IH; exact H].
Qed.
Lemma take_longer : forall c s u q, take t0 c s u = Some q -> take t c s u = Some q /\ q < n.
Proof.
  intros c s u q H. split.
  - unfold take in *. pose proof (takepart_app c s u 0 t0 (skipn n t) q H) as Q.
    assert (J : t0 ++ skipn n t = t) by apply firstn_skipn. rewrite J in Q. exact Q.
  - unfold take in H. assert (G : forall l i, takepart t0 c s u i l = Some q -> q < i + length l).
    { induction l as [|a l IH]; intros i G; [discriminate|]. cbn [takepart length] in *.
      destruct (_ && _ && _); [injection G as <-; lia|]. specialize (IH _ G). lia. }
    specialize (G _ _ H). unfold t0 in G. rewrite length_firstn in G. lia.
Qed.
Lemma nth_t0 : forall q, q < n -> nth_error t0 q = nth_error t q.
Proof. intros q L. unfold t0. rewrite nth_error_firstn. destruct (Nat.ltb_spec q n); [reflexivity|lia]. Qed.
Lemma syms_longer : forall q xs, q < n -> map (osym t (partobs t q)) xs = map (osym t0 (partobs t0 q)) xs.
Proof.
  intros q xs L. assert (P : partobs t0 q = partobs t q) by (unfold partobs; rewrite nth_t0 by exact L; reflexivity).
  rewrite P. apply map_ext. intros x. unfold osym. destruct (obsat (partobs t q) x) as [w|] eqn:O; [|reflexivity].
  unfold partobs in O. destruct (nth_error t q) as [a|] eqn:Q; [|discriminate].
  unfold wval. rewrite nth_t0 by exact (Obs q a x w L Q O). reflexivity.
Qed.
Lemma storeof_longer : forall l i a b v, storeof l i a = Some v -> storeof l i (a ++ b) = Some v.
Proof.
  intros l i a b v. revert i. induction a as [|y a IH]; intros i H; [discriminate|]. cbn [app storeof] in *.
  destruct (pkd y); auto. destruct (l =? l0); auto.
Qed.

Lemma step_longer : forall c w k e, snd (vstep p c t0 [] [] true nuact w k) = e :: snd w -> complete t0 e = true ->
  vstep p c t [] [] true nuact w k = vstep p c t0 [] [] true nuact w k.
Proof.
  intros c [[r u] o] k e P C. unfold vstep in *.
  destruct (negb (executes (ins p c k r) r)); [reflexivity|].
  destruct (ins p c k r) as [md xs g|md xs g v|md xs g ex nw|f|]; cbn [snd] in P; cbv zeta; cbn [icells]; [| | | |reflexivity].
  - injection P as <-. unfold complete in C. cbn [ei elp] in C.
    destruct (take t0 c (KLd (dd xs), opT md) u) as [q|] eqn:T; [|discriminate].
    destruct (take_longer _ _ _ _ T) as [-> L]. rewrite (syms_longer q _ L). reflexivity.
  - injection P as <-. unfold complete in C. cbn [ei esp] in C.
    destruct (take t0 c _ u) as [q|] eqn:T; [|discriminate].
    destruct (take_longer _ _ _ _ T) as [-> _]. reflexivity.
  - injection P as <-. unfold complete in C. cbn [ei elp esp] in C.
    destruct (take t0 c (KCl (dd xs) true, opT md) u) as [q|] eqn:T; [|discriminate].
    destruct (take_longer _ _ _ _ T) as [-> L]. rewrite (syms_longer q _ L).
    assert (S : storeof q 0 t = storeof q 0 t0).
    { destruct (storeof q 0 t0) as [v|] eqn:S0.
      - rewrite <- (firstn_skipn n t). apply storeof_longer. exact S0.
      - destruct (storeof q 0 t) as [[s o9]|] eqn:S1; [|reflexivity]. exfalso.
        rewrite (Will q s o9 S1 L) in C. cbn in C. discriminate. }
    rewrite S. reflexivity.
  - injection P as <-. unfold complete in C. cbn [ei esp] in C.
    destruct (take t0 c (KF f, opT ty0) u) as [q|] eqn:T; [|discriminate].
    destruct (take_longer _ _ _ _ T) as [-> _]. reflexivity.
Qed.

Lemma pushes_one : forall c t' w k, vstep p c t' [] [] true nuact w k = w /\ snd (vstep p c t' [] [] true nuact w k) = snd w
  \/ exists e, snd (vstep p c t' [] [] true nuact w k) = e :: snd w.
Proof.
  intros c t' [[r u] o] k. unfold vstep. destruct (negb _); [left; split; reflexivity|].
  destruct (ins p c k r); cbn [snd]; try (right; eexists; reflexivity). left. split; reflexivity.
Qed.
Lemma same_while_complete : forall c m,
  (forall e, In e (snd (wrun p c t0 [] [] true nuact m)) -> complete t0 e = true) ->
  wrun p c t [] [] true nuact m = wrun p c t0 [] [] true nuact m.
Proof.
  intros c m. unfold wrun. induction m as [|m IH]; intros H; [reflexivity|].
  rewrite seq_S, !fold_left_app in *. cbn [fold_left Nat.add] in *.
  set (w := fold_left (vstep p c t0 [] [] true nuact) (seq 0 m) _) in *.
  assert (G : forall e, In e (snd w) -> complete t0 e = true).
  { intros e I. apply H. destruct (pushes_one c t0 w m) as [[_ Q]|(e9 & Q)]; rewrite Q; [exact I|right; exact I]. }
  rewrite (IH G). fold w. destruct (pushes_one c t0 w m) as [[Q _]|(e & Q)].
  - rewrite Q. unfold vstep in *. destruct w as [[r u] o]. destruct (negb _); [reflexivity|].
    destruct (ins p c m r); try reflexivity; apply (f_equal (fun s => length (snd s))) in Q; cbn in Q; lia.
  - apply (step_longer c w m e Q). apply H. rewrite Q. left. reflexivity.
Qed.

Lemma longer_inorder : forall x, inorder p t0 x M = inorder p t0 x E.
Proof.
  intros x. unfold inorder, actual, perform.
  set (f := fun e => negb (complete t0 e)).
  assert (Pre : exists a, rev (snd (wrun p (pctx x) t0 [] [] true nuact M)) =
                          rev (snd (wrun p (pctx x) t0 [] [] true nuact E)) ++ a).
  { assert (G : forall m, E <= m -> exists a, rev (snd (wrun p (pctx x) t0 [] [] true nuact m)) =
                                          rev (snd (wrun p (pctx x) t0 [] [] true nuact E)) ++ a); [|exact (G M Le)].
    intros m L. induction L as [|m L (a & IH)]; [exists []; rewrite app_nil_r; reflexivity|]. unfold wrun in *.
    rewrite seq_S, fold_left_app. cbn [fold_left Nat.add].
    destruct (pushes_one (pctx x) t0 (fold_left (vstep p (pctx x) t0 [] [] true nuact) (seq 0 m) ((fun _ => 0), [], [])) m)
      as [[_ Q]|(e & Q)]; rewrite Q.
    - exists a. exact IH.
    - cbn [rev]. rewrite IH. exists (a ++ [e]). rewrite app_assoc. reflexivity. }
  destruct Pre as (a & Pre). destruct (find f (rev (snd (wrun p (pctx x) t0 [] [] true nuact E)))) as [e|] eqn:Fd.
  - assert (Q : find f (rev (snd (wrun p (pctx x) t0 [] [] true nuact M))) = Some e).
    { rewrite Pre. clear - Fd. induction (rev _) as [|y l IH]; [discriminate|]. cbn [app find] in *. destruct (f y); auto. }
    rewrite Q. reflexivity.
  - assert (All : forall e, In e (snd (wrun p (pctx x) t0 [] [] true nuact E)) -> complete t0 e = true).
    { intros e I. apply in_rev in I. pose proof (find_none _ _ Fd e I) as Q. unfold f in Q.
      apply negb_false_iff in Q. exact Q. }
    rewrite (longer_walk (pctx x) t0 [] [] true nuact).
    + rewrite Fd. reflexivity.
    + rewrite <- (same_while_complete (pctx x) E All). exact (Ends (pctx x)).
Qed.
End Lengthen.

Section Lengthened.
Context {Ini : Init}.
Variables (p : prog) (t : trace) (wo : cell -> list wid) (E M : nat).

(* finished and ordered as an execution that ends at E; each part in order, or early with its place
   within M: it is an execution of length M *)
Theorem lengthened : E <= M -> (forall c k, E <= k -> ins p c k (actregs p t c E) = INop) ->
  finishedb p E t = true -> ordered (tcells (accs p E t)) (accs p E t) wo ->
  (forall n x, nth_error t n = Some x ->
     pctx x < length p /\ shape_okb (firstn n t) x = true /\
     ((inorder p (firstn n t) x E = true /\ nocommit x = true) \/
      (inorder p (firstn n t) x E = false /\ early p (firstn n t) x M))) ->
  (forall n, satisfiable p (firstn n t) M) ->
  admissible p M t wo /\ (forall c k, M <= k -> ins p c k (actregs p t c M) = INop) /\
  (forall n x, nth_error t n = Some x -> inorder p (firstn n t) x M = inorder p (firstn n t) x E).
Proof.
  intros Le Ends Fin Ord Parts Sat.
  assert (Obs : forall n q a x w, n <= length t -> q < n -> nth_error t q = Some a -> obsat (pobs a) x = Some w -> w < n).
  { intros n q a y w Ln Lq Ha O. destruct (Parts q a Ha) as (_ & Sh & _).
    assert (B : w < length (firstn q t)).
    { unfold shape_okb in Sh.
      assert (G : forall xs, obs_okb (firstn q t) xs (pobs a) = true -> w < length (firstn q t)).
      { intros xs H. unfold obs_okb in H. apply andb_true_iff in H. destruct H as [_ H]. rewrite forallb_forall in H.
        assert (I : In (y, Some w) (pobs a)).
        { clear - O. induction (pobs a) as [|[z v] l IH]; [discriminate|]. cbn [obsat] in O.
          destruct (Nat.eqb_spec y z) as [->|]; [subst; left; reflexivity|right; auto]. }
        specialize (H _ I). cbn [snd] in H. destruct (nth_error (firstn q t) w) eqn:Q; [|discriminate].
        apply nth_error_Some. congruence. }
      destruct (pkd a); try (exact (G _ Sh)); destruct (pobs a); discriminate. }
    rewrite length_firstn in B. lia. }
  assert (Will : forall n l s o, n <= length t -> storeof l 0 t = Some (s, o) -> l < n -> partwill (firstn n t) l = true).
  { intros n l s o Ln St Ll. destruct (storeof_spec _ _ _ _ _ St) as (a & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
    destruct (Parts s a Ha) as (_ & _ & Ok).
    assert (W : partwill (firstn s t) l = true).
    { destruct Ok as [[Io _]|[_ (Es & _)]].
      - unfold inorder in Io. destruct (find _ _) as [e|]; [|discriminate]. rewrite Ka in Io.
        repeat (apply andb_true_iff in Io; destruct Io as [Io ?]). assumption.
      - unfold early_static in Es. apply andb_true_iff in Es. destruct Es as [Es _]. apply andb_true_iff in Es.
        destruct Es as [_ Sr]. unfold store_loaded in Sr. rewrite Ka in Sr. exact Sr. }
    unfold partwill in W |- *. rewrite nth_error_firstn in W. rewrite nth_error_firstn.
    destruct (Nat.ltb_spec l s); [|discriminate]. destruct (Nat.ltb_spec l n); [exact W|lia]. }
  assert (Io : forall n x, nth_error t n = Some x -> inorder p (firstn n t) x M = inorder p (firstn n t) x E).
  { intros n x Hx. assert (L : n < length t) by (apply nth_error_Some; congruence).
    apply (longer_inorder p t E M Le Ends n (fun q a y w => Obs n q a y w ltac:(lia))
             (fun l s o => Will n l s o ltac:(lia))). }
  assert (R : forall n, n <= length t -> run p M (firstn n t)).
  { induction n as [|n IH]; intros L; [constructor|].
    destruct (nth_error t n) as [x|] eqn:Hx; [|apply nth_error_None in Hx; lia].
    assert (Q : firstn (S n) t = firstn n t ++ [x]).
    { clear - Hx. revert t Hx. induction n as [|n IH]; intros [|a l] H; try discriminate.
      - injection H as ->. reflexivity.
      - cbn [firstn app nth_error] in *. f_equal. apply IH. exact H. }
    rewrite Q. apply runS; [apply IH; lia| |rewrite <- Q; apply Sat].
    destruct (Parts n x Hx) as (A & B & C). split; [exact A|]. split; [exact B|]. rewrite (Io n x Hx). exact C. }
  assert (Act : forall c, actual p t c M = actual p t c E).
  { intros c. unfold actual, perform. rewrite (longer_actual p t E M Le Ends). reflexivity. }
  assert (Ac : accs p M t = accs p E t).
  { unfold accs. apply flat_map_ext. intros c. rewrite Act. reflexivity. }
  split; [split; [|split]|split; [|exact Io]].
  - rewrite <- (firstn_all t). apply R. apply le_n.
  - rewrite <- Fin. unfold finishedb. generalize (seq 0 (length p)). intros l. induction l as [|c l IH]; [reflexivity|].
    cbn [forallb]. rewrite IH. unfold ctx_finished. rewrite Act. reflexivity.
  - rewrite Ac. exact Ord.
  - intros c k L. unfold actregs. rewrite (longer_actual p t E M Le Ends). apply Ends. lia.
Qed.
End Lengthened.

