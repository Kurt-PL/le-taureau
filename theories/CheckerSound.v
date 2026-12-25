(* What the tests of Checker.v accept, against the definitions.  The parts, the orders and finishedness
   are those of Model.v (checks_sound, checks_complete).  With the tests on early parts they are the
   executions of the text: text_checks_sound, where every course ends within N, and
   text_checks_complete, with finitely many symbols at every N long enough.  Both for a list V of
   valuations that stands for all of them; there is such a list wherever cells per access are bounded
   and fill has finitely many behaviours on those widths. *)
From Stdlib Require Import Arith Lia List Bool Permutation Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Checker Orders AccessFacts Persistence Courses Certain Textual.
Import ListNotations.

(* ---------- acyclicity ---------- *)
Section Acyc.
Variable l : list (nat * nat).

Definition oncycle (b : nat) : Prop := clos_trans nat (erel l) b b.
Definition haspred (ns : list nat) (b : nat) : bool := existsb (fun e => Nat.eqb (snd e) b && memn (fst e) ns) l.

Lemma memn_iff : forall n s, memn n s = true <-> In n s.
Proof.
  intros n s. unfold memn. rewrite existsb_exists. split.
  - intros (m & I & E). apply Nat.eqb_eq in E. subst. exact I.
  - intros I. exists n. split; [exact I|apply Nat.eqb_refl].
Qed.
Lemma haspred_iff : forall ns b, haspred ns b = true <-> exists a, In (a, b) l /\ In a ns.
Proof.
  intros ns b. unfold haspred. rewrite existsb_exists. split.
  - intros ([a b'] & I & E). cbn [fst snd] in E. apply andb_true_iff in E. destruct E as [E M].
    apply Nat.eqb_eq in E. subst b'. exists a. split; [exact I|apply memn_iff, M].
  - intros (a & I & M). exists (a, b). split; [exact I|]. cbn [fst snd]. rewrite Nat.eqb_refl.
    apply memn_iff, M.
Qed.
Lemma cyc_pred : forall b, oncycle b -> exists a, In (a, b) l /\ oncycle a.
Proof.
  intros b C. unfold oncycle in *.
  assert (L : forall x y, clos_trans nat (erel l) x y -> exists z, In (z, y) l /\ (z = x \/ clos_trans nat (erel l) x z)).
  { intros x y H. apply clos_trans_tn1 in H. destruct H as [y H|y z H1 H2].
    - exists x. auto.
    - exists y. split; [exact H1|]. right. apply clos_tn1_trans. exact H2. }
  destruct (L b b C) as (a & I & [->|P]); [exists b; auto|].
  exists a. split; [exact I|]. apply t_trans with b; [apply t_step; exact I|exact P].
Qed.
Lemma cyc_node : forall b, oncycle b -> In b (nodes l).
Proof.
  intros b C. destruct (cyc_pred b C) as (a & I & _). unfold nodes. apply nodup_In, in_flat_map.
  exists (a, b). split; [exact I|]. right. left. reflexivity.
Qed.

Lemma peel_sound : forall n ns, (forall b, oncycle b -> In b ns) -> peel n l ns = true -> forall b, ~ oncycle b.
Proof.
  induction n as [|n IH]; intros ns H P b C; cbn [peel] in P.
  - specialize (H b C). destruct ns; [destruct H|discriminate].
  - set (ns' := filter (fun b => existsb (fun e => Nat.eqb (snd e) b && memn (fst e) ns) l) ns) in P.
    destruct (Nat.eqb_spec (length ns') (length ns)) as [E|E].
    + apply Nat.eqb_eq in P. specialize (H b C). destruct ns; [destruct H|discriminate].
    + refine (IH ns' _ P b C). intros d Cd. apply filter_In. split; [exact (H d Cd)|].
      fold (haspred ns d). apply haspred_iff. destruct (cyc_pred d Cd) as (a & I & Ca). exists a. auto.
Qed.

(* a finite set in which every node has a predecessor holds a cycle *)
Lemma closed_cycle : forall ns, ns <> [] -> (forall b, In b ns -> exists a, In (a, b) l /\ In a ns) ->
  exists b, oncycle b.
Proof.
  intros ns Ne H.
  assert (Walk : forall k b, In b ns -> exists w, length w = S k /\ incl w ns /\ hd_error w = Some b /\
             (NoDup w -> True) /\
             forall i j x y, i < j -> nth_error w i = Some x -> nth_error w j = Some y ->
                             clos_trans nat (erel l) y x).
  { induction k as [|k IH]; intros b Ib.
    - exists [b]. repeat split; auto. { intros z [<-|[]]. exact Ib. }
      intros i j x y L _ Hj. destruct j; [lia|]. destruct j; discriminate Hj.
    - destruct (H b Ib) as (a & E & Ia). destruct (IH a Ia) as (w & Len & Inc & Hd & _ & Ch).
      exists (b :: w). split; [cbn; lia|]. split; [intros z [<-|I]; auto|]. split; [reflexivity|].
      split; [auto|]. intros i j x y L Hi Hj. destruct j as [|j]; [lia|]. cbn in Hj. destruct i as [|i].
      + cbn in Hi. injection Hi as <-. destruct w as [|a0 w]; [discriminate Hd|]. injection Hd as ->.
        destruct j as [|j].
        * injection Hj as <-. apply t_step. exact E.
        * apply t_trans with a; [|apply t_step; exact E]. refine (Ch 0 (S j) a y _ eq_refl Hj). lia.
      + exact (Ch i j x y ltac:(lia) Hi Hj). }
  destruct ns as [|b0 ns0]; [congruence|].
  destruct (Walk (length (b0 :: ns0)) b0 (or_introl eq_refl)) as (w & Len & Inc & _ & _ & Ch).
  assert (ND : ~ NoDup w).
  { intros ND. pose proof (NoDup_incl_length ND Inc). lia. }
  assert (Dup : forall s : list nat, ~ NoDup s -> exists i j x, i < j /\ nth_error s i = Some x /\ nth_error s j = Some x).
  { induction s as [|a s IH]; intros D; [destruct D; constructor|].
    destruct (in_dec Nat.eq_dec a s) as [I|I].
    - apply In_nth_error in I. destruct I as (j & Hj). exists 0, (S j), a. repeat split; [lia|exact Hj].
    - destruct IH as (i & j & x & L & Hi & Hj); [intros N; apply D; constructor; auto|].
      exists (S i), (S j), x. repeat split; [lia|exact Hi|exact Hj]. }
  destruct (Dup w ND) as (i & j & x & L & Hi & Hj). exists x. exact (Ch i j x x L Hi Hj).
Qed.

Lemma peel_complete : (forall b, ~ oncycle b) -> forall n ns, length ns <= n -> peel n l ns = true.
Proof.
  intros A. induction n as [|n IH]; intros ns L; cbn [peel].
  - destruct ns; [reflexivity|cbn in L; lia].
  - set (ns' := filter (fun b => existsb (fun e => Nat.eqb (snd e) b && memn (fst e) ns) l) ns).
    destruct (Nat.eqb_spec (length ns') (length ns)) as [E|E].
    + destruct (list_eq_dec Nat.eq_dec ns []) as [Q|Q]; [rewrite Q; reflexivity|]. exfalso.
      assert (All : forall d, In d ns -> haspred ns d = true).
      { intros d Id. assert (In d ns').
        { assert (G : forall f (s : list nat), length (filter f s) = length s -> forall z, In z s -> f z = true).
          { intros f. induction s as [|y s IHs]; intros Ls z Iz; [destruct Iz|]. cbn [filter] in Ls.
            pose proof (filter_length_le f s). destruct (f y) eqn:Fy; cbn [length] in Ls; [|lia].
            destruct Iz as [<-|Iz]; [exact Fy|apply IHs; [lia|exact Iz]]. }
          apply filter_In. split; [exact Id|]. exact (G _ ns E d Id). }
        apply filter_In in H. exact (proj2 H). }
      destruct (closed_cycle ns) as (z & Cz); [exact Q| |exact (A z Cz)].
      intros d Id. apply haspred_iff, All, Id.
    + apply IH. pose proof (filter_length_le (fun b => existsb (fun e => Nat.eqb (snd e) b && memn (fst e) ns) l) ns).
      fold ns' in H. lia.
Qed.

Theorem acyclicb_spec : acyclicb l = true <-> acyclic l.
Proof.
  unfold acyclicb, acyclic. split.
  - intros P a. exact (peel_sound _ _ cyc_node P a).
  - intros A. apply peel_complete; [exact A|lia].
Qed.
End Acyc.

(* ---------- permutations and choices ---------- *)
Lemma inserts_iff : forall {X} (a : X) l o, In o (inserts a l) <-> exists l1 l2, l = l1 ++ l2 /\ o = l1 ++ a :: l2.
Proof.
  intros X a. induction l as [|b l IH]; intros o; cbn [inserts].
  - split.
    + intros [<-|[]]. exists [], []. auto.
    + intros (l1 & l2 & E & ->). symmetry in E. apply app_eq_nil in E. destruct E as [-> ->]. left. reflexivity.
  - split.
    + intros [<-|I]; [exists [], (b :: l); auto|]. apply in_map_iff in I. destruct I as (o' & <- & I).
      apply IH in I. destruct I as (l1 & l2 & -> & ->). exists (b :: l1), l2. auto.
    + intros (l1 & l2 & E & ->). destruct l1 as [|c l1].
      * left. cbn in E. subst l2. reflexivity.
      * injection E as <- ->. right. apply in_map_iff. exists (l1 ++ a :: l2). split; [reflexivity|].
        apply IH. eauto.
Qed.
Lemma perms_iff : forall {X} (l o : list X), In o (perms l) <-> Permutation l o.
Proof.
  intros X. induction l as [|a l IH]; intros o; cbn [perms].
  - split; [intros [<-|[]]; constructor|]. intros P. apply Permutation_nil in P. left. auto.
  - rewrite in_flat_map. split.
    + intros (o' & I & J). apply IH in I. apply inserts_iff in J. destruct J as (l1 & l2 & -> & ->).
      apply Permutation_cons_app. exact I.
    + intros P. assert (I : In a o) by (apply (Permutation_in _ P); left; reflexivity).
      apply in_split in I. destruct I as (l1 & l2 & ->). apply Permutation_cons_app_inv in P.
      exists (l1 ++ l2). split; [apply IH; exact P|]. apply inserts_iff. eauto.
Qed.

Section WithInit.
Context {Ini : Init}.

(* ---------- orders ---------- *)
Lemma cell_orders_iff : forall A x o, NoDup (writes_on A x) ->
  (In o (cell_orders A x) <->
   is_perm o (writes_on A x) /\ (forall a, In a A -> atomicb A x o a = true) /\ acyclic (celledges A x o)).
Proof.
  intros A x o ND. unfold cell_orders, is_perm. rewrite filter_In, perms_iff, andb_true_iff, forallb_forall, acyclicb_spec.
  split.
  - intros (P & At & Ac). split; [|auto]. split; [exact (Permutation_NoDup P ND)|].
    intros w. split; apply Permutation_in; [symmetry|]; exact P.
  - intros ((No & Same) & At & Ac). split; [|auto]. apply NoDup_Permutation; auto. intros w. symmetry. apply Same.
Qed.

Lemma choices_wo : forall A cs wo, (forall x, In x cs -> In (wo x) (cell_orders A x)) ->
  In (map (fun x => (x, wo x)) cs) (choices A cs).
Proof.
  intros A. induction cs as [|x cs IH]; intros wo H; [left; reflexivity|]. cbn [choices map].
  apply in_flat_map. exists (wo x). split; [apply H; left; reflexivity|].
  apply in_map. apply IH. intros y Iy. apply H. right. exact Iy.
Qed.
Lemma choices_inv : forall A cs ch, In ch (choices A cs) ->
  map fst ch = cs /\ forall x o, In (x, o) ch -> In o (cell_orders A x).
Proof.
  intros A. induction cs as [|x cs IH]; intros ch H; cbn [choices] in H.
  - destruct H as [<-|[]]. split; [reflexivity|intros x o []].
  - apply in_flat_map in H. destruct H as (o & Io & H). apply in_map_iff in H. destruct H as (r & <- & Ir).
    destruct (IH r Ir) as [K V]. cbn [map fst]. rewrite K. split; [reflexivity|].
    intros y o' [E|I]; [injection E as <- <-; exact Io|exact (V y o' I)].
Qed.
Lemma wofun_in : forall ch x, In x (map fst ch) -> In (x, wofun ch x) ch.
Proof.
  intros ch x I. unfold wofun, lk. destruct (find (fun p => Nat.eqb (fst p) x) ch) as [[y o]|] eqn:F.
  - apply find_some in F. destruct F as [J E]. cbn [fst] in E. apply Nat.eqb_eq in E. subst y. exact J.
  - exfalso. apply in_map_iff in I. destruct I as ([y o] & E & J). pose proof (find_none _ _ F _ J) as Q.
    cbn [fst] in *. subst y. rewrite Nat.eqb_refl in Q. discriminate.
Qed.
Lemma wofun_out : forall ch x, ~ In x (map fst ch) -> wofun ch x = [].
Proof.
  intros ch x N. unfold wofun, lk. destruct (find (fun p => Nat.eqb (fst p) x) ch) as [[y o]|] eqn:F; [|reflexivity].
  apply find_some in F. destruct F as [J E]. cbn [fst] in E. apply Nat.eqb_eq in E. subst y.
  destruct N. apply in_map_iff. exists (x, o). auto.
Qed.
Lemma comedges_ext : forall cs A wo wo', (forall x, In x cs -> wo x = wo' x) -> comedges cs A wo = comedges cs A wo'.
Proof.
  intros cs A wo wo' E. unfold comedges. f_equal. induction cs as [|x cs IH]; [reflexivity|]. cbn [flat_map].
  rewrite (E x) by (left; reflexivity). f_equal. apply IH. intros y Iy. apply E. right. exact Iy.
Qed.

Section Orders.
Variables (p : prog) (N : nat) (t : trace).
Hypothesis W : awf (tcells (accs p N t)) (accs p N t).

Theorem orders_sound : forall ch, In ch (orders p N t) ->
  ordered (tcells (accs p N t)) (accs p N t) (wofun ch).
Proof.
  intros ch H. unfold orders in H. apply filter_In in H. destruct H as [H Ac].
  destruct (choices_inv _ _ _ H) as [K V]. set (A := accs p N t) in *. set (cs := tcells A) in *.
  assert (C : forall x, In x cs -> In (wofun ch x) (cell_orders A x)).
  { intros x Ix. apply (V x). apply wofun_in. rewrite K. exact Ix. }
  split; [intros x Nx; apply wofun_out; rewrite K; exact Nx|].
  split; [intros x Ix; exact (proj1 (proj1 (cell_orders_iff A x _ (wf_w _ _ W x)) (C x Ix)))|].
  split; [intros x Ix; exact (proj1 (proj2 (proj1 (cell_orders_iff A x _ (wf_w _ _ W x)) (C x Ix))))|].
  split; [intros x Ix; exact (proj2 (proj2 (proj1 (cell_orders_iff A x _ (wf_w _ _ W x)) (C x Ix))))|].
  apply acyclicb_spec. exact Ac.
Qed.
Theorem orders_complete : forall wo, ordered (tcells (accs p N t)) (accs p N t) wo ->
  exists ch, In ch (orders p N t) /\ forall x, wofun ch x = wo x.
Proof.
  intros wo (Out & Pm & At & Ac & Com). set (A := accs p N t) in *. set (cs := tcells A) in *.
  set (ch := map (fun x => (x, wo x)) cs).
  assert (K : map fst ch = cs).
  { unfold ch. rewrite map_map. cbn [fst]. apply map_id. }
  assert (E : forall x, wofun ch x = wo x).
  { intros x. destruct (in_dec Nat.eq_dec x cs) as [I|I].
    - assert (J : In (x, wofun ch x) ch) by (apply wofun_in; rewrite K; exact I).
      unfold ch in J at 2. apply in_map_iff in J. destruct J as (y & Q & _). injection Q as -> <-. reflexivity.
    - rewrite wofun_out by (rewrite K; exact I). symmetry. apply Out, I. }
  exists ch. split; [|exact E]. unfold orders. fold A cs. apply filter_In. split.
  - apply choices_wo. intros x Ix. apply cell_orders_iff; [exact (wf_w _ _ W x)|]. auto.
  - apply acyclicb_spec. rewrite (comedges_ext cs A (wofun ch) wo) by (intros; apply E). exact Com.
Qed.
End Orders.

(* an execution with given cell orders, the orders judged by computation *)
Lemma admitted_by : forall p N t wo, run p N t -> finishedb p N t = true ->
  (forall x, ~ In x (tcells (accs p N t)) -> wo x = []) ->
  forallb (fun x => existsb (lst_eqb (wo x)) (cell_orders (accs p N t) x)) (tcells (accs p N t))
  && acyclicb (comedges (tcells (accs p N t)) (accs p N t) wo) = true -> admissible p N t wo.
Proof.
  intros p N t wo R F Out H. apply andb_true_iff in H. destruct H as [H Com]. rewrite forallb_forall in H.
  assert (W := accs_awf p N t R F).
  assert (C : forall x, In x (tcells (accs p N t)) -> In (wo x) (cell_orders (accs p N t) x)).
  { intros x Ix. specialize (H x Ix). apply existsb_exists in H. destruct H as (o & Io & E).
    apply lst_eqb_eq in E. rewrite E. exact Io. }
  split; [exact R|]. split; [exact F|]. split; [exact Out|].
  split; [intros x Ix; exact (proj1 (proj1 (cell_orders_iff _ x _ (wf_w _ _ W x)) (C x Ix)))|].
  split; [intros x Ix; exact (proj1 (proj2 (proj1 (cell_orders_iff _ x _ (wf_w _ _ W x)) (C x Ix))))|].
  split; [intros x Ix; exact (proj2 (proj2 (proj1 (cell_orders_iff _ x _ (wf_w _ _ W x)) (C x Ix))))|].
  apply acyclicb_spec. exact Com.
Qed.

(* ---------- valuations ---------- *)
Section Checks.
Variables (p : prog) (N : nat) (V : list valu).
(* V stands for every valuation: no walk of N slots tells them apart *)
Definition stands_for : Prop := forall c t nu, exists nu', In nu' V /\
  forall cnt rel n, n <= N -> wrun p c t cnt rel false nu' n = wrun p c t cnt rel false nu n.
Hypothesis Rep : stands_for.

Lemma perform_rep : forall c t nu, exists nu', In nu' V /\
  forall cnt rel, perform p c t cnt rel false nu' N = perform p c t cnt rel false nu N.
Proof.
  intros c t nu. destruct (Rep c t nu) as (nu' & I & E). exists nu'. split; [exact I|].
  intros cnt rel. unfold perform. rewrite E by lia. reflexivity.
Qed.

Lemma same_syms_via : forall a b b' R, same_syms a b R = true -> same_syms a b' R = true -> same_syms b b' R = true.
Proof.
  intros a b b' R H1 H2. unfold same_syms in *. rewrite forallb_forall in *. intros kb I.
  specialize (H1 kb I). specialize (H2 kb I).
  destruct (relies_at (fst kb) (snd kb) a) as [u|]; [|discriminate].
  destruct (relies_at (fst kb) (snd kb) b) as [v|]; [|discriminate].
  destruct (relies_at (fst kb) (snd kb) b') as [w|]; [|discriminate].
  apply lst_eqb_eq in H1. apply lst_eqb_eq in H2. apply lst_eqb_eq. congruence.
Qed.

Theorem earlyb_spec : forall t x, earlyb p V t x N = true <-> early p t x N.
Proof.
  intros t x. unfold earlyb, early. rewrite andb_true_iff.
  destruct (Rep (pctx x) t nuact) as (z & Iz & _).
  destruct V as [|nu0 V'] eqn:EV; [destruct Iz|]. rewrite <- EV in *. rewrite forallb_forall.
  assert (I0 : In nu0 V) by (rewrite EV; left; reflexivity).
  split.
  - intros [Es H].
    assert (G : forall nu, may_rely_at (before_x p t x N nu) (prel x) = true /\
                  same_syms (before_x p t x N nu0) (before_x p t x N nu) (prel x) = true /\
                  cond4 (psig x) [] (with_x p t x N nu) = true /\
                  consistent (crel t (pctx x) ++ prel x) (with_x p t x N nu) = true).
    { intros nu. destruct (perform_rep (pctx x) t nu) as (nu' & I & E). specialize (H nu' I).
      repeat (apply andb_true_iff in H; destruct H as [H ?]). unfold before_x, with_x in *. rewrite !E in *. auto. }
    split; [exact Es|]. split; [intros nu; apply G|]. split.
    + intros nu nu'. apply (same_syms_via (before_x p t x N nu0)); apply G.
    + split; intros nu; apply G.
  - intros (Es & M & S & C & K). split; [exact Es|]. intros nu _.
    rewrite (M nu), (S nu0 nu), (C nu), (K nu). reflexivity.
Qed.

Theorem part_okb_spec : forall t x, part_okb p V N t x = true <-> part_ok p N t x.
Proof.
  intros t x. unfold part_okb, part_ok. rewrite !andb_true_iff, Nat.ltb_lt.
  destruct (inorder p t x N).
  - split; [intros [[A B] C]|intros (A & B & [[_ C]|[C _]])]; try discriminate C; auto.
  - rewrite earlyb_spec. split; [intros [[A B] C]; auto|intros (A & B & [[C _]|[_ C]])]; try discriminate C; auto.
Qed.

Lemma ins_nocode : forall c k r, length p <= c -> Programmes.ins p c k r = Programmes.INop.
Proof. intros c k r L. unfold Programmes.ins, Programmes.code. rewrite nth_overflow by exact L. destruct k; reflexivity. Qed.
Lemma walk_nocode : forall c t cnt rel act nu n, length p <= c -> perform p c t cnt rel act nu n = [].
Proof.
  intros c t cnt rel act nu n L. unfold perform, wrun.
  assert (G : forall s w, fold_left (vstep p c t cnt rel act nu) s w = w).
  { induction s as [|k s IH]; intros [[r u] o]; [reflexivity|]. cbn [fold_left].
    unfold vstep at 2. rewrite (ins_nocode c k r L). cbn. apply IH. }
  rewrite G. reflexivity.
Qed.
Theorem satisfiableb_spec : forall t, satisfiableb p V N t = true <-> satisfiable p t N.
Proof.
  intros t. unfold satisfiableb, satisfiable. rewrite forallb_forall. split.
  - intros H c nu. destruct (lt_dec c (length p)) as [L|L].
    + specialize (H c ltac:(apply in_seq; lia)). rewrite forallb_forall in H.
      destruct (perform_rep c t nu) as (nu' & I & E). rewrite <- E. exact (H nu' I).
    + rewrite walk_nocode by lia. reflexivity.
  - intros H c _. apply forallb_forall. intros nu _. apply H.
Qed.

Lemma runb_app : forall t x,
  runb p V N (t ++ [x]) = runb p V N t && (part_okb p V N t x && satisfiableb p V N (t ++ [x])).
Proof.
  intros t x. unfold runb. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, forallb_app.
  cbn [forallb plus]. rewrite andb_true_r. f_equal.
  - assert (G : forall f g (s : list nat), (forall i, In i s -> f i = g i) -> forallb f s = forallb g s).
    { intros f g. induction s as [|a s IH]; intros E; [reflexivity|]. cbn. rewrite E by (left; reflexivity).
      rewrite IH by (intros; apply E; right; assumption). reflexivity. }
    apply G. intros i I. apply in_seq in I. cbv beta. rewrite nth_error_app1 by lia.
    rewrite !firstn_app. replace (i - length t) with 0 by lia. replace (S i - length t) with 0 by lia.
    cbn [firstn]. rewrite !app_nil_r. reflexivity.
  - rewrite (firstn_all2 (n := S (length t)) (t ++ [x])) by (rewrite length_app; cbn; lia).
    rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r.
    rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.
Theorem runb_spec : forall t, runb p V N t = true <-> run p N t.
Proof.
  intros t. induction t as [|x t IH] using rev_ind.
  - split; [constructor|reflexivity].
  - rewrite runb_app, !andb_true_iff, IH, part_okb_spec, satisfiableb_spec. split.
    + intros (A & B & C). constructor; assumption.
    + intros H. inversion H as [E|t0 x0 A B C E]; [destruct t; discriminate E|].
      apply app_inj_tail in E. destruct E as [-> ->]. auto.
Qed.

(* the whole of admissibility *)
Lemma checks_sound : forall t ch, runb p V N t = true -> finishedb p N t = true -> In ch (orders p N t) ->
  admissible p N t (wofun ch).
Proof.
  intros t ch R F I. apply runb_spec in R. split; [exact R|]. split; [exact F|].
  apply orders_sound; [exact (accs_awf p N t R F)|exact I].
Qed.
Lemma checks_complete : forall t wo, admissible p N t wo ->
  runb p V N t = true /\ finishedb p N t = true /\
  exists ch, In ch (orders p N t) /\ forall x, wofun ch x = wo x.
Proof.
  intros t wo (R & F & O). split; [apply runb_spec; exact R|]. split; [exact F|].
  apply orders_complete; [exact (accs_awf p N t R F)|exact O].
Qed.
(* ---------- walks ---------- *)
(* a programme whose courses all end within N: nothing is walked beyond N *)
Lemma walk_whole : bounded p N -> forall c t cnt rel act nu m, N <= m ->
  wrun p c t cnt rel act nu m = wrun p c t cnt rel act nu N.
Proof.
  intros Bd c t cnt rel act nu m Lm. induction Lm as [|m Lm IH]; [reflexivity|]. rewrite <- IH. unfold wrun.
  rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. destruct (fold_left _ (seq 0 m) _) as [[r u] o].
  unfold vstep. rewrite (Bd c m r Lm). reflexivity.
Qed.
Lemma consistent_whole : bounded p N -> forall R c t cnt rel nu n,
  consistent R (perform p c t cnt rel false nu N) = true -> consistent R (perform p c t cnt rel false nu n) = true.
Proof.
  intros Bd R c t cnt rel nu n H. destruct (le_lt_dec n N) as [L|L].
  - destruct (walk_longer p c t cnt rel nu n N L) as (l & E). rewrite E in H. unfold Model.consistent in *.
    rewrite forallb_app in H. apply andb_true_iff in H. exact (proj1 H).
  - unfold perform. rewrite (walk_whole Bd) by lia. exact H.
Qed.

Lemma run_satisfiable_prefix : forall t, run p N t -> forall m, satisfiable p (firstn m t) N.
Proof.
  intros t R. induction R as [|t x R IH Ok Sa]; intros m.
  - rewrite firstn_nil. intros c nu. apply AccessFacts.nothing.
  - destruct (le_lt_dec m (length t)) as [L|L].
    + rewrite firstn_app. replace (m - length t) with 0 by lia. rewrite firstn_O, app_nil_r. apply IH.
    + rewrite firstn_all2 by (rewrite length_app; cbn [length]; lia). exact Sa.
Qed.

Lemma open_rep : forall c t nu, exists nu', In nu' V /\
  forall x, pctx x = c -> open_walk p N t x nu' = open_walk p N t x nu /\ before_y p N t x nu' = before_y p N t x nu /\
            before_x p t x N nu' = before_x p t x N nu.
Proof.
  intros c t nu. destruct (perform_rep c t nu) as (nu' & I & E). exists nu'. split; [exact I|].
  intros x <-. unfold open_walk, before_y, before_x. rewrite !E. auto.
Qed.
Lemma relied_rep : forall t x nu, exists nu', In nu' V /\ relied_failing p N t x nu' = relied_failing p N t x nu.
Proof.
  intros t x nu. destruct (open_rep (pctx x) t nu) as (nu' & I & E). exists nu'. split; [exact I|].
  unfold relied_failing. destruct (E x eq_refl) as (A & _). rewrite A. reflexivity.
Qed.
End Checks.

(* ---------- such a list exists ---------- *)
Section Finite.
Variables (p : prog) (N M : nat) (F : list val).
Hypothesis Width : forall c k r, length (icells (Programmes.ins p c k r)) <= M.
Hypothesis Fin : forall v, exists w, In w F /\ forall n, n <= M -> fill n w = fill n v.

Definition all_valuations : list valu := valuations (seq 0 N) (fun _ => F) (seq 0 N).

Lemma assigns_pick : forall {A} (d : A) (dom : nat -> list A) (Q : nat -> A -> Prop) ks, NoDup ks ->
  (forall k, In k ks -> exists a, In a (dom k) /\ Q k a) ->
  exists f, In f (assigns dom ks) /\ forall k, In k ks -> Q k (lk d f k).
Proof.
  intros A d dom Q ks ND. induction ND as [|k ks Nk ND IH]; intros H.
  - exists []. split; [left; reflexivity|intros k []].
  - destruct (H k (or_introl eq_refl)) as (a & Ia & Qa). destruct IH as (f & If & Qf); [intros j Ij; apply H; right; exact Ij|].
    exists ((k, a) :: f). split.
    + cbn [assigns]. apply in_flat_map. exists a. split; [exact Ia|]. apply in_map. exact If.
    + intros j [<-|Ij]; unfold lk; cbn [find fst].
      * rewrite Nat.eqb_refl. exact Qa.
      * destruct (Nat.eqb_spec k j) as [->|]; [contradiction|]. exact (Qf j Ij).
Qed.

Theorem all_stand_for : stands_for p N all_valuations.
Proof.
  intros c t nu.
  destruct (assigns_pick 0 (fun _ => F) (fun k w => forall n, n <= M -> fill n w = fill n (vf nu k)) (seq 0 N)
              (seq_NoDup N 0) (fun k _ => Fin (vf nu k))) as (f & If & Qf).
  destruct (assigns_pick false (fun _ => [true; false]) (fun k b => b = vg nu k) (seq 0 N) (seq_NoDup N 0)) as (g & Ig & Qg).
  { intros k _. exists (vg nu k). split; [destruct (vg nu k); cbn; auto|reflexivity]. }
  exists (mkV (lk 0 f) (lk false g)). split.
  - unfold all_valuations, valuations. apply in_flat_map. exists f. split; [exact If|]. apply in_map_iff. eauto.
  - intros cnt rel n L. unfold wrun.
    assert (G : forall m, m <= N -> fold_left (vstep p c t cnt rel false (mkV (lk 0 f) (lk false g))) (seq 0 m) ((fun _ => 0), [], [])
                                  = fold_left (vstep p c t cnt rel false nu) (seq 0 m) ((fun _ => 0), [], [])).
    { induction m as [|m IH]; intros Lm; [reflexivity|]. rewrite seq_S, !fold_left_app. cbn [fold_left plus].
      rewrite IH by lia. set (w := fold_left (vstep p c t cnt rel false nu) (seq 0 m) _). destruct w as [[r u] o].
      unfold vstep. cbn [vf vg].
      assert (Im : In m (seq 0 N)) by (apply in_seq; lia).
      rewrite (Qg m Im).
      assert (E : fill (length (icells (Programmes.ins p c m r))) (lk 0 f m) = fill (length (icells (Programmes.ins p c m r))) (vf nu m))
        by (apply (Qf m Im), Width).
      cbv zeta. rewrite E. reflexivity. }
    exact (G n L).
Qed.
End Finite.
End WithInit.

(* ---------- the executions of the text ---------- *)
Section Same.
Context {Ini : Init}.
Variables (p : prog) (S0 : Programmes.val -> Prop).
Hypothesis Sym : symbols p S0.

Lemma scan_mono : forall (Q1 Q2 : list ev -> ev -> bool), (forall g e, Q1 g e = true -> Q2 g e = true) ->
  forall l b, scan Q1 b l = true -> scan Q2 b l = true.
Proof.
  intros Q1 Q2 H l. induction l as [|a l IH]; intros b A; [discriminate|]. cbn [scan] in *.
  apply orb_true_iff in A. apply orb_true_iff. destruct A as [A|A]; [left; apply H; exact A|right; apply IH; exact A].
Qed.
Lemma scan_in : forall Q e l b, In e l -> (forall g, Q g e = true) -> scan Q b l = true.
Proof.
  intros Q e l. induction l as [|a l IH]; intros b I H; [destruct I|]. cbn [scan]. apply orb_true_iff.
  destruct I as [->|I]; [left; apply H|right; apply IH; assumption].
Qed.
Lemma runs_split : forall t c cnt rel a j b, runs p S0 t c cnt rel (a ++ j :: b) ->
  runs p S0 t c cnt rel b /\ goes p S0 t c cnt rel b j.
Proof.
  intros t c cnt rel a. induction a as [|y a IH]; intros j b R; inversion R as [|g x R' G E]; subst.
  - split; assumption.
  - apply IH. exact R'.
Qed.

(* where the tests pass, on walks that are whole, the execution is one of the text *)
Theorem text_checks_sound : forall N V, stands_for p N V -> bounded p N ->
  forall t ch, runb p V N t = true -> finishedb p N t = true -> walk_conditionsb p V N t = true ->
  In ch (orders p N t) -> admissible_text p S0 t (wofun ch).
Proof.
  intros N V Rep Bd t ch Rn Fn C Ich.
  destruct (checks_sound p N V Rep t ch Rn Fn Ich) as (R & Fin & Ord).
  exists N. split; [intros c k; apply Bd|]. split; [exact Fin|].
  split; [exact Ord|]. split; [exact Sym|]. split.
  2:{ intros m c. apply (proj2 (consistent_runs p S0 (firstn m t) c _ _ Sym _)). intros nu n.
      apply (consistent_whole p N Bd). apply run_satisfiable_prefix, R. }
  intros n x Hx. pose proof (run_part p N t n x R Hx) as (Cx & Sh & D). split; [exact Cx|]. split; [exact Sh|].
  destruct D as [D|[Ni (Es & Mr & Ss & C4 & _)]]; [left; exact D|right]. split; [exact Ni|].
  set (t0 := firstn n t) in *. set (c := pctx x).
  assert (Tests : exact_partb p V N t0 x && back_operandsb p V N t t0 x = true).
  { unfold walk_conditionsb in C. rewrite forallb_forall in C.
    assert (L : n < length t) by (apply nth_error_Some; congruence).
    specialize (C n ltac:(apply in_seq; lia)). rewrite Hx in C. fold t0 in C. rewrite Ni in C. exact C. }
  unfold exact_partb in Tests. rewrite !andb_true_iff in Tests. destruct Tests as [[[[TOp TUf] TLd] TCf] TBk].
  (* what each test says of every valuation *)
  assert (Op : forall nu, cond4 (psig x) [] (open_walk p N t0 x nu) = true /\
            forall n, consistent (crel t0 c ++ prel x)
              (perform p c t0 (cnt1 t0 x) (rel1 t0 x) false nu n) = true).
  { intros nu. unfold open_okb in TOp. rewrite forallb_forall in TOp.
    destruct (open_rep p N V Rep c t0 nu) as (nu' & I9 & E). destruct (E x eq_refl) as (A & _).
    specialize (TOp nu' I9). cbv zeta in TOp. rewrite A in TOp. apply andb_true_iff in TOp. destruct TOp as [H1 H2].
    split; [exact H1|]. intros m. apply (consistent_whole p N Bd). exact H2. }
  assert (Bk : match pkd x with
               | KCs _ _ l false =>
                   forall nu e a, find (lacks (psig x)) (open_walk p N t0 x nu) = Some e ->
                     In a (actual p t c N) -> elp a = Some l -> eexp e = eexp a /\ evs e = evs a
               | _ => True
               end).
  { unfold back_operandsb in TBk. destruct (pkd x) as [| | |xs vs l [|]|] eqn:Ky; try exact Logic.I.
    intros nu e a Fd Ia El. rewrite forallb_forall in TBk.
    destruct (open_rep p N V Rep c t0 nu) as (nu' & I9 & E). destruct (E x eq_refl) as (A & _).
    specialize (TBk nu' I9). rewrite A, Fd, forallb_forall in TBk. specialize (TBk a Ia). rewrite El, Nat.eqb_refl in TBk.
    cbn [negb orb] in TBk. apply andb_true_iff in TBk. destruct TBk as [H1 H2]. split; apply lst_eqb_eq; assumption. }
  assert (Uf : match pkd x with
               | KCl _ _ => forall nu nu', relied_failing p N t0 x nu = relied_failing p N t0 x nu'
               | _ => True end).
  { unfold uniform_failb in TUf. destruct (pkd x); try exact Logic.I.
    destruct (relied_rep p N V Rep t0 x nuact) as (z & Iz & _).
    destruct V as [|nu0 V'] eqn:EV; [destruct Iz|]. rewrite <- EV in *. rewrite forallb_forall in TUf.
    assert (G : forall m, relied_failing p N t0 x m = relied_failing p N t0 x nu0).
    { intros m. destruct (relied_rep p N V Rep t0 x m) as (m' & I9 & E). rewrite <- E. symmetry. apply eqb_prop, TUf, I9. }
    intros nu nu'. rewrite (G nu), (G nu'). reflexivity. }
  assert (Ld : forall k, In k (pcnt x) -> exists nu j, In j (before_y p N t0 x nu) /\ eslot j = k /\
                 is_load (ei j) = true /\
                 (elp j = None \/ exists e, In e (before_y p N t0 x nu) /\ eslot e < eslot j /\ happened e = false)).
  { intros k Ik. unfold assumableb in TLd. rewrite forallb_forall in TLd. specialize (TLd k Ik).
    apply existsb_exists in TLd. destruct TLd as (nu & _ & H). cbv zeta in H. apply existsb_exists in H.
    destruct H as (j & Ij & H). apply andb_true_iff in H. destruct H as [H Y]. apply andb_true_iff in H.
    destruct H as [E L]. exists nu, j. split; [exact Ij|]. split; [apply Nat.eqb_eq, E|]. split; [exact L|].
    unfold yetb in Y. apply orb_true_iff in Y. destruct Y as [Y|Y].
    - left. destruct (elp j); [discriminate|reflexivity].
    - right. apply existsb_exists in Y. destruct Y as (e & Ie & Y). apply andb_true_iff in Y. destruct Y as [A B].
      exists e. split; [exact Ie|]. split; [apply Nat.ltb_lt, A|apply negb_true_iff, B]. }
  assert (Cf : forall k b nu n e, In (k, b) (prel x) -> In e (before_x p t0 x n nu) -> keyed k e = true ->
                 In (eslot e) (cnt1 t0 x) -> elp e = None /\ esp e = None).
  { intros k b nu m e Ik Ie Ke Cn. unfold counted_freeb in TCf. rewrite forallb_forall in TCf.
    destruct (open_rep p N V Rep c t0 nu) as (nu' & I9 & E). destruct (E x eq_refl) as (_ & _ & B).
    (* an evaluation of a walk of any length is one of the walk of length N *)
    assert (IeN : In e (before_x p t0 x N nu)).
    { unfold before_x in *. destruct (le_lt_dec m N) as [L|L].
      - destruct (walk_longer p (pctx x) t0 (cnt1 t0 x) (rel0 t0 x) nu m N L) as (l & E9).
        unfold cnt1, rel0 in E9. rewrite E9. apply in_or_app. left. exact Ie.
      - unfold perform in *. rewrite (walk_whole p N Bd) in Ie by lia. exact Ie. }
    specialize (TCf nu' I9). rewrite forallb_forall in TCf. specialize (TCf (k, b) Ik). rewrite forallb_forall, B in TCf.
    specialize (TCf e IeN). cbn [fst] in TCf. rewrite Ke in TCf. apply orb_true_iff in TCf. destruct TCf as [H|H].
    - apply negb_true_iff in H. cbn [andb] in H. apply memn_iff in Cn. unfold cnt1 in Cn. congruence.
    - apply andb_true_iff in H. destruct H as [A B9]. destruct (elp e), (esp e); try discriminate. auto. }
  (* the certainty, with whatever also holds of the first lacking evaluation of every open walk *)
  assert (Sure : forall G : ev -> bool,
            (forall nu e, find (lacks (psig x)) (perform p c t0 (cnt1 t0 x) (rel1 t0 x) false nu N) = Some e -> G e = true) ->
            cert p S0 t0 c (cnt1 t0 x) (rel1 t0 x) (fun g e => ready p N t x g e && G e) []).
  { intros G HG. apply (bound_cert p S0 t0 c _ _ Sym _ N). intros nu. unfold found.
    destruct (Op nu) as [A _]. apply cond4_ready; [intros z []|exact A|].
    intros e Fd. rewrite (HG nu e Fd), andb_true_r. unfold operands.
    destruct (pkd x) as [| | |xs vs l [|]|] eqn:Ky; try reflexivity.
    apply forallb_forall. intros a Ia. destruct (elp a) as [l'|] eqn:El; [|reflexivity].
    destruct (Nat.eqb_spec l' l) as [->|]; [|reflexivity]. destruct (Bk nu e a Fd Ia El) as [A1 A2].
    cbn [negb orb]. rewrite A1, A2. apply andb_true_iff. split; apply lst_eqb_eq; reflexivity. }
  assert (ty0 : cert p S0 t0 c (cnt1 t0 x) (rel1 t0 x) (ready p N t x) []).
  { apply (cert_mono p S0 _ _ _ _ (fun g e => ready p N t x g e && true)); [|exact (Sure (fun _ => true) (fun _ _ _ => eq_refl))].
    intros g e H. rewrite andb_true_r in H. exact H. }
  constructor.
  - exact Es.
  - destruct (pkd x) as [| | |xs vs l ok|] eqn:K; try exact Logic.I.
    pose proof (C4 nuact) as A. apply cond4_in in A. destruct A as (e & I & L). unfold with_x, perform in I.
    apply in_rev in I. apply lacks_kcv_of in L. cbn [fst psig] in L. rewrite K in L. unfold lacks_kcv in L. destruct (ei e) eqn:Ei; try discriminate L.
    rewrite !andb_true_iff in L. destruct L as [[[[[L1 L2] _] _] _] _].
    destruct (elp e) as [l'|] eqn:El; [|discriminate]. apply Nat.eqb_eq in L1. subst l'.
    pose proof (walk_esp p c t0 _ _ false nuact N e l I ltac:(rewrite Ei; reflexivity) El) as W0.
    destruct (storeof l 0 t0) as [[s o]|]; [|reflexivity]. rewrite W0 in L2. discriminate.
  - exact ty0.
  - destruct (pkd x) as [| |xs wl| |] eqn:K; try exact Logic.I.
    assert (Rf : forall nu, relied_failing p N t0 x nu =
              match find (lacks (psig x)) (perform p c t0 (cnt1 t0 x) (rel1 t0 x) false nu N) with
              | Some e => failing (rel1 t0 x) e | None => false end) by reflexivity.
    
    destruct (relied_failing p N t0 x nuact) eqn:B; [left|right]; apply Sure; intros nu e Fd;
      pose proof (Uf nu nuact) as U; rewrite B, Rf, ?K, Fd in U; [exact U|rewrite U; reflexivity].
  - intros k Ik. destruct (Ld k Ik) as (nu & j & Ij & Ek & Lj & Y). unfold before_y in Ij, Y. fold c in Ij, Y.
    change (ccnt t0 c) with (cnt0 t0 x) in Ij, Y. change (crel t0 c) with (rel0 t0 x) in Ij, Y.
    destruct (walk_runs p S0 t0 c (cnt0 t0 x) (rel0 t0 x) Sym nu N) as (g & Rg & (Eg & _) & _).
    
    assert (Ij' : In j g) by (rewrite Eg; unfold perform in Ij; apply in_rev in Ij; exact Ij).
    destruct (in_split _ _ Ij') as (a & b & Sp). rewrite Sp in Rg.
    destruct (runs_split _ _ _ _ _ _ _ Rg) as (_ & Gj). exists b, j. split; [|split; [exact Gj|]].
    { destruct (runs_split _ _ _ _ _ _ _ Rg) as (Rb & _). exact Rb. }
    split; [exact Ek|]. split; [exact Lj|]. destruct Y as [Y|(e & Ie & Le & H)]; [left; exact Y|right].
    exists e. split.
    + unfold perform in Ie. apply in_rev in Ie.
      change (In e (snd (walk_to p t0 c (cnt0 t0 x) (rel0 t0 x) nu N))) in Ie. rewrite <- Eg, Sp in Ie. apply in_app_iff in Ie.
      destruct (walk_sorted p t0 c (cnt0 t0 x) (rel0 t0 x) nu N a j b (eq_trans (eq_sym Eg) Sp)) as [Hi _].
      destruct Ie as [Ie|[<-|Ie]]; [specialize (Hi e Ie); lia|lia|exact Ie].
    + exact H.
  - intros key b Ik.
    assert (May : forall nu, exists e, In e (before_x p t0 x N nu) /\ keyed key e = true /\
                    relies_at key b (before_x p t0 x N nu) = Some (esym e) /\ (negb b || fits_exp (eexp e) (esym e)) = true).
    { intros nu. specialize (Mr nu). unfold may_rely_at in Mr. rewrite forallb_forall in Mr. specialize (Mr _ Ik).
      cbn [fst snd] in Mr. unfold relies_at in *. destruct (find (keyed key) _) as [e|] eqn:Fd; [|discriminate].
      destruct (negb b || fits_exp (eexp e) (esym e)) eqn:Pm; [|discriminate]. apply find_some in Fd.
      destruct Fd as [Ie Ke]. exists e. auto. }
    destruct (May nuact) as (e0 & _ & _ & R0 & _). exists (esym e0).
    apply (bound_cert p S0 t0 c _ _ Sym _ N). intros nu. unfold found.
    destruct (May nu) as (e & Ie & Ke & Re & Pm).
    assert (Su : esym e = esym e0).
    { specialize (Ss nu nuact). unfold same_syms in Ss. rewrite forallb_forall in Ss. specialize (Ss _ Ik).
      cbn [fst snd] in Ss. rewrite Re, R0 in Ss. apply lst_eqb_eq. exact Ss. }
    apply (scan_in _ e); [exact Ie|]. intros g.
    unfold joint. rewrite Ke, <- Su, Pm. cbn [andb].
    replace (lst_eqb (esym e) (esym e)) with true by (symmetry; apply lst_eqb_eq; reflexivity). cbn [andb].
    destruct (memn (eslot e) (cnt1 t0 x)) eqn:Mm; [|reflexivity].
    apply memn_iff in Mm. destruct (Cf key b nu N e Ik Ie Ke Mm) as [A B]. rewrite A, B. reflexivity.
  - apply (consistent_runs p S0 t0 c _ _ Sym). intros nu n0. destruct (Op nu) as [_ A]. apply A.
Qed.

(* ---------- and back, with finitely many symbols ---------- *)
Section Listed.
Variable symbols_list : list Programmes.val.
Hypothesis Listed : forall v, S0 v -> In v symbols_list.

(* the tests on an early part pass at every length from some length on *)
Lemma conditions_walk : forall E whole t x, early_items p S0 E whole t x -> linked t ->
  exists B, forall M, B <= M -> forall V, stands_for p M V ->
    exact_partb p V M t x = true /\
    (actual p whole (pctx x) M = actual p whole (pctx x) E -> back_operandsb p V M whole t x = true).
Proof.
  intros E whole t x En Lk. set (c := pctx x).
  assert (Cf : forall k b nu n e, In (k, b) (prel x) -> In e (before_x p t x n nu) -> keyed k e = true ->
                 In (eslot e) (cnt1 t x) -> elp e = None /\ esp e = None).
  { intros k b nu n e Ik Ie Ke Cn. destruct (en_outcome _ _ _ _ _ _ En k b Ik) as (u & Cu).
    destruct (cert_bound p S0 t c _ _ Sym _ symbols_list Listed Cu) as (B & H).
    specialize (H nu (Nat.max n B) ltac:(lia)). unfold found in H.
    destruct (scan_split _ _ _ H) as (l1 & a & l2 & El & Q & _). unfold joint in Q. rewrite !andb_true_iff in Q.
    destruct Q as [[[Ky _] _] Fr].
    assert (Ia : In a (perform p c t (cnt1 t x) (rel0 t x) false nu (Nat.max n B)))
      by (unfold cnt1, rel0 in *; fold c in El |- *; rewrite El; apply in_or_app; right; left; reflexivity).
    assert (Ie' : In e (perform p c t (cnt1 t x) (rel0 t x) false nu (Nat.max n B)))
      by (apply (in_W_longer p t c _ _ nu n); [lia|exact Ie]).
    assert (e = a) by exact (key_once p t c (cnt1 t x) (rel0 t x) Lk nu _ k e a Ie' Ia Ke Ky). subst e.
    assert (Mm : memn (eslot a) (cnt1 t x) = true) by (apply memn_iff; exact Cn). rewrite Mm in Fr. cbn [negb orb] in Fr.
    apply andb_true_iff in Fr. destruct Fr as [A A']. destruct (elp a), (esp a); try discriminate. auto. }
  assert (K : forall ks, incl ks (pcnt x) -> exists B, forall M, B <= M -> forall k, In k ks ->
              exists nu j, In j (before_y p M t x nu) /\ eslot j = k /\ is_load (ei j) = true /\
                 (elp j = None \/ exists e, In e (before_y p M t x nu) /\ eslot e < eslot j /\ happened e = false)).
  { induction ks as [|k ks IH]; intros Inc; [exists 0; intros M _ k []|].
    destruct IH as (Bk & Ak); [intros y I; apply Inc; right; exact I|].
    destruct (en_load _ _ _ _ _ _ En k (Inc _ (or_introl eq_refl))) as (g & j & Rg & Gj & Ek & Lj & Y).
    destruct (runs_walk p S0 t c _ _ Sym (j :: g) (runs_next _ _ _ _ _ _ _ _ Rg Gj)) as (nu & m & (Eg & _) & _).
    exists (Nat.max Bk m). intros M L y [<-|I]; [|apply Ak; [lia|exact I]].
    
    change (ccnt t (pctx x)) with (cnt0 t x) in *.
    destruct (walk_later p t c (cnt0 t x) (rel0 t x) nu m M ltac:(lia)) as (l & El & _ & _).
    assert (In_ : forall e, In e (j :: g) -> In e (before_y p M t x nu)).
    { intros e I. unfold before_y, perform. apply -> in_rev. fold c.
      change (ccnt t c) with (cnt0 t x). change (crel t c) with (rel0 t x).
      change (snd (wrun p c t (cnt0 t x) (rel0 t x) false nu M)) with (snd (walk_to p t c (cnt0 t x) (rel0 t x) nu M)).
      rewrite El. apply in_or_app. right. rewrite <- Eg. exact I. }
    exists nu, j. split; [apply In_; left; reflexivity|]. split; [exact Ek|]. split; [exact Lj|].
    destruct Y as [Y|(z & Iz & Yz)]; [left; exact Y|right]. exists z. split; [apply In_; right; exact Iz|].
    split.
    - exact (proj2 (walk_sorted p t c (cnt0 t x) (rel0 t x) nu m [] j g (eq_sym Eg)) z Iz).
    - exact Yz. }
  destruct (K (pcnt x) (incl_refl _)) as (B & A).
  destruct (cert_bound p S0 t c _ _ Sym _ symbols_list Listed (en_place _ _ _ _ _ _ En)) as (Bp & Hp).
  (* from the certainty: the first lacking evaluation of every walk *)
  assert (First : forall (G : ev -> bool) Bg,
            (forall nu n, Bg <= n -> found p t c (cnt1 t x) (rel1 t x) (fun g e => ready p E whole x g e && G e) nu n = true) ->
            forall nu n, Bg <= n -> Bp <= n ->
            exists a, find (lacks (psig x)) (perform p c t (cnt1 t x) (rel1 t x) false nu n) = Some a /\ G a = true).
  { intros G Bg H nu n Lg Lp. specialize (H nu n Lg). unfold found in H.
    destruct (scan_split _ _ _ H) as (l1 & a & l2 & El & Q & _). rewrite app_nil_r in Q. unfold ready, takes in Q. rewrite !andb_true_iff in Q.
    destruct Q as [[[[La Fr] _] _] Ga]. exists a. split; [|exact Ga]. rewrite El.
    assert (Fr' : forall z, In z l1 -> lacks (psig x) z = false).
    { intros z I. rewrite forallb_forall in Fr. apply negb_true_iff. apply Fr. apply -> in_rev. exact I. }
    clear - Fr' La. induction l1 as [|y l1 IH]; cbn [app find]; [rewrite La; reflexivity|].
    rewrite (Fr' y (or_introl eq_refl)). apply IH. intros z I. apply Fr'. right. exact I. }
  assert (Uni : exists Bu, forall M, Bu <= M -> match pkd x with
               | KCl _ _ => forall nu nu', relied_failing p M t x nu = relied_failing p M t x nu'
               | _ => True end).
  { pose proof (en_fail _ _ _ _ _ _ En) as F. destruct (pkd x) as [| |xs wl| |] eqn:Kx;
      try (exists 0; intros; exact Logic.I).
    assert (V : exists v Bv, forall nu n, Bv <= n ->
              found p t c (cnt1 t x) (rel1 t x)
                (fun g e => ready p E whole x g e && Bool.eqb (failing (rel1 t x) e) v) nu n = true).
    { destruct F as [F|F]; [exists true|exists false];
        destruct (cert_bound p S0 t c _ _ Sym _ symbols_list Listed F) as (Bv & Hv); exists Bv; intros nu n L;
        specialize (Hv nu n L); unfold found in *; revert Hv; apply scan_mono; intros g e Q;
        apply andb_true_iff in Q; destruct Q as [-> Q]; cbn [andb]; fold c;
        [rewrite Q; reflexivity|apply negb_true_iff in Q; rewrite Q; reflexivity]. }
    destruct V as (v & Bv & Hv). exists (Nat.max Bv Bp). intros M L nu nu'.
    assert (R : forall m, relied_failing p M t x m = v).
    { intros m. unfold relied_failing.
      destruct (First _ Bv Hv m M ltac:(lia) ltac:(lia)) as (a & Fd & Q).
      change (open_walk p M t x m) with (perform p c t (cnt1 t x) (rel1 t x) false m M). rewrite Fd.
      apply Bool.eqb_prop in Q. exact Q. }
    rewrite !R. reflexivity. }
  destruct Uni as (Bu & Hu).
  exists (Nat.max (Nat.max B Bp) Bu). intros M L V Rep. unfold exact_partb. rewrite !andb_true_iff.
  split; [split; [split; [split|]|]|].
  - apply forallb_forall. intros nu _. cbv zeta. apply andb_true_iff.
    assert (W : found p t c (cnt1 t x) (rel1 t x) (ready p E whole x) nu M = true) by (apply Hp; lia).
    split; [exact (proj1 (ready_cond4 p E whole t x nu M Lk W))|].
    exact (proj1 (consistent_runs p S0 t c (cnt1 t x) (rel1 t x) Sym (rel1 t x)) (en_holds _ _ _ _ _ _ En) nu M).
  - specialize (Hu M ltac:(lia)). unfold uniform_failb. destruct (pkd x); try reflexivity.
    destruct V as [|nu0 V']; [reflexivity|]. apply forallb_forall. intros nu _. rewrite (Hu nu0 nu). apply eqb_reflx.
  - unfold assumableb. apply forallb_forall. intros k Ik.
    destruct (A M ltac:(lia) k Ik) as (nu & j & Ij & Ek & Lj & Y).
    destruct (open_rep p M V Rep c t nu) as (nu' & I & R). destruct (R x eq_refl) as (_ & Bx & _).
    apply existsb_exists. exists nu'. split; [exact I|]. cbv zeta. rewrite Bx. apply existsb_exists.
    exists j. split; [exact Ij|]. rewrite Lj, (proj2 (Nat.eqb_eq _ _) Ek). cbn [andb]. unfold yetb. apply orb_true_iff.
    destruct Y as [Y|(e & Ie & Le & H)]; [left; rewrite Y; reflexivity|right]. apply existsb_exists.
    exists e. split; [exact Ie|]. apply andb_true_iff. split; [apply Nat.ltb_lt, Le|apply negb_true_iff, H].
  - unfold counted_freeb. apply forallb_forall. intros nu _. apply forallb_forall. intros [k b] Ik.
    apply forallb_forall. intros e Ie. cbn [fst].
    destruct (keyed k e) eqn:Ke; [|reflexivity]. destruct (memn (eslot e) (ccnt t (pctx x) ++ pcnt x)) eqn:Cn; [|reflexivity].
    apply memn_iff in Cn. destruct (Cf k b nu M e Ik Ie Ke Cn) as [A1 A2]. rewrite A1, A2. reflexivity.
  - intros Act. unfold back_operandsb. destruct (pkd x) as [| | |xs vs l [|]|] eqn:Ky; try reflexivity.
    apply forallb_forall. intros nu _.
    destruct (find (lacks (psig x)) (open_walk p M t x nu)) as [e|] eqn:Fd; [|reflexivity].
    assert (W : found p t c (cnt1 t x) (rel1 t x) (ready p E whole x) nu M = true) by (apply Hp; lia).
    destruct (ready_cond4 p E whole t x nu M Lk W) as (_ & a9 & _ & _ & Op & Fd9).
    assert (Fd' : find (lacks (psig x)) (open_walk p M t x nu) = Some a9) by exact Fd9.
    rewrite Fd in Fd'. injection Fd' as <-.
    unfold operands in Op. rewrite Ky in Op. rewrite forallb_forall in Op. change (pctx x) with c in Act |- *.
    apply forallb_forall. intros a Ia. rewrite Act in Ia. exact (Op a Ia).
Qed.

Theorem text_checks_complete : forall t wo, admissible_text p S0 t wo ->
  exists B, forall M, B <= M -> forall V, stands_for p M V ->
    runb p V M t = true /\ finishedb p M t = true /\ walk_conditionsb p V M t = true /\
    exists ch, In ch (orders p M t) /\ forall x, wofun ch x = wo x.
Proof.
  intros t wo (N & En & Fin & Ord & _ & Parts & Holds).
  destruct (walked_at p S0 symbols_list t wo N Sym Listed En Fin Ord Parts Holds) as (B0 & L0 & G).
  assert (Lk : forall n, linked (firstn n t)) by (destruct (G B0 (le_n _)) as (_ & _ & _ & Lk); exact Lk).
  destruct (one_bound (fun n M => forall x, nth_error t n = Some x -> inorder p (firstn n t) x N = false ->
              forall V, stands_for p M V ->
              exact_partb p V M (firstn n t) x = true /\
              (actual p t (pctx x) M = actual p t (pctx x) N -> back_operandsb p V M t (firstn n t) x = true)) (length t))
    as (B1 & HB).
  { intros n Ln. destruct (nth_error t n) as [x|] eqn:Hx.
    2:{ exists 0. intros M _ y Hy. discriminate. }
    destruct (Parts n x Hx) as (_ & _ & [[Io _]|[_ Er]]).
    - exists 0. intros M _ y Hy Ny. injection Hy as <-. congruence.
    - destruct (conditions_walk N t (firstn n t) x Er (Lk n)) as (B & H). exists B. intros M L y Hy _.
      injection Hy as <-. apply H. exact L. }
  exists (Nat.max B0 B1). intros M L V Rep. destruct (G M ltac:(lia)) as (Ad & Em & Io & _).
  destruct (checks_complete p M V Rep t wo Ad) as (R & F & O). split; [exact R|]. split; [exact F|]. split; [|exact O].
  unfold walk_conditionsb. apply forallb_forall. intros n _.
  destruct (nth_error t n) as [x|] eqn:Hx; [|reflexivity].
  destruct (inorder p (firstn n t) x M) eqn:Ni; [reflexivity|]. cbn [orb].
  assert (Ln : n < length t) by (apply nth_error_Some; congruence). rewrite (Io n x Hx) in Ni.
  destruct (HB M ltac:(lia) n Ln x Hx Ni V Rep) as (Ex & Bk). rewrite Ex. apply Bk. unfold actual, perform.
  rewrite (longer_actual p t N M ltac:(lia) (fun c k Lc => En c k Lc)). reflexivity.
Qed.

(* where every course ends within N, a test that fails at N refuses the execution *)
Theorem text_refused : forall N V t, bounded p N -> stands_for p N V -> walk_conditionsb p V N t = false ->
  forall wo, ~ admissible_text p S0 t wo.
Proof.
  intros N V t Bd Rep C wo A. destruct (text_checks_complete t wo A) as (B & H).
  set (M := Nat.max B N). assert (L : N <= M) by (unfold M; lia).
  assert (Same : forall c t9 cnt rel act nu, wrun p c t9 cnt rel act nu M = wrun p c t9 cnt rel act nu N)
    by (intros; apply walk_whole; assumption).
  assert (RepM : stands_for p M V).
  { intros c t9 nu. destruct (Rep c t9 nu) as (nu' & I & E). exists nu'. split; [exact I|].
    intros cnt rel n _. destruct (le_lt_dec n N) as [Ln|Ln]; [apply E; exact Ln|].
    rewrite (walk_whole p N Bd c t9 cnt rel false nu' n), (walk_whole p N Bd c t9 cnt rel false nu n) by lia.
    apply E. lia. }
  destruct (H M ltac:(unfold M; lia) V RepM) as (_ & _ & CM & _).
  assert (Q : walk_conditionsb p V M t = walk_conditionsb p V N t); [|congruence].
  assert (Fa : forall (A : Type) (f g : A -> bool) l, (forall a, f a = g a) -> forallb f l = forallb g l).
  { intros A9 f g l E. induction l as [|a l IH]; [reflexivity|]. cbn [forallb]. rewrite E, IH. reflexivity. }
  assert (Ex : forall (A : Type) (f g : A -> bool) l, (forall a, f a = g a) -> existsb f l = existsb g l).
  { intros A9 f g l E. induction l as [|a l IH]; [reflexivity|]. cbn [existsb]. rewrite E, IH. reflexivity. }
  assert (Pe : forall c t9 cnt rel nu, perform p c t9 cnt rel false nu M = perform p c t9 cnt rel false nu N)
    by (intros; unfold perform; rewrite Same; reflexivity).
  assert (Ac : forall t9 c, actual p t9 c M = actual p t9 c N)
    by (intros; unfold actual, perform; rewrite Same; reflexivity).
  apply Fa. intros n. destruct (nth_error t n) as [x|]; [|reflexivity].
  f_equal; [unfold inorder; rewrite Ac; reflexivity|]. f_equal.
  - unfold exact_partb. f_equal; [f_equal; [f_equal|]|].
    + apply Fa. intros nu. unfold open_walk. rewrite Pe. reflexivity.
    + unfold uniform_failb, relied_failing, open_walk. destruct (pkd x); try reflexivity. destruct V; [reflexivity|].
      apply Fa. intros nu. rewrite !Pe. reflexivity.
    + apply Fa. intros k. apply Ex. intros nu. unfold before_y. rewrite Pe. reflexivity.
    + apply Fa. intros nu. apply Fa. intros kb. unfold before_x. rewrite Pe. reflexivity.
  - unfold back_operandsb, open_walk. destruct (pkd x) as [| | |xs vs l [|]|]; try reflexivity.
    apply Fa. intros nu. rewrite Pe, Ac. reflexivity.
Qed.
End Listed.
End Same.
