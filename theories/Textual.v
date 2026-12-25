(* The theorems for the executions of the text, admissible_text.  With finitely many symbols (Γ,
   §1.2) each certainty is reached within some number of evaluations, so an execution of the text is
   one of Model.v at a long enough walk.  The premise that the symbols are listed (F) says that. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements AccessFacts Orders Values Persistence Unbounded WriteBack Courses Certain.
Import ListNotations.

Section Walk.
Context {Ini : Init}.
Variables (p : prog) (S0 : Programmes.val -> Prop) (t : trace) (c : nat) (cnt : list nat) (rel : list (rkey * bool)).
Hypothesis Sym : symbols p S0.
Notation walk := (walk_to p t c cnt rel).
Notation W := (perform p c t cnt rel false).

Lemma W_outs : forall nu n, W nu n = rev (snd (walk nu n)).
Proof. reflexivity. Qed.
Lemma W_longer : forall nu n m, n <= m -> exists l, W nu m = W nu n ++ l.
Proof. intros. apply walk_longer. assumption. Qed.
Lemma in_W_longer : forall nu n m e, n <= m -> In e (W nu n) -> In e (W nu m).
Proof. intros nu n m e L I. destruct (W_longer nu n m L) as (l & ->). apply in_or_app. left. exact I. Qed.

(* the evaluations of a walk stand in the order of their slots *)
Lemma walk_sorted : forall nu n a j b, snd (walk nu n) = a ++ j :: b ->
  (forall z, In z a -> eslot j < eslot z) /\ (forall z, In z b -> eslot z < eslot j).
Proof.
  intros nu n. induction n as [|n IH]; intros a j b E; [destruct a; discriminate|].
  destruct (walk_step p t c cnt rel nu n) as [El|(y & El & Sy)]; rewrite El in E; [exact (IH a j b E)|].
  destruct (walk_later p t c cnt rel nu n n (le_n _)) as (_ & _ & _ & Bl).
  destruct a as [|a0 a]; cbn [app] in E.
  - injection E as -> E. split; [intros z []|]. intros z I. rewrite <- E in I. specialize (Bl z I). lia.
  - injection E as <- E. destruct (IH a j b E) as [A B]. split; [|exact B].
    intros z [<-|I]; [|exact (A z I)].
    assert (Ij : In j (snd (walk nu n))) by (rewrite E; apply in_or_app; right; left; reflexivity).
    specialize (Bl j Ij). lia.
Qed.
(* two evaluations of a walk that hold one key are one *)
Lemma slot_once : forall nu n a b, In a (W nu n) -> In b (W nu n) -> eslot a = eslot b -> a = b.
Proof.
  intros nu n a b Ia Ib E. rewrite W_outs in Ia, Ib. apply in_rev in Ia. apply in_rev in Ib.
  destruct (in_split _ _ Ia) as (l1 & l2 & Sp). destruct (walk_sorted nu n l1 a l2 Sp) as [A B].
  rewrite Sp in Ib. apply in_app_iff in Ib. destruct Ib as [I|[<-|I]]; [specialize (A b I); lia|reflexivity|specialize (B b I); lia].
Qed.
Lemma key_once : linked t -> forall nu n k a b, In a (W nu n) -> In b (W nu n) ->
  keyed k a = true -> keyed k b = true -> a = b.
Proof.
  intros Lk nu n k a b Ia Ib Ka Kb. unfold keyed in Ka, Kb. apply andb_true_iff in Ka, Kb.
  destruct Ka as [_ Ka], Kb as [_ Kb]. destruct k as [l|j].
  - destruct (elp a) as [x|] eqn:Ea; [|discriminate]. destruct (elp b) as [y|] eqn:Eb; [|discriminate].
    apply Nat.eqb_eq in Ka, Kb. subst x y. rewrite W_outs in Ia, Ib. apply in_rev in Ia, Ib.
    exact (lp_once p c t cnt rel false nu n a b l Lk Ia Ib Ea Eb).
  - apply Nat.eqb_eq in Ka, Kb. apply (slot_once nu n a b Ia Ib). congruence.
Qed.

(* ---------- found: the first evaluation of the walk that answers ---------- *)
Variable Q : list ev -> ev -> bool.
Lemma scan_split : forall l b, scan Q b l = true -> exists l1 a l2, l = l1 ++ a :: l2 /\
  Q (rev l1 ++ b) a = true /\ scan Q b l1 = false.
Proof.
  induction l as [|a l IH]; intros b H; [discriminate|]. cbn [scan] in H.
  destruct (Q b a) eqn:E.
  - exists [], a, l. split; [reflexivity|]. split; [exact E|reflexivity].
  - cbn [orb] in H. destruct (IH _ H) as (l1 & x & l2 & El & Qx & Sc).
    exists (a :: l1), x, l2. split; [rewrite El; reflexivity|]. split.
    + cbn [rev]. rewrite <- app_assoc. exact Qx.
    + cbn [scan]. rewrite E. exact Sc.
Qed.

(* one way at a time: a certainty gives every walk its own length, whatever the symbols *)
Theorem cert_way : cert p S0 t c cnt rel Q [] -> forall nu, exists n, found p t c cnt rel Q nu n = true.
Proof.
  intros H nu.
  assert (G : forall g, cert p S0 t c cnt rel Q g -> forall n, g = snd (walk nu n) ->
            silent_from p c g n -> exists m, found p t c cnt rel Q nu m = true).
  { intros g Hc. induction Hc as [g (x & Gx) _ IH]. intros n Eg Si.
    assert (Le : n <= eslot x).
    { destruct Gx as (k & sup & o & (Af & _ & Nk) & _ & _ & _ & ->). rewrite evaluation_slot.
      destruct (le_lt_dec n k) as [|Lt]; [assumption|]. destruct Si as (_ & Si). rewrite Si in Nk by lia. discriminate. }
    assert (Ak : after g <= eslot x /\ silent p c (regs_of g) (eslot x) = false).
    { destruct Gx as (k & sup & o & (Ak & _ & Nk) & _ & _ & _ & ->). rewrite evaluation_slot. auto. }
    assert (Pass : forall d n, eslot x - n = d -> n <= eslot x -> g = snd (walk nu n) ->
              silent_from p c g n -> exists m, found p t c cnt rel Q nu m = true).
    { clear n Eg Si Le. induction d as [d IHd] using lt_wf_ind; intros n Ed Le Eg Si.
      pose proof (walk_is p S0 t c cnt rel Sym nu n g Eg) as C.
      assert (Er : fst (fst (walk nu n)) = regs_of g) by apply C.
      destruct (silent p c (regs_of g) n) eqn:Sl.
      - assert (Nx : n <> eslot x) by (intros E; subst n; destruct Ak; congruence).
        assert (Same : walk nu (S n) = walk nu n) by (rewrite walk_to_S; apply silent_step; rewrite Er; exact Sl).
        apply (IHd (eslot x - S n) ltac:(lia) (S n)); [reflexivity|lia|rewrite Same; exact Eg|].
        destruct Si as (La & Si). split; [lia|]. intros j Lj. destruct (Nat.eq_dec j n) as [->|]; [exact Sl|apply Si; lia].
      - assert (Ns : silent p c (fst (fst (walk nu n))) n = false) by (rewrite Er; exact Sl).
        pose proof (step_way p t c cnt rel _ g nu n C (proj1 Si) Ns) as St. cbv zeta in St. rewrite <- walk_to_S in St.
        set (sup := projs _ _) in St. set (o := vg _ _ && _) in St.
        set (y := evaluation p t c cnt rel g n sup o) in St.
        assert (Gy : goes p S0 t c cnt rel g y).
        { exists n, sup, o. split; [split; [apply Si|split; [apply Si|exact Sl]]|].
          split; [apply projs_length|]. split; [apply (open_in_S p S0 Sym)|]. split; [|reflexivity].
          intros Ho. unfold o in Ho. apply andb_true_iff in Ho. destruct Ho as [_ Ho].
          destruct (evaluation_o p t c cnt rel g n sup o false) as [A B]. rewrite A, B. exact Ho. }
        assert (Ey : y :: g = snd (walk nu (S n))) by apply St.
        destruct (Q g y) eqn:Qy.
        + exists (S n). unfold found. rewrite W_outs, scan_quiet, <- Ey. cbn [quiet].
          rewrite Qy, andb_false_r. reflexivity.
        + apply (IH y Gy Qy (S n) Ey). unfold y. split; cbn [after]; rewrite evaluation_slot; [lia|]. intros j Lj. lia. }
    exact (Pass _ n eq_refl Le Eg Si). }
  apply (G [] H 0); [reflexivity|]. split; [cbn; lia|intros j L; cbn in L; lia].
Qed.

Lemma cert_mono : forall Q' : list ev -> ev -> bool, (forall g e, Q g e = true -> Q' g e = true) ->
  forall g, cert p S0 t c cnt rel Q g -> cert p S0 t c cnt rel Q' g.
Proof.
  intros Q' Im g H. induction H as [g Ex _ IH]. constructor; [exact Ex|]. intros y Gy Qy. apply IH; [exact Gy|].
  destruct (Q g y) eqn:E; [|reflexivity]. rewrite (Im _ _ E) in Qy. discriminate.
Qed.

Section Finite.
Variable F : list Programmes.val.
Hypothesis Listed : forall v, S0 v -> In v F.
(* with finitely many symbols a certainty is reached within some length in every walk *)
Theorem cert_bound : cert p S0 t c cnt rel Q [] ->
  exists N, forall nu n, N <= n -> found p t c cnt rel Q nu n = true.
Proof.
  intros H.
  assert (Stays : forall l r, scan Q [] l = true -> scan Q [] (l ++ r) = true) by (intros; apply scan_app; assumption).
  assert (G : forall g, cert p S0 t c cnt rel Q g -> forall l,
            g = snd (walk (along l) (length l)) -> silent_from p c g (length l) ->
            settled p t c cnt rel F (scan Q []) l).
  { intros g Hc. induction Hc as [g (x & Gx) All IH]. intros l Eg Si.
    assert (Le : length l <= eslot x).
    { destruct Gx as (k & sup & o & (Ak & Sk & Nk) & _ & _ & _ & ->). rewrite evaluation_slot.
      destruct (le_lt_dec (length l) k) as [|Lt]; [assumption|]. destruct Si as (_ & Si). rewrite Si in Nk by lia. discriminate. }
    assert (Pass : forall d l, eslot x - length l = d -> length l <= eslot x ->
              g = snd (walk (along l) (length l)) -> silent_from p c g (length l) ->
              settled p t c cnt rel F (scan Q []) l).
    { clear l Eg Si Le. induction d as [d IHd] using lt_wf_ind; intros l Ed Le Eg Si.
      pose proof (walk_is p S0 t c cnt rel Sym (along l) (length l) g Eg) as C.
      assert (Ext : forall a, walk (along (l ++ [a])) (length l) = walk (along l) (length l)).
      { intros a. apply walk_to_local. intros j Lj. unfold along. cbn [vf vg]. rewrite app_nth1 by exact Lj. auto. }
      apply Courses.goes. intros a Ia.
      assert (Len : length (l ++ [a]) = S (length l)) by (rewrite length_app; cbn [length]; lia).
      assert (Er : fst (fst (walk (along l) (length l))) = regs_of g) by apply C.
      destruct (silent p c (regs_of g) (length l)) eqn:Sl.
      - (* nothing is performed at this point *)
        assert (Nx : length l <> eslot x).
        { intros E. destruct Gx as (k & sup & o & (_ & _ & Nk) & _ & _ & _ & Ex). rewrite Ex, evaluation_slot in E.
          rewrite E in Sl. congruence. }
        assert (Same : walk (along (l ++ [a])) (S (length l)) = walk (along l) (length l)).
        { rewrite walk_to_S, Ext. apply silent_step. rewrite Er. exact Sl. }
        apply (IHd (eslot x - S (length l)) ltac:(lia) (l ++ [a])); rewrite ?Len.
        + reflexivity.
        + lia.
        + rewrite Same. exact Eg.
        + destruct Si as (La & Si). split; [lia|]. intros j Lj. destruct (Nat.eq_dec j (length l)) as [->|]; [exact Sl|apply Si; lia].
      - assert (Ca : corr t (walk (along (l ++ [a])) (length l)) g) by (rewrite Ext; exact C).
        assert (Ns : silent p c (fst (fst (walk (along (l ++ [a])) (length l)))) (length l) = false)
          by (rewrite Ext, Er; exact Sl).
        pose proof (step_way p t c cnt rel _ g (along (l ++ [a])) (length l) Ca (proj1 Si) Ns) as St.
        cbv zeta in St. rewrite <- walk_to_S in St.
        set (sup := projs _ _) in St. set (o := vg _ _ && _) in St.
        set (y := evaluation p t c cnt rel g (length l) sup o) in St.
        assert (Gy : goes p S0 t c cnt rel g y).
        { exists (length l), sup, o. split; [split; [apply Si|split; [apply Si|exact Sl]]|].
          split; [apply projs_length|]. split; [apply (open_in_S p S0 Sym)|]. split; [|reflexivity].
          intros Ho. unfold o in Ho. apply andb_true_iff in Ho. destruct Ho as [_ Ho].
          destruct (evaluation_o p t c cnt rel g (length l) sup o false) as [A B]. rewrite A, B. exact Ho. }
        assert (Ey : y :: g = snd (walk (along (l ++ [a])) (S (length l)))) by apply St.
        assert (Sy : silent_from p c (y :: g) (S (length l))).
        { unfold y. split; cbn [after]; rewrite evaluation_slot; [lia|]. intros j Lj. lia. }
        destruct (Q g y) eqn:Qy.
        + apply stands. unfold walked. rewrite Len, W_outs, scan_quiet, <- Ey. cbn [quiet].
          rewrite Qy, andb_false_r. reflexivity.
        + apply (IH y Gy Qy); rewrite Len; assumption. }
    exact (Pass _ l eq_refl Le Eg Si). }
  assert (S1 : settled p t c cnt rel F (scan Q []) []).
  { apply (G [] H []); [reflexivity|]. split; [cbn; lia|intros j L; cbn in L; lia]. }
  apply (settled_iff_common p t c cnt rel F (scan Q []) Stays S0 Sym Listed) in S1.
  destruct S1 as (N & A). exists N. intros nu n L.
  apply (walked_longer p t c cnt rel (scan Q []) Stays nu N n L). apply A.
Qed.
End Finite.
End Walk.

(* finitely many numbers have bounds: one bound *)
Lemma one_bound : forall (P : nat -> nat -> Prop) n,
  (forall i, i < n -> exists B, forall M, B <= M -> P i M) -> exists B, forall M, B <= M -> forall i, i < n -> P i M.
Proof.
  intros P n. induction n as [|n IH]; intros H; [exists 0; intros M _ i L; lia|].
  destruct IH as (B & A); [intros i L; apply H; lia|]. destruct (H n ltac:(lia)) as (B' & A').
  exists (Nat.max B B'). intros M L i Li. destruct (Nat.eq_dec i n) as [->|]; [apply A'; lia|apply A; lia].
Qed.
Lemma cond4_intro : forall x l1 a l2 b, forallb (fun z => negb (lacks x z)) l1 = true -> lacks x a = true ->
  (forall z, In z (l1 ++ b) -> tiedb (ei z) (ei a) = true -> happened z = true) -> cond4 x b (l1 ++ a :: l2) = true.
Proof.
  intros x l1. induction l1 as [|y l1 IH]; intros a l2 b Q La H; cbn [app cond4].
  - rewrite La. apply forallb_forall. intros z I. destruct (tiedb (ei z) (ei a)) eqn:T; [|reflexivity].
    cbn [negb orb]. apply H; assumption.
  - cbn [forallb] in Q. apply andb_true_iff in Q. destruct Q as [Qy Q]. apply negb_true_iff in Qy. rewrite Qy.
    apply IH; [exact Q|exact La|]. intros z I T. apply H; [|exact T]. cbn [app]. apply in_app_iff in I.
    destruct I as [I|[->|I]]; [right; apply in_or_app; left; exact I|left; reflexivity|right; apply in_or_app; right; exact I].
Qed.

(* ---------- one execution by certainty, with finitely many symbols, is one of Model.v ---------- *)
Section ToWalks.
Context {Ini : Init}.
Variables (p : prog) (S0 : Programmes.val -> Prop) (F : list Programmes.val).
Hypothesis Sym : symbols p S0.
Hypothesis Listed : forall v, S0 v -> In v F.
Variables (N : nat) (whole : trace).

Section Part.
Variables (t : trace) (x : part).
Let c := pctx x.
Hypothesis En : early_items p S0 N whole t x.

(* a walk in which the evaluation that takes x is found *)
Lemma ready_walk : forall nu n, found p t c (cnt1 t x) (rel1 t x) (ready p N whole x) nu n = true ->
  exists l1 a l2, perform p c t (cnt1 t x) (rel1 t x) false nu n = l1 ++ a :: l2 /\
    forallb (fun z => negb (lacks (psig x) z)) l1 = true /\ lacks (psig x) a = true /\
    (forall z, In z l1 -> tiedb (ei z) (ei a) = true -> happened z = true) /\ operands p N whole x a = true.
Proof.
  intros nu n H. unfold found in H. destruct (scan_split _ _ _ H) as (l1 & a & l2 & E & Q & _).
  rewrite app_nil_r in Q. unfold ready, takes, tied_done in Q. rewrite !andb_true_iff in Q.
  destruct Q as [[[La Fr] Td] Op]. exists l1, a, l2. split; [exact E|]. split.
  { rewrite forallb_forall in *. intros z I. apply Fr. apply -> in_rev. exact I. }
  split; [exact La|]. split; [|exact Op]. intros z I T. rewrite forallb_forall in Td.
  assert (I9 : In z (rev l1)) by (apply -> in_rev; exact I).
  specialize (Td _ I9). rewrite T in Td. exact Td.
Qed.
(* the evaluation that receives x stands, with everything tied before it done *)
Lemma ready_cond4 : forall nu n, linked t -> found p t c (cnt1 t x) (rel1 t x) (ready p N whole x) nu n = true ->
  cond4 (psig x) [] (perform p c t (cnt1 t x) (rel1 t x) false nu n) = true /\
  exists a, In a (perform p c t (cnt1 t x) (rel1 t x) false nu n) /\ lacks (psig x) a = true /\
            operands p N whole x a = true /\
            find (lacks (psig x)) (perform p c t (cnt1 t x) (rel1 t x) false nu n) = Some a.
Proof.
  intros nu n Lk H. destruct (ready_walk nu n H) as (l1 & a & l2 & E & Fr & La & Td & Op).
  assert (Ia : In a (perform p c t (cnt1 t x) (rel1 t x) false nu n)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (I1 : forall z, In z l1 -> In z (perform p c t (cnt1 t x) (rel1 t x) false nu n))
    by (intros z I; rewrite E; apply in_or_app; left; exact I).
  assert (Fr' : forallb (fun z => negb (lacks (psig x) z)) l1 = true).
  { rewrite forallb_forall in *. intros z I. apply Fr. exact I. }
  split.
  - rewrite E. apply cond4_intro; [exact Fr'|exact La|]. intros z I T. rewrite app_nil_r in I.
    apply Td; assumption.
  - exists a. split; [exact Ia|]. split; [exact La|]. split; [exact Op|]. rewrite E. clear - Fr' La.
    induction l1 as [|y l1 IH]; cbn [app find]; [rewrite La; reflexivity|]. cbn [forallb] in Fr'.
    apply andb_true_iff in Fr'. destruct Fr' as [Q Fr']. apply negb_true_iff in Q. rewrite Q. exact (IH Fr').
Qed.

(* the store part of a joint access: the runs have it succeed or fail as the part does *)
Lemma outcome_taken : linked t -> forall xs vs l o B, pkd x = KCs xs vs l o ->
  (forall nu n, B <= n -> found p t c (cnt1 t x) (rel1 t x) (ready p N whole x) nu n = true) ->
  forall nu n e, In e (perform p c t (cnt1 t x) (rel1 t x) false nu n) -> elp e = Some l -> eok e = o.
Proof.
  intros Lk xs vs l o B K H nu n e Ie El.
  destruct (ready_cond4 nu (Nat.max n B) Lk (H nu (Nat.max n B) ltac:(lia))) as (_ & a & Ia & La & _).
  apply lacks_kcv_of in La. cbn [fst psig] in La. rewrite K in La. unfold lacks_kcv in La. destruct (ei a) eqn:Ei; try discriminate La.
  rewrite !andb_true_iff in La. destruct La as [[[[[L _] _] Ok] _] _].
  destruct (elp a) as [l'|] eqn:Ea; [|discriminate]. apply Nat.eqb_eq in L. subst l'.
  apply Bool.eqb_prop in Ok.
  assert (e = a).
  { pose proof (in_W_longer p t c (cnt1 t x) (rel1 t x) nu n (Nat.max n B) e ltac:(lia) Ie) as Ie'.
    unfold perform in Ie', Ia. apply in_rev in Ie', Ia.
    exact (lp_once p c t (cnt1 t x) (rel1 t x) false nu _ e a l Lk Ie' Ia El Ea). }
  subst e. exact Ok.
Qed.
Lemma with_own : linked t -> forall B,
  (forall nu n, B <= n -> found p t c (cnt1 t x) (rel1 t x) (ready p N whole x) nu n = true) ->
  forall nu n, wrun p c t (cnt1 t x) (rel1 t x ++ ownsh x) false nu n = wrun p c t (cnt1 t x) (rel1 t x) false nu n.
Proof.
  intros Lk B H nu n. unfold ownsh. destruct (pkd x) as [| | |xs vs l o|] eqn:K; try (rewrite app_nil_r; reflexivity).
  induction n as [|n IH]; [reflexivity|]. unfold wrun in *. rewrite seq_S, !fold_left_app. cbn [fold_left Nat.add].
  rewrite IH. clear IH.
  pose proof (fun e => outcome_taken Lk xs vs l o B K H nu (S n) e) as Out.
  unfold perform, wrun in Out. rewrite seq_S, fold_left_app in Out. cbn [fold_left Nat.add] in Out.
  destruct (fold_left _ (seq 0 n) _) as [[r u] ou]. unfold vstep in *. destruct (negb _); [reflexivity|].
  destruct (ins p c n r) as [? ? ?|? ? ? ?|md ys g ex nv|?|] eqn:I; try reflexivity.
  cbv zeta in Out |- *.
  set (lp := take t c (KCl (icells (ICas md ys g ex nv)) true, opT md) u) in *.
  assert (G : forall R k, relfind (R ++ [(RT l, o)]) k =
                match relfind R k with Some b => Some b | None => if rkey_eqb (RT l) k then Some o else None end).
  { intros R k. unfold relfind. induction R as [|[k0 b0] R IH]; cbn [app find fst]; [destruct (rkey_eqb (RT l) k); reflexivity|].
    destruct (rkey_eqb k0 k); [reflexivity|exact IH]. }
  pose proof (G (rel1 t x)) as App. set (rel := rel1 t x) in *.
  destruct lp as [q|] eqn:Lp; [|rewrite !App; destruct (relfind rel (RS n)); reflexivity].
  destruct (storeof q 0 t) as [[s b]|] eqn:St; [reflexivity|].
  rewrite !App. cbn [rkey_eqb]. destruct (relfind rel (RT q)) as [b|] eqn:Rq; [reflexivity|].
  destruct (Nat.eqb_spec l q) as [<-|Ne].
  2:{ destruct (relfind rel (RS n)); reflexivity. }
  assert (O : (match relfind rel (RS n) with Some b => b | None => vg nu n && fits_exp
                (projs (length (icells (ICas md ys g ex nv))) (ex r))
                (map (osym t (partobs t l)) (icells (ICas md ys g ex nv))) end) = o).
  { match type of Out with forall e, In e (rev (snd (?a, ?b, ?cc :: ou))) -> _ => specialize (Out cc) end.
    cbn [snd elp eok] in Out. apply Out; [apply -> in_rev; left; reflexivity|reflexivity]. }
  destruct (relfind rel (RS n)) as [b|]; rewrite O; reflexivity.
Qed.
End Part.

Lemma part_linked_text : forall t x xs vs l o, early_items p S0 N whole t x -> pkd x = KCs xs vs l o -> linked t ->
  exists q w, nth_error t l = Some q /\ pctx q = pctx x /\ pkd q = KCl xs w.
Proof.
  intros t x xs vs l o En K Lk. destruct (cert_bound p S0 t _ _ _ Sym _ F Listed (en_place _ _ _ _ _ _ En)) as (B & H).
  destruct (ready_cond4 t x nuact B Lk (H nuact B (le_n _))) as (_ & a & Ia & La & _).
  apply lacks_kcv_of in La. cbn [fst psig] in La. rewrite K in La. unfold lacks_kcv in La. destruct (ei a) eqn:Ei; try discriminate La.
  rewrite !andb_true_iff in La. destruct La as [[[[[L _] Cs] _] _] _].
  destruct (elp a) as [l'|] eqn:Ea; [|discriminate]. apply Nat.eqb_eq in L. subst l'.
  apply lst_eqb_eq in Cs.
  pose proof (perform_lpok p t (pctx x) (cnt1 t x) (rel1 t x) false nuact B) as Lp. rewrite Forall_forall in Lp.
  assert (Ic : is_cas (ei a) = true) by (rewrite Ei; reflexivity).
  destruct (Lp a Ia l Ea Ic) as (q & w & A & B9 & C9). exists q, w. split; [exact A|]. split; [exact B9|]. rewrite C9, <- Cs, Ei. reflexivity.
Qed.

(* the conditions of Model.v on an early part, at every length from some length on *)
Lemma early_walks : forall t x, early_items p S0 N whole t x -> linked t ->
  exists B, forall M, B <= M -> early p t x M.
Proof.
  intros t x En Lk. set (c := pctx x).
  destruct (cert_bound p S0 t _ _ _ Sym _ F Listed (en_place _ _ _ _ _ _ En)) as (B1 & H1).
  (* the outcome assumptions *)
  assert (Out : exists B, forall M, B <= M -> forall kb, In kb (prel x) -> exists u, forall nu,
            exists y, find (keyed (fst kb)) (before_x p t x M nu) = Some y /\ esym y = u /\
                      (negb (snd kb) || fits_exp (eexp y) (esym y)) = true).
  { pose proof (en_outcome _ _ _ _ _ _ En) as O.
    assert (Sub : forall kb, In kb (prel x) -> In kb (prel x)) by auto.
    revert Sub. generalize (prel x) at 1 3. intros R. induction R as [|[k b] R IH]; intros Sub; [exists 0; intros M _ kb []|].
    destruct IH as (Bb & A); [intros kb I; apply Sub; right; exact I|].
    destruct (O k b (Sub _ (or_introl eq_refl))) as (u & Cu).
    destruct (cert_bound p S0 t _ _ _ Sym _ F Listed Cu) as (B2 & H2).
    exists (Nat.max Bb B2). intros M L kb [<-|I]; [|apply A; [lia|exact I]]. exists u. intros nu. cbn [fst snd].
    assert (Hf := H2 nu M ltac:(lia)). unfold found in Hf. destruct (scan_split _ _ _ Hf) as (l1 & a & l2 & E & Q & _).
    unfold joint in Q. rewrite !andb_true_iff in Q. destruct Q as [[[Ky Su] Pm] _].
    
    apply lst_eqb_eq in Su.
    assert (Ia : In a (before_x p t x M nu)) by (unfold before_x; unfold cnt1, rel0 in E; fold c in E |- *; rewrite E; apply in_or_app; right; left; reflexivity).
    exists a. split; [|split; [exact Su|rewrite Su; exact Pm]].
    destruct (find (keyed k) (before_x p t x M nu)) as [y|] eqn:Fd.
    - apply find_some in Fd. destruct Fd as [Iy Kk]. f_equal.
      exact (key_once p t (pctx x) (cnt1 t x) (rel0 t x) Lk nu M k y a Iy Ia Kk Ky).
    - pose proof (find_none _ _ Fd a Ia). congruence. }
  destruct Out as (B2 & H2). exists (Nat.max B1 B2). intros M L.
  assert (Own : forall nu, with_x p t x M nu = perform p c t (cnt1 t x) (rel1 t x) false nu M).
  { intros nu. unfold with_x, perform. fold c. unfold cnt1, rel1. fold c.
    rewrite app_assoc. change (crel t c ++ prel x) with (rel1 t x). change (ccnt t c ++ pcnt x) with (cnt1 t x).
    rewrite (with_own t x Lk B1 H1). reflexivity. }
  assert (May : forall nu, may_rely_at (before_x p t x M nu) (prel x) = true).
  { intros nu. unfold may_rely_at. apply forallb_forall. intros kb I. destruct (H2 M ltac:(lia) kb I) as (u & A).
    destruct (A nu) as (y & Fd & _ & Pm). unfold relies_at. rewrite Fd, Pm. reflexivity. }
  split; [exact (en_form _ _ _ _ _ _ En)|]. split; [exact May|]. split; [|split].
  - intros nu nu'. unfold same_syms. apply forallb_forall. intros kb I. destruct (H2 M ltac:(lia) kb I) as (u & A).
    destruct (A nu) as (y & Fd & Su & Pm). destruct (A nu') as (y' & Fd' & Su' & Pm'). unfold relies_at.
    rewrite Fd, Pm, Fd', Pm'. apply lst_eqb_eq. congruence.
  - intros nu. rewrite Own. exact (proj1 (ready_cond4 t x nu M Lk (H1 nu M ltac:(lia)))).
  - intros nu. rewrite Own.
    exact (proj1 (consistent_runs p S0 t c (cnt1 t x) (rel1 t x) Sym (rel1 t x)) (en_holds _ _ _ _ _ _ En) nu M).
Qed.
End ToWalks.

Lemma lengthen_snoc : forall {A} (l : list A) n x, nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  intros A l n. revert l. induction n as [|n IH]; intros [|a l] x H; try discriminate.
  - injection H as ->. reflexivity.
  - cbn [nth_error] in H. change (firstn (S (S n)) (a :: l)) with (a :: firstn (S n) l). rewrite (IH l x H). reflexivity.
Qed.

Lemma walked_at : forall {Ini : Init} p S0 F t wo N, symbols p S0 -> (forall v, S0 v -> In v F) ->
  (forall c k, N <= k -> ins p c k (actregs p t c N) = INop) -> finishedb p N t = true ->
  ordered (tcells (accs p N t)) (accs p N t) wo ->
  (forall n x, nth_error t n = Some x ->
     pctx x < length p /\ shape_okb (firstn n t) x = true /\
     ((inorder p (firstn n t) x N = true /\ nocommit x = true) \/
      (inorder p (firstn n t) x N = false /\ early_items p S0 N t (firstn n t) x))) ->
  (forall m c g, runs p S0 (firstn m t) c (ccnt (firstn m t) c) (crel (firstn m t) c) g ->
     Model.consistent (crel (firstn m t) c) g = true) ->
  exists B, N <= B /\
    forall M, B <= M ->
      admissible p M t wo /\ (forall c k, M <= k -> ins p c k (actregs p t c M) = INop) /\
      (forall n x, nth_error t n = Some x -> inorder p (firstn n t) x M = inorder p (firstn n t) x N) /\
      (forall n, linked (firstn n t)).
Proof.
  intros Ini p S0 F t wo N Sym Li En Fin Ord Parts Holds.
  assert (Lk : forall n, linked (firstn n t)).
  { induction n as [|n IH].
    - intros s q xs vs l ok H. destruct s; discriminate.
    - destruct (nth_error t n) as [x|] eqn:Hx.
      2:{ apply nth_error_None in Hx. rewrite firstn_all2 by lia. rewrite firstn_all2 in IH by lia. exact IH. }
      rewrite (lengthen_snoc t n x Hx). intros s q xs vs l ok H K.
      assert (Ln : length (firstn n t) = n).
      { assert (n < length t) by (apply nth_error_Some; congruence). rewrite length_firstn. lia. }
      destruct (lt_dec s n) as [Ls|Ls].
      + rewrite nth_error_app1 in H by lia. destruct (IH s q xs vs l ok H K) as (q' & w & Hq & Cq & Kq).
        exists q', w. split; [|auto]. rewrite nth_error_app1; [exact Hq|]. apply nth_error_Some. congruence.
      + rewrite nth_error_app2 in H by lia. destruct (s - length (firstn n t)) as [|d]; [|destruct d; discriminate].
        injection H as <-.
        assert (R : exists q' w, nth_error (firstn n t) l = Some q' /\ pctx q' = pctx x /\ pkd q' = KCl xs w).
        { destruct (Parts n x Hx) as (_ & _ & [[Io _]|[_ Er]]).
          - unfold inorder in Io. destruct (find _ _) as [e|] eqn:Fd; [|discriminate]. rewrite K in Io.
            apply find_some in Fd. destruct Fd as [Ie _]. unfold actual in Ie.
            repeat (apply andb_true_iff in Io; destruct Io as [Io ?]).
            match goal with G : lst_eqb (icells _) _ = true |- _ => apply lst_eqb_eq in G end.
            destruct (elp e) as [l'|] eqn:El; [|discriminate].
            match goal with G : Nat.eqb l l' = true |- _ => apply Nat.eqb_eq in G; subst l' end.
            pose proof (perform_lpok p (firstn n t) (pctx x) [] [] true nuact N) as Lp. rewrite Forall_forall in Lp.
            match goal with G : icells _ = xs |- _ => rewrite <- G end. exact (Lp e Ie l El Io).
          - exact (part_linked_text p S0 F Sym Li N t _ x xs vs l ok Er K IH). }
        destruct R as (q' & w & Hq & Cq & Kq). exists q', w. split; [|auto].
        rewrite nth_error_app1; [exact Hq|]. apply nth_error_Some. congruence. }
  destruct (one_bound (fun n M => forall x, nth_error t n = Some x -> inorder p (firstn n t) x N = false ->
              early p (firstn n t) x M) (length t)) as (B & HB).
  { intros n Ln. destruct (nth_error t n) as [x|] eqn:Hx.
    2:{ exists 0. intros M _ y Hy. discriminate. }
    destruct (Parts n x Hx) as (_ & _ & [[Io _]|[_ Er]]).
    - exists 0. intros M _ y Hy Ny. injection Hy as <-. congruence.
    - destruct (early_walks p S0 F Sym Li N t (firstn n t) x Er (Lk n)) as (B & A). exists B.
      intros M L y Hy _. injection Hy as <-. apply A. exact L. }
  exists (Nat.max N B). split; [lia|]. intros M LM.
  assert (L : N <= M) by lia.
  destruct (lengthened p t wo N M L En Fin Ord) as (A & E & Io).
  - intros n x Hx. assert (Ln : n < length t) by (apply nth_error_Some; congruence).
    destruct (Parts n x Hx) as (Cx & Sh & D). split; [exact Cx|]. split; [exact Sh|].
    destruct D as [D|[Ni _]]; [left; exact D|right]. split; [exact Ni|].
    exact (HB M ltac:(lia) n Ln x Hx Ni).
  - intros m c nu. destruct (consistent_runs p S0 (firstn m t) c (ccnt (firstn m t) c) (crel (firstn m t) c) Sym
                              (crel (firstn m t) c)) as [Q _]. apply Q. exact (Holds m c).
  - auto.
Qed.

Theorem text_walked : forall {Ini : Init} p S0 F t wo, symbols p S0 -> (forall v, S0 v -> In v F) ->
  admissible_text p S0 t wo ->
  exists N B, N <= B /\ (forall c k, N <= k -> ins p c k (actregs p t c N) = INop) /\
    forall M, B <= M ->
      admissible p M t wo /\ (forall c k, M <= k -> ins p c k (actregs p t c M) = INop) /\
      (forall n x, nth_error t n = Some x -> inorder p (firstn n t) x M = inorder p (firstn n t) x N) /\
      (forall n, linked (firstn n t)).
Proof.
  intros Ini p S0 F t wo Sym Li (N & En & Fin & Ord & _ & Parts & Holds). exists N.
  destruct (walked_at p S0 F t wo N Sym Li En Fin Ord Parts Holds) as (B & L & G). exists B. auto.
Qed.

(* ---------- an assumption made again ----------
   2.3.4 lets a later part assume again what is assumed of a joint access.  It changes nothing that a
   run or a condition on runs reads of the assumptions, so a trace with it and one without have the
   same runs and the same certainties.  (The making of it is one more condition on the part that
   makes it, so dropping it takes away no execution.) *)
Section Again.
Context {Ini : Init}.
Variables (A B : list (rkey * bool)) (kb : rkey * bool).
Hypothesis Made : In kb A.

Lemma again_first : forall k, relfind (A ++ kb :: B) k = relfind (A ++ B) k.
Proof.
  intros k.
  assert (G : forall (R : list (rkey * bool)), In kb R ->
            find (fun p => rkey_eqb (fst p) k) (R ++ kb :: B) = find (fun p => rkey_eqb (fst p) k) (R ++ B)).
  { induction R as [|x R IH]; intros M; [destruct M|]. cbn [app find].
    destruct (rkey_eqb (fst x) k) eqn:E; [reflexivity|]. destruct M as [M|M]; [|exact (IH M)].
    assert (Ek : rkey_eqb (fst kb) k = false) by (rewrite <- M; exact E). clear IH M.
    induction R as [|y R IH9]; cbn [app find]; [rewrite Ek; reflexivity|].
    destruct (rkey_eqb (fst y) k); [reflexivity|exact IH9]. }
  unfold relfind. rewrite (G A Made). reflexivity.
Qed.
Lemma again_forall : forall f : rkey * bool -> bool, forallb f (A ++ kb :: B) = forallb f (A ++ B).
Proof.
  intros f. rewrite !forallb_app. cbn [forallb]. destruct (forallb f A) eqn:E; [|reflexivity].
  rewrite forallb_forall in E. rewrite (E kb Made). reflexivity.
Qed.
Lemma again_exists : forall f : rkey * bool -> bool, existsb f (A ++ kb :: B) = existsb f (A ++ B).
Proof.
  intros f. rewrite !existsb_app. cbn [existsb]. destruct (f kb) eqn:E; [|reflexivity].
  assert (Q : existsb f A = true) by (apply existsb_exists; exists kb; auto). rewrite Q. reflexivity.
Qed.
Theorem again_holds : forall l, Model.consistent (A ++ kb :: B) l = Model.consistent (A ++ B) l.
Proof.
  intros l. unfold Model.consistent. induction l as [|e l IH]; [reflexivity|]. cbn [forallb]. rewrite IH.
  rewrite again_forall, again_exists. reflexivity.
Qed.
Theorem again_failing : forall e, failing (A ++ kb :: B) e = failing (A ++ B) e.
Proof. intros e. apply again_exists. Qed.
Lemma again_assumed : forall lp k, assumed (A ++ kb :: B) lp k = assumed (A ++ B) lp k.
Proof. intros lp k. unfold assumed. destruct lp; rewrite ?again_first; reflexivity. Qed.
Theorem again_goes : forall p S0 t c cnt g x, goes p S0 t c cnt (A ++ kb :: B) g x <-> goes p S0 t c cnt (A ++ B) g x.
Proof.
  intros p S0 t c cnt g x.
  assert (E : forall k sup o, evaluation p t c cnt (A ++ kb :: B) g k sup o = evaluation p t c cnt (A ++ B) g k sup o).
  { intros k sup o. unfold evaluation. destruct (ins p c k (regs_of g)); try reflexivity. cbv zeta.
    rewrite again_assumed. reflexivity. }
  split; intros (k & sup & o & N & L & F & P & Q); exists k, sup, o.
  - rewrite E in P, Q. auto.
  - rewrite E. auto.
Qed.
Theorem again_certain : forall p S0 t c cnt Q g, cert p S0 t c cnt (A ++ kb :: B) Q g <-> cert p S0 t c cnt (A ++ B) Q g.
Proof.
  intros p S0 t c cnt Q g. split; intros H; induction H as [g (x & Gx) _ IH]; constructor;
    try (exists x; apply again_goes; exact Gx); intros y Gy Qy; apply IH; try assumption; apply again_goes; exact Gy.
Qed.
End Again.

(* ---------- executions that ask nothing of an early part ---------- *)
(* no part makes a load assumption or an outcome assumption, and no early part is the store part of
   a joint access *)
Definition joint_store (x : part) : bool := match pkd x with KCs _ _ _ _ => true | _ => false end.
Definition calm {Ini : Init} (p : prog) (N : nat) (t : trace) : Prop :=
  forall n x, nth_error t n = Some x ->
    pcnt x = [] /\ prel x = [] /\ (inorder p (firstn n t) x N = true \/ joint_store x = false).
(* the same, by computation *)
Definition calmb {Ini : Init} (p : prog) (N : nat) (t : trace) : bool :=
  forallb (fun n => match nth_error t n with
                    | Some x => match pcnt x with [] => true | _ => false end && match prel x with [] => true | _ => false end
                                && (negb (joint_store x) || inorder p (firstn n t) x N)
                    | None => true end) (seq 0 (length t)).
Lemma calmb_calm : forall {Ini : Init} p N t, calmb p N t = true -> calm p N t.
Proof.
  intros Ini p N t H n x Hx. unfold calmb in H. rewrite forallb_forall in H.
  assert (L : n < length t) by (apply nth_error_Some; congruence).
  specialize (H n ltac:(apply in_seq; lia)). rewrite Hx in H. apply andb_true_iff in H. destruct H as [A B].
  apply andb_true_iff in A. destruct A as [A0 A]. split; [destruct (pcnt x); [reflexivity|discriminate]|].
  split; [destruct (prel x); [reflexivity|discriminate]|].
  apply orb_true_iff in B. destruct B as [B|B]; [right; apply negb_true_iff, B|left; exact B].
Qed.

(* where the evaluation that receives x stands on a walk, the walk has the evaluation asked for *)
Lemma cond4_ready : forall {Ini : Init} p N whole x (G : ev -> bool) l b,
  (forall z, In z b -> lacks (psig x) z = false) -> cond4 (psig x) b l = true ->
  (forall e, find (lacks (psig x)) l = Some e -> operands p N whole x e && G e = true) ->
  scan (fun g e => ready p N whole x g e && G e) b l = true.
Proof.
  intros Ini p N whole x G l. induction l as [|a l IH]; intros b Nb H HG; [discriminate|].
  cbn [scan cond4 find] in *. apply orb_true_iff. destruct (lacks (psig x) a) eqn:La.
  - left. unfold ready, takes, tied_done. rewrite La. cbn [andb].
    replace (forallb _ b) with true.
    2:{ symmetry. apply forallb_forall. intros z I. rewrite (Nb z I). reflexivity. }
    rewrite H. cbn [andb]. apply HG. reflexivity.
  - right. apply IH; [intros z [<-|I]; [exact La|exact (Nb z I)]|exact H|exact HG].
Qed.

(* ---------- the theorems ---------- *)
Section Theorems.
Context {Ini : Init}.
Variables (p : prog) (S0 : Programmes.val -> Prop) (F : list Programmes.val).
Hypothesis Sym : symbols p S0.
Hypothesis Listed : forall v, S0 v -> In v F.

Theorem values_text : forall (V : Programmes.val -> Prop) t wo, wf p -> cellful p -> admissible_text p S0 t wo ->
  (forall x, V (init x)) -> closed_in p V ->
  exists N, ends p N t /\
  (forall w q x, nth_error t w = Some q -> In x (wcells (pkd q)) -> V (wval t w x)) /\
  (forall c k, k < N -> evaluated p c (actregs p t c N) k -> kV V (ins p c k (actregs p t c N)) (actregs p t c N k)).
Proof.
  intros V t wo W Cf A I Cl. destruct (text_walked p S0 F t wo Sym Listed A) as (N0 & M & _ & _ & G). destruct (G M (le_n _)) as (Ad & E & _).
  exists M. split; [intros c k; apply E|]. apply (values_unbounded p M V t wo W Cf Ad); auto.
Qed.
Theorem race_free_sc_text : forall t wo, wf p -> cellful p -> admissible_text p S0 t wo -> race_free_all p init ->
  exists N, ends p N t /\ as_interleaving_at p N t wo.
Proof.
  intros t wo W Cf A Fr. destruct (text_walked p S0 F t wo Sym Listed A) as (N0 & M & _ & _ & G). destruct (G M (le_n _)) as (Ad & E & _).
  exists M. assert (En : ends p M t) by (intros c k; apply E). split; [exact En|].
  exact (race_free_sc_unbounded p M t wo W Cf Ad En Fr).
Qed.
Theorem fenced_sc_text : forall t wo, wf p -> cellful p -> admissible_text p S0 t wo -> fencedx p ->
  exists N, ends p N t /\ as_interleaving_at p N t wo.
Proof.
  intros t wo W Cf A Fz. destruct (text_walked p S0 F t wo Sym Listed A) as (N0 & M & _ & _ & G). destruct (G M (le_n _)) as (Ad & E & _).
  exists M. assert (En : ends p M t) by (intros c k; apply E). split; [exact En|].
  exact (fenced_sc_unbounded p M t wo W Cf Ad En Fz).
Qed.

(* such an execution of Model.v is one of the text, however many the symbols *)
Theorem calm_text : forall N t wo, admissible p N t wo -> ends p N t -> calm p N t -> admissible_text p S0 t wo.
Proof.
  intros N t wo (R & Fin & Ord) En C. exists N. split; [exact En|]. split; [exact Fin|]. split; [exact Ord|].
  split; [exact Sym|].
  assert (Rel : forall m c, crel (firstn m t) c = []).
  { intros m c. apply crel_none. intros q I. apply In_nth_error in I. destruct I as (i & Hi).
    rewrite nth_error_firstn in Hi. destruct (i <? m); [|discriminate]. exact (proj1 (proj2 (C i q Hi))). }
  split; [|intros m c g _; rewrite Rel; apply nothing].
  intros n x Hx. pose proof (run_part p N t n x R Hx) as (Cx & Sh & D). split; [exact Cx|]. split; [exact Sh|].
  destruct (C n x Hx) as (P0 & R0 & B). destruct D as [D|[Ni (Es & _ & _ & C4 & _)]]; [left; exact D|right].
  split; [exact Ni|]. assert (Sb : joint_store x = false) by (destruct B as [B|B]; [congruence|exact B]).
  assert (Own : ownsh x = []) by (unfold joint_store, ownsh in *; destruct (pkd x); auto; discriminate).
  assert (R1 : rel1 (firstn n t) x = []) by (unfold rel1; rewrite Rel, R0; reflexivity).
  assert (Sure : forall G : ev -> bool, (forall e, G e = true) ->
            cert p S0 (firstn n t) (pctx x) (cnt1 (firstn n t) x) (rel1 (firstn n t) x)
              (fun g e => ready p N t x g e && G e) []).
  { intros G HG. apply (bound_cert p S0 _ _ _ _ Sym _ N). intros nu. unfold found. apply cond4_ready.
    - intros z [].
    - specialize (C4 nu). unfold with_x in C4. rewrite Own, app_nil_r in C4. exact C4.
    - intros e _. rewrite HG, andb_true_r. unfold operands. unfold joint_store in Sb.
      destruct (pkd x); auto; discriminate Sb. }
  constructor.
  - exact Es.
  - unfold joint_store in Sb. destruct (pkd x); auto; discriminate Sb.
  - apply (cert_mono p S0 _ _ _ _ (fun g e => ready p N t x g e && true)); [|exact (Sure (fun _ => true) (fun _ => eq_refl))].
    intros g e H. rewrite andb_true_r in H. exact H.
  - destruct (pkd x); try exact Logic.I. right. apply Sure. intros e. rewrite R1. reflexivity.
  - intros k I. rewrite P0 in I. destruct I.
  - intros key b I. rewrite R0 in I. destruct I.
  - intros g _. rewrite R1. apply nothing.
Qed.
Theorem interleaving_text : wf p -> cellful p -> forall N l g, srunI p init l g ->
  (forall c, c < length p -> sp g c = N) -> (forall c k, c < length p -> N <= k -> ins p c k (sr g c) = INop) ->
  exists t wo, admissible_text p S0 t wo /\ ends p N t /\
    (forall c j, c < length p -> j < N -> sr g c j = outreg p N t c j) /\ (forall x, sm g x = outmem t wo x).
Proof.
  intros W Cf N l g R D O.
  destruct (interleaving_admitted p N W Cf l g R D O) as (t & wo & A & Na & E & _ & Rg & M & Io).
  exists t, wo. split; [|auto]. apply (calm_text N t wo A E). intros n q H. destruct (Na n q H). auto.
Qed.
Theorem write_back_text : forall t wo, wf p -> cellful p -> race_free_all p init -> admissible_text p S0 t wo ->
  exists N t' wo', ends p N t /\ admissible_text p S0 t' wo' /\ no_assumption t' /\ ends p N t' /\
    (forall n q xs vs l, nth_error t' n = Some q -> pkd q <> KCs xs vs l false) /\
    (forall c j, c < length p -> j < N -> outreg p N t' c j = outreg p N t c j) /\
    (forall x, outmem t' wo' x = outmem t wo x).
Proof.
  intros t wo W Cf Fr A. destruct (text_walked p S0 F t wo Sym Listed A) as (N0 & M & _ & _ & G). destruct (G M (le_n _)) as (Ad & E & _).
  assert (En : ends p M t) by (intros c k; apply E).
  destruct (write_back p M t wo W Cf Fr Ad En) as (t' & wo' & A' & Na & E' & Nb & Rg & Mm & Io).
  exists M, t', wo'. split; [exact En|]. split; [|auto].
  apply (calm_text M t' wo' A' E'). intros n q H. destruct (Na n q H). auto.
Qed.
End Theorems.
