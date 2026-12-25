(* No value out of thin air (M.2.6.4), on Model.v directly.

   A part that stores is in order, and then its values are computed from what has happened, or
   early, and then the text asks for them under EVERY valuation, so under the one that fills in an
   initial symbol at each load yet to happen.  Both are walks under that valuation. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.
Section V.
Variables (p : prog) (V : val -> Prop).
Hypothesis (W : wf p) (CF : cellful p) (Vi : forall x, V (init x)) (Cl : closed_in p V).
Let v0 : val := init 0.
Definition outs (w : wstate) : list ev := snd w.

Lemma Forall_repeat : forall n, Forall V (repeat v0 n).
Proof. induction n; cbn; constructor; auto. apply Vi. Qed.
Lemma projs_repeat : forall n, projs n (enc (repeat v0 n)) = repeat v0 n.
Proof.
  intros [|n]; [reflexivity|]. rewrite <- (repeat_length v0 (S n)) at 1. apply projs_enc. discriminate.
Qed.

(* fill keeps what the walk below fills in at an access *)
Lemma fill_v0 : forall c k r, isacc (ins p c k r) = true ->
  fill (length (icells (ins p c k r))) (enc (repeat v0 (length (icells (ins p c k r))))) = enc (repeat v0 (length (icells (ins p c k r)))).
Proof.
  intros c k r A. destruct (wfG p W) as (G & Gi & _ & Gf). apply (Gf c k r _ A); [apply repeat_length|].
  induction (length (icells (ins p c k r))); cbn; constructor; auto. apply Gi.
Qed.

(* the walk that fills in v0 at every load yet to happen, and no success *)
Definition nu_at (c k : nat) (w : wstate) : valu :=
  mkV (fun _ => enc (repeat v0 (length (icells (ins p c k (fst (fst w))))))) (fun _ => false).
Definition w0 (c : nat) t cnt rel (n : nat) : wstate :=
  fold_left (fun w k => vstep p c t cnt rel false (nu_at c k w) w k) (seq 0 n) ((fun _ => 0), [], []).
Definition nu0 (c : nat) t cnt rel : valu :=
  mkV (fun k => vf (nu_at c k (w0 c t cnt rel k)) k) (fun _ => false).
Lemma w0_S : forall c t cnt rel n,
  w0 c t cnt rel (S n) = vstep p c t cnt rel false (nu_at c n (w0 c t cnt rel n)) (w0 c t cnt rel n) n.
Proof. intros. unfold w0. rewrite seq_S, fold_left_app. reflexivity. Qed.
Lemma wrun_w0 : forall c t cnt rel n, wrun p c t cnt rel false (nu0 c t cnt rel) n = w0 c t cnt rel n.
Proof.
  intros c t cnt rel n. induction n as [|n IH]; [reflexivity|].
  unfold wrun in *. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. rewrite IH, w0_S. reflexivity.
Qed.

Definition wrV (t : trace) : Prop := forall w q x, nth_error t w = Some q -> In x (wcells (pkd q)) -> V (wval t w x).
(* every symbol observed lies in V *)
Definition obsV (t : trace) : Prop := forall q x, V (osym t (partobs t q) x).
Definition full (e : ev) (l : list val) : Prop := length l = length (icells (ei e)) /\ Forall V l.
Definition evV (e : ev) : Prop := (is_load (ei e) = true -> full e (esym e)) /\ (is_store (ei e) = true -> full e (evs e)).

Lemma cval_V : forall xs vs x, Forall V vs -> length vs = length xs -> In x xs -> V (cval xs vs x).
Proof.
  induction xs as [|y xs IH]; intros [|v vs] x F L I; try destruct I; try discriminate.
  - subst. cbn. rewrite Nat.eqb_refl. inversion F; auto.
  - cbn. inversion F; subst. destruct (Nat.eqb x y); auto.
Qed.
Lemma gives_V : forall y x, evV y -> In x (icells (ei y)) -> V (gives y x).
Proof.
  intros y x [Ld St_] Ix. unfold gives, stores. destruct (ei y) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I;
    try destruct Ix.
  all: destruct (eok y) eqn:Ok_ || idtac.
  all: first [ (destruct (St_ eq_refl) as [L2 F2]; rewrite I in L2; apply cval_V; assumption)
             | (destruct (Ld eq_refl) as [L1 F1]; rewrite I in L1; apply cval_V; assumption) ].
Qed.

Lemma counted_full : forall out i sup, Forall evV out -> length sup = length (icells i) -> Forall V sup ->
  length (counted_sym out i sup) = length (icells i) /\ Forall V (counted_sym out i sup).
Proof.
  intros out i sup F L S. unfold counted_sym. destruct (find _ out) as [y|] eqn:Fd; [|auto].
  apply find_some in Fd. destruct Fd as [Iy _]. rewrite Forall_forall in F. pose proof (F y Iy) as Ey.
  split; [rewrite length_map, length_combine, L; apply Nat.min_id|].
  apply Forall_forall. intros q Iq. apply in_map_iff in Iq. destruct Iq as ((x, u) & <- & Iz). cbn [fst snd].
  destruct (has_cell y x) eqn:Hc.
  - apply gives_V; auto. unfold has_cell, memn in Hc. apply existsb_exists in Hc. destruct Hc as (z & Iw & Q).
    apply Nat.eqb_eq in Q. subst. exact Iw.
  - rewrite Forall_forall in S. apply S. exact (in_combine_r _ _ _ _ Iz).
Qed.

(* what the walk holds: registers of evaluated slots typed, symbols and stored values in V *)
Definition good (c k : nat) (w : wstate) : Prop :=
  let '(r, used, out) := w in
  (forall j, j < k -> evaluated p c r j -> kV V (ins p c j r) (r j)) /\ Forall evV out.

Lemma eval_keep : forall c k r a j, j <= k ->
  ins p c j (upd r k a) = ins p c j r /\ (evaluated p c (upd r k a) j <-> evaluated p c r j).
Proof.
  intros c k r a j L. assert (E : forall i, i < j -> r i = upd r k a i).
  { intros i Li. unfold upd. destruct (Nat.eqb_spec i k); [lia|reflexivity]. }
  destruct (W c j _ _ E) as [E1 E2]. split; [symmetry; exact E1|]. unfold evaluated. rewrite <- E1.
  unfold executes, icond. rewrite E2. tauto.
Qed.

Lemma vstep_good : forall c t cnt rel nu k w, obsV t ->
  Forall V (projs (length (icells (ins p c k (fst (fst w))))) (fill (length (icells (ins p c k (fst (fst w))))) (vf nu k))) ->
  good c k w -> good c (S k) (vstep p c t cnt rel false nu w k).
Proof.
  intros c t cnt rel nu k [[r used] out] Ob Sup (G & Out). cbn [fst] in Sup.
  assert (Keep : forall u o, Forall evV o -> (evaluated p c r k -> kV V (ins p c k r) (r k)) -> good c (S k) (r, u, o)).
  { intros u o Fo Hk. split; auto. intros j Lj. destruct (Nat.eq_dec j k) as [->|]; [exact Hk|apply G; lia]. }
  assert (Upd : forall a u o, Forall evV o -> kV V (ins p c k r) a -> good c (S k) (upd r k a, u, o)).
  { intros a u o Fo Ka. split; auto. intros j Lj Ev. destruct (eval_keep c k r a j ltac:(lia)) as [E1 E2].
    rewrite E1. apply E2 in Ev. unfold upd. destruct (Nat.eqb_spec j k) as [->|Ne]; [exact Ka|apply G; [lia|exact Ev]]. }
  unfold vstep. destruct (executes (ins p c k r) r) eqn:X; cbn [negb].
  2:{ apply Keep; auto; try (intros [Q _]; congruence). }
  destruct (ins p c k r) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I.
  5:{ apply Keep; auto; try (intros [_ Q]; congruence). }
  all: assert (Ev : evaluated p c r k) by (split; [rewrite I; exact X|rewrite I; discriminate]);
    pose proof (Cl c k r G Ev) as C; rewrite I in C; destruct C as [Wv Cr].
  - set (zs := icells (ILd md xs cnd)) in *.
    set (sup := projs (length zs) (fill (length zs) (vf nu k))) in *.
    assert (Ls : length sup = length zs) by apply projs_length.
    set (s1 := if memn k cnt then counted_sym out (ILd md xs cnd) sup else sup).
    assert (S1 : length s1 = length zs /\ Forall V s1).
    { unfold s1. destruct (memn k cnt); [|auto]. exact (counted_full out (ILd md xs cnd) sup Out Ls Sup). }
    change (KLd (dd xs)) with (KLd zs).
    set (sym := match take t c (KLd zs, opT md) used with Some q => map (osym t (partobs t q)) zs | None => s1 end).
    assert (Sy : length sym = length zs /\ Forall V sym).
    { unfold sym. destruct (take t c (KLd zs, opT md) used) as [q|]; [|exact S1]. split; [apply length_map|].
      apply Forall_forall. intros u Iu. apply in_map_iff in Iu. destruct Iu as (x & <- & _). apply Ob. }
    apply Upd.
    + constructor; auto. split; [intros _; exact Sy|intros Q; discriminate Q].
    + exact (Cr false sym (proj1 Sy) (proj2 Sy)).
  - apply Keep.
    + constructor; auto. split; [intros Q; discriminate Q|]. intros _. split; [apply projs_length|exact Wv].
    + intros _. constructor.
  - set (zs := icells (ICas md xs cnd en nw)) in *.
    set (sup := projs (length zs) (fill (length zs) (vf nu k))) in *.
    assert (Ls : length sup = length zs) by apply projs_length.
    set (s1 := if memn k cnt then counted_sym out (ICas md xs cnd en nw) sup else sup).
    assert (S1 : length s1 = length zs /\ Forall V s1).
    { unfold s1. destruct (memn k cnt); [|auto]. exact (counted_full out (ICas md xs cnd en nw) sup Out Ls Sup). }
    change (KCl (dd xs) true) with (KCl zs true).
    set (sym := match take t c (KCl zs true, opT md) used with Some q => map (osym t (partobs t q)) zs | None => s1 end).
    assert (Sy : length sym = length zs /\ Forall V sym).
    { unfold sym. destruct (take t c (KCl zs true, opT md) used) as [q|]; [|exact S1]. split; [apply length_map|].
      apply Forall_forall. intros u Iu. apply in_map_iff in Iu. destruct Iu as (x & <- & _). apply Ob. }
    cbv zeta. apply Upd.
    + constructor; auto. split; [intros _; exact Sy|]. intros _. split; [apply projs_length|exact Wv].
    + exact (Cr _ sym (proj1 Sy) (proj2 Sy)).
  - apply Keep.
    + constructor; auto. split; intros Q; discriminate Q.
    + intros _. constructor.
Qed.

Lemma w0_good : forall c t cnt rel n, obsV t -> good c n (w0 c t cnt rel n).
Proof.
  intros c t cnt rel n Ob. induction n as [|n IH].
  - cbn. split; [intros j L; lia|constructor].
  - rewrite w0_S. apply vstep_good; auto. unfold nu_at. cbn [vf].
    destruct (isacc (ins p c n (fst (fst (w0 c t cnt rel n))))) eqn:A.
    + rewrite (fill_v0 c n _ A), projs_repeat. apply Forall_repeat.
    + assert (Z : icells (ins p c n (fst (fst (w0 c t cnt rel n)))) = []).
      { destruct (ins p c n (fst (fst (w0 c t cnt rel n)))); try discriminate A; reflexivity. }
      rewrite Z. constructor.
Qed.

Lemma obs_of : forall t, wrV t -> (forall q a x w, nth_error t q = Some a -> obsat (pobs a) x = Some w ->
    exists b, nth_error t w = Some b /\ In x (wcells (pkd b))) -> obsV t.
Proof.
  intros t Wt Ob q x. unfold osym, partobs. destruct (nth_error t q) as [a|] eqn:Ha; [|cbn; apply Vi].
  destruct (obsat (pobs a) x) as [w|] eqn:O; [|apply Vi]. destruct (Ob q a x w Ha O) as (b & Hb & Ix).
  exact (Wt w b x Hb Ix).
Qed.


(* the values a part stores, when an evaluation in V lacks it *)
Definition partV (e : ev) : Prop := (is_store (ei e) = true -> full e (evs e)) /\
  (is_load (ei e) = true -> elp e <> None -> full e (esym e)).
Lemma lacks_V : forall k e x, partV e -> lacks_kcv k e = true -> In x (wcells k) ->
  forall xs vs, (k = KSt xs vs \/ exists l ok, k = KCs xs vs l ok) -> V (cval xs vs x).
Proof.
  intros k e x [St_ Ld] L Ix xs vs K. unfold lacks_kcv in L.
  destruct K as [->|(l & ok & ->)]; destruct (ei e) eqn:I; try discriminate; repeat (apply andb_true_iff in L as [L ?]).
  - match goal with H : lst_eqb (icells _) xs = true |- _ => apply lst_eqb_eq in H; rename H into Ec end.
    match goal with H : lst_eqb (evs e) vs = true |- _ => apply lst_eqb_eq in H; subst vs end.
    destruct (St_ eq_refl) as [L2 F2]. rewrite I, Ec in L2. apply cval_V; auto.
  - match goal with H : lst_eqb (icells _) xs = true |- _ => apply lst_eqb_eq in H; rename H into Ec end.
    match goal with H : lst_eqb vs _ = true |- _ => apply lst_eqb_eq in H; subst vs end.
    cbn [wcells] in Ix. destruct ok.
    + destruct (St_ eq_refl) as [L2 F2]. rewrite I, Ec in L2. apply cval_V; auto.
    + assert (N0 : elp e <> None) by (destruct (elp e); [discriminate|discriminate L]).
      assert (Lo : is_load (ICas m xs0 c e0 n) = true) by reflexivity.
      destruct (Ld Lo N0) as [L1 F1]. rewrite I, Ec in L1. apply cval_V; auto.
Qed.

(* one step of any walk from a good state: what it stores, and what it observed, lie in V *)
Lemma step_vals : forall c t cnt rel act nu k w e, obsV t -> good c k w ->
  outs (vstep p c t cnt rel act nu w k) = e :: outs w -> partV e.
Proof.
  intros c t cnt rel act nu k [[r used] out] e Ob (G & _) E. unfold outs, vstep in E. cbn [snd] in E.
  destruct (executes (ins p c k r) r) eqn:X; cbn [negb snd] in E; [|apply (f_equal (@length _)) in E; cbn in E; lia].
  destruct (ins p c k r) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I; cbn [snd] in E;
    try (apply (f_equal (@length _)) in E; cbn in E; lia); injection E as <-.
  all: assert (Ev : evaluated p c r k) by (split; [rewrite I; exact X|rewrite I; discriminate]);
    pose proof (Cl c k r G Ev) as C; rewrite I in C; destruct C as [Wv Cr].
  - split; [intros Q; discriminate Q|]. cbn [elp esym ei]. intros _ N0. destruct (take t c _ used) as [q|]; [|congruence].
    split; [apply length_map|]. apply Forall_forall. intros u Iu. apply in_map_iff in Iu. destruct Iu as (x & <- & _). apply Ob.
  - split; [|intros Q; discriminate Q]. intros _. split; [apply projs_length|exact Wv].
  - split; cbn [ei evs elp esym]; [intros _; split; [apply projs_length|exact Wv]|].
    intros _ N0. destruct (take t c _ used) as [q|]; [|congruence].
    split; [apply length_map|]. apply Forall_forall. intros u Iu. apply in_map_iff in Iu. destruct Iu as (x & <- & _). apply Ob.
  - split; intros Q; discriminate Q.
Qed.
(* where the evaluation pushed is complete, the execution supposes nothing *)
Lemma act_eq : forall c t k w,
  (forall e, outs (vstep p c t [] [] true nuact w k) = e :: outs w -> complete t e = true) ->
  vstep p c t [] [] true nuact w k = vstep p c t [] [] false (nu_at c k w) w k.
Proof.
  intros c t k [[r used] out] H. unfold vstep, outs, nu_at in *. cbn [fst snd] in *.
  destruct (executes (ins p c k r) r) eqn:X; cbn [negb] in *; [|reflexivity].
  destruct (ins p c k r) as [md xs cnd|md xs cnd v|md xs cnd en nw|f|] eqn:I; cbn [snd] in *; try reflexivity;
    specialize (H _ eq_refl); unfold complete in H; cbn [ei elp esp] in H.
  - destruct (take t c _ used); [reflexivity|discriminate].
  - destruct (take _ _ _ _) as [q|] eqn:Tk in H |- *; rewrite ?Tk; [|discriminate H].
    destruct (storeof q 0 t) as [[s9 o]|]; reflexivity.
Qed.
Lemma act_prefix : forall c t m, (forall k e, k < m -> outs (vstep p c t [] [] true nuact (wrun p c t [] [] true nuact k) k)
    = e :: outs (wrun p c t [] [] true nuact k) -> complete t e = true) ->
  wrun p c t [] [] true nuact m = w0 c t [] [] m.
Proof.
  intros c t m. induction m as [|m IH]; intros H; [reflexivity|].
  assert (E : wrun p c t [] [] true nuact m = w0 c t [] [] m) by (apply IH; intros k e L; apply H; lia).
  unfold wrun in *. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. rewrite E, w0_S.
  apply act_eq. intros e Q. apply (H m e); [lia|]. rewrite E. exact Q.
Qed.
End V.
End WithInit.


(* neither cellful nor bounded is needed *)
Lemma values_gen : forall (I0 : Init) p N (V : val -> Prop), wf p -> (forall x, V (init x)) -> closed_in p V ->
  forall t, run p N t ->
  (forall w q x, nth_error t w = Some q -> In x (wcells (pkd q)) -> V (wval t w x)) /\
  (finishedb p N t = true -> forall c k, k < N -> evaluated p c (actregs p t c N) k ->
     kV V (ins p c k (actregs p t c N)) (actregs p t c N k)).
Proof.
  intros I0 p N V W Vi Cl t R.
  (* the walk that the execution is, up to the first evaluation that is not complete *)
  assert (Front : forall c t' e, wrV V t' -> obsV V t' -> find (fun e => negb (complete t' e)) (actual p t' c N) = Some e ->
            partV V e).
  { intros c t' e Wt Ob F. set (W_ := fun k => wrun p c t' [] [] true nuact k).
    assert (S_ : forall k, W_ (S k) = vstep p c t' [] [] true nuact (W_ k) k).
    { intros k. unfold W_, wrun. rewrite seq_S, fold_left_app. reflexivity. }
    assert (Shape : forall k, vstep p c t' [] [] true nuact (W_ k) k = W_ k \/
                    exists e0, outs (vstep p c t' [] [] true nuact (W_ k) k) = e0 :: outs (W_ k)).
    { intros k. unfold vstep, outs. destruct (W_ k) as [[r u] o]. destruct (negb _); [auto|].
      destruct (ins p c k r); cbn [snd]; eauto. }
    (* the first slot whose evaluation is not complete *)
    assert (First : forall n, (exists k e0, k < n /\ outs (W_ (S k)) = e0 :: outs (W_ k) /\ complete t' e0 = false /\
                      (forall j e1, j < k -> outs (W_ (S j)) = e1 :: outs (W_ j) -> complete t' e1 = true) /\ e0 = e) \/
                    ((forall j e1, j < n -> outs (W_ (S j)) = e1 :: outs (W_ j) -> complete t' e1 = true) /\
                     forall e1, In e1 (outs (W_ n)) -> complete t' e1 = true)).
    { assert (Ext : forall a b, a <= b -> exists l, outs (W_ b) = l ++ outs (W_ a)).
      { intros a b L. induction L as [|b L (l & El)]; [exists []; reflexivity|]. rewrite S_.
        destruct (Shape b) as [->|(e0 & ->)]; [exists l; exact El|exists (e0 :: l); rewrite El; reflexivity]. }
      intros n. induction n as [|n [(k & e0 & L & Q)|(C1 & C2)]].
      - right. split; [intros j e1 L; lia|intros e1 []].
      - left. exists k, e0. split; [lia|exact Q].
      - destruct (Shape n) as [Q|(e0 & Q)].
        + right. split.
          * intros j e1 L E1. destruct (Nat.eq_dec j n) as [->|]; [|apply (C1 j); [lia|exact E1]].
            rewrite S_, Q in E1. apply (f_equal (@length _)) in E1. cbn in E1. lia.
          * intros e1 I1. rewrite S_, Q in I1. auto.
        + destruct (complete t' e0) eqn:C.
          * right. split.
            -- intros j e1 L E1. destruct (Nat.eq_dec j n) as [->|]; [|apply (C1 j); [lia|exact E1]].
               rewrite S_, Q in E1. injection E1 as <-. exact C.
            -- intros e1 I1. rewrite S_, Q in I1. destruct I1 as [<-|I1]; auto.
          * left. exists n, e0. split; [lia|]. rewrite <- S_ in Q. split; [exact Q|]. split; [exact C|].
            split; [exact C1|].
            (* it is the one found *)
            assert (Fa : forall M, S n <= M -> find (fun e => negb (complete t' e)) (rev (outs (W_ M))) = Some e0).
            { intros M L. destruct (Ext (S n) M L) as (l & ->). rewrite Q, rev_app_distr. cbn [rev]. rewrite <- app_assoc.
              cbn [app]. assert (Sk : forall l1 l2, (forall a, In a l1 -> complete t' a = true) ->
                  find (fun e => negb (complete t' e)) (l1 ++ l2) = find (fun e => negb (complete t' e)) l2).
              { induction l1 as [|a l1 IH1]; intros l2 H; [reflexivity|]. cbn. rewrite (H a (or_introl eq_refl)).
                cbn. apply IH1. intros b I. apply H. right. exact I. }
              rewrite Sk by (intros a I; apply in_rev in I; exact (C2 a I)). cbn [find]. rewrite C. reflexivity. }
            unfold actual, perform in F. change (wrun p c t' [] [] true nuact N) with (W_ N) in F. change (snd (W_ N)) with (outs (W_ N)) in F.
            destruct (le_lt_dec (S n) N) as [L|L].
            { rewrite (Fa N L) in F. injection F as ->. reflexivity. }
            exfalso. apply find_some in F. destruct F as [I1 C3]. apply in_rev in I1.
            destruct (Ext N n ltac:(lia)) as (l & El). rewrite (C2 e) in C3; [discriminate|].
            unfold outs in El |- *. rewrite El. apply in_or_app. right. exact I1. }
    destruct (First N) as [(k & e0 & L & Eo & C & Cp & ->)|(C1 & C2)].
    - assert (E : W_ k = w0 p c t' [] [] k).
      { apply (act_prefix p c t' k). intros j e1 Lj E1. apply (Cp j e1 Lj). rewrite S_. exact E1. }
      rewrite S_ in Eo. exact (step_vals p V Cl c t' [] [] true nuact k (W_ k) e Ob
        ltac:(rewrite E; apply (w0_good p V W Vi Cl); exact Ob) Eo).
    - exfalso. apply find_some in F. destruct F as [I1 C3]. unfold actual, perform in I1. apply in_rev in I1.
      change (wrun p c t' [] [] true nuact N) with (W_ N) in I1. change (snd (W_ N)) with (outs (W_ N)) in I1.
      rewrite (C2 e I1) in C3. discriminate. }
  assert (Wr : wrV V t).
  { induction R as [|t x R IH S Sat]; [intros w q x H; destruct w; discriminate|].
    assert (Ob : obsV V t).
    { apply (obs_of V Vi t IH). intros q a y w Ha O. destruct (run_obs p N t R q a y w Ha O) as (_ & H). exact H. }
    intros w q y Hq Iy.
    destruct (lt_dec w (length t)) as [L|L].
    - rewrite nth_error_app1 in Hq by exact L. unfold wval. rewrite nth_error_app1 by exact L. exact (IH w q y Hq Iy).
    - rewrite nth_error_app2 in Hq by lia. destruct (w - length t) as [|d] eqn:Ed; [|destruct d; discriminate].
      injection Hq as <-. assert (w = length t) by lia. subst w.
      unfold wval. rewrite nth_error_app2, Nat.sub_diag by lia. cbn [nth_error].
      assert (Early : forall cnt rel e, In e (perform p (pctx x) t cnt rel false (nu0 p (pctx x) t cnt rel) N) -> partV V e).
      { intros cnt rel e Ie. unfold perform in Ie. apply in_rev in Ie. rewrite (wrun_w0 p) in Ie.
        assert (G : good p V (pctx x) N (w0 p (pctx x) t cnt rel N)) by (apply (w0_good p V W Vi Cl); exact Ob).
        destruct (w0 p (pctx x) t cnt rel N) as [[r u] o]. destruct G as (_ & Fo). cbn [snd] in Ie.
        rewrite Forall_forall in Fo. destruct (Fo e Ie) as [Ld Sto]. split; [exact Sto|]. intros Lo _. exact (Ld Lo). }
      destruct S as (_ & _ & [[Io _]|[_ (_ & _ & _ & C4 & _)]]).
      + unfold inorder in Io. destruct (find _ (actual p t (pctx x) N)) as [e|] eqn:F; [|discriminate].
        pose proof (Front (pctx x) t e IH Ob F) as Pe.
        assert (Io' : match pkd x with KSt _ _ => lacks_kcv (pkd x) e = true | _ => True end).
        { destruct (pkd x) eqn:K'; try exact Logic.I. apply lacks_kcv_of in Io. cbn [fst psig] in Io. rewrite K' in Io. exact Io. }
        destruct (pkd x) as [xs|xs vs|xs wl|xs vs l ok|f] eqn:K; cbn [wcells] in Iy; try destruct Iy.
        * apply (lacks_V V (KSt xs vs) e y Pe Io' Iy). left. reflexivity.
        * repeat (apply andb_true_iff in Io; destruct Io as [Io ?]). destruct Pe as [Sto Ld].
          match goal with H : lst_eqb (icells _) xs = true |- _ => apply lst_eqb_eq in H; rename H into Ec end.
          match goal with H : lst_eqb vs _ = true |- _ => apply lst_eqb_eq in H; subst vs end.
          assert (Ca : exists md xs0 c0 e0 n0, ei e = ICas md xs0 c0 e0 n0).
          { destruct (ei e); try discriminate. do 5 eexists. reflexivity. }
          destruct Ca as (md & xs0 & c0 & e0 & n0 & Ei). destruct ok.
          -- destruct Sto as [L2 F2]; [rewrite Ei; reflexivity|]. rewrite Ec in L2. apply cval_V; auto.
          -- assert (N0 : elp e <> None) by (destruct (elp e); [discriminate|discriminate]).
             destruct Ld as [L1 F1]; [rewrite Ei; reflexivity|exact N0|]. rewrite Ec in L1. apply cval_V; auto.
      + set (cnt := ccnt t (pctx x) ++ pcnt x) in *. set (rel := crel t (pctx x) ++ prel x ++ ownsh x) in *.
        specialize (C4 (nu0 p (pctx x) t cnt rel)). unfold with_x in C4. fold cnt rel in C4.
        apply (cond4_in _ _ []) in C4. destruct C4 as (e & Ie & Le). pose proof (Early cnt rel e Ie) as Pe.
        apply lacks_kcv_of in Le. cbn [fst psig] in Le.
        destruct (pkd x) as [xs|xs vs|xs wl|xs vs l ok|f] eqn:K; cbn [wcells] in Iy; try destruct Iy.
        * apply (lacks_V V (KSt xs vs) e y Pe Le Iy). left. reflexivity.
        * apply (lacks_V V (KCs xs vs l ok) e y Pe Le Iy). right. eauto. }
  split; [exact Wr|]. intros Fin c k Lk Ev.
  assert (Ob : obsV V t).
  { apply (obs_of V Vi t Wr). intros q a y w Ha O. destruct (run_obs p N t R q a y w Ha O) as (_ & H). exact H. }
  assert (E : wrun p c t [] [] true nuact N = w0 p c t [] [] N).
  { apply act_prefix. intros j e Lj Eo.
    assert (Ie : In e (actual p t c N)).
    { unfold actual, perform. apply -> in_rev.
      assert (Ext : forall b, j < b -> In e (snd (wrun p c t [] [] true nuact b))).
      { intros b L. induction L as [|b L IHb].
        - unfold wrun in *. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. unfold outs in Eo. rewrite Eo. left. reflexivity.
        - unfold wrun in *. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add].
          destruct (fold_left _ (seq 0 b) _) as [[r u] o]. cbn [snd] in IHb. unfold vstep.
          destruct (negb _); [exact IHb|]. destruct (ins p c b r); cbn [snd]; auto; right; exact IHb. }
      apply Ext. exact Lj. }
    destruct (lt_dec c (length p)) as [Lc|Lc].
    - unfold finishedb in Fin. rewrite forallb_forall in Fin. specialize (Fin c ltac:(apply in_seq; lia)).
      unfold ctx_finished in Fin. apply andb_true_iff in Fin. destruct Fin as [Fin _]. apply andb_true_iff in Fin.
      destruct Fin as [Fin _].
      assert (All : forall rest before, chk t (ccnt t c) before rest = true -> In e rest -> complete t e = true).
      { induction rest as [|a rest IH]; intros before H I; [destruct I|]. cbn [chk] in H.
        repeat (apply andb_true_iff in H; destruct H as [H ?]). destruct I as [<-|I]; [assumption|]. eapply IH; eauto. }
      exact (All _ _ Fin Ie).
    - exfalso.
      assert (No : forall b, outs (wrun p c t [] [] true nuact b) = []).
      { induction b as [|b IHb]; [reflexivity|]. unfold wrun, outs in *. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add].
        destruct (fold_left _ (seq 0 b) _) as [[r u] o]. cbn [snd] in IHb. unfold vstep.
        assert (Ei : ins p c b r = INop) by (unfold ins, code; rewrite nth_overflow by lia; reflexivity).
        rewrite Ei. cbn. exact IHb. }
      unfold actual, perform in Ie. apply in_rev in Ie. change (snd (wrun p c t [] [] true nuact N)) with (outs (wrun p c t [] [] true nuact N)) in Ie.
      rewrite No in Ie. destruct Ie. }
  assert (G : good p V c N (w0 p c t [] [] N)) by (apply (w0_good p V W Vi Cl); exact Ob).
  unfold actregs in Ev |- *. rewrite E in Ev |- *. destruct (w0 p c t [] [] N) as [[r u] o].
  destruct G as (G & _). exact (G k Lk Ev).
Qed.
