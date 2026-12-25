(* A programme with a waiting loop (a polled flag, guards), without a common bound on its slots:
   race-free in every finite interleaving, with an execution that is not in order, to which
   Unbounded.v and WriteBack.v apply.  And a lock built with fences of one property each, which is NOT
   race-free in the sense of M.2.6.5: only guard() orders accesses there. *)
From Stdlib Require Import List Arith Lia Bool Relations.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence GuardOrder Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended RunsRace RunInvariant LoadObservation Unbounded WriteBack Certain Textual Checker CheckerSound.
Import ListNotations.

#[local] Instance zeros : Init := mkInit (fun _ => 0) (fun _ v => v).
Definition T_ : regs -> bool := fun _ => true.

(* cell 0: the data; cell 1: another; cell 2: the flag *)
(* the first poll that read 1, below slot k *)
Definition seen (r : regs) (k : nat) : option nat :=
  find (fun j => (j mod 3 =? 1) && (r j =? 1)) (seq 0 k).
Definition p0 : nat -> regs -> instr := fun k _ => match k with
  | 0 => ISt ty0 [1] T_ (fun _ => 2)
  | 1 => ISt ty0 [0] T_ (fun _ => 1)
  | 2 => IFn FFull
  | 3 => ISt ty0 [2] T_ (fun _ => 1)
  | 4 => IFn FFull
  | _ => INop end.
(* while true { guard(); f = flag; guard(); if f == 1 { break } }  d = data *)
Definition p1 : nat -> regs -> instr := fun k r => match seen r k with
  | Some j => if k =? S j then IFn FFull else if k =? S (S j) then ILd ty0 [0] T_ else INop
  | None => if k mod 3 =? 1 then ILd ty0 [2] T_ else IFn FFull end.
Definition pm : prog := [p0; p1].

Definition tm : trace :=
  [ mkP 0 (KSt [0] [1]) [] [] [] (opT ty0);                  (* before the store to cell 1 *)
    mkP 0 (KSt [1] [2]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0);
    mkP 1 (KF FFull) [] [] [] (opT ty0); mkP 1 (KLd [2]) [(2, None)] [] [] (opT ty0); mkP 1 (KF FFull) [] [] [] (opT ty0);
    mkP 0 (KSt [2] [1]) [] [] [] (opT ty0); mkP 0 (KF FFull) [] [] [] (opT ty0);
    mkP 1 (KF FFull) [] [] [] (opT ty0); mkP 1 (KLd [2]) [(2, Some 6)] [] [] (opT ty0); mkP 1 (KF FFull) [] [] [] (opT ty0);
    mkP 1 (KLd [0]) [(0, Some 0)] [] [] (opT ty0) ].

Lemma seen_ext : forall r r' k, (forall j, j < k -> r j = r' j) -> seen r k = seen r' k.
Proof.
  intros r r' k H. unfold seen. assert (G : forall l, (forall j, In j l -> j < k) ->
    find (fun j => (j mod 3 =? 1) && (r j =? 1)) l = find (fun j => (j mod 3 =? 1) && (r' j =? 1)) l).
  { induction l as [|a l IH]; intros L; [reflexivity|]. cbn [find]. rewrite (H a) by (apply L; left; reflexivity).
    rewrite IH by (intros; apply L; right; assumption). reflexivity. }
  apply G. intros j I. apply in_seq in I. lia.
Qed.
Lemma seen_spec : forall r k j, seen r k = Some j -> j < k /\ j mod 3 = 1 /\ r j = 1.
Proof.
  intros r k j H. apply find_some in H. destruct H as [I Q]. apply in_seq in I. apply andb_true_iff in Q.
  destruct Q as [A B]. apply Nat.eqb_eq in A, B. lia.
Qed.
Lemma seen_first : forall r k k' j, seen r k = Some j -> k <= k' -> seen r k' = Some j.
Proof.
  intros r k k' j H L. unfold seen in *. replace k' with (k + (k' - k)) by lia. rewrite seq_app.
  revert H. generalize (seq 0 k) (seq (0 + k) (k' - k)). intros l l'. induction l as [|a l IH]; [discriminate|].
  cbn [app find]. destruct (_ && _); auto.
Qed.
Lemma seen_none : forall r k k', seen r k' = None -> k <= k' -> seen r k = None.
Proof. intros r k k' H L. destruct (seen r k) as [j|] eqn:E; [|reflexivity]. rewrite (seen_first _ _ _ _ E L) in H. discriminate. Qed.

Lemma ins0 : forall k r, ins pm 0 k r = p0 k r.
Proof. reflexivity. Qed.
Lemma ins1 : forall k r, ins pm 1 k r = p1 k r.
Proof. reflexivity. Qed.
Lemma insn : forall c k r, 2 <= c -> ins pm c k r = INop.
Proof. intros c k r L. apply no_ctx. exact L. Qed.

Lemma pm_wf : wf pm.
Proof.
  apply wf_id; [reflexivity|].
  intros c k r r' H. destruct c as [|[|c]].
  - rewrite !ins0. split; [reflexivity|]. unfold p0. destruct k as [|[|[|[|[|k]]]]]; reflexivity.
  - assert (E : ins pm 1 k r = ins pm 1 k r') by (rewrite !ins1; unfold p1; rewrite (seen_ext r r' k H); reflexivity).
    split; [exact E|]. rewrite ins1. unfold p1. destruct (seen r k) as [j|].
    + destruct (k =? S j); [reflexivity|]. destruct (k =? S (S j)); reflexivity.
    + destruct (k mod 3 =? 1); reflexivity.
  - rewrite !insn by lia. auto.
Qed.
Lemma pm_cellful : cellful pm.
Proof.
  intros c k r. destruct c as [|[|c]].
  - rewrite ins0. unfold p0. destruct k as [|[|[|[|[|k]]]]]; cbn; congruence.
  - rewrite ins1. unfold p1. destruct (seen r k) as [j|].
    + destruct (k =? S j); [cbn; congruence|]. destruct (k =? S (S j)); cbn; congruence.
    + destruct (k mod 3 =? 1); cbn; congruence.
  - rewrite insn by lia. cbn. congruence.
Qed.
Lemma pm_no_cas : forall c k r, is_cas (ins pm c k r) = false.
Proof.
  intros c k r. destruct c as [|[|c]].
  - rewrite ins0. unfold p0. destruct k as [|[|[|[|[|k]]]]]; reflexivity.
  - rewrite ins1. unfold p1. destruct (seen r k) as [j|].
    + destruct (k =? S j); [reflexivity|]. destruct (k =? S (S j)); reflexivity.
    + destruct (k mod 3 =? 1); reflexivity.
  - rewrite insn by lia. reflexivity.
Qed.

(* ---------- race-free ---------- *)
(* what stands where in an interleaving *)
Lemma at_pos : forall l g i e, srunI pm init l g -> nth_error l i = Some e ->
  exists s s', srunI pm init (firstn i l) s /\ sstep pm s e s' /\ steps pm s' (skipn (S i) l) g.
Proof.
  intros l g i e R H.
  assert (E : l = firstn i l ++ e :: skipn (S i) l).
  { clear R. revert l H. induction i as [|i IH]; intros [|a l] H; try discriminate H.
    - injection H as ->. reflexivity.
    - cbn [firstn skipn app]. f_equal. exact (IH l H). }
  destruct (reach_split pm l g (firstn i l) e (skipn (S i) l) R E) as (s & s' & A & B & _ & C). eauto.
Qed.
(* storage holds 0 in the flag until context 0 has passed slot 3, and a poll that read 1 came after *)
Definition flag_inv (s : sst) : Prop :=
  sm s 2 = (if 3 <? sp s 0 then 1 else 0) /\
  (forall j, j mod 3 = 1 -> sr s 1 j = 1 -> 3 < sp s 0).
Lemma flag_step : forall s e s', sstep pm s e s' -> flag_inv s -> flag_inv s'.
Proof.
  intros s e s' H (M & Q). destruct (step_shape_ pm s e s' H) as (_ & Sps & _).
  assert (Mono : sp s 0 <= sp s' 0).
  { rewrite Sps. destruct (Nat.eqb_spec 0 (sx e)) as [E|]; [rewrite <- E; lia|lia]. }
  destruct H as [s c i Hi Ia Co|s c md xs g Hi Co|s c md xs g v Hi Co|s c md xs g ex nw b Hi Co ok|s c f Hi|s c Hi];
    unfold flag_inv; cbn [sm sr sp sx] in *.
  - split.
    + rewrite M. unfold upd. destruct (Nat.eqb_spec 0 c) as [<-|]; [|reflexivity]. exfalso.
      rewrite ins0 in Hi. unfold p0 in Hi. destruct (sp s 0) as [|[|[|[|[|k]]]]]; subst i; try discriminate Ia;
        discriminate Co.
    + intros j Mj Rj. specialize (Q j Mj Rj). unfold upd. destruct (Nat.eqb_spec 0 c) as [<-|]; lia.
  - assert (C1 : c = 1).
    { destruct c as [|[|c]]; [|reflexivity|rewrite insn in Hi by lia; discriminate].
      rewrite ins0 in Hi. unfold p0 in Hi. destruct (sp s 0) as [|[|[|[|[|k]]]]]; discriminate Hi. }
    subst c. split; [exact M|]. intros j Mj Rj. change (upd (sp s) 1 (S (sp s 1)) 0) with (sp s 0).
    unfold upd in Rj. rewrite Nat.eqb_refl in Rj. destruct (Nat.eqb_spec j (sp s 1)) as [Ej|]; [|exact (Q j Mj Rj)].
    rewrite ins1 in Hi. unfold p1 in Hi. destruct (seen (sr s 1) (sp s 1)) as [j0|] eqn:Se.
    + destruct (seen_spec _ _ _ Se) as (_ & M0 & R0). exact (Q j0 M0 R0).
    + rewrite <- Ej in Hi. rewrite Mj in Hi. cbn in Hi. injection Hi as _ X _. subst xs. cbn in Rj.
      rewrite M in Rj. destruct (Nat.ltb_spec 3 (sp s 0)); [assumption|discriminate].
  - assert (C0 : c = 0).
    { destruct c as [|[|c]]; [reflexivity| |rewrite insn in Hi by lia; discriminate]. exfalso.
      rewrite ins1 in Hi. unfold p1 in Hi. destruct (seen (sr s 1) (sp s 1)) as [j0|].
      - destruct (_ =? _); [discriminate|]. destruct (_ =? _); discriminate.
      - destruct (_ =? _); discriminate. }
    subst c. change (upd (sp s) 0 (S (sp s 0)) 0) with (S (sp s 0)). split.
    + rewrite ins0 in Hi. unfold p0 in Hi. destruct (sp s 0) as [|[|[|[|[|k]]]]] eqn:E0; try discriminate Hi;
        injection Hi as _ X _ V; subst xs v; cbn [dd nodup in_dec length projs mupd existsb Nat.eqb orb cval];
        unfold mupd; cbn; rewrite ?M; reflexivity.
    + intros j Mj Rj. specialize (Q j Mj Rj). change (upd (sp s) 0 (S (sp s 0)) 0) with (S (sp s 0)). lia.
  - exfalso. pose proof (pm_no_cas c (sp s c) (sr s c)) as N. rewrite Hi in N. discriminate N.
  - split.
    + rewrite M. unfold upd. destruct (Nat.eqb_spec 0 c) as [<-|]; [|reflexivity].
      rewrite ins0 in Hi. unfold p0 in Hi. destruct (sp s 0) as [|[|[|[|[|k]]]]]; try discriminate Hi; reflexivity.
    + intros j Mj Rj. specialize (Q j Mj Rj). unfold upd. destruct (Nat.eqb_spec 0 c) as [<-|]; lia.
  - split.
    + rewrite M. unfold upd. destruct (Nat.eqb_spec 0 c) as [<-|]; [|reflexivity].
      rewrite ins0 in Hi. unfold p0 in Hi. destruct (sp s 0) as [|[|[|[|[|k]]]]]; try discriminate Hi.
      destruct (Nat.ltb_spec 3 (S (S (S (S (S (S k))))))); [|lia]. destruct (Nat.ltb_spec 3 (S (S (S (S (S k)))))); [reflexivity|lia].
    + intros j Mj Rj. specialize (Q j Mj Rj). unfold upd. destruct (Nat.eqb_spec 0 c) as [<-|]; lia.
Qed.
Lemma flag_run : forall l s, srunI pm init l s -> flag_inv s.
Proof.
  intros l s R. induction R as [|l s e s' R IH S_]; [|exact (flag_step _ _ _ S_ IH)].
  split; [reflexivity|]. intros j _ H. discriminate H.
Qed.

(* every access of an interleaving, where it stands *)
Lemma acc_of_ev : forall l g i e xs w, srunI pm init l g -> nth_error l i = Some e -> sacc e = Some (xs, w) ->
  exists s s', srunI pm init (firstn i l) s /\ sstep pm s e s' /\ steps pm s' (skipn (S i) l) g /\
    sk e = sp s (sx e) /\ (forall j, j < sk e -> sr g (sx e) j = sr s (sx e) j) /\
    ins pm (sx e) (sk e) (sr g (sx e)) = ins pm (sx e) (sk e) (sr s (sx e)) /\
    icells (ins pm (sx e) (sk e) (sr g (sx e))) = xs.
Proof.
  intros l g i e xs w R E A. destruct (at_pos l g i e R E) as (s & s' & Ra & S_ & St).
  destruct (step_shape_ pm s e s' S_) as (Sk & _).
  destruct (later_regs pm (sx e) s e s' (skipn (S i) l) g pm_wf S_ St eq_refl) as (Low & _ & Ins & _).
  destruct (sacc_step pm s e s' xs w S_ A) as (_ & _ & Ic). rewrite <- Sk in *.
  exists s, s'. split; [exact Ra|]. split; [exact S_|]. split; [exact St|]. split; [first [exact Sk|reflexivity]|].
  split; [exact Low|]. split; [exact Ins|]. rewrite Ins. exact Ic.
Qed.

(* an earlier slot of a context was stepped earlier *)
Lemma earlier : forall l g i e c h, srunI pm init l g -> nth_error l i = Some e -> sx e = c -> h < sk e ->
  exists i' e' s s', i' < i /\ nth_error l i' = Some e' /\ sx e' = c /\ sk e' = h /\
    srunI pm init (firstn i' l) s /\ sstep pm s e' s' /\
    (forall j, j < h -> sr s c j = sr g c j) /\ sr s' c h = sr g c h.
Proof.
  intros l g i e c h R E C L. destruct (at_pos l g i e R E) as (s & s' & Ra & S_ & _).
  destruct (step_shape_ pm s e s' S_) as (Sk & _). rewrite C in Sk.
  destruct (slot_event pm (firstn i l) s c h Ra ltac:(lia)) as (a & e' & b & sx_ & sy & El & R0 & S0 & _ & C0 & P0).
  assert (La : length a < i).
  { apply (f_equal (@length _)) in El. rewrite length_app in El. cbn in El. rewrite length_firstn in El. lia. }
  assert (El2 : l = a ++ e' :: (b ++ skipn i l)).
  { rewrite <- (firstn_skipn i l) at 1. rewrite El, <- app_assoc. reflexivity. }
  assert (N : nth_error l (length a) = Some e').
  { rewrite El2, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (Fa : firstn (length a) l = a).
  { rewrite El2, firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r. reflexivity. }
  destruct (reach_split pm l g a e' (b ++ skipn i l) R El2) as (s1 & s2 & A1 & A2 & _ & A3).
  destruct (step_shape_ pm sx_ e' sy S0) as (K0 & _). rewrite C0, P0 in K0.
  destruct (step_shape_ pm s1 e' s2 A2) as (K1 & _). rewrite C0 in K1.
  destruct (later_regs pm c s1 e' s2 _ g pm_wf A2 A3 C0) as (Low & At & _).
  assert (Ph : sp s1 c = h) by lia. rewrite Ph in Low, At.
  exists (length a), e', s1, s2. rewrite Fa.
  split; [exact La|]. split; [exact N|]. split; [exact C0|]. split; [lia|]. split; [exact A1|]. split; [exact A2|].
  split; [intros j Lj; symmetry; apply Low; exact Lj|symmetry; exact At].
Qed.

(* the events of a context stand in the order of its slots *)
Lemma order_of : forall l g u v eu ev_, srunI pm init l g -> nth_error l u = Some eu -> nth_error l v = Some ev_ ->
  sx eu = sx ev_ -> u < v -> sk eu < sk ev_.
Proof.
  intros l g u v eu ev_ R Nu Nv C L. destruct (at_pos l g v ev_ R Nv) as (z & z' & Rz & Sz & _).
  destruct (step_shape_ pm z ev_ z' Sz) as (Kz & _).
  assert (F : firstn v l = firstn u l ++ eu :: skipn (S u) (firstn v l)).
  { rewrite <- (firstn_skipn u (firstn v l)) at 1. rewrite firstn_firstn. replace (Nat.min u v) with u by lia. f_equal.
    assert (N : nth_error (firstn v l) u = Some eu) by (rewrite nth_error_firstn; destruct (Nat.ltb_spec u v); [exact Nu|lia]).
    clear - N. revert N. generalize (firstn v l). induction u as [|u IH]; intros [|b m] H; try discriminate H.
    - injection H as ->. reflexivity.
    - cbn [skipn]. exact (IH m H). }
  destruct (reach_split pm (firstn v l) z (firstn u l) eu (skipn (S u) (firstn v l)) Rz F) as (y & y' & _ & Sy & _ & St).
  destruct (step_shape_ pm y eu y' Sy) as (Ky & Spy & _).
  destruct (steps_mono pm y' _ z St (sx eu)) as [Le _]. rewrite Spy, Nat.eqb_refl in Le. rewrite Kz, Ky, <- C. lia.
Qed.

Lemma flag_between : forall g c k, (c = 0 /\ k = 3) \/ (c = 1 /\ k mod 3 = 1 /\ seen (sr g 1) k = None) ->
  between_walls pm c (sr g c) k.
Proof.
  intros g0 c0 k0 H0. apply between_guards_walls. revert g0 c0 k0 H0.
  intros g c k [[-> ->]|(-> & Mk & No)].
  - split; [exists 2|exists 4]; (split; [lia|]); (split; [reflexivity|]); intros j J; lia.
  - assert (k <> 0) by (intros ->; discriminate Mk).
    pose proof (Nat.div_mod_eq k 3) as D. rewrite Mk in D.
    split.
    + exists (pred k). split; [lia|]. split; [|intros j J; lia]. rewrite ins1. unfold p1.
      rewrite (seen_none (sr g 1) (pred k) k No) by lia.
      replace (pred k mod 3) with 0; [reflexivity|]. apply Nat.mod_unique with (k / 3); lia.
    + exists (S k). split; [lia|]. split; [|intros j J; lia]. rewrite ins1. unfold p1.
      destruct (seen (sr g 1) (S k)) as [j|] eqn:Se.
      * assert (j = k).
        { destruct (seen_spec _ _ _ Se) as (L & Mj & Rj). destruct (Nat.eq_dec j k) as [|Ne]; [assumption|]. exfalso.
          assert (In j (seq 0 k)) by (apply in_seq; lia). unfold seen in No. pose proof (find_none _ _ No j H0) as Q.
          cbv beta in Q. rewrite Mj, Rj in Q. discriminate Q. }
        subst j. rewrite Nat.eqb_refl. reflexivity.
      * replace (S k mod 3) with 2; [reflexivity|]. apply Nat.mod_unique with (k / 3); lia.
Qed.

(* where each cell is accessed *)
Lemma pm_places : forall c k r x, In x (icells (ins pm c k r)) ->
  (c = 0 /\ k = 0 /\ x = 1) \/ (c = 0 /\ k = 1 /\ x = 0) \/ (c = 0 /\ k = 3 /\ x = 2) \/
  (c = 1 /\ x = 2 /\ k mod 3 = 1 /\ seen r k = None) \/
  (c = 1 /\ x = 0 /\ exists j, seen r k = Some j /\ k = S (S j)).
Proof.
  intros c k r x. destruct c as [|[|c]].
  - rewrite ins0. unfold p0. destruct k as [|[|[|[|[|k]]]]]; cbn; intuition auto.
  - rewrite ins1. unfold p1. destruct (seen r k) as [j|] eqn:Se.
    + destruct (Nat.eqb_spec k (S j)); [intros []|]. destruct (Nat.eqb_spec k (S (S j))) as [E|]; [|intros []].
      cbn. intros [<-|[]]. do 4 right. split; [reflexivity|]. split; [reflexivity|]. exists j. auto.
    + destruct (Nat.eqb_spec (k mod 3) 1) as [E|]; [|intros []]. cbn. intros [<-|[]]. do 3 right. left. auto.
  - rewrite insn by lia. intros [].
Qed.

Theorem pm_race_free : race_free_all pm init.
Proof.
  intros l g R (i & j & e1 & e2 & x & xs1 & xs2 & w1 & w2 & Lij & E1 & E2 & Ne & A1 & A2 & X1 & X2 & Wr & Nb & Ns).
  destruct (acc_of_ev l g i e1 xs1 w1 R E1 A1) as (s1 & s1' & R1 & S1 & _ & K1 & _ & _ & C1).
  destruct (acc_of_ev l g j e2 xs2 w2 R E2 A2) as (s2 & s2' & R2 & S2 & _ & K2 & _ & _ & C2).
  rewrite <- C1 in X1. rewrite <- C2 in X2. apply pm_places in X1, X2.
  (* the data: stored by context 0 at slot 1, loaded by context 1 after the flag *)
  assert (Data : forall a b ea eb, nth_error l a = Some ea -> nth_error l b = Some eb ->
            sx ea = 0 -> sk ea = 1 -> sx eb = 1 -> (exists h, seen (sr g 1) (sk eb) = Some h /\ sk eb = S (S h)) ->
            a < b /\ gsync l a b 0 1).
  { intros a b ea eb Na Nb_ Ca Ka Cb (h & Se & Kb).
    destruct (seen_spec _ _ _ Se) as (Lh & Mh & Rh).
    (* the guard() of context 1 after the poll that read 1 *)
    destruct (earlier l g b eb 1 (S h) R Nb_ Cb ltac:(lia)) as (ig & eg & sg0 & sg1 & Lg & Ng & Cg & Kg & Rg0 & Sg & LowG & _).
    (* the poll *)
    destruct (earlier l g ig eg 1 h R Ng Cg ltac:(lia)) as (ip & ep & sp0 & sp1 & Lp & Np & Cp & Kp & Rp & Sp_ & LowP & AtP).
    assert (Flag : 3 < sp sp0 0).
    { destruct (flag_run _ _ Rp) as [M _]. destruct (step_shape_ pm sp0 ep sp1 Sp_) as (Kq & _). rewrite Cp in Kq.
      assert (Ins : ins pm 1 (sp sp0 1) (sr sp0 1) = ILd ty0 [2] T_).
      { rewrite <- Kq, Kp, ins1. unfold p1. rewrite (seen_ext (sr sp0 1) (sr g 1) h LowP).
        assert (Nn : seen (sr g 1) h = None).
        { destruct (seen (sr g 1) h) as [h9|] eqn:Q; [|reflexivity]. exfalso. destruct (seen_spec _ _ _ Q) as (L9 & _).
          rewrite (seen_first _ _ (sk eb) _ Q) in Se by lia. injection Se as ->. lia. }
        rewrite Nn, Mh. reflexivity. }
      assert (V : sr sp1 1 h = sm sp0 2).
      { destruct Sp_ as [s c i9 Hi Ia Co|s c md xs gd Hi Co|s c md xs gd v Hi Co|s c md xs gd ex nw b9 Hi Co ok|s c f Hi|s c Hi];
          cbn [sx sr sm] in *; subst c; rewrite Ins in Hi.
        - subst i9. discriminate Co.
        - injection Hi as _ <- _. assert (Ph : sp s 1 = h) by lia. rewrite Ph. unfold upd. rewrite !Nat.eqb_refl. reflexivity.
        - discriminate Hi.
        - discriminate Hi.
        - discriminate Hi.
        - discriminate Hi. }
      rewrite AtP, Rh, M in V. destruct (Nat.ltb_spec 3 (sp sp0 0)); [assumption|discriminate]. }
    (* context 0's guard() after its store happened before the poll *)
    destruct (slot_event pm (firstn ip l) sp0 0 3 Rp Flag) as (a3 & e3 & b3 & u & u' & El3 & _ & S3 & _ & C3 & P3).
    assert (I3 : nth_error l (length a3) = Some e3 /\ length a3 < ip /\ sk e3 = 3).
    { assert (L3 : length a3 < ip).
      { apply (f_equal (@length _)) in El3. rewrite length_app, length_firstn in El3. cbn in El3. lia. }
      split; [|split; [exact L3|]].
      - rewrite <- (firstn_skipn ip l), El3, <- app_assoc, nth_error_app2, Nat.sub_diag by lia. reflexivity.
      - destruct (step_shape_ pm u e3 u' S3) as (Q & _). rewrite C3, P3 in Q. exact Q. }
    destruct I3 as (N3 & L3 & K3).
    destruct (earlier l g (length a3) e3 0 2 R N3 C3 ltac:(lia)) as (ig0 & e0 & q0 & q1 & L0 & N0 & C0 & K0 & _ & S0 & _ & _).
    assert (G0 : sg e0 = true).
    { destruct (step_shape_ pm q0 e0 q1 S0) as (Q & _). rewrite C0, K0 in Q.
      destruct S0 as [s c i9 Hi Ia Co|s c md xs gd Hi Co|s c md xs gd v Hi Co|s c md xs gd ex nw b9 Hi Co ok|s c f Hi|s c Hi];
        cbn [sx sg] in *; subst c; rewrite <- Q, ins0 in Hi; cbn in Hi; try discriminate Hi.
      - subst i9. discriminate Ia.
      - unfold isw. rewrite <- Q, ins0. reflexivity. }
    assert (G1 : sg eg = true).
    { destruct (step_shape_ pm sg0 eg sg1 Sg) as (Q & _). rewrite Cg, Kg in Q.
      assert (Ins : ins pm 1 (S h) (sr sg0 1) = IFn FFull).
      { rewrite ins1. unfold p1. rewrite (seen_ext (sr sg0 1) (sr g 1) (S h) LowG).
        rewrite (seen_first (sr g 1) (S h) (S h) h); [|destruct (seen (sr g 1) (S h)) as [h9|] eqn:Q9|lia].
        - rewrite Nat.eqb_refl. reflexivity.
        - destruct (seen_spec _ _ _ Q9) as (L9 & _). rewrite (seen_first _ _ (sk eb) _ Q9) in Se by lia. congruence.
        - exfalso. unfold seen in Q9. assert (In h (seq 0 (S h))) by (apply in_seq; lia).
          pose proof (find_none _ _ Q9 h H) as F. cbv beta in F. rewrite Mh, Rh in F. discriminate F. }
      destruct Sg as [s c i9 Hi Ia Co|s c md xs gd Hi Co|s c md xs gd v Hi Co|s c md xs gd ex nw b9 Hi Co ok|s c f Hi|s c Hi];
        cbn [sx sg] in *; subst c; rewrite <- Q, Ins in Hi; try discriminate Hi.
      - subst i9. discriminate Ia.
      - unfold isw. rewrite <- Q, Ins. reflexivity. }
    (* context 0's store is before its guard() *)
    destruct (earlier l g ig0 e0 0 1 R N0 C0 ltac:(lia)) as (ia & ea' & v0 & v1 & La_ & Na' & Ca' & Ka' & _ & _ & _ & _).
    assert (a = ia).
    { destruct (lt_eq_lt_dec a ia) as [[Q|]|Q]; [|assumption|]; exfalso.
      - pose proof (order_of l g a ia ea ea' R Na Na' ltac:(congruence) Q). lia.
      - pose proof (order_of l g ia a ea' ea R Na' Na ltac:(congruence) Q). lia. }
    subst ia. split; [lia|]. exists ig0, ig, e0, eg. repeat split; auto; lia. }
  (* the pairs that conflict *)
  destruct X1 as [(c1 & k1 & x1)|[(c1 & k1 & x1)|[(c1 & k1 & x1)|[(c1 & x1 & m1 & n1)|(c1 & x1 & h1 & n1 & k1)]]]];
    destruct X2 as [(c2 & k2 & x2)|[(c2 & k2 & x2)|[(c2 & k2 & x2)|[(c2 & x2 & m2 & n2)|(c2 & x2 & h2 & n2 & k2)]]]];
    try congruence.
  - (* data store, data load *)
    assert (Ex : exists h, seen (sr g 1) (sk e2) = Some h /\ sk e2 = S (S h)) by (exists h2; rewrite <- c2 at 1; auto).
    destruct (Data i j e1 e2 E1 E2 c1 k1 c2 Ex) as [_ G]. apply Ns. rewrite c1, c2. exact G.
  - (* flag store, poll *)
    apply Nb. split; apply flag_between; [left; auto|right; rewrite c2 in n2 at 1; auto].
  - (* poll, flag store *)
    apply Nb. split; apply flag_between; [right; rewrite c1 in n1 at 1; auto|left; auto].
  - (* data load, data store: the store came first *)
    assert (Ex : exists h, seen (sr g 1) (sk e1) = Some h /\ sk e1 = S (S h)) by (exists h1; rewrite <- c1 at 1; auto).
    destruct (Data j i e2 e1 E2 E1 c2 k2 c1 Ex) as [Lt_ _]. lia.
Qed.

(* ---------- an execution, complete and not in order ---------- *)
Lemma tm_run : run pm 7 tm.
Proof.
  assert (NC : forall t, satisfiable pm t 7) by (intros t; apply no_cas_satisfiable; exact pm_no_cas).
  set (g0 := mkP 0 (KSt [0] [1]) [] [] [] (opT ty0)).
  assert (R1 : run pm 7 [g0]).
  { refine (runS pm 7 [] g0 (run0 pm 7) _ (NC _)). split; [cbn; lia|]. split; [reflexivity|]. right.
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [intros nu; vm_compute; reflexivity|]. split; [intros nu nu'; vm_compute; reflexivity|].
    split; [intros nu; vm_compute; reflexivity|]. intros nu. change (crel [] (pctx g0) ++ prel g0) with (@nil (rkey * bool)).
    unfold Model.consistent. apply forallb_forall. intros e _. cbn [forallb existsb negb andb]. rewrite orb_true_r.
    destruct (is_cas (ei e)); reflexivity. }
  assert (Step : forall t x, run pm 7 t -> pctx x < 2 -> shape_okb t x = true -> inorder pm t x 7 = true ->
                 nocommit x = true -> run pm 7 (t ++ [x])).
  { intros t x R L Sh Io Nc. apply runS; [exact R| |apply NC]. split; [exact L|]. split; [exact Sh|]. left. auto. }
  change tm with (((((((((((([g0] ++ [mkP 0 (KSt [1] [2]) [] [] [] (opT ty0)]) ++ [mkP 0 (KF FFull) [] [] [] (opT ty0)])
    ++ [mkP 1 (KF FFull) [] [] [] (opT ty0)]) ++ [mkP 1 (KLd [2]) [(2, None)] [] [] (opT ty0)]) ++ [mkP 1 (KF FFull) [] [] [] (opT ty0)])
    ++ [mkP 0 (KSt [2] [1]) [] [] [] (opT ty0)]) ++ [mkP 0 (KF FFull) [] [] [] (opT ty0)]) ++ [mkP 1 (KF FFull) [] [] [] (opT ty0)])
    ++ [mkP 1 (KLd [2]) [(2, Some 6)] [] [] (opT ty0)]) ++ [mkP 1 (KF FFull) [] [] [] (opT ty0)]) ++ [mkP 1 (KLd [0]) [(0, Some 0)] [] [] (opT ty0)])).
  repeat (apply Step; [|cbn; lia|vm_compute; reflexivity|vm_compute; reflexivity|reflexivity]).
  exact R1.
Qed.

Lemma tm_admissible : exists wo, admissible pm 7 tm wo.
Proof.
  set (wo := fun x : cell => match x with 0 => [0] | 1 => [1] | 2 => [6] | _ => [] end).
  exists wo. apply admitted_by; [exact tm_run|vm_compute; reflexivity| |vm_compute; reflexivity].
  intros y N. unfold wo. destruct y as [|[|[|y]]]; try reflexivity; exfalso; apply N; vm_compute; auto.
Qed.

(* its first part is early *)
Lemma tm_early : inorder pm [] (mkP 0 (KSt [0] [1]) [] [] [] (opT ty0)) 7 = false.
Proof. vm_compute. reflexivity. Qed.

(* every context is over at slot 7: the second poll read 1 at slot 4 *)
Lemma tm_ends : ends pm 7 tm.
Proof.
  intros c k L. destruct c as [|[|c]].
  - rewrite ins0. unfold p0. destruct k as [|[|[|[|[|k]]]]]; try reflexivity; lia.
  - rewrite ins1. unfold p1. assert (S7 : seen (actregs pm tm 1 7) 7 = Some 4) by (vm_compute; reflexivity).
    rewrite (seen_first _ 7 k _ S7 L). destruct (Nat.eqb_spec k 5); [lia|]. destruct (Nat.eqb_spec k 6); [lia|reflexivity].
  - apply insn. lia.
Qed.

(* M.2.6.6 and M.2.6.7 apply *)
Lemma pm_symbols : symbols pm (fun _ => True).
Proof. apply all_symbols. reflexivity. Qed.
Lemma tm_calm : calm pm 7 tm.
Proof. apply calmb_calm. vm_compute. reflexivity. Qed.
Theorem pm_applies : exists wo, admissible_text pm (fun _ => True) tm wo /\ as_interleaving_at pm 7 tm wo /\
  exists t' wo', admissible_text pm (fun _ => True) t' wo' /\ (forall n q xs vs l, nth_error t' n = Some q -> pkd q <> KCs xs vs l false) /\
                 (forall y, outmem t' wo' y = outmem tm wo y).
Proof.
  destruct tm_admissible as (wo & Ad). exists wo.
  split; [exact (calm_text pm _ pm_symbols 7 tm wo Ad tm_ends tm_calm)|]. split.
  - exact (race_free_sc_unbounded pm 7 tm wo pm_wf pm_cellful Ad tm_ends pm_race_free).
  - destruct (write_back pm 7 tm wo pm_wf pm_cellful pm_race_free Ad tm_ends) as (t' & wo' & A & Na & En' & Nb & _ & Sm & Io).
    exists t', wo'. split; [|auto]. apply (calm_text pm _ pm_symbols 7 t' wo' A En').
    intros n q H. destruct (Na n q H). auto.
Qed.

(* there is no common bound: for every N some registers leave context 1 polling at N *)
Lemma pm_unbounded : forall N, ~ bounded pm N.
Proof.
  intros N B. specialize (B 1 (S (3 * N)) (fun _ => 0) ltac:(lia)). rewrite ins1 in B. unfold p1 in B.
  assert (No : seen (fun _ => 0) (S (3 * N)) = None).
  { destruct (seen (fun _ => 0) (S (3 * N))) as [j|] eqn:E; [|reflexivity]. destruct (seen_spec _ _ _ E) as (_ & _ & Q). discriminate Q. }
  rewrite No in B. replace (S (3 * N) mod 3) with 1 in B; [discriminate B|]. apply Nat.mod_unique with N; lia.
Qed.

(* ---------- a lock with fences of one property is not race-free in the sense of M.2.6.5 ---------- *)
(* the lock of §8.4 of the specification, one round of its loop, the counter a plain store:
   r = CAS(lock, 0, 1); guard.rl.ws(); if r { count = 1 }; guard.rs.ws(); lock = 0 *)
Definition pl1 : nat -> regs -> instr := fun k r => match k with
  | 0 => ICas ty0 [0] T_ (fun _ => onerep 0) (fun _ => 1)
  | 1 => IFn FLl
  | 2 => IFn FLs
  | 3 => ISt ty0 [1] (fun r => vok (r 0)) (fun _ => 1)
  | 4 => IFn FSs
  | 5 => IFn FLs
  | 6 => ISt ty0 [0] (fun r => vok (r 0)) (fun _ => 0)
  | _ => INop end.
Definition pl : prog := [pl1; pl1].

(* one step each of the lock: what it needs of the state and what it leaves *)
Definition others (c : nat) (s s' : sst) : Prop := forall d, d <> c -> sp s' d = sp s d /\ sr s' d = sr s d.
Lemma others_upd : forall c s f g, (forall d, d <> c -> f d = sp s d) -> (forall d, d <> c -> g d = sr s d) ->
  forall m, others c s (mkSS f g m).
Proof. intros c s f g A B m d N. cbn. auto. Qed.
Lemma pl_ins : forall c k r, c < 2 -> ins pl c k r = pl1 k r.
Proof. intros [|[|c]] k r L; [reflexivity|reflexivity|lia]. Qed.
Lemma pl_cas : forall l s c, srunI pl init l s -> c < 2 -> sp s c = 0 -> sm s 0 = 0 ->
  exists s', srunI pl init (l ++ [mkE c 0 (Some (dd [0], true)) false]) s' /\ sp s' c = 1 /\ vok (sr s' c 0) = true /\
             sm s' 0 = 1 /\ others c s s'.
Proof.
  intros l s c R L P M.
  assert (I : ins pl c (sp s c) (sr s c) = ICas ty0 [0] T_ (fun _ => onerep 0) (fun _ => 1)) by (rewrite P, pl_ins by exact L; reflexivity).
  pose proof (ss_cas pl s c _ _ _ _ _ true I eq_refl) as S_. cbv zeta in S_. rewrite P in S_.
  change (dd [0]) with [0] in *. cbn [map enc] in S_. rewrite M in S_. cbn [Nat.eqb andb] in S_.
  eexists. split; [exact (sriS _ _ _ _ _ _ R S_)|]. cbn [sp sr sm]. unfold upd, mupd. rewrite !Nat.eqb_refl, vok_vd.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  apply others_upd; intros d N; destruct (Nat.eqb_spec d c); congruence.
Qed.
(* there is no guard() in it *)
Lemma pl_isw : forall c r k, isw pl c r k = false.
Proof.
  intros c r k. unfold isw.
  assert (NoG : ins pl c k r <> IFn FFull /\ ins pl c k r <> IFn FSl).
  { unfold ins, code. destruct c as [|[|[|c]]]; destruct k as [|[|[|[|[|[|[|k]]]]]]]; cbn; split; discriminate. }
  destruct NoG as [N1 N2]. destruct (ins pl c k r) as [| | |[]|]; try reflexivity; congruence.
Qed.
Lemma pl_fn : forall l s c k f, srunI pl init l s -> c < 2 -> sp s c = k -> pl1 k (sr s c) = IFn f -> f <> FFull ->
  exists s', srunI pl init (l ++ [mkE c k None false]) s' /\ sp s' c = S k /\ sr s' c = sr s c /\ sm s' 0 = sm s 0 /\
             others c s s'.
Proof.
  intros l s c k f R L P I Nf.
  assert (I9 : ins pl c (sp s c) (sr s c) = IFn f) by (rewrite P, pl_ins by exact L; exact I).
  pose proof (ss_fn pl s c f I9) as S_. rewrite P in S_.
  rewrite pl_isw in S_.
  eexists. split; [exact (sriS _ _ _ _ _ _ R S_)|]. cbn [sp sr sm]. unfold upd. rewrite Nat.eqb_refl.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  apply others_upd; intros d N; [destruct (Nat.eqb_spec d c); congruence|reflexivity].
Qed.
Lemma pl_st : forall l s c k x v, srunI pl init l s -> c < 2 -> sp s c = k -> vok (sr s c 0) = true ->
  pl1 k (sr s c) = ISt ty0 [x] (fun r => vok (r 0)) (fun _ => v) ->
  exists s', srunI pl init (l ++ [mkE c k (Some (dd [x], true)) false]) s' /\ sp s' c = S k /\ sr s' c = sr s c /\
             sm s' 0 = (if x =? 0 then v else sm s 0) /\ others c s s'.
Proof.
  intros l s c k x v R L P Ok I.
  assert (I9 : ins pl c (sp s c) (sr s c) = ISt ty0 [x] (fun r => vok (r 0)) (fun _ => v)) by (rewrite P, pl_ins by exact L; exact I).
  pose proof (ss_st pl s c _ _ _ _ I9 Ok) as S_. rewrite P in S_.
  eexists. split; [exact (sriS _ _ _ _ _ _ R S_)|]. cbn [sp sr sm]. unfold upd. rewrite Nat.eqb_refl.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - change (dd [x]) with [x]. unfold mupd. cbn [existsb length projs cval]. rewrite orb_false_r, (Nat.eqb_sym 0 x).
    destruct (Nat.eqb_spec x 0) as [->|]; reflexivity.
  - apply others_upd; intros d N; [destruct (Nat.eqb_spec d c); congruence|reflexivity].
Qed.

Theorem pl_racy : ~ race_free_all pl init.
Proof.
  intros F.
  (* context 0 through, then context 1 as far as its store: it has taken the lock context 0 released *)
  destruct (pl_cas [] (ssinit_of init) 0 (sri0 _ _) ltac:(lia) eq_refl eq_refl) as (s1 & R1 & P1 & V1 & M1 & O1).
  rename P1 into P1_.
  destruct (pl_fn _ s1 0 1 FLl R1 ltac:(lia) P1_ eq_refl ltac:(discriminate)) as (s2 & R2 & P2_ & G2 & M2 & O2).
  destruct (pl_fn _ s2 0 2 FLs R2 ltac:(lia) P2_ eq_refl ltac:(discriminate)) as (s3 & R3 & P3_ & G3 & M3 & O3).
  destruct (pl_st _ s3 0 3 1 1 R3 ltac:(lia) P3_ ltac:(rewrite G3, G2; exact V1) eq_refl) as (s4 & R4 & P4_ & G4 & M4 & O4).
  destruct (pl_fn _ s4 0 4 FSs R4 ltac:(lia) P4_ eq_refl ltac:(discriminate)) as (s5 & R5 & P5_ & G5 & M5 & O5).
  destruct (pl_fn _ s5 0 5 FLs R5 ltac:(lia) P5_ eq_refl ltac:(discriminate)) as (s6 & R6 & P6_ & G6 & M6 & O6).
  destruct (pl_st _ s6 0 6 0 0 R6 ltac:(lia) P6_ ltac:(rewrite G6, G5, G4, G3, G2; exact V1) eq_refl) as (s7 & R7 & P7_ & G7 & M7 & O7).
  assert (P10 : sp s7 1 = 0).
  { rewrite (proj1 (O7 1 ltac:(lia))), (proj1 (O6 1 ltac:(lia))), (proj1 (O5 1 ltac:(lia))), (proj1 (O4 1 ltac:(lia))),
      (proj1 (O3 1 ltac:(lia))), (proj1 (O2 1 ltac:(lia))), (proj1 (O1 1 ltac:(lia))). reflexivity. }
  cbn [Nat.eqb] in M7.
  destruct (pl_cas _ s7 1 R7 ltac:(lia) P10 M7) as (s8 & R8 & P8_ & V8 & M8 & O8).
  destruct (pl_fn _ s8 1 1 FLl R8 ltac:(lia) P8_ eq_refl ltac:(discriminate)) as (s9 & R9 & P9_ & G9 & M9 & O9).
  destruct (pl_fn _ s9 1 2 FLs R9 ltac:(lia) P9_ eq_refl ltac:(discriminate)) as (s10 & R10 & P10_ & G10 & M10_ & O10_).
  destruct (pl_st _ s10 1 3 1 1 R10 ltac:(lia) P10_ ltac:(rewrite G10, G9; exact V8) eq_refl) as (s11 & R11 & _).
  cbn [app] in R11. refine (F _ _ R11 _).
  exists 3, 10. do 2 eexists. exists 1, (dd [1]), (dd [1]), true, true.
  split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; lia|]. split; [reflexivity|].
  split; [reflexivity|]. split; [left; reflexivity|]. split; [left; reflexivity|]. split; [reflexivity|].
  (* there is no guard(): nothing stands between two, and nothing is ordered *)
  split.
  - intros [[(i & _ & G & _) _] _]. rewrite pl_isw in G. discriminate G.
  - intros (i1 & j1 & f1 & f2 & _ & _ & _ & N1 & _ & G1 & _).
    assert (All : forall e, In e [mkE 0 0 (Some (dd [0], true)) false; mkE 0 1 None false; mkE 0 2 None false;
        mkE 0 3 (Some (dd [1], true)) false; mkE 0 4 None false; mkE 0 5 None false; mkE 0 6 (Some (dd [0], true)) false;
        mkE 1 0 (Some (dd [0], true)) false; mkE 1 1 None false; mkE 1 2 None false;
        mkE 1 3 (Some (dd [1], true)) false] -> sg e = false).
    { intros e H. cbn [In] in H. repeat (destruct H as [<-|H]; [reflexivity|]). destruct H. }
    apply nth_error_In in N1. rewrite (All _ N1) in G1. discriminate G1.
Qed.
