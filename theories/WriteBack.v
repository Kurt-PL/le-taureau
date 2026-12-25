(* M.2.6.7.  An interleaving, performed part by part in its order, is an admissible execution in which
   no failing joint access has a store part; with M.2.6.6 (Unbounded.v), every admissible execution of
   a race-free programme has one without such a store part and with the same registers and storage. *)
From Stdlib Require Import List Arith Lia Bool Relations Sorted Permutation.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Values Fenced Persistence GuardOrder RunWalk Replay RaceFreeSkeleton ConflictOrder ReplayOrder ReplayOrderExtended RunsRace RunInvariant WalkBelowStop SlotInduction WalkToRun JointOutcomes LoadObservation Unbounded.
Import ListNotations.

Section Seq.
Context {Ini : Init}.

Definition writes (x : cell) (q : part) : bool := memn x (wcells (pkd q)).
Fixpoint lastw_from (i : nat) (t : trace) (x : cell) (acc : option nat) : option nat :=
  match t with
  | [] => acc
  | q :: t' => lastw_from (S i) t' x (if writes x q then Some i else acc)
  end.
Definition lastw (t : trace) (x : cell) : option nat := lastw_from 0 t x None.
Definition val (t : trace) (x : cell) : val := match lastw t x with None => init x | Some w => wval t w x end.

Lemma lastw_from_app : forall t i x a q, lastw_from i (t ++ [q]) x a =
  if writes x q then Some (i + length t) else lastw_from i t x a.
Proof.
  induction t as [|b t IH]; intros i x a q; cbn [app lastw_from length].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. replace (i + S (length t)) with (S i + length t) by lia. reflexivity.
Qed.
Lemma lastw_snoc : forall t q x, lastw (t ++ [q]) x = if writes x q then Some (length t) else lastw t x.
Proof. intros. unfold lastw. rewrite lastw_from_app. reflexivity. Qed.
Lemma lastw_spec : forall t x w, lastw t x = Some w ->
  exists q, nth_error t w = Some q /\ writes x q = true /\
            forall w' q', w < w' -> nth_error t w' = Some q' -> writes x q' = false.
Proof.
  intros t x. induction t as [|q t IH] using rev_ind; intros w H; [discriminate|].
  rewrite lastw_snoc in H. destruct (writes x q) eqn:E.
  - injection H as <-. exists q. rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|]. split; [exact E|].
    intros w' q' L N'. assert (w' < length (t ++ [q])) by (apply nth_error_Some; congruence).
    rewrite length_app in H. cbn in H. lia.
  - destruct (IH w H) as (q0 & A & B & C). exists q0.
    assert (w < length t) by (apply nth_error_Some; congruence).
    rewrite nth_error_app1 by assumption. split; [exact A|]. split; [exact B|].
    intros w' q' L N'. destruct (lt_dec w' (length t)) as [Lw|Lw].
    + rewrite nth_error_app1 in N' by exact Lw. exact (C w' q' L N').
    + rewrite nth_error_app2 in N' by lia. destruct (w' - length t) as [|d]; [|destruct d; discriminate].
      injection N' as <-. exact E.
Qed.
Lemma lastw_none : forall t x, lastw t x = None -> forall w q, nth_error t w = Some q -> writes x q = false.
Proof.
  intros t x. induction t as [|q t IH] using rev_ind; intros H w q' N'; [destruct w; discriminate|].
  rewrite lastw_snoc in H. destruct (writes x q) eqn:E; [discriminate|].
  destruct (lt_dec w (length t)) as [Lw|Lw].
  - rewrite nth_error_app1 in N' by exact Lw. exact (IH H w q' N').
  - rewrite nth_error_app2 in N' by lia. destruct (w - length t) as [|d]; [|destruct d; discriminate].
    injection N' as <-. exact E.
Qed.
Lemma lastw_lt : forall t x w, lastw t x = Some w -> w < length t.
Proof. intros t x w H. destruct (lastw_spec t x w H) as (q & A & _). apply nth_error_Some. congruence. Qed.

Lemma wval_app : forall t r w x, w < length t -> wval (t ++ r) w x = wval t w x.
Proof. intros. unfold wval. rewrite nth_error_app1 by assumption. reflexivity. Qed.
Definition obs_at (t : trace) (xs : list cell) : list (cell * option wid) := map (fun x => (x, lastw t x)) xs.
Lemma obsat_obs : forall t xs x, In x xs -> obsat (obs_at t xs) x = lastw t x.
Proof.
  intros t xs x. unfold obs_at. induction xs as [|a xs IH]; intros I; [destruct I|]. cbn [map obsat].
  destruct (Nat.eqb_spec x a) as [->|Ne]; [reflexivity|]. destruct I as [->|I]; [congruence|]. exact (IH I).
Qed.
(* what a load appended to t and performed there observes *)
Lemma osym_obs : forall t xs r, map (osym (t ++ r) (obs_at t xs)) xs = map (val t) xs.
Proof.
  intros t xs r. apply map_ext_in. intros x I. unfold osym, val. rewrite obsat_obs by exact I.
  destruct (lastw t x) as [w|] eqn:L; [|reflexivity]. apply wval_app. exact (lastw_lt t x w L).
Qed.
Lemma obs_ok_at : forall t xs, obs_okb t xs (obs_at t xs) = true.
Proof.
  intros t xs. unfold obs_okb, obs_at. apply andb_true_iff. split.
  - rewrite map_map. cbn. rewrite map_id. apply lst_refl.
  - apply forallb_forall. intros xw I. apply in_map_iff in I. destruct I as (x & <- & _). cbn [snd fst].
    destruct (lastw t x) as [w|] eqn:L; [|reflexivity]. destruct (lastw_spec t x w L) as (q & A & B & _).
    rewrite A. exact B.
Qed.

(* ---------- a part that no one else can receive ---------- *)
Definition own_ (t : trace) (c : nat) (n : nat) : Prop := exists q, nth_error t n = Some q /\ pctx q = c.
Lemma take_new : forall t q c s used, pctx q = c -> samesig (psig q) s = true ->
  (forall n, own_ t c n -> In n used) -> ~ In (length t) used -> take (t ++ [q]) c s used = Some (length t).
Proof.
  intros t q c s used Cq Sg All Nu. unfold take.
  assert (G : forall l pre i m, t = pre ++ l -> i = length pre ->
              takepart m c s used i (l ++ [q]) = Some (i + length l)).
  { induction l as [|a l IH]; intros pre i m E Ei; cbn [app takepart length].
    - rewrite Cq, Nat.eqb_refl, Sg. destruct (memn i used) eqn:M.
      + exfalso. apply Nu. apply memn_in in M. rewrite Ei in M. rewrite E, app_nil_r. exact M.
      + cbn [andb negb]. f_equal. lia.
    - assert (Ha : nth_error t i = Some a).
      { rewrite E, nth_error_app2 by lia. rewrite Ei, Nat.sub_diag. reflexivity. }
      assert (F : (pctx a =? c) && samesig (psig a) s && negb (memn i used) = false).
      { destruct (Nat.eqb_spec (pctx a) c) as [Ea|]; [|reflexivity].
        assert (In i used) by (apply All; exists a; auto). apply memn_in in H. rewrite H, andb_false_r. reflexivity. }
      rewrite F. rewrite (IH (pre ++ [a]) (S i) m).
      + f_equal. lia.
      + rewrite E, <- app_assoc. reflexivity.
      + rewrite length_app. cbn. lia. }
  exact (G t [] 0 (t ++ [q]) eq_refl eq_refl).
Qed.

(* ---------- what is known after n parts names parts before n ---------- *)
Definition lt_all (n : nat) (s : set) : Prop := Forall (fun w => w < n) s.
Record kbelow (n : nat) (K : know) : Prop := {
  kb_held : forall c, lt_all n (held K c); kb_conv : forall c, lt_all n (conv K c);
  kb_bnd : forall c, lt_all n (bnd K c); kb_lbnd : forall c, lt_all n (lbnd K c);
  kb_pub : lt_all n (pub K); kb_wconv : Forall (lt_all n) (wconv K);
  kb_lenB : length (atB K) = n; kb_lenL : length (atLB K) = n;
  kb_lenS : length (atSB K) = n; kb_atSB : forall i s, nth_error (atSB K) i = Some s -> lt_all i s;
  kb_atB : forall i s, nth_error (atB K) i = Some s -> lt_all i s;
  kb_atLB : forall i s, nth_error (atLB K) i = Some s -> lt_all i s }.

Lemma lt_up : forall n m s, n <= m -> lt_all n s -> lt_all m s.
Proof. intros n m s L H. eapply Forall_impl; [|exact H]. cbn. intros. lia. Qed.
Lemma lt_add : forall n a b, lt_all n a -> lt_all n b -> lt_all n (add a b).
Proof. intros n a b. apply add_F. Qed.
Lemma lt_filter : forall n f s, lt_all n s -> lt_all n (filter f s).
Proof. intros n f s H. unfold lt_all in *. rewrite Forall_forall in *. intros x I. apply filter_In in I. apply H, I. Qed.
Lemma lt_made : forall t c n, lt_all n (made t c n).
Proof.
  intros t c n. unfold lt_all, made. rewrite Forall_forall. intros x I. apply filter_In in I. destruct I as [I _].
  apply in_seq in I. lia.
Qed.
Lemma lt_upd : forall n (f : nat -> set) c v, (forall c', lt_all n (f c')) -> lt_all n v -> forall c', lt_all n (upd f c v c').
Proof. intros n f c v H V c'. unfold upd. destruct (Nat.eqb_spec c' c); auto. Qed.
Lemma lt_nth : forall n (l : list set) i, Forall (lt_all n) l -> lt_all n (nth i l []).
Proof.
  intros n l i H. destruct (lt_dec i (length l)) as [L|L].
  - rewrite Forall_forall in H. apply H. apply nth_In. exact L.
  - rewrite nth_overflow by lia. constructor.
Qed.
Lemma nth_snoc_below : forall (l : list set) s n i v, length l = n ->
  (forall j w, nth_error l j = Some w -> lt_all j w) -> lt_all n s -> nth_error (l ++ [s]) i = Some v -> lt_all i v.
Proof.
  intros l s n i v Le H Hs E. destruct (lt_dec i n) as [L|L].
  - rewrite nth_error_app1 in E by lia. exact (H i v E).
  - rewrite nth_error_app2 in E by lia. destruct (i - length l) as [|d] eqn:D; [|destruct d; discriminate].
    injection E as <-. replace i with n by lia. exact Hs.
Qed.

Lemma kstep_below : forall t n K q, nth_error t n = Some q -> (forall y w, obsat (pobs q) y = Some w \/ In (y, Some w) (pobs q) -> w < n) ->
  match pkd q with KCs _ _ _ ok => ok = true | _ => True end ->   (* no store back here *)
  kbelow n K -> kbelow (S n) (kstep t K n).
Proof.
  intros t n K q Hq Ob Ns H. destruct H as [Hh Hc Hb Hl Hp Hw LB LL LS AS AB AL].
  assert (U : forall s, lt_all n s -> lt_all (S n) s) by (intros s; apply lt_up; lia).
  assert (Hw' : Forall (lt_all (S n)) (wconv K)) by (eapply Forall_impl; [|exact Hw]; cbn; intros; apply U; assumption).
  unfold kstep. rewrite Hq. set (c := pctx q). cbv zeta.
  assert (AB' : forall i s, nth_error (atB K ++ [bnd K c]) i = Some s -> lt_all i s)
    by (intros i s; apply (nth_snoc_below _ _ n); auto).
  assert (AL' : forall i s, nth_error (atLB K ++ [lbnd K c]) i = Some s -> lt_all i s)
    by (intros i s; apply (nth_snoc_below _ _ n); auto).
  assert (LB' : length (atB K ++ [bnd K c]) = S n) by (rewrite length_app; cbn; lia).
  assert (LL' : length (atLB K ++ [lbnd K c]) = S n) by (rewrite length_app; cbn; lia).
  assert (LS' : length (atSB K ++ [conv K c]) = S n) by (rewrite length_app; cbn; lia).
  assert (AS' : forall i s, nth_error (atSB K ++ [conv K c]) i = Some s -> lt_all i s)
    by (intros i s; apply (nth_snoc_below _ _ n); auto).
  assert (Now : lt_all (S n) [n]) by (constructor; [lia|constructor]).
  assert (Emp : forall w, Forall (lt_all (S n)) w -> Forall (lt_all (S n)) (w ++ [[]])).
  { intros w F. apply Forall_app. split; [exact F|]. constructor; constructor. }
  assert (Got : lt_all (S n) (flat_map (fun xw => match snd xw with Some w => w :: nth w (wconv K) [] | None => [] end) (pobs q))).
  { unfold lt_all. apply Forall_forall. intros x I. apply in_flat_map in I. destruct I as ([y [w|]] & I9 & Ix); cbn [snd] in Ix; [|destruct Ix].
    pose proof (Ob y w (or_intror I9)) as Lw. destruct Ix as [<-|Ix]; [lia|].
    assert (F : lt_all (S n) (nth w (wconv K) [])) by (apply lt_nth; exact Hw').
    unfold lt_all in F. rewrite Forall_forall in F. exact (F x Ix). }
  assert (Made : forall c0, lt_all (S n) (made t c0 n)) by (intros; apply U, lt_made).
  destruct (pkd q) as [xs|xs vs|xs wl|xs vs l ok|f] eqn:Ek; try subst ok; cbn [repeated].
  - constructor; cbn [held conv bnd lbnd pub wconv atB atLB atSB]; auto using lt_upd, lt_add.
  - constructor; cbn [held conv bnd lbnd pub wconv atB atLB atSB]; auto using lt_upd, lt_add.
    all: try (apply Forall_app; split; [exact Hw'|]; constructor; [apply lt_add; [apply lt_add; auto|constructor]|constructor]);
      try (apply lt_upd; [auto|apply lt_add; auto]).
  - constructor; cbn [held conv bnd lbnd pub wconv atB atLB atSB]; auto using lt_upd, lt_add.
  - constructor; cbn [held conv bnd lbnd pub wconv atB atLB atSB]; auto using lt_upd, lt_add.
    all: try (apply Forall_app; split; [exact Hw'|]; constructor; [apply lt_add; [apply lt_add; auto|constructor]|constructor]);
      try (apply lt_upd; [auto|apply lt_add; auto]).
  - destruct f; unfold prop1, guardk; cbv zeta; constructor; cbn [held conv bnd lbnd pub wconv atB atLB atSB];
      auto 10 using lt_upd, lt_add, lt_filter.
Qed.
Lemma knows_below : forall t, (forall n q, nth_error t n = Some q -> forall y w, obsat (pobs q) y = Some w \/ In (y, Some w) (pobs q) -> w < n) ->
  (forall n q, nth_error t n = Some q -> match pkd q with KCs _ _ _ ok => ok = true | _ => True end) ->
  kbelow (length t) (knows t).
Proof.
  intros t Ob Ns. unfold knows.
  assert (G : forall n, n <= length t -> kbelow n (fold_left (kstep t) (seq 0 n) Model.k0)).
  { induction n as [|n IH]; intros L.
    - constructor; cbn; try (intros; constructor); try reflexivity; intros [|i] s H; discriminate.
    - rewrite seq_S, fold_left_app. cbn [fold_left plus].
      destruct (nth_error t n) as [q|] eqn:E; [|apply nth_error_None in E; lia].
      apply (kstep_below t n _ q E (Ob n q E) (Ns n q E)). apply IH. lia. }
  apply G. lia.
Qed.
End Seq.

(* ---------- the interleaving, part by part ---------- *)
Section Build.
Context {Ini : Init}.
Variables (p : prog) (N : nat).
Hypotheses (W : wf p) (Cf : cellful p).

Definition V (t : trace) (c n : nat) : wstate := wrun p c t [] [] true nuact n.

(* an evaluation and the parts it has in t *)
Definition holds (t : trace) (c : nat) (e : ev) : Prop :=
  match ei e with
  | ILd _ _ _ => exists l o, elp e = Some l /\ esp e = None /\ nth_error t l = Some (mkP c (KLd (icells (ei e))) o [] [] (opT (tyof (ei e)))) /\
                   o = obs_at (firstn l t) (icells (ei e))
  | ISt _ _ _ _ => exists s, elp e = None /\ esp e = Some s /\
                   nth_error t s = Some (mkP c (KSt (icells (ei e)) (evs e)) [] [] [] (opT (tyof (ei e))))
  | ICas _ _ _ _ _ => exists l o, elp e = Some l /\ nth_error t l = Some (mkP c (KCl (icells (ei e)) (eok e)) o [] [] (opT (tyof (ei e)))) /\
                   o = obs_at (firstn l t) (icells (ei e)) /\ esym e = map (val (firstn l t)) (icells (ei e)) /\
                   (if eok e then fits_exp (eexp e) (esym e) = true /\ esp e = Some (S l) /\
                        nth_error t (S l) = Some (mkP c (KCs (icells (ei e)) (evs e) l true) [] [] [] (mkO (tyof (ei e)) (eexp e)))
                    else esp e = None)
  | IFn f => exists s, elp e = None /\ esp e = Some s /\ nth_error t s = Some (mkP c (KF f) [] [] [] (opT ty0))
  | INop => False
  end.

Definition ordered_parts (l : list ev) : Prop :=
  forall e1 e2 n1 n2, In e1 l -> In e2 l -> eslot e1 < eslot e2 -> In n1 (parts_of e1) -> In n2 (parts_of e2) -> n1 < n2.

Record ctx_ok (s : sst) (t : trace) (c : nat) : Prop := {
  co_le : sp s c <= N;
  co_regs : forall j, rg_ (V t c (sp s c)) j = sr s c j;
  co_zero : forall j, sp s c <= j -> sr s c j = 0;
  co_used : forall n, In n (used_ (V t c (sp s c))) <-> own_ t c n;
  co_holds : forall e, In e (outs (V t c (sp s c))) -> holds t c e;
  co_order : ordered_parts (outs (V t c (sp s c))) }.

(* every part was of the first evaluation not complete when it happened *)
Definition all_ord (t : trace) : Prop :=
  forall n q, nth_error t n = Some q -> inorder p (firstn n t) q N = true.
Lemma ord_snoc : forall t q, all_ord t -> inorder p t q N = true -> all_ord (t ++ [q]).
Proof.
  intros t q A I n y H. destruct (lt_dec n (length t)) as [L|L].
  - rewrite nth_error_app1 in H by exact L. rewrite firstn_app. replace (n - length t) with 0 by lia.
    rewrite firstn_O, app_nil_r. exact (A n y H).
  - rewrite nth_error_app2 in H by lia. destruct (n - length t) as [|d] eqn:D; [|destruct d; discriminate].
    injection H as <-. rewrite firstn_app, D, firstn_O, app_nil_r, firstn_all2 by lia. exact I.
Qed.

Record Inv (s : sst) (t : trace) : Prop := {
  inv_run : run p N t;
  inv_ctx : forall c, c < length p -> ctx_ok s t c;
  inv_mem : forall x, sm s x = val t x;
  inv_plain : forall n q, nth_error t n = Some q ->
    pctx q < length p /\ pcnt q = [] /\ prel q = [] /\
    (forall y w, obsat (pobs q) y = Some w \/ In (y, Some w) (pobs q) -> w < n) /\
    match pkd q with KCs _ _ l ok => ok = true /\ n = S l | _ => True end;
  inv_ord : all_ord t }.

Lemma plain_crel : forall t c, (forall n q, nth_error t n = Some q -> prel q = []) -> crel t c = [].
Proof.
  intros t c. unfold crel. induction t as [|a t IH]; intros H; [reflexivity|]. cbn [flat_map].
  rewrite (H 0 a eq_refl). destruct (pctx a =? c); cbn [app]; apply IH; intros n q; apply (H (S n)).
Qed.

Lemma plain_ccnt : forall t c, (forall n q, nth_error t n = Some q -> pcnt q = []) -> ccnt t c = [].
Proof.
  intros t c. unfold ccnt. induction t as [|a t IH]; intros H; [reflexivity|]. cbn [flat_map].
  rewrite (H 0 a eq_refl). destruct (pctx a =? c); cbn [app]; apply IH; intros n q; apply (H (S n)).
Qed.
Lemma holds_parts : forall t c e n, holds t c e -> In n (parts_of e) -> own_ t c n.
Proof.
  intros t c e n H I. unfold holds in H. unfold parts_of in I. unfold own_.
  destruct (ei e) as [md xs g|md xs g v|md xs g ex nw|f|]; [| | | |destruct H].
  - destruct H as (l & o & El & Es & A & _). rewrite El, Es in I. destruct I as [<-|[]]. eauto.
  - destruct H as (s & El & Es & A). rewrite El, Es in I. destruct I as [<-|[]]. eauto.
  - destruct H as (l & o & El & A & _ & _ & B). rewrite El in I. destruct (eok e).
    + destruct B as (_ & Es & B). rewrite Es in I. destruct I as [<-|[<-|[]]]; eauto.
    + rewrite B in I. destruct I as [<-|[]]. eauto.
  - destruct H as (s & El & Es & A). rewrite El, Es in I. destruct I as [<-|[]]. eauto.
Qed.
Lemma holds_app : forall t r c e, holds t c e -> holds (t ++ r) c e.
Proof.
  intros t r c e H.
  assert (K : forall n q, nth_error t n = Some q -> nth_error (t ++ r) n = Some q /\ firstn n (t ++ r) = firstn n t).
  { intros n q A. assert (n < length t) by (apply nth_error_Some; congruence).
    rewrite nth_error_app1 by assumption. split; [exact A|]. rewrite firstn_app.
    replace (n - length t) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. }
  unfold holds in *. destruct (ei e) as [md xs g|md xs g v|md xs g ex nw|f|]; [| | | |exact H].
  - destruct H as (l & o & El & Es & A & B). destruct (K _ _ A) as [A' F]. exists l, o. rewrite F. auto.
  - destruct H as (s & El & Es & A). destruct (K _ _ A) as [A' _]. exists s. auto.
  - destruct H as (l & o & El & A & B & C & D). destruct (K _ _ A) as [A' F]. exists l, o. rewrite F.
    split; [exact El|]. split; [exact A'|]. split; [exact B|]. split; [exact C|]. destruct (eok e); [|exact D].
    destruct D as (D1 & D2 & D3). destruct (K _ _ D3) as [D3' _]. auto.
  - destruct H as (s & El & Es & A). destruct (K _ _ A) as [A' _]. exists s. auto.
Qed.
Lemma holds_complete : forall t c e, holds t c e -> complete t e = true.
Proof.
  intros t c e H. unfold holds in H. unfold complete.
  destruct (ei e) as [md xs g|md xs g v|md xs g ex nw|f|]; [| | | |destruct H].
  - destruct H as (l & o & -> & _). reflexivity.
  - destruct H as (s & _ & -> & _). reflexivity.
  - destruct H as (l & o & -> & A & _ & _ & B). unfold partwill. rewrite A. cbn [pkd]. destruct (eok e).
    + destruct B as (_ & -> & _). reflexivity.
    + cbn [negb]. apply orb_true_r.
  - destruct H as (s & _ & -> & _). reflexivity.
Qed.

Lemma outs_grow : forall t c n m, n <= m -> exists l, outs (V t c m) = l ++ outs (V t c n).
Proof. intros t c n m L. destruct (outs_ext p c t n m L) as (l & E & _). exists l. exact E. Qed.

(* a context whose evaluations are all complete walks the same after more parts *)
Lemma walk_stable : forall s t r c, run p N (t ++ r) -> ctx_ok s t c ->
  rg_ (V (t ++ r) c (sp s c)) = rg_ (V t c (sp s c)) /\
  used_ (V (t ++ r) c (sp s c)) = used_ (V t c (sp s c)) /\
  outs (V (t ++ r) c (sp s c)) = outs (V t c (sp s c)).
Proof.
  intros s t r c R C.
  assert (Pt : forall s0 y xs vs l ok, nth_error (t ++ r) s0 = Some y -> pkd y = KCs xs vs l ok -> partwill (t ++ r) l = true)
    by (intros s0 y xs vs l ok H K; exact (run_partwill p N _ R s0 y xs vs l ok H K)).
  assert (Cm : forall h e, h < sp s c -> outs (wrun p c t [] [] true nuact (S h)) = e :: outs (wrun p c t [] [] true nuact h) ->
               complete t e = true).
  { intros h e Lh E. apply (holds_complete t c). apply (co_holds _ _ _ C).
    destruct (outs_grow t c (S h) (sp s c) ltac:(lia)) as (l & ->). apply in_or_app. right.
    unfold V. rewrite E. left. reflexivity. }
  pose proof (align p c t r [] [] true nuact (sp s c) Pt Cm ltac:(intros; reflexivity)) as [_ A].
  apply A; [|lia]. intros l y w H. unfold partobs in H. destruct (nth_error t l) as [q|] eqn:E; [|discriminate H].
  destruct (run_obs p N t (run_prefix p N t r R) l q y w E H) as (B & _).
  assert (l < length t) by (apply nth_error_Some; congruence). lia.
Qed.

(* the other contexts are not touched by parts of c *)
Lemma ctx_other : forall s s' t r c, run p N (t ++ r) -> ctx_ok s t c ->
  (forall q, In q r -> pctx q <> c) -> sp s' c = sp s c -> sr s' c = sr s c -> ctx_ok s' (t ++ r) c.
Proof.
  intros s s' t r c R C Or Ep Er. destruct (walk_stable s t r c R C) as (Rg & Us & Os).
  constructor; rewrite ?Ep, ?Er.
  - exact (co_le _ _ _ C).
  - intros j. rewrite Rg. exact (co_regs _ _ _ C j).
  - exact (co_zero _ _ _ C).
  - intros n. rewrite Us, (co_used _ _ _ C). unfold own_. split.
    + intros (q & A & B). exists q. rewrite nth_error_app1 by (apply nth_error_Some; congruence). auto.
    + intros (q & A & B). destruct (lt_dec n (length t)) as [L|L].
      * rewrite nth_error_app1 in A by exact L. eauto.
      * rewrite nth_error_app2 in A by lia. apply nth_error_In in A. destruct (Or q A B).
  - intros e. rewrite Os. intros I. apply holds_app. exact (co_holds _ _ _ C e I).
  - rewrite Os. exact (co_order _ _ _ C).
Qed.

(* where every part was in order, no part is early *)
Lemma run_add : forall t q e c k, run p N t -> (forall n q0, nth_error t n = Some q0 -> prel q0 = []) ->
  pctx q = c -> c < length p -> shape_okb t q = true -> pcnt q = [] -> prel q = [] ->
  k < N -> outs (V t c (S k)) = e :: outs (V t c k) -> (forall e0, In e0 (outs (V t c k)) -> complete t e0 = true) ->
  complete t e = false ->
  match pkd q with
  | KCs xs vs l ok => is_cas (ei e) && match elp e with Some l' => Nat.eqb l l' | None => false end
                      && negb (isSome (esp e)) && lst_eqb (icells (ei e)) xs
                      && lst_eqb vs (if ok then evs e else esym e)
                      && partwill t l && (negb ok || fits_exp (eexp e) (esym e))
                      && sameops (pkd q) (pop q) e = true
  | _ => lacks (psig q) e = true
  end ->
  run p N (t ++ [q]) /\ inorder p t q N = true.
Proof.
  intros t q e c k R Pl Cq Lc Sh Cn Rl Lk E Cm Ni Lx.
  assert (Io : inorder p t q N = true).
  { unfold inorder. rewrite Cq.
    assert (F : find (fun e0 => negb (complete t e0)) (actual p t c N) = Some e).
    { unfold actual, perform. change (snd (wrun p c t [] [] true nuact N)) with (outs (V t c N)).
      destruct (outs_grow t c (S k) N ltac:(lia)) as (l & ->). rewrite E, rev_app_distr. cbn [rev].
      rewrite <- app_assoc. cbn [app].
      assert (G : forall a b, (forall x, In x a -> complete t x = true) ->
                  find (fun e0 => negb (complete t e0)) (a ++ e :: b) = Some e).
      { induction a as [|x a IH]; intros b Ha; cbn [app find]; [rewrite Ni; reflexivity|].
        rewrite (Ha x (or_introl eq_refl)). cbn [negb]. apply IH. intros y I. apply Ha. right. exact I. }
      apply G. intros x I. apply in_rev in I. exact (Cm x I). }
    rewrite F. destruct (pkd q); exact Lx. }
  split; [|exact Io]. apply runS; [exact R| |].
  - split; [rewrite Cq; exact Lc|]. split; [exact Sh|]. left. split; [exact Io|unfold nocommit; rewrite Cn, Rl; reflexivity].
  - intros c0 nu. rewrite plain_crel; [apply nothing|]. intros n q0 H.
    destruct (lt_dec n (length t)) as [L|L].
    + rewrite nth_error_app1 in H by exact L. apply (Pl n q0 H).
    + rewrite nth_error_app2 in H by lia. destruct (n - length t) as [|d]; [|destruct d; discriminate].
      injection H as <-. exact Rl.
Qed.

Definition ids (t r : trace) : list nat := seq (length t) (length r).

(* the context that stepped, after its parts r *)
Lemma ctx_step : forall s s' t r c e rg' used', run p N (t ++ r) -> ctx_ok s t c -> sp s c < N ->
  let k := sp s c in
  sp s' c = S k -> (forall j, rg' j = sr s' c j) -> (forall j, S k <= j -> sr s' c j = 0) ->
  V (t ++ r) c (S k) = (rg', used', e :: outs (V t c k)) ->
  (forall n, In n used' <-> In n (ids t r) \/ In n (used_ (V t c k))) ->
  (forall n, In n (parts_of e) -> In n (ids t r)) -> (forall q, In q r -> pctx q = c) ->
  eslot e = k -> holds (t ++ r) c e -> ctx_ok s' (t ++ r) c.
Proof.
  intros s s' t r c e rg' used' R C Lk k Sp Rg Z E Us Pe Or Es H.
  constructor; rewrite ?Sp, ?E; unfold rg_, used_, outs; cbn [fst snd].
  - lia.
  - exact Rg.
  - exact Z.
  - intros n. rewrite Us. fold (used_ (V t c k)). unfold k. rewrite (co_used _ _ _ C). unfold ids, own_. rewrite in_seq. split.
    + intros [I|(q & A & B)].
      * destruct (nth_error (t ++ r) n) as [q|] eqn:Q.
        -- exists q. split; [reflexivity|]. rewrite nth_error_app2 in Q by lia. apply Or. exact (nth_error_In _ _ Q).
        -- apply nth_error_None in Q. rewrite length_app in Q. lia.
      * exists q. rewrite nth_error_app1 by (apply nth_error_Some; congruence). auto.
    + intros (q & A & B). destruct (lt_dec n (length t)) as [L|L].
      * rewrite nth_error_app1 in A by exact L. right. eauto.
      * left. assert (n < length (t ++ r)) by (apply nth_error_Some; congruence). rewrite length_app in H0. lia.
  - fold (outs (V t c k)). intros e0 [<-|I]; [exact H|]. apply holds_app. exact (co_holds _ _ _ C e0 I).
  - fold (outs (V t c k)).
    assert (Old : forall e0, In e0 (outs (V t c k)) -> eslot e0 < k /\ forall n, In n (parts_of e0) -> n < length t).
    { intros e0 I. split; [exact (outs_slot p c t k e0 I)|]. intros n Pn.
      destruct (holds_parts t c e0 n (co_holds _ _ _ C e0 I) Pn) as (q & A & _). apply nth_error_Some. congruence. }
    intros e1 e2 n1 n2 [<-|I1] [<-|I2] L P1 P2.
    + lia.
    + destruct (Old e2 I2). lia.
    + destruct (Old e1 I1) as [_ O1]. apply O1 in P1. apply Pe in P2. unfold ids in P2. apply in_seq in P2. lia.
    + exact (co_order _ _ _ C e1 e2 n1 n2 I1 I2 L P1 P2).
Qed.

(* a step that adds no part: the walk does not move *)
Lemma ctx_still : forall s s' t c, ctx_ok s t c -> sp s c < N -> sp s' c = S (sp s c) -> sr s' c = sr s c ->
  V t c (S (sp s c)) = V t c (sp s c) -> ctx_ok s' t c.
Proof.
  intros s s' t c C L Sp Sr E. constructor; rewrite ?Sp, ?Sr, ?E.
  - lia.
  - exact (co_regs _ _ _ C).
  - intros j Lj. apply (co_zero _ _ _ C). lia.
  - exact (co_used _ _ _ C).
  - exact (co_holds _ _ _ C).
  - exact (co_order _ _ _ C).
Qed.

Lemma V_S : forall t c n, V t c (S n) = vstep p c t [] [] true nuact (V t c n) n.
Proof. intros. apply wrun_S_nu. Qed.

(* the parts that go in keep the shape of all of them *)
Lemma plain_add : forall t r,
  (forall n q, nth_error t n = Some q -> pctx q < length p /\ pcnt q = [] /\ prel q = [] /\
    (forall y w, obsat (pobs q) y = Some w \/ In (y, Some w) (pobs q) -> w < n) /\
    match pkd q with KCs _ _ l ok => ok = true /\ n = S l | _ => True end) ->
  (forall d q, nth_error r d = Some q -> pctx q < length p /\ pcnt q = [] /\ prel q = [] /\
    (forall y w, obsat (pobs q) y = Some w \/ In (y, Some w) (pobs q) -> w < length t + d) /\
    match pkd q with KCs _ _ l ok => ok = true /\ length t + d = S l | _ => True end) ->
  forall n q, nth_error (t ++ r) n = Some q -> pctx q < length p /\ pcnt q = [] /\ prel q = [] /\
    (forall y w, obsat (pobs q) y = Some w \/ In (y, Some w) (pobs q) -> w < n) /\
    match pkd q with KCs _ _ l ok => ok = true /\ n = S l | _ => True end.
Proof.
  intros t r A B n q H. destruct (lt_dec n (length t)) as [L|L].
  - rewrite nth_error_app1 in H by exact L. exact (A n q H).
  - rewrite nth_error_app2 in H by lia. specialize (B _ _ H). replace (length t + (n - length t)) with n in B by lia. exact B.
Qed.
Lemma obs_old : forall t xs y w, obsat (obs_at t xs) y = Some w \/ In (y, Some w) (obs_at t xs) -> w < length t.
Proof.
  intros t xs y w H. assert (I : In (y, Some w) (obs_at t xs)) by (destruct H as [H|H]; [exact (obsat_in _ _ _ H)|exact H]).
  unfold obs_at in I. apply in_map_iff in I. destruct I as (x & E & _). injection E as <- E. exact (lastw_lt t x w E).
Qed.

(* the state of the others and of storage after parts of c *)
Lemma inv_next : forall s s' t r c, Inv s t -> run p N (t ++ r) -> all_ord (t ++ r) ->
  (forall d q, nth_error r d = Some q -> pctx q = c /\ pcnt q = [] /\ prel q = [] /\
    (forall y w, obsat (pobs q) y = Some w \/ In (y, Some w) (pobs q) -> w < length t + d) /\
    match pkd q with KCs _ _ l ok => ok = true /\ length t + d = S l | _ => True end) ->
  c < length p -> (forall d, d <> c -> sp s' d = sp s d /\ sr s' d = sr s d) ->
  ctx_ok s' (t ++ r) c -> (forall x, sm s' x = val (t ++ r) x) -> Inv s' (t ++ r).
Proof.
  intros s s' t r c I R Or Pl Lc Oth Cc Mm. constructor; [exact R| |exact Mm| |exact Or].
  - intros d Ld. destruct (Nat.eq_dec d c) as [->|Ne]; [exact Cc|]. destruct (Oth d Ne) as [Ep Er].
    apply (ctx_other s s' t r d R (inv_ctx _ _ I d Ld)); [|exact Ep|exact Er].
    intros q Iq. apply In_nth_error in Iq. destruct Iq as (j & Hj). destruct (Pl j q Hj) as (A & _). congruence.
  - apply plain_add; [exact (inv_plain _ _ I)|]. intros d q H. destruct (Pl d q H) as (A & B & C & D & E).
    rewrite A. auto.
Qed.

Lemma val_snoc : forall t q x, val (t ++ [q]) x =
  if writes x q then wval (t ++ [q]) (length t) x else val t x.
Proof.
  intros t q x. unfold val. rewrite lastw_snoc. destruct (writes x q); [reflexivity|].
  destruct (lastw t x) as [w|] eqn:L; [|reflexivity]. apply wval_app. exact (lastw_lt t x w L).
Qed.
Lemma memn_existsb : forall x xs, memn x xs = existsb (Nat.eqb x) xs.
Proof. reflexivity. Qed.

Lemma fk_refl : forall f, fk_eqb f f = true.
Proof. intros f. apply fk_eqb_eq. reflexivity. Qed.
Lemma no_store : forall t l, (forall n q, nth_error t n = Some q -> match pkd q with KCs _ _ l' _ => l' <> l | _ => True end) ->
  storeof l 0 t = None.
Proof.
  intros t l H. destruct (storeof l 0 t) as [[s o]|] eqn:E; [|reflexivity]. exfalso.
  destruct (storeof_spec _ _ _ _ _ E) as (a & ys & vs & Ha & _ & Ka). rewrite Nat.sub_0_r in Ha.
  specialize (H _ _ Ha). rewrite Ka in H. congruence.
Qed.

Lemma inv_step : forall s ev_ s' t, Inv s t -> sstep p s ev_ s' ->
  (sx ev_ < length p -> sp s (sx ev_) < N) -> exists t', Inv s' t'.
Proof.
  intros s ev_ s' t I S_ Bnd.
  destruct (le_lt_dec (length p) (sx ev_)) as [Big|Lc].
  { (* a context the programme does not have does nothing *)
    exists t.
    assert (No : forall c k r, length p <= c -> ins p c k r = INop) by (intros; apply no_ctx; assumption).
    assert (G : sm s' = sm s /\ forall d, d <> sx ev_ -> sp s' d = sp s d /\ sr s' d = sr s d).
    { destruct S_ as [s c i Hi Ia Co|s c md xs cnd Hi Co|s c md xs cnd v Hi Co|s c md xs cnd ex nw b Hi Co ok|s c f Hi|s c Hi];
        cbn [sx] in Big; rewrite ?(No _ _ _ Big) in Hi; try discriminate Hi.
      - subst i. discriminate Ia.
      - cbn [sm sp sr sx]. split; [reflexivity|]. intros d Ne. unfold upd. destruct (Nat.eqb_spec d c); [contradiction|auto]. }
    destruct G as [Em Oth]. constructor; [exact (inv_run _ _ I)| |intros x; rewrite Em; exact (inv_mem _ _ I x)|exact (inv_plain _ _ I)|exact (inv_ord _ _ I)].
    intros d Ld. destruct (Oth d ltac:(lia)) as [Ep Er]. destruct (inv_ctx _ _ I d Ld) as [A B C D E F].
    constructor; rewrite ?Ep, ?Er; assumption. }
  specialize (Bnd Lc).
  pose proof (inv_ctx _ _ I) as Cx. pose proof (inv_run _ _ I) as R.
  assert (Plr : forall n q0, nth_error t n = Some q0 -> prel q0 = [])
    by (intros n q0 H; apply (inv_plain _ _ I n q0 H)).
  assert (Oth : forall c (s9 : sst), (forall d, sp s9 d = upd (sp s) c (S (sp s c)) d) ->
                (forall d, d <> c -> sr s9 d = sr s d) -> forall d, d <> c -> sp s9 d = sp s d /\ sr s9 d = sr s d).
  { intros c s9 A B d Ne. rewrite A, B by exact Ne. unfold upd. destruct (Nat.eqb_spec d c); [contradiction|auto]. }
  (* what every case has of the context that steps *)
  assert (Ctx : forall c, c < length p -> let k := sp s c in
              ctx_ok s t c /\ (ins p c k (rg_ (V t c k)) = ins p c k (sr s c) /\
              ieval (ins p c k (sr s c)) (rg_ (V t c k)) = ieval (ins p c k (sr s c)) (sr s c))).
  { intros c L k. pose proof (Cx c L) as C. split; [exact C|].
    destruct (W c k (rg_ (V t c k)) (sr s c)) as [A B]; [intros j _; apply (co_regs _ _ _ C)|].
    split; [exact A|]. rewrite <- A. exact B. }
  destruct S_ as [s c i Hi Ia Co|s c md xs cnd Hi Co|s c md xs cnd v Hi Co|s c md xs cnd ex nw b Hi Co ok|s c f Hi|s c Hi];
    cbn [sx] in Lc, Bnd; destruct (Ctx c Lc) as [C [Wi We]];
    set (k := sp s c) in *; rewrite Hi in Wi, We.
  - (* skipped *)
    exists t. assert (E : V t c (S k) = V t c k).
    { rewrite V_S. destruct (V t c k) as [[r u] o]. unfold rg_ in Wi, We. cbn [fst] in Wi, We. unfold vstep. rewrite Wi.
      assert (X : executes i r = false).
      { unfold executes. rewrite Ia. unfold icond in Co |- *. rewrite We. exact Co. }
      rewrite X. reflexivity. }
    constructor; [exact R| |exact (inv_mem _ _ I)|exact (inv_plain _ _ I)|exact (inv_ord _ _ I)].
    intros d Ld. destruct (Nat.eq_dec d c) as [->|Ne].
    + apply (ctx_still s _ t c C Bnd); [cbn [sp]; unfold upd; rewrite Nat.eqb_refl; reflexivity|reflexivity|exact E].
    + destruct (inv_ctx _ _ I d Ld) as [A B Z D F G].
      assert (Ep : upd (sp s) c (S k) d = sp s d) by (unfold upd; destruct (Nat.eqb_spec d c); [contradiction|reflexivity]).
      constructor; cbn [sp sr]; rewrite ?Ep; assumption.
  - (* a load *)
    assert (Ne : dd xs <> []).
    { pose proof (Cf c k (sr s c)) as Q. rewrite Hi in Q. exact (Q eq_refl). }
    set (q := mkP c (KLd (dd xs)) (obs_at t (dd xs)) [] [] (opT md)).
    set (sym := map (sm s) (dd xs)).
    assert (Sy : map (val t) (dd xs) = sym) by (apply map_ext; intros x; symmetry; apply (inv_mem _ _ I)).
    assert (Xk : executes (ILd md xs cnd) (rg_ (V t c k)) = true).
    { unfold executes, icond. cbn. unfold ieval in We. injection We as We. rewrite We. exact Co. }
    assert (Enew : exists e, outs (V t c (S k)) = e :: outs (V t c k) /\ lacks (KLd (dd xs), opT md) e = true /\ complete t e = false).
    { rewrite V_S. destruct (V t c k) as [[r u] o] eqn:Ev. unfold rg_, outs in *. cbn [fst snd] in *. unfold vstep.
      rewrite Wi, Xk. cbn [negb icells].
      assert (Tn : take t c (KLd (dd xs), opT md) u = None).
      { destruct (take t c (KLd (dd xs), opT md) u) as [j|] eqn:T; [|reflexivity]. exfalso.
        destruct (take_spec _ _ _ _ _ T) as (y & Hy & Cy & _ & Nu). apply Nu.
        pose proof (co_used _ _ _ C j) as U. change (sp s c) with k in U. rewrite Ev in U. apply U. exists y. auto. }
      rewrite Tn. cbn [snd]. eexists. split; [reflexivity|]. unfold lacks, lacks_kcv, sameops, complete. cbn [fst snd opT oty ei elp icells]. rewrite lst_refl, Nat.eqb_refl. auto. }
    destruct Enew as (e0 & E0 & Lk0 & Nc0).
    assert (Cm : forall e1, In e1 (outs (V t c k)) -> complete t e1 = true)
      by (intros e1 I1; exact (holds_complete t c e1 (co_holds _ _ _ C e1 I1))).
    assert (Ob : shape_okb t q = true) by (unfold shape_okb, q; cbn [pkd pobs]; apply obs_ok_at).
    destruct (run_add t q e0 c k R Plr eq_refl Lc Ob eq_refl eq_refl Bnd E0 Cm Nc0 Lk0) as [Rq ORq].
    exists (t ++ [q]).
    destruct (walk_stable s t [q] c Rq C) as (Rg1 & Us1 & Os1). fold k in Rg1, Us1, Os1.
    set (r := rg_ (V t c k)) in *. set (u := used_ (V t c k)) in *.
    assert (Tk : take (t ++ [q]) c (KLd (dd xs), opT md) u = Some (length t)).
    { apply take_new; [reflexivity|apply samesig_intro; [cbn; apply lst_refl|apply Nat.eqb_refl]| |].
      - intros n O. apply (co_used _ _ _ C). exact O.
      - intros In_. apply (co_used _ _ _ C) in In_. destruct In_ as (y & Hy & _).
        assert (length t < length t) by (apply nth_error_Some; congruence). lia. }
    assert (Ob9 : partobs (t ++ [q]) (length t) = obs_at t (dd xs)).
    { unfold partobs. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    set (e := mkE_ k (ILd md xs cnd) sym [] [] false (Some (length t)) None).
    assert (Vn : V (t ++ [q]) c (S k) = (upd r k (enc sym), length t :: u, e :: outs (V t c k))).
    { rewrite V_S. destruct (V (t ++ [q]) c k) as [[r1 u1] o1] eqn:Ev. unfold rg_, used_, outs in Rg1, Us1, Os1. cbn [fst snd] in Rg1, Us1, Os1.
      subst r1 u1 o1. unfold vstep. fold r u. rewrite Wi, Xk. cbn [negb icells]. rewrite Tk, Ob9, osym_obs, Sy. reflexivity. }
    apply (inv_next s _ t [q] c I Rq (ord_snoc _ _ (inv_ord _ _ I) ORq)); [| exact Lc | | |].
    + intros [|d] q0 H; [|destruct d; discriminate]. injection H as <-. rewrite Nat.add_0_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (obs_old t (dd xs))|exact Logic.I].
    + apply (Oth c); cbn [sp sr]; [reflexivity|]. intros d Nd. unfold upd. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
    + apply (ctx_step s _ t [q] c e (upd r k (enc sym)) (length t :: u) Rq C Bnd); fold k.
      * cbn [sp]. unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * intros j. cbn [sr]. unfold upd. rewrite Nat.eqb_refl. destruct (j =? k); [reflexivity|]. exact (co_regs _ _ _ C j).
      * intros j Lj. cbn [sr]. unfold upd. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec j k); [lia|]. apply (co_zero _ _ _ C). fold k. lia.
      * exact Vn.
      * intros n. cbn [In ids seq length]. tauto.
      * intros n P. exact P.
      * intros q0 [<-|[]]. reflexivity.
      * reflexivity.
      * unfold holds, e. cbn [ei elp esp icells]. exists (length t), (obs_at t (dd xs)).
        rewrite nth_error_app2, Nat.sub_diag by lia. rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r. auto.
    + intros x. cbn [sm]. rewrite val_snoc. unfold writes, q. cbn [pkd wcells memn existsb]. apply (inv_mem _ _ I).
  - (* a store *)
    set (vs := projs (length (dd xs)) (v (sr s c))).
    set (q := mkP c (KSt (dd xs) vs) [] [] [] (opT md)).
    assert (Ev_ : v (rg_ (V t c k)) = v (sr s c)) by (cbn [ieval] in We; injection We as _ We; exact We).
    assert (Xk : executes (ISt md xs cnd v) (rg_ (V t c k)) = true).
    { unfold executes, icond. cbn. cbn [ieval] in We. injection We as We _. rewrite We. exact Co. }
    assert (Enew : exists e, outs (V t c (S k)) = e :: outs (V t c k) /\ lacks (KSt (dd xs) vs, opT md) e = true /\ complete t e = false).
    { rewrite V_S. destruct (V t c k) as [[r u] o] eqn:Ev. unfold rg_, outs in *. cbn [fst snd] in *. unfold vstep.
      rewrite Wi, Xk. cbn [negb icells]. rewrite Ev_. fold vs.
      assert (Tn : take t c (KSt (dd xs) vs, opT md) u = None).
      { destruct (take t c (KSt (dd xs) vs, opT md) u) as [j|] eqn:T; [|reflexivity]. exfalso.
        destruct (take_spec _ _ _ _ _ T) as (y & Hy & Cy & _ & Nu). apply Nu.
        pose proof (co_used _ _ _ C j) as U. change (sp s c) with k in U. rewrite Ev in U. apply U. exists y. auto. }
      rewrite Tn. cbn [snd]. eexists. split; [reflexivity|]. unfold lacks, lacks_kcv, sameops, complete. cbn [fst snd opT oty ei elp esp evs icells isSome negb andb].
      rewrite !lst_refl, Nat.eqb_refl. auto. }
    destruct Enew as (e0 & E0 & Lk0 & Nc0).
    assert (Cm : forall e1, In e1 (outs (V t c k)) -> complete t e1 = true)
      by (intros e1 I1; exact (holds_complete t c e1 (co_holds _ _ _ C e1 I1))).
    destruct (run_add t q e0 c k R Plr eq_refl Lc eq_refl eq_refl eq_refl Bnd E0 Cm Nc0 Lk0) as [Rq ORq].
    exists (t ++ [q]).
    destruct (walk_stable s t [q] c Rq C) as (Rg1 & Us1 & Os1). fold k in Rg1, Us1, Os1.
    set (r := rg_ (V t c k)) in *. set (u := used_ (V t c k)) in *.
    assert (Tk : take (t ++ [q]) c (KSt (dd xs) vs, opT md) u = Some (length t)).
    { apply take_new; [reflexivity|apply samesig_intro; [cbn; rewrite !lst_refl; reflexivity|apply Nat.eqb_refl]| |].
      - intros n O. apply (co_used _ _ _ C). exact O.
      - intros In_. apply (co_used _ _ _ C) in In_. destruct In_ as (y & Hy & _).
        assert (length t < length t) by (apply nth_error_Some; congruence). lia. }
    set (e := mkE_ k (ISt md xs cnd v) [] vs [] false None (Some (length t))).
    assert (Vn : V (t ++ [q]) c (S k) = (r, length t :: u, e :: outs (V t c k))).
    { rewrite V_S. destruct (V (t ++ [q]) c k) as [[r1 u1] o1] eqn:Ev. unfold rg_, used_, outs in Rg1, Us1, Os1. cbn [fst snd] in Rg1, Us1, Os1.
      subst r1 u1 o1. unfold vstep. fold r u. rewrite Wi, Xk. cbn [negb icells]. rewrite Ev_. fold vs. rewrite Tk. reflexivity. }
    apply (inv_next s _ t [q] c I Rq (ord_snoc _ _ (inv_ord _ _ I) ORq)); [| exact Lc | | |].
    + intros [|d] q0 H; [|destruct d; discriminate]. injection H as <-.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact Logic.I].
      intros y w [H|H]; [discriminate H|destruct H].
    + apply (Oth c); cbn [sp sr]; [reflexivity|]. intros d Nd. reflexivity.
    + apply (ctx_step s _ t [q] c e r (length t :: u) Rq C Bnd); fold k.
      * cbn [sp]. unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * intros j. cbn [sr]. exact (co_regs _ _ _ C j).
      * intros j Lj. cbn [sr]. apply (co_zero _ _ _ C). fold k. lia.
      * exact Vn.
      * intros n. cbn [In ids seq length]. tauto.
      * intros n P. exact P.
      * intros q0 [<-|[]]. reflexivity.
      * reflexivity.
      * unfold holds, e. cbn [ei elp esp evs icells]. exists (length t).
        rewrite nth_error_app2, Nat.sub_diag by lia. auto.
    + intros x. cbn [sm]. rewrite val_snoc. unfold writes, q, mupd. cbn [pkd wcells]. rewrite memn_existsb.
      fold vs. destruct (existsb (Nat.eqb x) (dd xs)); [|apply (inv_mem _ _ I)].
      unfold wval. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - (* a compare and swap *)
    assert (Ne : dd xs <> []).
    { pose proof (Cf c k (sr s c)) as Q. rewrite Hi in Q. exact (Q eq_refl). }
    set (n := length (dd xs)) in *. set (sym := map (sm s) (dd xs)).
    set (exv := projs n (ex (sr s c))). set (nwv := projs n (nw (sr s c))).
    assert (Ev_ : ex (rg_ (V t c k)) = ex (sr s c) /\ nw (rg_ (V t c k)) = nw (sr s c))
      by (cbn [ieval] in We; injection We as _ We1 We2; auto).
    destruct Ev_ as [Eex Enw].
    assert (Xk : executes (ICas md xs cnd ex nw) (rg_ (V t c k)) = true).
    { unfold executes, icond. cbn. cbn [ieval] in We. injection We as We _ _. rewrite We. exact Co. }
    assert (Okv : ok = true -> fits_exp exv sym = true).
    { unfold ok. intros Q. apply andb_true_iff in Q. exact (proj1 Q). }
    set (q1 := mkP c (KCl (dd xs) ok) (obs_at t (dd xs)) [] [] (opT md)).
    assert (Enew : exists e, outs (V t c (S k)) = e :: outs (V t c k) /\ lacks (KCl (dd xs) ok, opT md) e = true /\ complete t e = false).
    { rewrite V_S. destruct (V t c k) as [[r u] o] eqn:Ev. unfold rg_, outs in *. cbn [fst snd] in *. unfold vstep.
      rewrite Wi, Xk. cbn [negb icells].
      assert (Tn : take t c (KCl (dd xs) true, opT md) u = None).
      { destruct (take t c (KCl (dd xs) true, opT md) u) as [j|] eqn:T; [|reflexivity]. exfalso.
        destruct (take_spec _ _ _ _ _ T) as (y & Hy & Cy & _ & Nu). apply Nu.
        pose proof (co_used _ _ _ C j) as U. change (sp s c) with k in U. rewrite Ev in U. apply U. exists y. auto. }
      rewrite Tn. cbn [snd]. eexists. split; [reflexivity|]. unfold lacks, lacks_kcv, sameops, complete. cbn [fst snd opT oty ei elp esp icells isSome negb andb].
      rewrite lst_refl, Nat.eqb_refl. auto. }
    destruct Enew as (e0 & E0 & Lk0 & Nc0).
    assert (Cm : forall e1, In e1 (outs (V t c k)) -> complete t e1 = true)
      by (intros e1 I1; exact (holds_complete t c e1 (co_holds _ _ _ C e1 I1))).
    assert (Ob : shape_okb t q1 = true) by (unfold shape_okb, q1; cbn [pkd pobs]; apply obs_ok_at).
    destruct (run_add t q1 e0 c k R Plr eq_refl Lc Ob eq_refl eq_refl Bnd E0 Cm Nc0 Lk0) as [Rq ORq].
    destruct (walk_stable s t [q1] c Rq C) as (Rg1 & Us1 & Os1). fold k in Rg1, Us1, Os1.
    set (r := rg_ (V t c k)) in *. set (u := used_ (V t c k)) in *.
    assert (Fresh : ~ In (length t) u).
    { intros In_. apply (co_used _ _ _ C) in In_. destruct In_ as (y & Hy & _).
      assert (length t < length t) by (apply nth_error_Some; congruence). lia. }
    assert (Tk : take (t ++ [q1]) c (KCl (dd xs) true, opT md) u = Some (length t)).
    { apply take_new; [reflexivity|apply samesig_intro; [cbn; apply lst_refl|apply Nat.eqb_refl]| |exact Fresh]. intros m O. apply (co_used _ _ _ C). exact O. }
    assert (Ob1 : forall t9, partobs (t ++ [q1] ++ t9) (length t) = obs_at t (dd xs)).
    { intros t9. unfold partobs. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    assert (Sy : forall t9, map (osym (t ++ t9) (obs_at t (dd xs))) (dd xs) = sym).
    { intros t9. rewrite osym_obs. apply map_ext. intros x. symmetry. apply (inv_mem _ _ I). }
    assert (No : storeof (length t) 0 (t ++ [q1]) = None).
    { apply no_store. intros m y H. destruct (lt_dec m (length t)) as [L|L].
      - rewrite nth_error_app1 in H by exact L. destruct (inv_plain _ _ I m y H) as (_ & _ & _ & _ & Sh).
        destruct (pkd y); auto. lia.
      - rewrite nth_error_app2 in H by lia. destruct (m - length t) as [|d]; [|destruct d; discriminate].
        injection H as <-. exact Logic.I. }
    assert (Pw : partwill (t ++ [q1]) (length t) = ok).
    { unfold partwill. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    set (e1 := mkE_ k (ICas md xs cnd ex nw) sym nwv exv false (Some (length t)) None).
    assert (V1 : V (t ++ [q1]) c (S k) = (upd r k (vd false (enc sym)), length t :: u, e1 :: outs (V t c k))).
    { rewrite V_S. destruct (V (t ++ [q1]) c k) as [[r1 u1] o1] eqn:Ev. unfold rg_, used_, outs in Rg1, Us1, Os1. cbn [fst snd] in Rg1, Us1, Os1.
      subst r1 u1 o1. unfold vstep. fold r u. rewrite Wi, Xk. cbn [negb icells]. rewrite Tk, No. fold n. rewrite Eex, Enw.
      change (partobs (t ++ [q1]) (length t)) with (partobs (t ++ [q1] ++ []) (length t)).
      rewrite (Ob1 []), (Sy [q1]). reflexivity. }
    assert (Plq1 : forall d q0, nth_error [q1] d = Some q0 -> pctx q0 = c /\ pcnt q0 = [] /\ prel q0 = [] /\
              (forall y w, obsat (pobs q0) y = Some w \/ In (y, Some w) (pobs q0) -> w < length t + d) /\
              match pkd q0 with KCs _ _ l okk => okk = true /\ length t + d = S l | _ => True end).
    { intros [|d] q0 H; [|destruct d; discriminate]. injection H as <-. rewrite Nat.add_0_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (obs_old t (dd xs))|exact Logic.I]. }
    destruct ok eqn:Ok.
    2:{ (* it fails: no store part *)
      exists (t ++ [q1]). apply (inv_next s _ t [q1] c I Rq (ord_snoc _ _ (inv_ord _ _ I) ORq) Plq1 Lc).
      - apply (Oth c); cbn [sp sr]; [reflexivity|]. intros d Nd. unfold upd. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
      - apply (ctx_step s _ t [q1] c e1 (upd r k (vd false (enc sym))) (length t :: u) Rq C Bnd); fold k.
        + cbn [sp]. unfold upd. rewrite Nat.eqb_refl. reflexivity.
        + intros j. cbn [sr]. unfold upd. rewrite Nat.eqb_refl. fold sym. destruct (j =? k); [reflexivity|]. exact (co_regs _ _ _ C j).
        + intros j Lj. cbn [sr]. unfold upd. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec j k); [lia|]. apply (co_zero _ _ _ C). fold k. lia.
        + exact V1.
        + intros m. cbn [In ids seq length]. tauto.
        + intros m P. exact P.
        + intros q0 [<-|[]]. reflexivity.
        + reflexivity.
        + unfold holds, e1. cbn [ei elp esp evs eexp eok esym icells]. exists (length t), (obs_at t (dd xs)).
          rewrite nth_error_app2, Nat.sub_diag by lia. rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r.
          split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
          apply map_ext. intros x. apply (inv_mem _ _ I).
      - intros x. cbn [sm]. rewrite val_snoc. unfold writes, q1. cbn [pkd wcells memn existsb]. apply (inv_mem _ _ I). }
    (* it succeeds: then the store part *)
    set (q2 := mkP c (KCs (dd xs) nwv (length t) true) [] [] [] (mkO md exv)).
    assert (Se : fits_exp exv sym = true) by (apply Okv; reflexivity).
    assert (Nc1 : complete (t ++ [q1]) e1 = false).
    { unfold complete, e1. cbn [ei elp esp isSome]. rewrite Pw. reflexivity. }
    assert (Plr1 : forall m q0, nth_error (t ++ [q1]) m = Some q0 -> prel q0 = []).
    { intros m q0 H. destruct (lt_dec m (length t)) as [L|L].
      - rewrite nth_error_app1 in H by exact L. exact (Plr m q0 H).
      - rewrite nth_error_app2 in H by lia. destruct (m - length t) as [|d]; [|destruct d; discriminate]. injection H as <-. reflexivity. }
    assert (Cm1 : forall e9, In e9 (outs (V (t ++ [q1]) c k)) -> complete (t ++ [q1]) e9 = true).
    { rewrite Os1. intros e9 I9. apply (holds_complete _ c). apply holds_app. exact (co_holds _ _ _ C e9 I9). }
    assert (E1 : outs (V (t ++ [q1]) c (S k)) = e1 :: outs (V (t ++ [q1]) c k)) by (rewrite V1, Os1; reflexivity).
    assert (Lk2 : is_cas (ei e1) && match elp e1 with Some l' => Nat.eqb (length t) l' | None => false end
                  && negb (isSome (esp e1)) && lst_eqb (icells (ei e1)) (dd xs) && lst_eqb nwv (evs e1)
                  && partwill (t ++ [q1]) (length t) && (negb true || fits_exp (eexp e1) (esym e1))
                  && sameops (pkd q2) (pop q2) e1 = true).
    { unfold e1. cbn [ei elp esp evs eexp esym is_cas icells isSome negb andb orb]. rewrite Nat.eqb_refl, !lst_refl, Pw, Se.
      unfold sameops. cbn [ei pkd pop q2 oty oex eexp e1]. rewrite Nat.eqb_refl, lst_refl. reflexivity. }
    destruct (run_add (t ++ [q1]) q2 e1 c k Rq Plr1 eq_refl Lc eq_refl eq_refl eq_refl Bnd E1 Cm1 Nc1 Lk2) as [Rq2 ORq2].
    pose proof (ord_snoc _ _ (ord_snoc _ _ (inv_ord _ _ I) ORq) ORq2) as Or2.
    rewrite <- app_assoc in Rq2, Or2. cbn [app] in Rq2, Or2. exists (t ++ [q1; q2]).
    destruct (walk_stable s t [q1; q2] c Rq2 C) as (Rg2 & Us2 & Os2). fold k in Rg2, Us2, Os2. fold r in Rg2. fold u in Us2.
    assert (Tk2 : take (t ++ [q1; q2]) c (KCl (dd xs) true, opT md) u = Some (length t)).
    { change [q1; q2] with ([q1] ++ [q2]). rewrite app_assoc. apply take_longer. exact Tk. }
    assert (So : storeof (length t) 0 (t ++ [q1; q2]) = Some (S (length t), true)).
    { change [q1; q2] with ([q1] ++ [q2]). rewrite app_assoc. rewrite (storeof_new _ _ _ No). cbn [pkd q2].
      rewrite Nat.eqb_refl, length_app. cbn. rewrite Nat.add_1_r. reflexivity. }
    set (e2 := mkE_ k (ICas md xs cnd ex nw) sym nwv exv true (Some (length t)) (Some (S (length t)))).
    assert (V2 : V (t ++ [q1; q2]) c (S k) = (upd r k (vd true (enc sym)), S (length t) :: length t :: u, e2 :: outs (V t c k))).
    { rewrite V_S. destruct (V (t ++ [q1; q2]) c k) as [[r1 u1] o1] eqn:Ev. unfold rg_, used_, outs in Rg2, Us2, Os2. cbn [fst snd] in Rg2, Us2, Os2.
      subst r1 u1 o1. unfold vstep. fold r u. rewrite Wi, Xk. cbn [negb icells]. rewrite Tk2, So. fold n. rewrite Eex, Enw.
      change (partobs (t ++ [q1; q2]) (length t)) with (partobs (t ++ [q1] ++ [q2]) (length t)).
      rewrite (Ob1 [q2]), (Sy [q1; q2]). reflexivity. }
    apply (inv_next s _ t [q1; q2] c I Rq2 Or2); [| exact Lc | | |].
    + intros [|[|d]] q0 H; [| |destruct d; discriminate]; injection H as <-.
      * apply (Plq1 0 q1 eq_refl).
      * split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros y w [H|H]; [discriminate H|destruct H]|].
        cbn [pkd q2]. split; [reflexivity|]. lia.
    + apply (Oth c); cbn [sp sr]; [reflexivity|]. intros d Nd. unfold upd. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
    + apply (ctx_step s _ t [q1; q2] c e2 (upd r k (vd true (enc sym))) (S (length t) :: length t :: u) Rq2 C Bnd); fold k.
      * cbn [sp]. unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * intros j. cbn [sr]. unfold upd. rewrite Nat.eqb_refl. fold sym. destruct (j =? k); [reflexivity|]. exact (co_regs _ _ _ C j).
      * intros j Lj. cbn [sr]. unfold upd. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec j k); [lia|]. apply (co_zero _ _ _ C). fold k. lia.
      * exact V2.
      * intros m. cbn [In ids seq length]. tauto.
      * intros m P. unfold parts_of, e2 in P. cbn [esp elp app In] in P. unfold ids. apply in_seq. cbn [length]. destruct P as [<-|[<-|[]]]; lia.
      * intros q0 [<-|[<-|[]]]; reflexivity.
      * reflexivity.
      * unfold holds, e2. cbn [ei elp esp evs eexp eok esym icells]. exists (length t), (obs_at t (dd xs)).
        rewrite nth_error_app2, Nat.sub_diag by lia. rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply map_ext; intros x; apply (inv_mem _ _ I)|].
        split; [exact Se|]. split; [reflexivity|]. rewrite nth_error_app2 by lia.
        replace (S (length t) - length t) with 1 by lia. reflexivity.
    + intros x. cbn [sm]. change [q1; q2] with ([q1] ++ [q2]). rewrite app_assoc, !val_snoc.
      unfold writes. cbn [pkd wcells q1 q2]. rewrite memn_existsb. unfold mupd. fold n. fold nwv.
      destruct (existsb (Nat.eqb x) (dd xs)).
      * unfold wval. rewrite nth_error_app2, length_app, Nat.sub_diag by lia. reflexivity.
      * cbn [memn existsb]. apply (inv_mem _ _ I).
  - (* a fence *)
    set (q := mkP c (KF f) [] [] [] (opT ty0)).
    assert (Xk : executes (IFn f) (rg_ (V t c k)) = true) by reflexivity.
    assert (Enew : exists e, outs (V t c (S k)) = e :: outs (V t c k) /\ lacks (KF f, opT ty0) e = true /\ complete t e = false).
    { rewrite V_S. destruct (V t c k) as [[r u] o] eqn:Ev. unfold rg_, outs in *. cbn [fst snd] in *. unfold vstep.
      rewrite Wi, Xk. cbn [negb icells].
      assert (Tn : take t c (KF f, opT ty0) u = None).
      { destruct (take t c (KF f, opT ty0) u) as [j|] eqn:T; [|reflexivity]. exfalso.
        destruct (take_spec _ _ _ _ _ T) as (y & Hy & Cy & _ & Nu). apply Nu.
        pose proof (co_used _ _ _ C j) as U. change (sp s c) with k in U. rewrite Ev in U. apply U. exists y. auto. }
      rewrite Tn. cbn [snd]. eexists. split; [reflexivity|]. unfold lacks, lacks_kcv, sameops, complete. cbn [fst snd ei elp esp isSome negb andb].
      rewrite fk_refl. auto. }
    destruct Enew as (e0 & E0 & Lk0 & Nc0).
    assert (Cm : forall e1, In e1 (outs (V t c k)) -> complete t e1 = true)
      by (intros e1 I1; exact (holds_complete t c e1 (co_holds _ _ _ C e1 I1))).
    destruct (run_add t q e0 c k R Plr eq_refl Lc eq_refl eq_refl eq_refl Bnd E0 Cm Nc0 Lk0) as [Rq ORq].
    exists (t ++ [q]).
    destruct (walk_stable s t [q] c Rq C) as (Rg1 & Us1 & Os1). fold k in Rg1, Us1, Os1.
    set (r := rg_ (V t c k)) in *. set (u := used_ (V t c k)) in *.
    assert (Tk : take (t ++ [q]) c (KF f, opT ty0) u = Some (length t)).
    { apply take_new; [reflexivity|apply samesig_intro; [cbn; apply fk_refl|reflexivity]| |].
      - intros n O. apply (co_used _ _ _ C). exact O.
      - intros In_. apply (co_used _ _ _ C) in In_. destruct In_ as (y & Hy & _).
        assert (length t < length t) by (apply nth_error_Some; congruence). lia. }
    set (e := mkE_ k (IFn f) [] [] [] false None (Some (length t))).
    assert (Vn : V (t ++ [q]) c (S k) = (r, length t :: u, e :: outs (V t c k))).
    { rewrite V_S. destruct (V (t ++ [q]) c k) as [[r1 u1] o1] eqn:Ev. unfold rg_, used_, outs in Rg1, Us1, Os1. cbn [fst snd] in Rg1, Us1, Os1.
      subst r1 u1 o1. unfold vstep. fold r u. rewrite Wi, Xk. cbn [negb icells]. rewrite Tk. reflexivity. }
    apply (inv_next s _ t [q] c I Rq (ord_snoc _ _ (inv_ord _ _ I) ORq)); [| exact Lc | | |].
    + intros [|d] q0 H; [|destruct d; discriminate]. injection H as <-.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact Logic.I].
      intros y w [H|H]; [discriminate H|destruct H].
    + apply (Oth c); cbn [sp sr]; [reflexivity|]. intros d Nd. reflexivity.
    + apply (ctx_step s _ t [q] c e r (length t :: u) Rq C Bnd); fold k.
      * cbn [sp]. unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * intros j. cbn [sr]. exact (co_regs _ _ _ C j).
      * intros j Lj. cbn [sr]. apply (co_zero _ _ _ C). fold k. lia.
      * exact Vn.
      * intros n. cbn [In ids seq length]. tauto.
      * intros n P. exact P.
      * intros q0 [<-|[]]. reflexivity.
      * reflexivity.
      * unfold holds, e. cbn [ei elp esp]. exists (length t). rewrite nth_error_app2, Nat.sub_diag by lia. auto.
    + intros x. cbn [sm]. rewrite val_snoc. unfold writes, q. cbn [pkd wcells memn existsb]. apply (inv_mem _ _ I).
  - (* nothing *)
    exists t. assert (E : V t c (S k) = V t c k).
    { rewrite V_S. destruct (V t c k) as [[r u] o]. unfold rg_ in Wi. cbn [fst] in Wi. unfold vstep. rewrite Wi. reflexivity. }
    constructor; [exact R| |exact (inv_mem _ _ I)|exact (inv_plain _ _ I)|exact (inv_ord _ _ I)].
    intros d Ld. destruct (Nat.eq_dec d c) as [->|Ne].
    + apply (ctx_still s _ t c C Bnd); [cbn [sp]; unfold upd; rewrite Nat.eqb_refl; reflexivity|reflexivity|exact E].
    + destruct (inv_ctx _ _ I d Ld) as [A B Z D F G].
      assert (Ep : upd (sp s) c (S k) d = sp s d) by (unfold upd; destruct (Nat.eqb_spec d c); [contradiction|reflexivity]).
      constructor; cbn [sp sr]; rewrite ?Ep; assumption.
Qed.
End Build.

(* ---------- sorted lists of write ids ---------- *)
Lemma sorted_next : forall o v n, StronglySorted lt o -> In v o -> In n o -> v < n ->
  (forall m, In m o -> v < m -> n <= m) -> nextw o (Some v) = Some n.
Proof.
  induction o as [|a o IH]; intros v n S Iv In_ L Least; [destruct Iv|]. apply StronglySorted_inv in S. destruct S as [S F].
  rewrite Forall_forall in F. cbn [nextw]. destruct (Nat.eqb_spec a v) as [->|Ne].
  - destruct In_ as [<-|In_]; [lia|]. destruct o as [|b o']; [destruct In_|].
    assert (v < b) by (apply F; left; reflexivity). pose proof (Least b (or_intror (or_introl eq_refl)) H).
    apply StronglySorted_inv in S. destruct S as [_ G]. rewrite Forall_forall in G.
    destruct In_ as [<-|In_]; [reflexivity|]. specialize (G n In_). lia.
  - destruct Iv as [->|Iv]; [congruence|]. specialize (F v Iv). destruct In_ as [<-|In_]; [lia|].
    apply IH; auto. intros m Im. apply Least. right. exact Im.
Qed.
Lemma sorted_first : forall o n, StronglySorted lt o -> In n o -> (forall m, In m o -> n <= m) -> nextw o None = Some n.
Proof.
  intros [|a o] n S I Least; [destruct I|]. cbn [nextw]. apply StronglySorted_inv in S. destruct S as [_ F].
  rewrite Forall_forall in F. destruct I as [->|I]; [reflexivity|].
  specialize (F n I). specialize (Least a (or_introl eq_refl)). lia.
Qed.
Lemma next_above : forall o v n, StronglySorted lt o -> In v o -> nextw o (Some v) = Some n -> v < n /\ In n o.
Proof.
  induction o as [|a o IH]; intros v n S Iv H; [destruct Iv|]. apply StronglySorted_inv in S. destruct S as [S F].
  rewrite Forall_forall in F. cbn [nextw] in H. destruct (Nat.eqb_spec a v) as [->|Ne].
  - destruct o as [|b o']; [discriminate|]. injection H as <-. split; [apply F|right]; left; reflexivity.
  - destruct Iv as [->|Iv]; [congruence|]. destruct (IH v n S Iv H). split; [assumption|right; assumption].
Qed.
Lemma sorted_adj : forall o a b r, StronglySorted lt o -> (exists l, o = l ++ a :: b :: r) -> a < b.
Proof.
  intros o a b r S [l E]. revert o S E. induction l as [|x l IH]; intros o S E; subst o; apply StronglySorted_inv in S; destruct S as [S F].
  - rewrite Forall_forall in F. apply F. left. reflexivity.
  - apply (IH _ S eq_refl).
Qed.
Lemma chain_in : forall A x o u v, In (u, v) (chain A x o) ->
  exists l a b r, o = l ++ a :: b :: r /\ writer A x a = Some u /\ writer A x b = Some v.
Proof.
  intros A x o. induction o as [|a o IH]; intros u v I; [destruct I|]. cbn [chain] in I. destruct o as [|b o']; [destruct I|].
  apply in_app_iff in I. destruct I as [I|I].
  - destruct (writer A x a) as [u9|] eqn:Ea; [|destruct I]. destruct (writer A x b) as [v9|] eqn:Eb; [|destruct I].
    destruct I as [I|[]]. injection I as <- <-. exists [], a, b, o'. auto.
  - destruct (IH u v I) as (l & a9 & b9 & r & E & P). exists (a :: l), a9, b9, r. rewrite E. auto.
Qed.
Lemma writer_some : forall A x w u, writer A x w = Some u -> exists a, In a A /\ aid a = u /\ In (x, w) (awrites a).
Proof.
  intros A x w u H. unfold writer in H. destruct (find _ A) as [a|] eqn:F; [|discriminate]. injection H as <-.
  apply find_some in F. destruct F as [I E]. apply existsb_exists in E. destruct E as ([y z] & Iy & Q). cbn [fst snd] in Q.
  apply andb_true_iff in Q. destruct Q as [Q1 Q2]. apply Nat.eqb_eq in Q1, Q2. subst y z. eauto.
Qed.


(* ---------- the finished build ---------- *)
Section Finish.
Context {Ini : Init}.
Variables (p : prog) (N : nat) (g : sst) (t : trace).
Hypotheses (W : wf p) (I : Inv p N g t) (Done : forall c, c < length p -> sp g c = N).

Definition E (c : nat) : list ev := outs (V p t c N).
Lemma ctxN : forall c, c < length p -> ctx_ok p N g t c.
Proof. intros. apply (inv_ctx p N g t I). assumption. Qed.
Lemma E_holds : forall c e, c < length p -> In e (E c) -> holds t c e.
Proof. intros c e L Ie. unfold E in Ie. rewrite <- (Done c L) in Ie. exact (co_holds _ _ _ _ _ (ctxN c L) e Ie). Qed.
Lemma E_order : forall c, c < length p -> ordered_parts (E c).
Proof. intros c L. unfold E. rewrite <- (Done c L). exact (co_order _ _ _ _ _ (ctxN c L)). Qed.
Lemma linked_t : linked t.
Proof. exact (run_linked p N t (inv_run p N g t I)). Qed.
Lemma own_in : forall c n, c < length p -> own_ t c n -> exists e, In e (E c) /\ In n (parts_of e).
Proof.
  intros c n L O. pose proof (co_used _ _ _ _ _ (ctxN c L) n) as U. rewrite (Done c L) in U. apply U in O.
  unfold V, E, V in *. change (wrun p c t [] [] true nuact N) with (St p c t N) in *.
  rewrite (used_parts p c t N linked_t) in O. apply in_flat_map in O. exact O.
Qed.
Lemma actual_E : forall c, actual p t c N = rev (E c).
Proof. reflexivity. Qed.

Lemma finished : finishedb p N t = true.
Proof.
  unfold finishedb. apply forallb_forall. intros c Ic. apply in_seq in Ic. assert (Lc : c < length p) by lia.
  assert (Cn : ccnt t c = []) by (apply plain_ccnt; intros n q H; apply (inv_plain _ _ _ _ I n q H)).
  assert (Cr : crel t c = []) by (apply plain_crel; intros n q H; apply (inv_plain _ _ _ _ I n q H)).
  unfold ctx_finished. rewrite Cn, Cr, actual_E. cbn [forallb]. rewrite andb_true_r. apply andb_true_iff. split.
  - assert (G : forall rest before, (forall e, In e rest -> holds t c e /\ (is_cas (ei e) = true -> eok e = true -> fits_exp (eexp e) (esym e) = true)) ->
                (forall e, In e before -> holds t c e) -> chk t [] before rest = true).
    { induction rest as [|e rest IH]; intros before Hr Hb; [reflexivity|]. cbn [chk].
      destruct (Hr e (or_introl eq_refl)) as [He Se]. rewrite (holds_complete t c e He). cbn [andb].
      apply andb_true_iff. split; [apply andb_true_iff; split|].
      - destruct (is_cas (ei e) && eok e) eqn:Q; [|reflexivity]. apply andb_true_iff in Q. destruct Q as [Q1 Q2].
        cbn [negb orb]. exact (Se Q1 Q2).
      - reflexivity.
      - apply IH; [intros e9 I9; apply Hr; right; exact I9|]. intros e9 [<-|I9]; [exact He|exact (Hb e9 I9)]. }
    apply G; [|intros e []]. intros e Ie. apply in_rev in Ie. pose proof (E_holds c e Lc Ie) as He. split; [exact He|].
    intros Ca Ok. unfold holds in He. destruct (ei e); try discriminate Ca. destruct He as (l & o & _ & _ & _ & _ & B).
    rewrite Ok in B. apply B.
  - unfold used_all. apply forallb_forall. intros n In_. apply in_seq in In_. destruct (nth_error t n) as [q|] eqn:Q; [|reflexivity].
    destruct (Nat.eqb_spec (pctx q) c) as [Eq|]; [|reflexivity]. cbn [negb orb]. apply memn_in.
    destruct (own_in c n Lc ltac:(exists q; auto)) as (e & Ie & Pn). apply in_flat_map. exists e.
    split; [apply in_rev; rewrite rev_involutive; exact Ie|]. unfold parts_of in Pn. apply in_app_iff in Pn. apply in_or_app.
    destruct Pn; [right|left]; assumption.
Qed.

(* ---------- the accesses ---------- *)
(* what an access of the build is *)
Record acc_is (a : acc) (c : nat) (e : ev) : Prop := {
  ai_c : c < length p; ai_e : In e (E c); ai_ctx : actx a = c; ai_slot : aslot a = eslot e;
  ai_part : In (aid a) (parts_of e);
  ai_fp : first_part e = Some (aid a);
  ai_wr : forall x w, In (x, w) (awrites a) -> esp e = Some w /\ In x (icells (ei e)) /\ aid a <= w <= S (aid a);
  ai_rd : areads a <> [] -> areads a = obs_at (firstn (aid a) t) (icells (ei e)) /\ elp e = Some (aid a);
  ai_bnd : forall w, In w (abnd a) -> w < S (aid a);
  ai_pre : forall w, In w (apre a) -> w < aid a }.

Lemma obs_below : forall n q y w, nth_error t n = Some q -> obsat (pobs q) y = Some w \/ In (y, Some w) (pobs q) -> w < n.
Proof. intros n q y w H K. destruct (inv_plain _ _ _ _ I n q H) as (_ & _ & _ & A & _). exact (A y w K). Qed.
Lemma kb : kbelow (length t) (knows t).
Proof.
  apply knows_below.
  - intros n q H y w K. exact (obs_below n q y w H K).
  - intros n q H. destruct (inv_plain _ _ _ _ I n q H) as (_ & _ & _ & _ & A). destruct (pkd q); auto. apply A.
Qed.
Lemma atB_below : forall f w, In w (nth f (atB (knows t)) []) -> w < f.
Proof.
  intros f w H. destruct (nth_error (atB (knows t)) f) as [s|] eqn:Q.
  - rewrite (nth_error_nth _ _ _ Q) in H. pose proof (kb_atB _ _ kb f s Q) as F. unfold lt_all in F.
    rewrite Forall_forall in F. exact (F w H).
  - apply nth_error_None in Q. rewrite nth_overflow in H by exact Q. destruct H.
Qed.
Lemma atLB_below : forall f w, In w (nth f (atLB (knows t)) []) -> w < f.
Proof.
  intros f w H. destruct (nth_error (atLB (knows t)) f) as [s|] eqn:Q.
  - rewrite (nth_error_nth _ _ _ Q) in H. pose proof (kb_atLB _ _ kb f s Q) as F. unfold lt_all in F.
    rewrite Forall_forall in F. exact (F w H).
  - apply nth_error_None in Q. rewrite nth_overflow in H by exact Q. destruct H.
Qed.

Lemma atSB_below : forall f w, In w (nth f (atSB (knows t)) []) -> w < f.
Proof.
  intros f w H. destruct (nth_error (atSB (knows t)) f) as [s|] eqn:Q.
  - rewrite (nth_error_nth _ _ _ Q) in H. pose proof (kb_atSB _ _ kb f s Q) as F. unfold lt_all in F.
    rewrite Forall_forall in F. exact (F w H).
  - apply nth_error_None in Q. rewrite nth_overflow in H by exact Q. destruct H.
Qed.
Lemma acc_char : forall a, In a (accs p N t) -> exists c e, acc_is a c e.
Proof.
  intros a Ia. unfold accs in Ia. apply in_flat_map in Ia. destruct Ia as (c & Ic & Ia). apply in_seq in Ic.
  assert (Lc : c < length p) by lia. apply in_flat_map in Ia. destruct Ia as (e & Ie & Ia). rewrite actual_E in Ie. apply in_rev in Ie.
  pose proof (E_holds c e Lc Ie) as He. exists c, e. unfold mkacc in Ia. destruct (isacc (ei e)) eqn:Is; [|destruct Ia].
  cbn [negb] in Ia. unfold holds in He.
  assert (Seen : forall rd bd f, (forall y w, In (y, Some w) rd -> w < f) ->
            forall w, In w (add (nth f (atB (knows t)) []) (flat_map (fun xw : cell * option wid => match snd xw with
                 | Some v => if negb (own t c v) || memn v bd then [v] else [] | None => [] end) rd)) -> w < f).
  { intros rd bd f H w Iw. apply add_in in Iw. destruct Iw as [Iw|Iw]; [exact (atB_below f w Iw)|].
    apply in_flat_map in Iw. destruct Iw as ([y [v|]] & I9 & Iv); cbn [snd] in Iv; [|destruct Iv].
    destruct (_ || _); [|destruct Iv]. destruct Iv as [<-|[]]. exact (H y v I9). }
  destruct (ei e) as [md xs gd|md xs gd vl|md xs gd ex nw|f|] eqn:Ei; try discriminate Is.
  - destruct He as (l & o & El & Es & A & Ob). rewrite El, Es in Ia. destruct Ia as [<-|[]].
    assert (Po : partobs t l = o) by (unfold partobs; rewrite A; reflexivity).
    assert (Ro : forall y w, In (y, Some w) o -> w < l).
    { intros y w H. apply (obs_below l _ y w A). cbn [pobs]. right. exact H. }
    constructor; cbn [actx aslot aid areads awrites abnd apre]; try assumption; try reflexivity.
    + unfold parts_of. rewrite El. apply in_or_app. right. left. reflexivity.
    + unfold first_part. rewrite El. reflexivity.
    + intros x w [].
    + intros _. rewrite Po, Ei. auto.
    + intros w H. apply add_in in H. destruct H as [H|[]]. pose proof (atLB_below l w H). lia.
    + intros w H. rewrite Po in H. exact (Seen o _ l Ro w H).
  - destruct He as (s & El & Es & A). rewrite El, Es in Ia. destruct Ia as [<-|[]].
    constructor; cbn [actx aslot aid areads awrites abnd apre]; try assumption; try reflexivity.
    + unfold parts_of. rewrite Es. apply in_or_app. left. left. reflexivity.
    + unfold first_part. rewrite El, Es. reflexivity.
    + intros x w H. apply in_map_iff in H. destruct H as (y & Q & Iy). injection Q as <- <-. rewrite Ei. split; [exact Es|]. split; [exact Iy|lia].
    + intros Q. destruct (Q eq_refl).
    + intros w H. apply add_in in H. destruct H as [H|H]; [pose proof (atB_below s w H); lia|]. pose proof (atSB_below s w H). lia.
    + intros w H. exact (Seen [] _ s ltac:(intros y v []) w H).
  - destruct He as (l & o & El & A & Ob & _ & B). rewrite El in Ia. destruct Ia as [<-|[]].
    assert (Po : partobs t l = o) by (unfold partobs; rewrite A; reflexivity).
    assert (Ro : forall y w, In (y, Some w) o -> w < l).
    { intros y w H. apply (obs_below l _ y w A). cbn [pobs]. right. exact H. }
    constructor; cbn [actx aslot aid areads awrites abnd apre]; try assumption; try reflexivity.
    + unfold parts_of. rewrite El. apply in_or_app. right. left. reflexivity.
    + unfold first_part. rewrite El. reflexivity.
    + intros x w H. destruct (eok e).
      * destruct B as (_ & Es & _). rewrite Es in H. apply in_map_iff in H. destruct H as (y & Q & Iy). injection Q as <- <-.
        rewrite Ei. split; [exact Es|]. split; [exact Iy|lia].
      * rewrite B in H. destruct H.
    + intros _. rewrite Po, Ei. auto.
    + intros w H. apply add_in in H. destruct H as [H|H]; [pose proof (atLB_below l w H); lia|].
      destruct (eok e).
      * destruct B as (_ & Es & _). rewrite Es in H. pose proof (atSB_below (S l) w H). lia.
      * rewrite B in H. destruct H.
    + intros w H. rewrite Po in H. exact (Seen o _ l Ro w H).
Qed.

(* one part, one evaluation *)
Lemma one_eval : forall c1 e1 c2 e2 n, c1 < length p -> c2 < length p -> In e1 (E c1) -> In e2 (E c2) ->
  In n (parts_of e1) -> In n (parts_of e2) -> c1 = c2 /\ e1 = e2.
Proof.
  intros c1 e1 c2 e2 n L1 L2 I1 I2 P1 P2.
  destruct (holds_parts t c1 e1 n (E_holds c1 e1 L1 I1) P1) as (q1 & A1 & B1).
  destruct (holds_parts t c2 e2 n (E_holds c2 e2 L2 I2) P2) as (q2 & A2 & B2).
  assert (c1 = c2) by congruence. replace c2 with c1 in * by assumption. split; [reflexivity|].
  destruct (lt_eq_lt_dec (eslot e1) (eslot e2)) as [[L|Q]|L].
  - pose proof (E_order c1 L1 e1 e2 n n I1 I2 L P1 P2). lia.
  - apply (outs_one p c1 t N e1 e2 I1 I2 Q).
  - pose proof (E_order c1 L1 e2 e1 n n I2 I1 L P2 P1). lia.
Qed.
Lemma same_aid : forall a b c1 e1 c2 e2, acc_is a c1 e1 -> acc_is b c2 e2 -> aid a = aid b -> c1 = c2 /\ e1 = e2.
Proof.
  intros a b c1 e1 c2 e2 A B Q. apply (one_eval c1 e1 c2 e2 (aid a) (ai_c _ _ _ A) (ai_c _ _ _ B) (ai_e _ _ _ A) (ai_e _ _ _ B) (ai_part _ _ _ A)).
  rewrite Q. exact (ai_part _ _ _ B).
Qed.

Definition wos (x : cell) : list wid :=
  filter (fun n => match nth_error t n with Some q => writes x q | None => false end) (seq 0 (length t)).
Lemma seq_sorted : forall n s (f : nat -> bool), StronglySorted lt (filter f (seq s n)).
Proof.
  induction n as [|n IH]; intros s f; [constructor|]. cbn [seq filter]. destruct (f s); [|apply IH].
  constructor; [apply IH|]. apply Forall_forall. intros x Ix. apply filter_In in Ix. destruct Ix as [Ix _].
  apply in_seq in Ix. lia.
Qed.
Lemma wos_in : forall x n, In n (wos x) <-> exists q, nth_error t n = Some q /\ writes x q = true.
Proof.
  intros x n. unfold wos. rewrite filter_In, in_seq. split.
  - intros [_ H]. destruct (nth_error t n) as [q|]; [eauto|discriminate].
  - intros (q & A & B). rewrite A. split; [|exact B]. assert (n < length t) by (apply nth_error_Some; congruence). lia.
Qed.
(* a write stands in an access *)
Lemma write_access : forall x n, In n (wos x) -> exists a, In a (accs p N t) /\ In (x, n) (awrites a).
Proof.
  intros x n H. apply wos_in in H. destruct H as (q & Q & Wx).
  destruct (inv_plain _ _ _ _ I n q Q) as (Lc & _ & _ & _ & _).
  destruct (own_in (pctx q) n Lc ltac:(exists q; auto)) as (e & Ie & Pn).
  pose proof (E_holds _ e Lc Ie) as He.
  assert (Es : esp e = Some n /\ isacc (ei e) = true /\ In x (icells (ei e))).
  { unfold writes in Wx. apply memn_in in Wx. unfold holds in He. unfold parts_of in Pn. apply in_app_iff in Pn.
    destruct (ei e) as [md xs gd|md xs gd v|md xs gd ex nw|f|] eqn:Ei; [| | | |destruct He].
    - destruct He as (l & o & El & Es & A & _). rewrite Es, El in Pn. destruct Pn as [[]|[<-|[]]].
      rewrite Q in A. injection A as A. rewrite A in Wx. destruct Wx.
    - destruct He as (s & El & Es & A). rewrite Es, El in Pn. destruct Pn as [[<-|[]]|[]].
      rewrite Q in A. injection A as A. rewrite A in Wx. cbn in Wx. auto.
    - destruct He as (l & o & El & A & _ & _ & B). rewrite El in Pn. destruct (eok e) eqn:Ok.
      + destruct B as (_ & Es & B). rewrite Es in Pn. destruct Pn as [[<-|[]]|[<-|[]]].
        * rewrite Q in B. injection B as B. rewrite B in Wx. cbn in Wx. auto.
        * rewrite Q in A. injection A as A. rewrite A in Wx. destruct Wx.
      + rewrite B in Pn. destruct Pn as [[]|[<-|[]]]. rewrite Q in A. injection A as A. rewrite A in Wx. destruct Wx.
    - destruct He as (s & El & Es & A). rewrite Es, El in Pn. destruct Pn as [[<-|[]]|[]].
      rewrite Q in A. injection A as A. rewrite A in Wx. destruct Wx. }
  destruct Es as (Es & Is & Ix).
  assert (Ma : exists a, In a (mkacc t (knows t) (pctx q) e) /\ In (x, n) (awrites a)).
  { unfold mkacc. rewrite Is, Es. cbn [negb]. destruct (elp e) as [l|]; eexists; (split; [left; reflexivity|]);
      cbn [awrites]; apply in_map_iff; exists x; auto. }
  destruct Ma as (a & Ma & Wa). exists a. split; [|exact Wa]. unfold accs. apply in_flat_map. exists (pctx q).
  split; [apply in_seq; lia|]. apply in_flat_map. exists e. split; [|exact Ma]. rewrite actual_E. apply -> in_rev. exact Ie.
Qed.
Lemma access_write : forall a x n, In a (accs p N t) -> In (x, n) (awrites a) -> In n (wos x).
Proof.
  intros a x n Ia Wa. destruct (acc_char a Ia) as (c & e & A). destruct (ai_wr _ _ _ A x n Wa) as (Es & Ix & _).
  pose proof (E_holds c e (ai_c _ _ _ A) (ai_e _ _ _ A)) as He. apply wos_in. unfold holds in He. unfold writes.
  destruct (ei e) as [md xs gd|md xs gd v|md xs gd ex nw|f|]; [| | | |destruct He].
  - destruct He as (l & o & _ & Es9 & _). congruence.
  - destruct He as (s & _ & Es9 & Q). rewrite Es in Es9. injection Es9 as <-. eexists. split; [exact Q|].
    cbn [pkd wcells]. apply memn_in. exact Ix.
  - destruct He as (l & o & _ & _ & _ & _ & B). destruct (eok e); [|congruence]. destruct B as (_ & Es9 & Q).
    rewrite Es in Es9. injection Es9 as ->. eexists. split; [exact Q|]. cbn [pkd wcells]. apply memn_in. exact Ix.
  - cbn [icells] in Ix. destruct Ix.
Qed.

Lemma writer_bound : forall x w u, writer (accs p N t) x w = Some u -> u <= w <= S u /\
  exists a c e, In a (accs p N t) /\ aid a = u /\ acc_is a c e /\ In (x, w) (awrites a).
Proof.
  intros x w u H. destruct (writer_some _ _ _ _ H) as (a & Ia & Q & Wa). destruct (acc_char a Ia) as (c & e & A).
  destruct (ai_wr _ _ _ A x w Wa) as (_ & _ & B). split; [lia|]. exists a, c, e. auto.
Qed.

(* every demand of the orders goes from an earlier part to a later one *)
Lemma chain_up : forall x u v, In (u, v) (chain (accs p N t) x (wos x)) -> u < v.
Proof.
  intros x u v H. destruct (chain_in _ _ _ _ _ H) as (l & a & b & r & Eo & Wa & Wb).
  assert (L : a < b) by (apply (sorted_adj (wos x) a b r); [apply seq_sorted|eauto]).
  destruct (writer_bound _ _ _ Wa) as (Ba & aa & ca & ea & _ & Qa & Aa & Ia).
  destruct (writer_bound _ _ _ Wb) as (Bb & ab & cb & eb & _ & Qb & Ab & Ib).
  destruct (Nat.eq_dec u v) as [Q|]; [|lia]. exfalso.
  destruct (same_aid aa ab ca ea cb eb Aa Ab ltac:(congruence)) as [_ <-].
  destruct (ai_wr _ _ _ Aa x a Ia) as (S1 & _). destruct (ai_wr _ _ _ Ab x b Ib) as (S2 & _). rewrite S1 in S2. injection S2. lia.
Qed.
Lemma reads_at : forall a c e x, acc_is a c e -> memn x (map fst (areads a)) = true ->
  obsat (areads a) x = lastw (firstn (aid a) t) x /\ In x (icells (ei e)) /\ elp e = Some (aid a).
Proof.
  intros a c e x A M. apply memn_in in M.
  assert (Ne : areads a <> []) by (intros Q; rewrite Q in M; destruct M).
  destruct (ai_rd _ _ _ A Ne) as [R El]. rewrite R in M |- *. unfold obs_at in M. rewrite map_map in M. cbn in M. rewrite map_id in M.
  split; [apply obsat_obs; exact M|auto].
Qed.
(* the part a load stands at writes nothing *)
Lemma load_no_write : forall a c e x, acc_is a c e -> elp e = Some (aid a) -> ~ In (aid a) (wos x).
Proof.
  intros a c e x A El H. apply wos_in in H. destruct H as (q & Q & Wx).
  pose proof (E_holds c e (ai_c _ _ _ A) (ai_e _ _ _ A)) as He. unfold holds in He.
  destruct (ei e) as [md xs gd|md xs gd v|md xs gd ex nw|f|]; [| | | |destruct He].
  - destruct He as (l & o & El9 & _ & Q9 & _). assert (l = aid a) by congruence. subst l. rewrite Q in Q9. injection Q9 as ->. discriminate Wx.
  - destruct He as (s & El9 & _). congruence.
  - destruct He as (l & o & El9 & Q9 & _). assert (l = aid a) by congruence. subst l. rewrite Q in Q9. injection Q9 as ->. discriminate Wx.
  - destruct He as (s & El9 & _). congruence.
Qed.
Lemma last_before : forall n x w, lastw (firstn n t) x = Some w -> w < n /\ In w (wos x).
Proof.
  intros n x w H. destruct (lastw_spec _ _ _ H) as (q & A & B & _). rewrite nth_error_firstn in A.
  destruct (Nat.ltb_spec w n); [|discriminate]. split; [assumption|]. apply wos_in. eauto.
Qed.
Lemma none_between : forall n x m, In m (wos x) -> m < n ->
  match lastw (firstn n t) x with None => False | Some w => m <= w end.
Proof.
  intros n x m H L. apply wos_in in H. destruct H as (q & Q & Wx).
  assert (Q9 : nth_error (firstn n t) m = Some q) by (rewrite nth_error_firstn; destruct (Nat.ltb_spec m n); [exact Q|lia]).
  destruct (lastw (firstn n t) x) as [w|] eqn:La.
  - destruct (lastw_spec _ _ _ La) as (q9 & _ & _ & Aft). destruct (le_lt_dec m w) as [|G]; [assumption|].
    rewrite (Aft m q G Q9) in Wx. discriminate.
  - rewrite (lastw_none _ _ La m q Q9) in Wx. discriminate.
Qed.
Lemma fr_up : forall x a u v, In a (accs p N t) -> In (u, v) (fr (accs p N t) x (wos x) a) -> u < v.
Proof.
  intros x a u v Ia H. destruct (acc_char a Ia) as (c & e & A). unfold fr in H.
  destruct (memn x (map fst (areads a))) eqn:M; cbn [negb] in H; [|destruct H].
  destruct (reads_at a c e x A M) as (Ob & _ & El).
  destruct (nextw (wos x) (obsat (areads a) x)) as [n|] eqn:Nx; [|destruct H].
  destruct (writer (accs p N t) x n) as [v9|] eqn:Wn; [|destruct H].
  destruct (Nat.eqb_spec v9 (aid a)) as [|Ne]; [destruct H|]. destruct H as [H|[]]. injection H as <- <-.
  destruct (writer_bound _ _ _ Wn) as (B & _).
  assert (Ln : aid a <= n).
  { destruct (le_lt_dec (aid a) n) as [|G]; [assumption|]. exfalso. rewrite Ob in Nx.
    assert (In_n : In n (wos x)).
    { destruct (lastw (firstn (aid a) t) x) as [w|] eqn:La.
      - destruct (last_before _ _ _ La) as [_ Iw]. exact (proj2 (next_above (wos x) w n (seq_sorted _ _ _) Iw Nx)).
      - unfold nextw in Nx. destruct (wos x) as [|z o]; [discriminate|]. injection Nx as <-. left. reflexivity. }
    pose proof (none_between (aid a) x n In_n G) as Nb. destruct (lastw (firstn (aid a) t) x) as [w|] eqn:La; [|exact Nb].
    destruct (last_before _ _ _ La) as [_ Iw]. destruct (next_above (wos x) w n (seq_sorted _ _ _) Iw Nx) as [Gt _]. lia. }
  destruct (lt_eq_lt_dec (aid a) v9) as [[|Q]|G]; [assumption|congruence|]. exfalso.
  assert (n = aid a) by lia. subst n. apply (load_no_write a c e x A El).
  destruct (writer_some _ _ _ _ Wn) as (b & Ib & _ & Wb). exact (access_write b x _ Ib Wb).
Qed.

Lemma ordered_build : ordered (tcells (accs p N t)) (accs p N t) wos.
Proof.
  set (A := accs p N t).
  assert (In_A : forall a, In a A -> exists c e, acc_is a c e) by exact acc_char.
  split; [|split; [|split; [|split]]].
  - intros x Nx. destruct (wos x) as [|n o] eqn:Q; [reflexivity|]. exfalso. apply Nx.
    destruct (write_access x n) as (a & Ia & Wa); [rewrite Q; left; reflexivity|].
    unfold tcells. apply nodup_In. apply in_flat_map. exists a. split; [exact Ia|]. apply in_or_app. right.
    apply in_map_iff. exists (x, n). auto.
  - intros x _. split; [apply NoDup_filter, seq_NoDup|]. intros w. rewrite in_writes_on. split.
    + apply write_access.
    + intros (a & Ia & Wa). exact (access_write a x w Ia Wa).
  - intros x _ a Ia. destruct (In_A a Ia) as (c & e & Ac). unfold atomicb.
    destruct (memn x (map fst (areads a))) eqn:M; [|reflexivity].
    destruct (memn x (map fst (awrites a))) eqn:M2; [|reflexivity]. cbn [andb negb orb].
    destruct (reads_at a c e x Ac M) as (Ob & Ix & El).
    apply memn_in in M2. apply in_map_iff in M2. destruct M2 as ([y w] & Q & Wa). cbn [fst] in Q. subst y.
    destruct (ai_wr _ _ _ Ac x w Wa) as (Es & _ & B).
    assert (Iw : In w (wos x)) by exact (access_write a x w Ia Wa).
    assert (Ws : w = S (aid a)).
    { destruct (Nat.eq_dec w (aid a)) as [->|]; [destruct (load_no_write a c e x Ac El Iw)|lia]. }
    assert (Nx : nextw (wos x) (obsat (areads a) x) = Some w).
    { rewrite Ob. destruct (lastw (firstn (aid a) t) x) as [v|] eqn:La.
      - destruct (last_before _ _ _ La) as [Lv Iv]. apply sorted_next; [apply seq_sorted|exact Iv|exact Iw|lia|].
        intros m Im Lm. destruct (le_lt_dec w m) as [|G]; [assumption|]. exfalso.
        assert (m <> aid a) by (intros ->; exact (load_no_write a c e x Ac El Im)).
        pose proof (none_between (aid a) x m Im ltac:(lia)) as Nb. rewrite La in Nb. lia.
      - apply sorted_first; [apply seq_sorted|exact Iw|]. intros m Im. destruct (le_lt_dec w m) as [|G]; [assumption|]. exfalso.
        assert (m <> aid a) by (intros ->; exact (load_no_write a c e x Ac El Im)).
        pose proof (none_between (aid a) x m Im ltac:(lia)) as Nb. rewrite La in Nb. exact Nb. }
    rewrite Nx. destruct (writer A x w) as [u|] eqn:Wr.
    + apply Nat.eqb_eq. destruct (writer_bound _ _ _ Wr) as (Bu & b & cb & eb & _ & Qb & Ab & Wb).
      destruct (ai_wr _ _ _ Ab x w Wb) as (Esb & _).
      assert (Pa : In w (parts_of e)) by (apply sp_in; exact Es).
      assert (Pb : In w (parts_of eb)) by (apply sp_in; exact Esb).
      destruct (one_eval c e cb eb w (ai_c _ _ _ Ac) (ai_c _ _ _ Ab) (ai_e _ _ _ Ac) (ai_e _ _ _ Ab) Pa Pb) as [_ <-].
      pose proof (ai_fp _ _ _ Ac) as F1. pose proof (ai_fp _ _ _ Ab) as F2. congruence.
    + exfalso. unfold writer in Wr. destruct (find _ A) as [z|] eqn:F; [discriminate|].
      pose proof (find_none _ _ F a Ia) as Q. assert (existsb (fun xw => (fst xw =? x) && (snd xw =? w)) (awrites a) = true).
      { apply existsb_exists. exists (x, w). split; [exact Wa|]. cbn [fst snd]. rewrite !Nat.eqb_refl. reflexivity. }
      congruence.
  - intros x _. apply (acyclic_rank _ (fun n => n)). apply forallb_forall. intros [u v] H. cbn [fst snd].
    apply Nat.ltb_lt. unfold celledges in H. set (on := filter (oncell x) A) in H.
    assert (On : forall a, In a on -> In a A) by (intros a Ia; apply filter_In in Ia; apply Ia).
    apply in_app_iff in H. destruct H as [H|H]; [exact (chain_up x u v H)|].
    apply in_app_iff in H. destruct H as [H|H].
    { apply in_flat_map in H. destruct H as (a & Ia & H). exact (fr_up x a u v (On a Ia) H). }
    apply in_app_iff in H. destruct H as [H|H].
    { apply in_flat_map in H. destruct H as (a & Ia & H).
      destruct (obsat (areads a) x) as [w|] eqn:Ob; [|destruct H]. destruct (writer A x w) as [u9|] eqn:Wr; [|destruct H].
      destruct (u9 =? aid a); [destruct H|]. destruct H as [H|[]]. injection H as <- <-.
      destruct (writer_bound _ _ _ Wr) as (Bu & _). destruct (In_A a (On a Ia)) as (c & e & Ac).
      assert (w < aid a); [|lia].
      assert (Ne : areads a <> []) by (intros Q; rewrite Q in Ob; discriminate Ob).
      destruct (ai_rd _ _ _ Ac Ne) as [Rd _]. rewrite Rd in Ob. apply obsat_in in Ob. unfold obs_at in Ob.
      apply in_map_iff in Ob. destruct Ob as (y & Q & _). injection Q as _ Q. exact (proj1 (last_before _ _ _ Q)). }
    apply in_app_iff in H. destruct H as [H|H].
    { apply in_flat_map in H. destruct H as (a & Ia & H). apply in_flat_map in H. destruct H as (b & Ib & H).
      destruct ((actx a =? actx b) && (aslot a <? aslot b)) eqn:Q; [|destruct H]. destruct H as [H|[]]. injection H as <- <-.
      apply andb_true_iff in Q. destruct Q as [Q1 Q2]. apply Nat.eqb_eq in Q1. apply Nat.ltb_lt in Q2.
      destruct (In_A a (On a Ia)) as (c1 & e1 & A1). destruct (In_A b (On b Ib)) as (c2 & e2 & A2).
      assert (c1 = c2) by (rewrite <- (ai_ctx _ _ _ A1), <- (ai_ctx _ _ _ A2); exact Q1). subst c2.
      apply (E_order c1 (ai_c _ _ _ A1) e1 e2); [exact (ai_e _ _ _ A1)|exact (ai_e _ _ _ A2)| |exact (ai_part _ _ _ A1)|exact (ai_part _ _ _ A2)].
      rewrite <- (ai_slot _ _ _ A1), <- (ai_slot _ _ _ A2). exact Q2. }
    apply in_flat_map in H. destruct H as (a & Ia & H). apply in_flat_map in H. destruct H as (w & Iw & H).
    destruct (writer A x w) as [u9|] eqn:Wr; [|destruct H]. destruct (Nat.eqb_spec u9 (aid a)) as [|Ne9]; [destruct H|]. destruct H as [H|[]].
    injection H as <- <-. destruct (writer_bound _ _ _ Wr) as (Bu & _). destruct (In_A a (On a Ia)) as (c & e & Ac).
    pose proof (ai_bnd _ _ _ Ac w Iw). lia.
  - apply (acyclic_rank _ (fun n => n)). apply forallb_forall. intros [u v] H. cbn [fst snd].
    apply Nat.ltb_lt. unfold comedges in H. apply in_app_iff in H. destruct H as [H|H].
    { apply in_flat_map in H. destruct H as (x & _ & H). apply in_app_iff in H. destruct H as [H|H]; [exact (chain_up x u v H)|].
      apply in_flat_map in H. destruct H as (a & Ia & H). apply filter_In in Ia. exact (fr_up x a u v (proj1 Ia) H). }
    unfold edges6 in H. apply in_flat_map in H. destruct H as (a & Ia & H). apply in_flat_map in H. destruct H as (w & Iw & H).
    destruct (writer_any A w) as [u9|] eqn:Wr; [|destruct H]. destruct (u9 =? aid a); [destruct H|]. destruct H as [H|[]].
    injection H as <- <-. destruct (In_A a Ia) as (c & e & Ac). pose proof (ai_pre _ _ _ Ac w Iw).
    unfold writer_any in Wr. destruct (find _ A) as [b|] eqn:F; [|discriminate]. injection Wr as <-.
    apply find_some in F. destruct F as [Ib M]. apply memn_in in M. apply in_map_iff in M. destruct M as ([y z] & Q & Wb).
    cbn [snd] in Q. subst z. destruct (In_A b Ib) as (cb & eb & Ab). destruct (ai_wr _ _ _ Ab y w Wb) as (_ & _ & Bb). lia.
Qed.
End Finish.

(* ---------- every interleaving is admitted; no joint access stores back in it ---------- *)
Section Theorem_.
Context {Ini : Init}.
Variables (p : prog) (N : nat).
Hypotheses (W : wf p) (Cf : cellful p).

Lemma inv_start : Inv p N (ssinit_of init) [].
Proof.
  constructor.
  - constructor.
  - intros c L. constructor; cbn.
    + lia.
    + intros j. reflexivity.
    + reflexivity.
    + intros n. split; [intros []|]. intros (q & A & _). destruct n; discriminate.
    + intros e [].
    + intros e1 e2 n1 n2 [].
  - intros x. reflexivity.
  - intros n q H. destruct n; discriminate.
  - intros n q H. destruct n; discriminate.
Qed.
Lemma inv_run_all : forall l s, srunI p init l s -> (forall c, c < length p -> sp s c <= N) -> exists t, Inv p N s t.
Proof.
  intros l s R. induction R as [|l s e s' R IH S_]; intros Le.
  - exists []. exact inv_start.
  - destruct (step_shape_ p s e s' S_) as (_ & Sps & _).
    assert (Le0 : forall c, c < length p -> sp s c <= N).
    { intros c L. specialize (Le c L). rewrite Sps in Le. destruct (Nat.eqb_spec c (sx e)) as [Ec|]; [rewrite Ec in *; lia|lia]. }
    destruct (IH Le0) as (t & I). apply (inv_step p N W Cf s e s' t I S_).
    intros L. specialize (Le (sx e) L). rewrite Sps, Nat.eqb_refl in Le. lia.
Qed.

Lemma val_last : forall t x, match rev (wos t x) with [] => init x | w :: _ => wval t w x end = val t x.
Proof.
  intros t x.
  assert (E : forall t, rev (wos t x) = match lastw t x with None => [] | Some w => w :: tl (rev (wos t x)) end).
  { induction t0 as [|q t0 IH] using rev_ind; [reflexivity|].
    assert (S9 : wos (t0 ++ [q]) x = wos t0 x ++ (if writes x q then [length t0] else [])).
    { unfold wos. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, filter_app. cbn [filter plus].
      rewrite (nth_error_app2 t0 [q] (le_n _)), Nat.sub_diag. cbn [nth_error]. f_equal.
      apply filter_ext_in. intros n In_. apply in_seq in In_. rewrite nth_error_app1 by lia. reflexivity. }
    rewrite S9, rev_app_distr, lastw_snoc. destruct (writes x q); cbn [rev app]; [reflexivity|exact IH]. }
  unfold val. rewrite (E t). destruct (lastw t x); reflexivity.
Qed.

(* the step of M.2.6.10: an interleaving is an admissible execution without a store back *)
Lemma interleaving_admitted : forall l g, srunI p init l g -> (forall c, c < length p -> sp g c = N) ->
  (forall c k, c < length p -> N <= k -> ins p c k (sr g c) = INop) ->
  exists t wo, admissible p N t wo /\ no_assumption t /\ ends p N t /\
    (forall n q xs vs l0, nth_error t n = Some q -> pkd q <> KCs xs vs l0 false) /\
    (forall c j, c < length p -> j < N -> sr g c j = outreg p N t c j) /\ (forall x, sm g x = outmem t wo x) /\
    (forall n q, nth_error t n = Some q -> inorder p (firstn n t) q N = true).
Proof.
  intros l g R Done Over.
  destruct (inv_run_all l g R ltac:(intros c L; rewrite (Done c L); lia)) as (t & I).
  exists t, (wos t).
  assert (Rg : forall c, c < length p -> forall j, actregs p t c N j = sr g c j).
  { intros c L j. pose proof (co_regs _ _ _ _ _ (inv_ctx _ _ _ _ I c L) j) as Q. rewrite (Done c L) in Q. exact Q. }
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - split; [exact (inv_run _ _ _ _ I)|]. split; [exact (finished p N g t I Done)|exact (ordered_build p N g t I Done)].
  - intros n q H. destruct (inv_plain _ _ _ _ I n q H) as (_ & P9 & R9 & _). split; assumption.
  - intros c k Lk. destruct (le_lt_dec (length p) c) as [G|L]; [apply no_ctx; exact G|].
    destruct (W c k (sr g c) (actregs p t c N)) as [E _]; [intros j _; symmetry; apply Rg; exact L|].
    rewrite <- E. apply Over; assumption.
  - intros n q xs vs l0 H K. destruct (inv_plain _ _ _ _ I n q H) as (_ & _ & _ & _ & A). rewrite K in A.
    destruct A as [A _]. discriminate A.
  - intros c j L _. unfold outreg. symmetry. apply Rg. exact L.
  - intros x. unfold outmem. rewrite val_last. apply (inv_mem _ _ _ _ I).
  - exact (inv_ord _ _ _ _ I).
Qed.
End Theorem_.

(* M.2.6.7 *)
Lemma write_back : forall {Ini : Init} p N t wo, wf p -> cellful p -> race_free_all p init ->
  admissible p N t wo -> ends p N t ->
  exists t' wo', admissible p N t' wo' /\ no_assumption t' /\ ends p N t' /\
    (forall n q xs vs l, nth_error t' n = Some q -> pkd q <> KCs xs vs l false) /\
    (forall c j, c < length p -> j < N -> outreg p N t' c j = outreg p N t c j) /\
    (forall x, outmem t' wo' x = outmem t wo x) /\
    (forall n q, nth_error t' n = Some q -> inorder p (firstn n t') q N = true).
Proof.
  intros Ini p N t wo W Cf F Ad En.
  destruct (race_free_sc_unbounded p N t wo W Cf Ad En F) as (l & g & R & Sp & Fin & Sr & Sm).
  assert (Over : forall c k, c < length p -> N <= k -> ins p c k (sr g c) = INop).
  { intros c k L Lk. apply Fin. rewrite (Sp c L). exact Lk. }
  destruct (interleaving_admitted p N W Cf l g R Sp Over) as (t' & wo' & Ad' & Na' & En' & Nb & Sr' & Sm' & Io').
  exists t', wo'. split; [exact Ad'|]. split; [exact Na'|]. split; [exact En'|]. split; [exact Nb|]. split.
  - intros c j L Lj. rewrite <- (Sr' c j L Lj). exact (Sr c j L Lj).
  - split; [|exact Io']. intros x. rewrite <- (Sm' x). apply Sm.
Qed.
