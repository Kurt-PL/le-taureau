(* Replay: a list of access and guard() evaluations of a finished execution that is closed under
   programme order and in which each load stands where its observed write is the last one can be
   performed, in that order, by the interleaving machine, with the execution's values.

   This is Fenced.consume with guard() evaluations as places of their own, any order of the nodes,
   and a record of the events. *)
From Stdlib Require Import Arith Lia List Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Orders AccessFacts Fenced Persistence.
Import ListNotations.

Section WithInit.
Context {Ini : Init}.
Section Main.
Variables (p : prog) (N : nat) (T : trace).
Hypotheses (W : wf p) (CF : cellful p) (Bd : bounded p N).
Hypotheses (R : run p N T) (Fin : finishedb p N T = true).
Let A := accs p N T.
Let Wfa : awf (tcells A) A := accs_awf p N T R Fin.
Notation rf_ := (rf p N T).

Inductive node : Type := NA (a : acc) | NG (c k : nat).
Definition nc (n : node) : nat := match n with NA a => actx a | NG c _ => c end.
Definition nk (n : node) : nat := match n with NA a => aslot a | NG _ k => k end.
Definition accof (l : list node) : list acc := flat_map (fun n => match n with NA a => [a] | NG _ _ => [] end) l.
(* an access, or the last evaluation of a guard(), that the execution evaluates at slot j *)
Definition sync (c j : nat) : Prop := executes (ins p c j (rf_ c)) (rf_ c) = true /\
  (isacc (ins p c j (rf_ c)) = true \/ isw p c (rf_ c) j = true).
Definition okn (n : node) : Prop :=
  match n with NA a => In a A | NG c k => k < N /\ sync c k /\ isw p c (rf_ c) k = true end.
(* the events that are accesses or guard() *)
Definition shown (e : sev) : bool := match sacc e with Some _ => true | None => sg e end.
Definition eokat (c k : nat) : bool :=
  match find (fun e => Nat.eqb (eslot e) k) (outs (St p c T N)) with Some e => eok e | None => false end.
(* whether the access at slot k of c writes *)
Definition wflag (c k : nat) : bool :=
  match ins p c k (rf_ c) with ISt _ _ _ _ => true | ICas _ _ _ _ _ => eokat c k | _ => false end.
Definition matches (n : node) (e : sev) : Prop :=
  sx e = nc n /\ sk e = nk n /\
  match n with
  | NA a => sg e = false /\ sacc e = Some (icells (ins p (nc n) (nk n) (rf_ (nc n))), wflag (nc n) (nk n))
  | NG _ _ => sg e = true /\ sacc e = None
  end.

(* the next slot of c after the nodes of l *)
Definition nxtn (c : nat) (l : list node) : nat := fold_left (fun m n => if Nat.eqb (nc n) c then S (nk n) else m) l 0.
Lemma nxtn_snoc : forall c l n, nxtn c (l ++ [n]) = if Nat.eqb (nc n) c then S (nk n) else nxtn c l.
Proof. intros. unfold nxtn. rewrite fold_left_app. reflexivity. Qed.
Lemma nxtn_last : forall c l, nxtn c l = 0 \/
  exists k1 z k2, l = k1 ++ z :: k2 /\ nc z = c /\ nxtn c l = S (nk z) /\ forall b, In b k2 -> nc b <> c.
Proof.
  intros c l. induction l as [|a l IH] using rev_ind; [left; reflexivity|]. rewrite nxtn_snoc.
  destruct (Nat.eqb_spec (nc a) c) as [E|E].
  - right. exists l, a, []. repeat split; auto.
  - destruct IH as [H|(k1 & z & k2 & El & Cz & Nz & H)]; [auto|]. right. exists k1, z, (k2 ++ [a]).
    rewrite El, <- app_assoc. split; [reflexivity|]. split; [exact Cz|]. split; [rewrite <- El; exact Nz|].
    intros b I. apply in_app_iff in I. destruct I as [I|[<-|[]]]; auto.
Qed.

Section Line.
Variable L : list node.
Hypothesis Nd : NoDup (map (fun n => (nc n, nk n)) L).
Hypothesis Ok : forall n, In n L -> okn n.
Hypothesis Po : forall h n t, L = h ++ n :: t -> forall j, j < nk n -> sync (nc n) j ->
  exists m, In m h /\ nc m = nc n /\ nk m = j.
Hypothesis Rd : forall h a t x, L = h ++ NA a :: t -> reads a x -> M T (accof h) x = osym T (areads a) x.

Lemma place_once : forall h n t m, L = h ++ n :: t -> In m h -> nc m = nc n -> nk m = nk n -> False.
Proof.
  intros h n t m E I C K. rewrite E, map_app in Nd. cbn [map] in Nd. apply NoDup_remove_2 in Nd.
  apply Nd. apply in_or_app. left. apply in_map_iff. exists m. split; [congruence|exact I].
Qed.
Lemma node_sync : forall n, okn n -> nk n < N /\ sync (nc n) (nk n).
Proof.
  intros [a|c k] H; cbn [okn nc nk] in *; [|tauto].
  destruct (acc_of p N T a H) as (e & Ae & Ma). destruct (fields T _ _ _ Ma) as (Ac & _ & _ & Sa & _).
  destruct (ev_ins p N T W (actx a) e (proj2 Ae)) as (Ei & Xe & Lk). rewrite <- Sa in Ei, Lk.
  split; [exact Lk|]. split; [rewrite <- Ei; exact Xe|left; rewrite <- Ei; exact Ac].
Qed.
(* the nodes of one context come in slot order *)
Lemma below_nxtn : forall h t b, L = h ++ t -> In b h -> nk b < nxtn (nc b) h.
Proof.
  intros h t b E I. set (c := nc b). destruct (nxtn_last c h) as [H|(k1 & z & k2 & El & Cz & Nz & H)].
  - exfalso. assert (G : forall l, In b l -> nxtn c l <> 0).
    { induction l as [|y l IH] using rev_ind; intros J; [destruct J|]. rewrite nxtn_snoc.
      destruct (Nat.eqb_spec (nc y) c); [lia|]. apply IH. apply in_app_iff in J. destruct J as [J|[<-|[]]]; auto. contradiction. }
    exact (G h I H).
  - rewrite Nz. rewrite El in I. apply in_app_iff in I. destruct I as [I|[<-|I]].
    + destruct (lt_eq_lt_dec (nk z) (nk b)) as [[Q|Q]|Q]; [exfalso| |lia].
      * (* z is below b in programme order but placed after it *)
        apply in_split in I. destruct I as (p1 & p2 & Ek).
        assert (Eb : L = p1 ++ b :: (p2 ++ z :: k2 ++ t)).
        { rewrite E, El, Ek. repeat (rewrite <- ?app_assoc; cbn [app]). reflexivity. }
        assert (Ez : L = k1 ++ z :: (k2 ++ t)) by (rewrite E, El, <- app_assoc; reflexivity).
        assert (Iz : In z L) by (rewrite Ez; apply in_or_app; right; left; reflexivity).
        destruct (node_sync z (Ok z Iz)) as [_ Sz]. rewrite Cz in Sz. fold c in Sz.
        destruct (Po p1 b _ Eb (nk z) Q) as (m & Im & Cm & Km); [exact Sz|].
        apply (place_once k1 z (k2 ++ t) m Ez); [rewrite Ek; apply in_or_app; left; exact Im|unfold c in *; congruence|exact Km].
      * exfalso. apply (place_once k1 z (k2 ++ t) b); [rewrite E, El, <- app_assoc; reflexivity|exact I|unfold c in Cz; congruence|symmetry; exact Q].
    + lia.
    + destruct (H b I eq_refl).
Qed.

(* a state of the execution's registers has its guard()s *)
Lemma isw_state : forall c s m pos, is_state p N T m pos s -> pos c < N -> isw p c (sr s c) (pos c) = isw p c (rf_ c) (pos c).
Proof.
  intros c s m pos (_ & _ & Sr) Lp. apply isw_ext. intros j Lj. apply (W c j). intros i Li. rewrite Sr.
  destruct (Nat.ltb_spec i (pos c)); [reflexivity|lia].
Qed.
(* ---------- passing slots that are neither ---------- *)
Lemma pass_one' : forall c l s m pos, reach p l s -> is_state p N T m pos s -> pos c < N -> ~ sync c (pos c) ->
  exists ext s', reach p (l ++ ext) s' /\ is_state p N T m (upd pos c (S (pos c))) s' /\ filter shown ext = [].
Proof.
  intros c l s m pos Rs St_ Lk H. set (k := pos c) in *.
  destruct (sr_ins p N T W c k s m pos St_ eq_refl Lk) as [Ei Ev]. pose proof St_ as (Sm & Sp & Sr).
  assert (Spc : sp s c = k) by apply Sp.
  assert (Go : forall e s', sstep p s e s' -> sm s' = sm s -> (forall d, sp s' d = upd (sp s) c (S k) d) -> sr s' = sr s ->
                rf_ c k = 0 -> shown e = false ->
                exists ext s', reach p (l ++ ext) s' /\ is_state p N T m (upd pos c (S k)) s' /\ filter shown ext = []).
  { intros e s' St1 Em Ep Er Z Sh. exists [e], s'. split; [exact (sriS p init l s e s' Rs St1)|].
    split; [|cbn [filter]; rewrite Sh; reflexivity].
    split; [intros x; rewrite Em; apply Sm|]. split.
    - intros d. rewrite Ep. unfold upd. destruct (Nat.eqb_spec d c); [reflexivity|apply Sp].
    - intros d j. rewrite Er. unfold upd. destruct (Nat.eqb_spec d c) as [->|]; [|apply Sr].
      apply (regs_keep p N T); [exact Z|]. intros j0. apply Sr. }
  unfold sync in H.
  destruct (ins p c k (rf_ c)) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|] eqn:I.
  1,2,3: assert (X : executes (ins p c k (rf_ c)) (rf_ c) = false)
           by (rewrite I; destruct (executes _ (rf_ c)) eqn:X; auto; destruct H; split; [reflexivity|left; reflexivity]);
    assert (Z : rf_ c k = 0) by (apply (rf_zero p N T W); auto);
    rewrite I in X;
    eapply Go; [apply ss_skip with (i := ins p c k (rf_ c)) (c := c); rewrite ?Spc; [rewrite Ei, I; reflexivity|rewrite I; reflexivity|
                  rewrite I; unfold icond; rewrite Ev; exact X]
               |reflexivity|intros d; cbn [sp]; rewrite Spc; reflexivity|reflexivity|exact Z|reflexivity].
  - assert (Z : rf_ c k = 0) by (apply (rf_zero p N T W); auto; right; rewrite I; reflexivity).
    eapply Go; [apply ss_fn with (c := c) (f := g); rewrite Spc, Ei; reflexivity|reflexivity|
                intros d; cbn [sp]; rewrite Spc; reflexivity|reflexivity|exact Z|].
    unfold shown. cbn [sacc sg]. rewrite Spc. unfold k. rewrite (isw_state c s m pos St_ Lk). fold k.
    destruct (isw p c (rf_ c) k) eqn:Iw; [|reflexivity]. exfalso. apply H. split; [reflexivity|right; reflexivity].
  - assert (Z : rf_ c k = 0) by (apply (rf_zero p N T W); auto; right; rewrite I; reflexivity).
    eapply Go; [apply ss_nop with (c := c); rewrite Spc, Ei; reflexivity|reflexivity|
                intros d; cbn [sp]; rewrite Spc; reflexivity|reflexivity|exact Z|reflexivity].
Qed.
Lemma pass_to' : forall n c l s m pos, reach p l s -> is_state p N T m pos s -> pos c + n <= N ->
  (forall j, pos c <= j < pos c + n -> ~ sync c j) ->
  exists ext s' pos', reach p (l ++ ext) s' /\ is_state p N T m pos' s' /\ pos' c = pos c + n /\
    (forall d, d <> c -> pos' d = pos d) /\ filter shown ext = [].
Proof.
  induction n as [|n IH]; intros c l s m pos Rs St_ Ln H.
  - exists [], s, pos. rewrite app_nil_r. split; [exact Rs|]. split; [exact St_|]. split; [apply plus_n_O|]. auto.
  - destruct (pass_one' c l s m pos Rs St_ ltac:(lia) (H (pos c) ltac:(lia))) as (e1 & s' & Rs' & St' & F1).
    set (pos1 := upd pos c (S (pos c))) in *.
    assert (P1 : pos1 c = S (pos c)) by (unfold pos1; apply upd_at).
    destruct (IH c (l ++ e1) s' m pos1 Rs' St') as (e2 & s2 & pos2 & Rs2 & St2 & E2 & O2 & F2).
    + lia.
    + intros j Lj. apply H. lia.
    + exists (e1 ++ e2), s2, pos2. rewrite app_assoc. split; auto. split; auto. split; [lia|]. split.
      * intros d Ne. rewrite O2 by exact Ne. unfold pos1, upd. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
      * rewrite filter_app, F1, F2. reflexivity.
Qed.

Lemma accof_snoc : forall h n, accof (h ++ [n]) = accof h ++ match n with NA a => [a] | NG _ _ => [] end.
Proof.
  intros. unfold accof. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. reflexivity.
Qed.

Theorem replay : exists sl s, reach p sl s /\ is_state p N T (M T (accof L)) (fun c => nxtn c L) s /\
  Forall2 matches L (filter shown sl).
Proof.
  assert (G : forall h t, L = h ++ t -> exists sl s, reach p sl s /\
            is_state p N T (M T (accof h)) (fun c => nxtn c h) s /\ Forall2 matches h (filter shown sl));
    [|exact (G L [] (eq_sym (app_nil_r _)))].
  intros h. induction h as [|n h IH] using rev_ind; intros t E.
  - exists [], (ssinit_of init). split; [constructor|]. split; [|constructor].
    split; [reflexivity|]. split; [reflexivity|]. intros c j. reflexivity.
  - assert (E' : L = h ++ n :: t) by (rewrite E, <- app_assoc; reflexivity).
    destruct (IH _ E') as (sl & s & Rs & St_ & F2). clear IH.
    remember (nc n) as c eqn:Hc. remember (nk n) as k eqn:Hk.
    assert (In_ : In n L) by (rewrite E'; apply in_or_app; right; left; reflexivity).
    pose proof (Ok n In_) as Okn. destruct (node_sync n Okn) as [Lk Sk]. rewrite <- Hc, <- Hk in *.
    assert (Low : nxtn c h <= k).
    { destruct (nxtn_last c h) as [H|(k1 & z & k2 & El & Cz & Nz & _)]; [lia|]. rewrite Nz.
      assert (Iz : In z h) by (rewrite El; apply in_or_app; right; left; reflexivity).
      destruct (lt_eq_lt_dec (nk z) k) as [[Q|Q]|Q]; [lia| |].
      - exfalso. apply (place_once h n t z E' Iz); congruence.
      - exfalso. apply in_split in Iz. destruct Iz as (p1 & p2 & Ek).
        assert (Ez : L = p1 ++ z :: (p2 ++ n :: t)).
        { rewrite E', Ek. repeat (rewrite <- ?app_assoc; cbn [app]). reflexivity. }
        destruct (Po p1 z _ Ez k Q) as (m & Im & Cm & Km); [rewrite Cz; exact Sk|].
        apply (place_once h n t m E'); [rewrite Ek; apply in_or_app; left; exact Im|congruence|congruence]. }
    assert (NoSync : forall j, nxtn c h <= j < nxtn c h + (k - nxtn c h) -> ~ sync c j).
    { intros j Lj S_. destruct (Po h n t E' j) as (m & Im & Cm & Km); [lia|congruence|].
      pose proof (below_nxtn h (n :: t) m E' Im) as B. replace (nc m) with c in B by congruence. lia. }
    destruct (pass_to' (k - nxtn c h) c sl s (M T (accof h)) (fun d => nxtn d h) Rs St_)
      as (ext & s1 & pos1 & Rs1 & St1 & P1 & O1 & F1); [lia|exact NoSync|].
    assert (Pc : pos1 c = k) by lia.
    destruct (sr_ins p N T W c k s1 _ pos1 St1 Pc Lk) as [Ri Rv]. pose proof St1 as (Sm & Sp & Sr).
    assert (Spc : sp s1 c = k) by (rewrite Sp; exact Pc).
    assert (Srk : forall j, sr s1 c j = if Nat.ltb j k then rf_ c j else 0) by (intros j; rewrite <- Pc; apply Sr).
    assert (Xk : executes (ins p c k (rf_ c)) (rf_ c) = true) by apply Sk.
    (* one step closes the case *)
    assert (Fin_ : forall ev_ s2, sstep p s1 ev_ s2 -> shown ev_ = true -> matches n ev_ ->
              (forall x, sm s2 x = M T (accof (h ++ [n])) x) ->
              (forall d, sp s2 d = upd (sp s1) c (S k) d) ->
              (forall d j, d <> c -> sr s2 d j = sr s1 d j) ->
              (forall j, sr s2 c j = if Nat.ltb j (S k) then rf_ c j else 0) ->
              exists sl2 s3, reach p sl2 s3 /\ is_state p N T (M T (accof (h ++ [n]))) (fun d => nxtn d (h ++ [n])) s3
                             /\ Forall2 matches (h ++ [n]) (filter shown sl2)).
    { intros ev_ s2 St2 Sh Mt Hm Hp Ho Hr. exists ((sl ++ ext) ++ [ev_]), s2.
      split; [exact (sriS p init (sl ++ ext) s1 ev_ s2 Rs1 St2)|].
      assert (Nx : forall d, nxtn d (h ++ [n]) = if Nat.eqb d c then S k else nxtn d h).
      { intros d. rewrite nxtn_snoc, <- Hc, <- Hk, Nat.eqb_sym. reflexivity. }
      split.
      - split; [exact Hm|]. split.
        + intros d. rewrite Hp, Nx. unfold upd. destruct (Nat.eqb_spec d c); [reflexivity|]. rewrite Sp. apply O1. assumption.
        + intros d j. rewrite Nx. destruct (Nat.eqb_spec d c) as [->|Ne]; [apply Hr|].
          rewrite Ho by exact Ne. rewrite Sr, O1 by exact Ne. reflexivity.
      - rewrite !filter_app, F1, app_nil_r. cbn [filter]. rewrite Sh. apply Forall2_app; [exact F2|]. constructor; [exact Mt|constructor]. }
    destruct n as [a|c0 k0]; cbn [okn nc nk] in Okn, Hc, Hk.
    2:{ (* a guard() *)
      subst c0 k0. destruct Okn as (_ & _ & Iw).
      assert (Ig' : exists f, ins p c k (rf_ c) = IFn f) by (destruct (isw_fn _ _ _ _ Iw); eauto). destruct Ig' as (f0 & Ig).
      assert (Sg1 : isw p c (sr s1 c) (sp s1 c) = true).
      { rewrite Spc, <- Pc, (isw_state c s1 _ pos1 St1), Pc by lia. exact Iw. }
      assert (Z : rf_ c k = 0) by (apply (rf_zero p N T W); auto; right; rewrite Ig; reflexivity).
      eapply Fin_.
      - apply ss_fn with (c := c) (f := f0). rewrite Spc, Ri. exact Ig.
      - unfold shown. cbn [sacc sg]. exact Sg1.
      - unfold matches. cbn [nc nk sx sk sg sacc]. rewrite Sg1, Spc. repeat split.
      - intros x. cbn [sm]. rewrite accof_snoc, app_nil_r. apply Sm.
      - intros d. cbn [sp]. rewrite Spc. reflexivity.
      - intros d j Ne. reflexivity.
      - intros j. cbn [sr]. apply (regs_keep p N T); [exact Z|exact Srk]. }
    (* an access *)
    rename Okn into Ia.
    destruct (acc_of p N T a Ia) as (e & Ae & Ma). rewrite <- Hc in Ae, Ma.
    destruct (fields T _ _ _ Ma) as (Ac & _ & _ & Sa & Ra & Wa & _). rewrite <- Hk in Sa.
    destruct Ae as [Lc Ie]. destruct (ev_ins p N T W c e Ie) as (Ei & Xe & Lk_). rewrite <- Sa in Ei, Lk_.
    assert (Ack : isacc (ins p c k (rf_ c)) = true) by (rewrite <- Ei; exact Ac).
    assert (Eok : eokat c k = eok e).
    { unfold eokat. rewrite Sa. change (outs (St p c T N)) with (fin p N T c). rewrite (find_slot p N T c e Ie). reflexivity. }
    pose proof (outs_vals p N T W R Fin c e Ie) as V. unfold ev_vals in V. rewrite <- Sa in V. cbv zeta in V.
    assert (Mem : forall q, areads a = partobs T q -> forall xs, (exists ql, nth_error T q = Some ql /\
                    (pkd ql = KLd xs \/ exists w, pkd ql = KCl xs w)) ->
                  map (sm s1) xs = map (osym T (partobs T q)) xs).
    { intros q Eq_ xs (ql & Hql & Kq). apply map_ext_in. intros x Ix. rewrite Sm.
      assert (Rdx : reads a x).
      { red. rewrite Eq_. unfold partobs. rewrite Hql. rewrite (load_cells p N T R q ql xs Hql Kq). exact Ix. }
      rewrite (Rd h a t x E' Rdx). rewrite Eq_. reflexivity. }
    assert (Upd : forall x, M T (accof (h ++ [NA a])) x =
               match esp e with
               | Some s0 => if existsb (Nat.eqb x) (icells (ei e)) then wval T s0 x else M T (accof h) x
               | None => M T (accof h) x end).
    { intros x. rewrite accof_snoc, M_snoc. unfold updm. rewrite Wa. destruct (esp e) as [s0|]; [|reflexivity].
      clear Wa. induction (icells (ei e)) as [|y ys IHy]; [reflexivity|]. cbn [map find fst existsb].
      rewrite (Nat.eqb_sym y x). destruct (Nat.eqb x y); [reflexivity|]. cbn [orb]. exact IHy. }
    assert (Mt : forall ev_, sx ev_ = c -> sk ev_ = k -> sg ev_ = false ->
                 sacc ev_ = Some (icells (ins p c k (rf_ c)), wflag c k) -> matches (NA a) ev_).
    { intros ev_ A1 A2 A3 A4. unfold matches. cbn [nc nk]. rewrite <- Hc, <- Hk. auto. }
    assert (Xs : icells (ins p c k (rf_ c)) = icells (ei e)) by (rewrite Ei; reflexivity).
    unfold wflag in Mt.
    destruct (ins p c k (rf_ c)) as [md xs cnd|md xs cnd v|md xs cnd en nw|g|] eqn:I; try discriminate Ack.
    + destruct V as (Rk & Es & q & ql & El & Hql & Kq & Sy). rewrite El in Ra. cbn [tyof icells] in Kq, Sy.
      assert (Mm : map (sm s1) (dd xs) = esym e).
      { rewrite Sy. apply (Mem q Ra). exists ql. auto. }
      eapply Fin_.
      * apply (ss_ld p s1 c md xs cnd); rewrite ?Spc; [rewrite Ri; reflexivity|].
        cbn [ieval] in Rv. injection Rv as Rv. rewrite Rv. exact Xk.
      * reflexivity.
      * apply Mt; cbn [sx sk sg sacc]; auto.
      * intros x. cbn [sm]. rewrite Upd, Es. apply Sm.
      * intros d. cbn [sp]. rewrite Spc. reflexivity.
      * intros d j Ne. cbn [sr]. unfold upd at 1. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
      * intros j. cbn [sr]. rewrite upd_at, Spc, Mm. apply (regs_next p N T); [symmetry; exact Rk|exact Srk].
    + destruct V as (El & s0 & qs & Es & Hs & Ks). cbn [tyof icells] in Ks.
      assert (Ev_ : v (sr s1 c) = v (rf_ c)) by (cbn [ieval] in Rv; injection Rv as _ Rv; exact Rv).
      assert (Z : rf_ c k = 0) by (apply (rf_zero p N T W); auto; right; rewrite I; reflexivity).
      eapply Fin_.
      * apply (ss_st p s1 c md xs cnd v); rewrite ?Spc; [rewrite Ri; reflexivity|].
        cbn [ieval] in Rv. injection Rv as Rv _. rewrite Rv. exact Xk.
      * reflexivity.
      * apply Mt; cbn [sx sk sg sacc]; auto.
      * intros x. cbn [sm]. rewrite Upd, Es, <- Xs. cbn [tyof icells]. unfold mupd, wval. rewrite Hs, Ks, Ev_.
        destruct (existsb _ _); [reflexivity|apply Sm].
      * intros d. cbn [sp]. rewrite Spc. reflexivity.
      * intros d j Ne. reflexivity.
      * intros j. cbn [sr]. apply (regs_keep p N T); [exact Z|exact Srk].
    + destruct V as (Rk & Ex & Evs_ & (q & El & Sy) & Stp_ & Okp). rewrite El in Ra. cbn [tyof icells] in Ex, Evs_, Sy, Stp_.
      assert (Ice : icells (ei e) = dd xs) by (rewrite <- Xs; reflexivity).
      assert (Xne : dd xs <> []).
      { change (icells (ICas md xs cnd en nw) <> []). rewrite <- I. apply CF. rewrite I. reflexivity. }
      assert (Kq : exists ql, nth_error T q = Some ql /\ (pkd ql = KLd (dd xs) \/ exists w, pkd ql = KCl (dd xs) w)).
      { destruct (ev_St p c T N e (run_linked p N _ R) Ie) as (Hl & _). destruct (Hl q El) as (ql & Hql & _ & _).
        exists ql. split; [exact Hql|]. right.
        pose proof (perform_lpok p T c [] [] true nuact N) as F. rewrite Forall_forall in F.
        assert (Ip : In e (perform p c T [] [] true nuact N)) by (apply (in_actual p N T); exact Ie).
        destruct (F e Ip q El ltac:(rewrite Ei; reflexivity)) as (q' & w & Hq' & _ & K').
        rewrite Hql in Hq'. injection Hq' as <-. rewrite Ice in K'. eauto. }
      assert (Mm : map (sm s1) (dd xs) = esym e) by (rewrite Sy; apply (Mem q Ra); exact Kq).
      assert (Ev1 : en (sr s1 c) = en (rf_ c) /\ nw (sr s1 c) = nw (rf_ c)).
      { cbn [ieval] in Rv. injection Rv as _ R1 R2. auto. }
      assert (Okk : fits_exp (projs (length (dd xs)) (en (sr s1 c))) (esym e) && eok e = eok e).
      { destruct (eok e) eqn:Oke; [|apply andb_false_r]. rewrite andb_true_r.
        destruct (final_ev p N T Fin c e Ie) as [_ Cs]. rewrite (proj1 Ev1), <- Ex.
        exact (Cs ltac:(rewrite Ei; reflexivity) Oke). }
      assert (Stv : forall s0, esp e = Some s0 -> exists qs vs l0, nth_error T s0 = Some qs /\
                 pkd qs = KCs (dd xs) vs l0 (eok e) /\ vs = (if eok e then evs e else esym e)).
      { intros s0 Es. destruct (stored p N T W R Fin c e s0 Ie) as (qs & l0 & Hs & Ks & _); [rewrite Ei; reflexivity|exact Es|].
        rewrite Ice in Ks. eauto 8. }
      eapply Fin_.
      * apply (ss_cas p s1 c md xs cnd en nw (eok e)); rewrite ?Spc; [rewrite Ri; reflexivity|].
        cbn [ieval] in Rv. injection Rv as Rv _ _. rewrite Rv. exact Xk.
      * reflexivity.
      * apply Mt; cbv zeta; cbn [sx sk sg sacc]; auto. rewrite Mm, Okk, Eok. reflexivity.
      * intros x. cbv zeta. cbn [sm]. rewrite Mm, Okk, Upd, Ice.
        destruct (eok e) eqn:Oke.
        -- destruct (esp e) as [s0|] eqn:Es; [|destruct (Okp eq_refl eq_refl)].
           destruct (Stv s0 eq_refl) as (qs & vs & l0 & Hs & Ks & Vs).
           unfold mupd, wval. rewrite Hs, Ks, Vs, Evs_, (proj2 Ev1). destruct (existsb _ _); [reflexivity|apply Sm].
        -- destruct (esp e) as [s0|] eqn:Es; [|apply Sm].
           destruct (Stv s0 eq_refl) as (qs & vs & l0 & Hs & Ks & Vs).
           destruct (existsb (Nat.eqb x) (dd xs)) eqn:Mx; [|apply Sm].
           unfold wval. rewrite Hs, Ks, Vs, <- Mm, Sm.
           clear - Mx Sm. induction (dd xs) as [|y ys IHy]; [discriminate|]. cbn [existsb] in Mx. cbn [map cval].
           destruct (Nat.eqb_spec x y) as [Exy|Ne]; [rewrite Exy, Sm; reflexivity|]. exact (IHy Mx).
      * intros d. cbv zeta. cbn [sp]. rewrite Spc. reflexivity.
      * intros d j Ne. cbv zeta. cbn [sr]. unfold upd at 1. destruct (Nat.eqb_spec d c); [contradiction|reflexivity].
      * intros j. cbv zeta. cbn [sr]. rewrite upd_at, Spc, Mm, Okk. apply (regs_next p N T); [symmetry; exact Rk|exact Srk].
Qed.
End Line.
End Main.
End WithInit.
