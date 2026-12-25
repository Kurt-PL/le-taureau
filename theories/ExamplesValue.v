(* 8.6, 05.md: a compare and swap compares VALUES.  A bool takes its value from the low bit of its
   cell, so the symbols 0 and 2 both represent false; true is 1.  A lock is taken by
   *&atomic mut x >.< false then true.  It is taken from either representation of false, and never
   from true. *)
From Stdlib Require Import List Arith Lia Bool.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Statements Certain Textual Unbounded.
Import ListNotations.

Definition false_ : val := vcode [0; 2].
Lemma two_false : forall u, represents false_ u = true <-> u = 0 \/ u = 2.
Proof. intros u. unfold false_. rewrite represents_code. cbn. intuition. Qed.

Definition four (v : val) : val := v mod 4.
(* the initial symbol of every cell is s *)
Definition cells (s : val) : Init := mkInit (fun _ => s) (fun n v => enc (map four (projs n v))).
Definition lk : nat -> regs -> instr := fun k _ =>
  match k with 0 => ICas ty0 [0] (fun _ => true) (fun _ => false_) (fun _ => 1) | _ => INop end.
Definition pl : prog := [lk].
Definition S4 (v : val) : Prop := v < 4.

Lemma lk_ins : forall c k r, ins pl c k r = match c, k with 0, 0 => lk 0 r | _, _ => INop end.
Proof. intros [|c] [|k] r; unfold ins, code, pl; cbn; auto; destruct c; reflexivity. Qed.

Lemma cl_cas : forall r, cl S4 (lk 0 r) r.
Proof.
  intros r. split; [cbn; repeat constructor; unfold S4; lia|]. intros w l L F. unfold kV, dec, areg, lk.
  destruct l as [|v [|]]; try discriminate L. rewrite vok_vd, vv_vd. cbn. inversion F; subst.
  constructor; [destruct w; unfold S4; cbn; lia|]. constructor; [assumption|constructor].
Qed.
Lemma cl_nop : forall r, cl S4 INop r.
Proof. intros r. split; [constructor|intros w l _ _; constructor]. Qed.
Lemma closed : closed_in pl S4.
Proof. intros c k r _ _. rewrite lk_ins. destruct c as [|c], k as [|k]; try apply cl_nop. apply cl_cas. Qed.

Section At.
Variable s : val.
Hypothesis Ls : s < 4.
#[local] Instance I_ : Init := cells s.

Lemma fill_in : forall n v, Forall S4 (projs n (fill n v)).
Proof.
  intros n v. cbn [fill I_ cells]. destruct n as [|n]; [constructor|].
  assert (L : length (map four (projs (S n) v)) = S n) by (rewrite length_map; apply projs_length).
  rewrite <- L at 1. rewrite projs_enc by (destruct (map four (projs (S n) v)); [discriminate L|discriminate]).
  apply Forall_map. apply Forall_forall. intros y _. apply Nat.mod_upper_bound. lia.
Qed.
Lemma fill_id : forall n l, length l = n -> Forall S4 l -> fill n (enc l) = enc l.
Proof.
  intros n l L F. cbn [fill I_ cells]. destruct n as [|n]; [destruct l; [reflexivity|discriminate]|].
  rewrite <- L at 1. rewrite projs_enc by (destruct l; discriminate). f_equal.
  clear L. induction F as [|y l Hy F IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. apply Nat.mod_small. exact Hy.
Qed.
Lemma sym4 : symbols pl S4.
Proof. split; [intros x; exact Ls|]. split; [exact closed|]. split; [exact fill_in|exact fill_id]. Qed.
Lemma listed : forall v, S4 v -> In v [0; 1; 2; 3].
Proof. unfold S4. intros v L. cbn. lia. Qed.
Lemma pl_cellful : cellful pl.
Proof. intros c k r. rewrite lk_ins. destruct c as [|c], k as [|k]; cbn; try discriminate. Qed.
Lemma pl_wf : wf pl.
Proof.
  split.
  - intros c k r r' _. rewrite !lk_ins. destruct c as [|c], k as [|k]; split; reflexivity.
  - exists S4. split; [intros x; exact Ls|]. split; [exact closed|]. intros c k r l _ L F. apply fill_id; assumption.
Qed.

(* the interleaving in which the compare and swap is performed: it succeeds where s represents false *)
Lemma takes_ : represents false_ s = true -> exists g,
  srunI pl init [mkE 0 0 (Some ([0], true)) false] g /\ sp g 0 = 1 /\ sr g 0 0 = vd true s /\ sm g 0 = 1.
Proof.
  intros R.
  assert (F : fits_exp (projs 1 false_) [s] = true) by exact R.
  pose proof (ss_cas pl (ssinit_of init) 0 ty0 [0] (fun _ => true) (fun _ => false_) (fun _ => 1) true eq_refl eq_refl) as St.
  cbv zeta in St. change (dd [0]) with [0] in St. cbn [length map ssinit_of sm sp sr init I_ cells] in St.
  rewrite F in St. cbn [andb] in St. eexists. split; [exact (sriS pl init [] _ _ _ (sri0 pl init) St)|].
  cbn. auto.
Qed.
Theorem free_is_taken : represents false_ s = true ->
  exists t wo, admissible_text pl S4 t wo /\ ends pl 1 t /\ vok (outreg pl 1 t 0 0) = true /\ outmem t wo 0 = 1.
Proof.
  intros R. destruct (takes_ R) as (g & Run & P & Rg & M).
  destruct (interleaving_text pl S4 sym4 pl_wf pl_cellful 1 _ g Run) as (t & wo & A & E & Er & Em).
  - intros c L. cbn in L. assert (c = 0) by lia. subst c. exact P.
  - intros c k _ L. rewrite lk_ins. destruct c as [|c], k as [|k]; auto. lia.
  - exists t, wo. split; [exact A|]. split; [exact E|].
    rewrite <- (Er 0 0) by (cbn; lia). rewrite Rg, vok_vd, <- Em. auto.
Qed.

(* where s does not represent false, every interleaving fails and writes nothing *)
Lemma never : represents false_ s = false -> forall l g, srunI pl init l g ->
  (forall e, In e l -> sacc e <> None -> sx e = 0) /\ sm g 0 = s /\
  (sp g 0 = 0 \/ vok (sr g 0 0) = false).
Proof.
  intros R l g H. induction H as [|l st e st' H (A & M & P) St].
  - split; [intros e []|]. split; [reflexivity|left; reflexivity].
  - assert (G : sx e = 0 /\ sp st 0 = 0 /\ sm st' 0 = s /\ vok (sr st' 0 0) = false \/
                sacc e = None /\ sm st' = sm st /\ sr st' = sr st /\ (sp st 0 = 0 -> sp st' 0 = 0)).
    { assert (At : forall c, ins pl c (sp st c) (sr st c) = INop \/ c = 0 /\ sp st 0 = 0 /\ ins pl c (sp st c) (sr st c) = lk 0 (sr st c)).
      { intros c. rewrite lk_ins. destruct c as [|c]; [|left; reflexivity]. destruct (sp st 0); [right; auto|left; reflexivity]. }
      assert (Idle : forall c, ins pl c (sp st c) (sr st c) = INop ->
                sm st' = sm st -> sr st' = sr st -> sp st' = upd (sp st) c (S (sp st c)) -> sacc e = None ->
                sacc e = None /\ sm st' = sm st /\ sr st' = sr st /\ (sp st 0 = 0 -> sp st' 0 = 0)).
      { intros c N Sm Sr Sp Na. repeat split; auto. intros Z. rewrite Sp. unfold upd.
        destruct (Nat.eqb_spec 0 c) as [<-|]; [|exact Z]. rewrite lk_ins, Z in N. discriminate N. }
      inversion St as [s0 c i Hi Ac Co|s0 c md xs cnd Hi Co|s0 c md xs cnd v Hi Co|s0 c md xs cnd e0 n b Hi Co ok|s0 c f Hi|s0 c Hi]; subst s0;
        (destruct (At c) as [N|(C0 & K & L0)];
         [ try (rewrite N in Hi; try discriminate Hi);
           right; subst; cbn [sx sacc sm sr sp] in *; apply (Idle c); try reflexivity; try assumption
         | rewrite L0 in Hi; unfold lk in Hi; try discriminate Hi ]).
      - subst i. unfold icond in Co. cbn in Co. discriminate Co.
      - injection Hi as <- <- <- <- <-. left. subst c. change (dd [0]) with [0] in *. cbn [length map sx sm sr] in *.
        assert (F : fits_exp (projs 1 false_) [sm st 0] = false) by (rewrite M; exact R).
        unfold ok. rewrite F. cbn [andb]. repeat split; auto.
        unfold upd. cbn [Nat.eqb]. rewrite K. cbn [Nat.eqb]. apply vok_vd. }
    destruct G as [(Cx & K & M' & V)|(Na & Sm & Sr & Keep)].
    + split; [|auto]. intros e0 I Ne. apply in_app_iff in I. destruct I as [I|[<-|[]]]; auto.
    + split; [|split; [rewrite Sm; exact M|]].
      * intros e0 I Ne. apply in_app_iff in I. destruct I as [I|[<-|[]]]; [auto|congruence].
      * destruct P as [P|P]; [left; auto|right; rewrite Sr; exact P].
Qed.
Theorem taken_is_not_taken : represents false_ s = false ->
  forall t wo, admissible_text pl S4 t wo -> exists N, ends pl N t /\ vok (outreg pl N t 0 0) = false /\ outmem t wo 0 = s.
Proof.
  intros R t wo A.
  assert (Fr : race_free_all pl init).
  { intros l g Run (i & j & e1 & e2 & x & x1 & x2 & w1 & w2 & _ & H1 & H2 & Ne & S1 & S2 & _).
    destruct (never R l g Run) as (Only & _). apply Ne.
    rewrite (Only e1), (Only e2); auto; try (eapply nth_error_In; eassumption); congruence. }
  destruct (race_free_sc_text pl S4 _ sym4 listed t wo pl_wf pl_cellful A Fr) as (N & E & l & g & Run & P & _ & Rg & M).
  assert (L : 0 < N).
  { destruct N; [|lia]. specialize (E 0 0 (le_n _)). rewrite lk_ins in E. discriminate E. }
  destruct (never R l g Run) as (_ & Mm & Q). destruct Q as [Q|Q].
  { rewrite (P 0) in Q by (cbn; lia). lia. }
  exists N. split; [exact E|]. rewrite <- (Rg 0 0) by (cbn; lia). rewrite <- M. auto.
Qed.
End At.

(* the instances: both representations of false, and true *)
Definition from_0 := free_is_taken 0 ltac:(lia) eq_refl.
Definition from_2 := free_is_taken 2 ltac:(lia) eq_refl.
Definition from_true := taken_is_not_taken 1 ltac:(lia) eq_refl.
