Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.FolEmbedding.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.ArithLanguage.
Require Import PnV.Godel.FolCoding.
Require Import PnV.Godel.Diagonal.
Require Import PnV.Godel.Lob.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

Module GodelLanguage.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Lemma close2_subst_numeral (q : frm L_arith) (env : ivar -> nat)
  : subst_frm (numeral_subst env) (subst_frm (close_subst 2) q) = subst_frm (numeral_subst (fun z => if z <? 2 then env z else 0)) q.
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z _.
  unfold subst_compose, close_subst, numeral_subst. cbv beta. destruct (z <? 2).
  - rewrite subst_trm_Var'. reflexivity.
  - change Zero with (numeral 0). eapply subst_trm_numeral.
Qed.

Lemma close2_subst_var (q : frm L_arith) (env : ivar -> nat) (y : ivar)
  : subst_frm (cons_subst 1 (Var_trm y) (numeral_subst env)) (subst_frm (close_subst 2) q) = subst_frm (cons_subst 1 (Var_trm y) (numeral_subst (fun z => if z <? 2 then env z else 0))) q.
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z _.
  unfold subst_compose, close_subst. destruct (Nat.eq_dec z 1) as [EQ | NE].
  - subst z. cbn [Nat.ltb Nat.leb]. rewrite subst_trm_Var'. rewrite cons_subst_same. rewrite cons_subst_same. reflexivity.
  - rewrite cons_subst_other by exact NE. destruct (z <? 2) eqn: LT.
    + rewrite subst_trm_Var'. rewrite cons_subst_other by exact NE. unfold numeral_subst. cbv beta. rewrite LT. reflexivity.
    + change Zero with (numeral 0). rewrite subst_trm_numeral. unfold numeral_subst. cbv beta. rewrite LT. reflexivity.
Qed.

Lemma close2_free (q : frm L_arith) (z : ivar)
  (FREE : is_free_in_frm z (subst_frm (close_subst 2) q) = true)
  : z < 2.
Proof.
  rewrite <- free_in_frm_wrt_iff in FREE. destruct FREE as (x & _ & FREE). unfold close_subst in FREE.
  destruct (x <? 2) eqn: LT.
  - rewrite is_free_in_trm_Var in FREE. rewrite Nat.eqb_eq in FREE. subst z. rewrite Nat.ltb_lt in LT. exact LT.
  - change Zero with (numeral 0) in FREE. rewrite numeral_closed in FREE. discriminate FREE.
Qed.

Section LANGUAGE.

Context {L : language}.
Variable E : FolEmbedding.embedding L_arith L.
Variable C : FolCoding.syntax L.

#[local] Abbreviation numeral := (ArithLanguage.numeral E).
#[local] Abbreviation numeral_subst := (ArithLanguage.numeral_subst E).
#[local] Abbreviation Q := (ArithLanguage.Q E).
#[local] Abbreviation code_frm := (C.(FolCoding.code_frm)).
#[local] Abbreviation code_trm := (C.(FolCoding.code_trm)).

Lemma trms_codes_cast (n : nat) (n' : nat) (EQ : n = n') (ts : trms L n)
  : FolCoding.trms_codes code_trm (FolEmbedding.cast_trms EQ ts) = FolCoding.trms_codes code_trm ts.
Proof.
  destruct EQ. reflexivity.
Qed.

Definition numeral_code : nat -> nat :=
  primRec1 (C.(FolCoding.mk_con) (C.(FolCoding.code_constant) (E.(FolEmbedding.constant_map) Zero_sym))) (fun _ => fun acc => C.(FolCoding.mk_fun) (C.(FolCoding.code_function) (E.(FolEmbedding.function_map) Succ_sym)) (lcode_cons acc 0)).

Lemma numeral_code_spec (n : nat)
  : numeral_code n = code_trm (numeral n).
Proof.
  induction n as [ | n IH].
  - unfold numeral_code, ArithLanguage.numeral. simpl. rewrite C.(FolCoding.code_trm_Con). reflexivity.
  - unfold numeral_code in *. simpl primRec1. rewrite IH. unfold ArithLanguage.numeral. simpl.
    rewrite C.(FolCoding.code_trm_Fun), trms_codes_cast. reflexivity.
Qed.

#[local] Hint Resolve FolCoding.mk_con_isPR FolCoding.mk_fun_isPR FolCoding.subst_check_isPR isPR1_cp_fst isPR1_cp_snd : pr.
#[local] Hint Extern 8 (isPR _ (fun _ => _ _ _ _ _ _)) => simple eapply isPR5_compose : pr.

Corollary isPR1_numeral_code
  : isPR1 numeral_code.
Proof.
  unfold numeral_code. eapply isPR1_primRec. unfold isPR2. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR1_numeral_code : pr.

Definition diag_check (n : nat) (k : nat) : bool :=
  C.(FolCoding.subst_check) 0 (numeral_code n) n (cp_fst k) (cp_snd k).

Corollary isPR2_diag_g
  : isPR2 (fun k => fun n => 1 - Nat.b2n (diag_check n k)).
Proof.
  unfold isPR2, diag_check.
  eapply isPR2_compose with (f := Nat.sub); [exact isPR2_sub | eapply isPR_const | ].
  eapply isPR5_compose with (f := fun x => fun ct => fun cp => fun cr => fun tr => Nat.b2n (C.(FolCoding.subst_check) x ct cp cr tr)); [exact C.(FolCoding.subst_check_isPR) | | | | | ]; auto 30 with pr.
Defined.

Definition diag_g_prog : PrimRec 2 :=
  isPR_program isPR2_diag_g.

Corollary diag_g_prog_spec (k : nat) (n : nat)
  : PrimRecSpec 2 diag_g_prog (VCons 1 k (VCons 0 n VNil)) (1 - Nat.b2n (diag_check n k)).
Proof.
  unfold diag_g_prog. destruct isPR2_diag_g as [prog SPEC]. exact (SPEC (VCons 1 k (VCons 0 n VNil))).
Qed.

Definition diag_prog : MuRec 1 :=
  MR_compose (MRs_cons (MR_mu (fromPrimRec diag_g_prog)) MRs_nil) (fromPrimRec cp_fst_prog).

Lemma diag_spec (p : frm L)
  : MuRecSpec 1 diag_prog (VCons 0 (code_frm p) VNil) (code_frm (subst_frm (one_subst 0 (numeral (code_frm p))) p)).
Proof.
  set (n := code_frm p). set (r := code_frm (subst_frm (one_subst 0 (numeral n)) p)).
  pose proof (C.(FolCoding.subst_check_complete) 0 (numeral n) p) as [tr CHECK].
  assert (CHECK' : diag_check n (cpInv r tr) = true).
  { unfold diag_check. rewrite cp_fst_spec, cp_snd_spec, numeral_code_spec. exact CHECK. }
  set (P := fun k : nat => fun _ : Vector.t nat 0 => diag_check n k).
  set (z := bmin P (S (cpInv r tr)) VNil).
  assert (Z_LT : z < S (cpInv r tr)).
  { assert (LT_r : cpInv r tr < S (cpInv r tr)) by lia.
    pose proof (bmin_min P (S (cpInv r tr)) VNil (cpInv r tr) LT_r CHECK') as LE. lia.
  }
  assert (Z_TRUE : diag_check n z = true).
  { exact (bmin_true P (S (cpInv r tr)) VNil Z_LT). }
  assert (Z_MIN : forall y : nat, y < z -> diag_check n y = false).
  { intros y LT. exact (bmin_false P (S (cpInv r tr)) VNil y LT). }
  assert (Z_R : cp_fst z = r).
  { unfold diag_check in Z_TRUE. rewrite numeral_code_spec in Z_TRUE.
    exact (C.(FolCoding.subst_check_sound) 0 (numeral n) p (cp_fst z) (cp_snd z) Z_TRUE).
  }
  unfold diag_prog. rewrite <- Z_R.
  eapply MR_compose_spec with (ys := VCons 0 z VNil).
  - eapply MRs_cons_spec; [ | eapply MRs_nil_spec]. eapply MR_mu_spec.
    + pose proof (diag_g_prog_spec z n) as SPEC_z. obtain SPEC with SPEC_z by fromPrimRec_good.
      rewrite Z_TRUE in SPEC. change (1 - Nat.b2n true) with 0 in SPEC. exact SPEC.
    + intros y LT. pose proof (diag_g_prog_spec y n) as SPEC_y. obtain SPEC with SPEC_y by fromPrimRec_good.
      rewrite Z_MIN in SPEC by exact LT. change (1 - Nat.b2n false) with 1 in SPEC.
      exists 1. split; [lia | exact SPEC].
  - eapply fromPrimRec_good. eapply cp_fst_prog_spec.
Qed.

Definition Diag_frm : frm L :=
  FolEmbedding.map_frm E (subst_frm (close_subst 2) (repr_frm diag_prog)).

Lemma Diag_frm_free (z : ivar)
  (FREE : is_free_in_frm z Diag_frm = true)
  : z < 2.
Proof.
  unfold Diag_frm in FREE. rewrite FolEmbedding.map_is_free_in_frm in FREE.
  eapply close2_free. exact FREE.
Qed.

Definition dcode (p : frm L) : nat :=
  code_frm (subst_frm (one_subst 0 (numeral (code_frm p))) p).

Corollary Diag_true (p : frm L)
  : FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst (diag_env (code_frm p) (dcode p))) Diag_frm.
Proof.
  unfold Diag_frm. rewrite <- ArithLanguage.map_numeral_subst_frm. eapply ArithLanguage.Q_proves.
  rewrite close2_subst_numeral. eapply repr_frm_true. cbn [vec_of_fun]. unfold diag_env.
  cbn [Nat.ltb Nat.leb Nat.eqb]. eapply diag_spec.
Qed.

Corollary Diag_unique (p : frm L) (y : ivar)
  : FolTheory.ofTheory Q ⊢ Imp_frm (subst_frm (cons_subst 1 (Var_trm y) (numeral_subst (diag_env (code_frm p) 0))) Diag_frm) (Eqn_frm (Var_trm y) (numeral (dcode p))).
Proof.
  unfold Diag_frm. rewrite <- ArithLanguage.map_cons_numeral_subst_frm.
  change (FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E (Imp_frm (subst_frm (cons_subst 1 (Var_trm y) (Arith1.numeral_subst (diag_env (code_frm p) 0))) (subst_frm (close_subst 2) (repr_frm diag_prog))) (Eqn_frm (Var_trm y) (Arith1.numeral (dcode p))))).
  eapply ArithLanguage.Q_proves. rewrite close2_subst_var. eapply repr_frm_unique.
  cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb]. eapply diag_spec.
Qed.

Definition fixed_point : frm L -> frm L :=
  Diagonal.fixed_point numeral code_frm Diag_frm.

Corollary fixed_point_closed (F : frm L) (z : ivar)
  (FREE : forall z : ivar, is_free_in_frm z F = true -> z = 1)
  : is_free_in_frm z (fixed_point F) = false.
Proof.
  eapply Diagonal.fixed_point_closed; [intros n x; eapply ArithLanguage.numeral_closed | exact Diag_frm_free | exact FREE].
Qed.

Corollary diagonal_lemma (F : frm L)
  (FREE : forall z : ivar, is_free_in_frm z F = true -> z = 1)
  : FolTheory.ofTheory Q ⊢ Iff_frm (fixed_point F) (subst_frm (one_subst 1 (numeral (code_frm (fixed_point F)))) F).
Proof.
  eapply Diagonal.diagonal_lemma.
  - eapply ArithLanguage.Q_is_not_free.
  - intros n x. eapply ArithLanguage.numeral_closed.
  - exact Diag_frm_free.
  - exact Diag_true.
  - exact Diag_unique.
  - exact FREE.
Qed.

#[local] Opaque FolCoding.prf_check_isPR.

Definition Prf_arith (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L_arith :=
  subst_frm prf_close (repr_frm (fromPrimRec (isPR_program (FolCoding.prf_check_isPR C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR))))).

Definition Prf_frm (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L :=
  FolEmbedding.map_frm E (Prf_arith T A).

Definition Prov_frm (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L :=
  Exs_frm 0 (Prf_frm T A).

#[local] Arguments Prf_arith {T} (A).
#[local] Arguments Prf_frm {T} (A).
#[local] Arguments Prov_frm {T} (A).

Lemma Prf_frm_free (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (z : ivar)
  (FREE : is_free_in_frm z (Prf_frm A) = true)
  : z < 2.
Proof.
  unfold Prf_frm in FREE. rewrite FolEmbedding.map_is_free_in_frm in FREE.
  unfold Prf_arith in FREE. rewrite <- free_in_frm_wrt_iff in FREE.
  destruct FREE as (x & _ & FREE). unfold prf_close in FREE. destruct (x <? 2) eqn: LT.
  - rewrite is_free_in_trm_Var in FREE. rewrite Nat.eqb_eq in FREE. subst z. rewrite Nat.ltb_lt in LT. exact LT.
  - destruct (x =? 2).
    + rewrite numeral_closed in FREE. discriminate FREE.
    + change Zero with (Arith1.numeral 0) in FREE. rewrite numeral_closed in FREE. discriminate FREE.
Qed.

Lemma Prov_frm_free (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (z : ivar)
  (FREE : is_free_in_frm z (Prov_frm A) = true)
  : z = 1.
Proof.
  unfold Prov_frm, Exs_frm in FREE. cbn [is_free_in_frm] in FREE.
  rewrite andb_true_iff in FREE. destruct FREE as [FREE NE].
  rewrite negb_true_iff in NE. rewrite Nat.eqb_neq in NE. apply Prf_frm_free in FREE. lia.
Qed.

Theorem Prf_check_true (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (q : nat) (c : nat)
  (CHECK : FolCoding.prf_check C A.(FolCoding.ax_check) q c = true)
  : FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst (diag_env q c)) (Prf_frm A).
Proof.
  unfold Prf_frm. rewrite <- ArithLanguage.map_numeral_subst_frm. eapply ArithLanguage.Q_proves.
  unfold Prf_arith. destruct (FolCoding.prf_check_isPR C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR)) as [prog SPEC].
  rewrite Prf_subst_numeral. eapply repr_frm_true. cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb].
  pose proof (SPEC (VCons 1 q (VCons 0 c VNil))) as SPEC_q. obtain H with SPEC_q by fromPrimRec_good.
  change (VCons 1 q (VCons 0 c VNil) !! FZ) with q in H.
  change (VCons 1 q (VCons 0 c VNil) !! FS FZ) with c in H. rewrite CHECK in H. exact H.
Qed.

Theorem Prf_check_false (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (q : nat) (c : nat)
  (CHECK : FolCoding.prf_check C A.(FolCoding.ax_check) q c = false)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (numeral_subst (diag_env q c)) (Prf_frm A)).
Proof.
  unfold Prf_frm. rewrite <- ArithLanguage.map_numeral_subst_frm.
  change (FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E (Neg_frm (subst_frm (Arith1.numeral_subst (diag_env q c)) (Prf_arith A)))).
  eapply ArithLanguage.Q_proves. unfold Prf_arith.
  destruct (FolCoding.prf_check_isPR C A.(FolCoding.ax_check) A.(FolCoding.ax_check_isPR)) as [prog SPEC].
  rewrite Prf_subst_numeral. eapply repr_frm_false with (m := 0).
  - cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb].
    pose proof (SPEC (VCons 1 q (VCons 0 c VNil))) as SPEC_q. obtain H with SPEC_q by fromPrimRec_good.
    change (VCons 1 q (VCons 0 c VNil) !! FZ) with q in H.
    change (VCons 1 q (VCons 0 c VNil) !! FS FZ) with c in H. rewrite CHECK in H. exact H.
  - cbn [Nat.ltb Nat.leb Nat.eqb]. lia.
Qed.

Theorem Prf_true (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (p : frm L)
  (PROVE : FolTheory.ofTheory T ⊢ p)
  : exists q : nat, FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst (diag_env q (code_frm p))) (Prf_frm A).
Proof.
  rewrite FolCoding.Proof_theorem with (A := A) in PROVE. destruct PROVE as [q CHECK].
  exists q. eapply Prf_check_true. exact CHECK.
Qed.

Theorem Prf_false (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (p : frm L) (q : nat)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ p)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (numeral_subst (diag_env q (code_frm p))) (Prf_frm A)).
Proof.
  eapply Prf_check_false. destruct (FolCoding.prf_check C A.(FolCoding.ax_check) q (code_frm p)) eqn: CHECK; [ | reflexivity].
  contradiction NOT_PROVE. rewrite FolCoding.Proof_theorem with (A := A). exists q. exact CHECK.
Qed.

Definition exs_chi (s : subst L) (y : ivar) (F : frm L) : ivar :=
  chi_frm s (All_frm y (Neg_frm F)).

Corollary exs_subst (s : subst L) (y : ivar) (F : frm L)
  : subst_frm s (Exs_frm y F) = Exs_frm (exs_chi s y F) (subst_frm (cons_subst y (Var_trm (exs_chi s y F)) s) F).
Proof.
  reflexivity.
Qed.

Lemma exs_body_inst (s : subst L) (y : ivar) (F : frm L) (t : trm L)
  : subst_frm (one_subst (exs_chi s y F) t) (subst_frm (cons_subst y (Var_trm (exs_chi s y F)) s) F) = subst_frm (cons_subst y t s) F.
Proof.
  pose proof (subst_frm_cons_chi s y (Neg_frm F) t) as EQ.
  change (Neg_frm (subst_frm (one_subst (exs_chi s y F) t) (subst_frm (cons_subst y (Var_trm (exs_chi s y F)) s) F)) = Neg_frm (subst_frm (cons_subst y t s) F)) in EQ.
  injection EQ as EQ'. exact EQ'.
Qed.

(** ** [Prov] with a numeral substituted for the formula variable *)

Definition prov_chi (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat) : ivar :=
  chi_frm (one_subst 1 (numeral n)) (All_frm 0 (Neg_frm (Prf_frm A))).

Definition prov_body (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat) : frm L :=
  subst_frm (cons_subst 0 (Var_trm (prov_chi T A n)) (one_subst 1 (numeral n))) (Prf_frm A).

#[local] Arguments prov_chi {T}.
#[local] Arguments prov_body {T}.

Corollary Prov_subst (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat)
  : subst_frm (one_subst 1 (numeral n)) (Prov_frm A) = Exs_frm (prov_chi A n) (prov_body A n).
Proof.
  reflexivity.
Qed.

Corollary prov_body_inst_term (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat) (t : trm L)
  : subst_frm (one_subst (prov_chi A n) t) (prov_body A n) = subst_frm (cons_subst 0 t (one_subst 1 (numeral n))) (Prf_frm A).
Proof.
  eapply exs_body_inst with (s := one_subst 1 (numeral n)) (y := 0) (F := Prf_frm A) (t := t).
Qed.

Lemma prov_body_inst (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat) (q : nat)
  : subst_frm (one_subst (prov_chi A n) (numeral q)) (prov_body A n) = subst_frm (numeral_subst (diag_env q n)) (Prf_frm A).
Proof.
  rewrite prov_body_inst_term.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREEz. apply Prf_frm_free in FREEz.
  destruct (Nat.eq_dec z 0) as [EQ0 | NE0].
  - subst z. rewrite cons_subst_same. unfold numeral_subst, diag_env. reflexivity.
  - assert (EQ1 : z = 1) by lia. subst z. rewrite cons_subst_other by lia. rewrite one_subst_same. unfold numeral_subst, diag_env. reflexivity.
Qed.

Lemma ofTheory_mono (T : FolTheory.Theory L) (T' : FolTheory.Theory L)
  (SUBSET : T \subseteq T')
  : FolTheory.ofTheory T \subseteq FolTheory.ofTheory T'.
Proof.
  intros p IN. unfold FolTheory.ofTheory in IN |- *. rewrite E.in_image_iff in IN |- *.
  destruct IN as (sigma & EQ & IN). exists sigma. split; [exact EQ | ]. eapply SUBSET. exact IN.
Qed.

Definition Godel_frm (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L :=
  fixed_point (Neg_frm (Prov_frm A)).

Definition Godel_Prov (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L :=
  subst_frm (one_subst 1 (numeral (code_frm (Godel_frm T A)))) (Prov_frm A).

#[local] Arguments Godel_frm {T}.
#[local] Arguments Godel_Prov {T}.

Corollary Neg_Prov_free (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (z : ivar)
  (FREE : is_free_in_frm z (Neg_frm (Prov_frm A)) = true)
  : z = 1.
Proof.
  cbn [is_free_in_frm] in FREE. eapply Prov_frm_free. exact FREE.
Qed.

Corollary Godel_frm_closed (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (z : ivar)
  : is_free_in_frm z (Godel_frm A) = false.
Proof.
  unfold Godel_frm. eapply fixed_point_closed. intros z' FREE. eapply Neg_Prov_free. exact FREE.
Qed.

Lemma Godel_frm_sentence (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  : L.null (fvs_frm (Godel_frm A)) = true.
Proof.
  destruct (fvs_frm (Godel_frm A)) as [ | z zs] eqn: EQ; [reflexivity | ]. exfalso.
  assert (IN : In z (fvs_frm (Godel_frm A))).
  { rewrite EQ. now left. }
  rewrite fv_is_free_in_frm in IN. rewrite Godel_frm_closed in IN. discriminate IN.
Qed.

Definition Godel_sentence (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : sentence L :=
  @exist (frm L) (fun p : frm L => L.null (fvs_frm p) = true) (Godel_frm A) (Godel_frm_sentence T A).

#[local] Arguments Godel_sentence {T}.

Corollary Godel_fixed_point (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  : FolTheory.ofTheory Q ⊢ Iff_frm (Godel_frm A) (Neg_frm (Godel_Prov A)).
Proof.
  exact (diagonal_lemma (Neg_frm (Prov_frm A)) (Neg_Prov_free T A)).
Qed.

Lemma Prov_true (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (p : frm L)
  (PROVE : FolTheory.ofTheory T ⊢ p)
  : FolTheory.ofTheory Q ⊢ subst_frm (one_subst 1 (numeral (code_frm p))) (Prov_frm A).
Proof.
  pose proof (Prf_true T A p PROVE) as [q HQ]. rewrite Prov_subst.
  eapply ExistentialI with (t := numeral q). rewrite prov_body_inst. exact HQ.
Qed.

Corollary Prov_false (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (p : frm L) (q : nat)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ p)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (one_subst (prov_chi A (code_frm p)) (numeral q)) (prov_body A (code_frm p))).
Proof.
  rewrite prov_body_inst. eapply Prf_false. exact NOT_PROVE.
Qed.

Corollary Godel_Prov_true (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (PROVE : FolTheory.ofTheory T ⊢ Godel_frm A)
  : FolTheory.ofTheory Q ⊢ Godel_Prov A.
Proof.
  eapply Prov_true. exact PROVE.
Qed.

Corollary Godel_Prov_false (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (q : nat)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ Godel_frm A)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (one_subst (prov_chi A (code_frm (Godel_frm A))) (numeral q)) (prov_body A (code_frm (Godel_frm A)))).
Proof.
  eapply Prov_false. exact NOT_PROVE.
Qed.

(** ** The syntactic half *)

Theorem Godel1_unprovable (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Godel_frm A.
Proof.
  intros PROVE. apply CONSISTENT.
  obtain SUBSET with EXTENDS by ofTheory_mono. pose proof (Godel_fixed_point T A) as FP_Q. obtain FP with SUBSET FP_Q by extend_proves.
  eapply ContradictionI with (A := Godel_Prov A).
  - eapply extend_proves; [exact SUBSET | exact (Godel_Prov_true _ _ PROVE)].
  - eapply BiconditionalE1; [exact FP | exact PROVE].
Qed.

(** ** The ω-consistency half *)

Variant omega_consistent (T : FolTheory.Theory L) : Prop :=
  | omega_consistent_intro
    (CONSISTENT : FolTheory.consistent T)
    (OMEGA : forall x : ivar, forall phi : frm L, FolTheory.ofTheory T ⊢ Exs_frm x phi -> (forall k : nat, FolTheory.ofTheory T ⊢ Neg_frm (subst_frm (one_subst x (numeral k)) phi)) -> False)
    : omega_consistent T.

Theorem Godel1_omega (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (OMEGA : omega_consistent T)
  : FolTheory.ofTheory T ⊬ Neg_frm (Godel_frm A).
Proof.
  intros PROVE. destruct OMEGA as [CONSISTENT OMEGA].
  pose proof (Godel1_unprovable T A EXTENDS CONSISTENT) as NOT_G.
  obtain SUBSET with EXTENDS by ofTheory_mono. pose proof (Godel_fixed_point T A) as FP_Q. obtain FP with SUBSET FP_Q by extend_proves.
  assert (PROV : FolTheory.ofTheory T ⊢ Godel_Prov A).
  { eapply NegationE. eapply ContradictionI with (A := Godel_frm A).
    - eapply BiconditionalE2; [ | eapply proves_insert_hyp]. eapply proves_insert. exact FP.
    - eapply proves_insert. exact PROVE.
  }
  unfold Godel_Prov in PROV. rewrite Prov_subst in PROV.
  eapply OMEGA; [exact PROV | ]. intros k.
  eapply extend_proves; [exact SUBSET | exact (Godel_Prov_false _ _ _ NOT_G)].
Qed.

Definition Prov_at : frm L -> frm L -> frm L :=
  Lob.Prov_at numeral code_frm.

Definition derivability_conditions : FolTheory.Theory L -> frm L -> Prop :=
  Lob.derivability_conditions numeral code_frm.

Definition Consis_frm : frm L -> frm L :=
  Lob.Consis_frm numeral code_frm.

Theorem Lob (T : FolTheory.Theory L) (Prov : frm L) (p : frm L)
  (EXTENDS : Q \subseteq T)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  (HBL : derivability_conditions T Prov)
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  (REFLECT : FolTheory.ofTheory T ⊢ Imp_frm (Prov_at Prov p) p)
  : FolTheory.ofTheory T ⊢ p.
Proof.
  eapply Lob.Lob with (numeral := numeral) (code_frm := code_frm) (fixed_point := fixed_point) (Prov := Prov).
  - intros F FREE'. eapply extend_proves with (Gamma := FolTheory.ofTheory Q).
    + eapply ofTheory_mono. exact EXTENDS.
    + eapply diagonal_lemma. exact FREE'.
  - exact FREE.
  - exact HBL.
  - exact CLOSED.
  - exact REFLECT.
Qed.

Theorem Godel2_abstract (T : FolTheory.Theory L) (Prov : frm L)
  (EXTENDS : Q \subseteq T)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  (HBL : derivability_conditions T Prov)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Consis_frm Prov.
Proof.
  intros PROVE. apply CONSISTENT.
  eapply Lob with (Prov := Prov); [exact EXTENDS | exact FREE | exact HBL | eapply Lob.Bot_frm_closed | ].
  eapply ImplicationI. eapply ContradictionI with (A := Prov_at Prov Bot_frm); [eapply proves_insert_hyp | ].
  eapply proves_insert. exact PROVE.
Qed.

Corollary Prov_frm_D1 (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (p : frm L)
  (EXTENDS : Q \subseteq T)
  (PROVE : FolTheory.ofTheory T ⊢ p)
  : FolTheory.ofTheory T ⊢ Prov_at (Prov_frm A) p.
Proof.
  obtain EXT with EXTENDS by ofTheory_mono. eapply extend_proves; [exact EXT | ]. eapply Prov_true. exact PROVE.
Qed.

Corollary Prov_frm_HBL (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (D2 : forall p : frm L, forall p' : frm L, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm p p')) (Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) p')))
  (D3 : forall p : frm L, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) (Prov_at (Prov_frm A) p)))
  : derivability_conditions T (Prov_frm A).
Proof.
  econs; [ | exact D2 | exact D3]. intros p PROVE. eapply Prov_frm_D1; [exact EXTENDS | exact PROVE].
Qed.

(** ** The second incompleteness theorem for [Prov_frm A] *)

Theorem Lob_Prov (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (p : frm L)
  (EXTENDS : Q \subseteq T)
  (D2 : forall p : frm L, forall p' : frm L, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm p p')) (Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) p')))
  (D3 : forall p : frm L, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) (Prov_at (Prov_frm A) p)))
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  (REFLECT : FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) p) p)
  : FolTheory.ofTheory T ⊢ p.
Proof.
  eapply Lob with (Prov := Prov_frm A); [exact EXTENDS | eapply Prov_frm_free | | exact CLOSED | exact REFLECT].
  eapply Prov_frm_HBL; [exact EXTENDS | exact D2 | exact D3].
Qed.

Theorem Godel2 (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (D2 : forall p : frm L, forall p' : frm L, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm p p')) (Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) p')))
  (D3 : forall p : frm L, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) (Prov_at (Prov_frm A) p)))
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Consis_frm (Prov_frm A).
Proof.
  eapply Godel2_abstract; [exact EXTENDS | eapply Prov_frm_free | | exact CONSISTENT].
  eapply Prov_frm_HBL; [exact EXTENDS | exact D2 | exact D3].
Qed.

(** ** The consistency statement is equivalent to the Gödel sentence *)

Theorem Consis_iff_Godel (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (HBL : derivability_conditions T (Prov_frm A))
  : FolTheory.ofTheory T ⊢ Iff_frm (Consis_frm (Prov_frm A)) (Godel_frm A).
Proof.
  destruct HBL as [D1 D2 D3]. obtain EXT with EXTENDS by ofTheory_mono.
  set (Gamma := FolTheory.ofTheory T). fold Gamma in EXT, D1, D2, D3.
  set (Box := Prov_at (Prov_frm A)). fold Box in D1, D2, D3.
  set (G := Godel_frm A).
  pose proof (Godel_fixed_point T A) as FP_Q. obtain FP with EXT FP_Q by extend_proves.
  change (Neg_frm (Godel_Prov A)) with (Neg_frm (Box G)) in FP. fold G in FP.
  obtain FWD with FP by Lob.Iff_fwd. obtain BWD with FP by Lob.Iff_bwd.
  assert (BOX_BOX_G : Gamma ⊢ Imp_frm (Box G) (Box Bot_frm)).
  { eapply ImplicationI.
    assert (H0 : E.insert (Box G) Gamma ⊢ Box G) by eapply proves_insert_hyp.
    assert (TAUT : Gamma ⊢ Imp_frm (Neg_frm (Box G)) (Imp_frm (Box G) Bot_frm)).
    { eapply ImplicationI. eapply ImplicationI. eapply ContradictionI with (A := Box G); [eapply proves_insert_hyp | ]. eapply proves_insert. eapply proves_insert_hyp. }
    obtain BOX1 with FWD by D1. pose proof (D2 G (Neg_frm (Box G))) as D2a. obtain BOX2 with D2a BOX1 by ImplicationE.
    obtain BOX3 with TAUT by D1. pose proof (D2 (Neg_frm (Box G)) (Imp_frm (Box G) Bot_frm)) as D2b. obtain BOX4 with D2b BOX3 by ImplicationE.
    pose proof (D2 (Box G) Bot_frm) as D2c. pose proof (D3 G) as D3a.
    assert (H1 : E.insert (Box G) Gamma ⊢ Box (Neg_frm (Box G))).
    { eapply ImplicationE; [ | exact H0]. eapply proves_insert. exact BOX2. }
    assert (H2 : E.insert (Box G) Gamma ⊢ Box (Imp_frm (Box G) Bot_frm)).
    { eapply ImplicationE; [ | exact H1]. eapply proves_insert. exact BOX4. }
    assert (H3 : E.insert (Box G) Gamma ⊢ Box (Box G)).
    { eapply ImplicationE; [ | exact H0]. eapply proves_insert. exact D3a. }
    eapply ImplicationE; [ | exact H3]. eapply ImplicationE; [ | exact H2]. eapply proves_insert. exact D2c.
  }
  assert (BOX_BOT_G : Gamma ⊢ Imp_frm (Box Bot_frm) (Box G)).
  { assert (EXFALSO : Gamma ⊢ Imp_frm Bot_frm G).
    { eapply ImplicationI. eapply ContradictionE. eapply proves_insert_hyp. }
    obtain BOX1 with EXFALSO by D1. pose proof (D2 Bot_frm G) as D2a. obtain BOX2 with D2a BOX1 by ImplicationE. exact BOX2.
  }
  eapply BiconditionalI.
  - eapply ImplicationE with (A := Neg_frm (Box G)).
    + eapply proves_insert. exact BWD.
    + eapply NegationI. eapply ContradictionI with (A := Box Bot_frm).
      * eapply ImplicationE; [ | eapply proves_insert_hyp]. do 2 eapply proves_insert. exact BOX_BOX_G.
      * eapply proves_insert. eapply proves_insert_hyp.
  - eapply NegationI. eapply ContradictionI with (A := Box G).
    + eapply ImplicationE; [ | eapply proves_insert_hyp]. do 2 eapply proves_insert. exact BOX_BOT_G.
    + eapply ImplicationE with (A := G).
      * do 2 eapply proves_insert. exact FWD.
      * eapply proves_insert. eapply proves_insert_hyp.
Qed.

Corollary Godel2' (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (HBL : derivability_conditions T (Prov_frm A))
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Consis_frm (Prov_frm A).
Proof.
  intros PROVE. eapply Godel1_unprovable; [exact EXTENDS | exact CONSISTENT | ].
  eapply BiconditionalE1; [ | exact PROVE]. eapply Consis_iff_Godel; [exact EXTENDS | exact HBL].
Qed.
End LANGUAGE.

#[global] Arguments Prf_arith {L} (C) {T} (A).
#[global] Arguments Prf_frm {L} (E) (C) {T} (A).
#[global] Arguments Prov_frm {L} (E) (C) {T} (A).
#[global] Arguments prov_chi {L} (E) (C) {T} (A) (n).
#[global] Arguments prov_body {L} (E) (C) {T} (A) (n).
#[global] Arguments Godel_frm {L} (E) (C) {T} (A).
#[global] Arguments Godel_Prov {L} (E) (C) {T} (A).
#[global] Arguments Godel_sentence {L} (E) (C) {T} (A).

End GodelLanguage.
