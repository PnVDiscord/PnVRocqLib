Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ClassicalFacts.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.ClassicalFol.
Require Import PnV.Logic.ClassicalAdvancedFol.
Require Import PnV.Logic.FolEmbedding.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.ArithLanguage.
Require Import PnV.Godel.FolCoding.
Require Import PnV.Godel.Godel1.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.Godel2.
Require Import PnV.Godel.Lob.
Require Import PnV.Godel.GodelLanguage.
Require Import PnV.Godel.GodelLanguageRosser.
Require Import PnV.Godel.Kleene.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoDerivability.
Require Import PnV.Godel.PeanoSchema.

Import ListNotations.
Import FolNotations.
Import FolHilbert.
Import (notations) FolModel.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** * Classical corollaries of the incompleteness theorems

  This is the only file of the development that uses classical axioms: the
  soundness theorem [HilbertCalculus_sound] of [ClassicalFol.v] discharges
  the hypothesis [SOUND] of [Godel1.v]. Model existence additionally uses
  the explicit [ClassicalAxioms] context of the section [TWO_MODELS].
*)

Corollary Godel1_classical (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (MODEL : N_model ⊧ T)
  : FolTheory.ofTheory T ⊬ Godel_frm A /\ FolTheory.ofTheory T ⊬ Neg_frm (Godel_frm A) /\ Godel_sentence A \in FolModel.Th N_model.
Proof.
  exact (Godel1 (@HilbertCalculus_sound L_arith) T A EXTENDS MODEL).
Qed.

Corollary Godel1_true_classical (T : FolTheory.Theory L_arith) (A : axiomatization T) (env : ivar -> nat)
  (EXTENDS : Q \subseteq T)
  (MODEL : N_model ⊧ T)
  : interpret_frm N_structure env (Godel_frm A).
Proof.
  exact (Godel1_true (@HilbertCalculus_sound L_arith) T A env EXTENDS MODEL).
Qed.

Corollary Tarski_classical (Tr : frm L_arith)
  (FREE : forall z : ivar, is_free_in_frm z Tr = true -> z = 1)
  (TRUTH : forall phi : frm L_arith, (forall z : ivar, is_free_in_frm z phi = false) -> forall env : ivar -> nat, interpret_frm N_structure env phi <-> interpret_frm N_structure env (subst_frm (one_subst 1 (numeral (code_frm phi))) Tr))
  : False.
Proof.
  exact (Tarski (@HilbertCalculus_sound L_arith) Tr FREE TRUTH).
Qed.

(** ** True arithmetic is not effectively axiomatizable *)

Lemma Q_subseteq_Th_N
  : Q \subseteq FolModel.Th N_model.
Proof.
  intros sigma IN. exists (fun _ : ivar => 0). eapply N_models_Q.
  unfold FolTheory.ofTheory. rewrite E.in_image_iff. exists sigma. split; [reflexivity | exact IN].
Qed.

Lemma N_models_Th_N
  : N_model ⊧ FolModel.Th N_model.
Proof.
  intros env phi IN. unfold FolTheory.ofTheory in IN. rewrite E.in_image_iff in IN. destruct IN as (sigma & EQ & IN). subst phi.
  destruct IN as [env' SAT]. rewrite FolModel.sentence_env_irrelevant with (env' := env'). exact SAT.
Qed.

Corollary true_arithmetic_not_axiomatizable (A : axiomatization (FolModel.Th N_model))
  : False.
Proof.
  pose proof (Godel1_classical (FolModel.Th N_model) A Q_subseteq_Th_N N_models_Th_N) as (NOT_G & _ & TRUE_G).
  apply NOT_G. eapply ByAssumption. unfold FolTheory.ofTheory. rewrite E.in_image_iff. exists (Godel_sentence A). split; [reflexivity | exact TRUE_G].
Qed.

(** ** The Gödel–Rosser theorem restated for sound theories *)

Corollary GodelRosser_classical (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (MODEL : N_model ⊧ T)
  : FolTheory.ofTheory T ⊬ Rosser_frm A /\ FolTheory.ofTheory T ⊬ Neg_frm (Rosser_frm A).
Proof.
  eapply GodelRosser; [exact EXTENDS | exact (models_consistent (@HilbertCalculus_sound L_arith) T MODEL)].
Qed.

Theorem GodelRosser_incomplete (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : ~ FolTheory.complete T.
Proof.
  obtain [NOT_R NOT_NEG_R] with EXTENDS CONSISTENT by GodelRosser.
  intros COMPLETE. rewrite FolTheory.complete_iff in COMPLETE.
  destruct COMPLETE as [_ EXACTLY_ONE]. unnw.
  pose proof (EXACTLY_ONE (Rosser_sentence A)) as [b EXACT].
  destruct b; simpl in EXACT.
  - exact (NOT_R (proj1 EXACT)).
  - exact (NOT_NEG_R (proj2 EXACT)).
Qed.

(** ** The consistency statement is true in [N] but, under the derivability conditions, unprovable *)

Theorem Consis_true_classical (T : FolTheory.Theory L_arith) (A : axiomatization T) (env : ivar -> nat)
  (MODEL : N_model ⊧ T)
  : interpret_frm N_structure env (Consis_frm (Prov_frm A)).
Proof.
  pose proof (models_consistent (@HilbertCalculus_sound L_arith) T MODEL) as CONSISTENT.
  unfold Consis_frm. change (interpret_frm N_structure env (Neg_frm ?phi)) with (~ interpret_frm N_structure env phi).
  eapply Prov_refuted; [exact (@HilbertCalculus_sound L_arith) | exact CONSISTENT].
Qed.

Theorem Godel2_classical (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (MODEL : N_model ⊧ T)
  (D2 : forall phi : frm L_arith, forall psi : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm phi psi)) (Imp_frm (Prov_at (Prov_frm A) phi) (Prov_at (Prov_frm A) psi)))
  (D3 : forall phi : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) phi) (Prov_at (Prov_frm A) (Prov_at (Prov_frm A) phi)))
  : FolTheory.ofTheory T ⊬ Consis_frm (Prov_frm A) /\ (forall env : ivar -> nat, interpret_frm N_structure env (Consis_frm (Prov_frm A))).
Proof.
  split.
  - eapply Godel2; [exact EXTENDS | exact D2 | exact D3 | ]. eapply models_consistent; [exact (@HilbertCalculus_sound L_arith) | exact MODEL].
  - intros env. eapply Consis_true_classical. exact MODEL.
Qed.

(** ** Peano arithmetic from contextual axiom schemata *)

Lemma models_PA_iff (M : FolModel.StructureOf L_arith)
  : M ⊧ PA <-> M ⊧ PA_rec.
Proof.
  split; intros MODEL env phi IN.
  - obtain PROVE with IN by PA_proves_PA_rec_axiom.
    exact (HilbertCalculus_sound _ _ PROVE M.(FolModel.structure) env (MODEL env)).
  - obtain PROVE with IN by PA_rec_proves_PA_axiom.
    exact (HilbertCalculus_sound _ _ PROVE M.(FolModel.structure) env (MODEL env)).
Qed.

Corollary PA_consistent
  : FolTheory.consistent PA.
Proof.
  eapply models_consistent; [exact (@HilbertCalculus_sound L_arith) | exact N_models_PA].
Qed.

Corollary Godel1_PA_classical
  : FolTheory.ofTheory PA ⊬ Godel_frm PA_axiomatization /\ FolTheory.ofTheory PA ⊬ Neg_frm (Godel_frm PA_axiomatization) /\ Godel_sentence PA_axiomatization \in FolModel.Th N_model.
Proof.
  do 2 rewrite PA_iff. exact (Godel1_classical PA_rec PA_axiomatization Q_subseteq_PA_rec N_models_PA_rec).
Qed.

Corollary GodelRosser_PA_classical
  : FolTheory.ofTheory PA ⊬ Rosser_frm PA_axiomatization /\ FolTheory.ofTheory PA ⊬ Neg_frm (Rosser_frm PA_axiomatization).
Proof.
  apply GodelRosser_PA. exact PA_consistent.
Qed.

Corollary Kleene_PA_classical
  : FolTheory.ofTheory PA ⊬ Kleene_frm PA_axiomatization /\ FolTheory.ofTheory PA ⊬ Neg_frm (Kleene_frm PA_axiomatization).
Proof.
  apply Kleene_PA. exact PA_consistent.
Qed.

Corollary Church_PA_classical (dec : MuRec 1)
  (TOTAL : forall c : nat, exists y : nat, MuRecSpec 1 dec (VCons 0 c VNil) y)
  (DECIDES : forall p : frm L_arith, forall y : nat, MuRecSpec 1 dec (VCons 0 (code_frm p) VNil) y -> (y = 0 <-> FolTheory.ofTheory PA ⊢ p))
  : False.
Proof.
  eapply Church_PA; [exact PA_consistent | exact TOTAL | exact DECIDES].
Qed.

Theorem Godel2_PA_classical
  : FolTheory.ofTheory PA ⊬ Consis_frm (Prov_frm PA_axiomatization) /\ (forall env : ivar -> nat, interpret_frm N_structure env (Consis_frm (Prov_frm PA_axiomatization))).
Proof.
  split.
  - apply Godel2_PA. exact PA_consistent.
  - intros env. eapply Consis_true_classical. exact N_models_PA_rec.
Qed.

Lemma PA_incomplete_classical
  : ~ FolTheory.complete PA.
Proof.
  destruct GodelRosser_PA_classical as [NOT_R NOT_NEG_R].
  intros COMPLETE. rewrite FolTheory.complete_iff in COMPLETE.
  destruct COMPLETE as [_ EXACTLY_ONE]. unnw.
  pose proof (EXACTLY_ONE (Rosser_sentence PA_axiomatization)) as [b EXACT].
  destruct b; simpl in EXACT.
  - exact (NOT_R (proj1 EXACT)).
  - exact (NOT_NEG_R (proj2 EXACT)).
Qed.

(** The two models disagree on the same explicit Rosser sentence. No
    soundness or standard-model assumption is imposed on the theory. *)
Section TWO_MODELS.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Theorem GodelRosser_two_models (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : exists M : FolModel.StructureOf L_arith, exists M' : FolModel.StructureOf L_arith, M ⊧ T /\ M' ⊧ T /\ Rosser_sentence A \in FolModel.Th M /\ neg_sentence (Rosser_sentence A) \in FolModel.Th M' /\ ~ M ≡ₑ M'.
Proof.
  obtain [NOT_R NOT_NEG_R] with EXTENDS CONSISTENT by GodelRosser.
  assert (CONSISTENT_R : FolTheory.consistent (E.insert (Rosser_sentence A) T)).
  { intros CONTRA. apply NOT_NEG_R. eapply NegationI.
    eapply extend_proves with (Gamma := FolTheory.ofTheory (E.insert (Rosser_sentence A) T)); [apply FolTheory.ofTheory_insert_subset | exact CONTRA].
  }
  assert (CONSISTENT_NEG_R : FolTheory.consistent (E.insert (neg_sentence (Rosser_sentence A)) T)).
  { intros CONTRA. apply NOT_R. eapply NegationE.
    eapply extend_proves with (Gamma := FolTheory.ofTheory (E.insert (neg_sentence (Rosser_sentence A)) T)); [apply FolTheory.ofTheory_insert_subset | exact CONTRA].
  }
  obtain [M MODEL_R] with CONSISTENT_R by FolModel.consistent_has_model.
  obtain [M' MODEL_NEG_R] with CONSISTENT_NEG_R by FolModel.consistent_has_model.
  assert (TRUE_R : Rosser_sentence A \in FolModel.Th M).
  { eapply FolModel.provable_in_Th with (T := E.insert (Rosser_sentence A) T); [exact MODEL_R | ].
    apply ByAssumption. rewrite FolTheory.ofTheory_in_iff. now left.
  }
  assert (TRUE_NEG_R : neg_sentence (Rosser_sentence A) \in FolModel.Th M').
  { eapply FolModel.provable_in_Th with (T := E.insert (neg_sentence (Rosser_sentence A)) T); [exact MODEL_NEG_R | ].
    apply ByAssumption. rewrite FolTheory.ofTheory_in_iff. now left.
  }
  exists M, M'. splits.
  - intros env phi IN. apply MODEL_R. eapply FolTheory.ofTheory_monotonic; [ | exact IN].
    intros sigma IN'. now right.
  - intros env phi IN. apply MODEL_NEG_R. eapply FolTheory.ofTheory_monotonic; [ | exact IN].
    intros sigma IN'. now right.
  - exact TRUE_R.
  - exact TRUE_NEG_R.
  - intros EQ. unfold FolModel.elementarily_equivalent in EQ.
    assert (TRUE_R' : Rosser_sentence A \in FolModel.Th M') by now rewrite <- EQ.
    destruct TRUE_R' as [env SAT]. destruct TRUE_NEG_R as [env' NEG_SAT].
    rewrite FolModel.sentence_env_irrelevant with (env' := env') in SAT.
    exact (NEG_SAT SAT).
Qed.

Theorem PA_two_models_classical
  : exists M : FolModel.StructureOf L_arith, exists M' : FolModel.StructureOf L_arith, M ⊧ PA /\ M' ⊧ PA /\ Rosser_sentence PA_axiomatization \in FolModel.Th M /\ neg_sentence (Rosser_sentence PA_axiomatization) \in FolModel.Th M' /\ ~ M ≡ₑ M'.
Proof.
  assert (CONSISTENT : FolTheory.consistent PA_rec).
  { rewrite <- PA_consistent_iff. exact PA_consistent. }
  pose proof (GodelRosser_two_models PA_rec PA_axiomatization Q_subseteq_PA_rec CONSISTENT) as (M & M' & MODEL & MODEL' & TRUE_R & TRUE_NEG_R & DISTINCT).
  exists M, M'. splits; try assumption.
  - now rewrite models_PA_iff.
  - now rewrite models_PA_iff.
Qed.

End TWO_MODELS.

(** * Classical results for effective extensions of the arithmetic language *)

Module ClassicalGodelLanguage.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Section LANGUAGE.

Context {L : language}.
Variable E : FolEmbedding.embedding L_arith L.
Variable C : FolCoding.syntax L.

#[local] Abbreviation numeral := (ArithLanguage.numeral E).
#[local] Abbreviation Q := (ArithLanguage.Q E).
#[local] Abbreviation code_frm := (C.(FolCoding.code_frm)).

(** A standard expansion may interpret the additional symbols arbitrarily.
    Its arithmetic numerals must exhaust the domain. Together with being a
    model of the embedded Q, this excludes nonstandard arithmetic elements;
    no standardness assumption is used in the syntactic incompleteness or
    two-model theorems. *)
Variant standard_arithmetic (M : FolModel.StructureOf L) : Prop :=
  | standard_arithmetic_intro
    (STANDARD : forall env : ivar -> M.(FolModel.structure).(domain_of_discourse), forall d : M.(FolModel.structure).(domain_of_discourse), exists n : nat, interpret_trm M.(FolModel.structure) env (numeral n) = d)
    : standard_arithmetic M.

Section WITH_SOUNDNESS.

Hypothesis SOUND : forall Gamma : ensemble (frm L), forall phi : frm L, Gamma ⊢ phi -> Gamma ⊨ phi.

Lemma models_consistent (T : FolTheory.Theory L) (M : FolModel.StructureOf L)
  (MODEL : M ⊧ T)
  : FolTheory.consistent T.
Proof.
  intros PROVE. pose proof M.(FolModel.structure).(domain_is_nonempty) as [d].
  pose proof (SOUND _ _ PROVE M.(FolModel.structure) (fun _ : ivar => d) (MODEL (fun _ : ivar => d))) as BOT.
  unfold satisfies_frm, Bot_frm in BOT. simpl in BOT. apply BOT. intros d'. reflexivity.
Qed.

Lemma models_Q (T : FolTheory.Theory L) (M : FolModel.StructureOf L)
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  : M ⊧ Q.
Proof.
  intros env phi IN. eapply MODEL. eapply FolTheory.ofTheory_monotonic; [exact EXTENDS | exact IN].
Qed.

Corollary Q_sound (M : FolModel.StructureOf L) (phi : frm L) (env : ivar -> M.(FolModel.structure).(domain_of_discourse))
  (MODEL : M ⊧ Q)
  (PROVE : FolTheory.ofTheory Q ⊢ phi)
  : interpret_frm M.(FolModel.structure) env phi.
Proof.
  exact (SOUND _ _ PROVE M.(FolModel.structure) env (MODEL env)).
Qed.

Lemma Prov_refuted (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L) (phi : frm L) (env : ivar -> M.(FolModel.structure).(domain_of_discourse))
  (MODEL : M ⊧ Q)
  (STANDARD : standard_arithmetic M)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ phi)
  : ~ interpret_frm M.(FolModel.structure) env (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) phi).
Proof.
  destruct STANDARD as [STANDARD]. unfold GodelLanguage.Prov_at, Lob.Prov_at. rewrite GodelLanguage.Prov_subst.
  set (chi := GodelLanguage.prov_chi E C A (code_frm phi)). set (body := GodelLanguage.prov_body E C A (code_frm phi)).
  change (~ (~ forall v : M.(FolModel.structure).(domain_of_discourse), ~ interpret_frm M.(FolModel.structure) (upd_env chi v env) body)).
  intros PROV. apply PROV. intros v BODY.
  pose proof (STANDARD env v) as [n VALUE].
  pose proof (GodelLanguage.Prov_false E C T A phi n NOT_PROVE) as NOT_PRF.
  pose proof (Q_sound M _ env MODEL NOT_PRF) as NEG. fold chi in NEG. fold body in NEG.
  change (~ interpret_frm M.(FolModel.structure) env (subst_frm (one_subst chi (numeral n)) body)) in NEG.
  apply NEG. rewrite <- substitution_lemma_frm. rewrite interpret_frm_ext with (env' := upd_env chi v env); [exact BODY | ].
  intros z _. unfold compose. destruct (Nat.eq_dec z chi) as [EQ | NE].
  - subst z. rewrite one_subst_same. unfold upd_env. destruct (B.decide (chi = chi)) as [_ | NE]; [exact VALUE | contradiction (NE eq_refl)].
  - unfold one_subst. rewrite cons_subst_other by exact NE. unfold nil_subst, upd_env. destruct (B.decide (z = chi)) as [EQ | _]; [contradiction NE | reflexivity].
Qed.

Theorem Godel1_true (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L) (env : ivar -> M.(FolModel.structure).(domain_of_discourse))
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  (STANDARD : standard_arithmetic M)
  : interpret_frm M.(FolModel.structure) env (GodelLanguage.Godel_frm E C A).
Proof.
  obtain CONSISTENT with MODEL by models_consistent.
  pose proof (GodelLanguage.Godel1_unprovable E C T A EXTENDS CONSISTENT) as NOT_G.
  obtain MODEL_Q with EXTENDS MODEL by models_Q.
  pose proof (GodelLanguage.Godel_fixed_point E C T A) as FIXED_POINT.
  obtain BACK with FIXED_POINT by Lob.Iff_bwd.
  pose proof (Q_sound M _ env MODEL_Q BACK) as IMP.
  apply IMP. eapply Prov_refuted; [exact MODEL_Q | exact STANDARD | exact NOT_G].
Qed.

Theorem Godel1_unrefutable (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L)
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  (STANDARD : standard_arithmetic M)
  : FolTheory.ofTheory T ⊬ Neg_frm (GodelLanguage.Godel_frm E C A).
Proof.
  intros PROVE. pose proof M.(FolModel.structure).(domain_is_nonempty) as [d].
  pose proof (SOUND _ _ PROVE M.(FolModel.structure) (fun _ : ivar => d) (MODEL (fun _ : ivar => d))) as NEG.
  apply NEG. eapply Godel1_true; [exact EXTENDS | exact MODEL | exact STANDARD].
Qed.

Theorem Godel1 (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L)
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  (STANDARD : standard_arithmetic M)
  : FolTheory.ofTheory T ⊬ GodelLanguage.Godel_frm E C A /\ FolTheory.ofTheory T ⊬ Neg_frm (GodelLanguage.Godel_frm E C A) /\ GodelLanguage.Godel_sentence E C A \in FolModel.Th M.
Proof.
  obtain CONSISTENT with MODEL by models_consistent. splits.
  - eapply GodelLanguage.Godel1_unprovable; [exact EXTENDS | exact CONSISTENT].
  - eapply Godel1_unrefutable; [exact EXTENDS | exact MODEL | exact STANDARD].
  - pose proof M.(FolModel.structure).(domain_is_nonempty) as [d]. exists (fun _ : ivar => d). eapply Godel1_true; [exact EXTENDS | exact MODEL | exact STANDARD].
Qed.

Theorem Consis_true (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L) (env : ivar -> M.(FolModel.structure).(domain_of_discourse))
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  (STANDARD : standard_arithmetic M)
  : interpret_frm M.(FolModel.structure) env (GodelLanguage.Consis_frm E C (GodelLanguage.Prov_frm E C A)).
Proof.
  change (~ interpret_frm M.(FolModel.structure) env (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) Bot_frm)).
  eapply Prov_refuted; [ | exact STANDARD | ].
  - eapply models_Q; [exact EXTENDS | exact MODEL].
  - eapply models_consistent. exact MODEL.
Qed.

Theorem Tarski (Tr : frm L) (M : FolModel.StructureOf L)
  (MODEL : M ⊧ Q)
  (FREE : forall z : ivar, is_free_in_frm z Tr = true -> z = 1)
  (TRUTH : forall phi : frm L, (forall z : ivar, is_free_in_frm z phi = false) -> forall env : ivar -> M.(FolModel.structure).(domain_of_discourse), interpret_frm M.(FolModel.structure) env phi <-> interpret_frm M.(FolModel.structure) env (subst_frm (one_subst 1 (numeral (code_frm phi))) Tr))
  : False.
Proof.
  assert (FREE' : forall z : ivar, is_free_in_frm z (Neg_frm Tr) = true -> z = 1).
  { intros z FREEz. apply FREE. exact FREEz. }
  set (phi := GodelLanguage.fixed_point E C (Neg_frm Tr)).
  assert (CLOSED : forall z : ivar, is_free_in_frm z phi = false).
  { intros z. eapply GodelLanguage.fixed_point_closed. exact FREE'. }
  pose proof (GodelLanguage.diagonal_lemma E C (Neg_frm Tr) FREE') as FP. fold phi in FP.
  obtain FWD with FP by Lob.Iff_fwd. obtain BWD with FP by Lob.Iff_bwd.
  pose proof M.(FolModel.structure).(domain_is_nonempty) as [d]. set (env := fun _ : ivar => d).
  pose proof (Q_sound M _ env MODEL FWD) as FWD_TRUE. pose proof (Q_sound M _ env MODEL BWD) as BWD_TRUE.
  pose proof (TRUTH phi CLOSED env) as [TRUE_FWD TRUE_BWD].
  assert (NOT_TRUE : ~ interpret_frm M.(FolModel.structure) env phi).
  { intros TRUE. exact (FWD_TRUE TRUE (TRUE_FWD TRUE)). }
  apply NOT_TRUE. apply BWD_TRUE. intros TRUE. exact (NOT_TRUE (TRUE_BWD TRUE)).
Qed.

End WITH_SOUNDNESS.

Corollary Godel1_classical (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L)
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  (STANDARD : standard_arithmetic M)
  : FolTheory.ofTheory T ⊬ GodelLanguage.Godel_frm E C A /\ FolTheory.ofTheory T ⊬ Neg_frm (GodelLanguage.Godel_frm E C A) /\ GodelLanguage.Godel_sentence E C A \in FolModel.Th M.
Proof.
  eapply Godel1; [exact (@HilbertCalculus_sound L) | exact EXTENDS | exact MODEL | exact STANDARD].
Qed.

Corollary Godel1_true_classical (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L) (env : ivar -> M.(FolModel.structure).(domain_of_discourse))
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  (STANDARD : standard_arithmetic M)
  : interpret_frm M.(FolModel.structure) env (GodelLanguage.Godel_frm E C A).
Proof.
  eapply Godel1_true; [exact (@HilbertCalculus_sound L) | exact EXTENDS | exact MODEL | exact STANDARD].
Qed.

Corollary Consis_true_classical (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L) (env : ivar -> M.(FolModel.structure).(domain_of_discourse))
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  (STANDARD : standard_arithmetic M)
  : interpret_frm M.(FolModel.structure) env (GodelLanguage.Consis_frm E C (GodelLanguage.Prov_frm E C A)).
Proof.
  eapply Consis_true; [exact (@HilbertCalculus_sound L) | exact EXTENDS | exact MODEL | exact STANDARD].
Qed.

Theorem Godel2_classical (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L)
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  (STANDARD : standard_arithmetic M)
  (D2 : forall phi : frm L, forall psi : frm L, FolTheory.ofTheory T ⊢ Imp_frm (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) (Imp_frm phi psi)) (Imp_frm (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) phi) (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) psi)))
  (D3 : forall phi : frm L, FolTheory.ofTheory T ⊢ Imp_frm (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) phi) (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) (GodelLanguage.Prov_at E C (GodelLanguage.Prov_frm E C A) phi)))
  : FolTheory.ofTheory T ⊬ GodelLanguage.Consis_frm E C (GodelLanguage.Prov_frm E C A) /\ (forall env : ivar -> M.(FolModel.structure).(domain_of_discourse), interpret_frm M.(FolModel.structure) env (GodelLanguage.Consis_frm E C (GodelLanguage.Prov_frm E C A))).
Proof.
  split.
  - eapply GodelLanguage.Godel2; [exact EXTENDS | exact D2 | exact D3 | ]. eapply FolModel.models_consistent. exact MODEL.
  - intros env. eapply Consis_true_classical; [exact EXTENDS | exact MODEL | exact STANDARD].
Qed.

Corollary Tarski_classical (Tr : frm L) (M : FolModel.StructureOf L)
  (MODEL : M ⊧ Q)
  (FREE : forall z : ivar, is_free_in_frm z Tr = true -> z = 1)
  (TRUTH : forall phi : frm L, (forall z : ivar, is_free_in_frm z phi = false) -> forall env : ivar -> M.(FolModel.structure).(domain_of_discourse), interpret_frm M.(FolModel.structure) env phi <-> interpret_frm M.(FolModel.structure) env (subst_frm (one_subst 1 (numeral (code_frm phi))) Tr))
  : False.
Proof.
  eapply Tarski; [exact (@HilbertCalculus_sound L) | exact MODEL | exact FREE | exact TRUTH].
Qed.

Corollary GodelRosser_classical (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (M : FolModel.StructureOf L)
  (EXTENDS : Q \subseteq T)
  (MODEL : M ⊧ T)
  : FolTheory.ofTheory T ⊬ GodelLanguageRosser.Rosser_frm E C A /\ FolTheory.ofTheory T ⊬ Neg_frm (GodelLanguageRosser.Rosser_frm E C A).
Proof.
  eapply GodelLanguageRosser.GodelRosser; [exact EXTENDS | ]. eapply FolModel.models_consistent. exact MODEL.
Qed.

Theorem GodelRosser_incomplete (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : ~ FolTheory.complete T.
Proof.
  pose proof (GodelLanguageRosser.GodelRosser E C T A EXTENDS CONSISTENT) as [NOT_R NOT_NEG_R].
  intros COMPLETE. rewrite FolTheory.complete_iff in COMPLETE. destruct COMPLETE as [_ EXACTLY_ONE]. unnw.
  pose proof (EXACTLY_ONE (GodelLanguageRosser.Rosser_sentence E C A)) as [b EXACT].
  destruct b; simpl in EXACT.
  - exact (NOT_R (proj1 EXACT)).
  - exact (NOT_NEG_R (proj2 EXACT)).
Qed.

Theorem standard_theory_not_axiomatizable (M : FolModel.StructureOf L) (A : FolCoding.axiomatization C (FolModel.Th M))
  (MODEL : M ⊧ Q)
  (STANDARD : standard_arithmetic M)
  : False.
Proof.
  assert (EXTENDS : Q \subseteq FolModel.Th M).
  { intros sigma IN. pose proof M.(FolModel.structure).(domain_is_nonempty) as [d]. exists (fun _ : ivar => d).
    eapply MODEL. rewrite FolTheory.ofTheory_in_iff. exact IN.
  }
  pose proof (FolModel.models_Th M) as MODEL_TH.
  pose proof (Godel1_classical (FolModel.Th M) A M EXTENDS MODEL_TH STANDARD) as (NOT_G & _ & TRUE_G).
  apply NOT_G. eapply ByAssumption. unfold FolTheory.ofTheory. rewrite E.in_image_iff.
  exists (GodelLanguage.Godel_sentence E C A). split; [reflexivity | exact TRUE_G].
Qed.

(** Model existence uses the same explicit classical choice and extensionality
    assumptions as the general first-order completeness theorem. *)
Section TWO_MODELS.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Theorem GodelRosser_two_models (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : exists M : FolModel.StructureOf L, exists M' : FolModel.StructureOf L, M ⊧ T /\ M' ⊧ T /\ GodelLanguageRosser.Rosser_sentence E C A \in FolModel.Th M /\ neg_sentence (GodelLanguageRosser.Rosser_sentence E C A) \in FolModel.Th M' /\ ~ M ≡ₑ M'.
Proof.
  pose proof (GodelLanguageRosser.GodelRosser E C T A EXTENDS CONSISTENT) as [NOT_R NOT_NEG_R].
  assert (CONSISTENT_R : FolTheory.consistent (E.insert (GodelLanguageRosser.Rosser_sentence E C A) T)).
  { intros CONTRA. apply NOT_NEG_R. eapply NegationI.
    eapply extend_proves with (Gamma := FolTheory.ofTheory (E.insert (GodelLanguageRosser.Rosser_sentence E C A) T)); [apply FolTheory.ofTheory_insert_subset | exact CONTRA].
  }
  assert (CONSISTENT_NEG_R : FolTheory.consistent (E.insert (neg_sentence (GodelLanguageRosser.Rosser_sentence E C A)) T)).
  { intros CONTRA. apply NOT_R. eapply NegationE.
    eapply extend_proves with (Gamma := FolTheory.ofTheory (E.insert (neg_sentence (GodelLanguageRosser.Rosser_sentence E C A)) T)); [apply FolTheory.ofTheory_insert_subset | exact CONTRA].
  }
  obtain [M MODEL_R] with CONSISTENT_R by FolModel.consistent_has_model.
  obtain [M' MODEL_NEG_R] with CONSISTENT_NEG_R by FolModel.consistent_has_model.
  assert (TRUE_R : GodelLanguageRosser.Rosser_sentence E C A \in FolModel.Th M).
  { eapply FolModel.provable_in_Th with (T := E.insert (GodelLanguageRosser.Rosser_sentence E C A) T); [exact MODEL_R | ].
    apply ByAssumption. rewrite FolTheory.ofTheory_in_iff. now left.
  }
  assert (TRUE_NEG_R : neg_sentence (GodelLanguageRosser.Rosser_sentence E C A) \in FolModel.Th M').
  { eapply FolModel.provable_in_Th with (T := E.insert (neg_sentence (GodelLanguageRosser.Rosser_sentence E C A)) T); [exact MODEL_NEG_R | ].
    apply ByAssumption. rewrite FolTheory.ofTheory_in_iff. now left.
  }
  exists M, M'. splits.
  - intros env phi IN. apply MODEL_R. eapply FolTheory.ofTheory_monotonic; [ | exact IN]. intros sigma IN'. now right.
  - intros env phi IN. apply MODEL_NEG_R. eapply FolTheory.ofTheory_monotonic; [ | exact IN]. intros sigma IN'. now right.
  - exact TRUE_R.
  - exact TRUE_NEG_R.
  - intros EQ. unfold FolModel.elementarily_equivalent in EQ.
    assert (TRUE_R' : GodelLanguageRosser.Rosser_sentence E C A \in FolModel.Th M') by now rewrite <- EQ.
    destruct TRUE_R' as [env SAT]. destruct TRUE_NEG_R as [env' NEG_SAT].
    rewrite FolModel.sentence_env_irrelevant with (env' := env') in SAT. exact (NEG_SAT SAT).
Qed.

End TWO_MODELS.

End LANGUAGE.

#[global] Arguments standard_arithmetic {L} (E) (M).

Lemma standard_N_model
  : standard_arithmetic (FolEmbedding.identity L_arith) N_model.
Proof.
  econs. intros env d. exists d. unfold ArithLanguage.numeral.
  rewrite FolEmbedding.map_trm_identity. apply interpret_numeral.
Qed.

End ClassicalGodelLanguage.
