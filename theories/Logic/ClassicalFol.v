Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.ClassicalFacts.
Require Import PnV.Data.Vector.
Require Import PnV.Math.BooleanAlgebra.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Math.ThN.

Import FolNotations.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.
#[local] Abbreviation In := L.In.

Section SOUNDNESS_OF_HilbertCalculus.

Import FolHilbert.

#[local] Existing Instance V.vec_isSetoid.

Context {L : language}.

Theorem HilbertCalculus_sound (Gamma : ensemble (frm L)) (phi : frm L)
  (PROVE : Gamma ⊢ phi)
  : Gamma ⊨ phi.
Proof.
  intros M rho SAT. eapply proves_sound_in_model; [ | exact PROVE | exact SAT].
  intros rho' psi. apply NNPP.
Qed.

End SOUNDNESS_OF_HilbertCalculus.

Section COMPLETENESS_OF_HilbertCalculus.

Import FolHilbert.

Context {L : language} {function_symbols_countable : isCountable L.(function_symbols)} {constant_symbols_countable : isCountable L.(constant_symbols)} {relation_symbols_countable : isCountable L.(relation_symbols)}.

Abbreviation L' := (augmented_language L Henkin_constants).

#[local] Existing Instance trmModel.

#[local] Hint Resolve fact1_of_1_2_8 fact2_of_1_2_8 fact3_of_1_2_8 fact4_of_1_2_8 fact5_of_1_2_8 lemma1_of_1_2_11 : core.

Theorem HilbertCalculus_countable_complete (X : ensemble (frm L)) (phi : frm L)
  (CONSEQUENCE : X ⊨ phi)
  : X ⊢ phi.
Proof.
  eapply NNPP. intros NO.
  set (Gamma := E.insert (Neg_frm phi) X).
  assert (CONSISTENT : Gamma ⊬ Bot_frm).
  { intros INCONSISTENT. contradiction NO. eapply NegationE; eauto with *. }
  pose proof (@theorem_of_1_3_10 L augmented_language_isEnumerable Gamma) as [? ? ? ? ? ?]; unnw.
  assert (claim : Gamma ⊭ Bot_frm).
  { intros SAT. contradiction (SAT (restrict_structure (trmModel Gamma)) (ivar_interpret Gamma)).
    - red. set (STRUCTURE := trmModel Gamma). set (env := ivar_interpret Gamma).
      assert (MODEL : forall psi : frm L, interpret_frm STRUCTURE env (embed_frm psi) <-> interpret_frm (restrict_structure STRUCTURE) env psi).
      { intros psi. now rewrite <- restrict_structure_frm. }
      ii. red. rewrite <- MODEL. unfold STRUCTURE, env. rewrite <- trmModel_isModel; trivial.
      eapply SUBSET. rewrite in_Th_iff. eapply ByAssumption. done!.
    - simpl. intros t. unfold interpret_equation, ivar_interpret. simpl. eapply proves_reflexivity.
  }
  contradiction claim. intros ? ? ? SAT. unfold Gamma in SATISFY.
  red in SATISFY. pose proof (SATISFY (Neg_frm phi)) as CONTRA. simpl in CONTRA. contradiction CONTRA.
  - left. reflexivity.
  - eapply CONSEQUENCE. ii. eapply SATISFY. right. trivial.
Qed.

End COMPLETENESS_OF_HilbertCalculus.
