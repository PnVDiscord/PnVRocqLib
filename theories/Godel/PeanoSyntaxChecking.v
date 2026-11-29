Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.Godel2.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoArith2.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoRecursion.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.

(** ** Proof syntax *)

(** Transparent combinations of the existing Hilbert constructors.
    These typed terms are used as fixed proof-code templates. *)
Section PROOF_SYNTAX.

Context {L : language}.

Lemma proof_con_elim1 (p : frm L) (p' : frm L)
  : proof [] (Imp_frm (Con_frm p p') p).
Proof.
  unfold Con_frm. eapply MP with (ps1 := []) (ps2 := []); [eapply CP | ].
  eapply MP with (ps1 := []) (ps2 := []); [ | eapply proof_ex_falso].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | eapply proof_dni].
Defined.

Lemma proof_con_elim2 (p : frm L) (p' : frm L)
  : proof [] (Imp_frm (Con_frm p p') p').
Proof.
  unfold Con_frm. eapply MP with (ps1 := []) (ps2 := []); [eapply CP | ].
  eapply MP with (ps1 := []) (ps2 := []); [ | eapply IMP1].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | eapply proof_dni].
Defined.

Lemma proof_con_intro (p : frm L) (p' : frm L)
  : proof [] (Imp_frm p (Imp_frm p' (Con_frm p p'))).
Proof.
  unfold Con_frm.
  assert (EVAL : proof [] (Imp_frm p (Imp_frm (Imp_frm p (Neg_frm p')) (Neg_frm p')))).
  { eapply MP with (ps1 := []) (ps2 := []); [eapply proof_flip | eapply proof_id]. }
  assert (CONTRA : proof [] (Imp_frm p (Imp_frm (Neg_frm (Neg_frm p')) (Neg_frm (Imp_frm p (Neg_frm p')))))).
  { eapply MP with (ps1 := []) (ps2 := []); [ | exact EVAL].
    eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | eapply proof_cp1].
  }
  assert (DNI : proof [] (Imp_frm (Imp_frm (Neg_frm (Neg_frm p')) (Neg_frm (Imp_frm p (Neg_frm p')))) (Imp_frm p' (Neg_frm (Imp_frm p (Neg_frm p')))))).
  { eapply MP with (ps1 := []) (ps2 := []); [eapply syllogism | eapply proof_dni]. }
  eapply MP with (ps1 := []) (ps2 := []); [ | exact CONTRA].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | exact DNI].
Defined.

Lemma proof_dis_intro1 (p : frm L) (p' : frm L)
  : proof [] (Imp_frm p (Dis_frm p p')).
Proof.
  unfold Dis_frm. eapply MP with (ps1 := []) (ps2 := []); [ | eapply proof_dni].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | ].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_cp1 | eapply proof_con_elim1].
Defined.

Lemma proof_dis_intro2 (p : frm L) (p' : frm L)
  : proof [] (Imp_frm p' (Dis_frm p p')).
Proof.
  unfold Dis_frm. eapply MP with (ps1 := []) (ps2 := []); [ | eapply proof_dni].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | ].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_cp1 | eapply proof_con_elim2].
Defined.

Lemma proof_not_dis (p : frm L) (p' : frm L)
  : proof [] (Imp_frm (Neg_frm p) (Imp_frm (Neg_frm p') (Neg_frm (Dis_frm p p')))).
Proof.
  unfold Dis_frm.
  assert (DNI : proof [] (Imp_frm (Imp_frm (Neg_frm p') (Con_frm (Neg_frm p) (Neg_frm p'))) (Imp_frm (Neg_frm p') (Neg_frm (Neg_frm (Con_frm (Neg_frm p) (Neg_frm p'))))))).
  { eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | eapply proof_dni]. }
  eapply MP with (ps1 := []) (ps2 := []); [ | eapply proof_con_intro].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | exact DNI].
Defined.

Lemma proof_not_imp (p : frm L) (p' : frm L)
  : proof [] (Imp_frm p (Imp_frm (Neg_frm p') (Neg_frm (Imp_frm p p')))).
Proof.
  assert (EVAL : proof [] (Imp_frm p (Imp_frm (Imp_frm p p') p'))).
  { eapply MP with (ps1 := []) (ps2 := []); [eapply proof_flip | eapply proof_id]. }
  eapply MP with (ps1 := []) (ps2 := []); [ | exact EVAL].
  eapply MP with (ps1 := []) (ps2 := []); [eapply proof_compose | eapply proof_cp1].
Defined.

End PROOF_SYNTAX.

(** ** Provability *)

(** The graph below is the program already used by Prf_frm. Its arguments
    may be arbitrary object-language terms, including variables. *)
Definition prf_program (T : FolTheory.Theory L_arith) (A : axiomatization T) : MuRec 2 :=
  fromPrimRec (isPR_program (isPR2_prf_check (ax_check A) (ax_check_isPR A))).

#[global] Arguments prf_program {T} (A).

Lemma Prf_subst_program (T : FolTheory.Theory L_arith) (A : axiomatization T) (s : subst L_arith)
  : subst_frm s (Prf_frm A) = program_at (prf_program A) [s 0; s 1] (Succ Zero).
Proof.
  unfold Prf_frm, prf_program. destruct (isPR2_prf_check (ax_check A) (ax_check_isPR A)) as [p SPEC].
  unfold program_at. rewrite <- subst_compose_frm_spec.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  obtain LE with FREE by repr_frm_free.
  unfold subst_compose, prf_close, list_subst. destruct z as [ | [ | [ | z]]]; simpl; try reflexivity. lia.
Qed.

Theorem PA_Prov_intro (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (s : subst L_arith) (q : trm L_arith)
  (PROVE : PA_context ps ⊢ program_at (prf_program A) [q; s 1] (Succ Zero))
  : PA_context ps ⊢ subst_frm s (Prov_frm A).
Proof.
  unfold Prov_frm. eapply for_Exs_subst_I with (t := q).
  rewrite Prf_subst_program. exact PROVE.
Qed.

Theorem PA_Prov_case (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (s : subst L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ subst_frm s (Prov_frm A))
  (CASE : forall q : trm L_arith, PA_context (program_at (prf_program A) [q; s 1] (Succ Zero) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := s) (x := 0) (p := Prf_frm A); [exact PROVE | ].
  intros q. rewrite Prf_subst_program. exact (CASE q).
Qed.

Corollary PA_Prov_at_intro (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith) (q : trm L_arith)
  (PROVE : PA_context ps ⊢ program_at (prf_program A) [q; numeral (code_frm p)] (Succ Zero))
  : PA_context ps ⊢ Prov_at (Prov_frm A) p.
Proof.
  unfold Prov_at. eapply PA_Prov_intro. exact PROVE.
Qed.

Corollary PA_Prov_at_case (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ Prov_at (Prov_frm A) p)
  (CASE : forall q : trm L_arith, PA_context (program_at (prf_program A) [q; numeral (code_frm p)] (Succ Zero) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold Prov_at in PROVE. eapply PA_Prov_case; [exact PROVE | exact CASE].
Qed.

(** The result decoder is independent of the proof language and checker.
    The arithmetic checker below and [PeanoLanguageDerivability] instantiate
    [p] with their proof checkers. *)
Module ProofResult.

Section CHECKER.

Context (p : PrimRec 1).

Definition proof_check_program : MuRec 1 :=
  fromPrimRec p.

(** Acceptance combines positivity of the computed result with equality
    between its conclusion and the requested formula number. *)
Definition prf_result_program : PrimRec 2 :=
  PR_compose 2 1 (PRs_cons 2 0 (PR_proj 2 Fin.FZ) (PRs_nil 2)) p.

Definition prf_positive_program : PrimRec 2 :=
  PR_compose 2 2 (PRs_cons 2 1 (isPR_program (isPR_const 2 0)) (PRs_cons 2 0 prf_result_program (PRs_nil 2))) (isPR_program isPR2_ltb).

Definition prf_conclusion_program : PrimRec 2 :=
  PR_compose 2 2 (PRs_cons 2 1 (PR_compose 2 1 (PRs_cons 2 0 prf_result_program (PRs_nil 2)) (isPR_program isPR1_res_concl)) (PRs_cons 2 0 (PR_proj 2 (Fin.FS Fin.FZ)) (PRs_nil 2))) (isPR_program isPR2_eqb).

#[local] Opaque program_at.

Definition prf_program : MuRec 2 :=
  MR_compose (MRs_cons (fromPrimRec prf_positive_program) (MRs_cons (fromPrimRec prf_conclusion_program) MRs_nil)) mul_program.

Lemma PA_prf_result (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  : PA_context ps ⊢ program_at (fromPrimRec prf_result_program) [q; c] r.
Proof.
  unfold prf_result_program. eapply PA_program_compose_intro with (mids := [q]); [reflexivity | reflexivity | | exact CHECK].
  eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
Qed.

Lemma PA_prf_positive_branch (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith) (out : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  (VALUE : PA_context ps ⊢ program_at ltb_program [Zero; r] out)
  : PA_context ps ⊢ program_at (fromPrimRec prf_positive_program) [q; c] out.
Proof.
  unfold prf_positive_program. eapply PA_program_compose_intro with (mids := [Zero; r]); [reflexivity | reflexivity | | exact VALUE].
  eapply ConjunctionI.
  - eapply PA_program_const_value with (c := 0). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_prf_result. exact CHECK.
Qed.

Lemma PA_prf_conclusion_branch (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith) (d : trm L_arith) (out : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  (CONCL : PA_context ps ⊢ program_at res_concl_program [r] d)
  (VALUE : PA_context ps ⊢ program_at eqb_program [d; c] out)
  : PA_context ps ⊢ program_at (fromPrimRec prf_conclusion_program) [q; c] out.
Proof.
  unfold prf_conclusion_program. eapply PA_program_compose_intro with (mids := [d; c]); [reflexivity | reflexivity | | exact VALUE].
  eapply ConjunctionI.
  - eapply PA_program_compose_intro with (mids := [r]); [reflexivity | reflexivity | | exact CONCL].
    eapply ConjunctionI; [ | eapply EquationI]. eapply PA_prf_result. exact CHECK.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
Qed.

Theorem PA_prf_intro (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  (POS : PA_context ps ⊢ Lt Zero r)
  (CONCL : PA_context ps ⊢ program_at res_concl_program [r] c)
  : PA_context ps ⊢ program_at prf_program [q; c] (Succ Zero).
Proof.
  unfold prf_program. eapply PA_program_compose_intro with (mids := [Succ Zero; Succ Zero]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_prf_positive_branch with (r := r); [exact CHECK | ]. eapply PA_program_ltb_true. exact POS.
    + eapply ConjunctionI; [ | eapply EquationI].
      eapply PA_prf_conclusion_branch with (r := r) (d := c); [exact CHECK | exact CONCL | ]. eapply PA_program_eqb_true. eapply EquationI.
  - eapply program_at_output with (out := Mult (Succ Zero) (Succ Zero)); [reflexivity | | eapply PA_program_mul_value].
    eapply extend_proves; [eapply PA_context_extends | ]. pa_ring.
Qed.

Lemma PA_prf_false_positive (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  (NEG : PA_context ps ⊢ Neg_frm (Lt Zero r))
  : PA_context ps ⊢ program_at prf_program [q; c] Zero.
Proof.
  eapply PA_program_total_case with (p := prf_conclusion_program) (ins := [q; c]); [reflexivity | ]. intros out.
  unfold prf_program. eapply PA_program_compose_intro with (mids := [Zero; out]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI; [ | eapply ConjunctionI].
    + eapply PA_prf_positive_branch with (r := r).
      * eapply proves_insert. exact CHECK.
      * eapply PA_program_ltb_false. eapply proves_insert. exact NEG.
    + eapply proves_insert_hyp.
    + eapply EquationI.
  - eapply program_at_output with (out := Mult Zero out); [reflexivity | | eapply PA_program_mul_value].
    eapply extend_proves; [eapply PA_context_extends | ]. pa_ring.
Qed.

Lemma PA_prf_false_conclusion (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith) (d : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  (CONCL : PA_context ps ⊢ program_at res_concl_program [r] d)
  (NEG : PA_context ps ⊢ Neg_frm (Eqn_frm d c))
  : PA_context ps ⊢ program_at prf_program [q; c] Zero.
Proof.
  eapply PA_program_total_case with (p := prf_positive_program) (ins := [q; c]); [reflexivity | ]. intros out.
  unfold prf_program. eapply PA_program_compose_intro with (mids := [out; Zero]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI; [eapply proves_insert_hyp | ]. eapply ConjunctionI; [ | eapply EquationI].
    eapply PA_prf_conclusion_branch with (r := r) (d := d).
    + eapply proves_insert. exact CHECK.
    + eapply proves_insert. exact CONCL.
    + eapply PA_program_eqb_false. eapply proves_insert. exact NEG.
  - eapply program_at_output with (out := Mult out Zero); [reflexivity | | eapply PA_program_mul_value].
    eapply extend_proves; [eapply PA_context_extends | ]. pa_ring.
Qed.

Theorem PA_prf_positive (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (PROVE : PA_context ps ⊢ program_at prf_program [q; c] (Succ Zero))
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  : PA_context ps ⊢ Lt Zero r.
Proof.
  eapply NegationE. change (PA_context (Neg_frm (Lt Zero r) :: ps) ⊢ Bot_frm).
  eapply PA_program_boolean_contradiction with (p := prf_program) (ins := [q; c]); [reflexivity | | ].
  - eapply proves_insert. exact PROVE.
  - eapply PA_prf_false_positive with (r := r); [ | eapply proves_insert_hyp]. eapply proves_insert. exact CHECK.
Qed.

Theorem PA_prf_conclusion (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (PROVE : PA_context ps ⊢ program_at prf_program [q; c] (Succ Zero))
  (CHECK : PA_context ps ⊢ program_at proof_check_program [q] r)
  : PA_context ps ⊢ program_at res_concl_program [r] c.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_res_concl) (ins := [r]); [reflexivity | ]. intros d.
  eapply program_at_output with (out := d); [reflexivity | | eapply proves_insert_hyp].
  eapply NegationE. change (PA_context (Neg_frm (Eqn_frm d c) :: program_at res_concl_program [r] d :: ps) ⊢ Bot_frm).
  eapply PA_program_boolean_contradiction with (p := prf_program) (ins := [q; c]); [reflexivity | | ].
  - do 2 eapply proves_insert. exact PROVE.
  - eapply PA_prf_false_conclusion with (r := r) (d := d); [ | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. exact CHECK.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_prf_case (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ program_at prf_program [q; c] (Succ Zero))
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall r : trm L_arith, PA_context ps' ⊢ program_at proof_check_program [q] r -> PA_context ps' ⊢ Lt Zero r -> PA_context ps' ⊢ program_at res_concl_program [r] c -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := p) (ins := [q]); [reflexivity | ]. intros r.
  eapply CASE with (r := r).
  - intros phi IN. simpl. rewrite E.in_insert_iff. right. exact IN.
  - eapply proves_insert_hyp.
  - eapply PA_prf_positive with (q := q) (c := c); [ | eapply proves_insert_hyp]. eapply proves_insert. exact PROVE.
  - eapply PA_prf_conclusion with (q := q); [ | eapply proves_insert_hyp]. eapply proves_insert. exact PROVE.
Qed.

End CHECKER.

End ProofResult.

Definition proof_check_program (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) : MuRec 1 :=
  fromPrimRec (isPR_program (isPR1_proof_check ax PR_ax)).

Section PRF_PROGRAM.

#[local] Opaque program_at isPR1_proof_check.

(** The program of [Prf_frm] is the result decoder applied to the proof checker. *)
Corollary prf_program_equation (T : FolTheory.Theory L_arith) (A : axiomatization T)
  : prf_program A = ProofResult.prf_program (isPR_program (isPR1_proof_check (ax_check A) (ax_check_isPR A))).
Proof.
  unfold prf_program, isPR2_prf_check, ProofResult.prf_program, ProofResult.prf_positive_program, ProofResult.prf_conclusion_program, ProofResult.prf_result_program.
  destruct (isPR1_proof_check (ax_check A) (ax_check_isPR A)) as [p SPEC]. reflexivity.
Qed.

Theorem PA_prf_intro (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at (proof_check_program (ax_check A) (ax_check_isPR A)) [q] r)
  (POS : PA_context ps ⊢ Lt Zero r)
  (CONCL : PA_context ps ⊢ program_at res_concl_program [r] c)
  : PA_context ps ⊢ program_at (prf_program A) [q; c] (Succ Zero).
Proof.
  rewrite prf_program_equation. eapply ProofResult.PA_prf_intro; [exact CHECK | exact POS | exact CONCL].
Qed.

Theorem PA_prf_case (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (q : trm L_arith) (c : trm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ program_at (prf_program A) [q; c] (Succ Zero))
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall r : trm L_arith, PA_context ps' ⊢ program_at (proof_check_program (ax_check A) (ax_check_isPR A)) [q] r -> PA_context ps' ⊢ Lt Zero r -> PA_context ps' ⊢ program_at res_concl_program [r] c -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  rewrite prf_program_equation in PROVE. eapply ProofResult.PA_prf_case with (PROVE := PROVE). exact CASE.
Qed.

End PRF_PROGRAM.

(** ** Proof checking *)

Section PROOF_CHECKING.

#[local] Opaque program_at.

Definition proof_body_program (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) : MuRec 2 :=
  fromPrimRec (isPR_program (isPR2_proof_body ax PR_ax)).

Definition rule_MP_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_rule_MP).

Lemma proof_check_program_equation (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c)))
  : proof_check_program ax PR_ax = cov_program 0 (isPR_program (isPR2_proof_body ax PR_ax)).
Proof.
  unfold proof_check_program, isPR1_proof_check, isPR1_cov_rec0.
  rewrite isPR_program_ext, cov_program_equation, isPR_program_ext. reflexivity.
Qed.

Definition field_test_program_at (k : nat) (p : MuRec 1) (n : nat) : MuRec (S k) :=
  MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj Fin.FZ) MRs_nil) p) (MRs_cons (const_program (S k) n) MRs_nil)) eqb_program.

Definition field_test_program : MuRec 1 -> nat -> MuRec 2 :=
  field_test_program_at 1.

Lemma PA_field_test_at (ps : list (frm L_arith)) (k : nat) (p : MuRec 1) (n : nat) (q : trm L_arith) (ins : list (trm L_arith)) (t : trm L_arith) (out : trm L_arith)
  (LEN : length ins = k)
  (FIELD : PA_context ps ⊢ program_at p [q] t)
  (TEST : PA_context ps ⊢ program_at eqb_program [t; numeral n] out)
  : PA_context ps ⊢ program_at (field_test_program_at k p n) (q :: ins) out.
Proof.
  assert (LEN' : length (q :: ins) = S k) by now rewrite length_cons, LEN.
  unfold field_test_program_at. eapply PA_program_compose_intro with (mids := [t; numeral n]); [exact LEN' | reflexivity | | exact TEST].
  eapply ConjunctionI.
  - eapply PA_program_compose_intro with (mids := [q]); [exact LEN' | reflexivity | | exact FIELD].
    eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). exact LEN'.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_const_value. exact LEN'.
Qed.

Corollary PA_field_test (ps : list (frm L_arith)) (p : MuRec 1) (n : nat) (q : trm L_arith) (h : trm L_arith) (t : trm L_arith) (out : trm L_arith)
  (FIELD : PA_context ps ⊢ program_at p [q] t)
  (TEST : PA_context ps ⊢ program_at eqb_program [t; numeral n] out)
  : PA_context ps ⊢ program_at (field_test_program p n) [q; h] out.
Proof.
  eapply PA_field_test_at; [reflexivity | exact FIELD | exact TEST].
Qed.

Lemma PA_field_test_numeral_at (ps : list (frm L_arith)) (k : nat) (p : MuRec 1) (n : nat) (m : nat) (q : trm L_arith) (ins : list (trm L_arith))
  (LEN : length ins = k)
  (FIELD : PA_context ps ⊢ program_at p [q] (numeral m))
  : PA_context ps ⊢ program_at (field_test_program_at k p n) (q :: ins) (numeral (Nat.b2n (m =? n))).
Proof.
  eapply PA_field_test_at with (t := numeral m); [exact LEN | exact FIELD | ].
  eapply PA_program_numeral with (p := eqb_program) (xs := VCons 1 m (VCons 0 n VNil)) (m := Nat.b2n (m =? n)).
  eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Corollary PA_field_test_numeral (ps : list (frm L_arith)) (p : MuRec 1) (n : nat) (m : nat) (q : trm L_arith) (h : trm L_arith)
  (FIELD : PA_context ps ⊢ program_at p [q] (numeral m))
  : PA_context ps ⊢ program_at (field_test_program p n) [q; h] (numeral (Nat.b2n (m =? n))).
Proof.
  eapply PA_field_test_numeral_at; [reflexivity | exact FIELD].
Qed.

Definition hist_child_program (i : nat) : MuRec 2 :=
  MR_compose (MRs_cons (MR_proj (Fin.FS Fin.FZ)) (MRs_cons (MR_proj Fin.FZ) (MRs_cons (MR_compose (MRs_cons (MR_proj Fin.FZ) (MRs_cons (const_program 2 i) MRs_nil)) child_program) MRs_nil))) hist_get_program.

Lemma PA_hist_child (ps : list (frm L_arith)) (i : nat) (q : trm L_arith) (h : trm L_arith) (q' : trm L_arith) (out : trm L_arith)
  (CHILD : PA_context ps ⊢ program_at child_program [q; numeral i] q')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; q; q'] out)
  : PA_context ps ⊢ program_at (hist_child_program i) [q; h] out.
Proof.
  unfold hist_child_program. eapply PA_program_compose_intro with (mids := [h; q; q']); [reflexivity | reflexivity | | exact READ].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI].
      eapply PA_program_compose_intro with (mids := [q; numeral i]); [reflexivity | reflexivity | | exact CHILD].
      eapply ConjunctionI.
      * eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_const_value. reflexivity.
Qed.

Lemma PA_proof_body_MP (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (h : trm L_arith) (q' : trm L_arith) (q'' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 1))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [q; numeral 0] q')
  (CHILD' : PA_context ps ⊢ program_at child_program [q; numeral 1] q'')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; q; q'] r)
  (READ' : PA_context ps ⊢ program_at hist_get_program [h; q; q''] r')
  (RULE : PA_context ps ⊢ program_at rule_MP_program [r; r'] out)
  : PA_context ps ⊢ program_at (proof_body_program ax PR_ax) [q; h] out.
Proof.
  unfold proof_body_program, isPR2_proof_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_l; [reflexivity | ].
    change (PA_context ps ⊢ program_at (field_test_program tag_program 0) [q; h] Zero).
    eapply PA_field_test with (t := numeral 1); [exact TAG | ].
    eapply PA_program_eqb_false. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q1_inst.
  - eapply PA_program_if_true; [reflexivity | | ].
    + eapply PA_program_andb_true; [reflexivity | | ].
      * change (PA_context ps ⊢ program_at (field_test_program tag_program 1) [q; h] (Succ Zero)).
        eapply PA_field_test with (t := numeral 1); [exact TAG | ]. eapply PA_program_eqb_true. eapply EquationI.
      * change (PA_context ps ⊢ program_at (field_test_program arity_program 2) [q; h] (Succ Zero)).
        eapply PA_field_test with (t := numeral 2); [exact ARITY | ]. eapply PA_program_eqb_true. eapply EquationI.
    + change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (hist_child_program 0) (MRs_cons (hist_child_program 1) MRs_nil)) rule_MP_program) [q; h] out).
      eapply PA_program_compose_intro with (mids := [r; r']); [reflexivity | reflexivity | | exact RULE].
      eapply ConjunctionI.
      * eapply PA_hist_child with (q' := q'); [exact CHILD | exact READ].
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_hist_child with (q' := q''); [exact CHILD' | exact READ'].
Qed.

#[local] Opaque isPR2_proof_body.

Theorem PA_proof_check_MP (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (q' : trm L_arith) (q'' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at mp_program [q'; q''] q)
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q'] r)
  (CHECK' : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q''] r')
  (RULE : PA_context ps ⊢ program_at rule_MP_program [r; r'] out)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] out.
Proof.
  rewrite proof_check_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program (isPR2_proof_body ax PR_ax))) (ins := [q]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  change (PA_context (program_at (fromPrimRec (cov_history_program 0 (isPR_program (isPR2_proof_body ax PR_ax)))) [q] h :: ps) ⊢ program_at (proof_body_program ax PR_ax) [q; h] out).
  eapply PA_proof_body_MP with (q' := q') (q'' := q'') (r := r) (r' := r').
  - eapply PA_node2_tag. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
  - eapply PA_node2_arity. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program (isPR2_proof_body ax PR_ax)) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_first. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
    + eapply proves_insert. rewrite <- proof_check_program_equation. exact CHECK.
  - eapply PA_cov_history_lookup with (p := isPR_program (isPR2_proof_body ax PR_ax)) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. rewrite <- mp_program_equation. exact NODE.
    + eapply proves_insert. rewrite <- proof_check_program_equation. exact CHECK'.
  - eapply proves_insert. exact RULE.
Qed.

Lemma PA_rule_MP_intro (ps : list (frm L_arith)) (r : trm L_arith) (r' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith) (hs : trm L_arith) (hs' : trm L_arith) (hs'' : trm L_arith) (out : trm L_arith)
  (POS : PA_context ps ⊢ Lt Zero r)
  (POS' : PA_context ps ⊢ Lt Zero r')
  (CONCL : PA_context ps ⊢ program_at res_concl_program [r] imp)
  (CONCL' : PA_context ps ⊢ program_at res_concl_program [r'] c)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  (HYPS : PA_context ps ⊢ program_at res_hyps_program [r] hs)
  (HYPS' : PA_context ps ⊢ program_at res_hyps_program [r'] hs')
  (APP : PA_context ps ⊢ program_at list_app_program [hs; hs'] hs'')
  (RES : PA_context ps ⊢ program_at res_program [hs''; c'] out)
  : PA_context ps ⊢ program_at rule_MP_program [r; r'] out.
Proof.
  unfold rule_MP_program, isPR2_rule_MP, isPR_ltb, isPR_eqb. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_andb_true; [reflexivity | | ].
      * eapply PA_program_andb_true; [reflexivity | | ].
        { eapply PA_program_andb_true; [reflexivity | | ].
          - eapply PA_program_compose2 with (PR_f := isPR2_ltb) (t := Zero) (t' := r); [reflexivity | | | ].
            + eapply PA_program_const_value. reflexivity.
            + eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
            + eapply PA_program_ltb_true. exact POS.
          - eapply PA_program_compose2 with (PR_f := isPR2_ltb) (t := Zero) (t' := r'); [reflexivity | | | ].
            + eapply PA_program_const_value. reflexivity.
            + eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
            + eapply PA_program_ltb_true. exact POS'.
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := numeral 8) (t' := numeral 8); [reflexivity | | | ].
          - eapply PA_program_compose1 with (PR_f := isPR1_res_hyps) (t := imp); [reflexivity | | ].
            + eapply PA_program_compose1 with (PR_f := isPR1_res_concl) (t := r); [reflexivity | | exact CONCL].
              eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
            + eapply PA_node2_tag. exact IMP.
          - eapply PA_program_const_value. reflexivity.
          - eapply PA_program_eqb_true. eapply EquationI.
        }
      * eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := numeral 2) (t' := numeral 2); [reflexivity | | | ].
        { eapply PA_program_compose1 with (PR_f := isPR1_arity_of) (t := imp); [reflexivity | | ].
          - eapply PA_program_compose1 with (PR_f := isPR1_res_concl) (t := r); [reflexivity | | exact CONCL].
            eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
          - eapply PA_node2_arity. exact IMP.
        }
        { eapply PA_program_const_value. reflexivity. }
        { eapply PA_program_eqb_true. eapply EquationI. }
    + eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := c) (t' := c); [reflexivity | | | ].
      * eapply PA_program_compose2 with (PR_f := isPR2_child) (t := imp) (t' := Zero); [reflexivity | | | ].
        { eapply PA_program_compose1 with (PR_f := isPR1_res_concl) (t := r); [reflexivity | | exact CONCL].
          eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
        }
        { eapply PA_program_const_value. reflexivity. }
        { eapply PA_node2_child_zero. exact IMP. }
      * eapply PA_program_compose1 with (PR_f := isPR1_res_concl) (t := r'); [reflexivity | | exact CONCL'].
        eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
      * eapply PA_program_eqb_true. eapply EquationI.
  - eapply PA_program_compose2 with (PR_f := isPR2_res) (t := hs'') (t' := c'); [reflexivity | | | exact RES].
    + eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := hs) (t' := hs'); [reflexivity | | | exact APP].
      * eapply PA_program_compose1 with (PR_f := isPR1_res_hyps) (t := r); [reflexivity | | exact HYPS].
        eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
      * eapply PA_program_compose1 with (PR_f := isPR1_res_hyps) (t := r'); [reflexivity | | exact HYPS'].
        eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := imp) (t' := numeral 1); [reflexivity | | | ].
      * eapply PA_program_compose1 with (PR_f := isPR1_res_concl) (t := r); [reflexivity | | exact CONCL].
        eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
      * eapply PA_program_const_value. reflexivity.
      * eapply PA_node2_child_one. exact IMP.
Qed.

Lemma PA_rule_MP_case (ps : list (frm L_arith)) (r : trm L_arith) (r' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith) (C : frm L_arith)
  (POS : PA_context ps ⊢ Lt Zero r)
  (POS' : PA_context ps ⊢ Lt Zero r')
  (CONCL : PA_context ps ⊢ program_at res_concl_program [r] imp)
  (CONCL' : PA_context ps ⊢ program_at res_concl_program [r'] c)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  (CASE : forall out : trm L_arith, PA_context (program_at rule_MP_program [r; r'] out :: program_at res_concl_program [out] c' :: Lt Zero out :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_res_hyps) (ins := [r]); [reflexivity | ]. intros hs.
  eapply PA_program_total_case with (p := isPR_program isPR1_res_hyps) (ins := [r']); [reflexivity | ]. intros hs'.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_app) (ins := [hs; hs']); [reflexivity | ]. intros hs''.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [hs''; c']); [reflexivity | ]. intros out.
  eapply ImplicationE with (A := program_at rule_MP_program [r; r'] out).
  - eapply ImplicationE with (A := program_at res_concl_program [out] c').
    + eapply ImplicationE with (A := Lt Zero out).
      * do 4 eapply proves_insert. do 3 eapply ImplicationI. exact (CASE out).
      * eapply PA_res_positive. eapply proves_insert_hyp.
    + eapply ConjunctionE2. eapply PA_res_decode. eapply proves_insert_hyp.
  - eapply PA_rule_MP_intro with (c := c) (imp := imp) (hs := hs) (hs' := hs') (hs'' := hs'').
    + do 4 eapply proves_insert. exact POS.
    + do 4 eapply proves_insert. exact POS'.
    + do 4 eapply proves_insert. exact CONCL.
    + do 4 eapply proves_insert. exact CONCL'.
    + do 4 eapply proves_insert. exact IMP.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
Qed.

(** This closure theorem keeps both proof codes as arbitrary arithmetic
    terms and uses the original Prf program throughout. *)
Theorem PA_prf_MP (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (q : trm L_arith) (q' : trm L_arith) (q'' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at (prf_program A) [q; imp] (Succ Zero))
  (CHECK' : PA_context ps ⊢ program_at (prf_program A) [q'; c] (Succ Zero))
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  (NODE : PA_context ps ⊢ program_at mp_program [q; q'] q'')
  : PA_context ps ⊢ program_at (prf_program A) [q''; c'] (Succ Zero).
Proof.
  eapply PA_prf_case with (PROVE := CHECK). intros ps' EXTENDS r RAW POS CONCL.
  eapply PA_prf_case with (q := q') (c := c).
  - eapply extend_proves; [exact EXTENDS | exact CHECK'].
  - intros ps'' EXTENDS' r' RAW' POS' CONCL'.
    eapply PA_rule_MP_case with (r := r) (r' := r') (c := c) (c' := c') (imp := imp).
    + eapply extend_proves; [exact EXTENDS' | exact POS].
    + exact POS'.
    + eapply extend_proves; [exact EXTENDS' | exact CONCL].
    + exact CONCL'.
    + eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | exact IMP].
    + intros out. eapply PA_prf_intro with (r := out).
      * eapply PA_proof_check_MP with (q' := q) (q'' := q') (r := r) (r' := r').
        { do 3 eapply proves_insert. eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | exact NODE]. }
        { do 3 eapply proves_insert. eapply extend_proves; [exact EXTENDS' | exact RAW]. }
        { do 3 eapply proves_insert. exact RAW'. }
        { eapply proves_insert_hyp. }
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
Qed.

End PROOF_CHECKING.

(** ** Numeral codes *)

Definition numeral_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_numeral_code).

Corollary numeral_program_equation
  : numeral_program = MR_primRec (const_program 0 (node 1 [])) (MR_compose (MRs_cons (MR_proj (FS FZ)) (@MRs_nil 2)) (node1_program 2)).
Proof.
  reflexivity.
Qed.

(** These are equations for the original numeral-code program. The input
    n and the output codes in the successor rule remain arithmetic terms. *)
Theorem PA_numeral_zero (ps : list (frm L_arith))
  : PA_context ps ⊢ program_at numeral_program [Zero] (numeral (node 1 [])).
Proof.
  rewrite numeral_program_equation. eapply PA_program_primRec_zero with (ins := []); [reflexivity | ].
  eapply PA_program_const_value. reflexivity.
Qed.

Theorem PA_numeral_succ (ps : list (frm L_arith)) (n : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [n] c)
  (NODE : PA_context ps ⊢ program_at (node1_program 2) [c] c')
  : PA_context ps ⊢ program_at numeral_program [Succ n] c'.
Proof.
  rewrite numeral_program_equation in NUMERAL |- *.
  eapply PA_program_primRec_succ with (ins := []) (out := c); [reflexivity | exact NUMERAL | ].
  eapply PA_program_compose_intro with (mids := [c]); [reflexivity | reflexivity | | exact NODE].
  eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS FZ). reflexivity.
Qed.

(** A single internal induction transports a constant program property
    through the existing numeral-code constructor. *)
Section NUMERAL_PROPERTY.

Context (p : MuRec 1) (m : nat).

#[local] Opaque program_at.

Definition numeral_witness_template : frm L_arith :=
  Exs_frm 1 (Con_frm (program_at numeral_program [Var_trm 0] (Var_trm 1)) (program_at p [Var_trm 1] (numeral m))).

Definition numeral_witness (n : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [n]) numeral_witness_template.

Lemma numeral_witness_template_free (z : ivar)
  (FREE : is_free_in_frm z numeral_witness_template = true)
  : z < 1.
Proof.
  destruct (lt_dec z 1) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z numeral_witness_template = false).
  { unfold numeral_witness_template. destruct (Nat.eq_dec z 1) as [EQ | NE].
    - subst z. eapply Exs_bound_closed.
    - eapply Exs_not_free.
      change (is_free_in_frm z (program_at numeral_program [Var_trm 0] (Var_trm 1)) || is_free_in_frm z (program_at p [Var_trm 1] (numeral m)) = false).
      rewrite orb_false_iff. split.
      + eapply program_at_fresh; [reflexivity | | ].
        * econs; [ | econs]. rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
        * rewrite is_free_in_trm_Var, Nat.eqb_neq. congruence.
      + eapply program_at_fresh; [reflexivity | | ].
        * econs; [ | econs]. rewrite is_free_in_trm_Var, Nat.eqb_neq. congruence.
        * eapply numeral_closed with (n := m).
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary numeral_witness_subst (s : subst L_arith) (n : trm L_arith)
  : subst_frm s (numeral_witness n) = numeral_witness (subst_trm s n).
Proof.
  unfold numeral_witness. rewrite subst_list_template by eapply numeral_witness_template_free. reflexivity.
Qed.

Lemma PA_numeral_witness_intro (ps : list (frm L_arith)) (n : trm L_arith) (c : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [n] c)
  (VALUE : PA_context ps ⊢ program_at p [c] (numeral m))
  : PA_context ps ⊢ numeral_witness n.
Proof.
  unfold numeral_witness, numeral_witness_template. eapply for_Exs_subst_I with (t := c).
  unfold Con_frm. rewrite subst_frm_Neg, subst_frm_Imp, subst_frm_Neg.
  repeat rewrite program_at_subst by reflexivity. rewrite subst_trm_numeral. eapply ConjunctionI; [exact NUMERAL | exact VALUE].
Qed.

Lemma PA_numeral_witness_case (ps : list (frm L_arith)) (n : trm L_arith) (C : frm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_witness n)
  (CASE : forall c : trm L_arith, PA_context (Con_frm (program_at numeral_program [n] c) (program_at p [c] (numeral m)) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold numeral_witness, numeral_witness_template in WITNESS.
  eapply PA_Exs_subst_case with (PROVE := WITNESS). intros c.
  unfold Con_frm. rewrite subst_frm_Neg, subst_frm_Imp, subst_frm_Neg.
  repeat rewrite program_at_subst by reflexivity. rewrite subst_trm_numeral. exact (CASE c).
Qed.

Context (BASE : PA_context [] ⊢ program_at p [numeral (node 1 [])] (numeral m)).
Context (STEP : forall ps : list (frm L_arith), forall c : trm L_arith, forall c' : trm L_arith, PA_context ps ⊢ program_at (node1_program 2) [c] c' -> PA_context ps ⊢ program_at p [c] (numeral m) -> PA_context ps ⊢ program_at p [c'] (numeral m)).

Theorem PA_numeral_witness
  : FolTheory.ofTheory PA_rec ⊢ numeral_witness (Var_trm 0).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite numeral_witness_subst. change (PA_context [] ⊢ numeral_witness Zero).
    eapply PA_numeral_witness_intro with (c := numeral (node 1 [])); [eapply PA_numeral_zero | exact BASE].
  - rewrite numeral_witness_subst. change (PA_context [numeral_witness (Var_trm 0)] ⊢ numeral_witness (Succ (Var_trm 0))).
    eapply PA_numeral_witness_case with (n := Var_trm 0); [eapply proves_insert_hyp | ]. intros c.
    eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [c]); [reflexivity | ]. intros c'.
    eapply PA_numeral_witness_intro with (c := c').
    + eapply PA_numeral_succ with (c := c); [ | eapply proves_insert_hyp].
      eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
    + eapply STEP with (c := c); [eapply proves_insert_hyp | ].
      eapply proves_insert. eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Theorem PA_numeral_code_property (ps : list (frm L_arith)) (n : trm L_arith) (c : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [n] c)
  : PA_context ps ⊢ program_at p [c] (numeral m).
Proof.
  eapply PA_numeral_witness_case with (n := n).
  - eapply extend_proves; [eapply PA_context_extends | ].
    pose proof (PA_substitutivity (one_subst 0 n) (numeral_witness (Var_trm 0)) PA_numeral_witness) as WITNESS.
    rewrite numeral_witness_subst in WITNESS. exact WITNESS.
  - intros c'.
    eapply ImplicationE with (A := program_at p [c'] (numeral m)).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
      eapply ImplicationE with (A := program_at numeral_program [n] c).
      * eapply ImplicationE with (A := program_at numeral_program [n] c').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity. }
        { eapply ConjunctionE1. eapply proves_insert_hyp. }
      * eapply proves_insert. exact NUMERAL.
    + eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

End NUMERAL_PROPERTY.

(** ** Syntax checking *)

Section SYNTAX_CHECKING.

#[local] Opaque program_at.

(** The syntax validator uses the earlier tag factory, whose program has
    an identity input composition in front of the list-head decoder. *)
Definition syntax_tag_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_tag_of).

Definition trm_body_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_trm_code_body).

Definition trm_value_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_trm_code_val).

Definition trm_check_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_is_trm_code).

Lemma trm_value_program_equation
  : trm_value_program = cov_program 0 (isPR_program isPR2_trm_code_body).
Proof.
  unfold trm_value_program, isPR1_trm_code_val, isPR1_cov_rec0.
  rewrite isPR_program_ext, cov_program_equation, isPR_program_ext. reflexivity.
Qed.

Lemma PA_syntax_tag (ps : list (frm L_arith)) (c : trm L_arith) (tag : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] tag)
  : PA_context ps ⊢ program_at syntax_tag_program [c] tag.
Proof.
  change (PA_context ps ⊢ program_at (MR_compose (MRs_cons (MR_proj FZ) (@MRs_nil 1)) tag_program) [c] tag).
  eapply PA_program_compose_intro with (mids := [c]); [reflexivity | reflexivity | | exact TAG].
  eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_trm_body_succ (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral 2))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 1))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] out)
  : PA_context ps ⊢ program_at trm_body_program [c; h] out.
Proof.
  assert (TAG' : PA_context ps ⊢ program_at syntax_tag_program [c] (numeral 2)).
  { eapply PA_syntax_tag. exact TAG. }
  unfold trm_body_program, isPR2_trm_code_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_l; [reflexivity | ].
    change (PA_context ps ⊢ program_at (field_test_program syntax_tag_program 0) [c; h] Zero).
    eapply PA_field_test with (t := numeral 2); [exact TAG' | ].
    eapply PA_program_eqb_false. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q_numeral_neq. unfold ne. lia.
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_l; [reflexivity | ].
      change (PA_context ps ⊢ program_at (field_test_program syntax_tag_program 1) [c; h] Zero).
      eapply PA_field_test with (t := numeral 2); [exact TAG' | ].
      eapply PA_program_eqb_false. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q_numeral_neq. unfold ne. lia.
    + eapply PA_program_if_true; [reflexivity | | ].
      * eapply PA_program_andb_true; [reflexivity | | ].
        { change (PA_context ps ⊢ program_at (field_test_program syntax_tag_program 2) [c; h] (Succ Zero)).
          eapply PA_field_test with (t := numeral 2); [exact TAG' | ]. eapply PA_program_eqb_true. eapply EquationI.
        }
        { change (PA_context ps ⊢ program_at (field_test_program arity_program 1) [c; h] (Succ Zero)).
          eapply PA_field_test with (t := numeral 1); [exact ARITY | ]. eapply PA_program_eqb_true. eapply EquationI.
        }
      * change (PA_context ps ⊢ program_at (hist_child_program 0) [c; h] out).
        eapply PA_hist_child with (q' := c'); [exact CHILD | exact READ].
Qed.

Lemma PA_trm_body_var (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] Zero)
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 1))
  : PA_context ps ⊢ program_at trm_body_program [c; h] (Succ Zero).
Proof.
  unfold trm_body_program, isPR2_trm_code_body. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + change (PA_context ps ⊢ program_at (field_test_program syntax_tag_program 0) [c; h] (numeral (Nat.b2n (0 =? 0)))).
      eapply PA_field_test_numeral. eapply PA_syntax_tag. exact TAG.
    + change (PA_context ps ⊢ program_at (field_test_program arity_program 1) [c; h] (numeral (Nat.b2n (1 =? 1)))).
      eapply PA_field_test_numeral. exact ARITY.
  - eapply PA_program_const_value with (c := 1). reflexivity.
Qed.

Lemma PA_trm_body_binary (ps : list (frm L_arith)) (tag : nat) (c : trm L_arith) (h : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (KIND : tag = 3 \/ tag = 4)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (CHILD' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c'')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] (Succ Zero))
  (READ' : PA_context ps ⊢ program_at hist_get_program [h; c; c''] (Succ Zero))
  : PA_context ps ⊢ program_at trm_body_program [c; h] (Succ Zero).
Proof.
  assert (TAG' : PA_context ps ⊢ program_at syntax_tag_program [c] (numeral tag)).
  { eapply PA_syntax_tag. exact TAG. }
  assert (ARITY0 : PA_context ps ⊢ program_at (field_test_program arity_program 0) [c; h] Zero).
  { eapply PA_field_test_numeral with (m := 2). exact ARITY. }
  assert (ARITY1 : PA_context ps ⊢ program_at (field_test_program arity_program 1) [c; h] Zero).
  { eapply PA_field_test_numeral with (m := 2). exact ARITY. }
  unfold trm_body_program, isPR2_trm_code_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_r; [reflexivity | exact ARITY1].
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_r; [reflexivity | exact ARITY0].
    + eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_andb_false_r; [reflexivity | exact ARITY1].
      * eapply PA_program_if_true; [reflexivity | | ].
        { eapply PA_program_andb_true; [reflexivity | | ].
          - destruct KIND as [-> | ->].
            + eapply PA_program_orb with (m := 1) (m' := 0); [reflexivity | | ].
              * eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 3) (m := 3). exact TAG'.
              * eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 4) (m := 3). exact TAG'.
            + eapply PA_program_orb with (m := 0) (m' := 1); [reflexivity | | ].
              * eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 3) (m := 4). exact TAG'.
              * eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 4) (m := 4). exact TAG'.
          - eapply PA_field_test_numeral with (p := arity_program) (n := 2) (m := 2). exact ARITY.
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_mul) (t := Succ Zero) (t' := Succ Zero); [reflexivity | | | ].
          - eapply PA_hist_child with (i := 0) (q' := c'); [exact CHILD | exact READ].
          - eapply PA_hist_child with (i := 1) (q' := c''); [exact CHILD' | exact READ'].
          - eapply PA_program_numeral with (p := mul_program) (xs := VCons 1 1 (VCons 0 1 VNil)) (m := 1).
            eapply fromPrimRec_good. eapply isPR_program_spec.
        }
Qed.

#[local] Opaque isPR2_trm_code_body.

Theorem PA_trm_value_var (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program 0) [x] c)
  : PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero).
Proof.
  rewrite trm_value_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_trm_code_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_trm_body_var.
  - eapply PA_node1_tag with (tag := 0). eapply proves_insert. exact NODE.
  - eapply PA_node1_arity. eapply proves_insert. exact NODE.
Qed.

(** The child code and its value remain arbitrary arithmetic terms. The
    course-of-values history supplies the recursive value at that code. *)
Theorem PA_trm_value_succ (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program 2) [c] c')
  (VALUE : PA_context ps ⊢ program_at trm_value_program [c] out)
  : PA_context ps ⊢ program_at trm_value_program [c'] out.
Proof.
  rewrite trm_value_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_trm_code_body)) (ins := [c']); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  change (PA_context (program_at (fromPrimRec (cov_history_program 0 (isPR_program isPR2_trm_code_body))) [c'] h :: ps) ⊢ program_at trm_body_program [c'; h] out).
  eapply PA_trm_body_succ with (c' := c).
  - eapply PA_node1_tag. eapply proves_insert. exact NODE.
  - eapply PA_node1_arity. eapply proves_insert. exact NODE.
  - eapply PA_node1_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_trm_code_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node1_bound. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- trm_value_program_equation. exact VALUE.
Qed.

Theorem PA_trm_value_binary (ps : list (frm L_arith)) (tag : nat) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (KIND : tag = 3 \/ tag = 4)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [c'; c''] c)
  (VALUE : PA_context ps ⊢ program_at trm_value_program [c'] (Succ Zero))
  (VALUE' : PA_context ps ⊢ program_at trm_value_program [c''] (Succ Zero))
  : PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero).
Proof.
  rewrite trm_value_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_trm_code_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_trm_body_binary with (tag := tag) (c' := c') (c'' := c''); [exact KIND | | | | | | ].
  - eapply PA_node2_tag. eapply proves_insert. exact NODE.
  - eapply PA_node2_arity. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_trm_code_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_first. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- trm_value_program_equation. exact VALUE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_trm_code_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- trm_value_program_equation. exact VALUE'.
Qed.

Theorem PA_trm_value_zero (ps : list (frm L_arith))
  : PA_context ps ⊢ program_at trm_value_program [numeral (node 1 [])] (Succ Zero).
Proof.
  assert (VALUE : trm_code_val (node 1 []) = 1).
  { rewrite trm_code_val_eq by eapply node_pos. rewrite tag_of_node, arity_of_node. reflexivity. }
  eapply PA_program_numeral with (p := trm_value_program) (xs := VCons 0 (node 1 []) VNil) (m := 1).
  rewrite <- VALUE. unfold trm_value_program. eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Theorem PA_trm_check_intro (ps : list (frm L_arith)) (c : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero))
  : PA_context ps ⊢ program_at trm_check_program [c] (Succ Zero).
Proof.
  unfold trm_check_program, isPR1_is_trm_code, isPR_ltb.
  eapply PA_program_compose2 with (PR_f := isPR2_ltb) (t := Zero) (t' := Succ Zero); [reflexivity | | | ].
  - eapply PA_program_const_value with (c := 0). reflexivity.
  - eapply PA_program_compose1 with (PR_f := isPR1_trm_code_val) (t := c); [reflexivity | | exact VALUE].
    eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_ltb_true. eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_le].
Qed.

Lemma PA_numeral_code_value (ps : list (frm L_arith)) (n : trm L_arith) (c : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [n] c)
  : PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero).
Proof.
  eapply PA_numeral_code_property with (n := n) (m := 1); [eapply PA_trm_value_zero | | exact NUMERAL].
  intros ps' c' c'' NODE VALUE. eapply PA_trm_value_succ with (c := c'); [exact NODE | exact VALUE].
Qed.

Corollary PA_numeral_code_valid (ps : list (frm L_arith)) (n : trm L_arith) (c : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [n] c)
  : PA_context ps ⊢ program_at trm_check_program [c] (Succ Zero).
Proof.
  eapply PA_trm_check_intro. eapply PA_numeral_code_value. exact NUMERAL.
Qed.

Definition frm_body_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_frm_code_body).

Definition frm_value_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_frm_code_val).

Definition frm_check_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_is_frm_code).

Lemma frm_value_program_equation
  : frm_value_program = cov_program 0 (isPR_program isPR2_frm_code_body).
Proof.
  unfold frm_value_program, isPR1_frm_code_val, isPR1_cov_rec0.
  rewrite isPR_program_ext, cov_program_equation, isPR_program_ext. reflexivity.
Qed.

Lemma PA_frm_body_atomic (ps : list (frm L_arith)) (tag : nat) (c : trm L_arith) (h : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (KIND : tag = 5 \/ tag = 6)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (CHILD' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c'')
  (CHECK : PA_context ps ⊢ program_at trm_check_program [c'] (Succ Zero))
  (CHECK' : PA_context ps ⊢ program_at trm_check_program [c''] (Succ Zero))
  : PA_context ps ⊢ program_at frm_body_program [c; h] (Succ Zero).
Proof.
  assert (TAG' : PA_context ps ⊢ program_at syntax_tag_program [c] (numeral tag)).
  { eapply PA_syntax_tag. exact TAG. }
  unfold frm_body_program, isPR2_frm_code_body. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + destruct KIND as [-> | ->].
      * eapply PA_program_orb with (m := 1) (m' := 0); [reflexivity | | ].
        { eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 5) (m := 5). exact TAG'. }
        { eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 6) (m := 5). exact TAG'. }
      * eapply PA_program_orb with (m := 0) (m' := 1); [reflexivity | | ].
        { eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 5) (m := 6). exact TAG'. }
        { eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 6) (m := 6). exact TAG'. }
    + eapply PA_field_test_numeral with (p := arity_program) (n := 2) (m := 2). exact ARITY.
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_compose1 with (PR_f := isPR1_is_trm_code) (t := c'); [reflexivity | | exact CHECK].
      eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Zero); [reflexivity | | | exact CHILD].
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply PA_program_compose1 with (PR_f := isPR1_is_trm_code) (t := c''); [reflexivity | | exact CHECK'].
      eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Succ Zero); [reflexivity | | | exact CHILD'].
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_const_value with (c := 1). reflexivity.
Qed.

Lemma PA_frm_body_neg (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral 7))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 1))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] out)
  : PA_context ps ⊢ program_at frm_body_program [c; h] out.
Proof.
  unfold frm_body_program, isPR2_frm_code_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_r; [reflexivity | ].
    eapply PA_field_test_numeral with (p := arity_program) (n := 2) (m := 1). exact ARITY.
  - eapply PA_program_if_true; [reflexivity | | ].
    + eapply PA_program_andb_true; [reflexivity | | ].
      * eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 7) (m := 7). eapply PA_syntax_tag. exact TAG.
      * eapply PA_field_test_numeral with (p := arity_program) (n := 1) (m := 1). exact ARITY.
    + eapply PA_hist_child with (i := 0) (q' := c'); [exact CHILD | exact READ].
Qed.

Lemma PA_frm_body_imp (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral 8))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (CHILD' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c'')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] (Succ Zero))
  (READ' : PA_context ps ⊢ program_at hist_get_program [h; c; c''] (Succ Zero))
  : PA_context ps ⊢ program_at frm_body_program [c; h] (Succ Zero).
Proof.
  assert (TAG' : PA_context ps ⊢ program_at syntax_tag_program [c] (numeral 8)).
  { eapply PA_syntax_tag. exact TAG. }
  unfold frm_body_program, isPR2_frm_code_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_l; [reflexivity | ].
    eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | ].
    + eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 5) (m := 8). exact TAG'.
    + eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 6) (m := 8). exact TAG'.
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_r; [reflexivity | ].
      eapply PA_field_test_numeral with (p := arity_program) (n := 1) (m := 2). exact ARITY.
    + eapply PA_program_if_true; [reflexivity | | ].
      * eapply PA_program_andb_true; [reflexivity | | ].
        { eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 8) (m := 8). exact TAG'. }
        { eapply PA_field_test_numeral with (p := arity_program) (n := 2) (m := 2). exact ARITY. }
      * eapply PA_program_compose2 with (PR_f := isPR2_mul) (t := Succ Zero) (t' := Succ Zero); [reflexivity | | | ].
        { eapply PA_hist_child with (i := 0) (q' := c'); [exact CHILD | exact READ]. }
        { eapply PA_hist_child with (i := 1) (q' := c''); [exact CHILD' | exact READ']. }
        { eapply PA_program_numeral with (p := mul_program) (xs := VCons 1 1 (VCons 0 1 VNil)) (m := 1).
          eapply fromPrimRec_good. eapply isPR_program_spec.
        }
Qed.

Lemma PA_frm_body_all (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral 9))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Succ Zero] c')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] out)
  : PA_context ps ⊢ program_at frm_body_program [c; h] out.
Proof.
  assert (TAG' : PA_context ps ⊢ program_at syntax_tag_program [c] (numeral 9)).
  { eapply PA_syntax_tag. exact TAG. }
  unfold frm_body_program, isPR2_frm_code_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_l; [reflexivity | ].
    eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | ].
    + eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 5) (m := 9). exact TAG'.
    + eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 6) (m := 9). exact TAG'.
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_r; [reflexivity | ].
      eapply PA_field_test_numeral with (p := arity_program) (n := 1) (m := 2). exact ARITY.
    + eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_andb_false_l; [reflexivity | ].
        eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 8) (m := 9). exact TAG'.
      * eapply PA_program_if_true; [reflexivity | | ].
        { eapply PA_program_andb_true; [reflexivity | | ].
          - eapply PA_field_test_numeral with (p := syntax_tag_program) (n := 9) (m := 9). exact TAG'.
          - eapply PA_field_test_numeral with (p := arity_program) (n := 2) (m := 2). exact ARITY.
        }
        { eapply PA_hist_child with (i := 1) (q' := c'); [exact CHILD | exact READ]. }
Qed.

#[local] Opaque isPR2_frm_code_body.

Theorem PA_frm_value_atomic (ps : list (frm L_arith)) (tag : nat) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (KIND : tag = 5 \/ tag = 6)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [c'; c''] c)
  (CHECK : PA_context ps ⊢ program_at trm_check_program [c'] (Succ Zero))
  (CHECK' : PA_context ps ⊢ program_at trm_check_program [c''] (Succ Zero))
  : PA_context ps ⊢ program_at frm_value_program [c] (Succ Zero).
Proof.
  rewrite frm_value_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_frm_code_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_frm_body_atomic with (tag := tag) (c' := c') (c'' := c''); [exact KIND | | | | | | ].
  - eapply PA_node2_tag. eapply proves_insert. exact NODE.
  - eapply PA_node2_arity. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply proves_insert. exact CHECK.
  - eapply proves_insert. exact CHECK'.
Qed.

Theorem PA_frm_value_neg (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program 7) [c'] c)
  (VALUE : PA_context ps ⊢ program_at frm_value_program [c'] out)
  : PA_context ps ⊢ program_at frm_value_program [c] out.
Proof.
  rewrite frm_value_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_frm_code_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_frm_body_neg with (c' := c').
  - eapply PA_node1_tag with (tag := 7). eapply proves_insert. exact NODE.
  - eapply PA_node1_arity. eapply proves_insert. exact NODE.
  - eapply PA_node1_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_frm_code_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node1_bound. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- frm_value_program_equation. exact VALUE.
Qed.

Theorem PA_frm_value_imp (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 8) [c'; c''] c)
  (VALUE : PA_context ps ⊢ program_at frm_value_program [c'] (Succ Zero))
  (VALUE' : PA_context ps ⊢ program_at frm_value_program [c''] (Succ Zero))
  : PA_context ps ⊢ program_at frm_value_program [c] (Succ Zero).
Proof.
  rewrite frm_value_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_frm_code_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_frm_body_imp with (c' := c') (c'' := c'').
  - eapply PA_node2_tag with (tag := 8). eapply proves_insert. exact NODE.
  - eapply PA_node2_arity. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_frm_code_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_first. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- frm_value_program_equation. exact VALUE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_frm_code_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- frm_value_program_equation. exact VALUE'.
Qed.

Theorem PA_frm_value_all (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 9) [x; c'] c)
  (VALUE : PA_context ps ⊢ program_at frm_value_program [c'] out)
  : PA_context ps ⊢ program_at frm_value_program [c] out.
Proof.
  rewrite frm_value_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_frm_code_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_frm_body_all with (c' := c').
  - eapply PA_node2_tag with (tag := 9). eapply proves_insert. exact NODE.
  - eapply PA_node2_arity. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_frm_code_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- frm_value_program_equation. exact VALUE.
Qed.

Theorem PA_frm_check_intro (ps : list (frm L_arith)) (c : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at frm_value_program [c] (Succ Zero))
  : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero).
Proof.
  unfold frm_check_program, isPR1_is_frm_code, isPR_ltb.
  eapply PA_program_compose2 with (PR_f := isPR2_ltb) (t := Zero) (t' := Succ Zero); [reflexivity | | | ].
  - eapply PA_program_const_value with (c := 0). reflexivity.
  - eapply PA_program_compose1 with (PR_f := isPR1_frm_code_val) (t := c); [reflexivity | | exact VALUE].
    eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_ltb_true. eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_le].
Qed.

End SYNTAX_CHECKING.

(** ** Quotation *)

(** The chosen binder depends only on the largest free variable of each
    substituted term, and not on its numerical value or its code. *)
Lemma chi_frm_last_same_in (s : subst L_arith) (s' : subst L_arith) (p : frm L_arith)
  (SAME : forall x : ivar, is_free_in_frm x p = true -> last_ivar_trm (s x) = last_ivar_trm (s' x))
  : chi_frm s p = chi_frm s' p.
Proof.
  assert (EQ : map (fun x : ivar => last_ivar_trm (s x)) (fvs_frm p) = map (fun x : ivar => last_ivar_trm (s' x)) (fvs_frm p)).
  { eapply map_ext_in. intros x IN. eapply SAME. now rewrite <- fv_is_free_in_frm. }
  rewrite chi_frm_eq, chi_frm_eq, EQ. reflexivity.
Qed.

Corollary chi_frm_last_same (s : subst L_arith) (s' : subst L_arith) (p : frm L_arith)
  (SAME : forall x : ivar, last_ivar_trm (s x) = last_ivar_trm (s' x))
  : chi_frm s p = chi_frm s' p.
Proof.
  eapply chi_frm_last_same_in. intros x FREE. eapply SAME.
Qed.

(** These factories follow the existing substitution operations exactly.
    The list result is encoded with the same list coding used by code_trm. *)
Fixpoint isPR_code_subst_trm (n : nat) (s : Vector.t nat n -> subst L_arith) (t : trm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) {struct t}
  : isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) t))
with isPR_code_subst_trms (n : nat) (s : Vector.t nat n -> subst L_arith) (m : nat) (ts : trms L_arith m) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) {struct ts}
  : isPR n (fun xs : Vector.t nat n => encode_list id (code_trms (subst_trms (s xs) ts))).
Proof.
  - destruct t as [x | f ts | c].
    + exact (PR x).
    + change (isPR n (fun xs : Vector.t nat n => lcode_cons (fun_tag f) (encode_list id (code_trms (subst_trms (s xs) ts))))).
      eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | eapply isPR_const | ]. eapply isPR_code_subst_trms. exact PR.
    + change (isPR n (fun _ : Vector.t nat n => node 1 [])). eapply isPR_const.
  - destruct ts as [ | m t ts].
    + change (isPR n (fun _ : Vector.t nat n => 0)). eapply isPR_const.
    + change (isPR n (fun xs : Vector.t nat n => lcode_cons (code_trm (subst_trm (s xs) t)) (encode_list id (code_trms (subst_trms (s xs) ts))))).
      eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | | ].
      * eapply isPR_code_subst_trm. exact PR.
      * eapply isPR_code_subst_trms. exact PR.
Defined.

Section SUBSTITUTION_PROGRAMS.

Context (n : nat) (s : Vector.t nat n -> subst L_arith) (s' : Vector.t nat n -> subst L_arith).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))).
Context (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s' xs x))).
(** Equality of the actual variable programs is sufficient. Equality of
    their externally specified functions alone is not used here. *)
Fixpoint isPR_code_subst_trm_program_ext_in (t : trm L_arith) (SAME : forall x : ivar, is_free_in_trm x t = true -> isPR_program (PR x) = isPR_program (PR' x)) {struct t}
  : isPR_program (isPR_code_subst_trm n s t PR) = isPR_program (isPR_code_subst_trm n s' t PR')
with isPR_code_subst_trms_program_ext_in (m : nat) (ts : trms L_arith m) (SAME : forall x : ivar, is_free_in_trms x ts = true -> isPR_program (PR x) = isPR_program (PR' x)) {struct ts}
  : isPR_program (isPR_code_subst_trms n s m ts PR) = isPR_program (isPR_code_subst_trms n s' m ts PR').
Proof.
  - destruct t as [x | f ts | c]; cbn [isPR_code_subst_trm].
    + eapply SAME with (x := x). rewrite is_free_in_trm_unfold, Nat.eqb_refl. reflexivity.
    + assert (EQ : isPR_program (isPR_code_subst_trms n s _ ts PR) = isPR_program (isPR_code_subst_trms n s' _ ts PR')).
      { eapply isPR_code_subst_trms_program_ext_in. intros x FREE. eapply SAME. now rewrite is_free_in_trm_unfold. }
      clear isPR_code_subst_trm_program_ext_in isPR_code_subst_trms_program_ext_in.
      destruct (isPR_code_subst_trms n s _ ts PR) as [p SPEC], (isPR_code_subst_trms n s' _ ts PR') as [p' SPEC']. simpl in EQ. subst p'.
      destruct (isPR_const n (fun_tag f)). reflexivity.
    + reflexivity.
  - destruct ts as [ | m t ts]; cbn [isPR_code_subst_trms]; [reflexivity | ].
    assert (EQ : isPR_program (isPR_code_subst_trm n s t PR) = isPR_program (isPR_code_subst_trm n s' t PR')).
    { eapply isPR_code_subst_trm_program_ext_in. intros x FREE. eapply SAME. rewrite is_free_in_trms_unfold, orb_true_iff. now left. }
    assert (EQ' : isPR_program (isPR_code_subst_trms n s m ts PR) = isPR_program (isPR_code_subst_trms n s' m ts PR')).
    { eapply isPR_code_subst_trms_program_ext_in. intros x FREE. eapply SAME. rewrite is_free_in_trms_unfold, orb_true_iff. now right. }
    clear isPR_code_subst_trm_program_ext_in isPR_code_subst_trms_program_ext_in.
    destruct (isPR_code_subst_trm n s t PR) as [p SPEC], (isPR_code_subst_trm n s' t PR') as [p' SPEC']. simpl in EQ. subst p'.
    destruct (isPR_code_subst_trms n s m ts PR) as [p' SPEC''], (isPR_code_subst_trms n s' m ts PR') as [p'' SPEC''']. simpl in EQ'. subst p''. reflexivity.
Qed.

Corollary isPR_code_subst_trm_program_ext (t : trm L_arith)
  (SAME : forall x : ivar, isPR_program (PR x) = isPR_program (PR' x))
  : isPR_program (isPR_code_subst_trm n s t PR) = isPR_program (isPR_code_subst_trm n s' t PR').
Proof.
  eapply isPR_code_subst_trm_program_ext_in. intros x FREE. eapply SAME.
Qed.

Corollary isPR_code_subst_trms_program_ext (m : nat) (ts : trms L_arith m)
  (SAME : forall x : ivar, isPR_program (PR x) = isPR_program (PR' x))
  : isPR_program (isPR_code_subst_trms n s m ts PR) = isPR_program (isPR_code_subst_trms n s' m ts PR').
Proof.
  eapply isPR_code_subst_trms_program_ext_in. intros x FREE. eapply SAME.
Qed.

End SUBSTITUTION_PROGRAMS.

Lemma isPR_bound_subst (n : nat) (s : Vector.t nat n -> subst L_arith) (x : ivar) (x' : ivar)
  (PR : forall x'' : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x'')))
  : forall x'' : ivar, isPR n (fun xs : Vector.t nat n => code_trm (cons_subst x (Var_trm x') (s xs) x'')).
Proof.
  intros x''. destruct (Nat.eq_dec x'' x) as [EQ | NE].
  - subst x''. eapply isPR_ext with (f := fun _ : Vector.t nat n => code_trm (Var_trm x')); [eapply isPR_const | ]. intros xs. rewrite cons_subst_same. reflexivity.
  - eapply isPR_ext; [exact (PR x'') | ]. intros xs. rewrite cons_subst_other by exact NE. reflexivity.
Defined.

Lemma bound_subst_last_same (n : nat) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (x : ivar) (x' : ivar)
  (SAME : forall xs : Vector.t nat n, forall x'' : ivar, last_ivar_trm (s xs x'') = last_ivar_trm (s' x''))
  : forall xs : Vector.t nat n, forall x'' : ivar, last_ivar_trm (cons_subst x (Var_trm x') (s xs) x'') = last_ivar_trm (cons_subst x (Var_trm x') s' x'').
Proof.
  intros xs x''. destruct (Nat.eq_dec x'' x) as [EQ | NE].
  - subst x''. repeat rewrite cons_subst_same. reflexivity.
  - repeat rewrite cons_subst_other by exact NE. eapply SAME.
Qed.

Corollary isPR_bound_sigma (n : nat) (sigma : Vector.t nat n -> nat) (x : ivar) (x' : ivar)
  (PR_sigma : isPR n sigma)
  : isPR n (fun xs : Vector.t nat n => lcode_cons (cpInv x (node 0 [x'])) (sigma xs)).
Proof.
  eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | eapply isPR_const | exact PR_sigma].
Defined.

Fixpoint isPR_code_subst_frm (n : nat) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) {struct p}
  : isPR n (fun xs : Vector.t nat n => code_frm (subst_frm (s xs) p)).
Proof.
  destruct p as [R ts | t t' | p | p p' | x p].
  - change (isPR n (fun xs : Vector.t nat n => lcode_cons 5 (encode_list id (code_trms (subst_trms (s xs) ts))))).
    eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | eapply isPR_const | ]. eapply isPR_code_subst_trms. exact PR.
  - change (isPR n (fun xs : Vector.t nat n => node 6 [code_trm (subst_trm (s xs) t); code_trm (subst_trm (s xs) t')])).
    eapply isPR2_compose with (f := fun c : nat => fun c' : nat => node 6 [c; c']); [eapply isPR2_node2 | | ].
    + eapply isPR_code_subst_trm. exact PR.
    + eapply isPR_code_subst_trm. exact PR.
  - change (isPR n (fun xs : Vector.t nat n => node 7 [code_frm (subst_frm (s xs) p)])).
    eapply isPR1_compose with (f := fun c : nat => node 7 [c]); [eapply isPR1_node1 | ]. eapply isPR_code_subst_frm; [exact PR | exact SAME].
  - change (isPR n (fun xs : Vector.t nat n => node 8 [code_frm (subst_frm (s xs) p); code_frm (subst_frm (s xs) p')])).
    eapply isPR2_compose with (f := fun c : nat => fun c' : nat => node 8 [c; c']); [eapply isPR2_node2 | | ].
    + eapply isPR_code_subst_frm; [exact PR | exact SAME].
    + eapply isPR_code_subst_frm; [exact PR | exact SAME].
  - set (y := chi_frm s' (All_frm x p)).
    assert (CHI : forall xs : Vector.t nat n, chi_frm (s xs) (All_frm x p) = y).
    { intros xs. unfold y. eapply chi_frm_last_same. eapply SAME. }
    eapply isPR_ext with (f := fun xs : Vector.t nat n => node 9 [y; code_frm (subst_frm (cons_subst x (Var_trm y) (s xs)) p)]).
    + eapply isPR2_compose with (f := fun c : nat => fun c' : nat => node 9 [c; c']); [eapply isPR2_node2 | eapply isPR_const | ].
      eapply isPR_code_subst_frm with (s' := cons_subst x (Var_trm y) s').
      * exact (isPR_bound_subst n s x y PR).
      * eapply bound_subst_last_same. exact SAME.
    + intros xs. rewrite subst_frm_All. simpl code_frm. rewrite CHI. reflexivity.
Defined.

Lemma isPR_code_subst_frm_program_ext (n : nat) (r : Vector.t nat n -> subst L_arith) (r' : Vector.t nat n -> subst L_arith) (s : subst L_arith) (s' : subst L_arith) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r' xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r xs x) = last_ivar_trm (s x)) (SAME' : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r' xs x) = last_ivar_trm (s' x))
  (PROGRAM : forall x : ivar, is_free_in_frm x p = true -> isPR_program (PR x) = isPR_program (PR' x))
  (LAST : forall x : ivar, is_free_in_frm x p = true -> last_ivar_trm (s x) = last_ivar_trm (s' x))
  : isPR_program (isPR_code_subst_frm n r s p PR SAME) = isPR_program (isPR_code_subst_frm n r' s' p PR' SAME').
Proof.
  revert r r' s s' PR PR' SAME SAME' PROGRAM LAST.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros r r' s s' PR PR' SAME SAME' PROGRAM LAST; cbn [isPR_code_subst_frm].
  - assert (EQ : isPR_program (isPR_code_subst_trms n r _ ts PR) = isPR_program (isPR_code_subst_trms n r' _ ts PR')).
    { eapply isPR_code_subst_trms_program_ext_in. intros x FREE. eapply PROGRAM. now rewrite is_free_in_frm_unfold. }
    destruct (isPR_code_subst_trms n r _ ts PR) as [q SPEC], (isPR_code_subst_trms n r' _ ts PR') as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_const n 5), isPR2_lcode_cons. reflexivity.
  - assert (EQ : isPR_program (isPR_code_subst_trm n r t PR) = isPR_program (isPR_code_subst_trm n r' t PR')).
    { eapply isPR_code_subst_trm_program_ext_in. intros x FREE. eapply PROGRAM. rewrite is_free_in_frm_unfold, orb_true_iff. now left. }
    assert (EQ' : isPR_program (isPR_code_subst_trm n r t' PR) = isPR_program (isPR_code_subst_trm n r' t' PR')).
    { eapply isPR_code_subst_trm_program_ext_in. intros x FREE. eapply PROGRAM. rewrite is_free_in_frm_unfold, orb_true_iff. now right. }
    destruct (isPR_code_subst_trm n r t PR) as [q SPEC], (isPR_code_subst_trm n r' t PR') as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_code_subst_trm n r t' PR) as [q' SPEC''], (isPR_code_subst_trm n r' t' PR') as [q'' SPEC''']. simpl in EQ'. subst q''.
    destruct (isPR2_node2 6). reflexivity.
  - assert (EQ : isPR_program (isPR_code_subst_frm n r s p PR SAME) = isPR_program (isPR_code_subst_frm n r' s' p PR' SAME')).
    { eapply IH.
      - intros x FREE. eapply PROGRAM. now rewrite is_free_in_frm_unfold.
      - intros x FREE. eapply LAST. now rewrite is_free_in_frm_unfold.
    }
    destruct (isPR_code_subst_frm n r s p PR SAME) as [q SPEC], (isPR_code_subst_frm n r' s' p PR' SAME') as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR1_node1 7). reflexivity.
  - assert (EQ : isPR_program (isPR_code_subst_frm n r s p PR SAME) = isPR_program (isPR_code_subst_frm n r' s' p PR' SAME')).
    { eapply IH.
      - intros x FREE. eapply PROGRAM. rewrite is_free_in_frm_unfold, orb_true_iff. now left.
      - intros x FREE. eapply LAST. rewrite is_free_in_frm_unfold, orb_true_iff. now left.
    }
    assert (EQ' : isPR_program (isPR_code_subst_frm n r s p' PR SAME) = isPR_program (isPR_code_subst_frm n r' s' p' PR' SAME')).
    { eapply IH'.
      - intros x FREE. eapply PROGRAM. rewrite is_free_in_frm_unfold, orb_true_iff. now right.
      - intros x FREE. eapply LAST. rewrite is_free_in_frm_unfold, orb_true_iff. now right.
    }
    destruct (isPR_code_subst_frm n r s p PR SAME) as [q SPEC], (isPR_code_subst_frm n r' s' p PR' SAME') as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_code_subst_frm n r s p' PR SAME) as [q' SPEC''], (isPR_code_subst_frm n r' s' p' PR' SAME') as [q'' SPEC''']. simpl in EQ'. subst q''.
    destruct (isPR2_node2 8). reflexivity.
  - assert (CHI : chi_frm s (All_frm x p) = chi_frm s' (All_frm x p)) by now eapply chi_frm_last_same_in.
    repeat rewrite isPR_program_ext. rewrite <- CHI.
    set (y := chi_frm s (All_frm x p)).
    set (PR'' := isPR_code_subst_frm n (fun xs : Vector.t nat n => cons_subst x (Var_trm y) (r xs)) (cons_subst x (Var_trm y) s) p (isPR_bound_subst n r x y PR) (bound_subst_last_same n r s x y SAME)).
    set (PR''' := isPR_code_subst_frm n (fun xs : Vector.t nat n => cons_subst x (Var_trm y) (r' xs)) (cons_subst x (Var_trm y) s') p (isPR_bound_subst n r' x y PR') (bound_subst_last_same n r' s' x y SAME')).
    assert (EQ : isPR_program PR'' = isPR_program PR''').
    { unfold PR'', PR'''. eapply IH.
      - intros x' FREE. unfold isPR_bound_subst. destruct (Nat.eq_dec x' x) as [EQ | NE].
        + subst x'. cbn [eq_rec_r eq_rec eq_rect eq_sym]. repeat rewrite isPR_program_ext. reflexivity.
        + repeat rewrite isPR_program_ext. eapply PROGRAM. rewrite is_free_in_frm_unfold, andb_true_iff, negb_true_iff, Nat.eqb_neq. now split.
      - intros x' FREE. destruct (Nat.eq_dec x' x) as [EQ | NE].
        + subst x'. repeat rewrite cons_subst_same. reflexivity.
        + repeat rewrite cons_subst_other by exact NE. eapply LAST. rewrite is_free_in_frm_unfold, andb_true_iff, negb_true_iff, Nat.eqb_neq. now split.
    }
    fold PR'' PR'''. destruct PR'' as [q SPEC], PR''' as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_const n y), (isPR2_node2 9). reflexivity.
Qed.

Lemma last_ivar_numeral (n : nat)
  : last_ivar_trm (numeral n) = 0.
Proof.
  assert (FV : fvs_trm (numeral n) = []).
  { induction n as [ | n IH]; [reflexivity | ]. change (fvs_trm (numeral n) ++ [] = []). rewrite app_nil_r. exact IH. }
  unfold last_ivar_trm. rewrite FV. reflexivity.
Qed.

Corollary isPR_encode_cons (n : nat) (f : Vector.t nat n -> nat) (fs : Vector.t nat n -> list nat)
  (PR : isPR n f)
  (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs)))
  : isPR n (fun xs : Vector.t nat n => encode_list id (f xs :: fs xs)).
Proof.
  eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | exact PR | exact PRS].
Defined.

Corollary isPR_encode_cons_program (n : nat) (f : Vector.t nat n -> nat) (fs : Vector.t nat n -> list nat) (PR : isPR n f) (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs)))
  : isPR_program (isPR_encode_cons n f fs PR PRS) = PR_compose n 2 (PRs_cons n 1 (isPR_program PR) (PRs_cons n 0 (isPR_program PRS) (PRs_nil n))) (isPR_program isPR2_lcode_cons).
Proof.
  unfold isPR_encode_cons, isPR2_compose. rewrite isPR_program_ext. destruct PR, PRS, isPR2_lcode_cons. reflexivity.
Qed.

Lemma isPR_encode_app (n : nat) (fs : Vector.t nat n -> list nat) (fs' : Vector.t nat n -> list nat)
  (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs)))
  (PRS' : isPR n (fun xs : Vector.t nat n => encode_list id (fs' xs)))
  : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs ++ fs' xs)).
Proof.
  eapply isPR_ext with (f := fun xs : Vector.t nat n => lcode_app (encode_list id (fs xs)) (encode_list id (fs' xs))).
  - eapply isPR2_compose with (f := lcode_app); [exact isPR2_lcode_app | exact PRS | exact PRS'].
  - intros xs. eapply lcode_app_encode.
Defined.

Lemma isPR_trace_entry (n : nat) (sigma : Vector.t nat n -> nat) (c : nat) (f : Vector.t nat n -> nat)
  (PR_sigma : isPR n sigma)
  (PR : isPR n f)
  : isPR n (fun xs : Vector.t nat n => trace_entry (sigma xs) c (f xs)).
Proof.
  unfold trace_entry. eapply isPR2_compose with (f := cpInv); [exact isPR2_cpInv | exact PR_sigma | ].
  eapply isPR2_compose with (f := cpInv); [exact isPR2_cpInv | eapply isPR_const | exact PR].
Defined.

(** The trace factories encode the existing substitution certificates.
    They do not introduce a second substitution or trace algorithm. *)
Fixpoint isPR_trm_trace (n : nat) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (t : trm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (PR_sigma : isPR n sigma) {struct t}
  : isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) t))
with isPR_trms_trace (n : nat) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (m : nat) (ts : trms L_arith m) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (PR_sigma : isPR n sigma) {struct ts}
  : isPR n (fun xs : Vector.t nat n => encode_list id (trms_trace (s xs) (sigma xs) ts)).
Proof.
  - destruct t as [x | f ts | c]; eapply isPR_encode_cons.
    + eapply isPR_trace_entry; [exact PR_sigma | exact (PR x)].
    + eapply isPR_const.
    + eapply isPR_trace_entry; [exact PR_sigma | ]. eapply isPR_code_subst_trm. exact PR.
    + eapply isPR_trms_trace; [exact PR | exact PR_sigma].
    + eapply isPR_trace_entry; [exact PR_sigma | ]. eapply isPR_code_subst_trm. exact PR.
    + eapply isPR_const.
  - destruct ts as [ | m t ts].
    + change (isPR n (fun _ : Vector.t nat n => 0)). eapply isPR_const.
    + eapply isPR_encode_app.
      * eapply isPR_trm_trace; [exact PR | exact PR_sigma].
      * eapply isPR_trms_trace; [exact PR | exact PR_sigma].
Defined.

Fixpoint isPR_frm_trace (n : nat) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) (PR_sigma : isPR n sigma) {struct p}
  : isPR n (fun xs : Vector.t nat n => encode_list id (frm_trace (s xs) (sigma xs) p)).
Proof.
  destruct p as [R ts | t t' | p | p p' | x p]; eapply isPR_encode_cons.
  - eapply isPR_trace_entry; [exact PR_sigma | ]. eapply isPR_code_subst_frm; [exact PR | exact SAME].
  - eapply isPR_trms_trace; [exact PR | exact PR_sigma].
  - eapply isPR_trace_entry; [exact PR_sigma | ]. eapply isPR_code_subst_frm; [exact PR | exact SAME].
  - eapply isPR_encode_app.
    + eapply isPR_trm_trace; [exact PR | exact PR_sigma].
    + eapply isPR_trm_trace; [exact PR | exact PR_sigma].
  - eapply isPR_trace_entry; [exact PR_sigma | ]. eapply isPR_code_subst_frm; [exact PR | exact SAME].
  - eapply isPR_frm_trace; [exact PR | exact SAME | exact PR_sigma].
  - eapply isPR_trace_entry; [exact PR_sigma | ]. eapply isPR_code_subst_frm; [exact PR | exact SAME].
  - eapply isPR_encode_app.
    + eapply isPR_frm_trace; [exact PR | exact SAME | exact PR_sigma].
    + eapply isPR_frm_trace; [exact PR | exact SAME | exact PR_sigma].
  - eapply isPR_trace_entry; [exact PR_sigma | ]. eapply isPR_code_subst_frm; [exact PR | exact SAME].
  - set (y := chi_frm s' (All_frm x p)).
    assert (CHI : forall xs : Vector.t nat n, chi_frm (s xs) (All_frm x p) = y).
    { intros xs. unfold y. eapply chi_frm_last_same. eapply SAME. }
    eapply isPR_ext with (f := fun xs : Vector.t nat n => encode_list id (frm_trace (cons_subst x (Var_trm y) (s xs)) (lcode_cons (cpInv x (node 0 [y])) (sigma xs)) p)).
    + eapply isPR_frm_trace with (s' := cons_subst x (Var_trm y) s').
      * exact (isPR_bound_subst n s x y PR).
      * eapply bound_subst_last_same. exact SAME.
      * exact (isPR_bound_sigma n sigma x y PR_sigma).
    + intros xs. rewrite CHI. reflexivity.
Defined.

Lemma isPR_code_numeral (n : nat) (f : Vector.t nat n -> nat)
  (PR : isPR n f)
  : isPR n (fun xs : Vector.t nat n => code_trm (numeral (f xs))).
Proof.
  eapply isPR_ext with (f := fun xs : Vector.t nat n => numeral_code (f xs)).
  - eapply isPR1_compose with (f := numeral_code); [exact isPR1_numeral_code | exact PR].
  - intros xs. eapply numeral_code_spec.
Defined.

Lemma isPR_one_subst_trm (n : nat) (x : ivar) (t : Vector.t nat n -> trm L_arith) (z : ivar)
  (PR : isPR n (fun xs : Vector.t nat n => code_trm (t xs)))
  : isPR n (fun xs : Vector.t nat n => code_trm (one_subst x (t xs) z)).
Proof.
  destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. eapply isPR_ext; [exact PR | ]. intros xs. rewrite one_subst_same. reflexivity.
  - eapply isPR_ext with (f := fun _ : Vector.t nat n => code_trm (Var_trm z)); [eapply isPR_const | ].
    intros xs. unfold one_subst. rewrite cons_subst_other by exact NE. reflexivity.
Defined.

Lemma isPR_one_sigma (n : nat) (x : ivar) (t : Vector.t nat n -> trm L_arith)
  (PR : isPR n (fun xs : Vector.t nat n => code_trm (t xs)))
  : isPR n (fun xs : Vector.t nat n => one_sigma x (t xs)).
Proof.
  unfold one_sigma. eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | | eapply isPR_const].
  eapply isPR2_compose with (f := cpInv); [exact isPR2_cpInv | eapply isPR_const | exact PR].
Defined.

Corollary isPR_numeral_one_subst (n : nat) (x : ivar) (f : Vector.t nat n -> nat)
  (PR : isPR n f)
  : forall x' : ivar, isPR n (fun xs : Vector.t nat n => code_trm (one_subst x (numeral (f xs)) x')).
Proof.
  intros x'. exact (isPR_one_subst_trm n x (fun xs : Vector.t nat n => numeral (f xs)) x' (isPR_code_numeral n f PR)).
Defined.

Lemma last_ivar_one_subst_numeral (x : ivar) (x' : ivar) (m : nat)
  : last_ivar_trm (one_subst x (numeral m) x') = last_ivar_trm (one_subst x Zero x').
Proof.
  unfold one_subst. destruct (Nat.eq_dec x' x) as [EQ | NE].
  - subst x'. repeat rewrite cons_subst_same. rewrite last_ivar_numeral. reflexivity.
  - repeat rewrite cons_subst_other by exact NE. reflexivity.
Qed.

Corollary isPR_numeral_one_sigma (n : nat) (x : ivar) (f : Vector.t nat n -> nat)
  (PR : isPR n f)
  : isPR n (fun xs : Vector.t nat n => one_sigma x (numeral (f xs))).
Proof.
  exact (isPR_one_sigma n x (fun xs : Vector.t nat n => numeral (f xs)) (isPR_code_numeral n f PR)).
Defined.

Lemma isPR_numeral_subst_code (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat)
  (PR : isPR n f)
  : isPR n (fun xs : Vector.t nat n => code_frm (subst_frm (one_subst x (numeral (f xs))) p)).
Proof.
  eapply isPR_code_subst_frm with (s' := one_subst x Zero).
  - exact (isPR_numeral_one_subst n x f PR).
  - intros xs x'. eapply last_ivar_one_subst_numeral.
Defined.

Lemma isPR_numeral_FA1_trace (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat)
  (PR : isPR n f)
  : isPR n (fun xs : Vector.t nat n => encode_list id (frm_trace (one_subst x (numeral (f xs))) (one_sigma x (numeral (f xs))) p)).
Proof.
  eapply isPR_frm_trace with (s' := one_subst x Zero).
  - exact (isPR_numeral_one_subst n x f PR).
  - intros xs x'. eapply last_ivar_one_subst_numeral.
  - exact (isPR_numeral_one_sigma n x f PR).
Defined.

(** ** Quotation checking *)

#[local] Opaque program_at.

Section SUBSTITUTION_CODES.

Context (n : nat).
Context (s : Vector.t nat n -> subst L_arith).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))).

Lemma PA_code_subst_succ_intro (ps : list (frm L_arith)) (ins : list (trm L_arith)) (t : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins c)
  (NODE : PA_context ps ⊢ program_at (node1_program 2) [c] c')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s (Succ t) PR))) ins c'.
Proof.
  eapply PA_node1_case with (NODE := NODE). intros cs.
  cbn [isPR_code_subst_trm isPR_code_subst_trms].
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral 2) (t' := cs); [exact LEN | | | eapply proves_insert_hyp].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c) (t' := Zero); [exact LEN | | | ].
    + do 2 eapply proves_insert. exact CODE.
    + eapply PA_program_const_value with (c := 0). exact LEN.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_code_subst_plus_intro (ps : list (frm L_arith)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins c)
  (CODE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t' PR))) ins c')
  (NODE : PA_context ps ⊢ program_at (node2_program 3) [c; c'] c'')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s (Plus t t') PR))) ins c''.
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs.
  cbn [isPR_code_subst_trm isPR_code_subst_trms].
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral 3) (t' := cs); [exact LEN | | | eapply proves_insert_hyp].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c) (t' := d); [exact LEN | | | ].
    + do 3 eapply proves_insert. exact CODE.
    + eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c') (t' := Zero); [exact LEN | | | ].
      * do 3 eapply proves_insert. exact CODE'.
      * eapply PA_program_const_value with (c := 0). exact LEN.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_code_subst_mult_intro (ps : list (frm L_arith)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins c)
  (CODE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t' PR))) ins c')
  (NODE : PA_context ps ⊢ program_at (node2_program 4) [c; c'] c'')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s (Mult t t') PR))) ins c''.
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs.
  cbn [isPR_code_subst_trm isPR_code_subst_trms].
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral 4) (t' := cs); [exact LEN | | | eapply proves_insert_hyp].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c) (t' := d); [exact LEN | | | ].
    + do 3 eapply proves_insert. exact CODE.
    + eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c') (t' := Zero); [exact LEN | | | ].
      * do 3 eapply proves_insert. exact CODE'.
      * eapply PA_program_const_value with (c := 0). exact LEN.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Context (VALID : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c -> PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero)).

Fixpoint PA_code_subst_trm_valid (t : trm L_arith) {struct t}
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins c -> PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero)
with PA_code_subst_trms_valid (m : nat) (ts : trms L_arith m) {struct ts}
  : trms_all (fun t : trm L_arith => forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins c -> PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero)) ts.
Proof.
  - destruct t as [x | f ts | a]; intros ps ins c LEN CODE.
    + eapply VALID with (x := x); [exact LEN | exact CODE].
    + pose proof (PA_code_subst_trms_valid _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t EQ]. subst ts. simpl trms_all in IHts. destruct IHts as [IH _].
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t PR)) (ins := ins); [exact LEN | ]. intros c'.
        eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [c']); [reflexivity | ]. intros c''.
        eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_code_subst_trm n s (Succ t) PR))) (ins := ins) (c' := c''); [exact LEN | | | ].
        { do 2 eapply proves_insert. exact CODE. }
        { eapply PA_code_subst_succ_intro with (c := c'); [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp. }
        { eapply PA_trm_value_succ with (c := c'); [eapply proves_insert_hyp | ]. eapply IH; [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t PR)) (ins := ins); [exact LEN | ]. intros c'.
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t' PR)) (ins := ins); [exact LEN | ]. intros c''.
        eapply PA_program_total_case with (p := isPR_program (isPR2_node2 3)) (ins := [c'; c'']); [reflexivity | ]. intros c'''.
        eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_code_subst_trm n s (Plus t t') PR))) (ins := ins) (c' := c'''); [exact LEN | | | ].
        { do 3 eapply proves_insert. exact CODE. }
        { eapply PA_code_subst_plus_intro with (c := c') (c' := c''); [exact LEN | | | eapply proves_insert_hyp].
          - do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply proves_insert. eapply proves_insert_hyp.
        }
        { eapply PA_trm_value_binary with (tag := 3) (c' := c') (c'' := c''); [now left | eapply proves_insert_hyp | | ].
          - eapply IH; [exact LEN | ]. do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply IH'; [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp.
        }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t PR)) (ins := ins); [exact LEN | ]. intros c'.
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t' PR)) (ins := ins); [exact LEN | ]. intros c''.
        eapply PA_program_total_case with (p := isPR_program (isPR2_node2 4)) (ins := [c'; c'']); [reflexivity | ]. intros c'''.
        eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_code_subst_trm n s (Mult t t') PR))) (ins := ins) (c' := c'''); [exact LEN | | | ].
        { do 3 eapply proves_insert. exact CODE. }
        { eapply PA_code_subst_mult_intro with (c := c') (c' := c''); [exact LEN | | | eapply proves_insert_hyp].
          - do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply proves_insert. eapply proves_insert_hyp.
        }
        { eapply PA_trm_value_binary with (tag := 4) (c' := c') (c'' := c''); [now right | eapply proves_insert_hyp | | ].
          - eapply IH; [exact LEN | ]. do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply IH'; [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp.
        }
    + destruct a. eapply PA_program_result_check with (p := const_program n (node 1 [])) (ins := ins) (c' := numeral (node 1 [])); [exact LEN | exact CODE | | eapply PA_trm_value_zero].
      eapply PA_program_const_value. exact LEN.
  - destruct ts as [ | m t ts]; simpl trms_all.
    + exact I.
    + split; [eapply PA_code_subst_trm_valid | eapply PA_code_subst_trms_valid].
Qed.

End SUBSTITUTION_CODES.

Lemma PA_code_subst_lt_intro (ps : list (frm L_arith)) (n : nat) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins c)
  (CODE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t' PR))) ins c')
  (NODE : PA_context ps ⊢ program_at (node2_program 5) [c; c'] c'')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n s s' (Lt t t') PR SAME))) ins c''.
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs.
  cbn [isPR_code_subst_frm isPR_code_subst_trms].
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral 5) (t' := cs); [exact LEN | | | eapply proves_insert_hyp].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c) (t' := d); [exact LEN | | | ].
    + do 3 eapply proves_insert. exact CODE.
    + eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c') (t' := Zero); [exact LEN | | | ].
      * do 3 eapply proves_insert. exact CODE'.
      * eapply PA_program_const_value with (c := 0). exact LEN.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_code_subst_frm_valid (n : nat) (p : frm L_arith) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x))
  (VALID : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c -> PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero))
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n s s' p PR SAME))) ins c -> PA_context ps ⊢ program_at frm_value_program [c] (Succ Zero).
Proof.
  revert s s' PR SAME VALID. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros s s' PR SAME VALID ps ins c LEN CODE.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts.
    eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t PR)) (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t' PR)) (ins := ins); [exact LEN | ]. intros c''.
    eapply PA_program_total_case with (p := isPR_program (isPR2_node2 5)) (ins := [c'; c'']); [reflexivity | ]. intros c'''.
    eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_code_subst_frm n s s' (Lt t t') PR SAME))) (ins := ins) (c' := c'''); [exact LEN | | | ].
    + do 3 eapply proves_insert. exact CODE.
    + eapply PA_code_subst_lt_intro with (c := c') (c' := c''); [exact LEN | | | eapply proves_insert_hyp].
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_frm_value_atomic with (tag := 5) (c' := c') (c'' := c''); [now left | eapply proves_insert_hyp | | ].
      * eapply PA_trm_check_intro. eapply PA_code_subst_trm_valid with (VALID := VALID); [exact LEN | ]. do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_trm_check_intro. eapply PA_code_subst_trm_valid with (VALID := VALID); [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp.
  - cbn [isPR_code_subst_frm] in CODE.
    eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' c'' CODE' CODE'' NODE.
    eapply PA_frm_value_atomic with (tag := 6) (c' := c') (c'' := c''); [now right | exact NODE | | ].
    + eapply PA_trm_check_intro. eapply PA_code_subst_trm_valid with (VALID := VALID); [exact LEN | exact CODE'].
    + eapply PA_trm_check_intro. eapply PA_code_subst_trm_valid with (VALID := VALID); [exact LEN | exact CODE''].
  - cbn [isPR_code_subst_frm] in CODE.
    eapply PA_program_compose1_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' CODE' NODE.
    eapply PA_frm_value_neg with (c' := c'); [exact NODE | ]. eapply IH; [exact VALID | exact LEN | exact CODE'].
  - cbn [isPR_code_subst_frm] in CODE.
    eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' c'' CODE' CODE'' NODE.
    eapply PA_frm_value_imp with (c' := c') (c'' := c''); [exact NODE | | ].
    + eapply IH; [exact VALID | exact LEN | exact CODE'].
    + eapply IH'; [exact VALID | exact LEN | exact CODE''].
  - cbn [isPR_code_subst_frm] in CODE. rewrite isPR_program_ext in CODE.
    eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS y c' BINDER CODE' NODE.
    eapply PA_frm_value_all with (x := y) (c' := c'); [exact NODE | ].
    eapply IH; [ | exact LEN | exact CODE'].
    intros ps'' ins' z c'' LEN' VALUE. cbv beta in VALUE. unfold isPR_bound_subst in VALUE. destruct (Nat.eq_dec z x) as [EQ | NE].
    + subst z. cbn [eq_rec_r eq_rec eq_rect eq_sym] in VALUE. rewrite isPR_program_ext in VALUE.
      eapply PA_program_result_check with (p := const_program n (code_trm (Var_trm (chi_frm s' (All_frm x p))))) (ins := ins') (c' := numeral (code_trm (Var_trm (chi_frm s' (All_frm x p))))); [exact LEN' | exact VALUE | | ].
      * eapply PA_program_const_value. exact LEN'.
      * eapply PA_program_numeral with (p := trm_value_program) (xs := VCons 0 (code_trm (Var_trm (chi_frm s' (All_frm x p)))) VNil) (m := 1).
        unfold trm_value_program. eapply fromPrimRec_good.
        replace 1 with (trm_code_val (code_trm (Var_trm (chi_frm s' (All_frm x p))))).
        { eapply isPR_program_spec. }
        { change (trm_code_val (node 0 [chi_frm s' (All_frm x p)]) = 1). rewrite trm_code_val_eq by eapply node_pos. rewrite tag_of_node, arity_of_node. reflexivity. }
    + rewrite isPR_program_ext in VALUE. eapply VALID; [exact LEN' | exact VALUE].
Qed.
