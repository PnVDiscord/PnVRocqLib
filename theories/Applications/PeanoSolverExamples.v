Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.System.FolFramework.
Require Import PnV.Godel.PeanoSchema.

Import ListNotations.
Import FolNotations.
Import FolHilbert.
Import PASolver.

#[local] Existing Instance arith_function_symbols_hasEqDec.
#[local] Existing Instance arith_relation_symbols_hasEqDec.
#[local] Existing Instance arith_constant_symbols_hasEqDec.

Module PeanoSolverExamples.

(** The goal determines the ordinary axiom and its instantiating terms. *)
Example addition_zero
  : FolTheory.ofTheory PA ⊢ All_frm 0 (Eqn_frm (Plus (Var_trm 0) Zero) (Var_trm 0)).
Proof.
  pa_solve.
Qed.

Example successor_nonzero
  : FolTheory.ofTheory PA ⊢ Neg_frm (Eqn_frm (Succ (Plus (Var_trm 0) (Var_trm 1))) Zero).
Proof.
  pa_axiom.
Qed.

Example compound_addition_successor
  : FolTheory.ofTheory PA ⊢ Eqn_frm (Plus (Mult (Var_trm 0) (Var_trm 1)) (Succ (Plus (Var_trm 0) Zero))) (Succ (Plus (Mult (Var_trm 0) (Var_trm 1)) (Plus (Var_trm 0) Zero))).
Proof.
  pa_axiom.
Qed.

(** Congruence and the arithmetic axioms produce a Hilbert derivation. *)
Example closed_calculation
  : FolTheory.ofTheory PA ⊢ Eqn_frm (Mult (Plus (numeral 2) (numeral 3)) (numeral 2)) (numeral 10).
Proof.
  pa_solve.
Qed.

(** No predicate, parameter list, or induction variable is supplied. *)
Example zero_addition
  : FolTheory.ofTheory PA ⊢ All_frm 0 (Eqn_frm (Plus Zero (Var_trm 0)) (Var_trm 0)).
Proof.
  pa_solve.
Qed.

Example zero_multiplication
  : FolTheory.ofTheory PA ⊢ All_frm 0 (Eqn_frm (Mult Zero (Var_trm 0)) Zero).
Proof.
  pa_solve.
Qed.

Example successor_addition
  : FolTheory.ofTheory PA ⊢ All_frm 0 (All_frm 1 (Eqn_frm (Plus (Succ (Var_trm 0)) (Var_trm 1)) (Succ (Plus (Var_trm 0) (Var_trm 1))))).
Proof.
  pa_solve.
Qed.

Example addition_associative
  : FolTheory.ofTheory PA ⊢ All_frm 0 (All_frm 1 (All_frm 2 (Eqn_frm (Plus (Plus (Var_trm 0) (Var_trm 1)) (Var_trm 2)) (Plus (Var_trm 0) (Plus (Var_trm 1) (Var_trm 2)))))).
Proof.
  pa_solve.
Qed.

Example induction_with_parameter
  : FolTheory.ofTheory PA ⊢ Ind_frm 7 (Eqn_frm (Plus (Var_trm 7) (Var_trm 0)) (Var_trm 0)).
Proof.
  pa_axiom.
Qed.

(** An explicit induction choice leaves the same base and step proof goals. *)
Example zero_addition_chosen_variable
  : FolTheory.ofTheory PA ⊢ All_frm 7 (Eqn_frm (Plus Zero (Var_trm 7)) (Var_trm 7)).
Proof.
  pa_induction; pa_simpl.
Qed.

(** For an open goal, the explicit argument selects the induction variable. *)
Example zero_addition_manual_variable
  : FolTheory.ofTheory PA ⊢ Eqn_frm (Plus Zero (Var_trm 7)) (Var_trm 7).
Proof.
  pa_induction 7.
  - pa_simpl.
  - pa_simpl.
Qed.

(** Variable 0 remains a parameter while induction proceeds on variable 7. *)
Example successor_addition_manual_variable
  : FolTheory.ofTheory PA ⊢ Eqn_frm (Plus (Succ (Var_trm 0)) (Var_trm 7)) (Succ (Plus (Var_trm 0) (Var_trm 7))).
Proof.
  pa_induction 7.
  - pa_simpl.
  - pa_simpl.
Qed.

(** Previously proved equations are reusable hints; HOPU infers each instance. *)
Example addition_commutative
  : FolTheory.ofTheory PA ⊢ All_frm 0 (All_frm 1 (Eqn_frm (Plus (Var_trm 0) (Var_trm 1)) (Plus (Var_trm 1) (Var_trm 0)))).
Proof.
  pose proof zero_addition as ZERO.
  pose proof successor_addition as SUCCESSOR.
  pa_solve.
Qed.

(** Even an expanding rule can be used only once along its replacement path. *)
Example expanding_hint_terminates (H : FolTheory.ofTheory PA ⊢ All_frm 0 (Eqn_frm (Var_trm 0) (Succ (Var_trm 0))))
  : FolTheory.ofTheory PA ⊢ Eqn_frm Zero Zero.
Proof.
  pa_simpl.
Qed.

(** Cleanup of rebuilt arithmetic terms never restarts arbitrary rewrites. *)
Example expanding_hypothesis_child
  : E.insert (Eqn_frm (Var_trm 0) (Succ (Var_trm 0))) (FolTheory.ofTheory PA) ⊢ Eqn_frm (Plus (Var_trm 1) (Var_trm 0)) (Plus (Var_trm 1) (Var_trm 0)).
Proof.
  timeout 10 pa_simpl.
Qed.

Example expanding_hypothesis_multiplication
  : E.insert (Eqn_frm (Var_trm 0) (Succ (Var_trm 0))) (FolTheory.ofTheory PA) ⊢ Eqn_frm (Mult (Var_trm 1) (Var_trm 0)) (Mult (Var_trm 1) (Var_trm 0)).
Proof.
  timeout 10 pa_simpl.
Qed.

Example expanding_hint_child (H : FolTheory.ofTheory PA ⊢ All_frm 0 (Eqn_frm (Plus Zero (Var_trm 0)) (Succ (Plus Zero (Succ (Var_trm 0))))))
  : FolTheory.ofTheory PA ⊢ Eqn_frm (Plus (Plus Zero (Var_trm 0)) (Var_trm 1)) (Plus (Plus Zero (Var_trm 0)) (Var_trm 1)).
Proof.
  timeout 10 pa_simpl.
Qed.

Example child_exposes_arithmetic_redex
  : E.insert (Eqn_frm (Var_trm 0) (Succ Zero)) (FolTheory.ofTheory PA) ⊢ Eqn_frm (Plus (numeral 2) (Var_trm 0)) (numeral 3).
Proof.
  timeout 10 pa_simpl.
Qed.

End PeanoSolverExamples.
