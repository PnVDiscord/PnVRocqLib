Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoSchema.

Import FolNotations.
Import FolHilbert.
Import PASolver.

#[local] Existing Instance arith_function_symbols_hasEqDec.
#[local] Existing Instance arith_relation_symbols_hasEqDec.
#[local] Existing Instance arith_constant_symbols_hasEqDec.

Module PeanoSolverPerformance.

(** Open terms exercise recursive arithmetic without reducing the whole goal
    to a closed numerical proposition. Timings include proof construction. *)
Example open_addition_four
  : FolTheory.ofTheory PA ⊢ Eqn_frm (Plus (Var_trm 0) (numeral 4)) (Succ (Succ (Succ (Succ (Var_trm 0))))).
Proof.
  pa_simpl.
Qed.

Example open_addition_eight
  : FolTheory.ofTheory PA ⊢ Eqn_frm (Plus (Var_trm 0) (numeral 8)) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Var_trm 0))))))))).
Proof.
  pa_simpl.
Qed.

Example closed_multiplication
  : FolTheory.ofTheory PA ⊢ Eqn_frm (Mult (Plus (numeral 2) (numeral 3)) (numeral 2)) (numeral 10).
Proof.
  pa_simpl.
Qed.

End PeanoSolverPerformance.
