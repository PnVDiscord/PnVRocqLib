Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.LinearArithmetic.
Require Import PnV.Logic.IntegerFol.
Require Import PnV.System.FolProofMode.
Require Import PnV.System.FolLiaProofMode.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoLinearArithmetic.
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

Module LinearArithmeticExamples.

Import LinearArithmetic.
Import ListNotations.

#[local] Open Scope Z_scope.

Definition order : formula :=
  Imp (Atom LessEqual (Var 0%nat) (Var 1%nat)) (Imp (Atom Less (Var 1%nat) (Var 2%nat)) (Atom LessEqual (Add (Var 0%nat) (Lit 1)) (Var 2%nat))).

Definition parity : formula :=
  Imp (Atom Equal (Mul (Lit 2) (Var 0%nat)) (Lit 1)) Bottom.

Definition nonnegative : formula :=
  Atom LessEqual (Lit 0) (Var 0%nat).

Definition antisymmetry : formula :=
  Imp (Atom LessEqual (Var 0%nat) (Var 1%nat)) (Imp (Atom LessEqual (Var 1%nat) (Var 0%nat)) (Atom Equal (Var 0%nat) (Var 1%nat))).

Definition residue : formula :=
  Imp (Atom Equal (Add (Mul (Lit 2) (Var 0%nat)) (Mul (Lit 3) (Var 1%nat))) (Lit 1)) Bottom.

Example order_manual
  : check false order [[Lin 0 1 1 1; Lin 3 1 2 1; Close 4]] = true.
Proof.
  reflexivity.
Qed.

Example parity_manual
  : check false parity [[Round 0 2; Round 1 2; Lin 2 1 3 1; Close 4]] = true.
Proof.
  reflexivity.
Qed.

Example parity_manual_natural
  : check true parity [[Round 0 2; Round 1 2; Lin 3 1 4 1; Close 5]] = true.
Proof.
  reflexivity.
Qed.

Example two_branches
  : check false antisymmetry [[Lin 2 1 1 1; Close 3]; [Lin 0 1 2 1; Close 3]] = true.
Proof.
  reflexivity.
Qed.

Example missing_branch
  : check false antisymmetry [[Lin 2 1 1 1; Close 3]] = false.
Proof.
  reflexivity.
Qed.

Example wrong_branch
  : check false antisymmetry [[Lin 2 1 1 1; Close 3]; [Lin 2 1 1 1; Close 3]] = false.
Proof.
  reflexivity.
Qed.

Example open_bottom
  : check false Bottom [] = false /\ check false Bottom [[]] = false /\ check false (Imp Bottom Bottom) [] = true.
Proof.
  splits; reflexivity.
Qed.

Example reject_bad_divisor
  : check false parity [[Round 0 3; Round 1 3; Lin 2 1 3 1; Close 4]] = false.
Proof.
  reflexivity.
Qed.

Example reject_forward_reference
  : check false parity [[Round 2 2; Round 1 2; Lin 2 1 3 1; Close 4]] = false.
Proof.
  reflexivity.
Qed.

Example reject_trailing_command
  : check false parity [[Round 0 2; Round 1 2; Lin 2 1 3 1; Close 4; Close 4]] = false.
Proof.
  reflexivity.
Qed.

Example reject_bad_width
  : lin 1 1 (mkRow [1] 0) (mkRow [-1; 0] (-1)) = None /\ check_leaf 1 [mkRow [] (-1)] [Close 0] = false.
Proof.
  split; reflexivity.
Qed.

Example natural_bound_only
  : check true nonnegative [[Lin 0 1 1 1; Close 2]] = true /\ check false nonnegative [[Lin 0 1 1 1; Close 2]] = false.
Proof.
  split; reflexivity.
Qed.

Example integer_counterexample
  : counterexample false nonnegative = Some [-1] /\ refutes true nonnegative [-1] = false.
Proof.
  split; reflexivity.
Qed.

Example shared_assignment
  : refutes false (Imp (Atom Equal (Var 3%nat) (Lit 0)) (Atom Equal (Var 9%nat) (Lit 0))) [0; 1] = true.
Proof.
  reflexivity.
Qed.

Example fast_search_inconclusive
  : search true residue = None /\ counterexample true residue = None /\ refutes false residue [-1; 1] = true.
Proof.
  splits; reflexivity.
Qed.

End LinearArithmeticExamples.

Module ResidueExamples.

Import LinearArithmetic.
Import LinearArithmetic.Residue.
Import LinearArithmeticExamples.
Import ListNotations.

#[local] Open Scope Z_scope.

Definition even_child : tree :=
  Trace [Close 1].

Definition odd_child : tree :=
  Trace [Round 2 3; Round 0 2; Lin 3 1 4 1; Close 5].

Example complete_natural_search
  : search_full true residue = Some (inr [Residues [even_child; odd_child]]).
Proof.
  reflexivity.
Qed.

Example residue_certificate
  : check_full true residue [Residues [even_child; odd_child]] = true.
Proof.
  reflexivity.
Qed.

Example reject_missing_child
  : check_full true residue [Residues [even_child]] = false.
Proof.
  reflexivity.
Qed.

Example reject_extra_child
  : check_full true residue [Residues [even_child; odd_child; odd_child]] = false.
Proof.
  reflexivity.
Qed.

Example reject_swapped_children
  : check_full true residue [Residues [odd_child; even_child]] = false.
Proof.
  reflexivity.
Qed.

Example complete_integer_search
  : search_full false residue = Some (inl [-1; 1]) /\ refutes false residue [-1; 1] = true.
Proof.
  split; reflexivity.
Qed.

Example reject_natural_certificate_over_integers
  : check_full false residue [Residues [even_child; odd_child]] = false.
Proof.
  reflexivity.
Qed.

Definition matrix (b : Z) : list row :=
  [mkRow [6; 3; 2; 0] b; mkRow [-6; -3; -2; 0] (-b); mkRow [0; 0; 0; 1] 0; mkRow [0; 0; 0; -1] 0].

Definition fixed_tail : list row :=
  matrix 0 ++ [mkRow [0; 1; 0; 0] 1; mkRow [0; -1; 0; 0] (-1); mkRow [0; 0; 1; 0] 0; mkRow [0; 0; -1; 0] 0].

Definition natural_rows : list row :=
  matrix 1 ++ lower_bounds 4.

Definition natural_model : list row :=
  [mkRow [2; -3] 1; mkRow [-2; 3] (-1)] ++ lower_bounds 2.

Definition even_sum : list row :=
  [mkRow [2; 1] 0; mkRow [-2; -1] 0; mkRow [0; 1] 1; mkRow [0; -1] (-1)].

Definition matrix_formula (b : Z) : formula :=
  Imp (Atom Equal (Add (Mul (Lit 6) (Var 0%nat)) (Add (Mul (Lit 3) (Var 1%nat)) (Mul (Lit 2) (Var 2%nat)))) (Lit b)) (Imp (Atom Equal (Var 3%nat) (Lit 0)) Bottom).

Definition natural_formula : formula :=
  Imp (Atom Equal (Sub (Mul (Lit 2) (Var 0%nat)) (Mul (Lit 3) (Var 1%nat))) (Lit 1)) Bottom.

Definition model_checked (n : nat) (rs : list row) (natural : bool) : bool :=
  match search_tree_columns n rs with
  | inl vs => Nat.eqb (List.length vs) n && forallb (fun r => Z.leb (dot r.(coeff) vs) r.(bound)) rs && (negb natural || forallb (Z.leb 0) vs)
  | inr _ => false
  end.

Definition certificate_checked (n : nat) (rs : list row) : bool :=
  match search_tree_columns n rs with
  | inl _ => false
  | inr c => check_tree_columns n rs c
  end.

Example matrix_profile
  : modulus (normalized (matrix 0)) = 6 /\ column_moduli 3 (normalized (matrix 0)) = [2; 3; 1] /\ List.length (residues 6 3) = 216%nat /\ residues_by [2; 3; 1] = [[0; 0; 0]; [0; 1; 0]; [0; 2; 0]; [1; 0; 0]; [1; 1; 0]; [1; 2; 0]].
Proof.
  vm_compute. splits; reflexivity.
Qed.

Example matrix_models
  : model_checked 4 (matrix 0) false = true /\ model_checked 4 (matrix 1) false = true /\ model_checked 2 natural_model true = true.
Proof.
  vm_compute. splits; reflexivity.
Qed.

Example matrix_requires_residues
  : leaf_search 4 fixed_tail = None /\ certificate_checked 4 fixed_tail = true /\ leaf_search 4 natural_rows = None /\ certificate_checked 4 natural_rows = true.
Proof.
  vm_compute. splits; reflexivity.
Qed.

Example column_certificates
  : exists cs, search_full_columns true (matrix_formula 1) = Some (inr cs) /\ check_full_columns true (matrix_formula 1) cs = true /\ check_full true (matrix_formula 1) cs = false.
Proof.
  exists [Residues (repeat (Trace [Close 5]) 5 ++ [Trace [Round 2 2; Lin 6 1 7 1; Round 3 3; Lin 8 1 9 1; Close 10]])].
  vm_compute. splits; reflexivity.
Qed.

Definition initial_child : tree :=
  Trace [Round 2 2; Round 3 2; Lin 7 1 8 1; Close 9].

Definition other_child : tree :=
  Trace [Close 6].

Example positional_check
  : check_tree_columns 4 fixed_tail (Residues (initial_child :: repeat other_child 5)) = true /\ check_tree_columns 4 fixed_tail (Residues (initial_child :: repeat other_child 4)) = false /\ check_tree_columns 4 fixed_tail (Residues (initial_child :: repeat other_child 6)) = false /\ check_tree_columns 4 fixed_tail (Residues (other_child :: initial_child :: repeat other_child 4)) = false /\ check_tree_columns 4 fixed_tail (Residues (Trace [] :: repeat other_child 5)) = false.
Proof.
  vm_compute. splits; reflexivity.
Qed.

Example zero_head_and_shape
  : let rs := [mkRow [0; 1] 2; mkRow [0; -1] (-2)] in column_moduli 1 rs = [1] /\ model_checked 2 rs false = true /\ column_moduli 2 [] = [1; 1] /\ model_checked 3 [] false = true /\ search_tree_columns 0 [] = inl [] /\ check_tree_columns 0 [] (Residues []) = false /\ residues_by [] = [[]].
Proof.
  vm_compute. splits; reflexivity.
Qed.

Example constant_contradiction
  : search_tree_columns 0 [mkRow [] (-1)] = inr (Trace [Close 0]) /\ certificate_checked 0 [mkRow [] (-1)] = true.
Proof.
  split; reflexivity.
Qed.

Example normalization_and_floor
  : let rs := normalized [mkRow [12; 6; 4] 2; mkRow [-12; -6; -4] (-2)] in rs = [mkRow [6; 3; 2] 1; mkRow [-6; -3; -2] (-1)] /\ column_moduli 2 rs = [2; 3] /\ reduce_by [2] [0] (mkRow [2; 1] (-1)) = mkRow [1; 1] (-1) /\ reduce_by [2] [1] (mkRow [2; 1] 0) = mkRow [1; 1] (-1).
Proof.
  vm_compute. splits; reflexivity.
Qed.

Example unit_and_coprime_periods
  : column_moduli 2 [mkRow [1; 5; -1] 0; mkRow [4; -8; 12] 1] = [1; 1] /\ column_moduli 3 [mkRow [30; 15; 10; 6] 0] = [2; 3; 5] /\ Z.of_nat (List.length (residues_by (uniform_policy 3 [mkRow [30; 15; 10; 6] 0]))) = 27000 /\ List.length (residues_by (column_moduli 3 [mkRow [30; 15; 10; 6] 0])) = 30%nat.
Proof.
  vm_compute. splits; reflexivity.
Qed.

Example negative_quotients
  : inflate_by [2; 3; 1] [1; 2; 0] [-4; -3; -7] = [-7; -7; -7] /\ recover_by [2; 3; 1] [1; 2; 0] (matrix 1) [0; 0; 0] = [-1; 1; 2; 0].
Proof.
  split; reflexivity.
Qed.

Example invalid_period
  : column_moduli 1 even_sum = [2] /\ certificate_checked 2 even_sum = true /\ ~ valid_moduli 1 even_sum [1].
Proof.
  splits; [now vm_compute | now vm_compute | ].
  intros [_ _ DIV]. assert (IN : In (mkRow [2; 1] 0) even_sum) by now left.
  obtain BAD with IN by DIV. change (Forall2 (fun d => fun b => (2 | b * d)) [1] [1]) in BAD.
  inv BAD. assert (FALSE : (2 | 1 * 1)) by assumption. rewrite <- Z.mod_divide in FALSE by lia. discriminate.
Qed.

Example invalid_width
  : ~ valid_moduli 3 (matrix 0) [2; 3].
Proof.
  intros [LENGTH _ _]. discriminate.
Qed.

Example natural_counterexample
  : exists vs, search_full_columns true natural_formula = Some (inl vs) /\ Forall (Z.le 0) vs /\ ~ interpret (assignment (columns natural_formula) vs) natural_formula.
Proof.
  assert (FOUND : search_full_columns true natural_formula = Some (inl [2; 1])) by now vm_compute.
  exists [2; 1]. split; [exact FOUND | ].
  obtain REPLAY with FOUND by search_full_columns_refutes. rewrite refutes_spec in REPLAY. tauto.
Qed.

Example negative_counterexample
  : exists vs, search_full_columns false (matrix_formula 1) = Some (inl vs) /\ In (-1) vs /\ refutes false (matrix_formula 1) vs = true.
Proof.
  assert (FOUND : search_full_columns false (matrix_formula 1) = Some (inl [-1; 1; 2; 0])) by now vm_compute.
  exists [-1; 1; 2; 0]. splits; [exact FOUND | now left | now apply search_full_columns_refutes].
Qed.

Example scalar_induction_client (n : nat) (rs : list row) (c : tree)
  (WIDTH : width n rs)
  (CHECK : check_tree n rs c = true)
  : inconsistent n rs.
Proof.
  exact (check_tree_ind inconsistent check_leaf_inconsistent children_inconsistent n rs c WIDTH CHECK).
Qed.

Example scalar_formula_client (p : formula) (cs : list tree)
  (CHECK : check_full false p cs = true)
  : valid false p.
Proof.
  pose proof (check_full_ind inconsistent false p cs check_leaf_inconsistent children_inconsistent CHECK) as (bs & READ & UNSAT).
  eapply prepare_valid; [exact READ | exact UNSAT].
Qed.

End ResidueExamples.

Module IntegerSolverExamples.

Import IntegerFol.
Import ZSolver.
Import FolProofMode.
Import FolLiaProofMode.

#[local] Infix "\in" := E.In.
#[local] Open Scope string_scope.

Definition x : trm L_Z :=
  Var_trm 0.

Definition y : trm L_Z :=
  Var_trm 1.

Definition z : trm L_Z :=
  Var_trm 2.

Example z_negative_bound
  : FolTheory.ofTheory (FolModel.Th Z_model) ⊢ Imp_frm (ZLe (ZMul (ZLit 2%Z) x) (ZLit (-1)%Z)) (ZLe x (ZLit (-1)%Z)).
Proof.
  z_lia.
Qed.

Example z_negative_bound_named
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (ZLe (ZMul (ZLit 2%Z) x) (ZLit (-1)%Z)) (ZLe x (ZLit (-1)%Z)).
Proof.
  iIntro "h". iLia.
Qed.

Example z_negative_multiplier
  : E.insert (ZLe (ZMul (ZLit (-2)%Z) x) (ZLit (-1)%Z)) (FolTheory.ofTheory T_Z) ⊢ ZLe (ZLit 1%Z) x.
Proof.
  z_lia.
Qed.

Example z_order
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (ZLe x y) (Imp_frm (ZLt y z) (ZLe (ZAdd x (ZLit 1%Z)) z)).
Proof.
  iIntros "a b". iLia using "b a".
Qed.

Example z_odd
  : FolTheory.ofTheory T_Z ⊢ Neg_frm (Eqn_frm (ZMul (ZLit 2%Z) x) (ZLit 1%Z)).
Proof.
  z_lia.
Qed.

Example z_parity
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (Eqn_frm (ZMul x (ZLit 2%Z)) (ZLit 1%Z)) Bot_frm.
Proof.
  iIntro "odd". iLia.
Qed.

Example z_trichotomy
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (Neg_frm (Eqn_frm x y)) (Dis_frm (ZLt x y) (ZLt y x)).
Proof.
  z_lia.
Qed.

Example z_antisymmetry
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (ZLe x y) (Imp_frm (ZLe y x) (Eqn_frm x y)).
Proof.
  iIntros "a b". iLia complete using "b a".
Qed.

Example no_nat_bound
  : ~ FolTheory.ofTheory T_Z ⊢ ZLe (ZLit 0%Z) x.
Proof.
  intros PR. cut (FolTheory.ofTheory T_Z ⊢ ZLe (ZLit 0%Z) x).
  - apply search_z_refutes with (vs := [(-1)%Z]). reflexivity.
  - Fail z_lia. Fail iLia. exact PR.
Qed.

Example negative_integer
  : ~ FolTheory.ofTheory T_Z ⊢ Imp_frm (ZLt x (ZLit 0%Z)) Bot_frm.
Proof.
  apply search_z_refutes with (vs := [(-1)%Z]). reflexivity.
Qed.

Example z_shared_assignment
  : ~ FolTheory.ofTheory T_Z ⊢ Imp_frm (Eqn_frm x (ZLit 0%Z)) (Eqn_frm y (ZLit 0%Z)).
Proof.
  apply search_z_refutes with (vs := [0%Z; (-1)%Z]). reflexivity.
Qed.

Example z_not_bottom
  : ~ FolTheory.ofTheory T_Z ⊢ Bot_frm.
Proof.
  apply search_z_refutes with (vs := []). reflexivity.
Qed.

Example z_residue
  : ~ FolTheory.ofTheory T_Z ⊢ Imp_frm (Eqn_frm (ZAdd (ZMul (ZLit 2%Z) x) (ZMul (ZLit 3%Z) y)) (ZLit 1%Z)) Bot_frm.
Proof.
  apply search_z_refutes with (vs := [(-1)%Z; 1%Z]). reflexivity.
Qed.

Example z_only_goal
  : FolTheory.ofTheory T_Z ⊢ Imp_frm Bot_frm (ZLe x x).
Proof.
  iIntro "bad". iLia only_goal.
Qed.

Example z_named
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (ZLe x y) (Imp_frm (ZLe x y) (ZLe x y)).
Proof.
  iIntros "a b". iRename "a" into "c". iClear "b".
  Fail iLia using "".
  Fail iLia using "_".
  Fail iLia using "a".
  Fail iLia using "b".
  Fail iLia using "c c".
  Fail iLia only_goal.
  iLia using "c".
Qed.

Example z_mixed (psi : frm L_Z)
  : FolTheory.ofTheory T_Z ⊢ Imp_frm psi (Imp_frm (All_frm 0 (ZLe x x)) (Imp_frm (ZLe (ZMul x y) z) (Imp_frm (ZLe x y) (ZLt x (ZAdd y (ZLit 1%Z)))))).
Proof.
  iIntros "other all prod xy".
  Fail iLia using "all xy".
  Fail iLia using "prod xy".
  iLia.
Qed.

Example z_nonlinear
  : FolTheory.ofTheory T_Z ⊢ Eqn_frm (ZMul x y) (ZMul x y).
Proof.
  Fail iLia. Fail z_lia complete. iReflexivity.
Qed.

Example z_arbitrary_base (Gamma : ensemble (frm L_Z))
  : Gamma ⊢ Eqn_frm x x.
Proof.
  Fail z_lia. Fail iLia. iReflexivity.
Qed.

Example z_symbolic_coefficient (n : Z)
  : FolTheory.ofTheory T_Z ⊢ Eqn_frm (ZLit n) (ZLit n).
Proof.
  Fail z_lia. Fail iLia. iReflexivity.
Qed.

Example z_meta
  : (0 <= 1)%Z.
Proof.
  Fail iLia. Fail z_lia. lia.
Qed.

Example z_specialization
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (All_frm 1 (ZLe y x)) (ZLt (ZLit 4%Z) x).
Proof.
  iIntro "h". iSpecializeRaw "h" with (ZLit 5%Z). iLia.
Qed.

Example z_lia_negative_scalar
  : FolTheory.ofTheory (FolModel.Th Z_model) ⊢ Imp_frm (ZLe (ZAdd (ZMul (ZLit (-3)%Z) (Var_trm 0)) (ZLit 5%Z)) (ZLit 2%Z)) (ZLe (ZLit 1%Z) (Var_trm 0)).
Proof.
  z_lia.
Qed.

Example ilia_negative_scalar
  : FolTheory.ofTheory (FolModel.Th Z_model) ⊢ Imp_frm (ZLe (ZAdd (ZMul (ZLit (-3)%Z) (Var_trm 0)) (ZLit 5%Z)) (ZLit 2%Z)) (ZLe (ZLit 1%Z) (Var_trm 0)).
Proof.
  iIntro "h".
  iLia using "h".
Qed.

Example z_lia_closed_scalar
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (ZLe (ZAdd (ZMul x (ZSub (ZLit 2%Z) (ZLit 5%Z))) (ZLit 5%Z)) (ZLit 2%Z)) (ZLe (ZLit 1%Z) x).
Proof.
  iIntro "h". iLia complete.
Qed.

Example z_literal_size
  : [ZLit 0%Z; ZLit 1%Z; ZLit (-3)%Z; ZLit 1000000%Z] = [@Con_trm L_Z 0%Z; @Con_trm L_Z 1%Z; @Con_trm L_Z (-3)%Z; @Con_trm L_Z 1000000%Z].
Proof.
  reflexivity.
Qed.

Example z_literal_syntax
  : ZLit (-3)%Z ≠ ZOpp (ZLit 3%Z).
Proof.
  discriminate.
Qed.

Example z_literal_equality
  : FolTheory.ofTheory T_Z ⊢ Eqn_frm (ZLit (-3)%Z) (ZOpp (ZLit 3%Z)).
Proof.
  z_lia.
Qed.

Example z_closed_instance
  : Z_sentence_at (fun _ => (-3)%Z) (Exs_frm 1 (Eqn_frm y (ZAdd x (ZLit 1%Z)))) \in T_Z.
Proof.
  rewrite Z_sentence_at_in_Th_iff. intros NEG. exact (NEG (-2)%Z eq_refl).
Qed.

Example z_subtraction
  : FolTheory.ofTheory T_Z ⊢ Iff_frm (ZLe (ZSub x y) (ZLit 0%Z)) (ZLe x y).
Proof.
  z_lia.
Qed.

Example z_total_order
  : FolTheory.ofTheory T_Z ⊢ Iff_frm (Neg_frm (ZLe x y)) (ZLt y x).
Proof.
  z_lia.
Qed.

Example z_order_boundary
  : FolTheory.ofTheory T_Z ⊢ Iff_frm (ZLe x y) (Neg_frm (ZLt y x)).
Proof.
  z_lia.
Qed.

Example z_increase
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (ZLt x (ZLit 0%Z)) (ZLe (ZAdd x (ZLit 1%Z)) (ZLit 0%Z)).
Proof.
  z_lia.
Qed.

Example z_preserve
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (ZLe (ZLit (-2)%Z) x) (ZLe (ZLit (-2)%Z) (ZAdd x (ZLit 1%Z))).
Proof.
  iIntro "lower". iLia.
Qed.

Definition ordered : env L_Z :=
  Esnoc (Esnoc (Esnoc Enil "a" (ZLt x y)) "b" (ZLt y z)) "c" (ZLe x z).

Example select_order
  : select supported_z ordered ["c"; "a"] = Some (Esnoc (Esnoc Enil "a" (ZLt x y)) "c" (ZLe x z)).
Proof.
  reflexivity.
Qed.

Example select_duplicate
  : select supported_z (Esnoc ordered "a" (ZLt x y)) ["c"] = None.
Proof.
  reflexivity.
Qed.

Example select_missing
  : select supported_z ordered ["missing"] = None.
Proof.
  reflexivity.
Qed.

Definition fixed_equation : frm L_Z :=
  Eqn_frm (ZAdd (ZMul (ZLit 6%Z) x) (ZAdd (ZMul (ZLit 3%Z) y) (ZMul (ZLit 2%Z) z))) (ZLit 0%Z).

Example z_columns
  : FolTheory.ofTheory T_Z ⊢ Imp_frm fixed_equation (Imp_frm (Eqn_frm y (ZLit 1%Z)) (Imp_frm (Eqn_frm z (ZLit 0%Z)) Bot_frm)).
Proof.
  Fail z_lia. z_lia complete.
Qed.

Example z_columns_selected
  : FolTheory.ofTheory T_Z ⊢ Imp_frm fixed_equation (Imp_frm (Eqn_frm y (ZLit 1%Z)) (Imp_frm (Eqn_frm z (ZLit 0%Z)) Bot_frm)).
Proof.
  iIntros "a b c". Fail iLia complete using "a c". iLia complete using "a b c".
Qed.

Example z_columns_negative
  : ~ FolTheory.ofTheory T_Z ⊢ Imp_frm (Eqn_frm (ZAdd (ZMul (ZLit 6%Z) x) (ZAdd (ZMul (ZLit 3%Z) y) (ZMul (ZLit 2%Z) z))) (ZLit 1%Z)) Bot_frm.
Proof.
  apply search_z_columns_refutes with (vs := [(-1)%Z; 1%Z; 2%Z]). vm_compute. reflexivity.
Qed.

End IntegerSolverExamples.

Module PeanoLinearArithmeticExamples.

Import FolProofMode.
Import FolLiaProofMode.
Import PeanoLinearArithmetic.

#[local] Open Scope string_scope.

Example PA_round_negative (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le (numeral 1) (Mult t (numeral 2))) (Le (numeral 1) t).
Proof.
  eapply ImplicationI. eapply PA_round_le with (m := numeral 2) (r := numeral 1).
  - intros p IN. rewrite E.in_insert_iff. now right.
  - eapply proves_insert. eapply PA_from_Q. eapply Q_numeral_lt. lia.
  - eapply ImplicationE with (A := Le (Plus (numeral 1) (numeral 1)) (Plus (Mult t (numeral 2)) (numeral 1))).
    + eapply Le_cong; [ | eapply EquationI]. eapply proves_insert.
      eapply proves_transitivity with (t2 := numeral 2).
      * eapply PA_from_Q. exact (Q_numeral_add 1 1).
      * eapply proves_symmetry. eapply PA_one_mul.
    + eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply proves_insert. eapply PA_add_le_mono_r.
Qed.

Definition x : trm L_arith :=
  Var_trm 0.

Definition y : trm L_arith :=
  Var_trm 1.

Definition z : trm L_arith :=
  Var_trm 2.

Example pa_step
  : FolTheory.ofTheory PA ⊢ Imp_frm (Le x y) (Imp_frm (Lt y z) (Le (Plus x (numeral 1)) z)).
Proof.
  iIntros "hxy hyz". iLia using "hxy hyz".
Qed.

Example pa_step_raw
  : FolTheory.ofTheory PA ⊢ Imp_frm (Le x y) (Imp_frm (Lt y z) (Le (Plus x (numeral 1)) z)).
Proof.
  pa_lia.
Qed.

Example pa_step_rec
  : E.insert (Lt y z) (E.insert (Le x y) (FolTheory.ofTheory PA_rec)) ⊢ Le (Succ x) z.
Proof.
  pa_lia.
Qed.

Example pa_parity
  : FolTheory.ofTheory PA ⊢ Imp_frm (Eqn_frm (Mult (numeral 2) x) (numeral 1)) Bot_frm.
Proof.
  iIntro "h". iLia.
Qed.

Example pa_odd
  : FolTheory.ofTheory PA_rec ⊢ Neg_frm (Eqn_frm (Mult x (numeral 2)) (numeral 1)).
Proof.
  pa_lia.
Qed.

Example pa_nonnegative
  : FolTheory.ofTheory PA ⊢ Le Zero x.
Proof.
  iLia only_goal.
Qed.

Example pa_negative
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt x Zero) Bot_frm.
Proof.
  iIntro "h". iLia.
Qed.

Example pa_shared_assignment
  : let phi := Imp_frm (Eqn_frm x Zero) (Eqn_frm y Zero) in (~ FolTheory.ofTheory PA_rec ⊢ phi) /\ (~ FolTheory.ofTheory PA ⊢ phi).
Proof.
  split.
  - apply search_pa_refutes with (vs := [0%Z; 1%Z]). reflexivity.
  - apply search_pa_refutes_PA with (vs := [0%Z; 1%Z]). reflexivity.
Qed.

Example pa_trichotomy
  : FolTheory.ofTheory PA ⊢ Imp_frm (Neg_frm (Eqn_frm x y)) (Dis_frm (Lt x y) (Lt y x)).
Proof.
  pa_lia.
Qed.

Example pa_antisymmetry
  : FolTheory.ofTheory PA ⊢ Imp_frm (Le x y) (Imp_frm (Le y x) (Eqn_frm x y)).
Proof.
  iIntros "h1 h2". iLia using "h2 h1".
Qed.

Definition diophantine : frm L_arith :=
  Eqn_frm (Plus (Mult (numeral 2) x) (Mult (numeral 3) y)) (numeral 1).

Example pa_residue
  : FolTheory.ofTheory PA ⊢ Imp_frm diophantine Bot_frm.
Proof.
  Fail pa_lia. pa_lia complete.
Qed.

Example pa_residue_named
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm diophantine Bot_frm.
Proof.
  iIntro "h". Fail iLia. iLia complete using "h".
Qed.

Example pa_empty
  : E.empty ⊢ Eqn_frm x x.
Proof.
  Fail pa_lia. Fail iLia. iReflexivity.
Qed.

Example pa_unknown_base
  : exists Gamma, Gamma ⊢ Eqn_frm x x.
Proof.
  eexists. Fail pa_lia. Fail iLia.
  instantiate (1 := @E.empty (frm L_arith)). iReflexivity.
Qed.

Example pa_specialize
  : FolTheory.ofTheory PA ⊢ Imp_frm (All_frm 1 (Le y x)) (Lt (numeral 4) x).
Proof.
  iIntro "h". iSpecializeRaw "h" with (numeral 5). iLia.
Qed.

Definition mixed_equation : frm L_arith :=
  Eqn_frm (Plus (Mult (numeral 6) x) (Plus (Mult (numeral 3) y) (Mult (numeral 2) z))) (numeral 1).

Example pa_columns
  : FolTheory.ofTheory PA ⊢ Imp_frm mixed_equation Bot_frm.
Proof.
  Fail pa_lia. pa_lia complete.
Qed.

Example pa_columns_only_goal
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm Bot_frm (Imp_frm mixed_equation Bot_frm).
Proof.
  iIntro "irrelevant". Fail iLia only_goal. iLia complete only_goal.
Qed.

Example pa_columns_refutation
  : ~ FolTheory.ofTheory PA ⊢ Imp_frm (Eqn_frm (Plus (Mult (numeral 6) x) (Plus (Mult (numeral 3) y) (Mult (numeral 2) z))) (numeral 11)) Bot_frm.
Proof.
  apply search_pa_columns_refutes_PA with (vs := [1%Z; 1%Z; 1%Z]). vm_compute. reflexivity.
Qed.

End PeanoLinearArithmeticExamples.
