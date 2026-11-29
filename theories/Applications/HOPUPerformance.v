Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUSolver.
Require Import PnV.Applications.HOPUExamples.

(** Scaling examples run the public solver and validate its returned assignment.
    Timing commands are separate, so library builds only check the regressions. *)

Module HOPUPerformance.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUExamples.
Import DoNotations.

#[local] Open Scope monad_scope.

#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation check_meta_context := (check_meta_context (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation checked_equation := (checked_equation (L := L)).

Definition names (offset : nat) (n : nat) : list name :=
  map mk_name (seq offset n).

Definition context (offset : nat) (n : nat) : ctx L_E :=
  map (fun x : name => (x, A)) (names offset n).

Definition prepare (Gamma : ctx L_E) : list (trm L_E * trm L_E) -> option problem :=
  traverse (fun p : trm L_E * trm L_E => checked_equation Gamma (fst p) (snd p)).

Fixpoint nested_rigid (n : nat) (M : trm L_E) : trm L_E :=
  match n with
  | 0 => M
  | S n' => App_trm f (nested_rigid n' M)
  end.

Definition contextual (offset : nat) (n : nat) : option problem := do
  'Psi <- check_meta_context (context (offset + n) n);
  let X := (0, (Psi, A));
  let us := map (@Var_trm L_E) (names offset n);
  let M := if Nat.eqb n 0 then c else Var_trm (mk_name offset);
  prepare (context offset n) [(apps (@Con_trm L_E (@HOPU.flexible L X)) us, App_trm f M)].

Definition function_context (offset : nat) (n : nat) : ctx L_E :=
  map (fun x : name => (x, (A -> A)%typ)) (names offset n).

Definition function_contextual (offset : nat) (n : nat) : option problem := do
  'Psi <- check_meta_context (function_context (offset + n) n);
  let X := (0, (Psi, A));
  let us := map (@Var_trm L_E) (names offset n);
  let M := if Nat.eqb n 0 then c else App_trm (Var_trm (mk_name offset)) c;
  prepare (function_context offset n) [(apps (@Con_trm L_E (@HOPU.flexible L X)) us, M)].

Definition binders (n : nat) : option problem :=
  let Psi := context 360 n in
  prepare [] [(lams Psi (HOPUExamples.flexible HOPUExamples.X), lams Psi c)].

Definition rigid (n : nat) : option problem :=
  prepare [] [(nested_rigid n (HOPUExamples.flexible HOPUExamples.X), nested_rigid n c)].

Definition deferred (n : nat) : option problem :=
  prepare HOPUDeferredExamples.Gamma (repeat (hd (c, c) HOPUDeferredExamples.reprocessing_problem) n ++ tl HOPUDeferredExamples.reprocessing_problem).

Definition erasing (n : nat) : option problem :=
  prepare HOPUDeferredExamples.Gamma (repeat (hd (c, c) HOPUDeferredExamples.erasing_problem) n ++ tl HOPUDeferredExamples.erasing_problem).

Definition solved : option problem -> option bool :=
  option_map (fun Es : problem => answer_is_solved (solve Es)).

Definition check_solution (Es : problem) (sigma : assignment) : bool :=
  forallb (fun E : HOPU.equation (L := L_E) => maybe false equation_equalb (checked_equation E.(equation_context) (instantiate sigma E.(equation_lhs)) (instantiate sigma E.(equation_rhs)))) Es.

Definition verified (Es : option problem) : option bool := do
  'Es <- Es;
  match solve Es with
  | answer_solved sigma => ret (check_solution Es sigma)
  | answer_failed _ => ret false
  end.

Definition image_nodes (sigma : assignment) (X : meta) : option nat :=
  option_map (fun E : HOPU.equation (L := L_E) => term_nodes (semantic_normalise E.(equation_context) E.(equation_lhs) E.(equation_type) E.(equation_lhs_typing))) (checked_equation (meta_context X) (sigma X) (sigma X)).

Definition images (Es : option problem) : option (list (option nat)) := do
  'Es <- Es;
  match solve Es with
  | answer_solved sigma => ret (map (image_nodes sigma) (nodup meta_hasEqDec (problem_metas Es)))
  | answer_failed _ => None
  end.

Example contextual_32_verified
  : verified (contextual 0 32) = Some true.
Proof.
  vm_compute. reflexivity.
Qed.

Example contextual_32_image
  : images (contextual 0 32) = Some [Some 3].
Proof.
  vm_compute. reflexivity.
Qed.

Example printable_context_32_verified
  : verified (contextual 360 32) = Some true.
Proof.
  vm_compute. reflexivity.
Qed.

Example binders_32_verified
  : verified (binders 32) = Some true.
Proof.
  vm_compute. reflexivity.
Qed.

Example deferred_32_verified
  : verified (deferred 32) = Some true.
Proof.
  vm_compute. reflexivity.
Qed.

Example erasing_32_verified
  : verified (erasing 32) = Some true.
Proof.
  vm_compute. reflexivity.
Qed.

Example function_contextual_8_verified
  : verified (function_contextual 360 8) = Some true.
Proof.
  vm_compute. reflexivity.
Qed.

Example function_contextual_8_image
  : images (function_contextual 360 8) = Some [Some 3].
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_typed_variable
  : eta_variable (L := L_E) [(x, A)] [x] (Var_trm x) = Some x.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_untyped_variable
  : eta_variable (L := L_E) [] [x] (Var_trm x) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_unavailable_variable
  : eta_variable (L := L_E) [(x, A)] [x'] (Var_trm x) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_eta_expanded_function
  : eta_variable (L := L_E) [(x, (A -> A)%typ); (x', A)] [x'; x] (Lam_trm x'' A (App_trm (Var_trm x) (Var_trm x''))) = Some x.
Proof.
  vm_compute. reflexivity.
Qed.

(** The raw head is x, but the beta-redex denotes x'. The head candidate
    is present and well typed; conversion rejects it before the fallback. *)
Example eta_variable_failed_head_falls_back
  : eta_variable (L := L_E) [(x, A); (x', A)] [x; x'] (App_trm (Lam_trm x A (Var_trm x)) (Var_trm x')) = Some x'.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_missing_head_falls_back
  : eta_variable (L := L_E) [(x', A)] [x'] (App_trm (Lam_trm x A (Var_trm x)) (Var_trm x')) = Some x'.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_duplicate_candidates
  : eta_variable (L := L_E) [(x, (A -> A)%typ); (x', A)] [x'; x; x] (Lam_trm x'' A (App_trm (Var_trm x) (Var_trm x''))) = Some x.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_shadowed_variable
  : eta_variable (L := L_E) [(x, A); (x, (A -> A)%typ)] [x] (Var_trm x) = Some x.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_shadowed_function_is_untyped
  : eta_variable (L := L_E) [(x, A); (x, (A -> A)%typ)] [x] (Lam_trm x' A (App_trm (Var_trm x) (Var_trm x'))) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_shadowing_function_is_typed
  : eta_variable (L := L_E) [(x, (A -> A)%typ); (x, A)] [x] (Lam_trm x' A (App_trm (Var_trm x) (Var_trm x'))) = Some x.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_variable_bound_head_is_not_free_candidate
  : eta_variable (L := L_E) [(x, (A -> A)%typ)] [x] (Lam_trm x A (Var_trm x)) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Definition _name_cast_type (x : name) : Type :=
  match x with
  | mk_name 0 => bool
  | mk_name (S _) => nat
  end.

Example name_equality_transport_computes
  : (match name_hasEqDec (mk_name 360) (mk_name 360) with left EQ => eq_rect (mk_name 360) _name_cast_type 7 (mk_name 360) EQ | right _ => 0 end) = 7.
Proof.
  vm_compute. reflexivity.
Qed.

Example distinct_names_compute
  : (if name_hasEqDec (mk_name 360) (mk_name 615) then false else true) = true.
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUPerformance.
