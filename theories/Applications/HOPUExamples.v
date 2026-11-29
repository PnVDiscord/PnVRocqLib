Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUSolver.

Module HOPUExamples.

Import ChurchStyleStlc1.

Variant constant : Set :=
  | c_symbol
  | c'_symbol
  | f_symbol.

#[global]
Instance constant_hasEqDec : hasEqDec constant.
Proof.
  red. decide equality.
Defined.

Definition L : language :=
  {|
    StlcLang.basic_types := unit;
    StlcLang.constants := constant;
    StlcLang.signature := fun c : constant =>
      match c with
      | f_symbol => (StlcLang.bty unit tt -> StlcLang.bty unit tt)%typ
      | _ => StlcLang.bty unit tt
      end;
    StlcLang.basic_types_hasEqDec := unit_hasEqDec;
    StlcLang.constants_hasEqDec := constant_hasEqDec;
  |}.

#[local] Abbreviation extended_language := (HOPU.extended_language (L := L)).
#[local] Abbreviation check_meta_context := (HOPU.check_meta_context (L := L)).
#[local] Abbreviation meta := (HOPU.meta (L := L)).
#[local] Abbreviation kernel_answer := (HOPU.kernel_answer (L := L)).

Definition L_E : language :=
  extended_language.

Definition A : typ L_E :=
  StlcLang.bty unit tt.

Definition c : trm L_E :=
  @Con_trm L_E (@HOPU.external L c_symbol).

Definition c' : trm L_E :=
  @Con_trm L_E (@HOPU.external L c'_symbol).

Definition f : trm L_E :=
  @Con_trm L_E (@HOPU.external L f_symbol).

Definition x : name :=
  mk_name 0.

Definition x' : name :=
  mk_name 1.

Definition x'' : name :=
  mk_name 2.

Example checked_context_keeps_types
  : option_map (@proj1_sig _ _) (check_meta_context [(x, A); (x', (A -> A)%typ)]) = Some [(x, A); (x', (A -> A)%typ)].
Proof.
  vm_compute. reflexivity.
Qed.

Example repeated_context_name_same_type_rejected
  : check_meta_context [(x, A); (x, A)] = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example repeated_context_name_different_types_rejected
  : check_meta_context [(x, A); (x, (A -> A)%typ)] = None.
Proof.
  vm_compute. reflexivity.
Qed.

Definition swapping_context : ctx L_E :=
  [(x, A); (x', A)].

Definition shadowed_context : ctx L_E :=
  [(x, A); (x', A); (x, (A -> A)%typ)].

Definition swapping_input : trm L_E :=
  HOPU.apps (lams swapping_context (Var_trm x)) [Var_trm x'; Var_trm x].

Corollary swapping_context_distinct
  : NoDup (map fst swapping_context).
Proof.
  rewrite <- HOPU.distinct_names_iff. vm_compute. reflexivity.
Qed.

Corollary swapping_body_typing
  : Typing swapping_context (Var_trm x) A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Lemma swapping_arguments_typing
  : Forall2 (fun p : name * typ L_E => fun M : trm L_E => inhabited (Typing shadowed_context M (snd p))) swapping_context [Var_trm x'; Var_trm x].
Proof.
  econs.
  - econs. apply TypeInfer_eq_Some_elim. reflexivity.
  - econs.
    + econs. apply TypeInfer_eq_Some_elim. reflexivity.
    + econs.
Qed.

Example overlapping_formal_actual_names
  : shadowed_context ⊢ swapping_input = Var_trm x' ⦂ A.
Proof.
  exact (HOPU.lams_beta shadowed_context swapping_context (Var_trm x) A [Var_trm x'; Var_trm x] swapping_context_distinct swapping_body_typing swapping_arguments_typing).
Qed.

Corollary swapping_input_typing
  : Typing shadowed_context swapping_input A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example overlapping_formal_actual_names_compute
  : alpha_equiv (NbE swapping_input swapping_input_typing) (Var_trm x').
Proof.
  vm_compute. reflexivity.
Qed.

Definition X : meta :=
  HOPU.closed_meta 0 A.

Definition X' : meta :=
  HOPU.closed_meta 1 A.

Definition X'' : meta :=
  HOPU.closed_meta 2 (A -> A)%typ.

Definition X''' : meta :=
  HOPU.closed_meta 3 (A -> A -> A)%typ.

Definition flexible (X : meta) : trm L_E :=
  @Con_trm L_E (@HOPU.flexible L X).

Definition equation (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E) (A : typ L_E) (T : Some A = TypeInfer Gamma M) (T' : Some A = TypeInfer Gamma M') : HOPU.equation (L := L_E) :=
  {|
    HOPU.equation_context := Gamma;
    HOPU.equation_type := A;
    HOPU.equation_lhs := M;
    HOPU.equation_rhs := M';
    HOPU.equation_lhs_typing := TypeInfer_eq_Some_elim M Gamma A T;
    HOPU.equation_rhs_typing := TypeInfer_eq_Some_elim M' Gamma A T';
  |}.

#[local] Abbreviation solve := (HOPU.solve (L := L)).

Definition solution_at (X : meta) (answer : kernel_answer) : option (trm L_E) :=
  match answer with
  | HOPU.answer_solved sigma => Some (sigma X)
  | HOPU.answer_failed _ => None
  end.

Definition solution_equalb (M : trm L_E) (M' : trm L_E) (answer : kernel_answer) : bool :=
  match answer with
  | HOPU.answer_solved sigma => HOPU.convertibleb [] (HOPU.instantiate sigma M) (HOPU.instantiate sigma M')
  | HOPU.answer_failed _ => false
  end.

(** This witness is deliberately opaque. The normalizer must recover a
    computational derivation from the term instead of inspecting it. *)
Corollary opaque_c_typing
  : Typing [] c A.
Proof.
  exact (@Con_typ L_E [] (@HOPU.external L c_symbol)).
Qed.

Definition opaque_equation : HOPU.equation (L := L_E) :=
  {|
    HOPU.equation_context := [];
    HOPU.equation_type := A;
    HOPU.equation_lhs := c;
    HOPU.equation_rhs := c;
    HOPU.equation_lhs_typing := opaque_c_typing;
    HOPU.equation_rhs_typing := opaque_c_typing;
  |}.

Example opaque_input_normalisation
  : NbE c opaque_c_typing = c.
Proof.
  reflexivity.
Qed.

Example repeated_normalisation_comparison
  : HOPU.equation_equalb (HOPU.normalise_equation (HOPU.normalise_equation opaque_equation)) = true.
Proof.
  reflexivity.
Qed.

Example opaque_semantic_normalisation
  : semantic_normalise [] c A opaque_c_typing = c.
Proof.
  reflexivity.
Qed.

Example repeated_semantic_normalisation
  : semantic_normalise [] (semantic_normalise [] c A opaque_c_typing) A (semantic_normalise_typing [] c A opaque_c_typing) = c.
Proof.
  reflexivity.
Qed.

Example empty_problem
  : solve [] = HOPU.answer_solved HOPU.identity_assignment.
Proof.
  reflexivity.
Qed.

Example opaque_reflexive_problem
  : solve [opaque_equation] = HOPU.answer_solved HOPU.identity_assignment.
Proof.
  reflexivity.
Qed.

Example beta_problem
  : solve [equation [] (App_trm (Lam_trm x A (Var_trm x)) c) c A eq_refl eq_refl] = HOPU.answer_solved HOPU.identity_assignment.
Proof.
  vm_compute. reflexivity.
Qed.

Example eta_problem
  : solve [equation [] f (Lam_trm x A (App_trm f (Var_trm x))) (A -> A)%typ eq_refl eq_refl] = HOPU.answer_solved HOPU.identity_assignment.
Proof.
  vm_compute. reflexivity.
Qed.

Example binding_value
  : solution_at X (solve [equation [] (flexible X) c A eq_refl eq_refl]) = Some c.
Proof.
  vm_compute. reflexivity.
Qed.

Definition pending_binding_answer : kernel_answer :=
  solve [equation [] (flexible X) (flexible X') A eq_refl eq_refl; equation [] (flexible X') c A eq_refl eq_refl; equation [] (App_trm f (flexible X)) (App_trm f c) A eq_refl eq_refl].

Example pending_bindings_are_composed
  : (solution_at X pending_binding_answer, solution_at X' pending_binding_answer) = (Some c, Some c).
Proof.
  vm_compute. reflexivity.
Qed.

Definition lambda_binding_answer : kernel_answer :=
  solve [equation [] (Lam_trm x A (App_trm (flexible X'') (Var_trm x))) (Lam_trm x' A (App_trm f (Var_trm x'))) (A -> A)%typ eq_refl eq_refl].

Example lambda_binding_value
  : solution_equalb (flexible X'') f lambda_binding_answer = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition same_head_pruning_answer : kernel_answer :=
  solve [equation [(x, A); (x', A); (x'', A)] (App_trm (App_trm (flexible X''') (Var_trm x)) (Var_trm x')) (App_trm (App_trm (flexible X''') (Var_trm x)) (Var_trm x'')) A eq_refl eq_refl].

Example same_head_pruning_drops_second_argument
  : solution_equalb (App_trm (App_trm (flexible X''') c) c) (App_trm (App_trm (flexible X''') c) c') same_head_pruning_answer = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example same_head_pruning_keeps_first_argument
  : solution_equalb (App_trm (App_trm (flexible X''') c) c) (App_trm (App_trm (flexible X''') c') c) same_head_pruning_answer = false.
Proof.
  vm_compute. reflexivity.
Qed.

Definition different_head_pruning_answer : kernel_answer :=
  solve [equation [(x, A); (x', A)] (App_trm (flexible X'') (Var_trm x)) (App_trm (App_trm (flexible X''') (Var_trm x)) (Var_trm x')) A eq_refl eq_refl].

Example different_head_pruning_value
  : solution_equalb (App_trm (flexible X'') c) (App_trm (App_trm (flexible X''') c) c') different_head_pruning_answer = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example rigid_failure
  : solve [equation [] c c' A eq_refl eq_refl] = HOPU.answer_failed HOPU.rigid_clash.
Proof.
  vm_compute. reflexivity.
Qed.

Example rigid_decomposition_failure
  : solve [equation [] (App_trm f (App_trm f c)) (App_trm f (App_trm f c')) A eq_refl eq_refl] = HOPU.answer_failed HOPU.rigid_clash.
Proof.
  vm_compute. reflexivity.
Qed.

Example occurs_failure
  : solve [equation [] (flexible X) (App_trm f (flexible X)) A eq_refl eq_refl] = HOPU.answer_failed (HOPU.occurs_cycle X).
Proof.
  vm_compute. reflexivity.
Qed.

Example scope_failure
  : solve [equation [(x, A)] (flexible X) (Var_trm x) A eq_refl eq_refl] = HOPU.answer_failed (HOPU.scope_escape x).
Proof.
  vm_compute. reflexivity.
Qed.

Example nonpattern_constant_argument
  : solve [equation [] (App_trm (flexible X'') c) c A eq_refl eq_refl] = HOPU.answer_failed HOPU.invalid_problem.
Proof.
  vm_compute. reflexivity.
Qed.

Example nonpattern_repeated_argument
  : solve [equation [(x, A)] (App_trm (App_trm (flexible X''') (Var_trm x)) (Var_trm x)) c A eq_refl eq_refl] = HOPU.answer_failed HOPU.invalid_problem.
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUExamples.

Module HOPUContextualExamples.

Import ChurchStyleStlc1.
Import HOPUExamples.
Import HOPU.

#[local] Abbreviation meta_context_data := (meta_context_data (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).

Definition z : name :=
  mk_name 1.

Definition Psi : meta_context_data.
Proof.
  refine (@exist _ _ [(z, A)] _). reflexivity.
Defined.

Definition X : meta :=
  (0, (Psi, A)).

Definition X' : meta :=
  (1, (Psi, A)).

Definition variable_image_typing : @Typing L_E (meta_context X) (Var_trm z) (meta_type X).
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition sigma : assignment :=
  single_assignment X (Var_trm z).

Definition sigma_typed : assignment_typed sigma :=
  single_assignment_typed X (Var_trm z) variable_image_typing.

Definition input : trm L_E :=
  apps (@Con_trm L_E (flexible X)) [Var_trm x].

Definition input_typing : Typing [(x, A)] input A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example formal_to_actual
  : alpha_equiv (NbE (instantiate sigma input) (instantiate_typing sigma [(x, A)] input A sigma_typed input_typing)) (Var_trm x).
Proof.
  vm_compute. reflexivity.
Qed.

Definition shadowed_input : trm L_E :=
  Lam_trm z A input.

Definition shadowed_input_typing : Typing [(x, A)] shadowed_input (A -> A)%typ.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example ambient_name_is_preserved
  : alpha_equiv (NbE (instantiate sigma shadowed_input) (instantiate_typing sigma [(x, A)] shadowed_input (A -> A)%typ sigma_typed shadowed_input_typing)) (Lam_trm z A (Var_trm x)).
Proof.
  vm_compute. reflexivity.
Qed.

Example contextual_identity
  : alpha_equiv (NbE (instantiate identity_assignment input) (instantiate_typing identity_assignment [(x, A)] input A identity_assignment_typed input_typing)) input.
Proof.
  vm_compute. reflexivity.
Qed.

Definition meta_image : trm L_E :=
  apps (@Con_trm L_E (flexible X')) [Var_trm z].

Definition meta_image_typing : @Typing L_E (meta_context X) meta_image (meta_type X).
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition sigma' : assignment :=
  assignment_update X meta_image (single_assignment X' (Var_trm z)).

Definition sigma'_typed : assignment_typed sigma'.
Proof.
  apply assignment_update_typed; [exact meta_image_typing | ].
  apply single_assignment_typed. exact variable_image_typing.
Defined.

Example image_metas_are_not_revisited
  : alpha_equiv (NbE (instantiate sigma' input) (instantiate_typing sigma' [(x, A)] input A sigma'_typed input_typing)) (apps (@Con_trm L_E (flexible X')) [Var_trm x]).
Proof.
  vm_compute. reflexivity.
Qed.

Example composed_images_are_visited_once_more
  : alpha_equiv (NbE (instantiate (assignment_compose sigma' sigma') input) (instantiate_typing (assignment_compose sigma' sigma') [(x, A)] input A (assignment_compose_typed sigma' sigma' sigma'_typed sigma'_typed) input_typing)) (Var_trm x).
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUContextualExamples.

Module HOPUNativeKernelExamples.

Import ChurchStyleStlc1.
Import HOPUExamples.
Import HOPU.

#[local] Abbreviation meta := (meta (L := L)).

Definition X : meta :=
  (0, (@exist _ _ [(mk_name 10, A)] eq_refl, A)).

Definition X' : meta :=
  (1, (@exist _ _ [(mk_name 10, A); (mk_name 11, A)] eq_refl, A)).

Definition Gamma : ctx L_E :=
  [(x, A); (x', A); (x'', A); (x, (A -> A)%typ)].

Definition check_run (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E) (Xs : list meta) (n : nat) : bool :=
  match checked_equation Gamma M M' with
  | Some E =>
    match run_kernel {| active_metas := Xs; pending_equations := [normalise_equation E]; postponed_equations := []; accumulated_assignment := identity_assignment; next_meta := n |} with
    | answer_solved sigma =>
      match checked_equation Gamma (instantiate sigma M) (instantiate sigma M') with
      | Some E' => equation_equalb E'
      | None => false
      end
    | answer_failed _ => false
    end
  | None => false
  end.

Corollary native_binding_computes
  : check_run Gamma (apps (@Con_trm L_E (flexible X)) [Var_trm x]) (Var_trm x) [X] 2 = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary native_context_pruning_computes
  : check_run Gamma (apps (@Con_trm L_E (flexible X')) [Var_trm x; Var_trm x']) (apps (@Con_trm L_E (flexible X')) [Var_trm x; Var_trm x'']) [X'] 2 = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary restriction_preserves_actual_names
  : option_map (fun X'' : meta => (meta_index X'', map fst (meta_context X''), meta_type X'')) (_restriction_meta 2 Gamma [x] A) = Some (2, [x], A).
Proof.
  vm_compute. reflexivity.
Qed.

Corollary restriction_checks_distinctness
  : _restriction_meta 2 Gamma [x; x] A = None.
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUNativeKernelExamples.

Module HOPUDeferredExamples.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUExamples.

#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation kernel_answer := (kernel_answer (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).

Definition z : name :=
  mk_name 9.

Definition X : meta :=
  (0, (@exist _ _ [(z, A)] eq_refl, A)).

Definition X' : meta :=
  (1, (@exist _ _ [(z, A)] eq_refl, A)).

Definition hole (X'' : meta) : trm L_E -> trm L_E :=
  App_trm (@Con_trm L_E (HOPU.flexible X'')).

Definition g : trm L_E -> trm L_E :=
  App_trm f.

Definition Gamma : ctx L_E :=
  [(x, A)].

Definition prepare : list (trm L_E * trm L_E) -> option problem :=
  traverse (fun pair => checked_equation Gamma (fst pair) (snd pair)).

Definition run (pairs : list (trm L_E * trm L_E)) : option kernel_answer :=
  option_map HOPU.solve (prepare pairs).

Definition check_solution (pairs : list (trm L_E * trm L_E)) (sigma : assignment) : bool :=
  forallb (fun pair => maybe false equation_equalb (checked_equation Gamma (instantiate sigma (fst pair)) (instantiate sigma (snd pair)))) pairs.

Definition reprocessing_problem : list (trm L_E * trm L_E) :=
  [(hole X (g (hole X' (Var_trm x))), g (Var_trm x)); (hole X (Var_trm x), Var_trm x)].

Definition erasing_problem : list (trm L_E * trm L_E) :=
  [(hole X (g (hole X' (Var_trm x))), c); (hole X (Var_trm x), c)].

Corollary postponed_reprocessing_solves
  : maybe false (fun result => match result with answer_solved sigma => check_solution reprocessing_problem sigma | answer_failed _ => false end) (run reprocessing_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary postponed_reprocessing_finds_both_images
  : maybe false (fun result => match result with answer_solved sigma => maybe false equation_equalb (checked_equation [(z, A)] (sigma X) (Var_trm z)) && maybe false equation_equalb (checked_equation [(z, A)] (sigma X') (Var_trm z)) | answer_failed _ => false end) (run reprocessing_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary erasing_binding_preserves_unconstrained_meta
  : maybe false (fun result => match result with answer_solved sigma => check_solution erasing_problem sigma && maybe false equation_equalb (checked_equation [(z, A)] (sigma X') (identity_assignment X')) | answer_failed _ => false end) (run erasing_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary anchorless_nonpattern_is_unsupported
  : option_map (fun result => match result with answer_failed invalid_problem => true | _ => false end) (run [(hole X c, c)]) = Some true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary equal_nonground_nonpattern_is_removed
  : maybe false answer_is_solved (run [(hole X c, hole X c)]) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary reprocessing_starts_outside_pattern_fragment
  : maybe true (fun Es => forallb equation_patternb (initial_state Es).(pending_equations)) (prepare reprocessing_problem) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary deferred_rigid_clash_is_refuted
  : option_map (fun result => match result with answer_failed rigid_clash => true | _ => false end) (run [(hole X c, c); (hole X (Var_trm x), g (Var_trm x))]) = Some true.
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUDeferredExamples.

Module HOPUInstantiationExamples.

Import ChurchStyleStlc1.
Import HOPUExamples.
Import HOPU.
Import HOPUSolver.
Import HOPUContextualExamples.

#[local] Abbreviation meta_context_data := (meta_context_data (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).

Corollary direct_contextual_spine
  : Instantiates sigma input (Var_trm x).
Proof.
  change (Instantiates sigma (apps (@Con_trm L_E (flexible X)) [Var_trm x]) (subst_trm (@context_subst L_E (meta_context X) [Var_trm x]) (sigma X))).
  apply Instantiates_spine; [reflexivity | ]. econs; [econs | econs].
Qed.

Corollary direct_contextual_spine_adequate
  : [(x, A)] ⊢ instantiate sigma input = Var_trm x ⦂ A.
Proof.
  apply Instantiates_adequate; [exact sigma_typed | exact input_typing | exact direct_contextual_spine].
Qed.

Corollary bare_contextual_meta
  : Instantiates sigma (@Con_trm L_E (flexible X)) (Lam_trm z A (Var_trm z)).
Proof.
  exact (Instantiates_flexible sigma X).
Qed.

Corollary bare_contextual_result_typed
  : inhabited (Typing [] (Lam_trm z A (Var_trm z)) (A -> A)%typ).
Proof.
  econs. eapply Instantiates_typing; [exact sigma_typed | | exact bare_contextual_meta].
  apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Definition Psi' : meta_context_data.
Proof.
  refine (@exist _ _ [(z, A); (x'', A)] _). reflexivity.
Defined.

Definition X'' : meta :=
  (2, (Psi', A)).

Definition sigma'' : assignment :=
  single_assignment X'' (Var_trm z).

(** Both witnesses are opaque: evaluating a partial contextual application must
    reconstruct typing instead of inspecting these proofs. *)

Corollary sigma''_typed
  : assignment_typed sigma''.
Proof.
  apply single_assignment_typed. apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Definition partial_input : trm L_E :=
  App_trm (@Con_trm L_E (flexible X'')) (Var_trm x).

Definition partial_result : trm L_E :=
  App_trm (Lam_trm z A (Lam_trm x'' A (Var_trm z))) (Var_trm x).

Corollary partial_input_typing
  : Typing [(x, A)] partial_input (A -> A)%typ.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Corollary partial_contextual_spine
  : Instantiates sigma'' partial_input partial_result.
Proof.
  apply Instantiates_app; [exact (Instantiates_flexible sigma'' X'') | econs].
Qed.

Corollary partial_contextual_result_typed
  : inhabited (Typing [(x, A)] partial_result (A -> A)%typ).
Proof.
  econs. eapply Instantiates_typing; [exact sigma''_typed | exact partial_input_typing | exact partial_contextual_spine].
Qed.

Corollary partial_contextual_spine_adequate
  : [(x, A)] ⊢ instantiate sigma'' partial_input = partial_result ⦂ (A -> A)%typ.
Proof.
  apply Instantiates_adequate; [exact sigma''_typed | exact partial_input_typing | exact partial_contextual_spine].
Qed.

Corollary opaque_contextual_partial_application_computes
  : alpha_equiv (NbE (instantiate sigma'' partial_input) (instantiate_typing sigma'' [(x, A)] partial_input (A -> A)%typ sigma''_typed partial_input_typing)) (Lam_trm x'' A (Var_trm x)).
Proof.
  vm_compute. reflexivity.
Qed.

Definition X''' : meta :=
  (3, (Psi, (A -> A)%typ)).

Definition sigma''' : assignment :=
  single_assignment X''' (Lam_trm x'' A (Var_trm z)).

Corollary sigma'''_typed
  : assignment_typed sigma'''.
Proof.
  apply single_assignment_typed. apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Definition function_result_input : trm L_E :=
  App_trm (apps (@Con_trm L_E (flexible X''')) [Var_trm x]) c.

Definition function_result_output : trm L_E :=
  App_trm (subst_trm (@context_subst L_E (meta_context X''') [Var_trm x]) (sigma''' X''')) c.

Corollary function_result_input_typing
  : Typing [(x, A)] function_result_input A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Corollary function_result_extra_application
  : Instantiates sigma''' function_result_input function_result_output.
Proof.
  apply Instantiates_app; [ | econs].
  apply Instantiates_spine; [reflexivity | ]. econs; [econs | econs].
Qed.

Corollary function_result_extra_application_typed
  : inhabited (Typing [(x, A)] function_result_output A).
Proof.
  econs. eapply Instantiates_typing; [exact sigma'''_typed | exact function_result_input_typing | exact function_result_extra_application].
Qed.

Corollary function_result_extra_application_adequate
  : [(x, A)] ⊢ instantiate sigma''' function_result_input = function_result_output ⦂ A.
Proof.
  apply Instantiates_adequate; [exact sigma'''_typed | exact function_result_input_typing | exact function_result_extra_application].
Qed.

Corollary opaque_function_result_application_computes
  : alpha_equiv (NbE (instantiate sigma''' function_result_input) (instantiate_typing sigma''' [(x, A)] function_result_input A sigma'''_typed function_result_input_typing)) (Var_trm x).
Proof.
  vm_compute. reflexivity.
Qed.

Definition nested_input : trm L_E :=
  Lam_trm x A (Lam_trm x A input).

Corollary nested_input_typing
  : Typing [] nested_input (A -> A -> A)%typ.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Corollary nested_shadowing_uses_inner_binder
  : alpha_equiv (NbE (instantiate sigma nested_input) (instantiate_typing sigma [] nested_input (A -> A -> A)%typ sigma_typed nested_input_typing)) (Lam_trm x A (Lam_trm x A (Var_trm x))).
Proof.
  vm_compute. reflexivity.
Qed.

Corollary image_outside_formal_context_is_rejected
  : TypeInfer (L := L_E) (meta_context X) (Var_trm x) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Definition self_assignment : assignment :=
  single_assignment X (apps (@Con_trm L_E (flexible X)) [Var_trm z]).

Corollary self_assignment_typed
  : assignment_typed self_assignment.
Proof.
  apply single_assignment_typed. apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Corollary self_referential_assignment_is_applied_once
  : alpha_equiv (NbE (instantiate self_assignment input) (instantiate_typing self_assignment [(x, A)] input A self_assignment_typed input_typing)) input.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary direct_contextual_result_computes
  : instantiate sigma input = Var_trm x.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary specification_paths_have_alpha_equal_normal_forms
  : alpha_equiv (NbE (instantiate sigma input) (instantiate_typing sigma [(x, A)] input A sigma_typed input_typing)) (NbE (Var_trm x) (Instantiates_typing sigma [(x, A)] input (Var_trm x) A sigma_typed input_typing direct_contextual_spine)).
Proof.
  eapply Instantiates_NbE_unique; [exact sigma_typed | exact input_typing | apply Instantiates_total | exact direct_contextual_spine].
Qed.

Lemma unrelated_images_are_not_inspected (sigma'''' : assignment)
  (IMAGE : sigma'''' X = Var_trm z)
  : instantiate sigma'''' input = instantiate sigma input.
Proof.
  apply instantiate_ext. intros X'''' IN. simpl in IN. destruct IN as [<- | IN]; [ | contradiction].
  rewrite IMAGE. reflexivity.
Qed.

Corollary bare_contextual_result_computes
  : instantiate sigma (@Con_trm L_E (flexible X)) = Lam_trm z A (Var_trm z).
Proof.
  vm_compute. reflexivity.
Qed.

Corollary partial_contextual_application_is_preserved
  : instantiate sigma'' partial_input = partial_result.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary completed_contextual_prefix_computes
  : instantiate sigma'' (App_trm partial_input c) = Var_trm x.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary extra_function_application_is_preserved
  : instantiate sigma''' function_result_input = function_result_output.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary self_referential_image_is_not_revisited
  : instantiate self_assignment input = input.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary ordinary_beta_redex_is_preserved
  : instantiate sigma (App_trm (Lam_trm x A (Var_trm x)) c) = App_trm (Lam_trm x A (Var_trm x)) c.
Proof.
  vm_compute. reflexivity.
Qed.

Definition X'''' : meta :=
  closed_meta 4 (A -> A)%typ.

Corollary empty_context_preserves_image_binder
  : instantiate (single_assignment X'''' (Lam_trm z A (Var_trm z))) (@Con_trm L_E (flexible X'''')) = Lam_trm z A (Var_trm z).
Proof.
  vm_compute. reflexivity.
Qed.

Corollary inserted_flexible_head_is_not_revisited
  : instantiate (assignment_update X'''' (@Con_trm L_E (flexible X)) sigma) (App_trm (@Con_trm L_E (flexible X'''')) (Var_trm x)) = input.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary contextual_substitution_avoids_capture
  : alpha_equiv (instantiate (single_assignment X''' (Lam_trm x A (Var_trm z))) (apps (@Con_trm L_E (flexible X''')) [Var_trm x])) (Lam_trm z A (Var_trm x)).
Proof.
  vm_compute. reflexivity.
Qed.

Corollary full_prefix_inserted_head_is_not_revisited
  : instantiate (assignment_update X''' (@Con_trm L_E (flexible X)) sigma) function_result_input = App_trm (@Con_trm L_E (flexible X)) c.
Proof.
  vm_compute. reflexivity.
Qed.

Definition erasing_input : trm L_E :=
  apps (@Con_trm L_E (flexible X)) [apps (@Con_trm L_E (flexible X')) [Var_trm x]].

Corollary direct_erasing_drops_argument_support
  : metas erasing_input = [X; X'] /\ metas (instantiate (single_assignment X c) erasing_input) = [] /\ is_free_in x erasing_input = true /\ is_free_in x (instantiate (single_assignment X c) erasing_input) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Corollary direct_equation_rhs_typing
  : @Typing L_E [(x, A)] (Var_trm x) A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Definition direct_equation : equation (L := L_E) :=
  {|
    equation_context := [(x, A)];
    equation_type := A;
    equation_lhs := input;
    equation_rhs := Var_trm x;
    equation_lhs_typing := input_typing;
    equation_rhs_typing := direct_equation_rhs_typing;
  |}.

Corollary direct_equation_result_computes
  : (instantiate_equation sigma sigma_typed direct_equation).(equation_lhs) = Var_trm x.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary opaque_normalised_problem_result_computes
  : map equation_lhs (instantiate_problem sigma sigma_typed [direct_equation]) = [Var_trm x].
Proof.
  vm_compute. reflexivity.
Qed.

Corollary opaque_normalised_problem_check_computes
  : forallb equation_equalb (instantiate_problem sigma sigma_typed [direct_equation]) = true.
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUInstantiationExamples.

Module HOPUAnchoredExamples.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUSolver.
Import HOPUExamples.
Import HOPUDeferredExamples.

#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).

Definition accessible_problem : list (trm L_E * trm L_E) :=
  [(hole X (g (Var_trm x)), g (Var_trm x)); (g (hole X (Var_trm x)), g (Var_trm x))].

Definition lambda_anchor_problem : list (trm L_E * trm L_E) :=
  [(hole X (g (Var_trm x)), g (Var_trm x)); (Lam_trm x A (hole X (Var_trm x)), Lam_trm x A (Var_trm x))].

Definition inconsistent_problem : list (trm L_E * trm L_E) :=
  [(hole X c, c); (hole X (Var_trm x), g (Var_trm x))].

Definition equations (pairs : list (trm L_E * trm L_E)) : problem :=
  maybe [] id (prepare pairs).

Corollary accessible_nonpattern_input_is_anchored_matching
  : matching_problemb (equations accessible_problem) && anchoredb (equations accessible_problem) && negb (forallb equation_patternb (initial_state (equations accessible_problem)).(pending_equations)) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary accessible_rigid_anchor_reprocessing_solves
  : maybe false (fun result => match result with answer_solved sigma => check_solution accessible_problem sigma | answer_failed _ => false end) (run accessible_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary lambda_anchor_is_recognized
  : matching_problemb (equations lambda_anchor_problem) && anchoredb (equations lambda_anchor_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary lambda_anchor_reprocessing_solves
  : maybe false (fun result => match result with answer_solved sigma => check_solution lambda_anchor_problem sigma | answer_failed _ => false end) (run lambda_anchor_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Lemma accessible_problem_cannot_return_invalid
  : HOPU.solve (equations accessible_problem) ≠ answer_failed invalid_problem.
Proof.
  apply solve_anchored_no_invalid.
  - rewrite <- matching_problemb_spec. vm_compute. reflexivity.
  - rewrite <- anchoredb_spec. vm_compute. reflexivity.
Qed.

Lemma accessible_problem_complete (sigma : assignment)
  (TYPED : assignment_typed sigma)
  (SOLVES : solves sigma (equations accessible_problem))
  : exists sigma' : assignment, HOPU.solve (equations accessible_problem) = answer_solved sigma' /\ most_general (equations accessible_problem) sigma'.
Proof.
  apply solve_anchored_complete with (sigma := sigma); [ | | exact TYPED | exact SOLVES].
  - rewrite <- matching_problemb_spec. vm_compute. reflexivity.
  - rewrite <- anchoredb_spec. vm_compute. reflexivity.
Qed.

Lemma anchored_inconsistent_problem_has_no_solution
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma (equations inconsistent_problem).
Proof.
  apply solve_anchored_failure with (reason := rigid_clash).
  - rewrite <- matching_problemb_spec. vm_compute. reflexivity.
  - rewrite <- anchoredb_spec. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

End HOPUAnchoredExamples.

Module HOPUAnchorExamples.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUSolver.

Definition L : language :=
  {|
    StlcLang.basic_types := unit;
    StlcLang.constants := bool;
    StlcLang.signature := fun c : bool => if c then (StlcLang.bty unit tt -> StlcLang.bty unit tt)%typ else StlcLang.bty unit tt;
    StlcLang.basic_types_hasEqDec := unit_hasEqDec;
    StlcLang.constants_hasEqDec := bool_hasEqDec;
  |}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta_context_data := (meta_context_data (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).

Definition L_E : language :=
  extended_language.

Definition A : typ L_E :=
  StlcLang.bty unit tt.

Definition x : name :=
  mk_name 0.

Definition z : name :=
  mk_name 1.

Definition Psi : meta_context_data.
Proof.
  refine (@exist _ _ [(z, A)] _). reflexivity.
Defined.

Definition X : meta :=
  (0, (Psi, A)).

Definition F : meta :=
  (1, (Psi, A)).

Definition Y : meta :=
  closed_meta 2 A.

Definition Gamma : ctx L_E :=
  [(x, A)].

Definition c : trm L_E :=
  @Con_trm L_E (@external L false).

Definition g : trm L_E :=
  @Con_trm L_E (@external L true).

Definition nested_input : trm L_E :=
  App_trm (@Con_trm L_E (flexible F)) (App_trm g (App_trm (@Con_trm L_E (flexible X)) (Var_trm x))).

Definition direct_input : trm L_E :=
  App_trm (@Con_trm L_E (flexible F)) (Var_trm x).

Definition nested_input_typing : Typing Gamma nested_input A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition direct_input_typing : Typing Gamma direct_input A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition rigid_target_typing : Typing Gamma (App_trm g (Var_trm x)) A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition variable_target_typing : Typing Gamma (Var_trm x) A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition constant_target_typing : Typing Gamma c A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition revealing_problem : problem :=
  [mk_equation Gamma A nested_input (App_trm g (Var_trm x)) nested_input_typing rigid_target_typing; mk_equation Gamma A direct_input (Var_trm x) direct_input_typing variable_target_typing].

Definition erasing_problem : problem :=
  [mk_equation Gamma A nested_input c nested_input_typing constant_target_typing; mk_equation Gamma A direct_input c direct_input_typing constant_target_typing].

(** These are the two postponed-constraint examples. In each initial problem
    only F has an accessible occurrence; X is hidden beneath a flexible head. *)

Example nested_flexible_head_stops_search
  : accessible_metas Gamma nested_input = [].
Proof.
  vm_compute. reflexivity.
Qed.

Example direct_contextual_anchor
  : accessible_metas Gamma direct_input = [F].
Proof.
  vm_compute. reflexivity.
Qed.

Example revealing_problem_anchors
  : problem_accessible_metas (normalise_problem revealing_problem) = [F].
Proof.
  vm_compute. reflexivity.
Qed.

Example erasing_problem_anchors
  : problem_accessible_metas (normalise_problem erasing_problem) = [F].
Proof.
  vm_compute. reflexivity.
Qed.

Example revealing_problem_is_not_anchored
  : anchoredb revealing_problem = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example erasing_problem_is_not_anchored
  : anchoredb erasing_problem = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example revealing_problem_is_matching
  : matching_problemb revealing_problem = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example erasing_problem_is_matching
  : matching_problemb erasing_problem = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition erased_input : trm L_E :=
  App_trm (Lam_trm x A c) (@Con_trm L_E (flexible Y)).

Definition erased_input_typing : Typing Gamma erased_input A.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition erased_problem : problem :=
  [mk_equation Gamma A erased_input c erased_input_typing constant_target_typing].

Example erased_meta_occurs_in_raw_support
  : problem_metas erased_problem = [Y].
Proof.
  reflexivity.
Qed.

Example erased_meta_is_not_in_normalised_support
  : normalised_support erased_problem = [].
Proof.
  vm_compute. reflexivity.
Qed.

Example erased_meta_needs_no_anchor
  : anchoredb erased_problem = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition z' : name :=
  mk_name 2.

Definition Psi' : meta_context_data.
Proof.
  refine (@exist _ _ [(z, A); (z', A)] _). reflexivity.
Defined.

Definition X' : meta :=
  (3, (Psi', A)).

Definition repeated_input : trm L_E :=
  apps (@Con_trm L_E (flexible X')) [Var_trm x; Var_trm x].

Example repeated_actual_arguments_are_not_an_anchor
  : accessible_metas Gamma repeated_input = [].
Proof.
  vm_compute. reflexivity.
Qed.

Definition F' : meta :=
  (4, (Psi, (A -> A)%typ)).

Definition partial_input : trm L_E :=
  App_trm (@Con_trm L_E (flexible F')) (Var_trm x).

Definition partial_input_typing : Typing Gamma partial_input (A -> A)%typ.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition identity_target_typing : Typing Gamma (Lam_trm z A (Var_trm z)) (A -> A)%typ.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition function_problem : problem :=
  [mk_equation Gamma (A -> A)%typ partial_input (Lam_trm z A (Var_trm z)) partial_input_typing identity_target_typing].

Example partial_application_needs_eta_expansion
  : accessible_metas Gamma partial_input = [].
Proof.
  vm_compute. reflexivity.
Qed.

Example contextual_and_function_arguments_anchor
  : problem_accessible_metas (normalise_problem function_problem) = [F'].
Proof.
  vm_compute. reflexivity.
Qed.

Example normalised_function_problem_is_anchored
  : anchoredb function_problem = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition Psi'' : meta_context_data.
Proof.
  refine (@exist _ _ [(z, (A -> A)%typ)] _). reflexivity.
Defined.

Definition X'' : meta :=
  (5, (Psi'', A)).

Definition eta_argument_input : trm L_E :=
  App_trm (@Con_trm L_E (flexible X'')) (Lam_trm z A (App_trm (Var_trm x) (Var_trm z))).

Example eta_long_argument_is_recognised_as_variable
  : accessible_metas [(x, (A -> A)%typ)] eta_argument_input = [X''].
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUAnchorExamples.
