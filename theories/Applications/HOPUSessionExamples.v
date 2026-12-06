Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUSolver.
Require Import PnV.Applications.HOPUExamples.

Module HOPUSessionExamples.

Import ChurchStyleStlc1.
Import HOPUExamples.

#[local] Abbreviation meta := (HOPU.meta (L := L)).
#[local] Abbreviation kernel_answer := (HOPU.kernel_answer (L := L)).
#[local] Abbreviation session := (HOPUSession.session (L := L)).
#[local] Abbreviation problem := (HOPU.problem (L := L)).
#[local] Abbreviation assignment := (HOPU.assignment (L := L)).
#[local] Abbreviation extend := (HOPUSession.extend (L := L)).

(** These input metavariables share an identifier but have different types.
    Solving their pruning constraints separately creates the same private
    metavariable in both ordinary solver results. *)
Definition X : meta :=
  HOPU.closed_meta 2 (A -> A)%typ.

Definition X' : meta :=
  HOPU.closed_meta 2 (A -> A -> A)%typ.

Definition X'' : meta :=
  HOPU.closed_meta 3 A.

Definition E : HOPU.equation (L := HOPUExamples.L_E) :=
  equation [(x, A); (x', A)] (App_trm (flexible X) (Var_trm x)) (App_trm (flexible X) (Var_trm x')) A eq_refl eq_refl.

Definition E' : HOPU.equation (L := HOPUExamples.L_E) :=
  equation [(x, A); (x', A)] (App_trm (App_trm (flexible X') (Var_trm x)) (Var_trm x')) (App_trm (App_trm (flexible X') (Var_trm x')) (Var_trm x)) A eq_refl eq_refl.

Definition ordinary_support (X : meta) (answer : kernel_answer) : option (list meta) :=
  match answer with
  | HOPU.answer_solved sigma => Some (HOPU.metas (sigma X))
  | HOPU.answer_failed _ => None
  end.

Example independent_ordinary_results_collide
  : (ordinary_support X (HOPU.solve [E]), ordinary_support X' (HOPU.solve [E'])) = (Some [X''], Some [X'']).
Proof.
  vm_compute. reflexivity.
Qed.

Example first_session_succeeds
  : HOPUSession.is_solved (HOPUSession.solve [E]) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example second_session_succeeds
  : HOPUSession.is_solved (HOPUSession.solve [E']) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition s : session :=
  HOPUSession.get_session (HOPUSession.solve [E]) first_session_succeeds.

Definition s' : session :=
  HOPUSession.get_session (HOPUSession.solve [E']) second_session_succeeds.

Definition continue (answer : @HOPUSession.answer L) (Es : problem) : @HOPUSession.answer L :=
  match answer with
  | HOPUSession.solved s => HOPUSession.extend s Es
  | HOPUSession.failed reason => HOPUSession.failed reason
  end.

Definition independent_residuals (answer : @HOPUSession.answer L) : bool :=
  match answer with
  | HOPUSession.solved s =>
    match HOPU.metas (HOPUSession.assignment s X), HOPU.metas (HOPUSession.assignment s X') with
    | [X''], [X'''] => if HOPU.meta_hasEqDec X'' X''' then false else true
    | _, _ => false
    end
  | HOPUSession.failed _ => false
  end.

Definition different_constants : problem :=
  [equation [(x, A); (x', A)] (App_trm (flexible X) (Var_trm x)) c A eq_refl eq_refl; equation [(x, A); (x', A)] (App_trm (App_trm (flexible X') (Var_trm x)) (Var_trm x')) c' A eq_refl eq_refl].

Definition different_constants_satisfied (answer : @HOPUSession.answer L) : bool :=
  match answer with
  | HOPUSession.solved s => HOPU.convertibleb [] (HOPU.instantiate (HOPUSession.assignment s) (App_trm (flexible X) c)) c && HOPU.convertibleb [] (HOPU.instantiate (HOPUSession.assignment s) (App_trm (App_trm (flexible X') c) c)) c'
  | HOPUSession.failed _ => false
  end.

Definition incremental_answer : @HOPUSession.answer L :=
  HOPUSession.extend s [E'].

Example incremental_session_succeeds
  : HOPUSession.is_solved incremental_answer = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition s'' : session :=
  HOPUSession.get_session incremental_answer incremental_session_succeeds.

Example incremental_is_most_general
  : HOPU.most_general [E; E'] (HOPUSession.assignment s'').
Proof.
  eapply HOPUSession.solve_extend_most_general with (Es := [E]) (Es' := [E']) (s := s).
  - apply HOPUSession.get_session_spec.
  - apply HOPUSession.get_session_spec.
Qed.

Example incremental_solution_iff (sigma : assignment)
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.solves sigma [E; E'] <-> HOPU.factors_through (HOPU.problem_metas [E; E']) sigma (HOPUSession.assignment s'').
Proof.
  eapply HOPUSession.solve_extend_solution_iff with (Es := [E]) (Es' := [E']) (s := s).
  - apply HOPUSession.get_session_spec.
  - apply HOPUSession.get_session_spec.
  - exact TYPED.
Qed.

Example incremental_fresh_supply
  : HOPUSession.fresh s <= HOPUSession.fresh s''.
Proof.
  eapply HOPUSession.extend_fresh. apply HOPUSession.get_session_spec.
Qed.

Example incremental_residuals_are_independent
  : independent_residuals incremental_answer = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example incremental_residuals_accept_different_constants
  : different_constants_satisfied (continue incremental_answer different_constants) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition merged_answer : @HOPUSession.answer L :=
  HOPUSession.merge s s'.

Example merged_residuals_are_independent
  : independent_residuals merged_answer = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example merged_residuals_accept_different_constants
  : different_constants_satisfied (continue merged_answer different_constants) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition bind_constant : HOPU.equation (L := HOPUExamples.L_E) :=
  equation [(x, A)] (App_trm (flexible X) (Var_trm x)) c A eq_refl eq_refl.

Definition bind_shared : HOPU.equation (L := HOPUExamples.L_E) :=
  equation [] (flexible X'') c A eq_refl eq_refl.

Definition bind_shared' : HOPU.equation (L := HOPUExamples.L_E) :=
  equation [] (flexible X'') c' A eq_refl eq_refl.

Definition nonpattern_equation : HOPU.equation (L := HOPUExamples.L_E) :=
  equation [] (App_trm (flexible X) c) c A eq_refl eq_refl.

(** The new input uses exactly the private identifier of the first result.
    Rebinding that input must leave the old residual independent. *)
Definition colliding_input_answer : @HOPUSession.answer L :=
  HOPUSession.extend s [bind_constant; bind_shared'].

Definition colliding_input_satisfied (answer : @HOPUSession.answer L) : bool :=
  match answer with
  | HOPUSession.solved s => HOPU.convertibleb [] (HOPU.instantiate (HOPUSession.assignment s) (App_trm (flexible X) c)) c && HOPU.convertibleb [] (HOPUSession.assignment s X'') c'
  | HOPUSession.failed _ => false
  end.

Example colliding_input_is_kept_independent
  : colliding_input_satisfied colliding_input_answer = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** Normalisation erases this original metavariable. Its identifier must still
    be reserved before pruning allocates a private residual. *)
Definition beta_erased_equation : HOPU.equation (L := HOPUExamples.L_E) :=
  equation [] (App_trm (Lam_trm x A c) (flexible X'')) c A eq_refl eq_refl.

Definition beta_erased_answer : @HOPUSession.answer L :=
  HOPUSession.solve [beta_erased_equation; E].

Definition erased_input_reserved (answer : @HOPUSession.answer L) : bool :=
  match answer with
  | HOPUSession.solved s => negb (HOPU.meta_member X'' (HOPU.metas (HOPUSession.assignment s X)))
  | HOPUSession.failed _ => false
  end.

Example beta_erased_input_is_reserved
  : erased_input_reserved beta_erased_answer = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example beta_erased_input_remains_independent
  : colliding_input_satisfied (continue beta_erased_answer [bind_constant; bind_shared']) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example shared_input_is_not_renamed
  : continue (HOPUSession.solve [bind_shared]) [bind_shared'] = HOPUSession.failed HOPU.rigid_clash.
Proof.
  vm_compute. reflexivity.
Qed.

Definition merged_conflict : @HOPUSession.answer L :=
  match HOPUSession.solve [bind_shared], HOPUSession.solve [bind_shared'] with
  | HOPUSession.solved s, HOPUSession.solved s' => HOPUSession.merge s s'
  | _, _ => HOPUSession.failed HOPU.invalid_problem
  end.

Example merged_shared_input_is_not_renamed
  : merged_conflict = HOPUSession.failed HOPU.rigid_clash.
Proof.
  vm_compute. reflexivity.
Qed.

Example unsupported_input_is_distinct_from_clash
  : HOPUSession.solve [nonpattern_equation] = HOPUSession.failed HOPU.invalid_problem.
Proof.
  vm_compute. reflexivity.
Qed.

Example empty_session_succeeds
  : HOPUSession.is_solved (extend HOPUSession.empty []) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition assoc_left (a : @HOPUSession.answer L) (a' : @HOPUSession.answer L) : @HOPUSession.answer L -> @HOPUSession.answer L :=
  HOPUSession.merge_answers (HOPUSession.merge_answers a a').

Definition assoc_right (a : @HOPUSession.answer L) (a' : @HOPUSession.answer L) (a'' : @HOPUSession.answer L) : @HOPUSession.answer L :=
  HOPUSession.merge_answers a (HOPUSession.merge_answers a' a'').

Example private_assoc_constants
  : let a := HOPUSession.solved s in let a' := HOPUSession.solved s' in let a'' := HOPUSession.solve different_constants in different_constants_satisfied (assoc_left a a' a'') = true /\ different_constants_satisfied (assoc_right a a' a'') = true.
Proof.
  vm_compute. now split.
Qed.

(** The third session uses the private name of the first session as an
    original metavariable. Its value must be independent of the image of X. *)
Example private_original_assoc_constants
  : let a := HOPUSession.solved s in let a' := HOPUSession.solved s' in let a'' := HOPUSession.solve [bind_constant; bind_shared'] in colliding_input_satisfied (assoc_left a a' a'') = true /\ colliding_input_satisfied (assoc_right a a' a'') = true.
Proof.
  vm_compute. now split.
Qed.

Example shared_original_assoc_clash
  : let a := HOPUSession.solve [bind_shared] in let a' := HOPUSession.solved s in let a'' := HOPUSession.solve [bind_shared'] in assoc_left a a' a'' = HOPUSession.failed HOPU.rigid_clash /\ assoc_right a a' a'' = HOPUSession.failed HOPU.rigid_clash.
Proof.
  vm_compute. now split.
Qed.

Example unsupported_assoc_failure
  : let a := HOPUSession.solved s in let a' := HOPUSession.solved s' in let a'' := HOPUSession.solve [nonpattern_equation] in assoc_left a a' a'' = HOPUSession.failed HOPU.invalid_problem /\ assoc_right a a' a'' = HOPUSession.failed HOPU.invalid_problem.
Proof.
  vm_compute. now split.
Qed.

Example nonpattern_unsupported_from_empty
  : ~ HOPUSession.supported HOPUSession.empty [nonpattern_equation].
Proof.
  intros SUPPORTED. pose proof (SUPPORTED _ eq_refl) as PATTERNS.
  apply Forall_inv in PATTERNS. rewrite <- HOPU.equation_patternb_spec in PATTERNS. discriminate.
Qed.

(** Instantiating X with the constant function reduces the same equation to c = c. *)
Example bound_nonpattern_supported (s : session)
  (RUN : HOPUSession.solve [bind_constant] = HOPUSession.solved s)
  : HOPUSession.supported s [nonpattern_equation].
Proof.
  set (check := fun s' : session => maybe false (forallb HOPU.equation_patternb) (HOPU._instantiate_closed_problem_checked (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s' [nonpattern_equation])) [nonpattern_equation])).
  assert (PATTERN : match HOPUSession.solve [bind_constant] with HOPUSession.solved s' => check s' | HOPUSession.failed _ => false end = true) by now vm_compute.
  intros Es CHECK. rewrite RUN in PATTERN. unfold check in PATTERN. rewrite CHECK in PATTERN.
  change (forallb HOPU.equation_patternb Es = true) in PATTERN. rewrite forallb_forall in PATTERN.
  rewrite Forall_forall. intros E IN. rewrite <- HOPU.equation_patternb_spec. now apply PATTERN.
Qed.

Example unsupported_becomes_supported
  : HOPUSession.is_solved (continue (HOPUSession.solve [bind_constant]) [nonpattern_equation]) = true.
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUSessionExamples.

Module HOPUSessionContextualExamples.

Import ChurchStyleStlc1.
Import HOPUExamples.
Import HOPU.
Import HOPUSessionRenaming.

#[local] Abbreviation meta := (meta (L := L)).

Definition X : meta :=
  (1, (@exist _ _ [(x, A); (x', A)] eq_refl, (A -> A)%typ)).

Definition Gamma : ctx L_E :=
  [(x, A); (x', A); (x, (A -> A)%typ)].

Definition M : trm L_E :=
  App_trm (@Con_trm L_E (flexible X)) (Var_trm x).

Corollary source_typing
  : Typing Gamma M (A -> A -> A)%typ.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition M' : trm L_E :=
  instantiate (forward [] 5) M.

Definition forward_typing : Typing Gamma M' (A -> A -> A)%typ :=
  instantiate_typing (forward [] 5) Gamma M (A -> A -> A)%typ (forward_typed [] 5) source_typing.

Definition M'' : trm L_E :=
  instantiate (backward 5) M'.

Definition restored_typing : Typing Gamma M'' (A -> A -> A)%typ :=
  instantiate_typing (backward 5) Gamma M' (A -> A -> A)%typ (backward_typed 5) forward_typing.

Corollary private_roundtrip_normal_computes
  : alpha_equiv (NbE M'' restored_typing) (NbE M source_typing).
Proof.
  vm_compute. reflexivity.
Qed.

Corollary original_roundtrip_normal_computes
  : alpha_equiv (NbE (instantiate (backward 5) (instantiate (forward [X] 5) M)) (instantiate_typing (backward 5) Gamma (instantiate (forward [X] 5) M) (A -> A -> A)%typ (backward_typed 5) (instantiate_typing (forward [X] 5) Gamma M (A -> A -> A)%typ (forward_typed [X] 5) source_typing))) (NbE M source_typing).
Proof.
  vm_compute. reflexivity.
Qed.

Corollary private_namespace_computes
  : metas M' = [reindex_meta 6 X].
Proof.
  vm_compute. reflexivity.
Qed.

Corollary restored_namespace_computes
  : metas M'' = [X].
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUSessionContextualExamples.

Module HOPUSessionDeferredExamples.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUExamples.
Import HOPUDeferredExamples.

Corollary session_reprocessing_solves
  : maybe false (fun Es => match HOPUSession.solve Es with HOPUSession.solved s => check_solution reprocessing_problem (HOPUSessionCore.assignment s) | HOPUSession.failed _ => false end) (prepare reprocessing_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary session_erasing_binding_preserves_unconstrained_meta
  : maybe false (fun Es => match HOPUSession.solve Es with HOPUSession.solved s => check_solution erasing_problem (HOPUSessionCore.assignment s) && maybe false equation_equalb (checked_equation [(z, A)] (HOPUSessionCore.assignment s X') (identity_assignment X')) | HOPUSession.failed _ => false end) (prepare erasing_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

End HOPUSessionDeferredExamples.

Module HOPUSessionAnchoredExamples.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUExamples.
Import HOPUDeferredExamples.
Import HOPUAnchoredExamples.

#[local] Abbreviation assignment := (HOPU.assignment (L := L)).

Corollary session_rigid_anchor_reprocessing_solves
  : maybe false (fun Es => match HOPUSession.solve Es with HOPUSession.solved s => check_solution accessible_problem (HOPUSessionCore.assignment s) | HOPUSession.failed _ => false end) (prepare accessible_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary session_lambda_anchor_reprocessing_solves
  : maybe false (fun Es => match HOPUSession.solve Es with HOPUSession.solved s => check_solution lambda_anchor_problem (HOPUSessionCore.assignment s) | HOPUSession.failed _ => false end) (prepare lambda_anchor_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary session_anchored_failure_is_a_clash
  : maybe false (fun Es => match HOPUSession.solve Es with HOPUSession.failed rigid_clash => true | _ => false end) (prepare inconsistent_problem) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Lemma session_accessible_problem_cannot_return_invalid
  : HOPUSession.solve (equations accessible_problem) ≠ HOPUSession.failed invalid_problem.
Proof.
  apply HOPUSession.extend_anchored_no_invalid; [exact HOPUSession.empty_valid | ].
  apply HOPUSession.supported_anchoredb_spec. vm_compute. reflexivity.
Qed.

Lemma session_accessible_problem_complete (sigma : assignment)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma (equations accessible_problem))
  : exists s, HOPUSession.solve (equations accessible_problem) = HOPUSession.solved s /\ HOPU.most_general (equations accessible_problem) (HOPUSessionCore.assignment s).
Proof.
  apply HOPUSession.extend_anchored_complete with (s := HOPUSession.empty) (Es := equations accessible_problem) (sigma := sigma); [exact HOPUSession.empty_valid | | exact TYPED | exact SOLVES].
  apply HOPUSession.supported_anchoredb_spec. vm_compute. reflexivity.
Qed.

Lemma session_anchored_inconsistent_problem_has_no_solution
  : forall sigma : assignment, HOPU.assignment_typed sigma -> ~ HOPU.solves sigma (equations inconsistent_problem).
Proof.
  apply HOPUSession.extend_anchored_failure with (s := HOPUSession.empty) (Es := equations inconsistent_problem) (reason := rigid_clash).
  - exact HOPUSession.empty_valid.
  - apply HOPUSession.supported_anchoredb_spec. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

End HOPUSessionAnchoredExamples.
