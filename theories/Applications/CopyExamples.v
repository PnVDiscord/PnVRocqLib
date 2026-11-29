Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUSolver.
Require Import PnV.System.Copy.
Require Import PnV.System.CopySolver.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.System.FolExternal.
Require Import PnV.System.FolFramework.
Require Import PnV.Applications.FolFrameworkExamples.

(** Examples of the copy kernel: the textbook untyped lambda calculus and
    capture-avoiding FOL substitution. *)

Module CopyExamples.

Import ChurchStyleStlc1.
Import HOPU.
Import Copy.
Import CopySolver.

(** The textbook object language: [kind tm type], [app : tm -> tm -> tm],
    [abs : (tm -> tm) -> tm]. *)
Variant tm_constant : Set :=
  | app_symbol
  | abs_symbol.

#[global]
Instance tm_constant_hasEqDec
  : hasEqDec tm_constant.
Proof.
  red. decide equality.
Defined.

Definition tm : StlcLang.typ unit :=
  StlcLang.bty unit tt.

Definition L_tm : language :=
  {|
    StlcLang.basic_types := unit;
    StlcLang.constants := tm_constant;
    StlcLang.signature := fun c : tm_constant =>
      match c with
      | app_symbol => (tm -> tm -> tm)%typ
      | abs_symbol => ((tm -> tm) -> tm)%typ
      end;
    StlcLang.basic_types_hasEqDec := unit_hasEqDec;
    StlcLang.constants_hasEqDec := tm_constant_hasEqDec
  |}.

Definition L_E : language :=
  extended_language (L := L_tm).

Definition app (M : trm L_E) : trm L_E -> trm L_E :=
  App_trm (App_trm (@Con_trm L_E (@external L_tm app_symbol)) M).

Definition abs (x : name) (M : trm L_E) : trm L_E :=
  App_trm (@Con_trm L_E (@external L_tm abs_symbol)) (@Lam_trm L_E x tm M).

Definition x : name :=
  mk_name 0.

Definition y : name :=
  mk_name 1.

Definition z : name :=
  mk_name 2.

(** The query metavariable [?P] of a closed query. *)
Definition P_closed : meta (L := L_tm) :=
  (0, (empty_meta_context, tm)).

(** The query metavariable of a query under the eigenvariable [y]. *)
Definition Psi_y : meta_context_data (L := L_tm) :=
  @exist _ _ [(y, tm)] eq_refl.

Definition P_y : meta (L := L_tm) :=
  (0, (Psi_y, tm)).

Definition answer_at (X : meta (L := L_tm)) (result : option (HOPUSessionCore.session (L := L_tm))) : option (trm L_E) :=
  option_map (fun s : HOPUSessionCore.session (L := L_tm) => HOPUSessionCore.assignment s X) result.

(** The answer is compared with the expected term up to beta-eta. *)
Definition answer_equalb (Gamma : ctx L_E) (X : meta (L := L_tm)) (expected : trm L_E) (result : option (HOPUSessionCore.session (L := L_tm))) : bool :=
  match answer_at X result with
  | Some M => convertibleb Gamma M expected
  | None => false
  end.

Definition succeeds (result : option (HOPUSessionCore.session (L := L_tm))) : bool :=
  match result with
  | Some _ => true
  | None => false
  end.

(** [copy (abs x\ app x x) ?P] copies a closed term to itself. *)
Example closed_copy
  : answer_equalb [] P_closed (abs x (app (Var_trm x) (Var_trm x))) (copy_run_infer (L := L_tm) [] (identity_assumptions []) (abs x (app (Var_trm x) (Var_trm x))) (occurrence P_closed [])) = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** [subst (x\ app x x) (abs y\ y) ?P] gives [app (abs y\ y) (abs y\ y)]. *)
Example textbook_subst
  : answer_equalb [] P_closed (app (abs y (Var_trm y)) (abs y (Var_trm y))) (copy_run_infer (L := L_tm) [(x, tm)] [(x, abs y (Var_trm y))] (app (Var_trm x) (Var_trm x)) (occurrence P_closed [])) = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** [pi y\ subst (x\ abs z\ app x z) y ?P]: the bound [z] is renamed, nothing is captured. *)
Example no_capture
  : answer_equalb [(y, tm)] P_y (abs z (app (Var_trm y) (Var_trm z))) (copy_run_infer (L := L_tm) [(x, tm); (y, tm)] [(x, Var_trm y); (y, Var_trm y)] (abs z (app (Var_trm x) (Var_trm z))) (occurrence P_y [(y, tm)])) = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** The answer [y] cannot escape into a query metavariable declared outside [pi y\]. *)
Example scope_escape
  : succeeds (copy_run_infer (L := L_tm) [(x, tm); (y, tm)] [(x, Var_trm y)] (Var_trm x) (occurrence P_closed [])) = false.
Proof.
  vm_compute. reflexivity.
Qed.

(** A free variable without an assumption has no copy. *)
Example missing_assumption
  : succeeds (copy_run_infer (L := L_tm) [(x, tm)] [] (Var_trm x) (occurrence P_closed [])) = false.
Proof.
  vm_compute. reflexivity.
Qed.

(** Checking mode: a ground output is accepted up to alpha and rejected otherwise. *)
Example checking_alpha
  : succeeds (copy_run_infer (L := L_tm) [] [] (abs x (app (Var_trm x) (Var_trm x))) (abs y (app (Var_trm y) (Var_trm y)))) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example checking_clash
  : succeeds (copy_run_infer (L := L_tm) [] [] (abs x (app (Var_trm x) (Var_trm x))) (abs y (Var_trm y))) = false.
Proof.
  vm_compute. reflexivity.
Qed.

(** Copying arguments before unifying the head also supports functional replacements. *)
Example higher_order_substitution
  : (answer_equalb [] P_closed (abs y (Var_trm y)) (copy_run_infer (L := L_tm) [(x, ((tm -> tm) -> tm)%typ)] [(x, @Lam_trm L_E z (tm -> tm)%typ (App_trm (Var_trm z) (abs y (Var_trm y))))] (App_trm (Var_trm x) (@Lam_trm L_E y tm (Var_trm y))) (occurrence P_closed []))) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary _copy_dec_scoped
  : scoped (L := L_E) [(x, tm)] (Var_trm x).
Proof.
  intros x' IN. exact IN.
Qed.

Lemma _copy_dec_assumptions
  : assumptions_scoped (L := L_E) [(x, tm)] [(x, abs y (Var_trm y))].
Proof.
  econs.
  - split; [now left | ]. intros x' IN. vm_compute in IN. contradiction.
  - econs.
Qed.

(** A single substitution is also decided directly by the copy specification. *)
Example copy_subst1_decides
  : (if copy_dec (L := L_E) [(x, tm)] [(x, abs y (Var_trm y))] (Var_trm x) (abs z (Var_trm z)) _copy_dec_scoped _copy_dec_assumptions _copy_dec_scoped then true else false) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary _copy_closed_lambda
  : scoped (L := L_E) [] (@Lam_trm L_E x tm (Var_trm x)).
Proof.
  intros x' IN. vm_compute in IN. contradiction.
Qed.

Corollary _copy_empty_assumptions
  : assumptions_scoped (L := L_E) [] [].
Proof.
  econs.
Qed.

(** A free output name cannot become an eigenvariable under a binder. *)
Example copy_rejects_capture
  : (if copy_dec (L := L_E) [] [] (@Lam_trm L_E x tm (Var_trm x)) (@Lam_trm L_E y tm (Var_trm z)) _copy_closed_lambda _copy_empty_assumptions _copy_closed_lambda then true else false) = false.
Proof.
  vm_compute. reflexivity.
Qed.

(** The FOL language has a unary function. Substitution under a quantifier must
    rename its binder because the replacement contains that binder's name. *)
#[local] Abbreviation L_H' := (ExternalSyntax.fol_hoas (V := vocabulary_of FolFrameworkExamples.L')).
#[local] Abbreviation L_E' := (extended_language (L := L_H')).

Definition fol_input : InternalSyntax.frm FolFrameworkExamples.L' :=
  InternalSyntax.All_frm 1 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (FolFrameworkExamples.f (InternalSyntax.Var_trm 1))).

Definition fol_replacement : InternalSyntax.trm FolFrameworkExamples.L' :=
  FolFrameworkExamples.f (InternalSyntax.Var_trm 1).

Definition fol_expected : InternalSyntax.frm FolFrameworkExamples.L' :=
  InternalSyntax.All_frm 2 (InternalSyntax.Eqn_frm fol_replacement (FolFrameworkExamples.f (InternalSyntax.Var_trm 2))).

Definition fol_context : ctx L_E' :=
  [(mk_name 1, FolViewer.trm_type (L := FolFrameworkExamples.L'))].

Definition fol_meta_context : meta_context_data (L := L_H') :=
  @exist _ _ fol_context eq_refl.

Definition fol_query : meta (L := L_H') :=
  (0, (fol_meta_context, FolViewer.frm_type (L := FolFrameworkExamples.L'))).

Definition fol_result : option (HOPUSessionCore.session (L := L_H')) :=
  copy_run_infer (L := L_H') ((mk_name 0, FolViewer.trm_type (L := FolFrameworkExamples.L')) :: fol_context) ((mk_name 0, embed (FolViewer.encode_trm fol_replacement)) :: identity_assumptions (map fst fol_context)) (embed (FolViewer.encode_frm fol_input)) (occurrence fol_query fol_context).

Example fol_substitution_avoids_capture
  : maybe false (fun s => convertibleb fol_context (HOPUSessionCore.assignment s fol_query) (embed (FolViewer.encode_frm fol_expected))) fol_result = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** These examples use the production FOL interface and its Hilbert bridge. *)
Example fol_substitute_capture
  : FolCopy.substitute 0 fol_replacement fol_input = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst fol_expected).
Proof.
  vm_compute. reflexivity.
Qed.

Example fol_substitute_self
  : FolCopy.substitute (L := FolFrameworkExamples.L') 0 (InternalSyntax.Var_trm 0) (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 1)) = Some (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 1)).
Proof.
  vm_compute. reflexivity.
Qed.

Example fol_substitute_contains_variable
  : FolCopy.substitute (L := FolFrameworkExamples.L') 0 (FolFrameworkExamples.f (InternalSyntax.Var_trm 0)) (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 1)) = Some (InternalSyntax.Eqn_frm (FolFrameworkExamples.f (InternalSyntax.Var_trm 0)) (InternalSyntax.Var_trm 1)).
Proof.
  vm_compute. reflexivity.
Qed.

Example fol_substitute_alpha
  : FolCopy.substitute 0 fol_replacement fol_input = FolCopy.substitute 0 fol_replacement (InternalSyntax.All_frm 5 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (FolFrameworkExamples.f (InternalSyntax.Var_trm 5)))).
Proof.
  vm_compute. reflexivity.
Qed.

Definition fol_nested_input : InternalSyntax.frm FolFrameworkExamples.L' :=
  InternalSyntax.All_frm 1 (InternalSyntax.All_frm 2 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (FolFrameworkExamples.f (InternalSyntax.Var_trm 2)))).

Definition fol_nested_expected : InternalSyntax.frm FolFrameworkExamples.L' :=
  InternalSyntax.All_frm 3 (InternalSyntax.All_frm 4 (InternalSyntax.Eqn_frm fol_replacement (FolFrameworkExamples.f (InternalSyntax.Var_trm 4)))).

Example fol_substitute_nested
  : FolCopy.substitute 0 fol_replacement fol_nested_input = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst fol_nested_expected).
Proof.
  vm_compute. reflexivity.
Qed.

Example fol_substitute_proves (Gamma : ensemble (InternalSyntax.frm FolFrameworkExamples.L'))
  (PROVE : proves Gamma (InternalSyntax.All_frm 0 fol_input))
  : proves Gamma fol_expected.
Proof.
  eapply proves_alpha_proves with (p := InternalSyntax.subst_frm InternalSyntax.nil_subst fol_expected).
  - eapply FolCopy.proves_all_elim with (x := 0) (p := fol_input) (t := fol_replacement); [exact PROVE | ].
    vm_compute. reflexivity.
  - apply InternalSyntax.subst_nil_frm. intros x' FREE. reflexivity.
Qed.

(** Matching determines the instantiation terms, including under binders. *)
Example fol_match_unused_binder
  : FolSolver.formula_arguments (L := FolFrameworkExamples.L') (InternalSyntax.All_frm 0 (InternalSyntax.All_frm 1 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 1) (InternalSyntax.Var_trm 1)))) (InternalSyntax.Eqn_frm fol_replacement fol_replacement) = Some [InternalSyntax.Var_trm 0; fol_replacement].
Proof.
  vm_compute. reflexivity.
Qed.

Example fol_match_repeated_binder
  : FolSolver.formula_arguments (L := FolFrameworkExamples.L') (InternalSyntax.All_frm 0 (InternalSyntax.All_frm 0 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 0)))) (InternalSyntax.Eqn_frm fol_replacement fol_replacement) = Some [InternalSyntax.Var_trm 0; fol_replacement].
Proof.
  vm_compute. reflexivity.
Qed.

Example fol_match_renamed_binder
  : FolSolver.formula_arguments (L := FolFrameworkExamples.L') (InternalSyntax.All_frm 0 (InternalSyntax.Imp_frm (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 0)) (InternalSyntax.All_frm 1 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 1))))) (InternalSyntax.All_frm 5 (InternalSyntax.Eqn_frm fol_replacement (InternalSyntax.Var_trm 5))) = Some [fol_replacement].
Proof.
  vm_compute. reflexivity.
Qed.

Example fol_match_free_binder_name
  : FolSolver.formula_arguments (L := FolFrameworkExamples.L') (InternalSyntax.All_frm 0 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 1))) (InternalSyntax.Eqn_frm (FolFrameworkExamples.f (InternalSyntax.Var_trm 0)) (InternalSyntax.Var_trm 1)) = Some [FolFrameworkExamples.f (InternalSyntax.Var_trm 0)].
Proof.
  vm_compute. reflexivity.
Qed.

Example fol_match_rejects_fixed_variable
  : FolSolver.formula_arguments (L := FolFrameworkExamples.L') (InternalSyntax.All_frm 0 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 1))) (InternalSyntax.Eqn_frm (FolFrameworkExamples.f (InternalSyntax.Var_trm 3)) (InternalSyntax.Var_trm 2)) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Import FolSolver.

Example fol_apply_self_scope (Gamma : ensemble (InternalSyntax.frm FolFrameworkExamples.L'))
  (PROVE : proves Gamma (InternalSyntax.All_frm 0 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 0))))
  : proves Gamma (InternalSyntax.Eqn_frm (FolFrameworkExamples.f (InternalSyntax.Var_trm 0)) (FolFrameworkExamples.f (InternalSyntax.Var_trm 0))).
Proof.
  fol_apply PROVE.
Qed.

Example fol_specialize_capture (Gamma : ensemble (InternalSyntax.frm FolFrameworkExamples.L'))
  (PROVE : proves Gamma (InternalSyntax.All_frm 0 fol_input))
  : proves Gamma fol_expected.
Proof.
  fol_specialize PROVE with [fol_replacement] as INSTANCE.
  fol_apply INSTANCE.
Qed.

Example fol_apply_repeated_scope (Gamma : ensemble (InternalSyntax.frm FolFrameworkExamples.L'))
  (PROVE : proves Gamma (InternalSyntax.All_frm 0 (InternalSyntax.All_frm 0 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 0)))))
  : proves Gamma (InternalSyntax.Eqn_frm fol_replacement fol_replacement).
Proof.
  fol_apply PROVE.
Qed.

Example fol_apply_partial (Gamma : ensemble (InternalSyntax.frm FolFrameworkExamples.L'))
  (PROVE : proves Gamma (InternalSyntax.All_frm 0 (InternalSyntax.All_frm 1 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 1)))))
  : proves Gamma (InternalSyntax.All_frm 1 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 2) (InternalSyntax.Var_trm 1))).
Proof.
  fol_apply PROVE.
Qed.

Example fol_apply_implication (Gamma : ensemble (InternalSyntax.frm FolFrameworkExamples.L'))
  (PROVE : proves Gamma (InternalSyntax.All_frm 0 (InternalSyntax.Imp_frm (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 1)) (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 2)))))
  : proves Gamma (InternalSyntax.Imp_frm (InternalSyntax.Eqn_frm (FolFrameworkExamples.f (InternalSyntax.Var_trm 3)) (InternalSyntax.Var_trm 1)) (InternalSyntax.Eqn_frm (FolFrameworkExamples.f (InternalSyntax.Var_trm 3)) (InternalSyntax.Var_trm 2))).
Proof.
  fol_apply PROVE.
Qed.

End CopyExamples.
