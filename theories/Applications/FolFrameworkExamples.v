Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUSolver.
Require Import PnV.System.FolFramework.

Module FolFrameworkExamples.

Import ChurchStyleStlc1.
Import FolSyntaxNotations.

#[local] Open Scope math_scope.
#[local] Infix "\in" := E.In.

Definition L : InternalSyntax.language :=
  {|
    InternalSyntax.function_symbols := Empty_set;
    InternalSyntax.constant_symbols := Empty_set;
    InternalSyntax.relation_symbols := Empty_set;
    InternalSyntax.function_arity_table := @Empty_set_rect _;
    InternalSyntax.relation_arity_table := @Empty_set_rect _;
    InternalSyntax.function_arity_gt_0 := @Empty_set_rect _;
    InternalSyntax.relation_arity_gt_0 := @Empty_set_rect _;
  |}.

Section OPEN_FORMULAE.

#[local] Abbreviation variable_context := (FolViewer.variable_context (L := L)).
#[local] Abbreviation trm_type := (FolViewer.trm_type (L := L)).
#[local] Abbreviation frm_type := (FolViewer.frm_type (L := L)).
#[local] Abbreviation schema := (AxiomSchema.schema (L := L)).
#[local] Abbreviation schema_language := (AxiomSchema.schema_language (L := L)).
#[local] Abbreviation symbol := (AxiomSchema.symbol (L := L)).

#[local]
Coercion named_trm (nm : name) : InternalSyntax.trm L :=
  InternalSyntax.Var_trm (named_var nm).

Definition L_H : language :=
  ExternalSyntax.fol_hoas (V := vocabulary_of L).

Definition x : ivar' L :=
  named_var "x"%name.

Definition p : InternalSyntax.frm L :=
  \( "x" = "x" \).

Definition covers : FolViewer.covers (variable_context [x]) (InternalSyntax.fvs_frm p).
Proof.
  intros x' IN. assert (EQ : x' = x).
  { change (x = x' \/ x = x' \/ False) in IN. intuition congruence. }
  subst x'. econs 1; reflexivity.
Defined.

(** Both the schema and its target contain the free variable x. The predicate
    metavariable receives that variable as an explicit argument. *)
Definition X : HOPU.meta (L := L_H) :=
  HOPU.closed_meta 0 (trm_type -> frm_type)%typ.

Definition p_schema : schema [x].
Proof.
  refine {| AxiomSchema.schema_body := App_trm (@Con_trm schema_language (HOPU.flexible X)) (AxiomSchema.var x); AxiomSchema.schema_condition := fun _ => True |}.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example open_predicate_matching_succeeds
  : HOPU.answer_is_solved (AxiomSchema.match_formula [x] p_schema p covers) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition inferred_assignment : HOPU.assignment (L := L_H) :=
  HOPU.answer_assignment (AxiomSchema.match_formula [x] p_schema p covers) open_predicate_matching_succeeds.

Definition predicate : trm schema_language :=
  @Lam_trm schema_language "x"%name trm_type (AxiomSchema.eq (AxiomSchema.var x) (AxiomSchema.var x)).

Example inferred_predicate_is_closed_abstraction
  : alpha_equiv (inferred_assignment X) predicate.
Proof.
  assert (CHECK : (if alpha_equiv_dec (inferred_assignment X) predicate then true else false) = true).
  { vm_compute. reflexivity. }
  destruct (alpha_equiv_dec (inferred_assignment X) predicate); [assumption | discriminate].
Qed.

Example inferred_assignment_is_closed (X' : HOPU.meta (L := L_H)) (x' : name)
  : is_free_in x' (@lams schema_language (HOPU.meta_context X') (inferred_assignment X')) = false.
Proof.
  assert (RUN : AxiomSchema.match_formula [x] p_schema p covers = HOPU.answer_solved inferred_assignment).
  { apply HOPU.answer_assignment_spec. }
  obtain [TYPED SOLVES GENERAL] with RUN by AxiomSchema.match_formula_most_general.
  exact (HOPU.assignment_typed_closed inferred_assignment TYPED X' x').
Qed.

Example open_predicate_is_instance
  : AxiomSchema.instance_of [x] p_schema p.
Proof.
  eapply AxiomSchema.match_formula_sound with (COVERS := covers) (sigma := inferred_assignment).
  - exact I.
  - apply HOPU.answer_assignment_spec.
Qed.

Example ground_open_formula_matches
  : HOPU.answer_is_solved (AxiomSchema.match_formula [x] (AxiomSchema.of_formula_in [x] p covers) p covers) = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** A nullary predicate has no argument through which it can depend on x.
    Its assignment must be closed, so matching cannot capture the free x. *)
Definition X' : HOPU.meta (L := L_H) :=
  HOPU.closed_meta 1 frm_type.

Definition p'_schema : schema [x].
Proof.
  refine {| AxiomSchema.schema_body := @Con_trm schema_language (HOPU.flexible X'); AxiomSchema.schema_condition := fun _ => True |}.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example nullary_predicate_cannot_capture_free_variable
  : AxiomSchema.match_formula [x] p'_schema p covers = HOPU.answer_failed (HOPU.scope_escape "x"%name).
Proof.
  vm_compute. reflexivity.
Qed.

(** The decoder and matcher both interpret contradiction through its defining
    formula, even though the schema uses the dedicated external symbol. *)
Definition p_bot : InternalSyntax.frm L :=
  InternalSyntax.Bot_frm.

Definition bot_covers : FolViewer.covers (variable_context []) (InternalSyntax.fvs_frm p_bot).
Proof.
  intros x' IN. vm_compute in IN. contradiction.
Defined.

Corollary opaque_bot_typing
  : Typing [] (symbol ExternalSyntax.Contradiction_symbol) frm_type.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Qed.

Definition bot_schema : schema [].
Proof.
  refine {| AxiomSchema.schema_body := AxiomSchema.symbol ExternalSyntax.Contradiction_symbol; AxiomSchema.schema_condition := fun _ => True |}.
  exact opaque_bot_typing.
Defined.

Example bot_instance
  : AxiomSchema.instance_of [] bot_schema p_bot.
Proof.
  eapply AxiomSchema.instance_of_intro with (sigma := HOPU.identity_assignment) (TYPED := HOPU.identity_assignment_typed).
  - exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

Example bot_matching_succeeds
  : HOPU.answer_is_solved (AxiomSchema.match_formula [] bot_schema p_bot bot_covers) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example instance_implies_matching
  : exists sigma, AxiomSchema.match_formula [] bot_schema p_bot bot_covers = HOPU.answer_solved sigma.
Proof.
  assert (PATTERN : AxiomSchema.matching_patternb [] bot_schema = true).
  { vm_compute. reflexivity. }
  pose proof bot_covers as COVERS.
  pose proof bot_instance as INSTANCE.
  obtain (sigma & RUN & GENERAL) with COVERS PATTERN INSTANCE by AxiomSchema.match_formula_complete.
  now exists sigma.
Qed.

Variant derived_connective : Set :=
  | conjunction
  | disjunction
  | biconditional
  | existential.

Definition derived_body (c : derived_connective) : trm schema_language :=
  let M := AxiomSchema.symbol ExternalSyntax.Contradiction_symbol in
  match c with
  | conjunction => App_trm (App_trm (AxiomSchema.symbol ExternalSyntax.Conjunction_symbol) M) M
  | disjunction => App_trm (App_trm (AxiomSchema.symbol ExternalSyntax.Disjunction_symbol) M) M
  | biconditional => App_trm (App_trm (AxiomSchema.symbol ExternalSyntax.Biconditional_symbol) M) M
  | existential => App_trm (AxiomSchema.symbol ExternalSyntax.ExistentialQuantifier_symbol) predicate
  end.

Definition derived_target (c : derived_connective) : InternalSyntax.frm L :=
  match c with
  | conjunction => InternalSyntax.Con_frm p_bot p_bot
  | disjunction => InternalSyntax.Dis_frm p_bot p_bot
  | biconditional => InternalSyntax.Iff_frm p_bot p_bot
  | existential => InternalSyntax.Exs_frm x p
  end.

Definition derived_schema (c : derived_connective) : schema [].
Proof.
  refine {| AxiomSchema.schema_body := derived_body c; AxiomSchema.schema_condition := fun _ => True |}.
  apply TypeInfer_eq_Some_elim. destruct c; reflexivity.
Defined.

Definition derived_covers (c : derived_connective) : FolViewer.covers (variable_context []) (InternalSyntax.fvs_frm (derived_target c)).
Proof.
  destruct c; intros x' IN; vm_compute in IN; contradiction.
Defined.

Example derived_instance (c : derived_connective)
  : AxiomSchema.instance_of [] (derived_schema c) (derived_target c).
Proof.
  destruct c.
  all: eapply AxiomSchema.instance_of_intro with (sigma := HOPU.identity_assignment) (TYPED := HOPU.identity_assignment_typed); [exact I | | ].
  all: try (vm_compute; reflexivity).
  apply InternalSyntax.alpha_equiv_if_subst_nil_eq. vm_compute. reflexivity.
Qed.

Example derived_matching_succeeds (c : derived_connective)
  : HOPU.answer_is_solved (AxiomSchema.match_formula [] (derived_schema c) (derived_target c) (derived_covers c)) = true.
Proof.
  destruct c; vm_compute; reflexivity.
Qed.

End OPEN_FORMULAE.

(** A language with a unary function and a constant exercises equality of
    compound terms, including an equality mixing a name and a compound term. *)
Definition L' : InternalSyntax.language :=
  {|
    InternalSyntax.function_symbols := unit;
    InternalSyntax.constant_symbols := unit;
    InternalSyntax.relation_symbols := Empty_set;
    InternalSyntax.function_arity_table := fun _ : unit => 1;
    InternalSyntax.relation_arity_table := @Empty_set_rect _;
    InternalSyntax.function_arity_gt_0 := fun _ : unit => Nat.lt_0_succ 0;
    InternalSyntax.relation_arity_gt_0 := @Empty_set_rect _;
  |}.

#[local]
Coercion named_trm' (nm : name) : InternalSyntax.trm L' :=
  InternalSyntax.Var_trm (named_var nm).

Definition x' : ivar' L' :=
  named_var "x"%name.

Definition f (t : InternalSyntax.trm L') : InternalSyntax.trm L' :=
  @InternalSyntax.Fun_trm L' tt (InternalSyntax.S_trms 0 t InternalSyntax.O_trms).

Definition c : InternalSyntax.trm L' :=
  @InternalSyntax.Con_trm L' tt.

Definition p' : InternalSyntax.frm L' :=
  \( ∀ "x", f "x" = c ∧ "x" = f c ∧ x' = c \).

#[local] Abbreviation L_E' := (AxiomSchema.schema_language (L := L')).

#[local]
Coercion named_hoas_trm (nm : name) : trm L_E' :=
  AxiomSchema.var (named_var nm).

Definition f' (M : trm L_E') : trm L_E' :=
  App_trm (AxiomSchema.symbol (@ExternalSyntax.Function_symbol (vocabulary_of L') tt)) (App_trm (App_trm (AxiomSchema.symbol (ExternalSyntax.Cons_symbol 0)) M) (AxiomSchema.symbol ExternalSyntax.Nil_symbol)).

Definition c' : trm L_E' :=
  AxiomSchema.symbol (@ExternalSyntax.Constant_symbol (vocabulary_of L') tt).

Definition p''_schema : AxiomSchema.schema (L := L') [].
Proof.
  refine {| AxiomSchema.schema_body := \( ∀ "x", f' "x" = c' ∧ "x" = f' c' ∧ AxiomSchema.var x' = c' \); AxiomSchema.schema_condition := fun _ => True |}.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example compound_equality_encoding
  : p''_schema.(AxiomSchema.schema_body) = HOPU.embed (FolViewer.encode_frm p').
Proof.
  reflexivity.
Qed.

Definition covers' : FolViewer.covers (FolViewer.variable_context (L := L') []) (InternalSyntax.fvs_frm p').
Proof.
  intros x' IN. vm_compute in IN. contradiction.
Defined.

Example compound_equality_matching_succeeds
  : HOPU.answer_is_solved (AxiomSchema.match_formula [] p''_schema p' covers') = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example compound_equality_is_instance
  : AxiomSchema.instance_of [] p''_schema p'.
Proof.
  eapply AxiomSchema.match_formula_sound with (COVERS := covers') (sigma := HOPU.answer_assignment _ compound_equality_matching_succeeds).
  - exact I.
  - apply HOPU.answer_assignment_spec.
Qed.

Section COMPUTED_INSTANCES.

#[local] Abbreviation schema := (AxiomSchema.schema (L := L)).
#[local] Abbreviation trm_type := (FolViewer.trm_type (L := L)).

Definition false_schema : schema [] :=
  AxiomSchema.mk_schema [] bot_schema.(AxiomSchema.schema_body) bot_schema.(AxiomSchema.schema_typing) (fun _ => False).

Definition false_condition_checker : AxiomSchema.condition_checker [] false_schema.
Proof.
  refine {| AxiomSchema.conditionb := fun _ => false |}.
  intros theta TYPED. simpl. split; [discriminate | contradiction].
Defined.

Example false_condition_is_rejected
  : AxiomSchema.check_instance [] false_schema false_condition_checker [] p_bot = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example false_condition_body_would_match
  : AxiomSchema.check_instance_result [] false_schema [] p_bot = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example ill_typed_image_is_rejected
  : AxiomSchema.check_instance_result [x] p'_schema [(X', AxiomSchema.var x)] p = false.
Proof.
  vm_compute. reflexivity.
Qed.

Definition conditional_schema (P : Prop) : schema [] :=
  AxiomSchema.mk_schema [] bot_schema.(AxiomSchema.schema_body) bot_schema.(AxiomSchema.schema_typing) (fun _ => P).

Lemma arbitrary_condition_instance (P : Prop)
  (CONDITION : P)
  : AxiomSchema.instance_of [] (conditional_schema P) p_bot.
Proof.
  apply AxiomSchema.instance_of_by_computation_with_condition with (theta := []).
  - exact CONDITION.
  - vm_compute. reflexivity.
Qed.

Definition erased_meta : HOPU.meta (L := L_H) :=
  HOPU.closed_meta 2 trm_type.

Definition erasing_schema : schema [].
Proof.
  refine {| AxiomSchema.schema_body := App_trm (Lam_trm "u"%name trm_type bot_schema.(AxiomSchema.schema_body)) (Con_trm (HOPU.flexible erased_meta)); AxiomSchema.schema_condition := fun _ => True |}.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example erased_meta_needs_no_ground_image
  : AxiomSchema.check_instance_result [] erasing_schema [] p_bot = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example erasing_schema_instance
  : AxiomSchema.instance_of [] erasing_schema p_bot.
Proof.
  apply AxiomSchema.instance_of_by_computation_with_condition with (theta := []).
  - exact I.
  - vm_compute. reflexivity.
Qed.

End COMPUTED_INSTANCES.

Import AxiomSchema.
Import SchemaTheory.

Section REFLECTED_EXAMPLES.

#[local] Abbreviation schema := (AxiomSchema.schema (L := L)).
#[local] Abbreviation trm_type := (FolViewer.trm_type (L := L)).
#[local] Abbreviation frm_type := (FolViewer.frm_type (L := L)).
#[local] Abbreviation schema_context := (AxiomSchema.schema_context (L := L)).

#[local]
Instance bot_condition : automatic_condition [] bot_schema.
Proof.
  apply automatic_condition_true. intros sigma. exact I.
Defined.

Example find_bot
  : match find_instance [] bot_schema bot_condition.(automatic_checker) p_bot bot_covers with instance_found _ => true | _ => false end = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example reflected_bot : instance_of [] bot_schema p_bot.
Proof.
  schema_instance bot_schema.
Qed.

Example reflected_arbitrary_condition (P : Prop)
  (CONDITION : P)
  : instance_of [] (conditional_schema P) p_bot.
Proof.
  schema_instance (conditional_schema P). exact CONDITION.
Qed.

#[local]
Instance predicate_condition : automatic_condition [x] p_schema.
Proof.
  apply automatic_condition_true. intros sigma. exact I.
Defined.

Variant example_schemata : forall ws : list (ivar' L), ensemble (schema ws) :=
  | example_schema_member : example_schemata [x] p_schema.

Example reflected_axiom
  : InternalSyntax.close_ivars p [x] \in FolTheory.ofTheory (SchemaTheory.theory example_schemata).
Proof.
  schema_axiom p_schema (ws := [x]).
Qed.

Example reflected_closed_proof
  : proves (FolTheory.ofTheory (SchemaTheory.theory example_schemata)) (InternalSyntax.close_ivars p [x]).
Proof.
  schema_proves p_schema (ws := [x]).
Qed.

Example reflected_open_proof
  : proves (FolTheory.ofTheory (SchemaTheory.theory example_schemata)) p.
Proof.
  schema_proves p_schema (ws := [x]).
Qed.

Example reflected_alpha_axiom
  : InternalSyntax.All_frm 0 (InternalSyntax.Eqn_frm (InternalSyntax.Var_trm 0) (InternalSyntax.Var_trm 0)) \in FolTheory.ofTheory (SchemaTheory.theory example_schemata).
Proof.
  schema_axiom p_schema (ws := [x]).
Qed.

Corollary bot_anchored
  : matching_anchoredb [] bot_schema = true.
Proof.
  reflexivity.
Qed.

Corollary predicate_anchored
  : matching_anchoredb [x] p_schema = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example decision_accepts_closed_instance
  : (if instance_of_dec [] bot_schema bot_condition p_bot bot_anchored then true else false) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example decision_rejects_uncovered_target
  : (if instance_of_dec [] bot_schema bot_condition p bot_anchored then true else false) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example decision_accepts_open_instance
  : (if instance_of_dec [x] p_schema predicate_condition p predicate_anchored then true else false) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example condition_failure_is_preserved
  : find_instance [] false_schema false_condition_checker p_bot bot_covers = instance_condition_failed [].
Proof.
  vm_compute. reflexivity.
Qed.

Variant bot_schemata : forall ws : list (ivar' L), ensemble (schema ws) :=
  | bot_schema_member : bot_schemata [] bot_schema.

Example reflected_axiom_without_parameters
  : p_bot \in FolTheory.ofTheory (SchemaTheory.theory bot_schemata).
Proof.
  schema_axiom bot_schema (ws := []).
Qed.

Example reflected_proof_without_parameters
  : proves (FolTheory.ofTheory (SchemaTheory.theory bot_schemata)) p_bot.
Proof.
  schema_proves bot_schema (ws := []).
Qed.

Definition example_theory : FolTheory.Theory L :=
  SchemaTheory.theory example_schemata.

Example reflected_axiom_through_theory_definition
  : InternalSyntax.close_ivars p [x] \in FolTheory.ofTheory example_theory.
Proof.
  schema_axiom p_schema (ws := [x]).
Qed.

Example reflected_open_proof_through_theory_definition
  : proves (FolTheory.ofTheory example_theory) p.
Proof.
  schema_proves p_schema (ws := [x]).
Qed.

(** Direct contextual substitution can rename binders while expanding symbols.
    The public expansion law therefore relates typed terms by beta-eta equality. *)
#[local] Abbreviation L_E := (AxiomSchema.schema_language (L := L)).

Definition contextual_context : HOPU.meta_context_data (L := L_H) :=
  @exist _ _ [("u"%name, trm_type)] eq_refl.

Definition X'' : HOPU.meta (L := L_H) :=
  (3, (contextual_context, frm_type)).

Definition contextual_bot_body : trm L_E :=
  App_trm (@Con_trm L_E (HOPU.flexible X'')) (AxiomSchema.var x).

Definition contextual_bot_body_typing : Typing (schema_context [x]) contextual_bot_body frm_type.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition contextual_bot_assignment : HOPU.assignment (L := L_H) :=
  HOPU.single_assignment X'' (AxiomSchema.symbol ExternalSyntax.Contradiction_symbol).

Definition contextual_bot_assignment_typed : HOPU.assignment_typed contextual_bot_assignment.
Proof.
  apply HOPU.single_assignment_typed. apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example contextual_expansion_is_not_raw_equality
  : ~ (FolCanonical.expand (HOPU.instantiate contextual_bot_assignment contextual_bot_body) = HOPU.instantiate (FolCanonical.expand_assignment contextual_bot_assignment) (FolCanonical.expand contextual_bot_body)).
Proof.
  intros EQ.
  pose proof (f_equal (fun M : trm L_E => match M with App_trm _ (App_trm _ (Lam_trm z _ _)) => z | _ => mk_name 0 end) EQ) as NAMES.
  vm_compute in NAMES. discriminate NAMES.
Qed.

Example contextual_expansion_betaeta
  : @equality L_E (schema_context [x]) (FolCanonical.expand (HOPU.instantiate contextual_bot_assignment contextual_bot_body)) (HOPU.instantiate (FolCanonical.expand_assignment contextual_bot_assignment) (FolCanonical.expand contextual_bot_body)) frm_type.
Proof.
  apply FolCanonical.expand_instantiate; [exact contextual_bot_assignment_typed | exact contextual_bot_body_typing].
Qed.

(** This condition inspects a beta-redex in the original image. Normalizing an
    image does not justify replacing the witness used by an arbitrary condition. *)
Definition raw_bot_image : trm L_E :=
  App_trm (Lam_trm "u"%name frm_type (AxiomSchema.symbol ExternalSyntax.Contradiction_symbol)) (AxiomSchema.symbol ExternalSyntax.Contradiction_symbol).

Definition raw_bot_assignment : HOPU.assignment (L := L_H) :=
  HOPU.single_assignment X'' raw_bot_image.

Definition raw_bot_assignment_typed : HOPU.assignment_typed raw_bot_assignment.
Proof.
  apply HOPU.single_assignment_typed. apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition raw_bot_condition (sigma : HOPU.assignment (L := L_H)) : Prop :=
  HOPUSolver.is_lambdab (fst (HOPU.spine (sigma X''))) = true.

Definition contextual_raw_schema : schema [x] :=
  AxiomSchema.mk_schema [x] contextual_bot_body contextual_bot_body_typing raw_bot_condition.

Example normalized_image_does_not_preserve_raw_condition
  : ~ raw_bot_condition (ExternalSchema.normal_assignment raw_bot_assignment raw_bot_assignment_typed).
Proof.
  vm_compute. discriminate.
Qed.

Example contextual_raw_condition_instance
  : AxiomSchema.instance_of [x] contextual_raw_schema p_bot.
Proof.
  apply AxiomSchema.instance_of_by_computation_with_condition with (theta := [(X'', raw_bot_image)]).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Example contextual_raw_condition_same_witness
  : exists N : trm L_E, contextual_raw_schema.(AxiomSchema.schema_condition) raw_bot_assignment /\ HOPU.Instantiates (ExternalSchema.normal_assignment raw_bot_assignment raw_bot_assignment_typed) contextual_bot_body N /\ @equality L_E (schema_context [x]) (HOPU.instantiate raw_bot_assignment contextual_bot_body) N frm_type.
Proof.
  exists (HOPU.instantiate (ExternalSchema.normal_assignment raw_bot_assignment raw_bot_assignment_typed) contextual_bot_body). splits.
  - vm_compute. reflexivity.
  - apply HOPU.Instantiates_total.
  - apply ExternalSchema.instantiate_normal_assignment. exact contextual_bot_body_typing.
Qed.

End REFLECTED_EXAMPLES.

End FolFrameworkExamples.
