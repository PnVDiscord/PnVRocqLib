Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Math.ThN.
Require Import PnV.Prelude.X.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.FolFramework.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUInvariants.
Require Import PnV.System.HOPUSolver.

Module ZfcFramework.

#[local] Open Scope math_scope.
Import InternalSyntax.
Import ListNotations.
Import AxiomSchema.
Import SchemaTheory.

#[local] Infix "\in" := E.In.
Export FolSyntaxNotations.

Infix "⊢" := HilbertFol.proves : type_scope.

Variant relation_symbols : Set :=
  | sym_In.

(** The first-order language of sets has binary membership and logical equality. *)
Definition L_in : InternalSyntax.language :=
  {|
    InternalSyntax.function_symbols := Empty_set;
    InternalSyntax.constant_symbols := Empty_set;
    InternalSyntax.relation_symbols := relation_symbols;
    InternalSyntax.function_arity_table := @Empty_set_rect _;
    InternalSyntax.relation_arity_table := fun _ : relation_symbols => 2;
    InternalSyntax.function_arity_gt_0 := @Empty_set_rect _;
    InternalSyntax.relation_arity_gt_0 := fun _ : relation_symbols => Nat.lt_0_succ 1;
  |}.

#[global]
Instance relation_symbols_hasEqDec
  : hasEqDec relation_symbols.
Proof.
  red. decide equality.
Defined.

#[global]
Instance function_symbols_hasEqDec
  : hasEqDec L_in.(InternalSyntax.function_symbols).
Proof.
  intros [].
Defined.

#[global]
Instance constant_symbols_hasEqDec
  : hasEqDec L_in.(InternalSyntax.constant_symbols).
Proof.
  intros [].
Defined.

#[local] Abbreviation formula := (frm L_in).

#[local]
Coercion named_trm (nm : name) : InternalSyntax.trm L_in :=
  InternalSyntax.Var_trm (named_var nm).

#[local] Bind Scope math_scope with formula.

Class hasMembership (F : Type) : Type :=
  member (x : ivar' L_in) (x' : ivar' L_in) : F.

#[global] Arguments member {F} {_} x x'.
#[global] Hint Mode hasMembership + : typeclass_instances.

#[global]
Instance formula_hasMembership : hasMembership formula :=
  fun x : ivar' L_in => fun x' : ivar' L_in => @Rel_frm L_in sym_In (S_trms 1 (Var_trm x) (S_trms 0 (Var_trm x') O_trms)).

Notation "x ∈ y" := (member x%name y%name) (in custom math_mode at level 2, no associativity) : math_scope.

Definition extensionality : formula :=
  \( ∀ "x", ∀ "y", (∀ "z", "z" ∈ "x" ↔ "z" ∈ "y") → "x" = "y" \).

Definition empty : formula :=
  \( ∃ "x", ∀ "y", ¬ ("y" ∈ "x") \).

Definition pairing : formula :=
  \( ∀ "x", ∀ "y", ∃ "z", ∀ "w", "w" ∈ "z" ↔ "w" = "x" ∨ "w" = "y" \).

Definition union : formula :=
  \( ∀ "x", ∃ "y", ∀ "z", "z" ∈ "y" ↔ (∃ "w", "w" ∈ "x" ∧ "z" ∈ "w") \).

Definition powerset : formula :=
  \( ∀ "x", ∃ "y", ∀ "z", "z" ∈ "y" ↔ (∀ "w", "w" ∈ "z" → "w" ∈ "x") \).

Definition infinity : formula :=
  \( ∃ "x", (∃ "y", "y" ∈ "x" ∧ (∀ "z", ¬ ("z" ∈ "y"))) ∧ (∀ "y", "y" ∈ "x" → (∃ "z", "z" ∈ "x" ∧ (∀ "w", "w" ∈ "z" ↔ "w" ∈ "y" ∨ "w" = "y"))) \).

Definition foundation : formula :=
  \( ∀ "x", (∃ "y", "y" ∈ "x") → (∃ "y", "y" ∈ "x" ∧ (∀ "z", ¬ ("z" ∈ "x" ∧ "z" ∈ "y"))) \).

Definition nonempty_family (x : ivar' L_in) : formula :=
  \( ∀ "y", "y" ∈ x → (∃ "z", "z" ∈ "y") \).

Definition disjoint_family (x : ivar' L_in) : formula :=
  \( ∀ "y", ∀ "z", "y" ∈ x ∧ "z" ∈ x ∧ ¬ ("y" = "z") → (∀ "w", ¬ ("w" ∈ "y" ∧ "w" ∈ "z")) \).

Definition choice_subset (x : ivar' L_in) (x' : ivar' L_in) : formula :=
  \( ∀ "z", "z" ∈ x' → (∃ "w", "w" ∈ x ∧ "z" ∈ "w") \).

Definition choice_unique (x : ivar' L_in) (x' : ivar' L_in) : formula :=
  \( ∀ "z", "z" ∈ x → (∃ "w", "w" ∈ "z" ∧ "w" ∈ x' ∧ (∀ "u", "u" ∈ "z" ∧ "u" ∈ x' → "u" = "w")) \).

Definition choice : formula :=
  \( ∀ "x", nonempty_family (named_var "x") ∧ disjoint_family (named_var "x") → (∃ "y", choice_subset (named_var "x") (named_var "y") ∧ choice_unique (named_var "x") (named_var "y")) \).

Variant ordinary_axiom : Set :=
  | extensionality_axiom
  | empty_axiom
  | pairing_axiom
  | union_axiom
  | powerset_axiom
  | infinity_axiom
  | foundation_axiom
  | choice_axiom.

Definition ordinary_formula (a : ordinary_axiom) : formula :=
  match a with
  | extensionality_axiom => extensionality
  | empty_axiom => empty
  | pairing_axiom => pairing
  | union_axiom => union
  | powerset_axiom => powerset
  | infinity_axiom => infinity
  | foundation_axiom => foundation
  | choice_axiom => choice
  end.

Corollary ordinary_formula_closed (a : ordinary_axiom)
  : fvs_frm (ordinary_formula a) = [].
Proof.
  destruct a; reflexivity.
Qed.

Definition ordinary_formula_covers (a : ordinary_axiom) : FolViewer.covers (L := L_in) [] (fvs_frm (ordinary_formula a)).
Proof.
  intros x IN. rewrite ordinary_formula_closed in IN. contradiction.
Defined.

Definition ordinary_schema (a : ordinary_axiom) : AxiomSchema.schema (L := L_in) [] :=
  AxiomSchema.of_formula_in [] (ordinary_formula a) (ordinary_formula_covers a).

Corollary ordinary_schema_instance (a : ordinary_axiom)
  : AxiomSchema.instance_of [] (ordinary_schema a) (ordinary_formula a).
Proof.
  eapply AxiomSchema.instance_of_intro with (sigma := HOPU.identity_assignment) (TYPED := HOPU.identity_assignment_typed); [exact I | apply AxiomSchema.instantiate_of_formula_in | ].
  apply InternalSyntax.subst_nil_frm. intros x FREE. reflexivity.
Qed.

Import ChurchStyleStlc1.
Import ExternalSyntax.

#[local] Abbreviation L_H := (fol_hoas (V := vocabulary_of L_in)).
#[local] Abbreviation L_E := (AxiomSchema.schema_language (L := L_in)).

Definition term : Type :=
  trm L_E.

#[local]
Coercion named_hoas_trm (nm : name) : trm L_E :=
  AxiomSchema.var (named_var nm).

Definition individual_type : typ L_E :=
  FolViewer.trm_type (L := L_in).

Definition formula_type : typ L_E :=
  FolViewer.frm_type (L := L_in).

#[local] Abbreviation var := (AxiomSchema.var (L := L_in)).
#[local] Abbreviation symbol := (AxiomSchema.symbol (L := L_in)).
#[local] Abbreviation eq := (AxiomSchema.eq (L := L_in)).

Definition mem (M : term) (M' : term) : term :=
  App_trm (symbol (Relation_symbol (V := vocabulary_of L_in) sym_In)) (App_trm (App_trm (symbol (Cons_symbol 1)) M) (App_trm (App_trm (symbol (Cons_symbol 0)) M') (symbol Nil_symbol))).

#[global]
Instance schema_hasMembership : hasMembership term :=
  fun x : ivar' L_in => fun x' : ivar' L_in => mem (var x) (var x').

(** Formal parameters and occurrences share the same deduplicated list.
    The generated binders lie outside the original parameter list. *)
Definition bound_name (ws : list (ivar' L_in)) (n : nat) : ivar' L_in :=
  S (ThN.maxs ws) + n.

Corollary bound_name_fresh (ws : list (ivar' L_in)) (n : nat)
  : ~ In (bound_name ws n) ws.
Proof.
  intros IN. obtain LE with IN by in_maxs_ge. unfold bound_name in LE. lia.
Qed.

Corollary bound_name_injective (ws : list (ivar' L_in)) (n : nat) (n' : nat)
  (EQ : bound_name ws n = bound_name ws n')
  : n = n'.
Proof.
  unfold bound_name in EQ. lia.
Qed.

Lemma parameter_arguments_nodup (ws : list (ivar' L_in)) (ns : list nat)
  (DISTINCT : NoDup ns)
  : NoDup (SchemaTheory.parameter_vars ws ++ map (bound_name ws) ns).
Proof.
  apply NoDup_app.
  - apply SchemaTheory.parameter_vars_nodup.
  - apply NoDup_map_inj; [exact DISTINCT | ]. intros n n' IN IN' EQ. now apply bound_name_injective with (ws := ws).
  - intros x IN IN'. rewrite SchemaTheory.in_parameter_vars in IN. rewrite in_map_iff in IN'.
    destruct IN' as (n & EQ & IN'). subst x. exact (bound_name_fresh ws n IN).
Qed.

Definition separation_arguments (ws : list (ivar' L_in)) (x : ivar' L_in) (a : ivar' L_in) : list (ivar' L_in) :=
  SchemaTheory.parameter_vars ws ++ [x; a].

Definition replacement_arguments (ws : list (ivar' L_in)) (x : ivar' L_in) (y : ivar' L_in) (a : ivar' L_in) : list (ivar' L_in) :=
  SchemaTheory.parameter_vars ws ++ [x; y; a].

Definition named_context : list (ivar' L_in) -> ctx L_E :=
  AxiomSchema.schema_context (L := L_in).

Lemma named_context_nodup (xs : list (ivar' L_in))
  (DISTINCT : NoDup xs)
  : NoDup (map fst (named_context xs)).
Proof.
  unfold named_context, AxiomSchema.schema_context, FolViewer.variable_context. rewrite map_map.
  apply NoDup_map_inj; [exact DISTINCT | ]. intros x x' IN IN' EQ. now injection EQ.
Qed.

Corollary separation_context_nodup (ws : list (ivar' L_in))
  : NoDup (map fst (named_context (separation_arguments ws (bound_name ws 2) (bound_name ws 0)))).
Proof.
  apply named_context_nodup. apply parameter_arguments_nodup with (ns := [2; 0]). repeat econs; simpl; intuition congruence.
Qed.

Corollary replacement_context_nodup (ws : list (ivar' L_in))
  : NoDup (map fst (named_context (replacement_arguments ws (bound_name ws 2) (bound_name ws 3) (bound_name ws 0)))).
Proof.
  apply named_context_nodup. apply parameter_arguments_nodup with (ns := [2; 3; 0]). repeat econs; simpl; intuition congruence.
Qed.

Definition separation_meta (ws : list (ivar' L_in)) : HOPU.meta (L := L_H) :=
  (0, (@HOPU.meta_context_of_nodup L_H (named_context (separation_arguments ws (bound_name ws 2) (bound_name ws 0))) (separation_context_nodup ws), formula_type)).

Definition replacement_meta (ws : list (ivar' L_in)) : HOPU.meta (L := L_H) :=
  (1, (@HOPU.meta_context_of_nodup L_H (named_context (replacement_arguments ws (bound_name ws 2) (bound_name ws 3) (bound_name ws 0))) (replacement_context_nodup ws), formula_type)).

Definition predicate (X : HOPU.meta (L := L_H)) (xs : list (ivar' L_in)) : term :=
  HOPU.apps (@Con_trm L_E (HOPU.flexible X)) (map var xs).

Definition separation_body (ws : list (ivar' L_in)) : term :=
  let a := bound_name ws 0 in let b := bound_name ws 1 in let x := bound_name ws 2 in \( ∀ a, ∃ b, ∀ x, x ∈ b ↔ x ∈ a ∧ predicate (separation_meta ws) (separation_arguments ws x a) \).

Definition replacement_functional (ws : list (ivar' L_in)) (a : ivar' L_in) : term :=
  let x := bound_name ws 2 in let y := bound_name ws 3 in let z := bound_name ws 4 in \( ∀ x, x ∈ a → (∃ y, predicate (replacement_meta ws) (replacement_arguments ws x y a) ∧ (∀ z, predicate (replacement_meta ws) (replacement_arguments ws x z a) → eq (var z) (var y))) \).

Definition replacement_image (ws : list (ivar' L_in)) (a : ivar' L_in) : term :=
  let b := bound_name ws 1 in let x := bound_name ws 2 in let y := bound_name ws 3 in \( ∃ b, ∀ y, y ∈ b ↔ (∃ x, x ∈ a ∧ predicate (replacement_meta ws) (replacement_arguments ws x y a)) \).

Definition replacement_body (ws : list (ivar' L_in)) : term :=
  let a := bound_name ws 0 in \( ∀ a, replacement_functional ws a → replacement_image ws a \).

Lemma var_typing (xs : list nat) (x : nat)
  (IN : In x xs)
  : Typing (named_context xs) (var x) individual_type.
Proof.
  apply Var_typ. eapply Lookup_from_lookup_eq.
  unfold named_context, AxiomSchema.schema_context, FolViewer.variable_context. induction xs as [ | x' xs IH]; [contradiction | ].
  simpl. destruct (B.decide (mk_name x = mk_name x')) as [EQ | NE].
  - reflexivity.
  - destruct IN as [EQ | IN]; [now subst x' | ]. now apply IH.
Defined.

Corollary symbol_typing (xs : list nat) (c : fol_symbols (V := vocabulary_of L_in))
  : Typing (named_context xs) (symbol c) (fol_signature c).
Proof.
  exact (@Con_typ L_E (named_context xs) (@HOPU.external L_H c)).
Defined.

Lemma mem_typing (xs : list nat) (M : term) (M' : term)
  (T : Typing (named_context xs) M individual_type)
  (T' : Typing (named_context xs) M' individual_type)
  : Typing (named_context xs) (mem M M') formula_type.
Proof.
  eapply App_typ; [exact (symbol_typing xs (@Relation_symbol (vocabulary_of L_in) sym_In)) | ].
  eapply App_typ.
  - eapply App_typ; [exact (symbol_typing xs (@Cons_symbol (vocabulary_of L_in) 1)) | exact T].
  - eapply App_typ.
    + eapply App_typ; [exact (symbol_typing xs (@Cons_symbol (vocabulary_of L_in) 0)) | exact T'].
    + exact (symbol_typing xs (@Nil_symbol (vocabulary_of L_in))).
Defined.

Corollary eq_typing (xs : list nat) (M : term) (M' : term)
  (T : Typing (named_context xs) M individual_type)
  (T' : Typing (named_context xs) M' individual_type)
  : Typing (named_context xs) (eq M M') formula_type.
Proof.
  eapply App_typ; [ | exact T']. eapply App_typ; [exact (symbol_typing xs (@Equality_symbol (vocabulary_of L_in))) | exact T].
Defined.

Corollary neg_typing (xs : list nat) (M : term)
  (T : Typing (named_context xs) M formula_type)
  : Typing (named_context xs) (neg M) formula_type.
Proof.
  eapply App_typ; [exact (symbol_typing xs (@Negation_symbol (vocabulary_of L_in))) | exact T].
Defined.

Corollary imp_typing (xs : list nat) (M : term) (M' : term)
  (T : Typing (named_context xs) M formula_type)
  (T' : Typing (named_context xs) M' formula_type)
  : Typing (named_context xs) (imp M M') formula_type.
Proof.
  eapply App_typ; [ | exact T']. eapply App_typ; [exact (symbol_typing xs (@Implication_symbol (vocabulary_of L_in))) | exact T].
Defined.

Corollary conj_typing (xs : list nat) (M : term) (M' : term)
  (T : Typing (named_context xs) M formula_type)
  (T' : Typing (named_context xs) M' formula_type)
  : Typing (named_context xs) (conj M M') formula_type.
Proof.
  apply neg_typing. apply imp_typing; [exact T | now apply neg_typing].
Defined.

Corollary iff_typing (xs : list nat) (M : term) (M' : term)
  (T : Typing (named_context xs) M formula_type)
  (T' : Typing (named_context xs) M' formula_type)
  : Typing (named_context xs) (iff M M') formula_type.
Proof.
  apply conj_typing; apply imp_typing; assumption.
Defined.

Corollary all_typing (xs : list nat) (x : nat) (M : term)
  (T : Typing (named_context (x :: xs)) M formula_type)
  : Typing (named_context xs) (all x M) formula_type.
Proof.
  eapply App_typ; [exact (symbol_typing xs (@UniversalQuantifier_symbol (vocabulary_of L_in))) | ]. exact (@Lam_typ L_E (named_context xs) (mk_name x) M individual_type formula_type T).
Defined.

Corollary exs_typing (xs : list nat) (x : nat) (M : term)
  (T : Typing (named_context (x :: xs)) M formula_type)
  : Typing (named_context xs) (exs x M) formula_type.
Proof.
  apply neg_typing. apply all_typing. now apply neg_typing.
Defined.

Lemma predicate_apply_typing (xs : list nat) (xs' : list nat) (M : term)
  (T : Typing (named_context xs) M (arrows (map (fun _ : nat => individual_type) xs') formula_type))
  (SCOPE : incl xs' xs)
  : Typing (named_context xs) (HOPU.apps M (map var xs')) formula_type.
Proof.
  revert M T. induction xs' as [ | x xs' IH]; intros M T; simpl in T |- *; [exact T | ].
  apply IH.
  - intros x' IN. apply SCOPE. now right.
  - eapply App_typ; [exact T | ]. apply var_typing. apply SCOPE. now left.
Defined.

Corollary predicate_typing (xs : list nat) (xs' : list nat) (X : HOPU.meta (L := L_H))
  (TYPE : HOPU.meta_signature X = arrows (map (fun _ : nat => individual_type) xs') formula_type)
  (SCOPE : incl xs' xs)
  : Typing (named_context xs) (predicate X xs') formula_type.
Proof.
  apply predicate_apply_typing; [ | exact SCOPE]. rewrite <- TYPE. exact (@Con_typ L_E (named_context xs) (@HOPU.flexible L_H X)).
Defined.

Corollary separation_signature (ws : list (ivar' L_in))
  : HOPU.meta_signature (separation_meta ws) = arrows (map (fun _ : nat => individual_type) (separation_arguments ws (bound_name ws 2) (bound_name ws 0))) formula_type.
Proof.
  unfold HOPU.meta_signature, separation_meta, HOPU.meta_context, HOPU.meta_type, HOPU.meta_context_of_nodup, named_context, AxiomSchema.schema_context, FolViewer.variable_context. simpl. now rewrite map_map.
Qed.

Lemma replacement_signature (ws : list (ivar' L_in)) (y : ivar' L_in)
  : HOPU.meta_signature (replacement_meta ws) = arrows (map (fun _ : nat => individual_type) (replacement_arguments ws (bound_name ws 2) y (bound_name ws 0))) formula_type.
Proof.
  unfold HOPU.meta_signature, replacement_meta, HOPU.meta_context, HOPU.meta_type, HOPU.meta_context_of_nodup, named_context, AxiomSchema.schema_context, FolViewer.variable_context. simpl. rewrite map_map.
  unfold replacement_arguments. repeat rewrite map_app. reflexivity.
Qed.

Lemma parameter_scope (ws : list (ivar' L_in)) (xs : list (ivar' L_in)) (zs : list (ivar' L_in))
  (PARAMS : incl ws xs)
  (BOUND : incl zs xs)
  : incl (SchemaTheory.parameter_vars ws ++ zs) xs.
Proof.
  intros x IN. rewrite in_app_iff in IN. destruct IN as [IN | IN].
  - apply PARAMS. now rewrite <- SchemaTheory.in_parameter_vars.
  - now apply BOUND.
Qed.

Lemma separation_body_typing (ws : list (ivar' L_in))
  : Typing (named_context ws) (separation_body ws) formula_type.
Proof.
  unfold separation_body. apply all_typing. apply exs_typing. apply all_typing. apply iff_typing.
  - apply mem_typing; apply var_typing; simpl; tauto.
  - apply conj_typing.
    + apply mem_typing; apply var_typing; simpl; tauto.
    + apply predicate_typing; [apply separation_signature | ]. apply parameter_scope.
      * intros x IN. simpl. tauto.
      * intros x IN. simpl in IN |- *. tauto.
Defined.

Lemma replacement_body_typing (ws : list (ivar' L_in))
  : Typing (named_context ws) (replacement_body ws) formula_type.
Proof.
  unfold replacement_body. apply all_typing. apply imp_typing.
  - unfold replacement_functional. apply all_typing. apply imp_typing.
    + apply mem_typing; apply var_typing; simpl; tauto.
    + apply exs_typing. apply conj_typing.
      * apply predicate_typing; [apply replacement_signature | ]. apply parameter_scope.
        { intros x IN. simpl. tauto. }
        { intros x IN. simpl in IN |- *. tauto. }
      * apply all_typing. apply imp_typing.
        { apply predicate_typing; [apply replacement_signature | ]. apply parameter_scope.
          - intros x IN. simpl. tauto.
          - intros x IN. simpl in IN |- *. tauto.
        }
        { apply eq_typing; apply var_typing; simpl; tauto. }
  - unfold replacement_image. apply exs_typing. apply all_typing. apply iff_typing.
    + apply mem_typing; apply var_typing; simpl; tauto.
    + apply exs_typing. apply conj_typing.
      * apply mem_typing; apply var_typing; simpl; tauto.
      * apply predicate_typing; [apply replacement_signature | ]. apply parameter_scope.
        { intros x IN. simpl. tauto. }
        { intros x IN. simpl in IN |- *. tauto. }
Defined.

Definition separation_schema (ws : list (ivar' L_in)) : AxiomSchema.schema (L := L_in) ws :=
  @AxiomSchema.mk_schema L_in _ _ _ ws (separation_body ws) (separation_body_typing ws) (fun _ => True).

Definition replacement_schema (ws : list (ivar' L_in)) : AxiomSchema.schema (L := L_in) ws :=
  @AxiomSchema.mk_schema L_in _ _ _ ws (replacement_body ws) (replacement_body_typing ws) (fun _ => True).

#[global]
Instance ordinary_automatic_condition (a : ordinary_axiom) : AxiomSchema.automatic_condition [] (ordinary_schema a).
Proof.
  apply AxiomSchema.automatic_condition_true. intros sigma. exact I.
Defined.

#[global]
Instance separation_automatic_condition (ws : list (ivar' L_in)) : AxiomSchema.automatic_condition ws (separation_schema ws).
Proof.
  apply AxiomSchema.automatic_condition_true. intros sigma. exact I.
Defined.

#[global]
Instance replacement_automatic_condition (ws : list (ivar' L_in)) : AxiomSchema.automatic_condition ws (replacement_schema ws).
Proof.
  apply AxiomSchema.automatic_condition_true. intros sigma. exact I.
Defined.

Definition body_pattern (xs : list nat) : term -> Prop :=
  @HOPU.pattern L_E HOPU.is_flexible_symbol (named_context xs) (map mk_name xs).

Corollary var_pattern (xs : list nat) (x : nat)
  : body_pattern xs (var x).
Proof.
  econs. econs 1.
Qed.

Corollary unary_pattern (xs : list nat) (c : fol_symbols (V := vocabulary_of L_in)) (M : term)
  (PATTERN : body_pattern xs M)
  : body_pattern xs (App_trm (symbol c) M).
Proof.
  destruct PATTERN as [v SHAPE]. econs. eapply HOPU.pattern_shape_RigidApp; [ | exact SHAPE]. now econs 2.
Qed.

Lemma binary_pattern (xs : list nat) (c : fol_symbols (V := vocabulary_of L_in)) (M : term) (M' : term)
  (PATTERN : body_pattern xs M)
  (PATTERN' : body_pattern xs M')
  : body_pattern xs (App_trm (App_trm (symbol c) M) M').
Proof.
  destruct PATTERN as [v SHAPE]. destruct PATTERN' as [v' SHAPE'].
  econs. eapply HOPU.pattern_shape_RigidApp; [ | exact SHAPE'].
  eapply HOPU.pattern_shape_RigidApp; [ | exact SHAPE]. now econs 2.
Qed.

Lemma mem_pattern (xs : list nat) (M : term) (M' : term)
  (PATTERN : body_pattern xs M)
  (PATTERN' : body_pattern xs M')
  : body_pattern xs (mem M M').
Proof.
  apply unary_pattern. apply binary_pattern; [exact PATTERN | ].
  apply binary_pattern; [exact PATTERN' | ]. econs. now econs 2.
Qed.

Corollary eq_pattern (xs : list nat) (M : term) (M' : term)
  (PATTERN : body_pattern xs M)
  (PATTERN' : body_pattern xs M')
  : body_pattern xs (eq M M').
Proof.
  apply binary_pattern; assumption.
Qed.

Corollary neg_pattern (xs : list nat) (M : term)
  (PATTERN : body_pattern xs M)
  : body_pattern xs (neg M).
Proof.
  apply unary_pattern. exact PATTERN.
Qed.

Corollary imp_pattern (xs : list nat) (M : term) (M' : term)
  (PATTERN : body_pattern xs M)
  (PATTERN' : body_pattern xs M')
  : body_pattern xs (imp M M').
Proof.
  apply binary_pattern; assumption.
Qed.

Corollary conj_pattern (xs : list nat) (M : term) (M' : term)
  (PATTERN : body_pattern xs M)
  (PATTERN' : body_pattern xs M')
  : body_pattern xs (conj M M').
Proof.
  apply neg_pattern. apply imp_pattern; [exact PATTERN | now apply neg_pattern].
Qed.

Corollary iff_pattern (xs : list nat) (M : term) (M' : term)
  (PATTERN : body_pattern xs M)
  (PATTERN' : body_pattern xs M')
  : body_pattern xs (iff M M').
Proof.
  apply conj_pattern; apply imp_pattern; assumption.
Qed.

Corollary all_pattern (xs : list nat) (x : nat) (M : term)
  (PATTERN : body_pattern (x :: xs) M)
  : body_pattern xs (all x M).
Proof.
  apply unary_pattern. destruct PATTERN as [v SHAPE]. econs. eapply HOPU.pattern_shape_Lam. exact SHAPE.
Qed.

Corollary exs_pattern (xs : list nat) (x : nat) (M : term)
  (PATTERN : body_pattern (x :: xs) M)
  : body_pattern xs (exs x M).
Proof.
  apply neg_pattern. apply all_pattern. now apply neg_pattern.
Qed.

Lemma predicate_pattern (xs : list nat) (xs' : list nat) (X : HOPU.meta (L := L_H))
  (TYPE : HOPU.meta_signature X = arrows (map (fun _ : nat => individual_type) xs') formula_type)
  (SCOPE : incl xs' xs)
  (DISTINCT : NoDup xs')
  : body_pattern xs (predicate X xs').
Proof.
  unfold body_pattern, predicate.
  assert (CONTEXT : HOPU.context_names (named_context xs) = map mk_name xs).
  { unfold named_context, AxiomSchema.schema_context, HOPU.context_names, FolViewer.variable_context. now rewrite map_map. }
  rewrite <- CONTEXT.
  assert (ARGS : map var xs' = map (@Var_trm L_E) (map mk_name xs')) by now rewrite map_map.
  rewrite ARGS.
  apply HOPUInvariants.flexible_apps_variables_pattern with (A := formula_type).
  - rewrite map_map. exact (predicate_typing xs xs' X TYPE SCOPE).
  - apply NoDup_map_inj; [exact DISTINCT | ]. intros x x' IN IN' EQ. now injection EQ.
Qed.

Lemma separation_body_pattern (ws : list (ivar' L_in))
  : body_pattern ws (separation_body ws).
Proof.
  unfold separation_body. apply all_pattern. apply exs_pattern. apply all_pattern. apply iff_pattern.
  - apply mem_pattern; apply var_pattern.
  - apply conj_pattern.
    + apply mem_pattern; apply var_pattern.
    + apply predicate_pattern.
      * apply separation_signature.
      * apply parameter_scope.
        { intros x IN. simpl. tauto. }
        { intros x IN. simpl in IN |- *. tauto. }
      * apply parameter_arguments_nodup with (ns := [2; 0]). repeat econs; simpl; intuition congruence.
Qed.

Lemma replacement_body_pattern (ws : list (ivar' L_in))
  : body_pattern ws (replacement_body ws).
Proof.
  unfold replacement_body. apply all_pattern. apply imp_pattern.
  - unfold replacement_functional. apply all_pattern. apply imp_pattern.
    + apply mem_pattern; apply var_pattern.
    + apply exs_pattern. apply conj_pattern.
      * apply predicate_pattern.
        { apply replacement_signature. }
        { apply parameter_scope.
          - intros x IN. simpl. tauto.
          - intros x IN. simpl in IN |- *. tauto.
        }
        { apply parameter_arguments_nodup with (ns := [2; 3; 0]). repeat econs; simpl; intuition congruence. }
      * apply all_pattern. apply imp_pattern.
        { apply predicate_pattern.
          - apply replacement_signature.
          - apply parameter_scope.
            + intros x IN. simpl. tauto.
            + intros x IN. simpl in IN |- *. tauto.
          - apply parameter_arguments_nodup with (ns := [2; 4; 0]). repeat econs; simpl; intuition congruence.
        }
        { apply eq_pattern; apply var_pattern. }
  - unfold replacement_image. apply exs_pattern. apply all_pattern. apply iff_pattern.
    + apply mem_pattern; apply var_pattern.
    + apply exs_pattern. apply conj_pattern.
      * apply mem_pattern; apply var_pattern.
      * apply predicate_pattern.
        { apply replacement_signature. }
        { apply parameter_scope.
          - intros x IN. simpl. tauto.
          - intros x IN. simpl in IN |- *. tauto.
        }
        { apply parameter_arguments_nodup with (ns := [2; 3; 0]). repeat econs; simpl; intuition congruence. }
Qed.

Lemma separation_pattern (ws : list (ivar' L_in))
  : AxiomSchema.schema_patternb ws (separation_schema ws) = true.
Proof.
  rewrite AxiomSchema.schema_patternb_spec. unfold AxiomSchema.normal_schema_body.
  apply HOPUInvariants.semantic_normalise_typed_pattern with (T := separation_body_typing ws). exact (separation_body_pattern ws).
Qed.

Lemma replacement_pattern (ws : list (ivar' L_in))
  : AxiomSchema.schema_patternb ws (replacement_schema ws) = true.
Proof.
  rewrite AxiomSchema.schema_patternb_spec. unfold AxiomSchema.normal_schema_body.
  apply HOPUInvariants.semantic_normalise_typed_pattern with (T := replacement_body_typing ws). exact (replacement_body_pattern ws).
Qed.

Variant axiom_schema : forall ws : list (ivar' L_in), ensemble (AxiomSchema.schema ws) :=
  | ordinary_axiom_schema (a : ordinary_axiom)
    : ordinary_schema a \in axiom_schema []
  | separation_axiom_schema (ws : list (ivar' L_in))
    : separation_schema ws \in axiom_schema ws
  | replacement_axiom_schema (ws : list (ivar' L_in))
    : replacement_schema ws \in axiom_schema ws.

Definition theory : FolTheory.Theory L_in :=
  SchemaTheory.theory axiom_schema.

Corollary ordinary_proves (a : ordinary_axiom)
  : proves (FolTheory.ofTheory theory) (ordinary_formula a).
Proof.
  eapply SchemaTheory.proves_instance; [econs 1 | apply ordinary_schema_instance].
Qed.

Corollary separation_proves (ws : list (ivar' L_in)) (p : InternalSyntax.frm L_in)
  (INSTANCE : AxiomSchema.instance_of ws (separation_schema ws) p)
  : proves (FolTheory.ofTheory theory) p.
Proof.
  eapply SchemaTheory.proves_instance; [econs 2 | exact INSTANCE].
Qed.

Corollary replacement_proves (ws : list (ivar' L_in)) (p : InternalSyntax.frm L_in)
  (INSTANCE : AxiomSchema.instance_of ws (replacement_schema ws) p)
  : proves (FolTheory.ofTheory theory) p.
Proof.
  eapply SchemaTheory.proves_instance; [econs 3 | exact INSTANCE].
Qed.

(** Images are open formulae in each metavariable's formal context.
    The displayed conclusions retain their original named binders. *)
Module Examples.

Import ChurchStyleStlc1.

Definition intersection_parameters : list (ivar' L_in) :=
  [named_var "p"].

Definition intersection_predicate : term :=
  mem (var (bound_name intersection_parameters 2)) (var (named_var "p")).

Corollary intersection_predicate_typing
  : @Typing L_E (HOPU.meta_context (separation_meta intersection_parameters)) intersection_predicate (HOPU.meta_type (separation_meta intersection_parameters)).
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition intersection_assignment : HOPU.assignment (L := L_H) :=
  HOPU.single_assignment (separation_meta intersection_parameters) intersection_predicate.

Definition intersection_assignment_typed : HOPU.assignment_typed intersection_assignment :=
  HOPU.single_assignment_typed (separation_meta intersection_parameters) intersection_predicate intersection_predicate_typing.

Example intersection_unrelated_meta_remains
  : HOPU.metas (intersection_assignment (@HOPU.closed_meta L_H 99 individual_type)) = [@HOPU.closed_meta L_H 99 individual_type].
Proof.
  vm_compute. reflexivity.
Qed.

Definition intersection_open_formula : InternalSyntax.frm L_in :=
  \( ∀ "a", ∃ "b", ∀ "x", "x" ∈ "b" ↔ "x" ∈ "a" ∧ "x" ∈ "p" \).

Definition intersection_formula : InternalSyntax.frm L_in :=
  \( ∀ "p", ∀ "a", ∃ "b", ∀ "x", "x" ∈ "b" ↔ "x" ∈ "a" ∧ "x" ∈ "p" \).

Definition identity_relation : term :=
  eq (var (bound_name [] 2)) (var (bound_name [] 3)).

Corollary identity_relation_typing
  : @Typing L_E (HOPU.meta_context (replacement_meta [])) identity_relation (HOPU.meta_type (replacement_meta [])).
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Definition identity_assignment : HOPU.assignment (L := L_H) :=
  HOPU.single_assignment (replacement_meta []) identity_relation.

Definition identity_assignment_typed : HOPU.assignment_typed identity_assignment :=
  HOPU.single_assignment_typed (replacement_meta []) identity_relation identity_relation_typing.

Definition identity_functional (a : ivar' L_in) : InternalSyntax.frm L_in :=
  \( ∀ "x", "x" ∈ a → (∃ "y", "x" = "y" ∧ (∀ "z", "x" = "z" → "z" = "y")) \).

Definition identity_image (a : ivar' L_in) : InternalSyntax.frm L_in :=
  \( ∃ "b", ∀ "y", "y" ∈ "b" ↔ (∃ "x", "x" ∈ a ∧ "x" = "y") \).

Definition identity_formula : InternalSyntax.frm L_in :=
  \( ∀ "a", identity_functional (named_var "a") → identity_image (named_var "a") \).

Corollary intersection_instantiated_typing
  : @Typing L_E (named_context intersection_parameters) (HOPU.instantiate intersection_assignment (separation_body intersection_parameters)) formula_type.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Corollary identity_instantiated_typing
  : @Typing L_E [] (HOPU.instantiate identity_assignment (replacement_body [])) formula_type.
Proof.
  apply TypeInfer_eq_Some_elim. reflexivity.
Defined.

Example intersection_compute
  : AxiomSchema.instantiate_schema intersection_parameters (separation_schema intersection_parameters) intersection_assignment intersection_assignment_typed = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst intersection_open_formula).
Proof.
  unfold AxiomSchema.instantiate_schema, AxiomSchema.normal_instance, ExternalSchema.normal_instance, semantic_normalise.
  rewrite sem_denote_proof with (T' := intersection_instantiated_typing).
  vm_compute. reflexivity.
Qed.

Example replacement_identity_compute
  : AxiomSchema.instantiate_schema [] (replacement_schema []) identity_assignment identity_assignment_typed = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst identity_formula).
Proof.
  unfold AxiomSchema.instantiate_schema, AxiomSchema.normal_instance, ExternalSchema.normal_instance, semantic_normalise.
  rewrite sem_denote_proof with (T' := identity_instantiated_typing).
  vm_compute. reflexivity.
Qed.

(** Matching reads the target formula and computes its open predicate image. *)
Corollary intersection_covers
  : FolViewer.covers (FolViewer.variable_context (L := L_in) intersection_parameters) (InternalSyntax.fvs_frm intersection_open_formula).
Proof.
  intros x FREE. apply FolViewer.variable_context_covers. vm_compute in FREE |- *. intuition congruence.
Defined.

Example intersection_matching_succeeds
  : HOPU.answer_is_solved (AxiomSchema.match_formula intersection_parameters (separation_schema intersection_parameters) intersection_open_formula intersection_covers) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition intersection_inferred_assignment : HOPU.assignment (L := L_H) :=
  HOPU.answer_assignment (AxiomSchema.match_formula intersection_parameters (separation_schema intersection_parameters) intersection_open_formula intersection_covers) intersection_matching_succeeds.

Definition intersection_matching : { sigma : HOPU.assignment (L := L_H) | AxiomSchema.match_formula intersection_parameters (separation_schema intersection_parameters) intersection_open_formula intersection_covers = HOPU.answer_solved sigma }.
Proof.
  exists intersection_inferred_assignment. apply HOPU.answer_assignment_spec.
Defined.

Corollary intersection_inferred_predicate_typing
  : @Typing L_E (HOPU.meta_context (separation_meta intersection_parameters)) (intersection_inferred_assignment (separation_meta intersection_parameters)) formula_type.
Proof.
  apply TypeInfer_eq_Some_elim. vm_compute. reflexivity.
Defined.

Example intersection_inferred_predicate
  : ChurchStyleStlc.alpha_equiv (NbE (intersection_inferred_assignment (separation_meta intersection_parameters)) intersection_inferred_predicate_typing) intersection_predicate.
Proof.
  assert (CHECK : (if ChurchStyleStlc.alpha_equiv_dec (NbE (intersection_inferred_assignment (separation_meta intersection_parameters)) intersection_inferred_predicate_typing) intersection_predicate then true else false) = true).
  { vm_compute. reflexivity. }
  destruct (ChurchStyleStlc.alpha_equiv_dec (NbE (intersection_inferred_assignment (separation_meta intersection_parameters)) intersection_inferred_predicate_typing) intersection_predicate); [assumption | discriminate].
Qed.

Example intersection_instance
  : AxiomSchema.instance_of intersection_parameters (separation_schema intersection_parameters) intersection_open_formula.
Proof.
  eapply AxiomSchema.match_formula_sound with (COVERS := intersection_covers) (sigma := intersection_inferred_assignment).
  - exact I.
  - apply HOPU.answer_assignment_spec.
Qed.

Definition intersection_hilbert_certificate : @sigT (list (InternalSyntax.frm L_in)) (fun ps => (E.isSubsetOf (E.fromList ps) (FolTheory.ofTheory theory) * HilbertFol.proof ps intersection_formula)%type).
Proof.
  exists [intersection_formula]. split.
  - intros p IN. destruct IN as [<- | IN]; [ | contradiction].
    change (InternalSyntax.close_ivars intersection_open_formula intersection_parameters \in FolTheory.ofTheory theory).
    eapply SchemaTheory.instance_in_theory with (S := separation_schema intersection_parameters); [econs 2 | exact intersection_instance].
  - apply AXM.
Defined.

Example intersection_provable
  : proves (FolTheory.ofTheory theory) intersection_formula.
Proof.
  destruct intersection_hilbert_certificate as (ps & MEMBER & PF).
  exists ps. split; [exact MEMBER | now econs].
Qed.

Example replacement_identity_instance
  : AxiomSchema.instance_of [] (replacement_schema []) identity_formula.
Proof.
  eapply AxiomSchema.instance_of_intro with (sigma := identity_assignment) (TYPED := identity_assignment_typed).
  - exact I.
  - exact replacement_identity_compute.
  - apply InternalSyntax.subst_nil_frm. intros x FREE. reflexivity.
Qed.

Example replacement_identity_provable
  : proves (FolTheory.ofTheory theory) identity_formula.
Proof.
  apply replacement_proves with (ws := []). exact replacement_identity_instance.
Qed.

(** These proofs supply only a schema and the target formula. *)
Example replacement_from_formula
  : FolTheory.ofTheory theory ⊢ \( ∀ "a", (∀ "x", "x" ∈ "a" → (∃ "y", "x" = "y" ∧ (∀ "z", "x" = "z" → "z" = "y"))) → (∃ "b", ∀ "y", "y" ∈ "b" ↔ (∃ "x", "x" ∈ "a" ∧ "x" = "y")) \).
Proof.
  schema_proves (replacement_schema []) (ws := []).
Qed.

Import FolNotations.

Example intersection_from_formula_entails
  : FolTheory.ofTheory theory ⊨ \( ∀ "p", ∀ "a", ∃ "b", ∀ "x", "x" ∈ "b" ↔ "x" ∈ "a" ∧ "x" ∈ "p" \).
Proof.
  intros STRUCTURE env SATISFY. apply SATISFY.
  schema_axiom (separation_schema [named_var "p"]) (ws := [named_var "p"]).
Qed.

(** Repeated parameters stay repeated in the outer universal closure. *)
Example intersection_duplicate_parameters
  : FolTheory.ofTheory theory ⊢ \( ∀ "p", ∀ "p", ∀ "a", ∃ "b", ∀ "x", "x" ∈ "b" ↔ "x" ∈ "a" ∧ "x" ∈ "p" \).
Proof.
  schema_proves (separation_schema [named_var "p"; named_var "p"]) (ws := [named_var "p"; named_var "p"]).
Qed.

(** A parameter named [a] is distinct from the generated source-set binder. *)
Example separation_parameter_binder_collision
  : FolTheory.ofTheory theory ⊢ \( ∀ "a", ∀ "s", ∃ "b", ∀ "x", "x" ∈ "b" ↔ "x" ∈ "s" ∧ "x" ∈ "a" \).
Proof.
  schema_proves (separation_schema [named_var "a"]) (ws := [named_var "a"]).
Qed.

Definition parameter_identity_functional (a : ivar' L_in) : InternalSyntax.frm L_in :=
  \( ∀ "x", "x" ∈ a → (∃ "y", ("x" = "y" ∧ "x" ∈ "a") ∧ (∀ "z", "x" = "z" ∧ "x" ∈ "a" → "z" = "y")) \).

Definition parameter_identity_image (a : ivar' L_in) : InternalSyntax.frm L_in :=
  \( ∃ "b", ∀ "y", "y" ∈ "b" ↔ (∃ "x", "x" ∈ a ∧ ("x" = "y" ∧ "x" ∈ "a")) \).

Example replacement_duplicate_binder_collision
  : FolTheory.ofTheory theory ⊢ \( ∀ "a", ∀ "a", ∀ "s", parameter_identity_functional (named_var "s") → parameter_identity_image (named_var "s") \).
Proof.
  schema_proves (replacement_schema [named_var "a"; named_var "a"]) (ws := [named_var "a"; named_var "a"]).
Qed.

End Examples.

End ZfcFramework.
