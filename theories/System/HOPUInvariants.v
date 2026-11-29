Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import Stdlib.Wellfounded.Inclusion.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.Data.Vector.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.

(** Invariants of the HOPU kernel states: correctness of rigid, binding, pruning
    and flexible steps, the occurs check, and the terminal states. The solver results
    built on them are in HOPUSolver.v. *)

Module HOPUInvariants.

Import ChurchStyleStlc1.
Import HOPU.

Section TELESCOPE_EQUALITY.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Corollary le_ctx_lookup_cons (Gamma : context) (x : name) (A : term_type)
  (LOOKUP : Lookup x A Gamma)
  : le_ctx Gamma ((x, A) :: Gamma).
Proof.
  now apply _lams_lookup_shadow.
Qed.

Lemma abstract_names_exists (Gamma : context) (xs : list name) (M : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  : exists M' : term, abstract_names Gamma xs M = Some M'.
Proof.
  unfold abstract_names. unfold abstract_type in TYPE.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  now exists (lams Psi M).
Qed.

Lemma abstract_names_congr (Gamma : context) (xs : list name) (M : term) (M' : term) (M'' : term) (M''' : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (ABSTRACT : abstract_names Gamma xs M = Some M'')
  (ABSTRACT' : abstract_names Gamma xs M' = Some M''')
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : Gamma ⊢ M'' = M''' ⦂ A'.
Proof.
  unfold abstract_names in ABSTRACT, ABSTRACT'. unfold abstract_type in TYPE.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. injection ABSTRACT' as <-. injection TYPE as <-.
  apply @lams_equality_lookups with (L := extended_language); [exact EQUAL | ].
  exact (@lookup_context_lookups extended_language Gamma xs Psi FOUND).
Qed.

Lemma abstract_names_eta (Gamma : context) (xs : list name) (M : term) (M' : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (ABSTRACT : abstract_names Gamma xs (apps M (map (@Var_trm extended_language) xs)) = Some M')
  (TYPING : Typing Gamma M A')
  (DISTINCT : NoDup xs)
  (FRESH : forall x : name, In x xs -> is_free_in x M = false)
  : Gamma ⊢ M' = M ⦂ A'.
Proof.
  unfold abstract_names in ABSTRACT. unfold abstract_type in TYPE.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. injection TYPE as <-.
  obtain NAMES with FOUND by lookup_context_names.
  rewrite <- NAMES in DISTINCT, FRESH |- *.
  apply @lams_eta with (L := extended_language); assumption.
Qed.

Lemma abstract_names_solution (Gamma : context) (xs : list name) (M : term) (M' : term) (M'' : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (ABSTRACT : abstract_names Gamma xs M' = Some M'')
  (TYPING : Typing Gamma M A')
  (DISTINCT : NoDup xs)
  (FRESH : forall x : name, In x xs -> is_free_in x M = false)
  (EQUAL : Gamma ⊢ apps M (map (@Var_trm extended_language) xs) = M' ⦂ A)
  : Gamma ⊢ M = M'' ⦂ A'.
Proof.
  pose proof (abstract_names_exists Gamma xs (apps M (map (@Var_trm extended_language) xs)) A A' TYPE) as (M''' & ABSTRACT').
  eapply equality_transitive.
  - apply equality_symmetric. eapply abstract_names_eta; [exact TYPE | exact ABSTRACT' | exact TYPING | exact DISTINCT | exact FRESH].
  - eapply abstract_names_congr; [exact TYPE | exact ABSTRACT' | exact ABSTRACT | exact EQUAL].
Qed.

End TELESCOPE_EQUALITY.

Section NORMAL_FREE.

Context {L : language}.

Lemma normal_convertible_variable_free (Gamma : ctx L) (M : trm L) (A : typ L) (x : name) (x' : name)
  (NORMAL : typNf Gamma M A)
  (CONVERTIBLE : convertible Gamma M (Var_trm x))
  (FREE : is_free_in x' M = true)
  : x' = x.
Proof.
  destruct CONVERTIBLE as [A' TYPING TYPING' EQUAL].
  obtain [TYPING''] with NORMAL by typNf_Typing.
  obtain EQ with TYPING'' TYPING by Typing_unique. subst A'.
  assert (ALPHA : alpha_equiv M (NbE (Var_trm x) TYPING')).
  { rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A) by now apply NbE_typNf || exact NORMAL.
    eapply equality_transitive; [exact EQUAL | apply NbE_sound].
  }
  rewrite alpha_equiv_is_free_in with (M' := NbE (Var_trm x) TYPING') in FREE by exact ALPHA.
  obtain FREE' with FREE by NbE_free. simpl in FREE'. now rewrite eqb_spec in FREE'.
Qed.

End NORMAL_FREE.

Section STATE_CORRECTNESS.

Context {L : language}.

#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation extended_language := (extended_language (L := L)).

Variant residual_solution (Xs : list meta) (sigma : assignment) (sigma' : assignment) (Es : problem) : Prop :=
  | residual_solution_intro (rho : assignment)
    (TYPED : assignment_typed rho)
    (SOLVES : solves rho Es)
    (FACTOR : assignment_equiv_on Xs sigma (assignment_compose rho sigma')).

Definition kernel_constraints (s : kernel_state) : problem :=
  s.(pending_equations) ++ s.(postponed_equations).

Variant state_correct (Es : problem) (s : kernel_state) : Prop :=
  | state_correct_intro
    (TYPED : assignment_typed s.(accumulated_assignment))
    (LIFT : forall rho : assignment, assignment_typed rho -> solves rho (kernel_constraints s) -> solves (assignment_compose rho s.(accumulated_assignment)) Es)
    (FACTOR : forall sigma : assignment, assignment_typed sigma -> solves sigma Es -> residual_solution (problem_metas Es) sigma s.(accumulated_assignment) (kernel_constraints s)).

Variant state_well_formed (Es : problem) (s : kernel_state) : Prop :=
  | state_well_formed_intro
    (TYPED : assignment_typed s.(accumulated_assignment))
    (NORMAL : Forall equation_normal (kernel_constraints s))
    (DISTINCT : NoDup s.(active_metas))
    (FRESH : forall X : meta, In X s.(active_metas) -> fst X < s.(next_meta))
    (PENDING : incl (problem_metas (kernel_constraints s)) s.(active_metas))
    (SUPPORT : forall X : meta, In X (problem_metas Es) -> incl (metas (s.(accumulated_assignment) X)) s.(active_metas)).

Variant state_pattern (s : kernel_state) : Prop :=
  | state_pattern_intro
    (PATTERN : Forall equation_pattern s.(pending_equations))
    (POSTPONED : s.(postponed_equations) = []).

Corollary kernel_constraints_initial (Es : problem)
  : kernel_constraints (initial_state Es) = (initial_state Es).(pending_equations).
Proof.
  unfold kernel_constraints. simpl. apply app_nil_r.
Qed.

Lemma initial_state_correct (Es : problem)
  : state_correct Es (initial_state Es).
Proof.
  econs.
  - apply identity_assignment_typed.
  - intros rho TYPED SOLVES. rewrite kernel_constraints_initial in SOLVES. simpl in SOLVES.
    rewrite solves_normalise with (TYPED := TYPED) in SOLVES.
    eapply solves_equiv_on; [exact TYPED | | | exact SOLVES].
    + apply assignment_compose_typed; [exact TYPED | apply identity_assignment_typed].
    + intros X IN. apply equality_symmetric. exact (assignment_compose_identity_right rho X TYPED).
  - intros sigma TYPED SOLVES. eapply residual_solution_intro with (rho := sigma).
    + exact TYPED.
    + rewrite kernel_constraints_initial. simpl. rewrite solves_normalise; [exact SOLVES | exact TYPED].
    + intros X IN. apply equality_symmetric. exact (assignment_compose_identity_right sigma X TYPED).
Qed.

Lemma initial_state_well_formed (Es : problem)
  : state_well_formed Es (initial_state Es).
Proof.
  econs.
  - apply identity_assignment_typed.
  - rewrite kernel_constraints_initial. apply initial_state_normal.
  - apply initial_state_nodup.
  - apply initial_state_fresh.
  - rewrite kernel_constraints_initial. intros X IN. rewrite initial_state_support. now right.
  - intros X IN X' IN'. change (In X' (metas (identity_assignment X))) in IN'.
    rewrite metas_identity_assignment in IN'. destruct IN' as [EQ | IN']; [subst X' | contradiction].
    rewrite initial_state_support. now left.
Qed.

Lemma state_correct_empty (Es : problem) (s : kernel_state)
  (CORRECT : state_correct Es s)
  (EMPTY : kernel_constraints s = [])
  : most_general Es s.(accumulated_assignment).
Proof.
  destruct CORRECT as [TYPED LIFT FACTOR]. econs.
  - exact TYPED.
  - assert (DONE : solves identity_assignment (kernel_constraints s)).
    { rewrite EMPTY. apply solves_nil. }
    pose proof identity_assignment_typed as ID_TYPED.
    obtain SOLVES with ID_TYPED DONE by LIFT.
    eapply solves_equiv_on; [ | exact TYPED | | exact SOLVES].
    + apply assignment_compose_typed; [exact ID_TYPED | exact TYPED].
    + intros X IN. exact (assignment_compose_identity_left s.(accumulated_assignment) X TYPED).
  - intros sigma TYPED' SOLVES.
    obtain [rho TYPED'' SOLVES' EQ] with TYPED' SOLVES by FACTOR.
    eapply factors_through_intro; [exact TYPED'' | exact EQ].
Qed.

Lemma state_correct_failure (Es : problem) (s : kernel_state)
  (CORRECT : state_correct Es s)
  (FAILED : forall rho : assignment, assignment_typed rho -> ~ solves rho (kernel_constraints s))
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  destruct CORRECT as [TYPED LIFT FACTOR]. intros sigma TYPED' SOLVES.
  obtain [rho TYPED'' SOLVES' EQ] with TYPED' SOLVES by FACTOR.
  exact (FAILED rho TYPED'' SOLVES').
Qed.

Lemma kernel_postponed_sound (sigma : assignment) (s : kernel_state) (E : equation (L := extended_language)) (Es : problem)
  (PENDING : s.(pending_equations) = E :: Es)
  : solves sigma (kernel_constraints (postpone_equation s E Es)) <-> solves sigma (kernel_constraints s).
Proof.
  unfold kernel_constraints. simpl. rewrite PENDING.
  rewrite !solves_app, !_solves_closed_cons. tauto.
Qed.

Lemma kernel_postponed_members (s : kernel_state) (E : equation (L := extended_language)) (Es : problem)
  (PENDING : s.(pending_equations) = E :: Es)
  : forall E' : equation (L := extended_language), In E' (kernel_constraints (postpone_equation s E Es)) <-> In E' (kernel_constraints s).
Proof.
  intros E'. unfold kernel_constraints. simpl. rewrite PENDING.
  rewrite !in_app_iff. simpl. tauto.
Qed.

Lemma postpone_equation_correct (Es : problem) (s : kernel_state) (E : equation (L := extended_language)) (Es' : problem)
  (CORRECT : state_correct Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  : state_correct Es (postpone_equation s E Es').
Proof.
  destruct CORRECT as [TYPED LIFT FACTOR]. econs; simpl.
  - exact TYPED.
  - intros rho TYPED' SOLVES. apply LIFT; [exact TYPED' | ].
    now rewrite <- kernel_postponed_sound with (E := E) (Es := Es').
  - intros sigma TYPED' SOLVES.
    obtain [rho TYPED'' SOLVES' AGREE] with TYPED' SOLVES by FACTOR.
    eapply residual_solution_intro with (rho := rho); [exact TYPED'' | | exact AGREE].
    now rewrite kernel_postponed_sound with (E := E) (Es := Es').
Qed.

Lemma postpone_equation_well_formed (Es : problem) (s : kernel_state) (E : equation (L := extended_language)) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  : state_well_formed Es (postpone_equation s E Es').
Proof.
  destruct WELL_FORMED as [TYPED NORMAL DISTINCT FRESH PENDING' SUPPORT]. econs; simpl.
  - exact TYPED.
  - rewrite Forall_forall in NORMAL |- *. intros E' IN. apply NORMAL.
    now rewrite <- kernel_postponed_members with (E := E) (Es := Es').
  - exact DISTINCT.
  - exact FRESH.
  - intros X IN. apply PENDING'. unfold problem_metas in IN |- *.
    rewrite in_flat_map in IN |- *. destruct IN as (E' & IN & META).
    exists E'. split; [ | exact META].
    now rewrite <- kernel_postponed_members with (E := E) (Es := Es').
  - exact SUPPORT.
Qed.

End STATE_CORRECTNESS.

Section KERNEL_LAWS.

Context {L : language}.

#[local] Abbreviation kernel_state := (kernel_state (L := L)).

Corollary run_kernel_next (s : kernel_state) (s' : kernel_state)
  (STEP : kernel_step s = kernel_next s')
  : run_kernel s = run_kernel s'.
Proof.
  unfold run_kernel. apply SN.run_next. unfold kernel_transition. now rewrite STEP.
Qed.

Corollary run_kernel_solved (s : kernel_state) (sigma : assignment)
  (STEP : kernel_step s = kernel_solved sigma)
  : run_kernel s = answer_solved sigma.
Proof.
  unfold run_kernel. apply SN.run_stop. unfold kernel_transition. now rewrite STEP.
Qed.

Corollary run_kernel_failed (s : kernel_state) (reason : kernel_failure)
  (STEP : kernel_step s = kernel_failed reason)
  : run_kernel s = answer_failed reason.
Proof.
  unfold run_kernel. apply SN.run_stop. unfold kernel_transition. now rewrite STEP.
Qed.

Lemma run_kernel_unfold (s : kernel_state)
  : run_kernel s = match kernel_step s with kernel_next s' => run_kernel s' | kernel_solved sigma => answer_solved sigma | kernel_failed reason => answer_failed reason end.
Proof.
  destruct (kernel_step s) as [s' | sigma | reason] eqn: STEP.
  - now apply run_kernel_next.
  - now apply run_kernel_solved.
  - now apply run_kernel_failed.
Qed.

End KERNEL_LAWS.

Section RIGID_STATE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma state_correct_replace_pending (Es : problem) (s : kernel_state) (Es' : problem)
  (CORRECT : state_correct Es s)
  (EQUIV : forall rho : assignment, assignment_typed rho -> (solves rho s.(pending_equations) <-> solves rho Es'))
  : state_correct Es (replace_pending s Es').
Proof.
  destruct CORRECT as [TYPED LIFT FACTOR]. econs; simpl.
  - exact TYPED.
  - intros rho TYPED' SOLVES. apply LIFT; [exact TYPED' | ].
    unfold kernel_constraints in SOLVES |- *. simpl in SOLVES.
    rewrite solves_app in SOLVES |- *. destruct SOLVES as (SOLVES & POSTPONED).
    split; [now apply EQUIV | exact POSTPONED].
  - intros sigma TYPED' SOLVES.
    obtain [rho TYPED'' SOLVES' EQ] with TYPED' SOLVES by FACTOR.
    eapply residual_solution_intro with (rho := rho); [exact TYPED'' | | exact EQ].
    unfold kernel_constraints in SOLVES' |- *. simpl.
    rewrite solves_app in SOLVES' |- *. destruct SOLVES' as (SOLVES' & POSTPONED).
    split; [now apply EQUIV | exact POSTPONED].
Qed.

Lemma discard_equal_correct (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem)
  (CORRECT : state_correct Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (EQUAL : equation_equalb E = true)
  : state_correct Es (replace_pending s Es').
Proof.
  apply state_correct_replace_pending; [exact CORRECT | ].
  intros rho TYPED. rewrite PENDING, _solves_closed_cons.
  rewrite equation_equalb_spec in EQUAL. unfold equation_holds in EQUAL.
  assert (EQUAL' : E.(equation_context) ⊢ _instantiate_closed rho E.(equation_lhs) = _instantiate_closed rho E.(equation_rhs) ⦂ E.(equation_type)) by now apply _instantiate_closed_equality.
  tauto.
Qed.

Lemma checked_equation_solution (sigma : assignment) (Gamma : context) (M : term) (M' : term) (E : eqn)
  (TYPED : assignment_typed sigma)
  (CHECK : checked_equation Gamma M M' = Some E)
  : (E.(equation_context) ⊢ _instantiate_closed sigma E.(equation_lhs) = _instantiate_closed sigma E.(equation_rhs) ⦂ E.(equation_type)) <-> convertible Gamma (_instantiate_closed sigma M) (_instantiate_closed sigma M').
Proof.
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
  pose proof (_instantiate_closed_typing sigma E.(equation_context) E.(equation_lhs) E.(equation_type) TYPED E.(equation_lhs_typing)) as T.
  pose proof (_instantiate_closed_typing sigma E.(equation_context) E.(equation_rhs) E.(equation_type) TYPED E.(equation_rhs_typing)) as T'.
  rewrite CONTEXT, LHS in T. rewrite CONTEXT, RHS in T'. rewrite CONTEXT, LHS, RHS.
  split.
  - intros EQUAL. econs; [exact T | exact T' | exact EQUAL].
  - intros [A U U' EQUAL].
    pose proof (Typing_unique Gamma (_instantiate_closed sigma M) A E.(equation_type) U T) as EQ. now subst A.
Qed.

Lemma checked_equation_typed_solution (sigma : assignment) (Gamma : context) (M : term) (M' : term) (E : eqn) (A : term_type)
  (CHECK : checked_equation Gamma M M' = Some E)
  (T : Typing Gamma M A)
  : (E.(equation_context) ⊢ _instantiate_closed sigma E.(equation_lhs) = _instantiate_closed sigma E.(equation_rhs) ⦂ E.(equation_type)) <-> Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A.
Proof.
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
  pose proof E.(equation_lhs_typing) as T'. rewrite CONTEXT, LHS in T'.
  pose proof (Typing_unique Gamma M E.(equation_type) A T' T) as EQ.
  now rewrite CONTEXT, LHS, RHS, EQ.
Qed.

Lemma pair_equations_solves (sigma : assignment) (Gamma : context) (Ms : list term) (Ms' : list term) (Es : problem)
  (TYPED : assignment_typed sigma)
  (PAIRS : pair_equations Gamma Ms Ms' = Some Es)
  : solves sigma Es <-> Forall2 (fun M : term => fun M' : term => convertible Gamma (_instantiate_closed sigma M) (_instantiate_closed sigma M')) Ms Ms'.
Proof.
  revert Ms' Es PAIRS. induction Ms as [ | M Ms IH]; intros Ms' Es PAIRS; destruct Ms' as [ | M' Ms']; simpl in PAIRS; try discriminate.
  - inv PAIRS. split; intros _.
    + econs.
    + apply solves_nil.
  - destruct (checked_equation Gamma M M') as [E | ] eqn: CHECK; [ | discriminate].
    destruct (pair_equations Gamma Ms Ms') as [Es' | ] eqn: REST; [ | discriminate].
    inv PAIRS. rewrite _solves_closed_cons, Forall2_cons_iff.
    rewrite checked_equation_solution with (Gamma := Gamma) (M := M) (M' := M') by assumption.
    rewrite IH with (Ms' := Ms') by exact REST. reflexivity.
Qed.

Lemma rigid_head_equal_sound (M : term) (M' : term)
  (EQUAL : rigid_head_equal M M' = true)
  : M = M' /\ rigid_atom M.
Proof.
  destruct M as [x | M M'' | x A M | [c | X]]; destruct M' as [x' | M' M''' | x' A' M' | [c' | X']]; simpl in EQUAL; try discriminate.
  - destruct (name_hasEqDec x x'); [subst x' | discriminate]. split; [reflexivity | econs].
  - destruct (L.(StlcLang.constants_hasEqDec) c c'); [subst c' | discriminate]. split; [reflexivity | econs].
Qed.

Lemma rigid_atom_neutral (Gamma : context) (M : term) (A : term_type)
  (ATOM : rigid_atom M)
  (T : Typing Gamma M A)
  : typNe Gamma M A.
Proof.
  destruct ATOM.
  - econs 1. exact (Typing_encode T).
  - econs 3. exact (Typing_encode T).
Qed.

Corollary rigid_atom_spine (M : term)
  (ATOM : rigid_atom M)
  : snd (spine M) = [].
Proof.
  now destruct ATOM.
Qed.

Corollary _closed_rigid_atom_instantiate (sigma : assignment) (M : term)
  (ATOM : rigid_atom M)
  : _instantiate_closed sigma M = M.
Proof.
  now destruct ATOM.
Qed.

Lemma normal_rigid_spine_basic (Gamma : context) (M : term) (M' : term) (Ms : list term) (A : term_type)
  (NORMAL : typNf Gamma M A)
  (SPINE : spine M = (M', Ms))
  (ATOM : rigid_atom M')
  : typ_ord A = 0.
Proof.
  destruct NORMAL.
  - exact ty_basic.
  - simpl in SPINE. inv SPINE. inv ATOM.
Qed.

Lemma solve_rigid_correct (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (STEP : solve_rigid s E Es' = kernel_next s')
  : state_correct Es s'.
Proof.
  destruct WELL_FORMED as [TYPED NORMAL DISTINCT FRESH SUPPORT SUPPORT'].
  unfold kernel_constraints in NORMAL. rewrite Forall_app in NORMAL. destruct NORMAL as (NORMAL & POSTPONED).
  rewrite PENDING in NORMAL. inv NORMAL. destruct H1 as [NORMAL NORMAL'].
  unfold solve_rigid in STEP.
  destruct (spine E.(equation_lhs)) as [M Ms] eqn: SPINE.
  destruct (spine E.(equation_rhs)) as [M' Ms'] eqn: SPINE'.
  destruct (rigid_head_equal M M') eqn: EQUAL; [ | discriminate].
  destruct (pair_equations E.(equation_context) Ms Ms') as [Es'' | ] eqn: PAIRS; [ | discriminate].
  inv STEP. obtain (EQ & ATOM) with EQUAL by rigid_head_equal_sound. subst M'.
  pose proof (spine_reconstruct E.(equation_lhs)) as LHS. rewrite SPINE in LHS. simpl in LHS.
  pose proof (spine_reconstruct E.(equation_rhs)) as RHS. rewrite SPINE' in RHS. simpl in RHS.
  pose proof E.(equation_lhs_typing) as T. rewrite <- LHS in T.
  pose proof E.(equation_rhs_typing) as T'. rewrite <- RHS in T'.
  obtain [A HEAD ARGUMENTS] with T by typing_apps.
  assert (NEUTRAL : typNe E.(equation_context) M A) by now apply rigid_atom_neutral.
  assert (BASIC : typ_ord E.(equation_type) = 0).
  { eapply normal_rigid_spine_basic; [exact NORMAL | exact SPINE | exact ATOM]. }
  apply state_correct_replace_pending; [exact CORRECT | ].
  intros rho TYPED'. rewrite PENDING, _solves_closed_cons, solves_app.
  rewrite pair_equations_solves with (Gamma := E.(equation_context)) (Ms := Ms) (Ms' := Ms') (TYPED := TYPED') (PAIRS := PAIRS).
  rewrite <- LHS, <- RHS.
  rewrite _closed_instantiated_rigid_decomposition with (A := A) (T := T) (T' := T'); try assumption.
  - reflexivity.
  - now apply rigid_atom_spine.
  - now apply _closed_rigid_atom_instantiate.
Qed.

Lemma lambda_equation_correct (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (E' : eqn) (x : name) (x' : name) (x'' : name) (A : term_type) (M : term) (M' : term)
  (CORRECT : state_correct Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A M')
  (FRESH_CONTEXT : ~ In x'' (context_names E.(equation_context)))
  (FRESH : is_free_in x'' (Lam_trm x A M) = false)
  (FRESH' : is_free_in x'' (Lam_trm x' A M') = false)
  (CHECK : checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M') = Some E')
  : state_correct Es (replace_pending s (E' :: Es')).
Proof.
  pose proof E.(equation_lhs_typing) as T. rewrite LHS in T.
  pose proof (Typing_encode T) as (A' & BODY & TYPE). red in TYPE.
  pose proof E.(equation_rhs_typing) as T'. rewrite RHS, TYPE in T'.
  pose proof (Typing_encode T') as (A'' & BODY' & TYPE'). red in TYPE'. injection TYPE' as <-.
  assert (T_CHILD : Typing ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) A') by now apply typing_rename_subst1.
  apply state_correct_replace_pending; [exact CORRECT | ]. intros rho TYPED.
  rewrite PENDING, !_solves_closed_cons.
  rewrite checked_equation_typed_solution with (CHECK := CHECK) (T := T_CHILD).
  rewrite LHS, RHS, TYPE.
  rewrite _closed_instantiated_lambda_decomposition with (T := BODY) (T' := BODY') (x'' := x'') by assumption.
  reflexivity.
Qed.

Lemma lambda_fresh_spec (Gamma : context) (x : name) (x' : name) (A : term_type) (M : term) (M' : term)
  (x'' := Name.fresh_nm_variant1 (context_names Gamma ++ FVs M ++ FVs M' ++ [x; x']))
  : ~ In x'' (context_names Gamma) /\ is_free_in x'' (Lam_trm x A M) = false /\ is_free_in x'' (Lam_trm x' A M') = false.
Proof.
  pose proof (Name.fresh_nm_variant1_notin (context_names Gamma ++ FVs M ++ FVs M' ++ [x; x'])) as NOT_IN. fold x'' in NOT_IN.
  assert (FREE : is_free_in x'' M = false).
  { rewrite <- not_true_iff_false, is_free_in_iff. intros IN. apply NOT_IN.
    apply in_or_app. right. apply in_or_app. now left.
  }
  assert (FREE' : is_free_in x'' M' = false).
  { rewrite <- not_true_iff_false, is_free_in_iff. intros IN. apply NOT_IN.
    apply in_or_app. right. apply in_or_app. right. apply in_or_app. now left.
  }
  splits.
  - intros IN. apply NOT_IN. apply in_or_app. now left.
  - simpl. rewrite FREE. apply andb_false_r.
  - simpl. rewrite FREE'. apply andb_false_r.
Qed.

Lemma kernel_lambda_correct (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state) (x : name) (x' : name) (A : term_type) (M : term) (M' : term)
  (CORRECT : state_correct Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A M')
  (STEP : kernel_step s = kernel_next s')
  : state_correct Es s'.
Proof.
  unfold kernel_step in STEP. rewrite PENDING in STEP. destruct (equation_equalb E) eqn: EQUAL.
  - inv STEP. eapply discard_equal_correct; [exact CORRECT | exact PENDING | exact EQUAL].
  - unfold equation_readyb in STEP. rewrite LHS, RHS in STEP. destruct (typ_hasEqDec A A) as [EQ | NE]; [ | contradiction].
    set (x'' := Name.fresh_nm_variant1 (context_names E.(equation_context) ++ FVs M ++ FVs M' ++ [x; x'])) in STEP.
    destruct (checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M')) as [E' | ] eqn: CHECK; [ | discriminate].
    inv STEP. pose proof (lambda_fresh_spec E.(equation_context) x x' A M M') as (FRESH_CONTEXT & FRESH & FRESH').
    fold x'' in FRESH_CONTEXT, FRESH, FRESH'.
    eapply lambda_equation_correct; [exact CORRECT | exact PENDING | exact LHS | exact RHS | exact FRESH_CONTEXT | exact FRESH | exact FRESH' | exact CHECK].
Qed.

Variant semantic_rigid_head (Gamma : context) (M : term) (A : term_type) (T : Typing Gamma M A) : Prop :=
  | semantic_rigid_head_intro (e : nat -> term)
    (VALUE : sem_denote T (sem_reflected_env Gamma (fun x : name => x)) = sem_reflect A e)
    (HEAD : forall k : nat, rigid_head (e k) = fst (spine M)).

Lemma sem_denote_rigid_head (Gamma : context) (M : term) (A : term_type)
  (T : Typing Gamma M A)
  (ATOM : rigid_atom (fst (spine M)))
  : semantic_rigid_head Gamma M A T.
Proof.
  revert ATOM. induction T; intros ATOM.
  - eapply semantic_rigid_head_intro with (e := fun _ : nat => Var_trm x); reflexivity.
  - assert (ATOM' : rigid_atom (fst (spine e1))).
    { simpl in ATOM. destruct (spine e1) as [M Ms]. exact ATOM. }
    obtain [e VALUE HEAD] with ATOM' by IHT1.
    eapply semantic_rigid_head_intro with (e := fun k : nat => App_trm (e k) (sem_quote ty1 (sem_denote T2 (sem_reflected_env Gamma (fun x : name => x))) k)).
    + exact (f_equal (fun v : sem_val (ty1 -> ty2)%typ => v (sem_denote T2 (sem_reflected_env Gamma (fun x : name => x)))) VALUE).
    + intros k. simpl. rewrite HEAD. destruct (spine e1) as [M Ms]. reflexivity.
  - simpl in ATOM. inv ATOM.
  - eapply semantic_rigid_head_intro with (e := fun _ : nat => Con_trm c); reflexivity.
Qed.

Lemma rigid_equality_heads (Gamma : context) (M : term) (M' : term) (A : term_type)
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (ATOM : rigid_atom (fst (spine M)))
  (ATOM' : rigid_atom (fst (spine M')))
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : fst (spine M) = fst (spine M').
Proof.
  obtain [e VALUE HEAD] with T ATOM by sem_denote_rigid_head.
  obtain [e' VALUE' HEAD'] with T' ATOM' by sem_denote_rigid_head.
  pose proof (sem_reflected_env_related Gamma (fun x : name => x)) as ENV.
  obtain REL with EQUAL T T' ENV by sem_equality.
  rewrite VALUE, VALUE' in REL. pose proof (sem_quote_rel A _ _ REL 0) as EQ.
  apply f_equal with (f := rigid_head) in EQ.
  rewrite sem_reflect_rigid_head with (M := fst (spine M)) in EQ by exact HEAD.
  rewrite sem_reflect_rigid_head with (M := fst (spine M')) in EQ by exact HEAD'. exact EQ.
Qed.

Lemma _closed_instantiated_rigid_head (sigma : assignment) (M : term)
  (ATOM : rigid_atom (fst (spine M)))
  : fst (spine (_instantiate_closed sigma M)) = fst (spine M).
Proof.
  pose proof (spine_reconstruct M) as RECONSTRUCT.
  rewrite <- RECONSTRUCT at 1. rewrite _instantiate_closed_apps.
  rewrite _closed_rigid_atom_instantiate by exact ATOM.
  rewrite spine_apps. simpl. now apply rigid_atom_spine_head.
Qed.

Lemma rigid_clash_no_solution (sigma : assignment) (E : eqn)
  (TYPED : assignment_typed sigma)
  (ATOM : rigid_atom (fst (spine E.(equation_lhs))))
  (ATOM' : rigid_atom (fst (spine E.(equation_rhs))))
  (CLASH : rigid_head_equal (fst (spine E.(equation_lhs))) (fst (spine E.(equation_rhs))) = false)
  : ~ (E.(equation_context) ⊢ _instantiate_closed sigma E.(equation_lhs) = _instantiate_closed sigma E.(equation_rhs) ⦂ E.(equation_type)).
Proof.
  intros EQUAL.
  assert (HEAD : fst (spine (_instantiate_closed sigma E.(equation_lhs))) = fst (spine E.(equation_lhs))) by now apply _closed_instantiated_rigid_head.
  assert (HEAD' : fst (spine (_instantiate_closed sigma E.(equation_rhs))) = fst (spine E.(equation_rhs))) by now apply _closed_instantiated_rigid_head.
  assert (EQ : fst (spine E.(equation_lhs)) = fst (spine E.(equation_rhs))).
  { rewrite <- HEAD, <- HEAD'. eapply rigid_equality_heads.
    - eapply _instantiate_closed_typing; [exact TYPED | exact E.(equation_lhs_typing)].
    - eapply _instantiate_closed_typing; [exact TYPED | exact E.(equation_rhs_typing)].
    - now rewrite HEAD.
    - now rewrite HEAD'.
    - exact EQUAL.
  }
  rewrite <- EQ in CLASH. destruct ATOM; simpl in CLASH.
  - destruct (name_hasEqDec x x); congruence.
  - destruct (L.(StlcLang.constants_hasEqDec) c c); congruence.
Qed.

End RIGID_STATE.

Section TELESCOPE_BETA.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma abstract_type_spine_typing (Gamma : context) (xs : list name) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  : spine_typing Gamma A' (map (@Var_trm extended_language) xs) A.
Proof.
  unfold abstract_type in TYPE.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection TYPE as <-. obtain NAMES with FOUND by lookup_context_names.
  rewrite <- NAMES. apply @spine_typing_variables with (L := extended_language).
  exact (@lookup_context_lookups extended_language Gamma xs Psi FOUND).
Defined.

Lemma spine_typing_reflexive (Gamma : context) (A : term_type) (Ms : list term) (A' : term_type)
  (ARGUMENTS : spine_typing Gamma A Ms A')
  : Forall2 (convertible Gamma) Ms Ms.
Proof.
  induction ARGUMENTS; econs; [ | exact IHARGUMENTS].
  econs; [exact ARGUMENT | exact ARGUMENT | ]. econs 1. exact ARGUMENT.
Qed.

Lemma abstract_names_beta (Gamma : context) (xs : list name) (M : term) (M' : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ apps M' (map (@Var_trm extended_language) xs) = M ⦂ A.
Proof.
  unfold abstract_names in ABSTRACT.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. obtain NAMES with FOUND by lookup_context_names.
  rewrite <- NAMES. apply @lams_beta_variables with (L := extended_language); [exact TYPING | ].
  exact (@lookup_context_lookups extended_language Gamma xs Psi FOUND).
Qed.

End TELESCOPE_BETA.

Section NORMAL_SPINES.

Context {L : language}.

Lemma typNe_spine_normal (Gamma : ctx L) (M : trm L) (A : typ L)
  (NORMAL : typNe Gamma M A)
  : Forall (fun M' : trm L => exists A' : typ L, typNf Gamma M' A') (snd (spine M)).
Proof.
  induction NORMAL; simpl.
  - econs.
  - destruct (spine u) as [M Ms]. simpl in *. rewrite Forall_app. split; [exact IHNORMAL | ].
    econs; [now exists ty | econs].
  - econs.
Qed.

Lemma typNf_spine_normal (Gamma : ctx L) (M : trm L) (A : typ L)
  (NORMAL : typNf Gamma M A)
  : Forall (fun M' : trm L => exists A' : typ L, typNf Gamma M' A') (snd (spine M)).
Proof.
  destruct NORMAL.
  - now apply typNe_spine_normal with (A := ty).
  - simpl. econs.
Qed.

Lemma eta_variables_normal_free (Gamma : ctx L) (xs : list name) (Ms : list (trm L)) (xs' : list name)
  (NORMAL : Forall (fun M' : trm L => exists A' : typ L, typNf Gamma M' A') Ms)
  (ARGS : eta_variables Gamma xs Ms = Some xs')
  : forall M : trm L, In M Ms -> forall x : name, is_free_in x M = true -> In x xs'.
Proof.
  rewrite eta_variables_spec in ARGS. induction ARGS; intros M IN x' FREE; [contradiction | ].
  inv NORMAL. destruct IN as [EQ | IN].
  - subst M. destruct H2 as (A & NF). destruct H as (IN_SCOPE & CONVERTIBLE).
    left. symmetry. eapply normal_convertible_variable_free; eassumption.
  - right. eapply IHARGS; eassumption.
Qed.

End NORMAL_SPINES.

Section PRUNING_SCOPE.

Context {L : language}.

#[local] Abbreviation meta := (meta (L := L)).

Lemma flexible_view_free (Gamma : ctx extended_language) (M : trm extended_language) (X : meta) (xs : list name)
  (NORMAL : Forall (fun M' : trm extended_language => exists A' : typ extended_language, typNf Gamma M' A') (snd (spine M)))
  (VIEW : flexible_view Gamma M = Some (X, xs))
  : forall x : name, is_free_in x M = true -> In x xs.
Proof.
  obtain [Ms SPINE ARGS DISTINCT ARITY] with VIEW by flexible_view_sound.
  rewrite SPINE in NORMAL. simpl in NORMAL. intros x FREE.
  rewrite <- spine_reconstruct with (M := M) in FREE. rewrite SPINE in FREE. simpl in FREE.
  rewrite apps_free in FREE. destruct FREE as [FREE | (M' & IN & FREE)]; [discriminate | ].
  exact (@eta_variables_normal_free extended_language Gamma (context_names Gamma) Ms xs NORMAL ARGS M' IN x FREE).
Qed.

Lemma filter_names_complete (xs : list name) (xs' : list name)
  (LENGTH : length (filter (fun x : name => name_member x xs) xs') = length xs')
  : incl xs' xs.
Proof.
  induction xs' as [ | x xs' IH]; simpl in *.
  - intros x IN. contradiction.
  - destruct (name_member x xs) eqn: IN; simpl in LENGTH.
    + assert (LENGTH' : length (filter (fun x' : name => name_member x' xs) xs') = length xs') by lia.
      obtain INCLUDED with LENGTH' by IH. intros x' [EQ | IN']; [subst x' | now apply INCLUDED].
      now rewrite <- name_member_spec.
    + pose proof (filter_length (fun x' : name => name_member x' xs) xs') as LE. rewrite LENGTH in LE. exfalso. lia.
Qed.

Lemma prune_flexible_done_scope (Gamma : ctx extended_language) (M : trm extended_language) (xs : list name) (X : meta) (Ms : list (trm extended_language))
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  (NORMAL : Forall (fun M' : trm extended_language => exists A' : typ extended_language, typNf Gamma M' A') Ms)
  (DONE : prune_scan M Gamma xs = pruning_done)
  : forall x : name, is_free_in x M = true -> In x xs.
Proof.
  assert (DONE' : match flexible_view Gamma M with Some (X', xs') => if Nat.eqb (length (filter (fun x : name => name_member x xs) xs')) (length xs') then pruning_done else pruning_restrict Gamma X' xs' (filter (fun x : name => name_member x xs) xs') | None => pruning_failure invalid_problem end = pruning_done).
  { destruct M; simpl in SPINE, DONE; try discriminate.
    - destruct (spine M1) as [M Ms'] eqn: SPINE'. inv SPINE. simpl in DONE. exact DONE.
    - inv SPINE. exact DONE.
  }
  destruct (flexible_view Gamma M) as [[X' xs'] | ] eqn: VIEW; [ | discriminate].
  destruct (Nat.eqb (length (filter (fun x : name => name_member x xs) xs')) (length xs')) eqn: LENGTH; [ | discriminate].
  rewrite Nat.eqb_eq in LENGTH. intros x FREE.
  eapply filter_names_complete; [exact LENGTH | ].
  eapply flexible_view_free; [ | exact VIEW | exact FREE]. rewrite SPINE. exact NORMAL.
Qed.

Lemma prune_scan_App_rigid (Gamma : ctx extended_language) (M : trm extended_language) (M' : trm extended_language) (xs : list name)
  (RIGID : forall X : meta, fst (spine M) ≠ @Con_trm extended_language (flexible X))
  (DONE : prune_scan (App_trm M M') Gamma xs = pruning_done)
  : prune_scan M Gamma xs = pruning_done /\ prune_scan M' Gamma xs = pruning_done.
Proof.
  simpl in DONE. destruct (spine M) as [M'' Ms] eqn: SPINE. simpl in DONE, RIGID.
  destruct M'' as [x | M'' M''' | x A M'' | [c | X]].
  all: try (destruct (prune_scan M Gamma xs) eqn: FIRST; try discriminate; now split).
  exfalso. apply RIGID with (X := X). reflexivity.
Qed.

Lemma normal_App_inv (Gamma : ctx extended_language) (M : trm extended_language) (M' : trm extended_language) (A : typ L)
  (NORMAL : typNe Gamma (App_trm M M') A \/ typNf Gamma (App_trm M M') A)
  : exists A' : typ L, typNe Gamma M (A' -> A)%typ /\ typNf Gamma M' A'.
Proof.
  destruct NORMAL as [NE | NF].
  - inv NE. now exists ty.
  - inv NF. inv u_typNe. eexists. split; eassumption.
Qed.

Lemma prune_scan_done_scope (M : trm extended_language)
  : forall Gamma : ctx extended_language, forall A : typ L, forall xs : list name, typNe Gamma M A \/ typNf Gamma M A -> prune_scan M Gamma xs = pruning_done -> forall x : name, is_free_in x M = true -> In x xs.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros Gamma A' xs NORMAL DONE x' FREE.
  - simpl in DONE. destruct (name_member x xs) eqn: IN; [ | discriminate].
    simpl in FREE. rewrite eqb_spec in FREE. subst x'. now rewrite <- name_member_spec.
  - assert (HEAD_CASE : (exists X : meta, fst (spine M) = @Con_trm extended_language (flexible X)) \/ (forall X : meta, fst (spine M) ≠ @Con_trm extended_language (flexible X))).
    { destruct (fst (spine M)) as [x | M'' M''' | x A M'' | [c | X]]; try (right; intros X; discriminate).
      left. now exists X.
    }
    destruct HEAD_CASE as [(X & HEAD) | RIGID].
    + destruct (spine M) as [M'' Ms] eqn: SPINE. simpl in HEAD. subst M''.
      assert (SPINE' : spine (App_trm M M') = (@Con_trm extended_language (flexible X), Ms ++ [M'])).
      { simpl. now rewrite SPINE. }
      eapply prune_flexible_done_scope with (M := App_trm M M') (X := X) (Ms := Ms ++ [M']); [exact SPINE' | | exact DONE | exact FREE].
      assert (ALL : Forall (fun M'' : trm extended_language => exists A'' : typ extended_language, typNf Gamma M'' A'') (snd (spine (App_trm M M')))).
      { destruct NORMAL as [NE | NF].
        - eapply @typNe_spine_normal with (L := extended_language) (A := A'). exact NE.
        - eapply @typNf_spine_normal with (L := extended_language) (A := A'). exact NF.
      }
      simpl in ALL. rewrite SPINE in ALL. exact ALL.
    + obtain (DONE1 & DONE2) with RIGID DONE by prune_scan_App_rigid.
      obtain (A'' & NE & NF) with NORMAL by normal_App_inv.
      simpl in FREE. rewrite orb_true_iff in FREE. destruct FREE as [FREE | FREE].
      * eapply IH; [exact (or_introl NE) | exact DONE1 | exact FREE].
      * eapply IH'; [exact (or_intror NF) | exact DONE2 | exact FREE].
  - destruct NORMAL as [NE | NF]; [inv NE | ]. inv NF; [inv u_typNe | ].
    simpl in DONE, FREE. rewrite andb_true_iff, negb_true_iff, eqb_spec in FREE. destruct FREE as (NE & FREE).
    assert (IN : In x' (x :: xs)).
    { eapply IH.
      - right. eassumption.
      - exact DONE.
      - exact FREE.
    }
    destruct IN as [EQ | IN]; [congruence | exact IN].
  - discriminate.
  - discriminate.
Qed.

End PRUNING_SCOPE.

Section BINDING_STEP.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma flexible_binding_typed (Gamma : context) (M : term) (M' : term) (X : meta) (xs : list name) (M'' : term) (A : term_type)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (ABSTRACT : abstract_names Gamma xs M' = Some M'')
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  : Typing [] M'' (meta_signature X).
Proof.
  eapply abstract_names_closed_typing; [exact TYPING' | exact ABSTRACT | | exact SCOPE].
  eapply flexible_view_type; [exact VIEW | exact TYPING].
Defined.

Lemma flexible_binding_factor (sigma : assignment) (Gamma : context) (M : term) (M' : term) (X : meta) (xs : list name) (M'' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (ABSTRACT : abstract_names Gamma xs M' = Some M'')
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  (EQUAL : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A)
  : [] ⊢ @lams extended_language (meta_context X) (sigma X) = _instantiate_closed sigma M'' ⦂ meta_signature X.
Proof.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  assert (TYPE : abstract_type Gamma xs A = Some (meta_signature X)).
  { eapply flexible_view_type; [exact VIEW | exact TYPING]. }
  assert (CLOSED : forall X' : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X') (sigma X')) = false) by now apply assignment_typed_closed.
  assert (BINDING : Gamma ⊢ @lams extended_language (meta_context X) (sigma X) = _instantiate_closed sigma M'' ⦂ meta_signature X).
  { eapply abstract_names_solution; [exact TYPE | | | exact DISTINCT | | ].
    - apply _abstract_names_instantiate_closed. exact ABSTRACT.
    - eapply Typing_weakening; [exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)) | ]. intros x A' LOOKUP. inv LOOKUP.
    - intros x IN. apply CLOSED.
    - eapply equality_transitive; [ | exact EQUAL]. apply equality_symmetric.
      eapply _closed_instantiated_flexible_spine; [exact TYPED | exact VIEW | exact TYPING].
  }
  eapply equality_context_invariance with (Gamma := Gamma); [exact BINDING | ].
  intros x A' FREE LOOKUP. exfalso. destruct FREE as [FREE | FREE].
  - rewrite CLOSED in FREE. discriminate.
  - rewrite _instantiate_closed_free in FREE by exact CLOSED.
    rewrite abstract_names_free with (Gamma := Gamma) (xs := xs) (M := M') in FREE by exact ABSTRACT.
    destruct FREE as (NOT_IN & FREE). apply NOT_IN. now apply SCOPE.
Qed.

Lemma flexible_binding_factors (Xs : list meta) (sigma : assignment) (Gamma : context) (M : term) (M' : term) (X : meta) (xs : list name) (M'' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (ABSTRACT : abstract_names Gamma xs M' = Some M'')
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  (EQUAL : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A)
  : factors_through Xs sigma (single_assignment X (_binding_image X M'')).
Proof.
  eapply factors_through_intro with (rho := sigma); [exact TYPED | ].
  apply single_assignment_factor; [exact TYPED | ].
  apply _binding_image_factor; [exact TYPED | ].
  exact (flexible_binding_factor sigma Gamma M M' X xs M'' A TYPED TYPING TYPING' VIEW ABSTRACT SCOPE EQUAL).
Qed.

Lemma flexible_binding_sound (Gamma : context) (M : term) (M' : term) (X : meta) (xs : list name) (M'' : term) (A : term_type)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (ABSTRACT : abstract_names Gamma xs M' = Some M'')
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  (NOT_IN : ~ In X (metas M'))
  : Gamma ⊢ _instantiate_closed (single_assignment X (_binding_image X M'')) M = _instantiate_closed (single_assignment X (_binding_image X M'')) M' ⦂ A.
Proof.
  obtain T_BINDING with TYPING TYPING' VIEW ABSTRACT SCOPE by flexible_binding_typed.
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M''))) by now apply _binding_image_single_typed.
  rewrite single_assignment_unchanged with (M' := M') by exact NOT_IN.
  eapply equality_transitive.
  - eapply _closed_instantiated_flexible_spine; [exact TYPED | exact VIEW | exact TYPING].
  - unfold single_assignment at 1. rewrite assignment_update_same.
    eapply equality_transitive.
    + apply _binding_image_evaluate; [exact T_BINDING | ].
      eapply @abstract_names_beta with (L := L); [ | exact ABSTRACT | exact TYPING'].
      exact (flexible_view_type Gamma M X xs A VIEW TYPING).
    + apply equality_symmetric. now apply _instantiate_closed_identity.
Qed.

End BINDING_STEP.

Section PATTERN_RIGIDITY.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation type_arity := (type_arity (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma pattern_shape_rigid_atom (Gamma : context) (xs : list name) (M : term) (v : pattern_view)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M v)
  : match v with rigid_view => rigid_atom (fst (spine M)) | _ => True end.
Proof.
  induction SHAPE; simpl; try exact I.
  - econs.
  - destruct c as [c | X]; [econs | discriminate].
  - destruct (spine M) as [M'' Ms]. exact IHSHAPE1.
Qed.

Corollary spine_typing_arity (Gamma : context) (A : term_type) (Ms : list term) (A' : term_type)
  (ARGUMENTS : spine_typing Gamma A Ms A')
  : type_arity A = length Ms + type_arity A'.
Proof.
  induction ARGUMENTS; simpl; lia.
Qed.

Lemma flexible_pattern_complete (Gamma : context) (M : term) (xs : list name) (A : term_type)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M (flexible_pattern_view xs))
  (NORMAL : typNf Gamma M A)
  : exists X : meta, flexible_view Gamma M = Some (X, xs).
Proof.
  obtain [c Ms FLEXIBLE SPINE ARGUMENTS DISTINCT] with SHAPE by pattern_shape_flexible_spine.
  destruct c as [c | X]; [discriminate | ].
  assert (BASIC : typ_ord A = 0).
  { destruct NORMAL; [exact ty_basic | ]. simpl in SPINE. discriminate. }
  assert (ARITY_ZERO : type_arity A = 0) by now destruct A; simpl in *; lia.
  obtain [T] with NORMAL by typNf_Typing.
  pose proof (spine_reconstruct M) as RECONSTRUCT. rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
  rewrite <- RECONSTRUCT in T. obtain [A' HEAD T_ARGS] with T by typing_apps.
  obtain TYPE with HEAD by Typing_encode. change (A' = meta_signature X) in TYPE. subst A'.
  obtain ARITY with T_ARGS by spine_typing_arity.
  pose proof ARGUMENTS as ETA. rewrite eta_variables_spec in ETA.
  obtain LENGTH with ETA by Forall2_length.
  assert (ARITY_EQ : Nat.eqb (length xs) (type_arity (meta_signature X)) = true) by now rewrite Nat.eqb_eq; lia.
  assert (DISTINCT' : distinct_names xs = true) by now rewrite distinct_names_iff.
  exists X. unfold flexible_view. rewrite SPINE, ARGUMENTS. simpl. rewrite DISTINCT', ARITY_EQ. reflexivity.
Qed.

Lemma normal_pattern_nonflexible_rigid (Gamma : context) (M : term) (A : term_type)
  (NORMAL : typNf Gamma M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M)
  (NOT_LAMBDA : forall x : name, forall A' : term_type, forall M' : term, M ≠ Lam_trm x A' M')
  (NOT_FLEXIBLE : flexible_view Gamma M = None)
  : rigid_atom (fst (spine M)).
Proof.
  destruct PATTERN as [v SHAPE]. destruct v as [ | xs | ].
  - exact (pattern_shape_rigid_atom Gamma (context_names Gamma) M rigid_view SHAPE).
  - obtain (X & VIEW) with SHAPE NORMAL by flexible_pattern_complete. congruence.
  - inv SHAPE. exfalso. eapply NOT_LAMBDA. reflexivity.
Qed.

Lemma rigid_atomb_spec (M : term)
  : rigid_atomb M = true <-> rigid_atom (fst (spine M)).
Proof.
  unfold rigid_atomb. split; intros H.
  - destruct (fst (spine M)) as [x | M' M'' | x A M' | [c | X]]; try discriminate; econs.
  - now inv H.
Qed.

Lemma equation_readyb_nonlambda (E : eqn)
  (READY : equation_readyb E = true)
  (NOT_LAMBDA : forall x : name, forall A : term_type, forall M : term, E.(equation_lhs) ≠ Lam_trm x A M)
  : equation_pattern E \/ (rigid_atom (fst (spine E.(equation_lhs))) /\ rigid_atom (fst (spine E.(equation_rhs)))).
Proof.
  assert (READY' : equation_patternb E || (rigid_atomb E.(equation_lhs) && rigid_atomb E.(equation_rhs)) = true).
  { unfold equation_readyb in READY.
    destruct E.(equation_lhs) eqn: LHS; destruct E.(equation_rhs); try exact READY.
    exfalso. eapply NOT_LAMBDA. reflexivity.
  }
  rewrite orb_true_iff, andb_true_iff, equation_patternb_spec, !rigid_atomb_spec in READY'. exact READY'.
Qed.

Lemma equation_readyb_flexible (E : eqn) (X : meta) (xs : list name)
  (READY : equation_readyb E = true)
  (VIEW : flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs) \/ flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs))
  : equation_pattern E.
Proof.
  assert (READY' : equation_patternb E || (rigid_atomb E.(equation_lhs) && rigid_atomb E.(equation_rhs)) = true).
  { unfold equation_readyb in READY.
    destruct E.(equation_lhs); destruct E.(equation_rhs); try exact READY.
    destruct VIEW as [VIEW | VIEW]; discriminate VIEW.
  }
  rewrite orb_true_iff in READY'. destruct READY' as [PATTERN | RIGID].
  - now rewrite <- equation_patternb_spec.
  - rewrite andb_true_iff in RIGID. destruct RIGID as (RIGID & RIGID').
    destruct VIEW as [VIEW | VIEW]; obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
    + unfold rigid_atomb in RIGID. rewrite SPINE in RIGID. discriminate.
    + unfold rigid_atomb in RIGID'. rewrite SPINE in RIGID'. discriminate.
Qed.

Lemma solve_rigid_clash_correct (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (READY : equation_readyb E = true)
  (PENDING : s.(pending_equations) = E :: Es')
  (NOT_LAMBDA : forall x : name, forall A : term_type, forall M : term, E.(equation_lhs) ≠ Lam_trm x A M)
  (NOT_LAMBDA' : forall x : name, forall A : term_type, forall M : term, E.(equation_rhs) ≠ Lam_trm x A M)
  (NOT_FLEXIBLE : flexible_view E.(equation_context) E.(equation_lhs) = None)
  (NOT_FLEXIBLE' : flexible_view E.(equation_context) E.(equation_rhs) = None)
  (STEP : solve_rigid s E Es' = kernel_failed rigid_clash)
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  destruct WELL_FORMED as [TYPED NORMAL DISTINCT FRESH SUPPORT SUPPORT'].
  unfold kernel_constraints in NORMAL. rewrite Forall_app in NORMAL. destruct NORMAL as (NORMAL & POSTPONED).
  rewrite PENDING in NORMAL.
  obtain [NORMAL_E NORMAL_E'] with NORMAL by Forall_inv.
  assert (ATOMS : rigid_atom (fst (spine E.(equation_lhs))) /\ rigid_atom (fst (spine E.(equation_rhs)))).
  { obtain [PATTERN | ATOMS] with READY NOT_LAMBDA by equation_readyb_nonlambda; [ | exact ATOMS].
    destruct PATTERN as [PATTERN_E PATTERN_E']. split.
    - eapply normal_pattern_nonflexible_rigid; [exact NORMAL_E | exact PATTERN_E | exact NOT_LAMBDA | exact NOT_FLEXIBLE].
    - eapply normal_pattern_nonflexible_rigid; [exact NORMAL_E' | exact PATTERN_E' | exact NOT_LAMBDA' | exact NOT_FLEXIBLE'].
  }
  destruct ATOMS as (ATOM & ATOM').
  assert (CLASH : rigid_head_equal (fst (spine E.(equation_lhs))) (fst (spine E.(equation_rhs))) = false).
  { unfold solve_rigid in STEP. destruct (spine E.(equation_lhs)) as [M Ms]. destruct (spine E.(equation_rhs)) as [M' Ms']. simpl.
    destruct (rigid_head_equal M M') eqn: EQUAL; [ | reflexivity].
    destruct (pair_equations E.(equation_context) Ms Ms'); discriminate.
  }
  eapply state_correct_failure; [exact CORRECT | ]. intros rho TYPED' SOLVES.
  unfold kernel_constraints in SOLVES. rewrite PENDING in SOLVES. simpl app in SOLVES. rewrite _solves_closed_cons in SOLVES. destruct SOLVES as (EQUAL & REST).
  eapply rigid_clash_no_solution; [exact TYPED' | exact ATOM | exact ATOM' | exact CLASH | exact EQUAL].
Qed.

End PATTERN_RIGIDITY.

Section RESTRICTION_TYPING.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma apps_variables_free (M : term) (xs : list name) (x : name)
  : is_free_in x (apps M (map (@Var_trm extended_language) xs)) = true <-> is_free_in x M = true \/ In x xs.
Proof.
  revert M. induction xs as [ | x' xs IH]; intros M; simpl.
  - tauto.
  - rewrite IH. simpl. rewrite orb_true_iff, eqb_spec. intuition congruence.
Qed.

Lemma abstract_type_lookup (Gamma : context) (xs : list name) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  : forall x : name, In x xs -> exists A'' : term_type, L.lookup x Gamma = Some A''.
Proof.
  revert A' TYPE. induction xs as [ | x xs IH]; intros A' TYPE x' IN; [contradiction | ].
  rewrite abstract_type_cons in TYPE. destruct (L.lookup x Gamma) as [A'' | ] eqn: LOOKUP; [ | discriminate].
  destruct (abstract_type Gamma xs A) as [A''' | ] eqn: TYPE'; [ | discriminate].
  destruct IN as [EQ | IN].
  - subst x'. now exists A''.
  - eapply IH; [reflexivity | exact IN].
Qed.

Lemma abstract_type_exists (Gamma : context) (xs : list name) (A : term_type)
  (LOOKUPS : forall x : name, In x xs -> exists A' : term_type, L.lookup x Gamma = Some A')
  : exists A' : term_type, abstract_type Gamma xs A = Some A'.
Proof.
  induction xs as [ | x xs IH]; [now exists A | ].
  rewrite abstract_type_cons.
  assert (IN : In x (x :: xs)) by now left.
  obtain (A' & LOOKUP) with IN by LOOKUPS. rewrite LOOKUP.
  assert (LOOKUPS' : forall x' : name, In x' xs -> exists A' : term_type, L.lookup x' Gamma = Some A').
  { intros x' IN'. apply LOOKUPS. now right. }
  obtain (A'' & TYPE) with LOOKUPS' by IH. rewrite TYPE. now exists ((A' -> A'')%typ).
Qed.

Lemma abstract_type_subset (Gamma : context) (xs : list name) (xs' : list name) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (SUBSET : incl xs' xs)
  : exists A'' : term_type, abstract_type Gamma xs' A = Some A''.
Proof.
  apply abstract_type_exists. intros x IN.
  eapply abstract_type_lookup; [exact TYPE | now apply SUBSET].
Qed.

Lemma restriction_image_typed (Gamma : context) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (M : term)
  (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
  (TYPE' : abstract_type Gamma xs' (type_result (meta_signature X)) = Some (meta_signature X'))
  (SUBSET : incl xs' xs)
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) = Some M)
  : Typing [] M (meta_signature X).
Proof.
  eapply abstract_names_closed_typing; [ | exact ABSTRACT | exact TYPE | ].
  - eapply spine_typing_apps.
    + exact (abstract_type_spine_typing Gamma xs' (type_result (meta_signature X)) (meta_signature X') TYPE').
    + exact (@Con_typ extended_language Gamma (flexible X')).
  - intros x FREE. rewrite apps_variables_free in FREE. destruct FREE as [FREE | IN]; [discriminate | now apply SUBSET].
Defined.

Lemma restriction_image_metas (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (M : term)
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X)) (map (@Var_trm extended_language) xs')) = Some M)
  : metas M = [X].
Proof.
  obtain EQ with ABSTRACT by abstract_names_metas. rewrite EQ.
  rewrite metas_apps_variables. reflexivity.
Qed.

Lemma common_positions_left (xs : list name) (xs' : list name)
  : incl (common_positions xs xs') xs.
Proof.
  revert xs'. induction xs as [ | x xs IH]; intros [ | x' xs']; simpl.
  - intros x IN. contradiction.
  - intros x IN. contradiction.
  - intros x' IN. contradiction.
  - destruct (name_hasEqDec x x'); intros x'' IN.
    + destruct IN as [EQ | IN]; [now left | right]. now apply IH with (xs' := xs').
    + right. now apply IH with (xs' := xs').
Qed.

Lemma common_positions_right (xs : list name) (xs' : list name)
  : incl (common_positions xs xs') xs'.
Proof.
  revert xs'. induction xs as [ | x xs IH]; intros [ | x' xs']; simpl.
  - intros x IN. contradiction.
  - intros x IN. contradiction.
  - intros x' IN. contradiction.
  - destruct (name_hasEqDec x x') as [EQ | NE]; intros x'' IN.
    + subst x'. destruct IN as [EQ | IN]; [now left | right]. now apply IH with (xs' := xs').
    + right. now apply IH with (xs' := xs').
Qed.

End RESTRICTION_TYPING.

Section PATTERN_INVARIANTS.

Context {L : language}.

Lemma convertible_variable_free (Gamma : ctx L) (M : trm L) (x : name)
  (CONVERTIBLE : convertible Gamma M (Var_trm x))
  : is_free_in x M = true.
Proof.
  destruct (is_free_in x M) eqn: FREE; [reflexivity | ].
  destruct CONVERTIBLE as [A T T' EQUAL].
  set (x' := Name.fresh_nm_variant1 [x]).
  set (r := fun x'' : name => if B.decide (x'' = x) then x' else x'').
  set (rho := sem_reflected_env Gamma (fun x'' : name => x'')).
  set (rho' := sem_reflected_env Gamma r).
  assert (ENV : sem_env_rel rho rho) by now apply sem_reflected_env_related.
  assert (ENV' : sem_env_rel rho' rho') by now apply sem_reflected_env_related.
  assert (REL : sem_rel A (sem_denote T rho) (sem_denote T rho')).
  { eapply sem_denote_context with (AGREE := fun x'' => fun A' => fun FREE' => fun LOOKUP => LOOKUP).
    intros x'' A' LOOKUP LOOKUP' FREE'. unfold rho, rho', sem_reflected_env.
    apply sem_reflect_rel. intros k. unfold r.
    destruct (B.decide (x'' = x)) as [EQ | NE]; [ | reflexivity].
    subst x''. congruence.
  }
  assert (REL' : sem_rel A (sem_denote T' rho) (sem_denote T' rho')).
  { eapply sem_rel_trans.
    - apply sem_rel_sym. eapply sem_equality; [exact EQUAL | exact ENV].
    - eapply sem_rel_trans; [exact REL | ]. eapply sem_equality; [exact EQUAL | exact ENV'].
  }
  rewrite Typing_proof_unique with (TYPING := T') (TYPING' := Var_typ Gamma x A (Typing_encode T')) in REL'.
  simpl in REL'. unfold rho, rho', sem_reflected_env in REL'.
  pose proof (sem_quote_rel A _ _ REL' 0) as EQ.
  apply f_equal with (f := rigid_head) in EQ.
  rewrite sem_reflect_rigid_head with (M := Var_trm x) in EQ by reflexivity.
  rewrite sem_reflect_rigid_head with (M := Var_trm (r x)) in EQ by reflexivity.
  assert (EQ' : x = x').
  { unfold r in EQ. destruct (B.decide (x = x)); congruence. }
  pose proof (Name.fresh_nm_variant1_notin [x]) as FRESH. fold x' in FRESH.
  exfalso. apply FRESH. simpl. now left.
Qed.

Context (is_flexible : L.(constants) -> bool).

Lemma pattern_shape_flexible_free (Gamma : ctx L) (xs : list name) (M : trm L) (xs' : list name)
  (SHAPE : pattern_shape is_flexible Gamma xs M (flexible_pattern_view xs'))
  : forall x : name, In x xs' -> is_free_in x M = true.
Proof.
  remember (flexible_pattern_view xs') as v eqn: VIEW. revert xs' VIEW.
  induction SHAPE; intros xs'' VIEW x' IN; inv VIEW.
  - contradiction.
  - rewrite in_app_iff in IN. destruct IN as [IN | IN].
    + apply is_free_in_App_l. eapply IHSHAPE; [reflexivity | exact IN].
    + simpl in IN. destruct IN as [EQ | IN]; [subst x' | contradiction].
      apply is_free_in_App_r. eapply convertible_variable_free. exact ARGUMENT.
Qed.

Lemma pattern_shape_context (Gamma : ctx L) (xs : list name) (M : trm L) (v : pattern_view)
  (SHAPE : pattern_shape is_flexible Gamma xs M v)
  : forall Gamma' : ctx L, forall xs' : list name, (forall x : name, forall A : typ L, is_free_in x M = true -> Lookup x A Gamma -> Lookup x A Gamma') -> (forall x : name, is_free_in x M = true -> In x xs -> In x xs') -> pattern_shape is_flexible Gamma' xs' M v.
Proof.
  induction SHAPE; intros Gamma' xs'' AGREE SCOPE.
  - econs.
  - econs 2. exact RIGID.
  - econs 3. exact FLEXIBLE.
  - eapply pattern_shape_RigidApp.
    + apply IHSHAPE1.
      * intros x A FREE LOOKUP. apply AGREE; [now apply is_free_in_App_l | exact LOOKUP].
      * intros x FREE IN. apply SCOPE; [now apply is_free_in_App_l | exact IN].
    + apply IHSHAPE2.
      * intros x A FREE LOOKUP. apply AGREE; [now apply is_free_in_App_r | exact LOOKUP].
      * intros x FREE IN. apply SCOPE; [now apply is_free_in_App_r | exact IN].
  - eapply pattern_shape_FlexApp.
    + apply IHSHAPE.
      * intros x' A FREE LOOKUP. apply AGREE; [now apply is_free_in_App_l | exact LOOKUP].
      * intros x' FREE IN. apply SCOPE; [now apply is_free_in_App_l | exact IN].
    + apply SCOPE; [ | exact IN_SCOPE]. apply is_free_in_App_r. eapply convertible_variable_free. exact ARGUMENT.
    + destruct ARGUMENT as [A T T' EQUAL].
      assert (AGREE' : forall x' : name, forall A' : typ L, (is_free_in x' M' = true \/ is_free_in x' (Var_trm x) = true) -> Lookup x' A' Gamma -> Lookup x' A' Gamma').
      { intros x' A' FREE LOOKUP. apply AGREE; [ | exact LOOKUP]. apply is_free_in_App_r.
        destruct FREE as [FREE | FREE]; [exact FREE | ].
        simpl in FREE. rewrite eqb_spec in FREE. subst x'.
        apply convertible_variable_free with (Gamma := Gamma). econs; eassumption.
      }
      assert (EQUAL' : Gamma' ⊢ M' = Var_trm x ⦂ A) by now apply equality_context_invariance with (Gamma := Gamma).
      obtain ([U] & [U']) with EQUAL' by equality_typing. econs; eassumption.
    + exact DISTINCT.
  - eapply pattern_shape_Lam. apply IHSHAPE.
    + intros x' A' FREE LOOKUP. pattern LOOKUP. revert LOOKUP. eapply Lookup_cons.
      * intros EQ EQ'. subst x' A'. econs 1; reflexivity.
      * intros NE LOOKUP. econs 2; [exact NE | ]. apply AGREE; [ | exact LOOKUP].
        apply is_free_in_Lam_intro; [ | exact FREE]. now rewrite <- Name.ne_iff.
    + intros x' FREE IN. destruct IN as [EQ | IN].
      * now left.
      * destruct (B.decide (x' = x)) as [EQ | NE]; [now left | ].
        right. apply SCOPE; [ | exact IN]. now apply is_free_in_Lam_intro.
Qed.

Definition rename_pattern_view (r : name -> name) (v : pattern_view) : pattern_view :=
  match v with
  | rigid_view => rigid_view
  | flexible_pattern_view xs => flexible_pattern_view (map r xs)
  | abstraction_view => abstraction_view
  end.

Lemma pattern_shape_subst_vars (Gamma : ctx L) (xs : list name) (M : trm L) (v : pattern_view)
  (SHAPE : pattern_shape is_flexible Gamma xs M v)
  : forall Gamma' : ctx L, forall xs' : list name, forall s : subst L, forall r : name -> name, (forall x : name, s x = Var_trm (r x)) -> (forall x : name, forall x' : name, is_free_in x M = true -> is_free_in x' M = true -> r x = r x' -> x = x') -> (forall x : name, forall A : typ L, is_free_in x M = true -> Lookup x A Gamma -> Typing Gamma' (s x) A) -> (forall x : name, is_free_in x M = true -> In x xs -> In (r x) xs') -> pattern_shape is_flexible Gamma' xs' (subst_trm s M) (rename_pattern_view r v).
Proof.
  induction SHAPE; intros Gamma' xs'' s r VARS INJECTIVE TYPED SCOPE; simpl.
  - rewrite VARS. econs.
  - econs 2. exact RIGID.
  - econs 3. exact FLEXIBLE.
  - eapply pattern_shape_RigidApp.
    + apply IHSHAPE1 with (r := r); [exact VARS | | | ].
      * intros x x' FREE FREE' EQ. apply INJECTIVE; [now apply is_free_in_App_l | now apply is_free_in_App_l | exact EQ].
      * intros x A FREE LOOKUP. apply TYPED; [now apply is_free_in_App_l | exact LOOKUP].
      * intros x FREE IN. apply SCOPE; [now apply is_free_in_App_l | exact IN].
    + apply IHSHAPE2 with (r := r); [exact VARS | | | ].
      * intros x x' FREE FREE' EQ. apply INJECTIVE; [now apply is_free_in_App_r | now apply is_free_in_App_r | exact EQ].
      * intros x A FREE LOOKUP. apply TYPED; [now apply is_free_in_App_r | exact LOOKUP].
      * intros x FREE IN. apply SCOPE; [now apply is_free_in_App_r | exact IN].
  - rewrite map_app. simpl. eapply pattern_shape_FlexApp.
    + apply IHSHAPE with (r := r); [exact VARS | | | ].
      * intros x' x''' FREE FREE' EQ. apply INJECTIVE; [now apply is_free_in_App_l | now apply is_free_in_App_l | exact EQ].
      * intros x' A FREE LOOKUP. apply TYPED; [now apply is_free_in_App_l | exact LOOKUP].
      * intros x' FREE IN. apply SCOPE; [now apply is_free_in_App_l | exact IN].
    + apply SCOPE; [ | exact IN_SCOPE]. apply is_free_in_App_r. eapply convertible_variable_free. exact ARGUMENT.
    + destruct ARGUMENT as [A T T' EQUAL].
      assert (TYPED' : forall x' : name, forall A' : typ L, (is_free_in x' M' = true \/ is_free_in x' (Var_trm x) = true) -> Lookup x' A' Gamma -> Typing Gamma' (s x') A').
      { intros x' A' FREE LOOKUP. apply TYPED; [ | exact LOOKUP]. apply is_free_in_App_r.
        destruct FREE as [FREE | FREE]; [exact FREE | ]. simpl in FREE. rewrite eqb_spec in FREE. subst x'.
        apply convertible_variable_free with (Gamma := Gamma). econs; eassumption.
      }
      obtain EQUAL' with EQUAL TYPED' by equality_subst_free. simpl in EQUAL'. rewrite VARS in EQUAL'.
      obtain ([U] & [U']) with EQUAL' by equality_typing. econs; eassumption.
    + intros IN. rewrite in_map_iff in IN. destruct IN as (x' & EQ & IN).
      apply DISTINCT. assert (EQ' : x' = x).
      { apply INJECTIVE; [ | | exact EQ].
        - apply is_free_in_App_l. eapply pattern_shape_flexible_free; [exact SHAPE | exact IN].
        - apply is_free_in_App_r. eapply convertible_variable_free. exact ARGUMENT.
      }
      now subst x'.
  - set (z := chi s (Lam_trm x A M)).
    set (r' := fun x' : name => if B.decide (x' = x) then z else r x').
    eapply pattern_shape_Lam. apply IHSHAPE with (r := r').
    + intros x'. unfold cons_subst, r'. destruct (B.decide (x' = x)); [reflexivity | apply VARS].
    + intros x' x''' FREE FREE' EQ. unfold r' in EQ.
      destruct (B.decide (x' = x)) as [EQ' | NE]; destruct (B.decide (x''' = x)) as [EQ'' | NE'].
      * congruence.
      * subst x'. assert (NOT_FREE : is_free_in z (s x''') = false).
        { unfold z. apply chi_not_free. rewrite <- is_free_in_iff. now apply is_free_in_Lam_intro. }
        rewrite VARS, EQ in NOT_FREE. rewrite is_free_in_Var_refl in NOT_FREE. discriminate.
      * subst x'''. assert (NOT_FREE : is_free_in z (s x') = false).
        { unfold z. apply chi_not_free. rewrite <- is_free_in_iff. now apply is_free_in_Lam_intro. }
        rewrite VARS, <- EQ in NOT_FREE. rewrite is_free_in_Var_refl in NOT_FREE. discriminate.
      * apply INJECTIVE; [now apply is_free_in_Lam_intro | now apply is_free_in_Lam_intro | exact EQ].
    + apply substitution_body_typing. exact TYPED.
    + intros x' FREE IN. unfold r'. destruct (B.decide (x' = x)) as [EQ | NE]; [now left | ].
      right. apply SCOPE; [now apply is_free_in_Lam_intro | ].
      destruct IN as [EQ | IN]; [congruence | exact IN].
Qed.

Lemma pattern_shape_rename_body (Gamma : ctx L) (xs : list name) (x : name) (x' : name) (A : typ L) (M : trm L) (v : pattern_view)
  (SHAPE : pattern_shape is_flexible ((x, A) :: Gamma) (x :: xs) M v)
  (FRESH : is_free_in x' (Lam_trm x A M) = false)
  : pattern is_flexible ((x', A) :: Gamma) (x' :: xs) (subst_trm (one_subst x (Var_trm x')) M).
Proof.
  set (r := fun x'' : name => if B.decide (x'' = x) then x' else x'').
  eapply pattern_intro with (v := rename_pattern_view r v).
  apply pattern_shape_subst_vars with (Gamma := (x, A) :: Gamma) (xs := x :: xs); [exact SHAPE | | | | ].
  - intros x''. unfold one_subst, cons_subst, nil_subst, r. destruct (B.decide (x'' = x)); reflexivity.
  - intros x'' x''' FREE FREE' EQ. unfold r in EQ.
    destruct (B.decide (x'' = x)) as [EQ' | NE]; destruct (B.decide (x''' = x)) as [EQ'' | NE'].
    + congruence.
    + subst x'' x'''. assert (FREE'' : is_free_in x' (Lam_trm x A M) = true) by now apply is_free_in_Lam_intro. congruence.
    + subst x'' x'''. assert (FREE'' : is_free_in x' (Lam_trm x A M) = true) by now apply is_free_in_Lam_intro. congruence.
    + exact EQ.
  - intros x'' A' FREE LOOKUP. unfold one_subst, cons_subst, nil_subst.
    destruct (B.decide (x'' = x)) as [EQ | NE].
    + subst x''. econs 1.
      assert (LOOKUP' : Lookup x A ((x, A) :: Gamma)) by now econs 1.
      obtain EQ with LOOKUP LOOKUP' by Lookup_unique. subst A'. econs 1; reflexivity.
    + econs 1. econs 2.
      * rewrite Name.ne_iff. intros EQ. subst x''.
        assert (FREE' : is_free_in x' (Lam_trm x A M) = true) by now apply is_free_in_Lam_intro. congruence.
      * pattern LOOKUP. revert LOOKUP. eapply Lookup_cons.
        { intros EQ. contradiction. }
        { intros _ LOOKUP. exact LOOKUP. }
  - intros x'' FREE IN. unfold r. destruct (B.decide (x'' = x)) as [EQ | NE]; [now left | ].
    right. destruct IN as [EQ | IN]; [congruence | exact IN].
Qed.

Lemma pattern_shape_alpha (Gamma : ctx L) (xs : list name) (M : trm L) (M' : trm L) (v : pattern_view)
  (SHAPE : pattern_shape is_flexible Gamma xs M v)
  (ALPHA : alpha_equiv M M')
  : pattern_shape is_flexible Gamma xs M' v.
Proof.
  revert Gamma xs M' v SHAPE ALPHA. pattern M. revert M. eapply trm_height_lt_ind.
  intros M IH Gamma xs M' v SHAPE ALPHA. destruct SHAPE.
  - obtain EQ with ALPHA by alpha_equiv_Var_inv. subst M'. econs.
  - obtain EQ with ALPHA by alpha_equiv_Con_inv. subst M'. econs 2. exact RIGID.
  - obtain EQ with ALPHA by alpha_equiv_Con_inv. subst M'. econs 3. exact FLEXIBLE.
  - obtain (M''' & M'''' & EQ & ALPHA1 & ALPHA2) with ALPHA by alpha_equiv_App_inv. subst M'.
    eapply pattern_shape_RigidApp.
    + eapply IH; [ | exact SHAPE1 | exact ALPHA1]. simpl. lia.
    + eapply IH; [ | exact SHAPE2 | exact ALPHA2]. simpl. lia.
  - obtain (M''' & M'''' & EQ & ALPHA1 & ALPHA2) with ALPHA by alpha_equiv_App_inv. subst M'.
    eapply pattern_shape_FlexApp.
    + eapply IH; [ | exact SHAPE | exact ALPHA1]. simpl. lia.
    + exact IN_SCOPE.
    + eapply convertible_alpha_left; [exact ALPHA2 | exact ARGUMENT].
    + exact DISTINCT.
  - obtain (x' & M'' & z & EQ & BODY) with ALPHA by alpha_equiv_Lam_inv. subst M'.
    assert (FRESH : is_free_in x' (Lam_trm x A M) = false).
    { rewrite alpha_equiv_is_free_in with (M' := Lam_trm x' A M'') by exact ALPHA. apply is_free_in_Lam_self. }
    obtain [v' RENAMED] with SHAPE FRESH by pattern_shape_rename_body.
    assert (BODY_ALPHA : alpha_equiv (subst_trm (one_subst x (Var_trm x')) M) M'').
    { symmetry. apply alpha_equiv_Lam_inv_body_left with (ty := A). now symmetry. }
    eapply pattern_shape_Lam. eapply IH; [ | exact RENAMED | exact BODY_ALPHA].
    rewrite trm_height_rename. simpl. lia.
Qed.

Corollary pattern_alpha (Gamma : ctx L) (xs : list name) (M : trm L) (M' : trm L)
  (PATTERN : pattern is_flexible Gamma xs M)
  (ALPHA : alpha_equiv M M')
  : pattern is_flexible Gamma xs M'.
Proof.
  destruct PATTERN as [v SHAPE]. econs. eapply pattern_shape_alpha; eassumption.
Qed.

Corollary patternb_alpha (Gamma : ctx L) (xs : list name) (M : trm L) (M' : trm L)
  (ALPHA : alpha_equiv M M')
  : patternb is_flexible Gamma xs M = patternb is_flexible Gamma xs M'.
Proof.
  apply Bool.eq_true_iff_eq. rewrite !patternb_spec. split; intros PATTERN.
  - eapply pattern_alpha; [exact PATTERN | exact ALPHA].
  - eapply pattern_alpha; [exact PATTERN | now symmetry].
Qed.

Lemma pattern_subst1_rename_body (Gamma : ctx L) (xs : list name) (x : name) (x' : name) (A : typ L) (M : trm L)
  (PATTERN : pattern is_flexible ((x, A) :: Gamma) (x :: xs) M)
  (FRESH : is_free_in x' (Lam_trm x A M) = false)
  : pattern is_flexible ((x', A) :: Gamma) (x' :: xs) (subst1 x (Var_trm x') M).
Proof.
  destruct PATTERN as [v SHAPE]. eapply pattern_alpha with (M := subst_trm (one_subst x (Var_trm x')) M).
  - eapply pattern_shape_rename_body; [exact SHAPE | exact FRESH].
  - symmetry. apply subst1_nice.
Qed.

End PATTERN_INVARIANTS.

Section LAMBDA_INVARIANTS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Corollary metas_subst1_rename (M : term) (x : name) (x' : name)
  : metas (subst1 x (Var_trm x') M) = metas M.
Proof.
  rewrite metas_alpha with (M' := subst_trm (one_subst x (Var_trm x')) M) by now apply subst1_nice.
  apply metas_subst_vars. intros x''. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (x'' = x)); eexists; reflexivity.
Qed.

Lemma checked_equation_normal (Gamma : context) (M : term) (M' : term) (A : term_type) (E : eqn)
  (NORMAL : typNf Gamma M A)
  (NORMAL' : typNf Gamma M' A)
  (CHECK : checked_equation Gamma M M' = Some E)
  : equation_normal E.
Proof.
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
  pose proof E.(equation_lhs_typing) as T. rewrite CONTEXT, LHS in T.
  obtain [T'] with NORMAL by typNf_Typing.
  pose proof (Typing_unique Gamma M E.(equation_type) A T T') as EQ.
  econs; rewrite CONTEXT, EQ; [now rewrite LHS | now rewrite RHS].
Qed.

Lemma checked_equation_pattern (Gamma : context) (M : term) (M' : term) (E : eqn)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M)
  (PATTERN' : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M')
  (CHECK : checked_equation Gamma M M' = Some E)
  : equation_pattern E.
Proof.
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
  econs; rewrite CONTEXT; [now rewrite LHS | now rewrite RHS].
Qed.

Lemma state_well_formed_replace_pending (Es : problem) (s : kernel_state) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (NORMAL : Forall equation_normal Es')
  (SUPPORT : incl (problem_metas Es') (problem_metas s.(pending_equations)))
  : state_well_formed Es (replace_pending s Es').
Proof.
  destruct WELL_FORMED as [TYPED NORMAL' DISTINCT FRESH PENDING ACCUMULATED].
  unfold kernel_constraints in NORMAL', PENDING. rewrite Forall_app in NORMAL'.
  econs; simpl; try assumption; unfold kernel_constraints; simpl.
  - rewrite Forall_app. tauto.
  - intros X IN. apply PENDING. unfold problem_metas in IN |- *. rewrite !flat_map_app, in_app_iff in IN |- *.
    destruct IN as [IN | IN].
    + left. now apply SUPPORT.
    + now right.
Qed.

Lemma discard_equation_well_formed (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  : state_well_formed Es (replace_pending s Es').
Proof.
  destruct WELL_FORMED as [TYPED NORMAL DISTINCT FRESH SUPPORT ACCUMULATED].
  unfold kernel_constraints in NORMAL, SUPPORT. rewrite PENDING in NORMAL, SUPPORT. simpl in NORMAL, SUPPORT.
  inv NORMAL. econs; simpl; try assumption; unfold kernel_constraints; simpl.
  intros X IN. apply SUPPORT. simpl. apply in_or_app. now right.
Qed.

Lemma lambda_equation_normal (E : eqn) (E' : eqn) (x : name) (x' : name) (x'' : name) (A : term_type) (M : term) (M' : term)
  (NORMAL : equation_normal E)
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A M')
  (FRESH : is_free_in x'' (Lam_trm x A M) = false)
  (FRESH' : is_free_in x'' (Lam_trm x' A M') = false)
  (CHECK : checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M') = Some E')
  : equation_normal E'.
Proof.
  destruct NORMAL as [NORMAL NORMAL']. rewrite LHS in NORMAL. rewrite RHS in NORMAL'.
  pose proof E.(equation_lhs_typing) as T. rewrite LHS in T.
  pose proof (Typing_encode T) as (A' & BODY & TYPE). red in TYPE.
  rewrite TYPE in NORMAL, NORMAL'. inv NORMAL.
  - match goal with H : typNe _ (Lam_trm _ _ _) _ |- _ => inv H end.
  - inv NORMAL'.
    + match goal with H : typNe _ (Lam_trm _ _ _) _ |- _ => inv H end.
    + eapply checked_equation_normal; [ | | exact CHECK]; eapply typNf_subst1_rename_body; eassumption.
Qed.

Lemma lambda_equation_pattern (E : eqn) (E' : eqn) (x : name) (x' : name) (x'' : name) (A : term_type) (M : term) (M' : term)
  (PATTERN : equation_pattern E)
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A M')
  (FRESH : is_free_in x'' (Lam_trm x A M) = false)
  (FRESH' : is_free_in x'' (Lam_trm x' A M') = false)
  (CHECK : checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M') = Some E')
  : equation_pattern E'.
Proof.
  destruct PATTERN as [[v SHAPE] [v' SHAPE']]. rewrite LHS in SHAPE. rewrite RHS in SHAPE'.
  inv SHAPE. inv SHAPE'. eapply checked_equation_pattern; [ | | exact CHECK]; simpl.
  - eapply pattern_subst1_rename_body; [ | exact FRESH]. econs. eassumption.
  - eapply pattern_subst1_rename_body; [ | exact FRESH']. econs. eassumption.
Qed.

Lemma lambda_equation_well_formed (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (E' : eqn) (x : name) (x' : name) (x'' : name) (A : term_type) (M : term) (M' : term)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A M')
  (FRESH : is_free_in x'' (Lam_trm x A M) = false)
  (FRESH' : is_free_in x'' (Lam_trm x' A M') = false)
  (CHECK : checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M') = Some E')
  : state_well_formed Es (replace_pending s (E' :: Es')).
Proof.
  destruct WELL_FORMED as [TYPED NORMAL DISTINCT FRESH_META SUPPORT ACCUMULATED].
  unfold kernel_constraints in NORMAL, SUPPORT. rewrite PENDING in NORMAL, SUPPORT. simpl in NORMAL, SUPPORT. inv NORMAL.
  econs; simpl; try assumption; unfold kernel_constraints; simpl.
  - econs; [ | eassumption]. eapply lambda_equation_normal; eassumption.
  - intros X IN. apply SUPPORT. simpl in IN |- *.
    obtain [CONTEXT LHS' RHS'] with CHECK by checked_equation_fields.
    rewrite LHS', RHS', !metas_subst1_rename in IN. now rewrite LHS, RHS.
Qed.

End LAMBDA_INVARIANTS.

Section STRUCTURAL_TOTALITY.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma checked_equation_complete (Gamma : context) (M : term) (M' : term) (A : term_type)
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  : exists E : eqn, checked_equation Gamma M M' = Some E.
Proof.
  unfold checked_equation, check_equation_certified.
  pose proof (TypeInfer_eq_Some_intro Gamma M A T) as INFER.
  pose proof (TypeInfer_eq_Some_intro Gamma M' A T') as INFER'.
  unfold TypeInfer in INFER, INFER'.
  destruct (infer_typing Gamma M) as [[A' U] | ]; simpl in INFER; [ | discriminate].
  destruct (infer_typing Gamma M') as [[A'' U'] | ]; simpl in INFER'; [ | discriminate].
  injection INFER as <-. injection INFER' as <-.
  destruct (typ_hasEqDec A'' A'') as [EQ | NE]; [ | contradiction].
  assert (EQ' : EQ = eq_refl) by now apply Eqdep_dec.UIP_dec; apply typ_hasEqDec.
  subst EQ. now eexists.
Qed.

Lemma pair_equations_typed_spines (Gamma : context) (A : term_type) (Ms : list term) (A' : term_type)
  (ARGUMENTS : spine_typing Gamma A Ms A')
  : forall Ms' : list term, spine_typing Gamma A Ms' A' -> exists Es : problem, pair_equations Gamma Ms Ms' = Some Es.
Proof.
  induction ARGUMENTS; intros Ms' ARGUMENTS'; destruct Ms' as [ | M' Ms']; simpl.
  - now exists [].
  - obtain ARITY with ARGUMENTS' by spine_typing_arity. simpl in ARITY. lia.
  - inv ARGUMENTS'. obtain ARITY with ARGUMENTS by spine_typing_arity. simpl in ARITY. lia.
  - inv ARGUMENTS'.
    obtain (E & CHECK) with ARGUMENT ARGUMENT0 by checked_equation_complete.
    obtain (Es & PAIRS) with ARGUMENTS0 by IHARGUMENTS.
    rewrite CHECK, PAIRS. now exists (E :: Es).
Qed.

Lemma pair_equations_complete (Gamma : context) (M : term) (Ms : list term) (Ms' : list term) (A : term_type)
  (T : Typing Gamma (apps M Ms) A)
  (T' : Typing Gamma (apps M Ms') A)
  : exists Es : problem, pair_equations Gamma Ms Ms' = Some Es.
Proof.
  obtain [A' HEAD ARGUMENTS] with T by typing_apps.
  obtain [A'' HEAD' ARGUMENTS'] with T' by typing_apps.
  obtain EQ with HEAD HEAD' by Typing_unique. subst A''.
  eapply pair_equations_typed_spines; [exact ARGUMENTS | exact ARGUMENTS'].
Qed.

Lemma solve_rigid_no_invalid (s : kernel_state) (E : eqn) (Es : problem)
  : solve_rigid s E Es ≠ kernel_failed invalid_problem.
Proof.
  unfold solve_rigid. destruct (spine E.(equation_lhs)) as [M Ms] eqn: SPINE.
  destruct (spine E.(equation_rhs)) as [M' Ms'] eqn: SPINE'.
  destruct (rigid_head_equal M M') eqn: EQUAL; [ | discriminate].
  obtain (EQ & ATOM) with EQUAL by rigid_head_equal_sound. subst M'.
  pose proof (spine_reconstruct E.(equation_lhs)) as LHS. rewrite SPINE in LHS. simpl in LHS.
  pose proof (spine_reconstruct E.(equation_rhs)) as RHS. rewrite SPINE' in RHS. simpl in RHS.
  pose proof E.(equation_lhs_typing) as T. rewrite <- LHS in T.
  pose proof E.(equation_rhs_typing) as T'. rewrite <- RHS in T'.
  obtain (Es' & PAIRS) with T T' by pair_equations_complete.
  rewrite PAIRS. discriminate.
Qed.

Lemma equation_lambda_domains (E : eqn) (x : name) (x' : name) (A : term_type) (A' : term_type) (M : term) (M' : term)
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A' M')
  : A = A'.
Proof.
  pose proof E.(equation_lhs_typing) as T. rewrite LHS in T.
  pose proof E.(equation_rhs_typing) as T'. rewrite RHS in T'.
  pose proof (Typing_encode T) as (A'' & BODY & TYPE). red in TYPE.
  pose proof (Typing_encode T') as (A''' & BODY' & TYPE'). red in TYPE'. congruence.
Qed.

Lemma normal_arrow_lambda (Gamma : context) (M : term) (A : term_type) (A' : term_type)
  (NORMAL : typNf Gamma M (A -> A')%typ)
  : exists x : name, exists M' : term, M = Lam_trm x A M'.
Proof.
  inv NORMAL.
  - simpl in ty_basic. lia.
  - now eexists; eexists.
Qed.

Lemma equation_lambda_shape (E : eqn) (x : name) (A : term_type) (M : term)
  (NORMAL : equation_normal E)
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  : exists x' : name, exists M' : term, E.(equation_rhs) = Lam_trm x' A M'.
Proof.
  destruct NORMAL as [NORMAL NORMAL'].
  pose proof E.(equation_lhs_typing) as T. rewrite LHS in T.
  pose proof (Typing_encode T) as (A' & BODY & TYPE). red in TYPE.
  rewrite TYPE in NORMAL'. exact (normal_arrow_lambda E.(equation_context) E.(equation_rhs) A A' NORMAL').
Qed.

Lemma equation_lambda_shape_right (E : eqn) (x : name) (A : term_type) (M : term)
  (NORMAL : equation_normal E)
  (RHS : E.(equation_rhs) = Lam_trm x A M)
  : exists x' : name, exists M' : term, E.(equation_lhs) = Lam_trm x' A M'.
Proof.
  destruct NORMAL as [NORMAL NORMAL'].
  pose proof E.(equation_rhs_typing) as T. rewrite RHS in T.
  pose proof (Typing_encode T) as (A' & BODY & TYPE). red in TYPE.
  rewrite TYPE in NORMAL. exact (normal_arrow_lambda E.(equation_context) E.(equation_lhs) A A' NORMAL).
Qed.

Lemma lambda_checked_equation_complete (E : eqn) (x : name) (x' : name) (A : term_type) (M : term) (M' : term)
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A M')
  (x'' := Name.fresh_nm_variant1 (context_names E.(equation_context) ++ FVs M ++ FVs M' ++ [x; x']))
  : exists E' : eqn, checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M') = Some E'.
Proof.
  pose proof (lambda_fresh_spec E.(equation_context) x x' A M M') as (FRESH_CONTEXT & FRESH & FRESH').
  fold x'' in FRESH_CONTEXT, FRESH, FRESH'.
  pose proof E.(equation_lhs_typing) as T. rewrite LHS in T.
  pose proof (Typing_encode T) as (A' & BODY & TYPE). red in TYPE.
  pose proof E.(equation_rhs_typing) as T'. rewrite RHS, TYPE in T'.
  pose proof (Typing_encode T') as (A'' & BODY' & TYPE'). red in TYPE'. injection TYPE' as <-.
  eapply checked_equation_complete.
  - eapply typing_rename_subst1; [exact BODY | exact FRESH].
  - eapply typing_rename_subst1; [exact BODY' | exact FRESH'].
Qed.

Lemma kernel_lambda_no_invalid (s : kernel_state) (E : eqn) (Es : problem) (x : name) (x' : name) (A : term_type) (A' : term_type) (M : term) (M' : term)
  (PENDING : s.(pending_equations) = E :: Es)
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A' M')
  : kernel_step s ≠ kernel_failed invalid_problem.
Proof.
  obtain EQ with LHS RHS by equation_lambda_domains. subst A'.
  unfold kernel_step. rewrite PENDING. destruct (equation_equalb E); [discriminate | ].
  unfold equation_readyb. rewrite LHS, RHS. destruct (typ_hasEqDec A A) as [EQ | NE]; [ | contradiction].
  obtain (E' & CHECK) with LHS RHS by lambda_checked_equation_complete.
  rewrite CHECK. discriminate.
Qed.

End STRUCTURAL_TOTALITY.

Section RESTRICTION_FACTOR.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma restriction_factors (Xs : list meta) (sigma : assignment) (Gamma : context) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (M : term) (M' : term)
  (TYPED : assignment_typed sigma)
  (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
  (TYPE' : abstract_type Gamma xs' (type_result (meta_signature X)) = Some (meta_signature X'))
  (SUBSET : incl xs' xs)
  (DISTINCT : NoDup xs)
  (FRESH : ~ In X' Xs)
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) = Some M)
  (EQUAL : Gamma ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs) = M' ⦂ type_result (meta_signature X))
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs')
  : factors_through Xs sigma (single_assignment X (_binding_image X M)).
Proof.
  obtain (_ & [TYPING']) with EQUAL by equality_typing.
  pose proof (abstract_names_exists Gamma xs' M' (type_result (meta_signature X)) (meta_signature X') TYPE') as (M'' & ABSTRACT').
  assert (TYPING'' : Typing [] M'' (meta_signature X')).
  { eapply abstract_names_closed_typing; [exact TYPING' | exact ABSTRACT' | exact TYPE' | exact SCOPE]. }
  set (rho := assignment_update X' (_binding_image X' M'') sigma).
  assert (TYPED' : assignment_typed rho).
  { unfold rho. apply assignment_update_typed; [exact (_binding_image_typing X' M'' TYPING'') | exact TYPED]. }
  pose proof (assignment_typed_closed sigma TYPED) as CLOSED.
  pose proof (assignment_typed_closed rho TYPED') as CLOSED'.
  pose proof (abstract_names_exists Gamma xs M' (type_result (meta_signature X)) (meta_signature X) TYPE) as (M''' & ABSTRACT'').
  assert (EQUAL' : Gamma ⊢ @lams extended_language (meta_context X) (sigma X) = M''' ⦂ meta_signature X).
  { eapply abstract_names_solution; [exact TYPE | exact ABSTRACT'' | | exact DISTINCT | | exact EQUAL].
    - eapply Typing_weakening; [exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)) | ]. intros x A LOOKUP. inv LOOKUP.
    - intros x IN. apply CLOSED.
  }
  assert (ABSTRACT''' : abstract_names Gamma xs (apps (@lams extended_language (meta_context X') (_binding_image X' M'')) (map (@Var_trm extended_language) xs')) = Some (_instantiate_closed rho M)).
  { pose proof (_abstract_names_instantiate_closed rho Gamma xs _ M ABSTRACT) as EQ.
    rewrite _instantiate_closed_apps, map_map in EQ. simpl in EQ.
    unfold rho at 1 in EQ. rewrite assignment_update_same in EQ. exact EQ.
  }
  assert (EQUAL'' : Gamma ⊢ M''' = _instantiate_closed rho M ⦂ meta_signature X).
  { eapply abstract_names_congr; [exact TYPE | exact ABSTRACT'' | exact ABSTRACT''' | ].
    apply equality_symmetric. apply _binding_image_evaluate; [exact TYPING'' | ].
    eapply @abstract_names_beta with (L := L); [exact TYPE' | exact ABSTRACT' | exact TYPING'].
  }
  assert (BINDING : [] ⊢ @lams extended_language (meta_context X) (sigma X) = _instantiate_closed rho M ⦂ meta_signature X).
  { eapply equality_context_invariance with (Gamma := Gamma).
    - eapply equality_transitive; [exact EQUAL' | exact EQUAL''].
    - intros x A FREE LOOKUP. exfalso. destruct FREE as [FREE | FREE].
      + rewrite CLOSED in FREE. discriminate.
      + rewrite _instantiate_closed_free in FREE by exact CLOSED'.
        rewrite abstract_names_free with (Gamma := Gamma) (xs := xs) in FREE by exact ABSTRACT.
        destruct FREE as (NOT_IN & FREE). rewrite apps_variables_free in FREE.
        destruct FREE as [FREE | IN]; [discriminate | ]. apply NOT_IN. now apply SUBSET.
  }
  eapply factors_through_intro with (rho := rho); [exact TYPED' | ].
  intros X'' IN. unfold assignment_compose, single_assignment.
  destruct (meta_hasEqDec X'' X) as [EQ | NE].
  - subst X''. rewrite assignment_update_same, _binding_image_instantiate.
    eapply equality_transitive.
    + apply equality_symmetric. exact (_binding_image_open X (sigma X) (TYPED X)).
    + apply _binding_image_congr. exact BINDING.
  - rewrite assignment_update_other by exact NE.
    eapply equality_transitive with (M' := rho X'').
    + unfold rho. rewrite assignment_update_other.
      * econs 1. apply TYPED.
      * intros EQ. subst X''. contradiction.
    + apply equality_symmetric. exact (assignment_compose_identity_right rho X'' TYPED').
Qed.

Lemma factors_residual_solution (Xs : list meta) (sigma : assignment) (sigma' : assignment) (Es : problem)
  (TYPED' : assignment_typed sigma')
  (TYPED : assignment_typed sigma)
  (SUPPORT : incl (problem_metas Es) Xs)
  (FACTOR : factors_through Xs sigma sigma')
  (SOLVES : solves sigma Es)
  : residual_solution Xs sigma sigma' (_instantiate_closed_problem sigma' TYPED' Es).
Proof.
  destruct FACTOR as [rho TYPED'' AGREE]. eapply residual_solution_intro with (rho := rho); [exact TYPED'' | | exact AGREE].
  rewrite _solves_instantiate_closed_problem with (TYPED := TYPED'').
  eapply solves_equiv_on; [exact TYPED | | | exact SOLVES].
  - now apply assignment_compose_typed.
  - intros X IN. apply AGREE. now apply SUPPORT.
Qed.

End RESTRICTION_FACTOR.

Section CHECKED_SEMANTICS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma checked_equation_unique (Gamma : context) (M : term) (M' : term) (A : term_type) (E : eqn)
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (CHECK : checked_equation Gamma M M' = Some E)
  : E = mk_equation Gamma A M M' T T'.
Proof.
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
  destruct E as [Gamma' A' N N' U U']. simpl in *. subst Gamma' N N'.
  pose proof (Typing_unique Gamma M A' A U T) as EQ. subst A'.
  rewrite Typing_proof_unique with (TYPING := U) (TYPING' := T).
  now rewrite Typing_proof_unique with (TYPING := U') (TYPING' := T').
Qed.

Lemma _instantiate_closed_equation_checked_unique (sigma : assignment) (E : eqn) (E' : eqn)
  (TYPED : assignment_typed sigma)
  (CHECK : _instantiate_closed_equation_checked sigma E = Some E')
  : E' = normalise_equation (_instantiate_closed_equation sigma TYPED E).
Proof.
  unfold _instantiate_closed_equation_checked in CHECK.
  destruct (checked_equation E.(equation_context) (_instantiate_closed sigma E.(equation_lhs)) (_instantiate_closed sigma E.(equation_rhs))) as [E'' | ] eqn: CHECK'; [ | discriminate].
  inv CHECK. f_equal. unfold _instantiate_closed_equation.
  eapply checked_equation_unique. exact CHECK'.
Qed.

Lemma _instantiate_closed_problem_checked_unique (sigma : assignment) (Es : problem) (Es' : problem)
  (TYPED : assignment_typed sigma)
  (CHECK : _instantiate_closed_problem_checked sigma Es = Some Es')
  : Es' = _instantiate_closed_problem sigma TYPED Es.
Proof.
  revert Es' CHECK. induction Es as [ | E Es IH]; intros Es' CHECK; simpl in CHECK.
  - inv CHECK. reflexivity.
  - destruct (_instantiate_closed_equation_checked sigma E) as [E' | ] eqn: CHECK'; [ | discriminate].
    destruct (_instantiate_closed_problem_checked sigma Es) as [Es'' | ] eqn: CHECK''; [ | discriminate].
    inv CHECK. unfold _instantiate_closed_problem at 1. simpl. f_equal.
    + eapply _instantiate_closed_equation_checked_unique. exact CHECK'.
    + apply IH. reflexivity.
Qed.

Lemma _instantiate_closed_problem_checked_solves (sigma : assignment) (sigma' : assignment) (Es : problem) (Es' : problem)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (CHECK : _instantiate_closed_problem_checked sigma' Es = Some Es')
  : solves sigma Es' <-> solves (assignment_compose sigma sigma') Es.
Proof.
  rewrite _instantiate_closed_problem_checked_unique with (TYPED := TYPED') (Es := Es) (Es' := Es') by exact CHECK.
  apply _solves_instantiate_closed_problem. exact TYPED.
Qed.

Lemma apply_assignment_requeues (s : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es : problem) (s' : kernel_state)
  (TYPED : assignment_typed sigma)
  (STEP : apply_assignment s sigma Xs n Es = kernel_next s')
  : s'.(pending_equations) = _instantiate_closed_problem sigma TYPED (Es ++ s.(postponed_equations)) /\ s'.(postponed_equations) = [] /\ s'.(accumulated_assignment) = assignment_compose sigma s.(accumulated_assignment).
Proof.
  unfold apply_assignment in STEP.
  destruct (_instantiate_closed_problem_checked sigma (Es ++ s.(postponed_equations))) as [Es' | ] eqn: CHECK; [ | discriminate].
  inv STEP. simpl. obtain EQ with TYPED CHECK by _instantiate_closed_problem_checked_unique.
  splits; [exact EQ | reflexivity | reflexivity].
Qed.

Lemma apply_assignment_requeues_solutions (s : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es : problem) (s' : kernel_state) (rho : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed rho)
  (STEP : apply_assignment s sigma Xs n Es = kernel_next s')
  : solves rho (kernel_constraints s') <-> solves (assignment_compose rho sigma) (Es ++ s.(postponed_equations)).
Proof.
  obtain (PENDING & POSTPONED & ASSIGNMENT) with TYPED STEP by apply_assignment_requeues.
  unfold kernel_constraints. rewrite PENDING, POSTPONED, app_nil_r.
  now apply _solves_instantiate_closed_problem.
Qed.

Lemma apply_assignment_correct (Es : problem) (s : kernel_state) (s' : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es' : problem)
  (TYPED : assignment_typed sigma)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (LIFT : forall rho : assignment, assignment_typed rho -> solves (assignment_compose rho sigma) (Es' ++ s.(postponed_equations)) -> solves (assignment_compose rho sigma) (kernel_constraints s))
  (FACTOR : forall rho : assignment, assignment_typed rho -> solves rho (kernel_constraints s) -> residual_solution s.(active_metas) rho sigma (_instantiate_closed_problem sigma TYPED (Es' ++ s.(postponed_equations))))
  (STEP : apply_assignment s sigma Xs n Es' = kernel_next s')
  : state_correct Es s'.
Proof.
  unfold apply_assignment in STEP.
  destruct (_instantiate_closed_problem_checked sigma (Es' ++ s.(postponed_equations))) as [Es'' | ] eqn: CHECK; [ | discriminate].
  inv STEP. simpl.
  obtain EQ with TYPED CHECK by _instantiate_closed_problem_checked_unique. subst Es''.
  destruct CORRECT as [TYPED' LIFT' FACTOR'].
  destruct WELL_FORMED as [_ _ _ _ _ SUPPORT]. econs; simpl; unfold kernel_constraints; simpl; rewrite ?app_nil_r.
  - now apply assignment_compose_typed.
  - intros rho TYPED_RHO SOLVES.
    rewrite _solves_instantiate_closed_problem with (TYPED := TYPED_RHO) in SOLVES.
    obtain SOLVES' with TYPED_RHO SOLVES by LIFT.
    assert (TYPED'' : assignment_typed (assignment_compose rho sigma)) by now apply assignment_compose_typed.
    obtain SOLVES'' with TYPED'' SOLVES' by LIFT'.
    intros E IN. obtain EQUAL with IN by SOLVES''.
    rewrite !_instantiate_closed_compose in EQUAL |- *. exact EQUAL.
  - intros rho TYPED_RHO SOLVES.
    obtain [rho' TYPED_RHO' SOLVES' AGREE] with TYPED_RHO SOLVES by FACTOR'.
    obtain [rho'' TYPED_RHO'' SOLVES'' AGREE'] with TYPED_RHO' SOLVES' by FACTOR.
    eapply residual_solution_intro with (rho := rho''); [exact TYPED_RHO'' | exact SOLVES'' | ].
    assert (TYPED'' : assignment_typed (assignment_compose rho'' sigma)) by now apply assignment_compose_typed.
    pose proof (assignment_factor_compose (problem_metas Es) s.(active_metas) rho rho' (assignment_compose rho'' sigma) s.(accumulated_assignment) TYPED_RHO' TYPED'' TYPED' AGREE AGREE' SUPPORT) as AGREE''.
    intros X IN. obtain EQUAL with IN by AGREE''.
    change (@equality extended_language (meta_context X) (rho X) (_instantiate_closed (assignment_compose rho'' sigma) (s.(accumulated_assignment) X)) (meta_type X)) in EQUAL.
    rewrite _instantiate_closed_compose in EQUAL. exact EQUAL.
Qed.

Lemma apply_assignment_remove_equation_correct (Es : problem) (s : kernel_state) (s' : kernel_state) (E : eqn) (Es' : problem) (sigma : assignment) (Xs : list meta) (n : nat)
  (TYPED : assignment_typed sigma)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (SOLVES : solves sigma [E])
  (FACTOR : forall rho : assignment, assignment_typed rho -> solves rho [E] -> factors_through s.(active_metas) rho sigma)
  (STEP : apply_assignment s sigma Xs n Es' = kernel_next s')
  : state_correct Es s'.
Proof.
  eapply apply_assignment_correct with (TYPED := TYPED); [exact CORRECT | exact WELL_FORMED | | | exact STEP].
  - intros rho TYPED_RHO SOLVES'. unfold kernel_constraints. rewrite PENDING. simpl app. rewrite _solves_closed_cons. split; [ | exact SOLVES'].
    obtain SOLVES'' with TYPED_RHO SOLVES by solves_compose.
    exact (SOLVES'' E (or_introl eq_refl)).
  - intros rho TYPED_RHO SOLVES'. unfold kernel_constraints in SOLVES'. rewrite PENDING in SOLVES'. simpl app in SOLVES'. rewrite _solves_closed_cons in SOLVES'. destruct SOLVES' as (EQUAL & REST).
    assert (SOLVES'' : solves rho [E]).
    { intros E' IN. destruct IN as [EQ | IN]; [now subst E' | contradiction]. }
    obtain FACTOR' with TYPED_RHO SOLVES'' by FACTOR.
    eapply factors_residual_solution; [exact TYPED_RHO | | exact FACTOR' | exact REST].
    destruct WELL_FORMED as [_ _ _ _ SUPPORT _]. unfold kernel_constraints in SUPPORT. rewrite PENDING in SUPPORT.
    intros X IN. apply SUPPORT. unfold problem_metas in *. simpl. apply in_or_app. now right.
Qed.

Lemma apply_assignment_keep_equations_correct (Es : problem) (s : kernel_state) (s' : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat)
  (TYPED : assignment_typed sigma)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (FACTOR : forall rho : assignment, assignment_typed rho -> solves rho s.(pending_equations) -> factors_through s.(active_metas) rho sigma)
  (STEP : apply_assignment s sigma Xs n s.(pending_equations) = kernel_next s')
  : state_correct Es s'.
Proof.
  eapply apply_assignment_correct with (TYPED := TYPED); [exact CORRECT | exact WELL_FORMED | | | exact STEP].
  - intros rho TYPED_RHO SOLVES. exact SOLVES.
  - intros rho TYPED_RHO SOLVES.
    assert (SOLVES_PENDING : solves rho s.(pending_equations)).
    { unfold kernel_constraints in SOLVES. rewrite solves_app in SOLVES. tauto. }
    obtain FACTOR' with TYPED_RHO SOLVES_PENDING by FACTOR.
    eapply factors_residual_solution; [exact TYPED_RHO | | exact FACTOR' | exact SOLVES].
    destruct WELL_FORMED as [_ _ _ _ SUPPORT _]. exact SUPPORT.
Qed.

Lemma _instantiate_closed_equation_checked_complete (sigma : assignment) (E : eqn)
  (TYPED : assignment_typed sigma)
  : _instantiate_closed_equation_checked sigma E = Some (normalise_equation (_instantiate_closed_equation sigma TYPED E)).
Proof.
  unfold _instantiate_closed_equation_checked.
  pose proof (_instantiate_closed_typing sigma E.(equation_context) E.(equation_lhs) E.(equation_type) TYPED E.(equation_lhs_typing)) as T.
  pose proof (_instantiate_closed_typing sigma E.(equation_context) E.(equation_rhs) E.(equation_type) TYPED E.(equation_rhs_typing)) as T'.
  obtain (E' & CHECK) with T T' by checked_equation_complete. rewrite CHECK. simpl. f_equal. f_equal.
  unfold _instantiate_closed_equation. eapply checked_equation_unique. exact CHECK.
Qed.

Lemma _instantiate_closed_problem_checked_complete (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  : _instantiate_closed_problem_checked sigma Es = Some (_instantiate_closed_problem sigma TYPED Es).
Proof.
  induction Es as [ | E Es IH]; simpl; [reflexivity | ].
  rewrite _instantiate_closed_equation_checked_complete with (TYPED := TYPED), IH. reflexivity.
Qed.

Corollary apply_assignment_no_invalid (s : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es : problem)
  (TYPED : assignment_typed sigma)
  : apply_assignment s sigma Xs n Es ≠ kernel_failed invalid_problem.
Proof.
  unfold apply_assignment. rewrite _instantiate_closed_problem_checked_complete with (TYPED := TYPED). discriminate.
Qed.

End CHECKED_SEMANTICS.

Section TELESCOPE_ALIGNMENT.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma alpha_equiv_unused_binders (x : name) (x' : name) (A : term_type) (M : term)
  (FRESH : is_free_in x M = false)
  (FRESH' : is_free_in x' M = false)
  : alpha_equiv (Lam_trm x A M) (Lam_trm x' A M).
Proof.
  transitivity (Lam_trm x' A (subst_trm (one_subst x (Var_trm x')) M)).
  - apply alpha_equiv_lam_rename. simpl. rewrite FRESH'. apply andb_false_r.
  - apply alpha_equiv_Lam_same. apply alpha_equiv_one_subst_not_free. exact FRESH.
Qed.

Lemma abstract_names_alignment (Gamma : context) (xs : list name) (xs' : list name) (M : term) (M' : term) (M'' : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (TYPE' : abstract_type Gamma xs' A = Some A')
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  (ABSTRACT' : abstract_names Gamma xs' M = Some M'')
  (ALIGNED : forall x : name, is_free_in x M = true -> forall i : nat, nth_error xs i = Some x <-> nth_error xs' i = Some x)
  : alpha_equiv M' M''.
Proof.
  revert xs' A' M' M'' TYPE TYPE' ABSTRACT ABSTRACT' ALIGNED.
  induction xs as [ | x xs IH]; intros xs' A' M' M'' TYPE TYPE' ABSTRACT ABSTRACT' ALIGNED.
  - simpl in TYPE, ABSTRACT. injection TYPE as <-. injection ABSTRACT as <-.
    assert (LENGTH : length xs' = 0).
    { obtain ARGUMENTS with TYPE' by abstract_type_spine_typing.
      obtain ARITY with ARGUMENTS by spine_typing_arity.
      rewrite length_map in ARITY. lia.
    }
    destruct xs'; [ | discriminate]. simpl in ABSTRACT'. injection ABSTRACT' as <-. reflexivity.
  - destruct xs' as [ | x' xs'].
    { simpl in TYPE'. injection TYPE' as <-.
      obtain ARGUMENTS with TYPE by abstract_type_spine_typing.
      obtain ARITY with ARGUMENTS by spine_typing_arity.
      rewrite length_map in ARITY. simpl in ARITY. lia.
    }
    rewrite abstract_type_cons in TYPE, TYPE'. rewrite abstract_names_cons in ABSTRACT, ABSTRACT'.
    destruct (L.lookup x Gamma) as [A'' | ] eqn: LOOKUP; [ | discriminate].
    destruct (L.lookup x' Gamma) as [A''' | ] eqn: LOOKUP'; [ | discriminate].
    destruct (abstract_type Gamma xs A) as [A'''' | ] eqn: TAIL; [ | discriminate].
    destruct (abstract_type Gamma xs' A) as [A''''' | ] eqn: TAIL'; [ | discriminate].
    injection TYPE as <-. injection TYPE' as <- <-.
    destruct (abstract_names Gamma xs M) as [M''' | ] eqn: BODY; [ | discriminate].
    destruct (abstract_names Gamma xs' M) as [M'''' | ] eqn: BODY'; [ | discriminate].
    injection ABSTRACT as <-. injection ABSTRACT' as <-.
    assert (ALIGNED' : forall x'' : name, is_free_in x'' M = true -> forall i : nat, nth_error xs i = Some x'' <-> nth_error xs' i = Some x'').
    { intros x'' FREE i. exact (ALIGNED x'' FREE (S i)). }
    assert (ALPHA : alpha_equiv M''' M'''').
    { eapply IH; [reflexivity | exact TAIL' | reflexivity | exact BODY' | exact ALIGNED']. }
    destruct (name_hasEqDec x x') as [EQ | NE].
    + subst x'. now apply alpha_equiv_Lam_same.
    + assert (FRESH : is_free_in x M = false).
      { rewrite <- not_true_iff_false. intros FREE. pose proof (ALIGNED x FREE 0) as MATCH. simpl in MATCH. assert (EQ : Some x' = Some x) by now apply MATCH. congruence. }
      assert (FRESH' : is_free_in x' M = false).
      { rewrite <- not_true_iff_false. intros FREE. pose proof (ALIGNED x' FREE 0) as MATCH. simpl in MATCH. assert (EQ : Some x = Some x') by now apply MATCH. congruence. }
      assert (BODY_FRESH : is_free_in x M''' = false).
      { rewrite <- not_true_iff_false. intros FREE. rewrite abstract_names_free with (Gamma := Gamma) (xs := xs) (M := M) in FREE by exact BODY. intuition congruence. }
      assert (BODY_FRESH' : is_free_in x' M''' = false).
      { rewrite <- not_true_iff_false. intros FREE. rewrite abstract_names_free with (Gamma := Gamma) (xs := xs) (M := M) in FREE by exact BODY. intuition congruence. }
      transitivity (Lam_trm x' A''' M''').
      * apply alpha_equiv_unused_binders; assumption.
      * now apply alpha_equiv_Lam_same.
Qed.

Lemma common_positions_index (xs : list name) (xs' : list name) (x : name)
  (IN : In x (common_positions xs xs'))
  : exists i : nat, nth_error xs i = Some x /\ nth_error xs' i = Some x.
Proof.
  revert xs' IN. induction xs as [ | x' xs IH]; intros [ | x'' xs'] IN; simpl in IN; try contradiction.
  destruct (name_hasEqDec x' x'') as [EQ | NE].
  - subst x''. destruct IN as [EQ | IN].
    + subst x'. now exists 0.
    + obtain (i & INDEX & INDEX') with IN by IH. exists (S i). exact (conj INDEX INDEX').
  - obtain (i & INDEX & INDEX') with IN by IH. exists (S i). exact (conj INDEX INDEX').
Qed.

Lemma common_positions_alignment (xs : list name) (xs' : list name) (x : name)
  (DISTINCT : NoDup xs)
  (DISTINCT' : NoDup xs')
  (IN : In x (common_positions xs xs'))
  : forall i : nat, nth_error xs i = Some x <-> nth_error xs' i = Some x.
Proof.
  obtain (i & INDEX & INDEX') with IN by common_positions_index.
  rewrite NoDup_nth_error in DISTINCT, DISTINCT'. intros i'. split; intros INDEX''.
  - assert (LT : i < length xs) by now rewrite <- nth_error_Some, INDEX.
    assert (EQ : i = i') by now apply DISTINCT; congruence.
    subst i'. exact INDEX'.
  - assert (LT : i < length xs') by now rewrite <- nth_error_Some, INDEX'.
    assert (EQ : i = i') by now apply DISTINCT'; congruence.
    subst i'. exact INDEX.
Qed.

Lemma abstract_names_common_positions (Gamma : context) (xs : list name) (xs' : list name) (M : term) (M' : term) (M'' : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (TYPE' : abstract_type Gamma xs' A = Some A')
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  (ABSTRACT' : abstract_names Gamma xs' M = Some M'')
  (DISTINCT : NoDup xs)
  (DISTINCT' : NoDup xs')
  (SCOPE : forall x : name, is_free_in x M = true -> In x (common_positions xs xs'))
  : alpha_equiv M' M''.
Proof.
  eapply abstract_names_alignment; [exact TYPE | exact TYPE' | exact ABSTRACT | exact ABSTRACT' | ].
  intros x FREE i. apply common_positions_alignment; [exact DISTINCT | exact DISTINCT' | now apply SCOPE].
Qed.

Lemma abstract_names_common_beta (Gamma : context) (xs : list name) (xs' : list name) (M : term) (M' : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (TYPE' : abstract_type Gamma xs' A = Some A')
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  (TYPING : Typing Gamma M A)
  (DISTINCT : NoDup xs)
  (DISTINCT' : NoDup xs')
  (SCOPE : forall x : name, is_free_in x M = true -> In x (common_positions xs xs'))
  : Gamma ⊢ apps M' (map (@Var_trm extended_language) xs') = M ⦂ A.
Proof.
  pose proof (abstract_names_exists Gamma xs' M A A' TYPE') as (M'' & ABSTRACT').
  obtain ALPHA with TYPE TYPE' ABSTRACT ABSTRACT' DISTINCT DISTINCT' SCOPE by abstract_names_common_positions.
  obtain TYPING' with TYPING ABSTRACT TYPE by abstract_names_typing.
  obtain ARGUMENTS with TYPE' by abstract_type_spine_typing.
  eapply @equality_transitive with (L := extended_language).
  - eapply spine_typing_convertible_congr; [exact ARGUMENTS | | ].
    + eapply spine_typing_reflexive. exact ARGUMENTS.
    + apply alpha_equiv_equality; [exact TYPING' | exact ALPHA].
  - eapply @abstract_names_beta with (L := L); [exact TYPE' | exact ABSTRACT' | exact TYPING].
Qed.

Lemma abstract_names_common_equal (Gamma : context) (xs : list name) (xs' : list name) (M : term) (M' : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (TYPE' : abstract_type Gamma xs' A = Some A')
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  (TYPING : Typing Gamma M A)
  (DISTINCT : NoDup xs)
  (DISTINCT' : NoDup xs')
  (SCOPE : forall x : name, is_free_in x M = true -> In x (common_positions xs xs'))
  : Gamma ⊢ apps M' (map (@Var_trm extended_language) xs) = apps M' (map (@Var_trm extended_language) xs') ⦂ A.
Proof.
  eapply @equality_transitive with (L := extended_language).
  - eapply @abstract_names_beta with (L := L); [exact TYPE | exact ABSTRACT | exact TYPING].
  - apply @equality_symmetric with (L := extended_language).
    eapply abstract_names_common_beta; [exact TYPE | exact TYPE' | exact ABSTRACT | exact TYPING | exact DISTINCT | exact DISTINCT' | exact SCOPE].
Qed.

Lemma restriction_same_head_equal (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (M : term) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (TYPE' : abstract_type Gamma xs' A = Some A')
  (TYPE'' : abstract_type Gamma (common_positions xs xs') A = Some (meta_signature X))
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X)) (map (@Var_trm extended_language) (common_positions xs xs'))) = Some M)
  (DISTINCT : NoDup xs)
  (DISTINCT' : NoDup xs')
  : Gamma ⊢ apps M (map (@Var_trm extended_language) xs) = apps M (map (@Var_trm extended_language) xs') ⦂ A.
Proof.
  eapply abstract_names_common_equal; [exact TYPE | exact TYPE' | exact ABSTRACT | | exact DISTINCT | exact DISTINCT' | ].
  - eapply spine_typing_apps.
    + exact (abstract_type_spine_typing Gamma (common_positions xs xs') A (meta_signature X) TYPE'').
    + econs 4.
  - intros x FREE. rewrite apps_variables_free in FREE. destruct FREE as [FREE | IN]; [discriminate | exact IN].
Qed.

End TELESCOPE_ALIGNMENT.

Section BINDING_STATE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma bind_meta_correct (Es : problem) (s : kernel_state) (s' : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (M : term) (M' : term)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (E.(equation_lhs) = M /\ E.(equation_rhs) = M') \/ (E.(equation_lhs) = M' /\ E.(equation_rhs) = M))
  (VIEW : flexible_view E.(equation_context) M = Some (X, xs))
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  (NOT_IN : ~ In X (metas M'))
  (STEP : bind_meta s E.(equation_context) X xs M' Es' = kernel_next s')
  : state_correct Es s'.
Proof.
  assert (T : inhabited (Typing E.(equation_context) M E.(equation_type))).
  { destruct ORIENT as [(LHS & RHS) | (LHS & RHS)].
    - rewrite <- LHS. econs. exact E.(equation_lhs_typing).
    - rewrite <- RHS. econs. exact E.(equation_rhs_typing).
  }
  assert (T' : inhabited (Typing E.(equation_context) M' E.(equation_type))).
  { destruct ORIENT as [(LHS & RHS) | (LHS & RHS)].
    - rewrite <- RHS. econs. exact E.(equation_rhs_typing).
    - rewrite <- LHS. econs. exact E.(equation_lhs_typing).
  }
  destruct T as [T]. destruct T' as [T'].
  unfold bind_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (abstract_names E.(equation_context) xs M') as [M'' | ] eqn: ABSTRACT; [ | discriminate].
  pose proof (flexible_binding_typed E.(equation_context) M M' X xs M'' E.(equation_type) T T' VIEW ABSTRACT SCOPE) as T_BINDING.
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M''))) by now apply _binding_image_single_typed.
  eapply apply_assignment_remove_equation_correct with (TYPED := TYPED); [exact CORRECT | exact WELL_FORMED | exact PENDING | | | exact STEP].
  - intros E' IN. destruct IN as [EQ | IN]; [subst E' | contradiction].
    pose proof (flexible_binding_sound E.(equation_context) M M' X xs M'' E.(equation_type) T T' VIEW ABSTRACT SCOPE NOT_IN) as EQUAL.
    destruct ORIENT as [(LHS & RHS) | (LHS & RHS)]; rewrite LHS, RHS; [exact EQUAL | now apply equality_symmetric].
  - intros rho TYPED_RHO SOLVES.
    assert (EQUAL : E.(equation_context) ⊢ _instantiate_closed rho M = _instantiate_closed rho M' ⦂ E.(equation_type)).
    { pose proof (SOLVES E (or_introl eq_refl)) as EQUAL.
      destruct ORIENT as [(LHS & RHS) | (LHS & RHS)]; rewrite LHS, RHS in EQUAL; [exact EQUAL | now apply equality_symmetric].
    }
    eapply flexible_binding_factors; [exact TYPED_RHO | exact T | exact T' | exact VIEW | exact ABSTRACT | exact SCOPE | exact EQUAL].
Qed.

Lemma bind_meta_no_invalid (s : kernel_state) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name) (Es : problem)
  (ACTIVE : In X s.(active_metas))
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  : bind_meta s Gamma X xs M' Es ≠ kernel_failed invalid_problem.
Proof.
  obtain TYPE with VIEW T by flexible_view_type.
  pose proof (abstract_names_exists Gamma xs M' A (meta_signature X) TYPE) as (M'' & ABSTRACT).
  assert (MEMBER : meta_member X s.(active_metas) = true) by now rewrite meta_member_spec.
  unfold bind_meta. rewrite MEMBER, ABSTRACT. apply apply_assignment_no_invalid.
  apply _binding_image_single_typed. exact (flexible_binding_typed Gamma M M' X xs M'' A T T' VIEW ABSTRACT SCOPE).
Qed.

Lemma flexible_equation_equal (E : eqn) (X : meta) (xs : list name)
  (VIEW : flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs))
  (VIEW' : flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs))
  : equation_equalb E = true.
Proof.
  rewrite equation_equalb_spec. unfold equation_holds.
  pose proof (_closed_instantiated_flexible_spine identity_assignment E.(equation_context) E.(equation_lhs) X xs E.(equation_type) identity_assignment_typed VIEW E.(equation_lhs_typing)) as EQUAL.
  pose proof (_closed_instantiated_flexible_spine identity_assignment E.(equation_context) E.(equation_rhs) X xs E.(equation_type) identity_assignment_typed VIEW' E.(equation_rhs_typing)) as EQUAL'.
  eapply equality_transitive.
  - apply equality_symmetric. apply _instantiate_closed_identity. exact E.(equation_lhs_typing).
  - eapply equality_transitive; [exact EQUAL | ].
    eapply equality_transitive.
    + apply equality_symmetric. exact EQUAL'.
    + apply _instantiate_closed_identity. exact E.(equation_rhs_typing).
Qed.

End BINDING_STATE.

Section META_SUPPORT.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation term := (trm extended_language).

Lemma metas_one_subst_incl (M : term) (x : name) (M' : term)
  : incl (metas (subst_trm (one_subst x M') M)) (metas M ++ metas M').
Proof.
  apply metas_subst_incl.
  - apply incl_appl. apply incl_refl.
  - intros x'. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (x' = x)).
    + apply incl_appr. apply incl_refl.
    + apply incl_nil_l.
Qed.

Lemma whBeta_metas (M : term) (M' : term)
  (STEP : whBeta M M')
  : incl (metas M') (metas M).
Proof.
  induction STEP.
  - apply metas_one_subst_incl.
  - simpl. apply incl_app.
    + apply incl_appl. exact IHSTEP.
    + apply incl_appr. apply incl_refl.
  - rewrite <- metas_alpha with (M := N) by exact ALPHA. exact IHSTEP.
Qed.

Corollary whEta_metas (M : term) (M' : term)
  (STEP : whEta M M')
  : metas M' = metas M.
Proof.
  inv STEP. simpl. apply app_nil_r.
Qed.

Lemma wnStep_metas (Gamma : ctx extended_language) (M : term) (M' : term) (A : typ L)
  (STEP : wnStep Gamma M M' A)
  : incl (metas M') (metas M).
Proof.
  induction STEP.
  - apply incl_refl.
  - simpl. apply incl_app.
    + apply incl_appl. exact IHSTEP1.
    + apply incl_appr. exact IHSTEP2.
  - exact IHSTEP.
  - apply incl_refl.
  - eapply incl_tran; [exact IHSTEP | ]. now apply whBeta_metas.
  - rewrite whEta_metas with (M := v) (M' := v') in IHSTEP by exact WHETA. exact IHSTEP.
  - rewrite metas_alpha with (M := v) (M' := v') by exact ALPHA. exact IHSTEP.
Qed.

Corollary NbE_metas (Gamma : ctx extended_language) (M : term) (A : typ L)
  (TYPING : Typing Gamma M A)
  : incl (metas (NbE M TYPING)) (metas M).
Proof.
  eapply wnStep_metas. apply NbE_wnStep.
Qed.

Lemma semantic_normalise_metas (Gamma : ctx extended_language) (M : term) (A : typ L)
  (TYPING : Typing Gamma M A)
  : incl (metas (semantic_normalise Gamma M A TYPING)) (metas M).
Proof.
  rewrite metas_alpha with (M' := NbE M TYPING) by apply semantic_normalise_alpha.
  apply NbE_metas.
Qed.

End META_SUPPORT.

Section NORMAL_DEPENDENCY.

Context {L : language}.

Lemma nf_rename_reflects_free (M : trm L) (r : name -> name) (r' : name -> name) (k : nat)
  (EQUAL : nf_rename r k M = nf_rename r' k M)
  : forall x : name, is_free_in x M = true -> r x = r' x.
Proof.
  revert r r' k EQUAL. induction M as [x | M IH M' IH' | x A M IH | c]; intros r r' k EQUAL x' FREE; simpl in EQUAL, FREE.
  - rewrite eqb_spec in FREE. subst x'. now injection EQUAL.
  - injection EQUAL as EQ EQ'. rewrite orb_true_iff in FREE. destruct FREE as [FREE | FREE].
    + eapply IH; [exact EQ | exact FREE].
    + eapply IH'; [exact EQ' | exact FREE].
  - rewrite andb_true_iff, negb_true_iff, eqb_neq in FREE. destruct FREE as (NE & FREE).
    injection EQUAL as EQ. obtain MATCH with EQ FREE by IH.
    unfold nf_renaming_cons in MATCH. destruct (B.decide (x' = x)); [contradiction | exact MATCH].
  - discriminate.
Qed.

Lemma normal_semantic_dependency (Gamma : ctx L) (M : trm L) (A : typ L) (r : name -> name) (r' : name -> name)
  (T : Typing Gamma M A)
  (NORMAL : typNf Gamma M A)
  (RELATED : sem_rel A (sem_denote T (sem_reflected_env Gamma r)) (sem_denote T (sem_reflected_env Gamma r')))
  : forall x : name, is_free_in x M = true -> r x = r' x.
Proof.
  assert (EQUAL : nf_rename r 0 M = nf_rename r' 0 M).
  { rewrite <- sem_nf_normal with (NF := NORMAL) (T := T) (rho := sem_reflected_env Gamma r) by now apply sem_reflected_env_related.
    rewrite <- sem_nf_normal with (NF := NORMAL) (T := T) (rho := sem_reflected_env Gamma r') by now apply sem_reflected_env_related.
    apply sem_quote_rel. exact RELATED.
  }
  eapply nf_rename_reflects_free. exact EQUAL.
Qed.

Lemma sem_variable_reflected (Gamma : ctx L) (x : name) (A : typ L) (r : name -> name)
  (T : Typing Gamma (Var_trm x) A)
  : sem_denote T (sem_reflected_env Gamma r) = sem_reflect A (fun k : nat => Var_trm (r x)).
Proof.
  pose proof (Typing_encode T) as LOOKUP.
  rewrite Typing_proof_unique with (TYPING := T) (TYPING' := Var_typ Gamma x A LOOKUP). reflexivity.
Qed.

Lemma sem_spine_variables_context_related (Gamma : ctx L) (Gamma' : ctx L) (xs : list name) (xs' : list name) (A : typ L) (A' : typ L)
  (ARGUMENTS : spine_typing Gamma A (map (@Var_trm L) xs) A')
  (ARGUMENTS' : spine_typing Gamma' A (map (@Var_trm L) xs') A')
  : forall M : trm L, forall M' : trm L, forall T : Typing Gamma M A, forall T' : Typing Gamma' M' A, forall U : Typing Gamma (apps M (map (@Var_trm L) xs)) A', forall U' : Typing Gamma' (apps M' (map (@Var_trm L) xs')) A', forall r : name -> name, forall r' : name -> name, Forall2 (fun x : name => fun x' : name => r x = r' x') xs xs' -> sem_rel A (sem_denote T (sem_reflected_env Gamma r)) (sem_denote T' (sem_reflected_env Gamma' r')) -> sem_rel A' (sem_denote U (sem_reflected_env Gamma r)) (sem_denote U' (sem_reflected_env Gamma' r')).
Proof.
  revert xs' A ARGUMENTS ARGUMENTS'. induction xs as [ | x xs IH]; intros xs' A ARGUMENTS ARGUMENTS' M M' T T' U U' r r' ALIGNED RELATED.
  - inv ALIGNED. inv ARGUMENTS. simpl in U, U'.
    rewrite sem_denote_proof with (T := U) (T' := T).
    rewrite sem_denote_proof with (T := U') (T' := T'). exact RELATED.
  - inv ALIGNED. simpl in ARGUMENTS, ARGUMENTS'. inv ARGUMENTS. inv ARGUMENTS'.
    eapply IH with (ARGUMENTS := ARGUMENTS0) (ARGUMENTS' := ARGUMENTS) (T := App_typ Gamma M (Var_trm x) A0 A'0 T ARGUMENT) (T' := App_typ Gamma' M' (Var_trm y) A0 A'0 T' ARGUMENT0).
    + exact H3.
    + simpl. apply RELATED.
      rewrite sem_variable_reflected, sem_variable_reflected. apply sem_reflect_rel. intros k. now rewrite H1.
Qed.

Corollary sem_spine_variables_related (Gamma : ctx L) (xs : list name) (xs' : list name) (A : typ L) (A' : typ L)
  (ARGUMENTS : spine_typing Gamma A (map (@Var_trm L) xs) A')
  (ARGUMENTS' : spine_typing Gamma A (map (@Var_trm L) xs') A')
  : forall M : trm L, forall M' : trm L, forall T : Typing Gamma M A, forall T' : Typing Gamma M' A, forall U : Typing Gamma (apps M (map (@Var_trm L) xs)) A', forall U' : Typing Gamma (apps M' (map (@Var_trm L) xs')) A', forall r : name -> name, forall r' : name -> name, Forall2 (fun x : name => fun x' : name => r x = r' x') xs xs' -> sem_rel A (sem_denote T (sem_reflected_env Gamma r)) (sem_denote T' (sem_reflected_env Gamma r')) -> sem_rel A' (sem_denote U (sem_reflected_env Gamma r)) (sem_denote U' (sem_reflected_env Gamma r')).
Proof.
  exact (sem_spine_variables_context_related Gamma Gamma xs xs' A A' ARGUMENTS ARGUMENTS').
Qed.

End NORMAL_DEPENDENCY.

Section NORMAL_SUPPORT.

Context {L : language}.

Lemma sem_reflect_injective (A : typ L) (e : nat -> trm L) (e' : nat -> trm L)
  (RELATED : sem_rel A (sem_reflect A e) (sem_reflect A e'))
  : forall k : nat, e k = e' k.
Proof.
  revert e e' RELATED. induction A as [b | A IH A' IH']; intros e e' RELATED k; simpl in RELATED.
  - apply RELATED.
  - assert (REL : sem_rel A (sem_reflect A (fun _ : nat => Var_trm (mk_name 0))) (sem_reflect A (fun _ : nat => Var_trm (mk_name 0)))).
    { apply sem_reflect_rel. reflexivity. }
    obtain REL' with REL by RELATED. pose proof (IH' _ _ REL' k) as EQ. now injection EQ.
Qed.

Lemma neutral_semantic_dependency (Gamma : ctx L) (M : trm L) (A : typ L) (r : name -> name) (r' : name -> name)
  (T : Typing Gamma M A)
  (NORMAL : typNe Gamma M A)
  (RELATED : sem_rel A (sem_denote T (sem_reflected_env Gamma r)) (sem_denote T (sem_reflected_env Gamma r')))
  : forall x : name, is_free_in x M = true -> r x = r' x.
Proof.
  assert (REFLECTED : sem_rel A (sem_reflect A (fun k : nat => nf_rename r k M)) (sem_reflect A (fun k : nat => nf_rename r' k M))).
  { eapply sem_rel_trans.
    - apply sem_rel_sym. eapply sem_ne_normal; [exact NORMAL | now apply sem_reflected_env_related].
    - eapply sem_rel_trans; [exact RELATED | ]. eapply sem_ne_normal; [exact NORMAL | now apply sem_reflected_env_related].
  }
  pose proof (sem_reflect_injective A _ _ REFLECTED 0) as EQ. eapply nf_rename_reflects_free. exact EQ.
Qed.

Lemma normal_equality_free (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (NORMAL : typNe Gamma M A \/ typNf Gamma M A)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : forall x : name, is_free_in x M = true -> is_free_in x M' = true.
Proof.
  intros x FREE. destruct (is_free_in x M') eqn: FREE'; [reflexivity | ].
  obtain ([T] & [T']) with EQUAL by equality_typing.
  set (x' := Name.fresh_nm_variant1 [x]).
  set (r := fun x'' : name => if B.decide (x'' = x) then x' else x'').
  set (rho := sem_reflected_env Gamma (fun x'' : name => x'')).
  set (rho' := sem_reflected_env Gamma r).
  assert (ENV : sem_env_rel rho rho) by now apply sem_reflected_env_related.
  assert (ENV' : sem_env_rel rho' rho') by now apply sem_reflected_env_related.
  assert (REL' : sem_rel A (sem_denote T' rho) (sem_denote T' rho')).
  { eapply sem_denote_context with (AGREE := fun x'' => fun A' => fun FREE'' => fun LOOKUP => LOOKUP).
    intros x'' A' LOOKUP LOOKUP' FREE''. unfold rho, rho', sem_reflected_env.
    apply sem_reflect_rel. intros k. unfold r.
    destruct (B.decide (x'' = x)) as [EQ | NE]; [ | reflexivity]. subst x''. congruence.
  }
  assert (REL : sem_rel A (sem_denote T rho) (sem_denote T rho')).
  { eapply sem_rel_trans.
    - eapply sem_equality; [exact EQUAL | exact ENV].
    - eapply sem_rel_trans; [exact REL' | ]. apply sem_rel_sym. eapply sem_equality; [exact EQUAL | exact ENV'].
  }
  assert (EQ : x = r x).
  { destruct NORMAL as [NORMAL | NORMAL].
    - exact (neutral_semantic_dependency Gamma M A _ r T NORMAL REL x FREE).
    - exact (normal_semantic_dependency Gamma M A _ r T NORMAL REL x FREE).
  }
  unfold r in EQ. destruct (B.decide (x = x)); [ | contradiction].
  pose proof (Name.fresh_nm_variant1_notin [x]) as FRESH. fold x' in FRESH.
  exfalso. apply FRESH. simpl. now left.
Qed.

End NORMAL_SUPPORT.

Section NORMAL_PATTERN_APPLICATION.

Context {L : language}.

Lemma typNf_context (Gamma : ctx L) (Gamma' : ctx L) (M : trm L) (A : typ L)
  (NORMAL : typNf Gamma M A)
  (AGREE : forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Lookup x A' Gamma')
  : typNf Gamma' M A.
Proof.
  eapply typNf_alpha with (M := subst_trm nil_subst M).
  - eapply typNf_subst_vars; [exact NORMAL | | ].
    + intros x. now exists x.
    + intros x A' FREE LOOKUP. econs 1. now apply AGREE.
  - symmetry. apply alpha_equiv_nil_subst.
Qed.

Lemma rename_body_free (x : name) (x' : name) (A : typ L) (M : trm L) (x'' : name)
  (FREE : is_free_in x'' (subst_trm (one_subst x (Var_trm x')) M) = true)
  : x'' = x' \/ is_free_in x'' (Lam_trm x A M) = true.
Proof.
  rewrite <- free_in_wrt_iff in FREE. destruct FREE as (x''' & FREE & FREE').
  unfold one_subst, cons_subst, nil_subst in FREE'.
  destruct (B.decide (x''' = x)) as [EQ | NE]; simpl in FREE'; rewrite eqb_spec in FREE'.
  - now left.
  - subst x'''. right. now apply is_free_in_Lam_intro.
Qed.

Context (is_flexible : L.(constants) -> bool).

Variant normal_pattern_result (Gamma : ctx L) (xs : list name) (M : trm L) (A : typ L) : Prop :=
  | normal_pattern_result_intro (M' : trm L)
    (NORMAL : typNf Gamma M' A)
    (PATTERN : pattern is_flexible Gamma xs M')
    (EQUAL : Gamma ⊢ M = M' ⦂ A).

Lemma normal_pattern_beta_variable (Gamma : ctx L) (xs : list name) (x : name) (x' : name) (A : typ L) (A' : typ L) (M : trm L)
  (NORMAL : typNf ((x, A) :: Gamma) M A')
  (PATTERN : pattern is_flexible ((x, A) :: Gamma) (x :: xs) M)
  (ARGUMENT : Typing Gamma (Var_trm x') A)
  (IN_SCOPE : In x' xs)
  (FRESH : is_free_in x' (Lam_trm x A M) = false)
  : typNf Gamma (subst_trm (one_subst x (Var_trm x')) M) A' /\ pattern is_flexible Gamma xs (subst_trm (one_subst x (Var_trm x')) M).
Proof.
  assert (AGREE : forall x'' : name, forall A'' : typ L, Lookup x'' A'' ((x', A) :: Gamma) -> Lookup x'' A'' Gamma).
  { intros x'' A'' LOOKUP. pattern LOOKUP. revert LOOKUP. eapply Lookup_cons.
    - intros EQ EQ'. subst x'' A''. exact (Typing_encode ARGUMENT).
    - intros NE LOOKUP. exact LOOKUP.
  }
  split.
  - eapply typNf_context.
    + eapply typNf_rename_body; [exact NORMAL | exact FRESH].
    + intros x'' A'' FREE LOOKUP. now apply AGREE.
  - destruct PATTERN as [v SHAPE]. obtain [v' SHAPE'] with SHAPE FRESH by pattern_shape_rename_body.
    econs. eapply pattern_shape_context; [exact SHAPE' | | ].
    + intros x'' A'' FREE LOOKUP. now apply AGREE.
    + intros x'' FREE IN. destruct IN as [EQ | IN]; [now subst x'' | exact IN].
Qed.

Lemma normal_pattern_apply_vars (Gamma : ctx L) (xs : list name) (M : trm L) (A : typ L) (xs' : list name) (A' : typ L)
  (NORMAL : typNf Gamma M A)
  (PATTERN : pattern is_flexible Gamma xs M)
  (ARGUMENTS : spine_typing Gamma A (map (@Var_trm L) xs') A')
  (DISTINCT : NoDup xs')
  (IN_SCOPE : incl xs' xs)
  (FRESH : forall x : name, In x xs' -> is_free_in x M = false)
  : normal_pattern_result Gamma xs (apps M (map (@Var_trm L) xs')) A'.
Proof.
  revert M A NORMAL PATTERN ARGUMENTS DISTINCT IN_SCOPE FRESH.
  induction xs' as [ | x xs' IH]; intros M A NORMAL PATTERN ARGUMENTS DISTINCT IN_SCOPE FRESH; simpl in ARGUMENTS |- *.
  - inv ARGUMENTS. obtain [T] with NORMAL by typNf_Typing. econs; [exact NORMAL | exact PATTERN | ]. econs 1. exact T.
  - inv ARGUMENTS. inv DISTINCT. inv NORMAL.
    + match goal with H : typ_ord (_ -> _)%typ = 0 |- _ => simpl in H; lia end.
    + rename x0 into x'. rename A0 into A. rename A'0 into A''. rename v into M. rename v_typNf into BODY_NORMAL.
      destruct PATTERN as [v SHAPE]. inv SHAPE.
      assert (PATTERN_BODY : pattern is_flexible ((x', A) :: Gamma) (x' :: xs) M).
      { econs. exact BODY. }
      assert (FRESH_BODY : is_free_in x (Lam_trm x' A M) = false) by now apply FRESH; left.
      assert (IN : In x xs) by now apply IN_SCOPE; left.
      obtain (NORMAL_BODY & PATTERN_BODY') with BODY_NORMAL PATTERN_BODY ARGUMENT IN FRESH_BODY by normal_pattern_beta_variable.
      assert (SCOPE' : incl xs' xs).
      { intros x'' IN'. apply IN_SCOPE. now right. }
      assert (FRESH' : forall x'' : name, In x'' xs' -> is_free_in x'' (subst_trm (one_subst x' (Var_trm x)) M) = false).
      { intros x'' IN'. rewrite <- not_true_iff_false. intros FREE.
        pose proof (rename_body_free x' x A M x'' FREE) as [EQ | FREE'].
        - subst x''. contradiction.
        - assert (NOT_FREE : is_free_in x'' (Lam_trm x' A M) = false) by now apply FRESH; right. congruence.
      }
      obtain [M' NORMAL' PATTERN' EQUAL] with NORMAL_BODY PATTERN_BODY' ARGUMENTS0 H2 SCOPE' FRESH' by IH.
      eapply normal_pattern_result_intro with (M' := M'); [exact NORMAL' | exact PATTERN' | ].
      eapply equality_transitive; [ | exact EQUAL].
      eapply spine_typing_head_congr; [exact ARGUMENTS0 | ].
      obtain [T] with BODY_NORMAL by typNf_Typing. eapply equality_beta; [exact T | exact ARGUMENT].
Qed.

End NORMAL_PATTERN_APPLICATION.

Section ASSIGNMENT_PATTERN_CLOSURE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Definition assignment_pattern (sigma : assignment) : Prop :=
  forall X : meta, normal_pattern_result (L := extended_language) is_flexible_symbol [] [] (@lams extended_language (meta_context X) (sigma X)) (meta_signature X).

Lemma _instantiate_closed_flexible_pattern_normal (sigma : assignment) (Gamma : context) (xs : list name) (M : term) (A : term_type) (xs' : list name)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (T : Typing Gamma M A)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M (flexible_pattern_view xs'))
  : normal_pattern_result (L := extended_language) is_flexible_symbol Gamma xs (_instantiate_closed sigma M) A.
Proof.
  obtain [c Ms FLEXIBLE SPINE ARGUMENTS DISTINCT] with SHAPE by pattern_shape_flexible_spine.
  destruct c as [c | X]; [discriminate | ].
  pose proof (spine_reconstruct M) as RECONSTRUCT. rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
  rewrite <- RECONSTRUCT in T |- *. rewrite _instantiate_closed_apps. simpl.
  obtain T_I with TYPED T by _instantiate_closed_typing. rewrite _instantiate_closed_apps in T_I. simpl in T_I.
  obtain [A' HEAD ARGUMENTS'] with T_I by typing_apps.
  assert (HEAD' : Typing Gamma (@lams extended_language (meta_context X) (sigma X)) (meta_signature X)).
  { eapply Typing_weakening; [exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)) | ]. intros x A'' LOOKUP. inv LOOKUP. }
  obtain EQ with HEAD HEAD' by Typing_unique. subst A'.
  assert (EQUAL : Gamma ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map (_instantiate_closed sigma) Ms) = apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs') ⦂ A).
  { eapply spine_typing_convertible_congr; [exact ARGUMENTS' | | ].
    - eapply _closed_eta_variables_instantiated; [exact TYPED | exact ARGUMENTS].
    - econs 1. exact HEAD'.
  }
  obtain (_ & [T_VARS]) with EQUAL by equality_typing.
  obtain [A' HEAD'' VAR_ARGUMENTS] with T_VARS by typing_apps.
  obtain EQ with HEAD'' HEAD' by Typing_unique. subst A'.
  pose proof (IMAGES X) as [M' NORMAL PATTERN EQUAL_IMAGE].
  obtain [T_IMAGE] with NORMAL by typNf_Typing.
  assert (NORMAL' : typNf Gamma M' (meta_signature X)).
  { eapply typNf_context; [exact NORMAL | ]. intros x A' FREE LOOKUP. inv LOOKUP. }
  assert (PATTERN' : pattern (L := extended_language) is_flexible_symbol Gamma xs M').
  { destruct PATTERN as [v SHAPE']. econs. eapply pattern_shape_context; [exact SHAPE' | | ].
    - intros x A' FREE LOOKUP. inv LOOKUP.
    - intros x FREE IN. contradiction.
  }
  assert (SCOPE : incl xs' xs).
  { rewrite eta_variables_spec in ARGUMENTS. clear - ARGUMENTS.
    induction ARGUMENTS; intros x' IN; [contradiction | ].
    destruct IN as [EQ | IN]; [subst x' | now apply IHARGUMENTS]. exact (proj1 H).
  }
  assert (FRESH : forall x : name, In x xs' -> is_free_in x M' = false).
  { intros x IN. rewrite <- not_true_iff_false. intros FREE.
    obtain (A' & [LOOKUP]) with T_IMAGE FREE by typing_free_lookup. inv LOOKUP.
  }
  obtain [M'' NORMAL'' PATTERN'' EQUAL'] with NORMAL' PATTERN' VAR_ARGUMENTS DISTINCT SCOPE FRESH by normal_pattern_apply_vars.
  eapply normal_pattern_result_intro with (M' := M''); [exact NORMAL'' | exact PATTERN'' | ].
  eapply equality_transitive; [exact EQUAL | ]. eapply equality_transitive; [ | exact EQUAL'].
  eapply spine_typing_head_congr; [exact VAR_ARGUMENTS | ]. eapply equality_weakening; [exact EQUAL_IMAGE | ].
  intros x A' LOOKUP. inv LOOKUP.
Qed.

Variant neutral_pattern_result (Gamma : context) (xs : list name) (M : term) (A : term_type) : Prop :=
  | neutral_pattern_result_intro (M' : term)
    (NORMAL : typNe Gamma M' A)
    (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M' rigid_view)
    (EQUAL : Gamma ⊢ M = M' ⦂ A).

Lemma _instantiate_closed_pattern_neutral (sigma : assignment) (Gamma : context) (M : term) (A : term_type)
  (NORMAL : typNe Gamma M A)
  : assignment_typed sigma -> assignment_pattern sigma -> forall xs : list name, pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M rigid_view -> neutral_pattern_result Gamma xs (_instantiate_closed sigma M) A
with instantiate_pattern_normal (sigma : assignment) (Gamma : context) (M : term) (A : term_type)
  (NORMAL : typNf Gamma M A)
  : assignment_typed sigma -> assignment_pattern sigma -> forall xs : list name, pattern (L := extended_language) is_flexible_symbol Gamma xs M -> normal_pattern_result (L := extended_language) is_flexible_symbol Gamma xs (_instantiate_closed sigma M) A.
Proof.
  - destruct NORMAL as [x A LOOKUP | M M' A A' NORMAL NORMAL' | c A EQ]; intros TYPED IMAGES xs SHAPE; inv SHAPE; simpl.
    + eapply neutral_pattern_result_intro with (M' := Var_trm x).
      * econs 1. exact LOOKUP.
      * econs.
      * econs 1. econs 1. exact LOOKUP.
    + obtain [M'' NORMAL'' SHAPE'' EQUAL] with NORMAL TYPED IMAGES FUNCTION by _instantiate_closed_pattern_neutral.
      assert (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M').
      { econs. exact ARGUMENT. }
      obtain [M''' NORMAL''' PATTERN' EQUAL'] with NORMAL' TYPED IMAGES PATTERN by instantiate_pattern_normal.
      destruct PATTERN' as [v' SHAPE'''].
      eapply neutral_pattern_result_intro with (M' := App_trm M'' M''').
      * eapply typNe_App; [exact NORMAL'' | exact NORMAL'''].
      * eapply pattern_shape_RigidApp; [exact SHAPE'' | exact SHAPE'''].
      * eapply equality_App; [exact EQUAL | exact EQUAL'].
    + destruct c as [c | X]; [ | discriminate]. simpl.
      eapply neutral_pattern_result_intro with (M' := @Con_trm extended_language (external c)).
      * econs 3. reflexivity.
      * now econs 2.
      * econs 1. exact (@Con_typ extended_language Gamma (external c)).
  - destruct NORMAL as [M A NORMAL BASIC | x M A A' NORMAL]; intros TYPED IMAGES xs [v SHAPE].
    + destruct v as [ | xs' | ].
      * obtain [M' NORMAL' SHAPE' EQUAL] with NORMAL TYPED IMAGES SHAPE by _instantiate_closed_pattern_neutral.
        eapply normal_pattern_result_intro with (M' := M'); [ | | exact EQUAL].
        { econs 1; [exact NORMAL' | exact BASIC]. }
        { econs. exact SHAPE'. }
      * obtain [T] with NORMAL by typNe_Typing. eapply _instantiate_closed_flexible_pattern_normal; [exact TYPED | exact IMAGES | exact T | exact SHAPE].
      * inv SHAPE. inv NORMAL.
    + inv SHAPE. assert (PATTERN : pattern (L := extended_language) is_flexible_symbol ((x, A) :: Gamma) (x :: xs) M).
      { econs. exact BODY. }
      obtain [M' NORMAL' PATTERN' EQUAL] with NORMAL TYPED IMAGES PATTERN by instantiate_pattern_normal.
      destruct PATTERN' as [v SHAPE']. simpl. eapply normal_pattern_result_intro with (M' := Lam_trm x A M').
      * eapply @typNf_Lam with (L := extended_language). exact NORMAL'.
      * econs. eapply pattern_shape_Lam. exact SHAPE'.
      * eapply @equality_Lam_same with (L := extended_language). exact EQUAL.
Qed.

Lemma _closed_NbE_instantiate_pattern (sigma : assignment) (Gamma : context) (xs : list name) (M : term) (A : term_type)
  (T : Typing Gamma (_instantiate_closed sigma M) A)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (NORMAL : typNf Gamma M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M)
  : pattern (L := extended_language) is_flexible_symbol Gamma xs (NbE (_instantiate_closed sigma M) T).
Proof.
  obtain [M' NORMAL' PATTERN' EQUAL] with NORMAL TYPED IMAGES PATTERN by instantiate_pattern_normal.
  eapply pattern_alpha; [exact PATTERN' | ].
  rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A); [ | exact NORMAL' | apply NbE_typNf].
  eapply equality_transitive; [ | apply NbE_sound]. now apply equality_symmetric.
Qed.

End ASSIGNMENT_PATTERN_CLOSURE.

Definition spine_renaming (xs : list name) (xs' : list name) (x : name) : name :=
  maybe x (fun i => maybe x id (nth_error xs' i)) (list_index x xs).

Lemma spine_renaming_nth (xs : list name) (xs' : list name) (i : nat) (x : name) (x' : name)
  (DISTINCT : NoDup xs)
  (INDEX : nth_error xs i = Some x)
  (INDEX' : nth_error xs' i = Some x')
  : spine_renaming xs xs' x = x'.
Proof.
  unfold spine_renaming. rewrite list_index_of_nth_error with (i := i) by assumption.
  simpl. rewrite INDEX'. reflexivity.
Qed.

Lemma names_Forall2_by_index (R : name -> name -> Prop) (xs : list name) (xs' : list name)
  (LENGTH : length xs = length xs')
  (ALIGNED : forall i : nat, forall x : name, forall x' : name, nth_error xs i = Some x -> nth_error xs' i = Some x' -> R x x')
  : Forall2 R xs xs'.
Proof.
  revert xs' LENGTH ALIGNED. induction xs as [ | x xs IH]; intros [ | x' xs'] LENGTH ALIGNED; simpl in LENGTH; try discriminate.
  - econs.
  - econs.
    + eapply ALIGNED with (i := 0); reflexivity.
    + apply IH; [lia | ]. intros i x'' x''' INDEX INDEX'. eapply ALIGNED with (i := S i); assumption.
Qed.

Lemma spine_renaming_aligned (xs : list name) (xs' : list name)
  (DISTINCT : NoDup xs)
  (LENGTH : length xs = length xs')
  : Forall2 (fun x : name => fun x' : name => spine_renaming xs xs' x = x') xs xs'.
Proof.
  apply names_Forall2_by_index; [exact LENGTH | ].
  intros i x x' INDEX INDEX'. eapply spine_renaming_nth; eassumption.
Qed.

Lemma common_positions_index_intro (xs : list name) (xs' : list name) (i : nat) (x : name)
  (INDEX : nth_error xs i = Some x)
  (INDEX' : nth_error xs' i = Some x)
  : In x (common_positions xs xs').
Proof.
  revert xs' i INDEX INDEX'. induction xs as [ | x' xs IH]; intros [ | x'' xs'] [ | i] INDEX INDEX'; simpl in INDEX, INDEX'; try discriminate; simpl.
  - injection INDEX as <-. injection INDEX' as <-. destruct (name_hasEqDec x'' x''); [now left | contradiction].
  - destruct (name_hasEqDec x' x''); [right | ]; eapply IH; eassumption.
Qed.

Lemma spine_renaming_fixed (xs : list name) (xs' : list name) (x : name)
  (LENGTH : length xs = length xs')
  (IN : In x xs)
  (FIXED : spine_renaming xs xs' x = x)
  : In x (common_positions xs xs').
Proof.
  obtain (i & INDEX) with IN by list_index_complete.
  obtain INDEX' with INDEX by list_index_sound.
  obtain BOUND with INDEX by list_index_bound. rewrite LENGTH in BOUND.
  unfold spine_renaming in FIXED. rewrite INDEX in FIXED. simpl in FIXED.
  destruct (nth_error xs' i) as [x' | ] eqn: INDEX''.
  - change (x' = x) in FIXED. subst x'. eapply common_positions_index_intro; eassumption.
  - rewrite <- nth_error_Some in BOUND. contradiction.
Qed.

Section SAME_HEAD_DEPENDENCY.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma normal_form_equality_free (Gamma : context) (M : term) (M' : term) (A : term_type)
  (TYPING : Typing Gamma M A)
  (NORMAL : typNf Gamma M' A)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : forall x : name, is_free_in x M' = true -> is_free_in x M = true.
Proof.
  assert (ALPHA : alpha_equiv M' (NbE M TYPING)).
  { rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A) by now apply NbE_typNf || exact NORMAL.
    eapply equality_transitive; [ | apply NbE_sound]. now apply equality_symmetric.
  }
  intros x FREE. rewrite alpha_equiv_is_free_in with (M' := NbE M TYPING) in FREE by exact ALPHA.
  eapply NbE_free. exact FREE.
Qed.

Lemma same_head_normal_dependency (Gamma : context) (M : term) (M' : term) (xs : list name) (xs' : list name) (A : term_type) (A' : term_type)
  (TYPING : Typing Gamma M A')
  (TYPE : abstract_type Gamma xs A = Some A')
  (TYPE' : abstract_type Gamma xs' A = Some A')
  (DISTINCT : NoDup xs)
  (CLOSED : forall x : name, is_free_in x M = false)
  (NORMAL : typNf Gamma M' A)
  (NORMALIZES : Gamma ⊢ apps M (map (@Var_trm extended_language) xs) = M' ⦂ A)
  (EQUAL : Gamma ⊢ apps M (map (@Var_trm extended_language) xs) = apps M (map (@Var_trm extended_language) xs') ⦂ A)
  : forall x : name, is_free_in x M' = true -> In x (common_positions xs xs').
Proof.
  obtain ARGUMENTS with TYPE by abstract_type_spine_typing.
  obtain ARGUMENTS' with TYPE' by abstract_type_spine_typing.
  obtain T with ARGUMENTS TYPING by spine_typing_apps.
  obtain T' with ARGUMENTS' TYPING by spine_typing_apps.
  obtain [U] with NORMAL by typNf_Typing.
  assert (LENGTH : length xs = length xs').
  { obtain ARITY with ARGUMENTS by spine_typing_arity.
    obtain ARITY' with ARGUMENTS' by spine_typing_arity.
    rewrite length_map in ARITY, ARITY'. lia.
  }
  set (r := spine_renaming xs xs').
  assert (HEAD : sem_rel A' (sem_denote TYPING (sem_reflected_env Gamma r)) (sem_denote TYPING (sem_reflected_env Gamma (fun x : name => x)))).
  { eapply sem_denote_context.
    - intros x A'' FREE LOOKUP. exact LOOKUP.
    - intros x A'' LOOKUP LOOKUP' FREE. rewrite CLOSED in FREE. discriminate.
  }
  assert (APPLICATION : sem_rel A (sem_denote T (sem_reflected_env Gamma r)) (sem_denote T' (sem_reflected_env Gamma (fun x : name => x)))).
  { eapply sem_spine_variables_related with (ARGUMENTS := ARGUMENTS) (ARGUMENTS' := ARGUMENTS'); [ | exact HEAD].
    apply spine_renaming_aligned; assumption.
  }
  assert (RELATED : sem_rel A (sem_denote U (sem_reflected_env Gamma r)) (sem_denote U (sem_reflected_env Gamma (fun x : name => x)))).
  { eapply sem_rel_trans with (v' := sem_denote T (sem_reflected_env Gamma r)).
    - eapply sem_equality; [ | apply sem_reflected_env_related]. apply equality_symmetric. exact NORMALIZES.
    - eapply sem_rel_trans; [exact APPLICATION | ].
      eapply sem_rel_trans with (v' := sem_denote T (sem_reflected_env Gamma (fun x : name => x))).
      + eapply sem_equality; [ | apply sem_reflected_env_related]. apply equality_symmetric. exact EQUAL.
      + eapply sem_equality; [exact NORMALIZES | apply sem_reflected_env_related].
  }
  intros x FREE. eapply spine_renaming_fixed; [exact LENGTH | | ].
  - obtain FREE' with T NORMAL NORMALIZES FREE by normal_form_equality_free.
    rewrite apps_variables_free in FREE'. destruct FREE' as [FREE' | IN]; [ | exact IN]. rewrite CLOSED in FREE'. discriminate.
  - exact (normal_semantic_dependency Gamma M' A r (fun x' : name => x') U NORMAL RELATED x FREE).
Qed.

End SAME_HEAD_DEPENDENCY.

Section RIGID_INVARIANTS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma pattern_shape_rigid_arguments (Gamma : context) (xs : list name) (M : term) (v : pattern_view)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M v)
  : v = rigid_view -> Forall (pattern (L := extended_language) is_flexible_symbol Gamma xs) (snd (spine M)).
Proof.
  induction SHAPE; intros EQ; try discriminate; simpl; try now econs.
  destruct (spine M) as [M'' Ms]. simpl in *. rewrite Forall_app. split.
  - now apply IHSHAPE1.
  - econs; [now exists v | econs].
Qed.

Lemma pattern_rigid_arguments (Gamma : context) (xs : list name) (M : term)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M)
  (ATOM : rigid_atom (fst (spine M)))
  : Forall (pattern (L := extended_language) is_flexible_symbol Gamma xs) (snd (spine M)).
Proof.
  destruct PATTERN as [v SHAPE]. destruct v as [ | xs' | ].
  - eapply pattern_shape_rigid_arguments; [exact SHAPE | reflexivity].
  - obtain [c Ms FLEXIBLE SPINE ARGS DISTINCT] with SHAPE by pattern_shape_flexible_spine.
    rewrite SPINE in ATOM. simpl in ATOM. inv ATOM. discriminate.
  - inv SHAPE. simpl. econs.
Qed.

Lemma checked_equation_normals (Gamma : context) (M : term) (M' : term) (E : eqn)
  (NORMAL : exists A : term_type, typNf Gamma M A)
  (NORMAL' : exists A : term_type, typNf Gamma M' A)
  (CHECK : checked_equation Gamma M M' = Some E)
  : equation_normal E.
Proof.
  destruct NORMAL as (A & NORMAL). destruct NORMAL' as (A' & NORMAL').
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
  obtain [T] with NORMAL by typNf_Typing. obtain [T'] with NORMAL' by typNf_Typing.
  pose proof E.(equation_lhs_typing) as U. pose proof E.(equation_rhs_typing) as U'.
  rewrite CONTEXT, LHS in U. rewrite CONTEXT, RHS in U'.
  pose proof (Typing_unique Gamma M A E.(equation_type) T U) as EQ.
  pose proof (Typing_unique Gamma M' A' E.(equation_type) T' U') as EQ'. subst A A'.
  exact (checked_equation_normal Gamma M M' E.(equation_type) E NORMAL NORMAL' CHECK).
Qed.

Lemma pair_equations_normal (Gamma : context) (Ms : list term) (Ms' : list term) (Es : problem)
  (NORMAL : Forall (fun M : term => exists A : term_type, typNf Gamma M A) Ms)
  (NORMAL' : Forall (fun M : term => exists A : term_type, typNf Gamma M A) Ms')
  (PAIRS : pair_equations Gamma Ms Ms' = Some Es)
  : Forall equation_normal Es.
Proof.
  revert Ms' Es NORMAL' PAIRS. induction NORMAL; intros Ms' Es NORMAL' PAIRS; destruct Ms' as [ | M' Ms']; simpl in PAIRS; try discriminate.
  - inv PAIRS. econs.
  - inv NORMAL'. destruct (checked_equation Gamma x M') as [E | ] eqn: CHECK; [ | discriminate].
    destruct (pair_equations Gamma l Ms') as [Es' | ] eqn: PAIRS'; [ | discriminate].
    inv PAIRS. econs.
    + eapply checked_equation_normals with (Gamma := Gamma) (M := x) (M' := M'); eassumption.
    + eapply IHNORMAL; [eassumption | exact PAIRS'].
Qed.

Lemma pair_equations_pattern (Gamma : context) (Ms : list term) (Ms' : list term) (Es : problem)
  (PATTERN : Forall (pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma)) Ms)
  (PATTERN' : Forall (pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma)) Ms')
  (PAIRS : pair_equations Gamma Ms Ms' = Some Es)
  : Forall equation_pattern Es.
Proof.
  revert Ms' Es PATTERN' PAIRS. induction PATTERN; intros Ms' Es PATTERN' PAIRS; destruct Ms' as [ | M' Ms']; simpl in PAIRS; try discriminate.
  - inv PAIRS. econs.
  - inv PATTERN'. destruct (checked_equation Gamma x M') as [E | ] eqn: CHECK; [ | discriminate].
    destruct (pair_equations Gamma l Ms') as [Es' | ] eqn: PAIRS'; [ | discriminate].
    inv PAIRS. econs.
    + eapply checked_equation_pattern with (Gamma := Gamma) (M := x) (M' := M'); eassumption.
    + eapply IHPATTERN; [eassumption | exact PAIRS'].
Qed.

Lemma metas_spine (M : term)
  : metas M = metas (fst (spine M)) ++ flat_map metas (snd (spine M)).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl; try reflexivity; try now rewrite app_nil_r.
  destruct (spine M) as [M'' Ms]. simpl in *. rewrite IH, flat_map_app. simpl. now rewrite app_nil_r, app_assoc.
Qed.

Lemma pair_equations_metas (Gamma : context) (Ms : list term) (Ms' : list term) (Es : problem)
  (PAIRS : pair_equations Gamma Ms Ms' = Some Es)
  : incl (problem_metas Es) (flat_map metas Ms ++ flat_map metas Ms').
Proof.
  revert Ms' Es PAIRS. induction Ms as [ | M Ms IH]; intros Ms' Es PAIRS; destruct Ms' as [ | M' Ms']; simpl in PAIRS; try discriminate.
  - inv PAIRS. apply incl_nil_l.
  - destruct (checked_equation Gamma M M') as [E | ] eqn: CHECK; [ | discriminate].
    destruct (pair_equations Gamma Ms Ms') as [Es' | ] eqn: PAIRS'; [ | discriminate]. inv PAIRS.
    obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
    intros X IN. simpl in IN |- *. rewrite LHS, RHS in IN. repeat rewrite in_app_iff in IN. repeat rewrite in_app_iff.
    destruct IN as [[IN | IN] | IN]; [tauto | tauto | ].
    obtain IN' with PAIRS' IN by IH. rewrite in_app_iff in IN'. tauto.
Qed.

Lemma solve_rigid_well_formed (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (STEP : solve_rigid s E Es' = kernel_next s')
  : state_well_formed Es s'.
Proof.
  pose proof WELL_FORMED as [_ NORMAL _ _ _ _].
  unfold kernel_constraints in NORMAL. rewrite Forall_app in NORMAL. destruct NORMAL as (NORMAL & POSTPONED).
  rewrite PENDING in NORMAL. inv NORMAL. destruct H1 as [NORMAL NORMAL'].
  unfold solve_rigid in STEP.
  destruct (spine E.(equation_lhs)) as [M Ms] eqn: SPINE.
  destruct (spine E.(equation_rhs)) as [M' Ms'] eqn: SPINE'.
  destruct (rigid_head_equal M M') eqn: EQUAL; [ | discriminate].
  destruct (pair_equations E.(equation_context) Ms Ms') as [Es'' | ] eqn: PAIRS; [ | discriminate].
  inv STEP. obtain (EQ & ATOM) with EQUAL by rigid_head_equal_sound. subst M'.
  apply state_well_formed_replace_pending; [exact WELL_FORMED | | ].
  - rewrite Forall_app. split; [ | assumption]. eapply pair_equations_normal; [ | | exact PAIRS].
    + pose proof (typNf_spine_normal E.(equation_context) E.(equation_lhs) E.(equation_type) NORMAL) as ALL. now rewrite SPINE in ALL.
    + pose proof (typNf_spine_normal E.(equation_context) E.(equation_rhs) E.(equation_type) NORMAL') as ALL. now rewrite SPINE' in ALL.
  - rewrite PENDING. unfold problem_metas. rewrite flat_map_app. simpl.
    intros X IN. rewrite in_app_iff in IN. destruct IN as [IN | IN].
    + apply in_or_app. left.
      pose proof (pair_equations_metas E.(equation_context) Ms Ms' Es'' PAIRS X IN) as IN'.
      rewrite metas_spine with (M := E.(equation_lhs)), metas_spine with (M := E.(equation_rhs)), SPINE, SPINE'. simpl.
      rewrite in_app_iff in IN'. repeat rewrite in_app_iff. tauto.
    + apply in_or_app. now right.
Qed.

Lemma kernel_lambda_well_formed (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state) (x : name) (x' : name) (A : term_type) (A' : term_type) (M : term) (M' : term)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A' M')
  (STEP : kernel_step s = kernel_next s')
  : state_well_formed Es s'.
Proof.
  obtain EQ with LHS RHS by equation_lambda_domains. subst A'.
  unfold kernel_step in STEP. rewrite PENDING in STEP. destruct (equation_equalb E) eqn: EQUAL.
  - inv STEP. eapply discard_equation_well_formed; [exact WELL_FORMED | exact PENDING].
  - unfold equation_readyb in STEP. rewrite LHS, RHS in STEP. destruct (typ_hasEqDec A A) as [EQ | NE]; [ | contradiction].
    set (x'' := Name.fresh_nm_variant1 (context_names E.(equation_context) ++ FVs M ++ FVs M' ++ [x; x'])) in STEP.
    destruct (checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M')) as [E' | ] eqn: CHECK; [ | discriminate].
    inv STEP. pose proof (lambda_fresh_spec E.(equation_context) x x' A M M') as (FRESH_CONTEXT & FRESH & FRESH').
    fold x'' in FRESH_CONTEXT, FRESH, FRESH'.
    eapply lambda_equation_well_formed; [exact WELL_FORMED | exact PENDING | exact LHS | exact RHS | exact FRESH | exact FRESH' | exact CHECK].
Qed.

End RIGID_INVARIANTS.

Section ETA_PATTERN.

Context {L : language}.

Lemma typNe_context (Gamma : ctx L) (Gamma' : ctx L) (M : trm L) (A : typ L)
  (NORMAL : typNe Gamma M A)
  (AGREE : forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Lookup x A' Gamma')
  : typNe Gamma' M A.
Proof.
  eapply typNe_alpha with (M := subst_trm nil_subst M).
  - eapply typNe_subst_vars; [exact NORMAL | | ].
    + intros x. now exists x.
    + intros x A' FREE LOOKUP. econs 1. now apply AGREE.
  - symmetry. apply alpha_equiv_nil_subst.
Qed.

Context (is_flexible : L.(constants) -> bool).

Lemma pattern_apply_eta_variable (Gamma : ctx L) (xs : list name) (M : trm L) (M' : trm L) (A : typ L) (A' : typ L) (x : name)
  (NORMAL : typNe Gamma M (A -> A')%typ)
  (PATTERN : pattern is_flexible Gamma xs M)
  (PATTERN' : pattern is_flexible Gamma xs M')
  (ARGUMENT : convertible Gamma M' (Var_trm x))
  (IN_SCOPE : In x xs)
  (FRESH : is_free_in x M = false)
  : pattern is_flexible Gamma xs (App_trm M M').
Proof.
  destruct PATTERN as [[ | xs' | ] SHAPE].
  - destruct PATTERN' as [v SHAPE']. econs. eapply pattern_shape_RigidApp; [exact SHAPE | exact SHAPE'].
  - econs. eapply pattern_shape_FlexApp; [exact SHAPE | exact IN_SCOPE | exact ARGUMENT | ].
    intros IN. obtain FREE with SHAPE IN by pattern_shape_flexible_free. congruence.
  - inv SHAPE. inv NORMAL.
Qed.

Lemma normal_pattern_eta (A : typ L)
  : forall Gamma : ctx L, forall xs : list name, forall M : trm L, typNe Gamma M A -> pattern is_flexible Gamma xs M -> normal_pattern_result is_flexible Gamma xs M A.
Proof.
  induction A as [b | A IH A' IH']; intros Gamma xs M NORMAL PATTERN.
  - obtain [T] with NORMAL by typNe_Typing.
    eapply normal_pattern_result_intro with (M' := M); [ | exact PATTERN | now econs 1].
    econs 1; [exact NORMAL | reflexivity].
  - set (x := Name.fresh_nm_variant1 (FVs M)).
    assert (FRESH : is_free_in x M = false).
    { rewrite <- not_true_iff_false, is_free_in_iff. apply Name.fresh_nm_variant1_notin. }
    assert (AGREE : forall x' : name, forall A'' : typ L, is_free_in x' M = true -> Lookup x' A'' Gamma -> Lookup x' A'' ((x, A) :: Gamma)).
    { intros x' A'' FREE LOOKUP. econs 2; [ | exact LOOKUP]. rewrite Name.ne_iff. intros EQ. subst x'. congruence. }
    assert (NORMAL' : typNe ((x, A) :: Gamma) M (A -> A')%typ) by now apply typNe_context with (Gamma := Gamma).
    assert (PATTERN' : pattern is_flexible ((x, A) :: Gamma) (x :: xs) M).
    { destruct PATTERN as [v SHAPE]. econs. eapply pattern_shape_context; [exact SHAPE | exact AGREE | ]. intros x' FREE IN. now right. }
    assert (VAR_NORMAL : typNe ((x, A) :: Gamma) (Var_trm x) A) by now econs 1; econs 1.
    assert (VAR_PATTERN : pattern is_flexible ((x, A) :: Gamma) (x :: xs) (Var_trm x)).
    { econs. econs. }
    obtain [M' ARG_NORMAL ARG_PATTERN ARG_EQUAL] with VAR_NORMAL VAR_PATTERN by IH.
    assert (CONVERTIBLE : convertible ((x, A) :: Gamma) M' (Var_trm x)).
    { obtain ([T] & [T']) with ARG_EQUAL by equality_typing.
      econs; [exact T' | exact T | ]. now apply equality_symmetric.
    }
    assert (APP_NORMAL : typNe ((x, A) :: Gamma) (App_trm M M') A').
    { eapply typNe_App; [exact NORMAL' | exact ARG_NORMAL]. }
    assert (APP_PATTERN : pattern is_flexible ((x, A) :: Gamma) (x :: xs) (App_trm M M')).
    { eapply pattern_apply_eta_variable; [exact NORMAL' | exact PATTERN' | exact ARG_PATTERN | exact CONVERTIBLE | now left | exact FRESH]. }
    obtain [M'' BODY_NORMAL BODY_PATTERN BODY_EQUAL] with APP_NORMAL APP_PATTERN by IH'.
    obtain [T] with NORMAL by typNe_Typing. obtain [T'] with NORMAL' by typNe_Typing.
    eapply normal_pattern_result_intro with (M' := Lam_trm x A M'').
    + econs 2. exact BODY_NORMAL.
    + destruct BODY_PATTERN as [v SHAPE]. econs. eapply pattern_shape_Lam. exact SHAPE.
    + eapply equality_transitive.
      * apply equality_symmetric. eapply equality_eta; [exact FRESH | exact T].
      * apply equality_Lam_same. eapply equality_transitive; [ | exact BODY_EQUAL].
        eapply equality_App; [ | exact ARG_EQUAL]. econs 1. exact T'.
Qed.

End ETA_PATTERN.

Section TYPED_PATTERN_CLOSURE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation assignment_pattern := (assignment_pattern (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma _instantiate_closed_typed_pattern_aux (sigma : assignment) (M : term)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  : forall Gamma : context, forall A : term_type, Typing Gamma M A -> (forall xs : list name, pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M rigid_view -> neutral_pattern_result Gamma xs (_instantiate_closed sigma M) A) /\ (forall xs : list name, pattern (L := extended_language) is_flexible_symbol Gamma xs M -> normal_pattern_result (L := extended_language) is_flexible_symbol Gamma xs (_instantiate_closed sigma M) A).
Proof.
  pattern M. revert M. eapply trm_height_lt_ind. intros M IH Gamma A T.
  assert (NEUTRAL : forall xs : list name, pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M rigid_view -> neutral_pattern_result Gamma xs (_instantiate_closed sigma M) A).
  { destruct T as [x A LOOKUP | M M' A' A T T' | x M A' A T | c]; intros xs SHAPE; inv SHAPE; simpl.
    - eapply neutral_pattern_result_intro with (M' := Var_trm x).
      + econs 1. exact LOOKUP.
      + econs.
      + econs 1. econs 1. exact LOOKUP.
    - assert (LT : trm_height M < trm_height (App_trm M M')) by now simpl; lia.
      assert (LT' : trm_height M' < trm_height (App_trm M M')) by now simpl; lia.
      obtain (NE & NF) with LT T by IH.
      obtain (NE' & NF') with LT' T' by IH.
      obtain [M'' NORMAL SHAPE' EQUAL] with FUNCTION by NE.
      assert (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M').
      { econs. exact ARGUMENT. }
      obtain [M''' NORMAL' PATTERN' EQUAL'] with PATTERN by NF'.
      destruct PATTERN' as [v' SHAPE'']. eapply neutral_pattern_result_intro with (M' := App_trm M'' M''').
      + eapply typNe_App; [exact NORMAL | exact NORMAL'].
      + eapply pattern_shape_RigidApp; [exact SHAPE' | exact SHAPE''].
      + eapply equality_App; [exact EQUAL | exact EQUAL'].
    - destruct c as [c | X]; [ | discriminate]. simpl.
      eapply neutral_pattern_result_intro with (M' := @Con_trm extended_language (external c)).
      + econs 3. reflexivity.
      + now econs 2.
      + econs 1. exact (@Con_typ extended_language Gamma (external c)).
  }
  split; [exact NEUTRAL | ]. intros xs [[ | xs' | ] SHAPE].
  - obtain [M' NORMAL SHAPE' EQUAL] with SHAPE by NEUTRAL.
    assert (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M').
    { econs. exact SHAPE'. }
    obtain [M'' NORMAL' PATTERN' EQUAL'] with NORMAL PATTERN by normal_pattern_eta.
    eapply normal_pattern_result_intro with (M' := M''); [exact NORMAL' | exact PATTERN' | ].
    eapply equality_transitive; [exact EQUAL | exact EQUAL'].
  - eapply _instantiate_closed_flexible_pattern_normal; [exact TYPED | exact IMAGES | exact T | exact SHAPE].
  - inv SHAPE. rename A0 into A''. rename M0 into M.
    pose proof (Typing_encode T) as (A' & BODY_TYPE & TYPE). red in TYPE. subst A.
    assert (LT : trm_height M < trm_height (Lam_trm x A'' M)) by now simpl; lia.
    obtain (NE & NF) with LT BODY_TYPE by IH.
    assert (PATTERN : pattern (L := extended_language) is_flexible_symbol ((x, A'') :: Gamma) (x :: xs) M).
    { econs. exact BODY. }
    obtain [M' NORMAL PATTERN' EQUAL] with PATTERN by NF.
    destruct PATTERN' as [v' SHAPE']. simpl. eapply normal_pattern_result_intro with (M' := Lam_trm x A'' M').
    + eapply @typNf_Lam with (L := extended_language). exact NORMAL.
    + econs. eapply pattern_shape_Lam. exact SHAPE'.
    + eapply @equality_Lam_same with (L := extended_language). exact EQUAL.
Qed.

Corollary _instantiate_closed_typed_pattern (sigma : assignment) (Gamma : context) (xs : list name) (M : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (T : Typing Gamma M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M)
  : normal_pattern_result (L := extended_language) is_flexible_symbol Gamma xs (_instantiate_closed sigma M) A.
Proof.
  obtain (NE & NF) with TYPED IMAGES T by _instantiate_closed_typed_pattern_aux. now apply NF.
Qed.

Lemma identity_assignment_pattern
  : assignment_pattern identity_assignment.
Proof.
  intros X.
  assert (NEUTRAL : typNe [] (@Con_trm extended_language (flexible X)) (meta_signature X)) by now econs 3.
  assert (PATTERN : pattern (L := extended_language) is_flexible_symbol [] [] (@Con_trm extended_language (flexible X))).
  { econs. now econs 3. }
  obtain [M NORMAL SHAPE EQUAL] with NEUTRAL PATTERN by normal_pattern_eta.
  eapply normal_pattern_result_intro with (M' := M); [exact NORMAL | exact SHAPE | ].
  eapply equality_transitive; [ | exact EQUAL].
  exact (_instantiate_closed_identity [] (@Con_trm extended_language (flexible X)) (meta_signature X) (@Con_typ extended_language [] (flexible X))).
Qed.

Lemma typed_pattern_normal (Gamma : context) (xs : list name) (M : term) (A : term_type)
  (T : Typing Gamma M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M)
  : normal_pattern_result (L := extended_language) is_flexible_symbol Gamma xs M A.
Proof.
  pose proof identity_assignment_typed as TYPED.
  pose proof identity_assignment_pattern as IMAGES.
  obtain [M' NORMAL PATTERN' EQUAL] with TYPED IMAGES T PATTERN by _instantiate_closed_typed_pattern.
  eapply normal_pattern_result_intro with (M' := M'); [exact NORMAL | exact PATTERN' | ].
  eapply equality_transitive; [ | exact EQUAL]. apply equality_symmetric. now apply _instantiate_closed_identity.
Qed.

Corollary assignment_update_pattern (sigma : assignment) (X : meta) (M : term)
  (IMAGES : assignment_pattern sigma)
  (IMAGE : normal_pattern_result (L := extended_language) is_flexible_symbol [] [] (@lams extended_language (meta_context X) M) (meta_signature X))
  : assignment_pattern (assignment_update X M sigma).
Proof.
  intros X'. unfold assignment_update. destruct (meta_hasEqDec X' X) as [EQ | NE]; [now subst X' | apply IMAGES].
Qed.

Lemma single_assignment_pattern (X : meta) (M : term)
  (T : Typing [] M (meta_signature X))
  (PATTERN : pattern (L := extended_language) is_flexible_symbol [] [] M)
  : assignment_pattern (single_assignment X (_binding_image X M)).
Proof.
  apply assignment_update_pattern; [apply identity_assignment_pattern | ].
  obtain [M' NORMAL PATTERN' EQUAL] with T PATTERN by typed_pattern_normal.
  eapply normal_pattern_result_intro with (M' := M'); [exact NORMAL | exact PATTERN' | ].
  eapply equality_transitive; [exact (_binding_image_close X M T) | exact EQUAL].
Qed.

Lemma NbE_typed_pattern (Gamma : context) (xs : list name) (M : term) (A : term_type)
  (T : Typing Gamma M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M)
  : pattern (L := extended_language) is_flexible_symbol Gamma xs (NbE M T).
Proof.
  obtain [M' NORMAL PATTERN' EQUAL] with T PATTERN by typed_pattern_normal.
  eapply pattern_alpha; [exact PATTERN' | ].
  rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A); [ | exact NORMAL | apply NbE_typNf].
  eapply equality_transitive; [ | apply NbE_sound]. now apply equality_symmetric.
Qed.

Lemma semantic_normalise_typed_pattern (Gamma : context) (xs : list name) (M : term) (A : term_type)
  (T : Typing Gamma M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M)
  : pattern (L := extended_language) is_flexible_symbol Gamma xs (semantic_normalise Gamma M A T).
Proof.
  eapply pattern_alpha with (M := NbE M T); [now apply NbE_typed_pattern | ].
  symmetry. apply semantic_normalise_alpha.
Qed.

End TYPED_PATTERN_CLOSURE.

Section SAME_HEAD_STATE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation check_meta_context := (check_meta_context (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Corollary _binding_image_metas (X : meta) (M : term)
  : metas (_binding_image X M) = metas M.
Proof.
  unfold _binding_image. apply metas_apps_variables.
Qed.

Lemma abstract_type_result (Gamma : context) (xs : list name) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  : type_result A' = type_result A.
Proof.
  unfold abstract_type in TYPE.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection TYPE as <-. clear FOUND.
  induction Psi as [ | [x A'] Psi IH]; simpl; [reflexivity | exact IH].
Qed.

Lemma flexible_view_result_type (Gamma : context) (M : term) (X : meta) (xs : list name) (A : term_type)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (TYPING : Typing Gamma M A)
  : A = type_result (meta_signature X).
Proof.
  obtain TYPE with VIEW TYPING by flexible_view_type.
  obtain ARITY with VIEW by flexible_view_arity.
  obtain ARITY' with TYPE by abstract_type_arity.
  obtain RESULT with TYPE by abstract_type_result.
  destruct A; simpl in ARITY', RESULT |- *; [now symmetry | lia].
Qed.

Lemma flexible_view_meta (Gamma : context) (M : term) (X : meta) (xs : list name)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  : In X (metas M).
Proof.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  pose proof (spine_reconstruct M) as EQ. rewrite SPINE in EQ. simpl in EQ. rewrite <- EQ.
  apply metas_apps_head. now left.
Qed.

Lemma same_head_restriction_solves (E : eqn) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (M : term)
  (VIEW : flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs))
  (VIEW' : flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs'))
  (TYPE : abstract_type E.(equation_context) (common_positions xs xs') (type_result (meta_signature X)) = Some (meta_signature X'))
  (ABSTRACT : abstract_names E.(equation_context) xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) (common_positions xs xs'))) = Some M)
  : solves (single_assignment X (_binding_image X M)) [E].
Proof.
  pose proof (flexible_view_type E.(equation_context) E.(equation_lhs) X xs E.(equation_type) VIEW E.(equation_lhs_typing)) as TYPE'.
  pose proof (flexible_view_type E.(equation_context) E.(equation_rhs) X xs' E.(equation_type) VIEW' E.(equation_rhs_typing)) as TYPE''.
  pose proof (flexible_view_result_type E.(equation_context) E.(equation_lhs) X xs E.(equation_type) VIEW E.(equation_lhs_typing)) as RESULT.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  obtain [Ms' SPINE' ARGUMENTS' DISTINCT' ARITY'] with VIEW' by flexible_view_sound.
  assert (CLOSED : Typing [] M (meta_signature X)).
  { eapply restriction_image_typed; [ | exact TYPE | apply common_positions_left | exact ABSTRACT].
    now rewrite <- RESULT.
  }
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M))).
  { now apply _binding_image_single_typed. }
  intros E' IN. destruct IN as [EQ | IN]; [subst E' | contradiction].
  pose proof (_closed_instantiated_flexible_spine (single_assignment X (_binding_image X M)) E.(equation_context) E.(equation_lhs) X xs E.(equation_type) TYPED VIEW E.(equation_lhs_typing)) as EQUAL.
  pose proof (_closed_instantiated_flexible_spine (single_assignment X (_binding_image X M)) E.(equation_context) E.(equation_rhs) X xs' E.(equation_type) TYPED VIEW' E.(equation_rhs_typing)) as EQUAL'.
  unfold single_assignment in EQUAL, EQUAL'. rewrite assignment_update_same in EQUAL, EQUAL'.
  assert (EQUAL'' : E.(equation_context) ⊢ apps M (map (@Var_trm extended_language) xs) = apps M (map (@Var_trm extended_language) xs') ⦂ E.(equation_type)).
  { eapply restriction_same_head_equal; [exact TYPE' | exact TYPE'' | | exact ABSTRACT | exact DISTINCT | exact DISTINCT']. now rewrite RESULT. }
  eapply equality_transitive; [exact EQUAL | ].
  eapply equality_transitive.
  - apply _binding_image_apply; [exact CLOSED | now apply abstract_type_spine_typing].
  - eapply equality_transitive; [exact EQUAL'' | ].
    apply equality_symmetric. eapply equality_transitive; [exact EQUAL' | ].
    apply _binding_image_apply; [exact CLOSED | now apply abstract_type_spine_typing].
Qed.

Lemma same_head_restriction_factors (Xs : list meta) (sigma : assignment) (E : eqn) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (M : term)
  (TYPED : assignment_typed sigma)
  (VIEW : flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs))
  (VIEW' : flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs'))
  (TYPE : abstract_type E.(equation_context) (common_positions xs xs') (type_result (meta_signature X)) = Some (meta_signature X'))
  (ABSTRACT : abstract_names E.(equation_context) xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) (common_positions xs xs'))) = Some M)
  (FRESH : ~ In X' Xs)
  (SOLVES : solves sigma [E])
  : factors_through Xs sigma (single_assignment X (_binding_image X M)).
Proof.
  pose proof (flexible_view_result_type E.(equation_context) E.(equation_lhs) X xs E.(equation_type) VIEW E.(equation_lhs_typing)) as RESULT.
  pose proof (flexible_view_type E.(equation_context) E.(equation_lhs) X xs E.(equation_type) VIEW E.(equation_lhs_typing)) as TYPE'.
  pose proof (flexible_view_type E.(equation_context) E.(equation_rhs) X xs' E.(equation_type) VIEW' E.(equation_rhs_typing)) as TYPE''.
  rewrite RESULT in TYPE', TYPE''.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  pose proof (_closed_instantiated_flexible_spine sigma E.(equation_context) E.(equation_lhs) X xs E.(equation_type) TYPED VIEW E.(equation_lhs_typing)) as EQUAL.
  pose proof (_closed_instantiated_flexible_spine sigma E.(equation_context) E.(equation_rhs) X xs' E.(equation_type) TYPED VIEW' E.(equation_rhs_typing)) as EQUAL'.
  pose proof (SOLVES E (or_introl eq_refl)) as EQUAL''.
  assert (SPINES : E.(equation_context) ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs) = apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs') ⦂ type_result (meta_signature X)).
  { rewrite <- RESULT. apply equality_symmetric in EQUAL. eapply equality_transitive; [exact EQUAL | ].
    eapply equality_transitive; [exact EQUAL'' | exact EQUAL'].
  }
  assert (T_HEAD : Typing E.(equation_context) (@lams extended_language (meta_context X) (sigma X)) (meta_signature X)).
  { eapply Typing_weakening; [exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)) | ]. intros x A LOOKUP. inv LOOKUP. }
  pose proof (abstract_type_spine_typing E.(equation_context) xs (type_result (meta_signature X)) (meta_signature X) TYPE') as T_ARGS.
  obtain T_SPINE with T_ARGS T_HEAD by spine_typing_apps.
  set (M' := NbE _ T_SPINE).
  assert (NORMAL : typNf E.(equation_context) M' (type_result (meta_signature X))) by now apply NbE_typNf.
  assert (NORMALIZES : E.(equation_context) ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs) = M' ⦂ type_result (meta_signature X)) by now apply NbE_sound.
  eapply restriction_factors; [exact TYPED | exact TYPE' | exact TYPE | apply common_positions_left | exact DISTINCT | exact FRESH | exact ABSTRACT | exact NORMALIZES | ].
  eapply same_head_normal_dependency; [exact T_HEAD | exact TYPE' | exact TYPE'' | exact DISTINCT | | exact NORMAL | exact NORMALIZES | exact SPINES].
  intros x. exact (assignment_typed_closed sigma TYPED X x).
Qed.

Lemma _restriction_meta_type (n : nat) (Gamma : context) (xs : list name) (A : term_type) (X : meta)
  (OBS : _restriction_meta n Gamma xs A = Some X)
  : abstract_type Gamma xs A = Some (meta_signature X).
Proof.
  unfold _restriction_meta in OBS. unfold abstract_type.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  simpl in OBS.
  destruct (check_meta_context Psi) as [Psi' | ] eqn: CHECK; [ | discriminate].
  injection OBS as <-. unfold meta_signature, meta_context, meta_type. simpl.
  obtain EQ with CHECK by check_meta_context_sound. now rewrite EQ.
Qed.

Lemma _restriction_meta_complete_type (n : nat) (Gamma : context) (xs : list name) (A : term_type) (A' : term_type)
  (TYPE : abstract_type Gamma xs A = Some A')
  (DISTINCT : NoDup xs)
  : exists X : meta, _restriction_meta n Gamma xs A = Some X /\ meta_signature X = A'.
Proof.
  pose proof TYPE as TYPE'. unfold abstract_type in TYPE'.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  pose proof (@_restriction_meta_complete L n Gamma xs A Psi FOUND DISTINCT) as (X & OBS).
  exists X. split; [exact OBS | ]. eapply _restriction_meta_signature; [exact OBS | exact TYPE].
Qed.

Lemma restrict_same_head_correct (Es : problem) (s : kernel_state) (s' : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (xs' : list name)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (VIEW : flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs))
  (VIEW' : flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs'))
  (STEP : restrict_meta s E.(equation_context) X xs (common_positions xs xs') Es' = kernel_next s')
  : state_correct Es s'.
Proof.
  unfold restrict_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (_restriction_meta s.(next_meta) E.(equation_context) (common_positions xs xs') (type_result (meta_signature X))) as [X' | ] eqn: FRESH_META; [ | discriminate].
  destruct (abstract_names E.(equation_context) xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) (common_positions xs xs')))) as [M | ] eqn: ABSTRACT; [ | discriminate].
  obtain TYPE with FRESH_META by _restriction_meta_type.
  obtain (INDEX & TYPE_META & NAMES) with FRESH_META by _restriction_meta_fields.
  pose proof (flexible_view_type E.(equation_context) E.(equation_lhs) X xs E.(equation_type) VIEW E.(equation_lhs_typing)) as TYPE'.
  pose proof (flexible_view_result_type E.(equation_context) E.(equation_lhs) X xs E.(equation_type) VIEW E.(equation_lhs_typing)) as RESULT.
  rewrite RESULT in TYPE'.
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M))).
  { apply _binding_image_single_typed. eapply restriction_image_typed with (X' := X'); [exact TYPE' | exact TYPE | apply common_positions_left | exact ABSTRACT]. }
  eapply apply_assignment_remove_equation_correct with (TYPED := TYPED); [exact CORRECT | exact WELL_FORMED | exact PENDING | | | exact STEP].
  - eapply same_head_restriction_solves with (X' := X'); [exact VIEW | exact VIEW' | exact TYPE | exact ABSTRACT].
  - intros rho TYPED_RHO SOLVES. eapply same_head_restriction_factors with (X' := X'); [exact TYPED_RHO | exact VIEW | exact VIEW' | exact TYPE | exact ABSTRACT | | exact SOLVES].
    intros IN. destruct WELL_FORMED as [_ _ _ FRESH _ _]. obtain LT with IN by FRESH. unfold meta_index in INDEX. lia.
Qed.

Lemma common_positions_nodup (xs : list name) (xs' : list name)
  (DISTINCT : NoDup xs)
  : NoDup (common_positions xs xs').
Proof.
  revert xs'. induction DISTINCT; intros [ | x' xs']; simpl; try now econs.
  destruct (name_hasEqDec x x') as [EQ | NE]; [ | apply IHDISTINCT].
  econs; [ | apply IHDISTINCT]. intros IN. apply H. eapply common_positions_left. exact IN.
Qed.

Lemma restrict_meta_no_invalid (s : kernel_state) (Gamma : context) (M : term) (A : term_type) (X : meta) (xs : list name) (xs' : list name) (Es : problem)
  (ACTIVE : In X s.(active_metas))
  (TYPING : Typing Gamma M A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (SUBSET : incl xs' xs)
  (DISTINCT' : NoDup xs')
  : restrict_meta s Gamma X xs xs' Es ≠ kernel_failed invalid_problem.
Proof.
  obtain TYPE with VIEW TYPING by flexible_view_type.
  obtain RESULT with VIEW TYPING by flexible_view_result_type. rewrite RESULT in TYPE.
  obtain (A' & TYPE') with TYPE SUBSET by abstract_type_subset.
  pose proof (_restriction_meta_complete_type s.(next_meta) Gamma xs' (type_result (meta_signature X)) A' TYPE' DISTINCT') as (X' & FRESH & SIGNATURE).
  rewrite <- SIGNATURE in TYPE'.
  pose proof (@abstract_names_exists L Gamma xs (apps (@Con_trm extended_language (@flexible L X')) (map (@Var_trm extended_language) xs')) (type_result (meta_signature X)) (meta_signature X) TYPE) as (M' & ABSTRACT).
  assert (MEMBER : meta_member X s.(active_metas) = true) by now rewrite meta_member_spec.
  unfold restrict_meta. rewrite MEMBER, FRESH, ABSTRACT. apply apply_assignment_no_invalid.
  apply _binding_image_single_typed. eapply @restriction_image_typed with (L := L) (X' := X'); [exact TYPE | exact TYPE' | exact SUBSET | exact ABSTRACT].
Qed.

Lemma restrict_same_head_no_invalid (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (xs' : list name)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (VIEW : flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs))
  : restrict_meta s E.(equation_context) X xs (common_positions xs xs') Es' ≠ kernel_failed invalid_problem.
Proof.
  eapply restrict_meta_no_invalid; [ | exact E.(equation_lhs_typing) | exact VIEW | apply common_positions_left | ].
  - destruct WELL_FORMED as [_ _ _ _ SUPPORT _]. apply SUPPORT. unfold kernel_constraints. rewrite PENDING. unfold problem_metas. simpl.
    apply in_or_app. left. apply in_or_app. left. eapply flexible_view_meta. exact VIEW.
  - obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
    now apply common_positions_nodup.
Qed.

End SAME_HEAD_STATE.

Section PATTERN_IMAGE_CONSTRUCTION.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma normal_convertible_variable_metas (Gamma : context) (M : term) (A : term_type) (x : name)
  (NORMAL : typNf Gamma M A)
  (CONVERTIBLE : convertible Gamma M (Var_trm x))
  : metas M = [].
Proof.
  destruct CONVERTIBLE as [A' T T' EQUAL]. obtain [T''] with NORMAL by typNf_Typing.
  pose proof (Typing_unique Gamma M A' A T T'') as EQ. subst A'.
  assert (ALPHA : alpha_equiv M (NbE (Var_trm x) T')).
  { rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A); [ | exact NORMAL | apply NbE_typNf].
    eapply equality_transitive; [exact EQUAL | apply NbE_sound].
  }
  rewrite metas_alpha with (M' := NbE (Var_trm x) T') by exact ALPHA.
  pose proof (NbE_metas Gamma (Var_trm x) A T') as SUPPORT.
  destruct (metas (NbE (Var_trm x) T')) as [ | X Xs]; [reflexivity | ].
  exfalso. apply SUPPORT with (a := X). now left.
Qed.

Lemma eta_variables_normal_metas (Gamma : context) (xs : list name) (Ms : list term) (xs' : list name)
  (NORMAL : Forall (fun M : term => exists A : term_type, typNf Gamma M A) Ms)
  (ARGUMENTS : eta_variables Gamma xs Ms = Some xs')
  : Forall (fun M : term => metas M = []) Ms.
Proof.
  rewrite eta_variables_spec in ARGUMENTS. induction ARGUMENTS; inv NORMAL; econs; [ | exact (IHARGUMENTS H3)].
  destruct H2 as (A & NF). destruct H as (IN & CONVERTIBLE). eapply normal_convertible_variable_metas; eassumption.
Qed.

Corollary metas_apps_empty (M : term) (Ms : list term)
  (EMPTY : Forall (fun M' : term => metas M' = []) Ms)
  : metas (apps M Ms) = metas M.
Proof.
  revert M. induction EMPTY; intros M; simpl; [reflexivity | ]. rewrite IHEMPTY. simpl. now rewrite H, app_nil_r.
Qed.

Lemma normal_flexible_view_metas (Gamma : context) (M : term) (A : term_type) (X : meta) (xs : list name)
  (NORMAL : typNf Gamma M A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  : metas M = [X].
Proof.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  obtain NORMAL' with NORMAL by typNf_spine_normal. rewrite SPINE in NORMAL'. simpl in NORMAL'.
  obtain EMPTY with NORMAL' ARGUMENTS by eta_variables_normal_metas.
  rewrite <- spine_reconstruct with (M := M). rewrite SPINE. simpl. now rewrite metas_apps_empty.
Qed.

Lemma abstract_names_pattern (Gamma : context) (xs : list name) (ys : list name) (M : term) (M' : term)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma ys M)
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  : pattern (L := extended_language) is_flexible_symbol Gamma ys M'.
Proof.
  revert M' ABSTRACT. induction xs as [ | x xs IH]; intros M' ABSTRACT.
  - inv ABSTRACT. exact PATTERN.
  - rewrite abstract_names_cons in ABSTRACT.
    destruct (L.lookup x Gamma) as [A | ] eqn: LOOKUP; [ | discriminate].
    destruct (abstract_names Gamma xs M) as [M'' | ] eqn: ABSTRACT'; [ | discriminate]. inv ABSTRACT.
    assert (LOOKUP' : Lookup x A Gamma) by now eapply Lookup_from_lookup_eq.
    obtain LE with LOOKUP' by le_ctx_lookup_cons.
    assert (PATTERN' : pattern (L := extended_language) is_flexible_symbol Gamma ys M'') by now apply IH.
    destruct PATTERN' as [v SHAPE]. econs. eapply pattern_shape_Lam.
    eapply pattern_shape_context; [exact SHAPE | | ].
    + intros x' A' FREE LOOKUP''. now apply LE.
    + intros x' FREE IN. now right.
Qed.

Lemma closed_pattern_context (Gamma : context) (xs : list name) (M : term) (A : term_type)
  (T : Typing [] M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M)
  : pattern (L := extended_language) is_flexible_symbol [] [] M.
Proof.
  assert (CLOSED : forall x : name, is_free_in x M = false).
  { intros x. rewrite <- not_true_iff_false. intros FREE.
    obtain (A' & [LOOKUP]) with T FREE by typing_free_lookup. inv LOOKUP.
  }
  destruct PATTERN as [v SHAPE]. econs. eapply pattern_shape_context; [exact SHAPE | | ].
  - intros x A' FREE LOOKUP. rewrite CLOSED in FREE. discriminate.
  - intros x FREE IN. rewrite CLOSED in FREE. discriminate.
Qed.

Lemma single_assignment_abstract_pattern (Gamma : context) (xs : list name) (ys : list name) (X : meta) (M : term) (M' : term)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma ys M)
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  (T : Typing [] M' (meta_signature X))
  : assignment_pattern (single_assignment X (_binding_image X M')).
Proof.
  apply single_assignment_pattern; [exact T | ]. eapply closed_pattern_context; [exact T | ].
  eapply abstract_names_pattern; [exact PATTERN | exact ABSTRACT].
Qed.

End PATTERN_IMAGE_CONSTRUCTION.

Section FLEXIBLE_NODES.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma nf_rename_nodes (M : term) (r : name -> name) (k : nat)
  : term_nodes (nf_rename r k M) = term_nodes M.
Proof.
  revert r k. induction M; intros r k; simpl; [reflexivity | | | reflexivity].
  - now rewrite IHM1, IHM2.
  - now rewrite IHM.
Qed.

Lemma flexible_normal_nodes (sigma : assignment) (Gamma : context) (Gamma' : context) (M : term) (M' : term) (M'' : term) (M''' : term) (X : meta) (xs : list name) (xs' : list name) (A : term_type) (A' : term_type)
  (TYPED : assignment_typed sigma)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (VIEW' : flexible_view Gamma' M' = Some (X, xs'))
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma' M' A')
  (NORMAL : typNf Gamma M'' A)
  (NORMAL' : typNf Gamma' M''' A')
  (NORMALIZES : Gamma ⊢ _instantiate_closed sigma M = M'' ⦂ A)
  (NORMALIZES' : Gamma' ⊢ _instantiate_closed sigma M' = M''' ⦂ A')
  : term_nodes M'' = term_nodes M'''.
Proof.
  obtain RESULT with VIEW TYPING by flexible_view_result_type.
  obtain RESULT' with VIEW' TYPING' by flexible_view_result_type. subst A A'.
  obtain TYPE with VIEW TYPING by flexible_view_type.
  obtain TYPE' with VIEW' TYPING' by flexible_view_type.
  obtain ARGUMENTS with TYPE by abstract_type_spine_typing.
  obtain ARGUMENTS' with TYPE' by abstract_type_spine_typing.
  assert (T_HEAD : Typing Gamma (@lams extended_language (meta_context X) (sigma X)) (meta_signature X)).
  { eapply Typing_weakening; [exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)) | ]. intros x A LOOKUP. inv LOOKUP. }
  assert (T_HEAD' : Typing Gamma' (@lams extended_language (meta_context X) (sigma X)) (meta_signature X)).
  { eapply Typing_weakening; [exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)) | ]. intros x A LOOKUP. inv LOOKUP. }
  obtain T with ARGUMENTS T_HEAD by spine_typing_apps.
  obtain T' with ARGUMENTS' T_HEAD' by spine_typing_apps.
  obtain [U] with NORMAL by typNf_Typing.
  obtain [U'] with NORMAL' by typNf_Typing.
  assert (LENGTH : length xs = length xs').
  { obtain ARITY with VIEW by flexible_view_arity.
    obtain ARITY' with VIEW' by flexible_view_arity. congruence.
  }
  set (r := fun x : name => mk_name 0).
  assert (HEAD : @sem_rel extended_language (meta_signature X) (sem_denote T_HEAD (sem_reflected_env Gamma r)) (sem_denote T_HEAD' (sem_reflected_env Gamma' r))).
  { eapply sem_denote_context.
    - intros x A FREE LOOKUP. pose proof (assignment_typed_closed sigma TYPED X x) as CLOSED. rewrite CLOSED in FREE. discriminate.
    - intros x A LOOKUP LOOKUP' FREE. pose proof (assignment_typed_closed sigma TYPED X x) as CLOSED. rewrite CLOSED in FREE. discriminate.
  }
  assert (APPLICATION : @sem_rel extended_language (type_result (meta_signature X)) (sem_denote T (sem_reflected_env Gamma r)) (sem_denote T' (sem_reflected_env Gamma' r))).
  { eapply sem_spine_variables_context_related with (ARGUMENTS := ARGUMENTS) (ARGUMENTS' := ARGUMENTS'); [ | exact HEAD].
    apply names_Forall2_by_index; [exact LENGTH | ]. intros. reflexivity.
  }
  assert (EQUAL : Gamma ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs) = M'' ⦂ type_result (meta_signature X)).
  { eapply equality_transitive; [ | exact NORMALIZES]. apply equality_symmetric.
    eapply _closed_instantiated_flexible_spine; [exact TYPED | exact VIEW | exact TYPING].
  }
  assert (EQUAL' : Gamma' ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs') = M''' ⦂ type_result (meta_signature X)).
  { eapply equality_transitive; [ | exact NORMALIZES']. apply equality_symmetric.
    eapply _closed_instantiated_flexible_spine; [exact TYPED | exact VIEW' | exact TYPING'].
  }
  assert (RELATED : @sem_rel extended_language (type_result (meta_signature X)) (sem_denote U (sem_reflected_env Gamma r)) (sem_denote U' (sem_reflected_env Gamma' r))).
  { eapply sem_rel_trans with (v' := sem_denote T (sem_reflected_env Gamma r)).
    - eapply sem_equality; [ | apply sem_reflected_env_related]. apply equality_symmetric. exact EQUAL.
    - eapply sem_rel_trans; [exact APPLICATION | ].
      eapply sem_equality; [exact EQUAL' | apply sem_reflected_env_related].
  }
  assert (RENAMED : nf_rename r 0 M'' = nf_rename r 0 M''').
  { rewrite <- sem_nf_normal with (NF := NORMAL) (T := U) (rho := sem_reflected_env Gamma r) by now apply sem_reflected_env_related.
    rewrite <- sem_nf_normal with (NF := NORMAL') (T := U') (rho := sem_reflected_env Gamma' r) by now apply sem_reflected_env_related.
    apply sem_quote_rel. exact RELATED.
  }
  rewrite <- nf_rename_nodes with (r := r) (k := 0) (M := M''), <- nf_rename_nodes with (r := r) (k := 0) (M := M'''). now rewrite RENAMED.
Qed.

End FLEXIBLE_NODES.

Section OCCURS_BOUND.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma term_nodes_subst_vars (M : term) (s : subst extended_language)
  (VARS : forall x : name, exists x' : name, s x = Var_trm x')
  : term_nodes (subst_trm s M) = term_nodes M.
Proof.
  revert s VARS. induction M as [x | M IH M' IH' | x A M IH | c]; intros s VARS; simpl.
  - pose proof (VARS x) as (x' & EQ). now rewrite EQ.
  - now rewrite IH, IH' by exact VARS.
  - f_equal. apply IH. intros x'. unfold cons_subst. destruct (B.decide (x' = x)); [now eexists | apply VARS].
  - reflexivity.
Qed.

Lemma term_nodes_alpha (M : term) (M' : term)
  (ALPHA : alpha_equiv M M')
  : term_nodes M = term_nodes M'.
Proof.
  assert (VARS : forall x : name, exists x' : name, (@nil_subst extended_language) x = Var_trm x') by now intros x; exists x.
  unfold alpha_equiv in ALPHA.
  rewrite <- term_nodes_subst_vars with (M := M) (s := nil_subst) by exact VARS.
  rewrite <- term_nodes_subst_vars with (M := M') (s := nil_subst) by exact VARS.
  now rewrite ALPHA.
Qed.

Variant neutral_occurs_result (Gamma : context) (M : term) (A : term_type) (X : meta) (n : nat) (sigma : assignment) : Prop :=
  | neutral_occurs_result_intro (M' : term)
    (NORMAL : typNe Gamma M' A)
    (EQUAL : Gamma ⊢ _instantiate_closed sigma M = M' ⦂ A)
    (BOUND : In X (metas M) -> n < term_nodes M').

Variant normal_occurs_result (Gamma : context) (M : term) (A : term_type) (X : meta) (n : nat) (sigma : assignment) : Prop :=
  | normal_occurs_result_intro (M' : term)
    (NORMAL : typNf Gamma M' A)
    (EQUAL : Gamma ⊢ _instantiate_closed sigma M = M' ⦂ A)
    (BOUND : In X (metas M) -> n <= term_nodes M').

Context (sigma : assignment) (X : meta) (n : nat).

Hypothesis TYPED : assignment_typed sigma.
Hypothesis COUNT : forall Gamma : context, forall M : term, forall A : term_type, forall M' : term, forall xs : list name, typNf Gamma M A -> flexible_view Gamma M = Some (X, xs) -> typNf Gamma M' A -> Gamma ⊢ _instantiate_closed sigma M = M' ⦂ A -> term_nodes M' = n.

Lemma _instantiate_closed_occurs_neutral (Gamma : context) (M : term) (A : term_type)
  (NORMAL : typNe Gamma M A)
  : pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M rigid_view -> neutral_occurs_result Gamma M A X n sigma
with instantiate_occurs_normal (Gamma : context) (M : term) (A : term_type)
  (NORMAL : typNf Gamma M A)
  : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M -> normal_occurs_result Gamma M A X n sigma.
Proof.
  - destruct NORMAL as [x A LOOKUP | M M' A A' NORMAL NORMAL' | c A EQ]; intros SHAPE; inv SHAPE; simpl.
    + eapply neutral_occurs_result_intro with (M' := Var_trm x).
      * econs 1. exact LOOKUP.
      * econs 1. econs 1. exact LOOKUP.
      * intros IN. contradiction.
    + obtain [M'' NORMAL'' EQUAL BOUND] with NORMAL FUNCTION by _instantiate_closed_occurs_neutral.
      assert (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M') by now exists v.
      obtain [M''' NORMAL''' EQUAL' BOUND'] with NORMAL' PATTERN by instantiate_occurs_normal.
      eapply neutral_occurs_result_intro with (M' := App_trm M'' M''').
      * eapply typNe_App; [exact NORMAL'' | exact NORMAL'''].
      * simpl. eapply equality_App; [exact EQUAL | exact EQUAL'].
      * intros IN. simpl in IN |- *. rewrite in_app_iff in IN. destruct IN as [IN | IN].
        { obtain LT with IN by BOUND. lia. }
        { obtain LE with IN by BOUND'. lia. }
    + destruct c as [c | X']; [ | discriminate]. simpl.
      eapply neutral_occurs_result_intro with (M' := @Con_trm extended_language (external c)).
      * econs 3. reflexivity.
      * econs 1. exact (@Con_typ extended_language Gamma (external c)).
      * intros IN. contradiction.
  - destruct NORMAL as [M A NORMAL BASIC | x M A A' NORMAL]; intros [v SHAPE].
    + destruct v as [ | xs | ].
      * obtain [M' NORMAL' EQUAL BOUND] with NORMAL SHAPE by _instantiate_closed_occurs_neutral.
        eapply normal_occurs_result_intro with (M' := M').
        { econs 1; [exact NORMAL' | exact BASIC]. }
        { exact EQUAL. }
        { intros IN. obtain LT with IN by BOUND. lia. }
      * assert (NF : typNf Gamma M A) by now econs 1.
        obtain (X' & VIEW) with SHAPE NF by flexible_pattern_complete.
        obtain [T] with NORMAL by typNe_Typing.
        obtain T' with TYPED T by _instantiate_closed_typing.
        eapply normal_occurs_result_intro with (M' := NbE (_instantiate_closed sigma M) T').
        { apply NbE_typNf. }
        { apply NbE_sound. }
        { intros IN. rewrite normal_flexible_view_metas with (Gamma := Gamma) (A := A) (X := X') (xs := xs) in IN by assumption.
          destruct IN as [EQ | IN]; [subst X' | contradiction].
          pose proof (COUNT Gamma M A (NbE (_instantiate_closed sigma M) T') xs NF VIEW (NbE_typNf _ _ _ T') (NbE_sound _ _ _ T')) as EQ. lia.
        }
      * inv SHAPE. inv NORMAL.
    + inv SHAPE.
      assert (PATTERN : pattern (L := extended_language) is_flexible_symbol ((x, A) :: Gamma) (context_names ((x, A) :: Gamma)) M) by now exists v0.
      obtain [M' NORMAL' EQUAL BOUND] with NORMAL PATTERN by instantiate_occurs_normal.
      eapply normal_occurs_result_intro with (M' := Lam_trm x A M').
      * eapply @typNf_Lam with (L := extended_language). exact NORMAL'.
      * simpl. eapply @equality_Lam_same with (L := extended_language). exact EQUAL.
      * intros IN. simpl in IN |- *. obtain LE with IN by BOUND. lia.
Qed.

End OCCURS_BOUND.

Section RESTRICTION_PATTERN.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma pattern_shape_apps_variables (Gamma : context) (M : term) (xs : list name) (xs' : list name) (A : term_type) (A' : term_type)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M (flexible_pattern_view xs))
  (ARGUMENTS : spine_typing Gamma A (map (@Var_trm extended_language) xs') A')
  (DISTINCT : NoDup (xs ++ xs'))
  : pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) (apps M (map (@Var_trm extended_language) xs')) (flexible_pattern_view (xs ++ xs')).
Proof.
  revert M xs A SHAPE ARGUMENTS DISTINCT. induction xs' as [ | x xs' IH]; intros M xs A SHAPE ARGUMENTS DISTINCT; simpl in ARGUMENTS |- *.
  - now rewrite app_nil_r.
  - inv ARGUMENTS. replace (xs ++ x :: xs') with ((xs ++ [x]) ++ xs') by now rewrite <- app_assoc.
    eapply IH; [ | exact ARGUMENTS0 | ].
    + eapply pattern_shape_FlexApp; [exact SHAPE | | | ].
      * apply lookup_name_in with (A := A0). exact (Typing_encode ARGUMENT).
      * econs; [exact ARGUMENT | exact ARGUMENT | ]. econs 1. exact ARGUMENT.
      * intros IN. pose proof (NoDup_app_disjoint xs (x :: xs') DISTINCT x IN) as NOT_IN. apply NOT_IN. now left.
    + rewrite <- app_assoc. exact DISTINCT.
Qed.

Lemma flexible_apps_variables_pattern (Gamma : context) (X : meta) (xs : list name) (A : term_type)
  (T : Typing Gamma (apps (@Con_trm extended_language (flexible X)) (map (@Var_trm extended_language) xs)) A)
  (DISTINCT : NoDup xs)
  : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) (apps (@Con_trm extended_language (flexible X)) (map (@Var_trm extended_language) xs)).
Proof.
  obtain [A' HEAD ARGUMENTS] with T by typing_apps. eapply pattern_intro with (v := flexible_pattern_view xs).
  change (pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) (apps (@Con_trm extended_language (flexible X)) (map (@Var_trm extended_language) xs)) (flexible_pattern_view ([] ++ xs))).
  eapply pattern_shape_apps_variables; [now econs 3 | exact ARGUMENTS | exact DISTINCT].
Qed.

Lemma restriction_assignment_pattern (Gamma : context) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (M : term) (A : term_type)
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) = Some M)
  (BODY : Typing Gamma (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) A)
  (T : Typing [] M (meta_signature X))
  (DISTINCT : NoDup xs')
  : assignment_pattern (single_assignment X (_binding_image X M)).
Proof.
  eapply single_assignment_abstract_pattern; [ | exact ABSTRACT | exact T].
  eapply flexible_apps_variables_pattern; [exact BODY | exact DISTINCT].
Qed.

End RESTRICTION_PATTERN.

Section ASSIGNMENT_INVARIANTS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Corollary _instantiate_closed_problem_normal (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  : Forall equation_normal (_instantiate_closed_problem sigma TYPED Es).
Proof.
  unfold _instantiate_closed_problem. rewrite Forall_map. rewrite Forall_forall. intros E IN. apply normalise_equation_normal.
Qed.

Lemma _instantiate_closed_problem_pattern (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (PATTERN : Forall equation_pattern Es)
  : Forall equation_pattern (_instantiate_closed_problem sigma TYPED Es).
Proof.
  unfold _instantiate_closed_problem. rewrite Forall_map. rewrite Forall_forall in PATTERN |- *.
  intros E IN. obtain [PATTERN_LHS PATTERN_RHS] with IN by PATTERN. econs; simpl.
  - obtain [M NORMAL PATTERN' EQUAL] with TYPED IMAGES E.(equation_lhs_typing) PATTERN_LHS by _instantiate_closed_typed_pattern.
    eapply pattern_alpha; [exact PATTERN' | ].
    rewrite <- typNf_equality_iff_alpha with (Gamma := E.(equation_context)) (A := E.(equation_type)); [ | exact NORMAL | apply semantic_normalise_normal].
    eapply equality_transitive; [ | apply semantic_normalise_sound]. now apply equality_symmetric.
  - obtain [M NORMAL PATTERN' EQUAL] with TYPED IMAGES E.(equation_rhs_typing) PATTERN_RHS by _instantiate_closed_typed_pattern.
    eapply pattern_alpha; [exact PATTERN' | ].
    rewrite <- typNf_equality_iff_alpha with (Gamma := E.(equation_context)) (A := E.(equation_type)); [ | exact NORMAL | apply semantic_normalise_normal].
    eapply equality_transitive; [ | apply semantic_normalise_sound]. now apply equality_symmetric.
Qed.

Lemma _instantiate_closed_problem_support (sigma : assignment) (Es : problem) (Xs : list meta)
  (TYPED : assignment_typed sigma)
  (SUPPORT : forall X : meta, In X (problem_metas Es) -> incl (metas (sigma X)) Xs)
  : incl (problem_metas (_instantiate_closed_problem sigma TYPED Es)) Xs.
Proof.
  intros X IN. unfold problem_metas, _instantiate_closed_problem in IN. rewrite in_flat_map in IN. destruct IN as (E' & IN & IN').
  rewrite in_map_iff in IN. destruct IN as (E & EQ & IN). subst E'. simpl in IN'.
  rewrite in_app_iff in IN'. destruct IN' as [IN' | IN'].
  - obtain IN'' with IN' by semantic_normalise_metas. rewrite _metas_instantiate_closed in IN''. destruct IN'' as (X' & IN'' & IN''').
    apply SUPPORT with (X := X'); [ | exact IN''']. unfold problem_metas. rewrite in_flat_map. exists E. split; [exact IN | ]. apply in_or_app. now left.
  - obtain IN'' with IN' by semantic_normalise_metas. rewrite _metas_instantiate_closed in IN''. destruct IN'' as (X' & IN'' & IN''').
    apply SUPPORT with (X := X'); [ | exact IN''']. unfold problem_metas. rewrite in_flat_map. exists E. split; [exact IN | ]. apply in_or_app. now right.
Qed.

Lemma apply_assignment_well_formed (Es : problem) (s : kernel_state) (s' : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (TYPED : assignment_typed sigma)
  (PENDING : incl Es' s.(pending_equations))
  (DISTINCT : NoDup Xs)
  (FRESH : forall X : meta, In X Xs -> fst X < n)
  (SUPPORT : forall X : meta, In X s.(active_metas) -> incl (metas (sigma X)) Xs)
  (STEP : apply_assignment s sigma Xs n Es' = kernel_next s')
  : state_well_formed Es s'.
Proof.
  unfold apply_assignment in STEP. rewrite _instantiate_closed_problem_checked_complete with (TYPED := TYPED) in STEP. inv STEP.
  destruct WELL_FORMED as [TYPED' NORMAL DISTINCT' FRESH' PENDING' ACCUMULATED].
  econs; simpl; unfold kernel_constraints; simpl; rewrite ?app_nil_r.
  - apply assignment_compose_typed; assumption.
  - apply _instantiate_closed_problem_normal.
  - exact DISTINCT.
  - exact FRESH.
  - apply _instantiate_closed_problem_support. intros X IN. apply SUPPORT. apply PENDING'.
    unfold problem_metas in IN |- *. rewrite in_flat_map in IN |- *. destruct IN as (E & IN & IN').
    exists E. split; [ | exact IN'].
    unfold kernel_constraints. rewrite in_app_iff in IN |- *. destruct IN as [IN | IN].
    + left. now apply PENDING.
    + now right.
  - intros X IN X' IN'. unfold assignment_compose in IN'. rewrite _metas_instantiate_closed in IN'.
    destruct IN' as (X'' & IN' & IN''). apply SUPPORT with (X := X''); [ | exact IN''].
    eapply ACCUMULATED; [exact IN | exact IN'].
Qed.

End ASSIGNMENT_INVARIANTS.

Section PRUNING_DEPENDENCY.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Variant supported_instance (sigma : assignment) (Gamma : context) (M : term) (A : term_type) (xs : list name) : Prop :=
  | supported_instance_intro (M' : term)
    (EQUAL : Gamma ⊢ _instantiate_closed sigma M = M' ⦂ A)
    (SCOPE : forall x : name, is_free_in x M' = true -> In x xs).

Variant neutral_instance (sigma : assignment) (Gamma : context) (M : term) (A : term_type) : Prop :=
  | neutral_instance_intro (M' : term)
    (NORMAL : typNe Gamma M' A)
    (EQUAL : Gamma ⊢ _instantiate_closed sigma M = M' ⦂ A).

Lemma normalise_rigid_instance (sigma : assignment) (Gamma : context) (M : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (NORMAL : typNe Gamma M A)
  (RIGID : rigid_atom (fst (spine M)))
  : neutral_instance sigma Gamma M A.
Proof.
  induction NORMAL.
  - eapply neutral_instance_intro with (M' := Var_trm x).
    + now econs 1.
    + econs 1. now econs 1.
  - assert (RIGID' : rigid_atom (fst (spine u))).
    { simpl in RIGID. destruct (spine u). exact RIGID. }
    obtain [M' NORMAL' EQUAL] with RIGID' by IHNORMAL.
    obtain [T] with v_typNf by typNf_Typing.
    obtain T' with TYPED T by _instantiate_closed_typing.
    eapply neutral_instance_intro with (M' := App_trm M' (NbE (_instantiate_closed sigma v) T')).
    + econs 2; [exact NORMAL' | apply NbE_typNf].
    + simpl. eapply equality_App; [exact EQUAL | apply NbE_sound].
  - destruct c as [c | X]; [ | inv RIGID]. subst ty.
    eapply neutral_instance_intro with (M' := @Con_trm extended_language (external c)).
    + econs 3. reflexivity.
    + econs 1. econs 4.
Qed.

Lemma supported_instance_App (sigma : assignment) (Gamma : context) (M : term) (M' : term) (A : term_type) (A' : term_type) (xs : list name)
  (TYPED : assignment_typed sigma)
  (NORMAL : typNe Gamma M (A -> A')%typ)
  (NORMAL' : typNf Gamma M' A)
  (RIGID : rigid_atom (fst (spine M)))
  (SUPPORTED : supported_instance sigma Gamma (App_trm M M') A' xs)
  : supported_instance sigma Gamma M (A -> A')%typ xs /\ supported_instance sigma Gamma M' A xs.
Proof.
  destruct SUPPORTED as [M'' EQUAL SCOPE].
  obtain [M''' NORMAL'' EQUAL'] with TYPED NORMAL RIGID by normalise_rigid_instance.
  obtain [T] with NORMAL' by typNf_Typing.
  obtain T' with TYPED T by _instantiate_closed_typing.
  set (M'''' := NbE (_instantiate_closed sigma M') T').
  assert (NF : typNf Gamma M'''' A) by apply NbE_typNf.
  assert (EQUAL'' : Gamma ⊢ _instantiate_closed sigma M' = M'''' ⦂ A) by apply NbE_sound.
  assert (SCOPE' : forall x : name, is_free_in x (App_trm M''' M'''') = true -> In x xs).
  { intros x FREE. apply SCOPE. eapply normal_equality_free; [ | | exact FREE].
    - left. econs 2; [exact NORMAL'' | exact NF].
    - eapply equality_transitive; [ | exact EQUAL].
      apply equality_symmetric. simpl. eapply equality_App; [exact EQUAL' | exact EQUAL''].
  }
  split.
  - eapply supported_instance_intro with (M' := M'''); [exact EQUAL' | ].
    intros x FREE. apply SCOPE'. now apply is_free_in_App_l.
  - eapply supported_instance_intro with (M' := M''''); [exact EQUAL'' | ].
    intros x FREE. apply SCOPE'. now apply is_free_in_App_r.
Qed.

Lemma supported_instance_Lam (sigma : assignment) (Gamma : context) (x : name) (M : term) (A : term_type) (A' : term_type) (xs : list name)
  (TYPED : assignment_typed sigma)
  (NORMAL : typNf ((x, A) :: Gamma) M A')
  (SUPPORTED : supported_instance sigma Gamma (Lam_trm x A M) (A -> A')%typ xs)
  : supported_instance sigma ((x, A) :: Gamma) M A' (x :: xs).
Proof.
  destruct SUPPORTED as [M' EQUAL SCOPE].
  obtain [T] with NORMAL by typNf_Typing.
  obtain T' with TYPED T by _instantiate_closed_typing.
  eapply supported_instance_intro with (M' := NbE (_instantiate_closed sigma M) T'); [apply NbE_sound | ].
  intros x' FREE. destruct (name_hasEqDec x' x) as [EQ | NE]; [now left | right].
  apply SCOPE. eapply normal_equality_free; [ | | ].
  - right. econs 2. apply NbE_typNf.
  - eapply equality_transitive; [ | exact EQUAL]. apply equality_symmetric.
    apply @equality_Lam_same with (L := extended_language). apply NbE_sound.
  - simpl. rewrite andb_true_iff, negb_true_iff, eqb_neq. split; [congruence | exact FREE].
Qed.

Lemma supported_flexible_normal (sigma : assignment) (Gamma : context) (M : term) (A : term_type) (X : meta) (xs : list name) (xs' : list name)
  (TYPED : assignment_typed sigma)
  (NORMAL : typNf Gamma M A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (SUPPORTED : supported_instance sigma Gamma M A xs')
  : exists M' : term, typNf Gamma M' A /\ (Gamma ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs) = M' ⦂ A) /\ (forall x : name, is_free_in x M' = true -> In x (filter (fun x' : name => name_member x' xs') xs)).
Proof.
  destruct SUPPORTED as [M' EQUAL SCOPE].
  obtain [T] with NORMAL by typNf_Typing.
  obtain EQUAL' with TYPED VIEW T by _closed_instantiated_flexible_spine.
  obtain (_ & [T']) with EQUAL' by equality_typing.
  exists (NbE _ T'). splits; [apply NbE_typNf | apply NbE_sound | ].
  intros x FREE. rewrite filter_In. split.
  - obtain FREE' with T' FREE by NbE_free. rewrite apps_variables_free in FREE'.
    destruct FREE' as [FREE' | IN]; [ | exact IN].
    rewrite assignment_typed_closed with (sigma := sigma) in FREE' by exact TYPED. discriminate.
  - rewrite name_member_spec. apply SCOPE. eapply normal_equality_free; [ | | exact FREE].
    + right. apply NbE_typNf.
    + eapply equality_transitive.
      * apply equality_symmetric. apply NbE_sound.
      * eapply equality_transitive; [ | exact EQUAL]. apply equality_symmetric. exact EQUAL'.
Qed.

Variant pruning_solution (sigma : assignment) (Xs : list meta) : pruning -> Prop :=
  | pruning_solution_done
    : pruning_solution sigma Xs pruning_done
  | pruning_solution_restrict (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (M : term)
    (DISTINCT : NoDup xs)
    (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
    (SUBSET : incl xs' xs)
    (SUPPORT : In X Xs)
    (NORMAL : typNf Gamma M (type_result (meta_signature X)))
    (EQUAL : Gamma ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs) = M ⦂ type_result (meta_signature X))
    (SCOPE : forall x : name, is_free_in x M = true -> In x xs')
    : pruning_solution sigma Xs (pruning_restrict Gamma X xs xs').

Corollary pruning_solution_mono (sigma : assignment) (Xs : list meta) (Xs' : list meta) (result : pruning)
  (SUBSET : incl Xs Xs')
  (SOLUTION : pruning_solution sigma Xs result)
  : pruning_solution sigma Xs' result.
Proof.
  destruct SOLUTION; [econs | ]. econs 2; try eassumption. now apply SUBSET.
Qed.

Lemma prune_scan_flexible_semantics (sigma : assignment) (Gamma : context) (M : term) (A : term_type) (X : meta) (xs : list name) (xs' : list name)
  (TYPED : assignment_typed sigma)
  (NORMAL : typNf Gamma M A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (SUPPORTED : supported_instance sigma Gamma M A xs')
  : pruning_solution sigma (metas M) (prune_scan M Gamma xs').
Proof.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  pose proof (spine_reconstruct M) as RECONSTRUCT. rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
  assert (SUPPORT : In X (metas M)).
  { rewrite <- RECONSTRUCT. apply metas_apps_head. simpl. now left. }
  obtain [T] with NORMAL by typNf_Typing.
  obtain TYPE with VIEW T by flexible_view_type.
  obtain RESULT with VIEW T by flexible_view_result_type.
  pose proof (supported_flexible_normal sigma Gamma M A X xs xs' TYPED NORMAL VIEW SUPPORTED) as (M' & NF & EQUAL & SCOPE).
  rewrite RESULT in TYPE, NF, EQUAL.
  assert (SCAN : prune_scan M Gamma xs' = match flexible_view Gamma M with Some (X', ys) => if Nat.eqb (length (filter (fun x : name => name_member x xs') ys)) (length ys) then pruning_done else pruning_restrict Gamma X' ys (filter (fun x : name => name_member x xs') ys) | None => pruning_failure invalid_problem end).
  { destruct M as [x | M M'' | x A' M | c]; simpl in SPINE; try discriminate.
    - simpl. destruct (spine M) as [M''' Ms'] eqn: SPINE'. simpl in SPINE.
      injection SPINE as EQ EQ'. rewrite EQ. reflexivity.
    - injection SPINE as EQ EQ'. subst c. reflexivity.
  }
  rewrite SCAN, VIEW. destruct (Nat.eqb _ _); [econs | ].
  eapply pruning_solution_restrict with (M := M'); try eassumption.
  intros x IN. rewrite filter_In in IN. tauto.
Qed.

Corollary normal_shape_kind (Gamma : context) (M : term) (A : term_type) (xs : list name) (v : pattern_view)
  (NORMAL : typNf Gamma M A)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M v)
  : match v with rigid_view => typNe Gamma M A | _ => typNf Gamma M A end.
Proof.
  destruct v; simpl; try exact NORMAL. inv NORMAL; [assumption | inv SHAPE].
Qed.

Lemma prune_scan_flexible_shape_semantics (sigma : assignment) (Gamma : context) (M : term) (A : term_type) (xs : list name) (xs' : list name)
  (TYPED : assignment_typed sigma)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M (flexible_pattern_view xs))
  (NORMAL : typNf Gamma M A)
  (SUPPORTED : supported_instance sigma Gamma M A xs')
  : pruning_solution sigma (metas M) (prune_scan M Gamma xs').
Proof.
  obtain (X & VIEW) with SHAPE NORMAL by flexible_pattern_complete.
  eapply prune_scan_flexible_semantics; eassumption.
Qed.

Lemma prune_scan_App_rigid_unfold (Gamma : context) (M : term) (M' : term) (xs : list name)
  (RIGID : rigid_atom (fst (spine M)))
  : prune_scan (App_trm M M') Gamma xs = match prune_scan M Gamma xs with pruning_done => prune_scan M' Gamma xs | result => result end.
Proof.
  simpl. destruct (spine M) as [M'' Ms] eqn: SPINE. simpl in RIGID.
  destruct RIGID; reflexivity.
Qed.

Lemma prune_scan_shape_semantics (sigma : assignment) (Gamma : context) (xs : list name) (M : term) (v : pattern_view)
  (TYPED : assignment_typed sigma)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M v)
  : xs = context_names Gamma -> forall A : term_type, forall xs' : list name, (match v with rigid_view => typNe Gamma M A | _ => typNf Gamma M A end) -> supported_instance sigma Gamma M A xs' -> pruning_solution sigma (metas M) (prune_scan M Gamma xs').
Proof.
  induction SHAPE; intros NAMES A' xs'' NORMAL SUPPORTED.
  - simpl. destruct (name_member x xs'') eqn: IN; [econs | ].
    destruct SUPPORTED as [M EQUAL SCOPE].
    assert (FREE : is_free_in x M = true).
    { eapply normal_equality_free; [exact (or_introl NORMAL) | exact EQUAL | apply is_free_in_Var_refl]. }
    obtain IN' with FREE by SCOPE. rewrite <- name_member_spec in IN'. congruence.
  - destruct c as [c | X]; [econs | discriminate].
  - eapply prune_scan_flexible_shape_semantics; [exact TYPED | | exact NORMAL | exact SUPPORTED].
    rewrite <- NAMES. now econs 3.
  - assert (ALL : typNe Gamma (App_trm M M') A' \/ typNf Gamma (App_trm M M') A') by now left.
    obtain (A'' & u_typNe & v_typNf) with ALL by normal_App_inv.
    assert (RIGID : rigid_atom (fst (spine M))).
    { exact (pattern_shape_rigid_atom Gamma xs M rigid_view SHAPE1). }
    obtain (SUPPORTED' & SUPPORTED'') with TYPED u_typNe v_typNf RIGID SUPPORTED by supported_instance_App.
    obtain SOLUTION with NAMES u_typNe SUPPORTED' by IHSHAPE1.
    rewrite prune_scan_App_rigid_unfold by exact RIGID.
    destruct (prune_scan M Gamma xs'') eqn: SCAN.
    + eapply pruning_solution_mono with (Xs := metas M').
      * intros X IN. simpl. apply in_or_app. now right.
      * eapply IHSHAPE2; [exact NAMES | | exact SUPPORTED''].
        eapply normal_shape_kind; [exact v_typNf | exact SHAPE2].
    + eapply pruning_solution_mono with (Xs := metas M); [ | exact SOLUTION].
      intros X' IN. simpl. apply in_or_app. now left.
    + inv SOLUTION.
  - eapply prune_scan_flexible_shape_semantics; [exact TYPED | | exact NORMAL | exact SUPPORTED].
    rewrite <- NAMES. econs 5; eassumption.
  - inv NORMAL; [inv u_typNe | ]. simpl.
    eapply IHSHAPE.
    + reflexivity.
    + eapply normal_shape_kind; [exact v_typNf | exact SHAPE].
    + eapply supported_instance_Lam; [exact TYPED | exact v_typNf | exact SUPPORTED].
Qed.

Lemma prune_scan_semantics (sigma : assignment) (Gamma : context) (M : term) (A : term_type) (xs : list name)
  (TYPED : assignment_typed sigma)
  (NORMAL : typNf Gamma M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M)
  (SUPPORTED : supported_instance sigma Gamma M A xs)
  : pruning_solution sigma (metas M) (prune_scan M Gamma xs).
Proof.
  destruct PATTERN as [v SHAPE]. eapply prune_scan_shape_semantics; [exact TYPED | exact SHAPE | reflexivity | | exact SUPPORTED].
  eapply normal_shape_kind; [exact NORMAL | exact SHAPE].
Qed.

Lemma flexible_equation_supported (sigma : assignment) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (EQUAL : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A)
  : supported_instance sigma Gamma M' A xs.
Proof.
  eapply supported_instance_intro with (M' := apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs)).
  - eapply equality_transitive.
    + apply equality_symmetric. exact EQUAL.
    + eapply _closed_instantiated_flexible_spine; [exact TYPED | exact VIEW | exact TYPING].
  - intros x FREE. rewrite apps_variables_free in FREE. destruct FREE as [FREE | IN]; [ | exact IN].
    rewrite assignment_typed_closed with (sigma := sigma) in FREE by exact TYPED. discriminate.
Qed.

Lemma pruning_equation_semantics (sigma : assignment) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (NORMAL : typNf Gamma M' A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M')
  (EQUAL : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A)
  : pruning_solution sigma (metas M') (prune_scan M' Gamma xs).
Proof.
  eapply prune_scan_semantics; [exact TYPED | exact NORMAL | exact PATTERN | ].
  eapply flexible_equation_supported; eassumption.
Qed.

Lemma pruning_equation_no_failure (sigma : assignment) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name) (reason : kernel_failure)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (NORMAL : typNf Gamma M' A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M')
  (FAILED : prune_scan M' Gamma xs = pruning_failure reason)
  : ~ (Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A).
Proof.
  intros EQUAL. obtain SOLUTION with TYPED TYPING VIEW NORMAL PATTERN EQUAL by pruning_equation_semantics.
  rewrite FAILED in SOLUTION. inv SOLUTION.
Qed.

Corollary pruning_restriction_typed (sigma : assignment) (Xs : list meta) (Gamma : context) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (M : term)
  (SOLUTION : pruning_solution sigma Xs (pruning_restrict Gamma X xs xs'))
  (TYPE' : abstract_type Gamma xs' (type_result (meta_signature X)) = Some (meta_signature X'))
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) = Some M)
  : inhabited (Typing [] M (meta_signature X)).
Proof.
  inv SOLUTION. econs. exact (restriction_image_typed Gamma X X' xs xs' M TYPE TYPE' SUBSET ABSTRACT).
Qed.

Corollary pruning_restriction_factors (sigma : assignment) (Xs : list meta) (Xs' : list meta) (Gamma : context) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (M : term)
  (TYPED : assignment_typed sigma)
  (SOLUTION : pruning_solution sigma Xs (pruning_restrict Gamma X xs xs'))
  (TYPE' : abstract_type Gamma xs' (type_result (meta_signature X)) = Some (meta_signature X'))
  (FRESH : ~ In X' Xs')
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) = Some M)
  : factors_through Xs' sigma (single_assignment X (_binding_image X M)).
Proof.
  inv SOLUTION. exact (restriction_factors Xs' sigma Gamma X X' xs xs' M M0 TYPED TYPE TYPE' SUBSET DISTINCT FRESH ABSTRACT EQUAL SCOPE).
Qed.

End PRUNING_DEPENDENCY.

Section OCCURS_FAILURE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma flexible_occurs_no_solution (sigma : assignment) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name)
  (TYPED : assignment_typed sigma)
  (T : Typing Gamma M A)
  (NORMAL : typNf Gamma M' A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M')
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (NOT_FLEXIBLE : flexible_view Gamma M' = None)
  (NOT_LAMBDA : forall x : name, forall A' : term_type, forall M'' : term, M' ≠ Lam_trm x A' M'')
  (OCCURS : In X (metas M'))
  : ~ (Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A).
Proof.
  intros EQUAL.
  obtain T' with TYPED T by _instantiate_closed_typing.
  set (N := NbE (_instantiate_closed sigma M) T').
  assert (NF : typNf Gamma N A) by now apply NbE_typNf.
  assert (EQUAL' : Gamma ⊢ _instantiate_closed sigma M = N ⦂ A) by now apply NbE_sound.
  assert (COUNT : forall Gamma' : context, forall M'' : term, forall A' : term_type, forall N' : term, forall xs' : list name, typNf Gamma' M'' A' -> flexible_view Gamma' M'' = Some (X, xs') -> typNf Gamma' N' A' -> Gamma' ⊢ _instantiate_closed sigma M'' = N' ⦂ A' -> term_nodes N' = term_nodes N).
  { intros Gamma' M'' A' N' xs' NORMAL' VIEW' NF' EQUAL''.
    obtain [T''] with NORMAL' by typNf_Typing.
    eapply flexible_normal_nodes; [exact TYPED | exact VIEW' | exact VIEW | exact T'' | exact T | exact NF' | exact NF | exact EQUAL'' | exact EQUAL'].
  }
  assert (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M' rigid_view).
  { destruct PATTERN as [v SHAPE]. destruct v as [ | xs' | ]; [exact SHAPE | | ].
    - obtain (X' & VIEW') with SHAPE NORMAL by flexible_pattern_complete. congruence.
    - inv SHAPE. exfalso. eapply NOT_LAMBDA. reflexivity.
  }
  destruct NORMAL as [M' A NORMAL BASIC | x M' A A' NORMAL].
  - obtain [N' NORMAL' EQUAL'' BOUND] with TYPED COUNT NORMAL SHAPE by _instantiate_closed_occurs_neutral.
    assert (NF' : typNf Gamma N' A) by now econs 1.
    assert (ALPHA : alpha_equiv N N').
    { rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A); [ | exact NF | exact NF'].
      eapply equality_transitive.
      - apply equality_symmetric. exact EQUAL'.
      - eapply equality_transitive; [exact EQUAL | exact EQUAL''].
    }
    obtain EQ with ALPHA by term_nodes_alpha.
    obtain LT with OCCURS by BOUND. lia.
  - exfalso. eapply NOT_LAMBDA. reflexivity.
Qed.

End OCCURS_FAILURE.

Section FLEXIBLE_INVARIANTS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma remove_meta_nodup (X : meta) (Xs : list meta)
  (DISTINCT : NoDup Xs)
  : NoDup (remove meta_hasEqDec X Xs).
Proof.
  induction DISTINCT; simpl; [econs | ]. destruct (meta_hasEqDec X x) as [EQ | NE]; [exact IHDISTINCT | ].
  econs; [ | exact IHDISTINCT]. intros IN. obtain (IN' & NE') with IN by in_remove. contradiction.
Qed.

Lemma bind_meta_well_formed (Es : problem) (s : kernel_state) (s' : kernel_state) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : incl Es' s.(pending_equations))
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  (SUPPORT : incl (metas M') s.(active_metas))
  (NOT_IN : ~ In X (metas M'))
  (STEP : bind_meta s Gamma X xs M' Es' = kernel_next s')
  : state_well_formed Es s'.
Proof.
  unfold bind_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (abstract_names Gamma xs M') as [M'' | ] eqn: ABSTRACT; [ | discriminate].
  obtain T_BINDING with T T' VIEW ABSTRACT SCOPE by flexible_binding_typed.
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M''))) by now apply _binding_image_single_typed.
  pose proof WELL_FORMED as [_ _ DISTINCT FRESH _ _].
  eapply apply_assignment_well_formed with (TYPED := TYPED); [exact WELL_FORMED | exact PENDING | | | | exact STEP].
  - now apply remove_meta_nodup.
  - intros X' IN. apply FRESH. obtain (IN' & NE) with IN by in_remove. exact IN'.
  - intros X' IN X'' IN'. unfold single_assignment, assignment_update in IN'.
    destruct (meta_hasEqDec X' X) as [EQ | NE].
    + subst X'. rewrite _binding_image_metas in IN'.
      rewrite abstract_names_metas with (Gamma := Gamma) (xs := xs) (M := M') in IN' by exact ABSTRACT.
      apply in_in_remove; [ | now apply SUPPORT]. intros EQ. subst X''. contradiction.
    + rewrite metas_identity_assignment in IN'. destruct IN' as [EQ | IN']; [subst X'' | contradiction]. now apply in_in_remove.
Qed.

Lemma restrict_meta_well_formed (Es : problem) (s : kernel_state) (s' : kernel_state) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : incl Es' s.(pending_equations))
  (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
  (SUBSET : incl xs' xs)
  (DISTINCT : NoDup xs')
  (STEP : restrict_meta s Gamma X xs xs' Es' = kernel_next s')
  : state_well_formed Es s'.
Proof.
  unfold restrict_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (_restriction_meta s.(next_meta) Gamma xs' (type_result (meta_signature X))) as [X''' | ] eqn: CREATED; [ | discriminate].
  destruct (abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X''')) (map (@Var_trm extended_language) xs'))) as [M | ] eqn: ABSTRACT; [ | discriminate].
  obtain TYPE' with CREATED by _restriction_meta_type.
  obtain (INDEX & RESULT & NAMES) with CREATED by _restriction_meta_fields. unfold meta_index in INDEX.
  assert (T : Typing [] M (meta_signature X)).
  { eapply restriction_image_typed with (X' := X'''); [exact TYPE | exact TYPE' | exact SUBSET | exact ABSTRACT]. }
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M))) by now apply _binding_image_single_typed.
  pose proof WELL_FORMED as [_ _ DISTINCT' FRESH _ _].
  assert (FRESH_META : ~ In X''' s.(active_metas)).
  { intros IN. obtain LT with IN by FRESH. lia. }
  eapply apply_assignment_well_formed with (TYPED := TYPED); [exact WELL_FORMED | exact PENDING | | | | exact STEP].
  - econs; [ | now apply remove_meta_nodup]. intros IN. obtain (IN' & NE) with IN by in_remove. contradiction.
  - intros X' IN. destruct IN as [EQ | IN].
    + subst X'. lia.
    + obtain (IN' & NE) with IN by in_remove. obtain LT with IN' by FRESH. lia.
  - intros X' IN X'' IN'. unfold single_assignment, assignment_update in IN'.
    destruct (meta_hasEqDec X' X) as [EQ | NE].
    + rewrite _binding_image_metas in IN'.
      rewrite restriction_image_metas with (Gamma := Gamma) (X := X''') (xs := xs) (xs' := xs') in IN' by exact ABSTRACT.
      simpl in IN'. destruct IN' as [EQ' | IN']; [now left | contradiction].
    + rewrite metas_identity_assignment in IN'. destruct IN' as [EQ | IN']; [subst X'' | contradiction]. right. now apply in_in_remove.
Qed.

Variant prune_restriction_info (M : term) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) : Prop :=
  | prune_restriction_info_intro
    (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
    (DISTINCT : NoDup xs')
    (SUBSET : incl xs' xs)
    (OCCURS : In X (metas M)).

Lemma flexible_restriction_info (Gamma : context) (M : term) (A : term_type) (X : meta) (xs : list name) (xs' : list name)
  (T : Typing Gamma M A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  : prune_restriction_info M Gamma X xs (filter (fun x : name => name_member x xs') xs).
Proof.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  obtain TYPE with VIEW T by flexible_view_type.
  obtain RESULT with VIEW T by flexible_view_result_type. rewrite RESULT in TYPE.
  econs; [exact TYPE | now apply NoDup_filter | | ].
  - intros x IN. rewrite filter_In in IN. exact (proj1 IN).
  - eapply flexible_view_meta. exact VIEW.
Qed.

Lemma prune_scan_restrict_info (Gamma : context) (M : term) (A : term_type)
  (TYPING : Typing Gamma M A)
  : forall xs : list name, forall Gamma' : context, forall X : meta, forall xs' : list name, forall xs'' : list name, prune_scan M Gamma xs = pruning_restrict Gamma' X xs' xs'' -> prune_restriction_info M Gamma' X xs' xs''.
Proof.
  induction TYPING; intros xs Gamma' X xs' xs'' SCAN.
  - simpl in SCAN. destruct (name_member x xs); discriminate.
  - assert (RIGID : (match prune_scan e1 Gamma xs with | pruning_done => prune_scan e2 Gamma xs | result => result end) = pruning_restrict Gamma' X xs' xs'' -> prune_restriction_info (App_trm e1 e2) Gamma' X xs' xs'').
    { intros SCAN'. destruct (prune_scan e1 Gamma xs) as [ | Gamma'' X' ys ys' | reason] eqn: SCAN1; [ | | discriminate].
      - obtain [TYPE DISTINCT SUBSET OCCURS] with SCAN' by IHTYPING2. econs; try assumption. simpl. apply in_or_app. now right.
      - inv SCAN'. obtain [TYPE DISTINCT SUBSET OCCURS] with SCAN1 by IHTYPING1. econs; try assumption. simpl. apply in_or_app. now left.
    }
    destruct (spine e1) as [M Ms] eqn: SPINE. unfold prune_scan at 1 in SCAN. simpl in SCAN. rewrite SPINE in SCAN.
    change ((match M with | Con_trm (flexible _) => match flexible_view Gamma (App_trm e1 e2) with | Some (X', ys) => if Nat.eqb (length (filter (fun x : name => name_member x xs) ys)) (length ys) then pruning_done else pruning_restrict Gamma X' ys (filter (fun x : name => name_member x xs) ys) | None => pruning_failure invalid_problem end | _ => match prune_scan e1 Gamma xs with | pruning_done => prune_scan e2 Gamma xs | result => result end end) = pruning_restrict Gamma' X xs' xs'') in SCAN.
    destruct M as [x | M M' | x A M | [c | X']]; try now apply RIGID.
    destruct (flexible_view Gamma (App_trm e1 e2)) as [[X'' ys] | ] eqn: VIEW; [ | discriminate].
    destruct (Nat.eqb (length (filter (fun x : name => name_member x xs) ys)) (length ys)); [discriminate | ]. inv SCAN.
    eapply flexible_restriction_info; [ | exact VIEW]. econs 2; [exact TYPING1 | exact TYPING2].
  - change (prune_scan e1 ((y, ty1) :: Gamma) (y :: xs) = pruning_restrict Gamma' X xs' xs'') in SCAN.
    obtain [TYPE DISTINCT SUBSET OCCURS] with SCAN by IHTYPING. econs; assumption.
  - destruct c as [c | X']; [discriminate | ].
    change ((match flexible_view Gamma (@Con_trm extended_language (flexible X')) with | Some (X'', ys) => if Nat.eqb (length (filter (fun x : name => name_member x xs) ys)) (length ys) then pruning_done else pruning_restrict Gamma X'' ys (filter (fun x : name => name_member x xs) ys) | None => pruning_failure invalid_problem end) = pruning_restrict Gamma' X xs' xs'') in SCAN.
    destruct (flexible_view Gamma (@Con_trm extended_language (flexible X'))) as [[X'' ys] | ] eqn: VIEW; [ | discriminate].
    destruct (Nat.eqb (length (filter (fun x : name => name_member x xs) ys)) (length ys)); [discriminate | ]. inv SCAN.
    eapply flexible_restriction_info; [ | exact VIEW]. exact (@Con_typ extended_language _ (flexible X')).
Qed.

Lemma solve_flexible_well_formed (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (M : term) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs) /\ M = E.(equation_rhs)) \/ (flexible_view E.(equation_context) E.(equation_lhs) = None /\ flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs) /\ M = E.(equation_lhs)))
  (STEP : solve_flexible s E Es' X xs M = kernel_next s')
  : state_well_formed Es s'.
Proof.
  pose proof WELL_FORMED as [_ NORMAL _ _ SUPPORT _].
  unfold kernel_constraints in NORMAL, SUPPORT. rewrite Forall_app in NORMAL. destruct NORMAL as (NORMAL & POSTPONED). rewrite PENDING in NORMAL.
  obtain [NORMAL_LHS NORMAL_RHS] with NORMAL by Forall_inv.
  assert (SOURCE : exists M' : term, flexible_view E.(equation_context) M' = Some (X, xs) /\ inhabited (Typing E.(equation_context) M' E.(equation_type))).
  { destruct ORIENT as [(VIEW & EQ) | (NONE & VIEW & EQ)].
    - exists E.(equation_lhs). split; [exact VIEW | ]. econs. exact E.(equation_lhs_typing).
    - exists E.(equation_rhs). split; [exact VIEW | ]. econs. exact E.(equation_rhs_typing).
  }
  destruct SOURCE as (M' & VIEW & [T_SOURCE]).
  assert (T_TARGET : inhabited (Typing E.(equation_context) M E.(equation_type))).
  { destruct ORIENT as [(VIEW' & EQ) | (NONE & VIEW' & EQ)]; rewrite EQ; econs.
    - exact E.(equation_rhs_typing).
    - exact E.(equation_lhs_typing).
  }
  destruct T_TARGET as [T_TARGET].
  assert (NORMAL_TARGET : typNf E.(equation_context) M E.(equation_type)).
  { destruct ORIENT as [(VIEW' & EQ) | (NONE & VIEW' & EQ)]; now rewrite EQ. }
  assert (SUPPORT_TARGET : incl (metas M) s.(active_metas)).
  { intros X' IN. apply SUPPORT. rewrite PENDING. unfold problem_metas. simpl. apply in_or_app. left. apply in_or_app.
    destruct ORIENT as [(VIEW' & EQ) | (NONE & VIEW' & EQ)]; rewrite EQ in IN; [now right | now left].
  }
  assert (TAIL : incl Es' s.(pending_equations)).
  { intros E' IN. rewrite PENDING. now right. }
  assert (ALL : incl (E :: Es') s.(pending_equations)).
  { rewrite PENDING. intros E' IN. exact IN. }
  assert (LOCAL : ~ In X (metas M) -> (match prune_scan M E.(equation_context) xs with | pruning_done => bind_meta s E.(equation_context) X xs M Es' | pruning_restrict Gamma X' xs' xs'' => restrict_meta s Gamma X' xs' xs'' (E :: Es') | pruning_failure reason => kernel_failed reason end) = kernel_next s' -> state_well_formed Es s').
  { intros NOT_IN NEXT. destruct (prune_scan M E.(equation_context) xs) as [ | Gamma X' xs' xs'' | reason] eqn: SCAN; [ | | discriminate].
    - eapply bind_meta_well_formed; [exact WELL_FORMED | exact TAIL | exact T_SOURCE | exact T_TARGET | exact VIEW | | exact SUPPORT_TARGET | exact NOT_IN | exact NEXT].
      intros x FREE. eapply @prune_scan_done_scope with (L := L) (A := E.(equation_type)); [ | exact SCAN | exact FREE]. right. exact NORMAL_TARGET.
    - pose proof (prune_scan_restrict_info E.(equation_context) M E.(equation_type) T_TARGET xs Gamma X' xs' xs'' SCAN) as [TYPE DISTINCT SUBSET OCCURS].
      eapply restrict_meta_well_formed; [exact WELL_FORMED | exact ALL | exact TYPE | exact SUBSET | exact DISTINCT | exact NEXT].
  }
  unfold solve_flexible in STEP. destruct (flexible_view E.(equation_context) M) as [[X' xs'] | ] eqn: VIEW'.
  - destruct (meta_hasEqDec X X') as [EQ | NE].
    + subst X'. destruct (list_eq_dec name_hasEqDec xs xs') as [EQ | NE].
      * inv STEP. eapply discard_equation_well_formed; [exact WELL_FORMED | exact PENDING].
      * pose proof (flexible_view_type E.(equation_context) M' X xs E.(equation_type) VIEW T_SOURCE) as TYPE.
        pose proof (flexible_view_result_type E.(equation_context) M' X xs E.(equation_type) VIEW T_SOURCE) as RESULT. rewrite RESULT in TYPE.
        obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
        eapply restrict_meta_well_formed; [exact WELL_FORMED | exact TAIL | exact TYPE | apply common_positions_left | | exact STEP].
        now apply common_positions_nodup.
    + apply LOCAL; [ | exact STEP].
      pose proof (normal_flexible_view_metas E.(equation_context) M E.(equation_type) X' xs' NORMAL_TARGET VIEW') as METAS.
      rewrite METAS. simpl. intros [EQ | FALSE]; [congruence | exact FALSE].
  - destruct (meta_member X (metas M)) eqn: OCCURS; [discriminate | ].
    apply LOCAL; [ | exact STEP]. intros IN. rewrite <- meta_member_spec in IN. congruence.
Qed.

End FLEXIBLE_INVARIANTS.

Section GROUND_PATTERN.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).

Lemma ground_neutral_pattern (Gamma : ctx extended_language) (M : trm extended_language) (A : typ L)
  (NORMAL : typNe Gamma M A)
  : forall xs : list name, metas M = [] -> pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M rigid_view
with ground_normal_pattern (Gamma : ctx extended_language) (M : trm extended_language) (A : typ L)
  (NORMAL : typNf Gamma M A)
  : forall xs : list name, metas M = [] -> pattern (L := extended_language) is_flexible_symbol Gamma xs M.
Proof.
  - destruct NORMAL as [x A LOOKUP | M M' A A' NORMAL NORMAL' | [c | X] A EQ]; intros xs EMPTY; simpl in EMPTY.
    + econs.
    + obtain (EMPTY' & EMPTY'') with EMPTY by app_eq_nil.
      pose proof (ground_normal_pattern Gamma M' A NORMAL' xs EMPTY'') as [v SHAPE].
      eapply pattern_shape_RigidApp; [ | exact SHAPE]. exact (ground_neutral_pattern Gamma M (A -> A')%typ NORMAL xs EMPTY').
    + now econs 2.
    + discriminate.
  - destruct NORMAL as [M A NORMAL BASIC | x M A A' NORMAL]; intros xs EMPTY.
    + econs. exact (ground_neutral_pattern Gamma M A NORMAL xs EMPTY).
    + pose proof (ground_normal_pattern ((x, A) :: Gamma) M A' NORMAL (x :: xs) EMPTY) as [v SHAPE].
      econs. eapply pattern_shape_Lam. exact SHAPE.
Qed.

Lemma NbE_ground (Gamma : ctx extended_language) (M : trm extended_language) (A : typ L)
  (T : Typing Gamma M A)
  (GROUND : metas M = [])
  : metas (NbE M T) = [].
Proof.
  pose proof (NbE_metas Gamma M A T) as SUPPORT. rewrite GROUND in SUPPORT.
  destruct (metas (NbE M T)) as [ | X Xs]; [reflexivity | ].
  exfalso. exact (SUPPORT X (or_introl eq_refl)).
Qed.

Lemma semantic_normalise_ground (Gamma : ctx extended_language) (M : trm extended_language) (A : typ L)
  (T : Typing Gamma M A)
  (GROUND : metas M = [])
  : metas (semantic_normalise Gamma M A T) = [].
Proof.
  rewrite metas_alpha with (M' := NbE M T) by apply semantic_normalise_alpha.
  now apply NbE_ground.
Qed.

End GROUND_PATTERN.

Section FLEXIBLE_STATE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation type_arity := (type_arity (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma restrict_pruning_correct (Es : problem) (s : kernel_state) (s' : kernel_state) (E : eqn) (Es' : problem) (M : term) (M' : term) (X : meta) (xs : list name) (Gamma : context) (X' : meta) (xs' : list name) (xs'' : list name)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (E.(equation_lhs) = M /\ E.(equation_rhs) = M') \/ (E.(equation_lhs) = M' /\ E.(equation_rhs) = M))
  (TYPING : Typing E.(equation_context) M E.(equation_type))
  (VIEW : flexible_view E.(equation_context) M = Some (X, xs))
  (NORMAL : typNf E.(equation_context) M' E.(equation_type))
  (PATTERN : pattern (L := extended_language) is_flexible_symbol E.(equation_context) (context_names E.(equation_context)) M')
  (SCAN : prune_scan M' E.(equation_context) xs = pruning_restrict Gamma X' xs' xs'')
  (TYPE : abstract_type Gamma xs' (type_result (meta_signature X')) = Some (meta_signature X'))
  (SUBSET : incl xs'' xs')
  (STEP : restrict_meta s Gamma X' xs' xs'' (E :: Es') = kernel_next s')
  : state_correct Es s'.
Proof.
  unfold restrict_meta in STEP. destruct (meta_member X' s.(active_metas)); [ | discriminate].
  destruct (_restriction_meta s.(next_meta) Gamma xs'' (type_result (meta_signature X'))) as [X'' | ] eqn: CREATED; [ | discriminate].
  destruct (abstract_names Gamma xs' (apps (@Con_trm extended_language (@flexible L X'')) (map (@Var_trm extended_language) xs''))) as [M'' | ] eqn: ABSTRACT; [ | discriminate].
  obtain TYPE' with CREATED by _restriction_meta_type.
  obtain (INDEX & RESULT & NAMES) with CREATED by _restriction_meta_fields. unfold meta_index in INDEX.
  assert (TYPED : assignment_typed (single_assignment X' (_binding_image X' M''))).
  { apply _binding_image_single_typed. eapply @restriction_image_typed with (L := L) (X' := X''); [exact TYPE | exact TYPE' | exact SUBSET | exact ABSTRACT]. }
  rewrite <- PENDING in STEP. eapply apply_assignment_keep_equations_correct with (TYPED := TYPED); [exact CORRECT | exact WELL_FORMED | | exact STEP].
  intros rho TYPED_RHO SOLVES. rewrite PENDING in SOLVES.
  assert (EQUAL : E.(equation_context) ⊢ _instantiate_closed rho M = _instantiate_closed rho M' ⦂ E.(equation_type)).
  { pose proof (SOLVES E (or_introl eq_refl)) as EQUAL.
    destruct ORIENT as [(LHS & RHS) | (LHS & RHS)]; rewrite LHS, RHS in EQUAL; [exact EQUAL | now apply equality_symmetric].
  }
  pose proof (pruning_equation_semantics rho E.(equation_context) M M' E.(equation_type) X xs TYPED_RHO TYPING VIEW NORMAL PATTERN EQUAL) as SOLUTION.
  rewrite SCAN in SOLUTION.
  eapply pruning_restriction_factors with (X' := X''); [exact TYPED_RHO | exact SOLUTION | exact TYPE' | | exact ABSTRACT].
  intros IN. destruct WELL_FORMED as [_ _ _ FRESH _ _]. obtain LT with IN by FRESH. lia.
Qed.

Lemma bind_meta_failure_invalid (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (M : term) (Es : problem) (reason : kernel_failure)
  (STEP : bind_meta s Gamma X xs M Es = kernel_failed reason)
  : reason = invalid_problem.
Proof.
  unfold bind_meta in STEP. destruct (meta_member X s.(active_metas)); [ | now inv STEP].
  destruct (abstract_names Gamma xs M); [ | now inv STEP].
  unfold apply_assignment in STEP. destruct (_instantiate_closed_problem_checked (single_assignment X (_binding_image X t)) (Es ++ s.(postponed_equations))); now inv STEP.
Qed.

Lemma restrict_meta_failure_invalid (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (Es : problem) (reason : kernel_failure)
  (STEP : restrict_meta s Gamma X xs xs' Es = kernel_failed reason)
  : reason = invalid_problem.
Proof.
  unfold restrict_meta in STEP. destruct (meta_member X s.(active_metas)); [ | now inv STEP].
  destruct (_restriction_meta s.(next_meta) Gamma xs' (type_result (meta_signature X))) as [X' | ]; [ | now inv STEP].
  destruct (abstract_names Gamma xs (apps (@Con_trm extended_language (@flexible L X')) (map (@Var_trm extended_language) xs'))) as [M | ]; [ | now inv STEP].
  unfold apply_assignment in STEP. destruct (_instantiate_closed_problem_checked (single_assignment X (_binding_image X M)) (Es ++ s.(postponed_equations))); now inv STEP.
Qed.

Lemma restrict_meta_type_no_invalid (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (Es : problem)
  (ACTIVE : In X s.(active_metas))
  (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
  (SUBSET : incl xs' xs)
  (DISTINCT : NoDup xs')
  : restrict_meta s Gamma X xs xs' Es ≠ kernel_failed invalid_problem.
Proof.
  obtain (A & TYPE') with TYPE SUBSET by abstract_type_subset.
  pose proof (_restriction_meta_complete_type s.(next_meta) Gamma xs' (type_result (meta_signature X)) A TYPE' DISTINCT) as (X' & CREATED & SIGNATURE).
  rewrite <- SIGNATURE in TYPE'.
  pose proof (@abstract_names_exists L Gamma xs (apps (@Con_trm extended_language (@flexible L X')) (map (@Var_trm extended_language) xs')) (type_result (meta_signature X)) (meta_signature X) TYPE) as (M & ABSTRACT).
  assert (MEMBER : meta_member X s.(active_metas) = true) by now rewrite meta_member_spec.
  unfold restrict_meta. rewrite MEMBER, CREATED, ABSTRACT. apply apply_assignment_no_invalid.
  apply _binding_image_single_typed. eapply @restriction_image_typed with (L := L) (X' := X'); [exact TYPE | exact TYPE' | exact SUBSET | exact ABSTRACT].
Qed.

Lemma prune_then_bind_no_failure (sigma : assignment) (s : kernel_state) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name) (Es : problem) (Es' : problem) (reason : kernel_failure)
  (TYPED : assignment_typed sigma)
  (ACTIVE : In X s.(active_metas))
  (SUPPORT : incl (metas M') s.(active_metas))
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (NORMAL : typNf Gamma M' A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M')
  (EQUAL : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A)
  : match prune_scan M' Gamma xs with pruning_done => bind_meta s Gamma X xs M' Es | pruning_restrict Gamma' X' xs' xs'' => restrict_meta s Gamma' X' xs' xs'' Es' | pruning_failure reason' => kernel_failed reason' end ≠ kernel_failed reason.
Proof.
  obtain SOLUTION with TYPED TYPING VIEW NORMAL PATTERN EQUAL by pruning_equation_semantics.
  destruct (prune_scan M' Gamma xs) as [ | Gamma' X' xs' xs'' | reason'] eqn: SCAN; intros STEP.
  - obtain EQ with STEP by bind_meta_failure_invalid. subst reason.
    eapply bind_meta_no_invalid; [exact ACTIVE | exact TYPING | exact TYPING' | exact VIEW | | exact STEP].
    eapply prune_scan_done_scope; [exact (or_intror NORMAL) | exact SCAN].
  - obtain EQ with STEP by restrict_meta_failure_invalid. subst reason.
    obtain [TYPE_INFO DISTINCT_INFO SUBSET_INFO OCCURS_INFO] with TYPING' SCAN by prune_scan_restrict_info.
    inv SOLUTION. eapply restrict_meta_type_no_invalid; [exact (SUPPORT X' SUPPORT0) | exact TYPE | exact SUBSET | exact DISTINCT_INFO | exact STEP].
  - inv SOLUTION.
Qed.

Variant flexible_orientation_info (E : eqn) (X : meta) (xs : list name) (M : term) : Prop :=
  | flexible_orientation_info_intro (M' : term)
    (TYPING : Typing E.(equation_context) M' E.(equation_type))
    (TYPING' : Typing E.(equation_context) M E.(equation_type))
    (VIEW : flexible_view E.(equation_context) M' = Some (X, xs))
    (ORIENT : (E.(equation_lhs) = M' /\ E.(equation_rhs) = M) \/ (E.(equation_lhs) = M /\ E.(equation_rhs) = M')).

Lemma flexible_orientation_info_from (E : eqn) (X : meta) (xs : list name) (M : term)
  (ORIENT : (flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs) /\ M = E.(equation_rhs)) \/ (flexible_view E.(equation_context) E.(equation_lhs) = None /\ flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs) /\ M = E.(equation_lhs)))
  : flexible_orientation_info E X xs M.
Proof.
  destruct ORIENT as [(VIEW & EQ) | (NONE & VIEW & EQ)]; subst M.
  - eapply flexible_orientation_info_intro with (M' := E.(equation_lhs)); [exact E.(equation_lhs_typing) | exact E.(equation_rhs_typing) | exact VIEW | now left].
  - eapply flexible_orientation_info_intro with (M' := E.(equation_rhs)); [exact E.(equation_rhs_typing) | exact E.(equation_lhs_typing) | exact VIEW | now right].
Qed.

Variant oriented_pending_info (s : kernel_state) (E : eqn) (M : term) (M' : term) : Prop :=
  | oriented_pending_info_intro
    (NORMAL : typNf E.(equation_context) M' E.(equation_type))
    (PATTERN : pattern (L := extended_language) is_flexible_symbol E.(equation_context) (context_names E.(equation_context)) M')
    (SUPPORT : incl (metas M') s.(active_metas))
    (SUPPORT' : incl (metas M) s.(active_metas)).

Lemma oriented_pending_info_from (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (M : term) (M' : term)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN_E : equation_pattern E)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (E.(equation_lhs) = M /\ E.(equation_rhs) = M') \/ (E.(equation_lhs) = M' /\ E.(equation_rhs) = M))
  : oriented_pending_info s E M M'.
Proof.
  destruct WELL_FORMED as [_ NORMAL _ _ SUPPORT _].
  unfold kernel_constraints in NORMAL, SUPPORT. rewrite Forall_app in NORMAL. destruct NORMAL as (NORMAL & POSTPONED). rewrite PENDING in NORMAL, SUPPORT.
  obtain [NF NF'] with NORMAL by Forall_inv. destruct PATTERN_E as [PAT PAT'].
  assert (SUPPORT_E : incl (metas E.(equation_lhs) ++ metas E.(equation_rhs)) s.(active_metas)).
  { intros X IN. apply SUPPORT. unfold problem_metas. simpl. apply in_or_app. now left. }
  destruct ORIENT as [(LHS & RHS) | (LHS & RHS)]; rewrite LHS, RHS in *; econs; try eassumption.
  - intros X IN. apply SUPPORT_E. apply in_or_app. now right.
  - intros X IN. apply SUPPORT_E. apply in_or_app. now left.
  - intros X IN. apply SUPPORT_E. apply in_or_app. now left.
  - intros X IN. apply SUPPORT_E. apply in_or_app. now right.
Qed.

Lemma flexible_rhs_not_lambda (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  : forall x : name, forall A' : term_type, forall M'' : term, M' ≠ Lam_trm x A' M''.
Proof.
  obtain RESULT with VIEW TYPING by flexible_view_result_type.
  intros x A' M'' EQ. subst M'. obtain (A'' & T & TYPE) with TYPING' by Typing_encode. unfold B.Prop_to_Set in TYPE.
  rewrite TYPE in RESULT. apply f_equal with (f := type_arity) in RESULT.
  rewrite type_result_arity in RESULT. discriminate.
Qed.

Lemma solve_flexible_failure (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (M : term) (reason : kernel_failure)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN_E : equation_pattern E)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs) /\ M = E.(equation_rhs)) \/ (flexible_view E.(equation_context) E.(equation_lhs) = None /\ flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs) /\ M = E.(equation_lhs)))
  (STEP : solve_flexible s E Es' X xs M = kernel_failed reason)
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  obtain [M' TYPING TYPING' VIEW ORIENT'] with ORIENT by flexible_orientation_info_from.
  obtain [NORMAL PATTERN SUPPORT SUPPORT'] with WELL_FORMED PATTERN_E PENDING ORIENT' by oriented_pending_info_from.
  assert (ACTIVE : In X s.(active_metas)).
  { apply SUPPORT'. eapply flexible_view_meta. exact VIEW. }
  eapply state_correct_failure; [exact CORRECT | ]. intros rho TYPED SOLVES. unfold kernel_constraints in SOLVES. rewrite PENDING in SOLVES.
  assert (EQUAL : E.(equation_context) ⊢ _instantiate_closed rho M' = _instantiate_closed rho M ⦂ E.(equation_type)).
  { pose proof (SOLVES E (or_introl eq_refl)) as EQUAL.
    destruct ORIENT' as [(LHS & RHS) | (LHS & RHS)]; rewrite LHS, RHS in EQUAL; [exact EQUAL | now apply equality_symmetric].
  }
  unfold solve_flexible in STEP. destruct (flexible_view E.(equation_context) M) as [[X' xs'] | ] eqn: VIEW'.
  - destruct (meta_hasEqDec X X') as [EQ | NE].
    + subst X'. destruct (list_eq_dec name_hasEqDec xs xs') as [EQ | NE]; [discriminate | ].
      pose proof (restrict_meta_failure_invalid s E.(equation_context) X xs (common_positions xs xs') Es' reason STEP) as EQ. subst reason.
      eapply restrict_meta_no_invalid; [exact ACTIVE | exact TYPING | exact VIEW | apply common_positions_left | | exact STEP].
      obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound. now apply common_positions_nodup.
    + eapply prune_then_bind_no_failure; [exact TYPED | exact ACTIVE | exact SUPPORT | exact TYPING | exact TYPING' | exact VIEW | exact NORMAL | exact PATTERN | exact EQUAL | exact STEP].
  - destruct (meta_member X (metas M)) eqn: OCCURS.
    + eapply flexible_occurs_no_solution; [exact TYPED | exact TYPING | exact NORMAL | exact PATTERN | exact VIEW | exact VIEW' | | now rewrite <- meta_member_spec | exact EQUAL].
      eapply flexible_rhs_not_lambda; [exact TYPING | exact TYPING' | exact VIEW].
    + eapply prune_then_bind_no_failure; [exact TYPED | exact ACTIVE | exact SUPPORT | exact TYPING | exact TYPING' | exact VIEW | exact NORMAL | exact PATTERN | exact EQUAL | exact STEP].
Qed.

Lemma prune_then_bind_correct (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (M : term) (M' : term) (s' : kernel_state)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (E.(equation_lhs) = M /\ E.(equation_rhs) = M') \/ (E.(equation_lhs) = M' /\ E.(equation_rhs) = M))
  (TYPING : Typing E.(equation_context) M E.(equation_type))
  (TYPING' : Typing E.(equation_context) M' E.(equation_type))
  (VIEW : flexible_view E.(equation_context) M = Some (X, xs))
  (NORMAL : typNf E.(equation_context) M' E.(equation_type))
  (PATTERN : pattern (L := extended_language) is_flexible_symbol E.(equation_context) (context_names E.(equation_context)) M')
  (NOT_IN : ~ In X (metas M'))
  (STEP : match prune_scan M' E.(equation_context) xs with pruning_done => bind_meta s E.(equation_context) X xs M' Es' | pruning_restrict Gamma' X' xs' xs'' => restrict_meta s Gamma' X' xs' xs'' (E :: Es') | pruning_failure reason => kernel_failed reason end = kernel_next s')
  : state_correct Es s'.
Proof.
  destruct (prune_scan M' E.(equation_context) xs) as [ | Gamma' X' xs' xs'' | reason] eqn: SCAN; [ | | discriminate].
  - eapply bind_meta_correct; [exact CORRECT | exact WELL_FORMED | exact PENDING | exact ORIENT | exact VIEW | | exact NOT_IN | exact STEP].
    eapply prune_scan_done_scope; [exact (or_intror NORMAL) | exact SCAN].
  - pose proof (prune_scan_restrict_info E.(equation_context) M' E.(equation_type) TYPING' xs Gamma' X' xs' xs'' SCAN) as [TYPE DISTINCT SUBSET OCCURS].
    eapply restrict_pruning_correct; [exact CORRECT | exact WELL_FORMED | exact PENDING | exact ORIENT | exact TYPING | exact VIEW | exact NORMAL | exact PATTERN | exact SCAN | exact TYPE | exact SUBSET | exact STEP].
Qed.

Lemma solve_flexible_correct (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (M : term) (s' : kernel_state)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN_E : equation_pattern E)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs) /\ M = E.(equation_rhs)) \/ (flexible_view E.(equation_context) E.(equation_lhs) = None /\ flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs) /\ M = E.(equation_lhs)))
  (STEP : solve_flexible s E Es' X xs M = kernel_next s')
  : state_correct Es s'.
Proof.
  obtain [M' TYPING TYPING' VIEW ORIENT'] with ORIENT by flexible_orientation_info_from.
  obtain [NORMAL PATTERN SUPPORT SUPPORT'] with WELL_FORMED PATTERN_E PENDING ORIENT' by oriented_pending_info_from.
  unfold solve_flexible in STEP. destruct (flexible_view E.(equation_context) M) as [[X' xs'] | ] eqn: VIEW'.
  - destruct (meta_hasEqDec X X') as [EQ | NE].
    + subst X'. destruct ORIENT as [(VIEW_L & EQ) | (NONE & VIEW_R & EQ)]; subst M; [ | congruence].
      destruct (list_eq_dec name_hasEqDec xs xs') as [EQ | NE].
      * subst xs'. inv STEP. eapply discard_equal_correct; [exact CORRECT | exact PENDING | ].
        eapply flexible_equation_equal; [exact VIEW_L | exact VIEW'].
      * eapply restrict_same_head_correct; [exact CORRECT | exact WELL_FORMED | exact PENDING | exact VIEW_L | exact VIEW' | exact STEP].
    + eapply prune_then_bind_correct; [exact CORRECT | exact WELL_FORMED | exact PENDING | exact ORIENT' | exact TYPING | exact TYPING' | exact VIEW | exact NORMAL | exact PATTERN | | exact STEP].
      rewrite normal_flexible_view_metas with (Gamma := E.(equation_context)) (A := E.(equation_type)) (X := X') (xs := xs') by assumption.
      simpl. intros [EQ | FALSE]; [congruence | exact FALSE].
  - destruct (meta_member X (metas M)) eqn: OCCURS; [discriminate | ].
    eapply prune_then_bind_correct; [exact CORRECT | exact WELL_FORMED | exact PENDING | exact ORIENT' | exact TYPING | exact TYPING' | exact VIEW | exact NORMAL | exact PATTERN | | exact STEP].
    intros IN. rewrite <- meta_member_spec in IN. congruence.
Qed.

End FLEXIBLE_STATE.

Section KERNEL_TERMINALS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Corollary apply_assignment_not_solved (s : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es : problem) (sigma' : assignment)
  : apply_assignment s sigma Xs n Es ≠ kernel_solved sigma'.
Proof.
  unfold apply_assignment. destruct (_instantiate_closed_problem_checked sigma (Es ++ s.(postponed_equations))); discriminate.
Qed.

Lemma bind_meta_not_solved (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (M : term) (Es : problem) (sigma : assignment)
  : bind_meta s Gamma X xs M Es ≠ kernel_solved sigma.
Proof.
  unfold bind_meta. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (abstract_names Gamma xs M); [apply apply_assignment_not_solved | discriminate].
Qed.

Lemma restrict_meta_not_solved (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (Es : problem) (sigma : assignment)
  : restrict_meta s Gamma X xs xs' Es ≠ kernel_solved sigma.
Proof.
  unfold restrict_meta. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (_restriction_meta s.(next_meta) Gamma xs' (type_result (meta_signature X))) as [X' | ]; [ | discriminate].
  destruct (abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs'))); [apply apply_assignment_not_solved | discriminate].
Qed.

Lemma solve_flexible_not_solved (s : kernel_state) (E : eqn) (Es : problem) (X : meta) (xs : list name) (M : term) (sigma : assignment)
  : solve_flexible s E Es X xs M ≠ kernel_solved sigma.
Proof.
  unfold solve_flexible. destruct (flexible_view E.(equation_context) M) as [[X' xs'] | ].
  - destruct (meta_hasEqDec X X').
    + destruct (list_eq_dec name_hasEqDec xs xs'); [discriminate | apply restrict_meta_not_solved].
    + destruct (prune_scan M E.(equation_context) xs); [apply bind_meta_not_solved | apply restrict_meta_not_solved | discriminate].
  - destruct (meta_member X (metas M)); [discriminate | ].
    destruct (prune_scan M E.(equation_context) xs); [apply bind_meta_not_solved | apply restrict_meta_not_solved | discriminate].
Qed.

Lemma solve_rigid_not_solved (s : kernel_state) (E : eqn) (Es : problem) (sigma : assignment)
  : solve_rigid s E Es ≠ kernel_solved sigma.
Proof.
  unfold solve_rigid. destruct (spine E.(equation_lhs)) as [M Ms]. destruct (spine E.(equation_rhs)) as [M' Ms'].
  destruct (rigid_head_equal M M'); [ | discriminate]. destruct (pair_equations E.(equation_context) Ms Ms'); discriminate.
Qed.

Lemma solve_heads_not_solved (s : kernel_state) (E : eqn) (Es : problem) (sigma : assignment)
  : solve_heads s E Es ≠ kernel_solved sigma.
Proof.
  unfold solve_heads. destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ]; [apply solve_flexible_not_solved | ].
  destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ]; [apply solve_flexible_not_solved | apply solve_rigid_not_solved].
Qed.

Lemma kernel_step_solved_fields (s : kernel_state) (sigma : assignment)
  (STEP : kernel_step s = kernel_solved sigma)
  : kernel_constraints s = [] /\ sigma = s.(accumulated_assignment).
Proof.
  unfold kernel_step in STEP. destruct s.(pending_equations) as [ | E Es] eqn: PENDING.
  - destruct s.(postponed_equations) as [ | E' Es'] eqn: POSTPONED; [ | discriminate].
    injection STEP as <-. split; [ | reflexivity]. unfold kernel_constraints. now rewrite PENDING, POSTPONED.
  - destruct (equation_equalb E); [discriminate | ].
    destruct (equation_readyb E); [ | discriminate].
    destruct E.(equation_lhs) as [x | M M' | x A M | c]; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c']; try discriminate; try (exfalso; eapply solve_heads_not_solved; exact STEP).
    destruct (typ_hasEqDec A A'); [ | discriminate].
    destruct (checked_equation _ _ _); discriminate.
Qed.

Lemma kernel_step_solved_correct (Es : problem) (s : kernel_state) (sigma : assignment)
  (CORRECT : state_correct Es s)
  (STEP : kernel_step s = kernel_solved sigma)
  : most_general Es sigma.
Proof.
  obtain (EMPTY & EQ) with STEP by kernel_step_solved_fields. subst sigma.
  eapply state_correct_empty; [exact CORRECT | exact EMPTY].
Qed.

End KERNEL_TERMINALS.

End HOPUInvariants.
