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
Require Import PnV.System.HOPUInvariants.

(** Results about the HOPU solver: most general unifiers, soundness, completeness
    and failure on pattern problems, the executable normalisation, anchored matching,
    the direct instantiation of problems, and the incremental sessions. *)

Module HOPUSolver.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUInvariants.

Section SOLVER_CORRECTNESS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma solve_heads_correct (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (READY : equation_readyb E = true)
  (PENDING : s.(pending_equations) = E :: Es')
  (STEP : solve_heads s E Es' = kernel_next s')
  : state_correct Es s'.
Proof.
  unfold solve_heads in STEP. destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - assert (LOCAL_PATTERN : equation_pattern E).
    { eapply equation_readyb_flexible; [exact READY | exact (or_introl VIEW)]. }
    eapply solve_flexible_correct; [exact CORRECT | exact WELL_FORMED | exact LOCAL_PATTERN | exact PENDING | | exact STEP]. left. now split.
  - destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ] eqn: VIEW'.
    + assert (LOCAL_PATTERN : equation_pattern E).
      { eapply equation_readyb_flexible; [exact READY | exact (or_intror VIEW')]. }
      eapply solve_flexible_correct; [exact CORRECT | exact WELL_FORMED | exact LOCAL_PATTERN | exact PENDING | | exact STEP]. right. now splits.
    + eapply solve_rigid_correct; [exact CORRECT | exact WELL_FORMED | exact PENDING | exact STEP].
Qed.

Lemma solve_heads_well_formed (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (STEP : solve_heads s E Es' = kernel_next s')
  : state_well_formed Es s'.
Proof.
  unfold solve_heads in STEP. destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - eapply solve_flexible_well_formed; [exact WELL_FORMED | exact PENDING | | exact STEP]. left. now split.
  - destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ] eqn: VIEW'.
    + eapply solve_flexible_well_formed; [exact WELL_FORMED | exact PENDING | | exact STEP]. right. now splits.
    + eapply solve_rigid_well_formed; [exact WELL_FORMED | exact PENDING | exact STEP].
Qed.

Lemma solve_heads_failure (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (reason : kernel_failure)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (READY : equation_readyb E = true)
  (PENDING : s.(pending_equations) = E :: Es')
  (NONLAM : forall x : name, forall A : term_type, forall M : term, E.(equation_lhs) ≠ Lam_trm x A M)
  (NONLAM' : forall x : name, forall A : term_type, forall M : term, E.(equation_rhs) ≠ Lam_trm x A M)
  (STEP : solve_heads s E Es' = kernel_failed reason)
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  unfold solve_heads in STEP. destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - assert (LOCAL_PATTERN : equation_pattern E).
    { eapply equation_readyb_flexible; [exact READY | exact (or_introl VIEW)]. }
    eapply solve_flexible_failure; [exact CORRECT | exact WELL_FORMED | exact LOCAL_PATTERN | exact PENDING | | exact STEP]. left. now split.
  - destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ] eqn: VIEW'.
    + assert (LOCAL_PATTERN : equation_pattern E).
      { eapply equation_readyb_flexible; [exact READY | exact (or_intror VIEW')]. }
      eapply solve_flexible_failure; [exact CORRECT | exact WELL_FORMED | exact LOCAL_PATTERN | exact PENDING | | exact STEP]. right. now splits.
    + assert (REASON : reason = rigid_clash).
      { pose proof STEP as STEP'. unfold solve_rigid in STEP. destruct (spine E.(equation_lhs)) as [M Ms]. destruct (spine E.(equation_rhs)) as [M' Ms'].
        destruct (rigid_head_equal M M'); [ | now injection STEP].
        destruct (pair_equations E.(equation_context) Ms Ms') eqn: PAIRS; [discriminate | ].
        injection STEP as <-. exfalso. exact (solve_rigid_no_invalid s E Es' STEP').
      }
      subst reason. eapply solve_rigid_clash_correct; [exact CORRECT | exact WELL_FORMED | exact READY | exact PENDING | exact NONLAM | exact NONLAM' | exact VIEW | exact VIEW' | exact STEP].
Qed.

Lemma kernel_step_correct (Es : problem) (s : kernel_state) (s' : kernel_state)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (STEP : kernel_step s = kernel_next s')
  : state_correct Es s'.
Proof.
  pose proof STEP as ORIGINAL. unfold kernel_step in STEP.
  destruct s.(pending_equations) as [ | E Es'] eqn: PENDING.
  - destruct (L.null s.(postponed_equations)); discriminate.
  - destruct (equation_equalb E) eqn: EQUAL.
    + injection STEP as <-. eapply discard_equal_correct; eassumption.
    + destruct (equation_readyb E) eqn: READY.
      * destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS; try discriminate; try (eapply solve_heads_correct; [exact CORRECT | exact WELL_FORMED | exact READY | exact PENDING | exact STEP]).
        obtain EQ with LHS RHS by equation_lambda_domains. subst A'.
        eapply kernel_lambda_correct; [exact CORRECT | exact PENDING | exact LHS | exact RHS | exact ORIGINAL].
      * injection STEP as <-. eapply postpone_equation_correct; [exact CORRECT | exact PENDING].
Qed.

Lemma kernel_step_well_formed (Es : problem) (s : kernel_state) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (STEP : kernel_step s = kernel_next s')
  : state_well_formed Es s'.
Proof.
  pose proof STEP as ORIGINAL. unfold kernel_step in STEP.
  destruct s.(pending_equations) as [ | E Es'] eqn: PENDING.
  - destruct (L.null s.(postponed_equations)); discriminate.
  - destruct (equation_equalb E) eqn: EQUAL.
    + injection STEP as <-. eapply discard_equation_well_formed; eassumption.
    + destruct (equation_readyb E) eqn: READY.
      * destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS; try discriminate; try (eapply solve_heads_well_formed; [exact WELL_FORMED | exact PENDING | exact STEP]).
        eapply kernel_lambda_well_formed; [exact WELL_FORMED | exact PENDING | exact LHS | exact RHS | exact ORIGINAL].
      * injection STEP as <-. eapply postpone_equation_well_formed; [exact WELL_FORMED | exact PENDING].
Qed.

Lemma kernel_step_failure (Es : problem) (s : kernel_state) (reason : kernel_failure)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (REASON : reason ≠ invalid_problem)
  (STEP : kernel_step s = kernel_failed reason)
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  pose proof STEP as ORIGINAL. unfold kernel_step in STEP.
  destruct s.(pending_equations) as [ | E Es'] eqn: PENDING.
  - destruct (L.null s.(postponed_equations)); [discriminate | ]. injection STEP as <-. contradiction.
  - destruct (equation_equalb E) eqn: EQUAL; [discriminate | ].
    destruct (equation_readyb E) eqn: READY; [ | discriminate].
    assert (NORMAL : equation_normal E).
    { destruct WELL_FORMED as [_ NORMAL _ _ _ _]. unfold kernel_constraints in NORMAL.
      rewrite Forall_app in NORMAL. destruct NORMAL as (NORMAL & POSTPONED). rewrite PENDING in NORMAL. now inv NORMAL.
    }
    destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS.
    all: try (eapply solve_heads_failure; [exact CORRECT | exact WELL_FORMED | exact READY | exact PENDING | | | exact STEP]; intros; congruence).
    all: try (exfalso; obtain (x'' & M''''' & EQ) with NORMAL LHS by equation_lambda_shape; rewrite RHS in EQ; discriminate).
    all: try (exfalso; obtain (x'' & M''''' & EQ) with NORMAL RHS by equation_lambda_shape_right; rewrite LHS in EQ; discriminate).
    obtain EQ with LHS RHS by equation_lambda_domains. subst A'.
    destruct (typ_hasEqDec A A) as [EQ | NE]; [ | contradiction].
    destruct (checked_equation _ _ _) as [E' | ]; [discriminate | ].
    injection STEP as <-. contradiction.
Qed.

Lemma run_kernel_most_general (Es : problem) (s : kernel_state) (sigma : assignment)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (RUN : run_kernel s = answer_solved sigma)
  : most_general Es sigma.
Proof.
  revert sigma CORRECT WELL_FORMED RUN. induction s using (well_founded_induction kernel_relation_well_founded).
  intros sigma CORRECT WELL_FORMED RUN. rewrite run_kernel_unfold in RUN.
  destruct (kernel_step s) as [s' | sigma' | reason] eqn: STEP.
  - eapply H; [exact STEP | | | exact RUN].
    + eapply kernel_step_correct; eassumption.
    + eapply kernel_step_well_formed; eassumption.
  - injection RUN as <-. eapply kernel_step_solved_correct; eassumption.
  - discriminate.
Qed.

Lemma run_kernel_failure (Es : problem) (s : kernel_state) (reason : kernel_failure)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (REASON : reason ≠ invalid_problem)
  (RUN : run_kernel s = answer_failed reason)
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  revert reason CORRECT WELL_FORMED REASON RUN. induction s using (well_founded_induction kernel_relation_well_founded).
  intros reason CORRECT WELL_FORMED REASON RUN. rewrite run_kernel_unfold in RUN.
  destruct (kernel_step s) as [s' | sigma' | reason'] eqn: STEP.
  - eapply H; [exact STEP | | | exact REASON | exact RUN].
    + eapply kernel_step_correct; eassumption.
    + eapply kernel_step_well_formed; eassumption.
  - discriminate.
  - injection RUN as <-. eapply kernel_step_failure; eassumption.
Qed.

Lemma initial_state_patternb (Es : problem)
  : forallb equation_patternb (initial_state Es).(pending_equations) = true <-> Forall equation_pattern (initial_state Es).(pending_equations).
Proof.
  rewrite forallb_forall, Forall_forall. split; intros PATTERN E IN.
  - rewrite <- equation_patternb_spec. now apply PATTERN.
  - rewrite equation_patternb_spec. now apply PATTERN.
Qed.

Lemma solve_most_general (Es : problem) (sigma : assignment)
  (RUN : solve Es = answer_solved sigma)
  : most_general Es sigma.
Proof.
  unfold solve in RUN.
  eapply run_kernel_most_general; [apply initial_state_correct | apply initial_state_well_formed | exact RUN].
Qed.

Corollary solve_sound (Es : problem) (sigma : assignment)
  (RUN : solve Es = answer_solved sigma)
  : solves sigma Es.
Proof.
  obtain [TYPED SOLVES GENERAL] with RUN by solve_most_general. exact SOLVES.
Qed.

End SOLVER_CORRECTNESS.

Section FLEXIBLE_VALIDITY.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma prune_scan_flexible_no_invalid (Gamma : context) (M : term) (X : meta) (xs : list name) (xs' : list name)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  : prune_scan M Gamma xs' ≠ pruning_failure invalid_problem.
Proof.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  assert (SCAN : prune_scan M Gamma xs' = match flexible_view Gamma M with Some (X', ys) => if Nat.eqb (length (filter (fun x : name => name_member x xs') ys)) (length ys) then pruning_done else pruning_restrict Gamma X' ys (filter (fun x : name => name_member x xs') ys) | None => pruning_failure invalid_problem end).
  { destruct M as [x | M M' | x A M | c]; simpl in SPINE; try discriminate.
    - simpl. destruct (spine M) as [M'' Ms'] eqn: SPINE'. simpl in SPINE.
      injection SPINE as EQ EQ'. rewrite EQ. reflexivity.
    - injection SPINE as EQ EQ'. subst c. reflexivity.
  }
  rewrite SCAN, VIEW. destruct (Nat.eqb _ _); discriminate.
Qed.

Lemma prune_scan_shape_no_invalid (Gamma : context) (xs : list name) (M : term) (v : pattern_view)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma xs M v)
  : xs = context_names Gamma -> forall A : term_type, forall xs' : list name, (match v with rigid_view => typNe Gamma M A | _ => typNf Gamma M A end) -> prune_scan M Gamma xs' ≠ pruning_failure invalid_problem.
Proof.
  induction SHAPE; intros NAMES A' xs'' NORMAL.
  - simpl. destruct (name_member x xs''); discriminate.
  - destruct c as [c | X]; [discriminate | discriminate].
  - assert (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) (Con_trm c) (flexible_pattern_view [])).
    { rewrite <- NAMES. now econs 3. }
    obtain (X & VIEW) with SHAPE NORMAL by flexible_pattern_complete.
    eapply prune_scan_flexible_no_invalid. exact VIEW.
  - assert (ALL : typNe Gamma (App_trm M M') A' \/ typNf Gamma (App_trm M M') A') by now left.
    obtain (A'' & u_typNe & v_typNf) with ALL by normal_App_inv.
    assert (RIGID : rigid_atom (fst (spine M))).
    { exact (pattern_shape_rigid_atom Gamma xs M rigid_view SHAPE1). }
    rewrite prune_scan_App_rigid_unfold by exact RIGID.
    destruct (prune_scan M Gamma xs'') as [ | Gamma' X xs''' xs'''' | reason] eqn: SCAN.
    + eapply IHSHAPE2; [exact NAMES | ]. eapply normal_shape_kind; [exact v_typNf | exact SHAPE2].
    + discriminate.
    + intros EQ. injection EQ as EQ_REASON. subst reason. exact (IHSHAPE1 NAMES (A'' -> A')%typ xs'' u_typNe SCAN).
  - assert (SHAPE' : pattern_shape (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) (App_trm M M') (flexible_pattern_view (xs' ++ [x]))).
    { rewrite <- NAMES. econs 5; eassumption. }
    obtain (X & VIEW) with SHAPE' NORMAL by flexible_pattern_complete.
    eapply prune_scan_flexible_no_invalid. exact VIEW.
  - inv NORMAL; [inv u_typNe | ]. simpl. eapply IHSHAPE; [reflexivity | ].
    eapply normal_shape_kind; [exact v_typNf | exact SHAPE].
Qed.

Lemma prune_scan_no_invalid (Gamma : context) (M : term) (A : term_type) (xs : list name)
  (NORMAL : typNf Gamma M A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M)
  : prune_scan M Gamma xs ≠ pruning_failure invalid_problem.
Proof.
  destruct PATTERN as [v SHAPE]. eapply prune_scan_shape_no_invalid; [exact SHAPE | reflexivity | ].
  eapply normal_shape_kind; [exact NORMAL | exact SHAPE].
Qed.

Lemma prune_then_bind_no_invalid (s : kernel_state) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name) (Es : problem) (Es' : problem)
  (ACTIVE : In X s.(active_metas))
  (SUPPORT : incl (metas M') s.(active_metas))
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (NORMAL : typNf Gamma M' A)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M')
  : match prune_scan M' Gamma xs with pruning_done => bind_meta s Gamma X xs M' Es | pruning_restrict Gamma' X' xs' xs'' => restrict_meta s Gamma' X' xs' xs'' Es' | pruning_failure reason => kernel_failed reason end ≠ kernel_failed invalid_problem.
Proof.
  destruct (prune_scan M' Gamma xs) as [ | Gamma' X' xs' xs'' | reason] eqn: SCAN.
  - eapply bind_meta_no_invalid; [exact ACTIVE | exact TYPING | exact TYPING' | exact VIEW | ].
    eapply prune_scan_done_scope; [exact (or_intror NORMAL) | exact SCAN].
  - obtain [TYPE DISTINCT SUBSET OCCURS] with TYPING' SCAN by prune_scan_restrict_info.
    eapply restrict_meta_type_no_invalid; [exact (SUPPORT X' OCCURS) | exact TYPE | exact SUBSET | exact DISTINCT].
  - intros EQ. inv EQ. exact (prune_scan_no_invalid Gamma M' A xs NORMAL PATTERN SCAN).
Qed.

Lemma solve_flexible_no_invalid (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (M : term)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN_E : equation_pattern E)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs) /\ M = E.(equation_rhs)) \/ (flexible_view E.(equation_context) E.(equation_lhs) = None /\ flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs) /\ M = E.(equation_lhs)))
  : solve_flexible s E Es' X xs M ≠ kernel_failed invalid_problem.
Proof.
  obtain [M' TYPING TYPING' VIEW ORIENT'] with ORIENT by flexible_orientation_info_from.
  obtain [NORMAL PATTERN SUPPORT SUPPORT'] with WELL_FORMED PATTERN_E PENDING ORIENT' by oriented_pending_info_from.
  assert (ACTIVE : In X s.(active_metas)).
  { apply SUPPORT'. eapply flexible_view_meta. exact VIEW. }
  unfold solve_flexible. destruct (flexible_view E.(equation_context) M) as [[X' xs'] | ] eqn: VIEW'.
  - destruct (meta_hasEqDec X X') as [EQ | NE].
    + subst X'. destruct (list_eq_dec name_hasEqDec xs xs') as [EQ | NE]; [discriminate | ].
      eapply restrict_meta_no_invalid; [exact ACTIVE | exact TYPING | exact VIEW | apply common_positions_left | ].
      obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound. now apply common_positions_nodup.
    + eapply prune_then_bind_no_invalid; [exact ACTIVE | exact SUPPORT | exact TYPING | exact TYPING' | exact VIEW | exact NORMAL | exact PATTERN].
  - destruct (meta_member X (metas M)); [discriminate | ].
    eapply prune_then_bind_no_invalid; [exact ACTIVE | exact SUPPORT | exact TYPING | exact TYPING' | exact VIEW | exact NORMAL | exact PATTERN].
Qed.

End FLEXIBLE_VALIDITY.

Section PATTERN_STATE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma equation_pattern_ready (E : eqn)
  (PATTERN : equation_pattern E)
  : equation_readyb E = true.
Proof.
  assert (CHECK : equation_patternb E = true) by now rewrite equation_patternb_spec.
  unfold equation_readyb. destruct E.(equation_lhs); destruct E.(equation_rhs); try reflexivity; now rewrite CHECK.
Qed.

Corollary state_pattern_replace_pending (s : kernel_state) (Es : problem)
  (PATTERN : state_pattern s)
  (PATTERN' : Forall equation_pattern Es)
  : state_pattern (replace_pending s Es).
Proof.
  destruct PATTERN as [PATTERN POSTPONED]. econs; assumption.
Qed.

Lemma discard_equation_pattern (s : kernel_state) (E : eqn) (Es : problem)
  (PATTERN : state_pattern s)
  (PENDING : s.(pending_equations) = E :: Es)
  : state_pattern (replace_pending s Es).
Proof.
  apply state_pattern_replace_pending; [exact PATTERN | ].
  destruct PATTERN as [PATTERN POSTPONED]. rewrite PENDING in PATTERN. now inv PATTERN.
Qed.

Lemma apply_assignment_pattern (s : kernel_state) (s' : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es : problem)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (PATTERN : state_pattern s)
  (PENDING : incl Es s.(pending_equations))
  (STEP : apply_assignment s sigma Xs n Es = kernel_next s')
  : state_pattern s'.
Proof.
  unfold apply_assignment in STEP. rewrite _instantiate_closed_problem_checked_complete with (TYPED := TYPED) in STEP. inv STEP.
  destruct PATTERN as [PATTERN POSTPONED]. econs; simpl; [ | reflexivity].
  rewrite POSTPONED, app_nil_r. apply _instantiate_closed_problem_pattern; [exact IMAGES | ].
  rewrite Forall_forall in PATTERN |- *. intros E IN. apply PATTERN. now apply PENDING.
Qed.

Lemma bind_meta_pattern (s : kernel_state) (s' : kernel_state) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name) (Es : problem)
  (PATTERN : state_pattern s)
  (PENDING : incl Es s.(pending_equations))
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (PATTERN' : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M')
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  (STEP : bind_meta s Gamma X xs M' Es = kernel_next s')
  : state_pattern s'.
Proof.
  unfold bind_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (abstract_names Gamma xs M') as [M'' | ] eqn: ABSTRACT; [ | discriminate].
  obtain T_BINDING with T T' VIEW ABSTRACT SCOPE by flexible_binding_typed.
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M''))) by now apply _binding_image_single_typed.
  eapply apply_assignment_pattern with (TYPED := TYPED); [ | exact PATTERN | exact PENDING | exact STEP].
  eapply single_assignment_abstract_pattern; [exact PATTERN' | exact ABSTRACT | exact T_BINDING].
Qed.

Lemma restrict_meta_pattern (s : kernel_state) (s' : kernel_state) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (Es : problem)
  (PATTERN : state_pattern s)
  (PENDING : incl Es s.(pending_equations))
  (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
  (SUBSET : incl xs' xs)
  (DISTINCT : NoDup xs')
  (STEP : restrict_meta s Gamma X xs xs' Es = kernel_next s')
  : state_pattern s'.
Proof.
  unfold restrict_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (_restriction_meta s.(next_meta) Gamma xs' (type_result (meta_signature X))) as [X' | ] eqn: CREATED; [ | discriminate].
  destruct (abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs'))) as [M | ] eqn: ABSTRACT; [ | discriminate].
  obtain TYPE' with CREATED by _restriction_meta_type.
  assert (T : Typing [] M (meta_signature X)).
  { eapply restriction_image_typed with (X' := X'); [exact TYPE | exact TYPE' | exact SUBSET | exact ABSTRACT]. }
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M))) by now apply _binding_image_single_typed.
  assert (BODY : Typing Gamma (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) (type_result (meta_signature X))).
  { eapply spine_typing_apps.
    - eapply abstract_type_spine_typing. exact TYPE'.
    - exact (@Con_typ extended_language Gamma (flexible X')).
  }
  eapply apply_assignment_pattern with (TYPED := TYPED); [ | exact PATTERN | exact PENDING | exact STEP].
  eapply restriction_assignment_pattern; [exact ABSTRACT | exact BODY | exact T | exact DISTINCT].
Qed.

Lemma solve_flexible_pattern (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (M : term) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs) /\ M = E.(equation_rhs)) \/ (flexible_view E.(equation_context) E.(equation_lhs) = None /\ flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs) /\ M = E.(equation_lhs)))
  (STEP : solve_flexible s E Es' X xs M = kernel_next s')
  : state_pattern s'.
Proof.
  assert (PATTERN_E : equation_pattern E).
  { destruct PATTERN as [PATTERN POSTPONED]. rewrite PENDING in PATTERN. now inv PATTERN. }
  obtain [M' TYPING TYPING' VIEW ORIENT'] with ORIENT by flexible_orientation_info_from.
  obtain [NORMAL PATTERN' SUPPORT SUPPORT'] with WELL_FORMED PATTERN_E PENDING ORIENT' by oriented_pending_info_from.
  assert (TAIL : incl Es' s.(pending_equations)).
  { intros E' IN. rewrite PENDING. now right. }
  assert (ALL : incl (E :: Es') s.(pending_equations)).
  { rewrite PENDING. intros E' IN. exact IN. }
  assert (LOCAL : (match prune_scan M E.(equation_context) xs with pruning_done => bind_meta s E.(equation_context) X xs M Es' | pruning_restrict Gamma X' xs' xs'' => restrict_meta s Gamma X' xs' xs'' (E :: Es') | pruning_failure reason => kernel_failed reason end) = kernel_next s' -> state_pattern s').
  { intros NEXT. destruct (prune_scan M E.(equation_context) xs) as [ | Gamma X' xs' xs'' | reason] eqn: SCAN; [ | | discriminate].
    - eapply bind_meta_pattern; [exact PATTERN | exact TAIL | exact TYPING | exact TYPING' | exact VIEW | exact PATTERN' | | exact NEXT].
      intros x FREE. eapply @prune_scan_done_scope with (L := L) (A := E.(equation_type)); [ | exact SCAN | exact FREE]. right. exact NORMAL.
    - pose proof (prune_scan_restrict_info E.(equation_context) M E.(equation_type) TYPING' xs Gamma X' xs' xs'' SCAN) as [TYPE DISTINCT SUBSET OCCURS].
      eapply restrict_meta_pattern; [exact PATTERN | exact ALL | exact TYPE | exact SUBSET | exact DISTINCT | exact NEXT].
  }
  unfold solve_flexible in STEP. destruct (flexible_view E.(equation_context) M) as [[X' xs'] | ] eqn: VIEW'.
  - destruct (meta_hasEqDec X X') as [EQ | NE].
    + subst X'. destruct (list_eq_dec name_hasEqDec xs xs') as [EQ | NE].
      * inv STEP. eapply discard_equation_pattern; [exact PATTERN | exact PENDING].
      * obtain TYPE with VIEW TYPING by flexible_view_type.
        obtain RESULT with VIEW TYPING by flexible_view_result_type. rewrite RESULT in TYPE.
        obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
        eapply restrict_meta_pattern; [exact PATTERN | exact TAIL | exact TYPE | apply common_positions_left | | exact STEP].
        now apply common_positions_nodup.
    + now apply LOCAL.
  - destruct (meta_member X (metas M)); [discriminate | now apply LOCAL].
Qed.

Lemma solve_rigid_pattern (s : kernel_state) (E : eqn) (Es : problem) (s' : kernel_state)
  (PATTERN : state_pattern s)
  (PENDING : s.(pending_equations) = E :: Es)
  (STEP : solve_rigid s E Es = kernel_next s')
  : state_pattern s'.
Proof.
  pose proof PATTERN as [PATTERN' POSTPONED]. rewrite PENDING in PATTERN'. inv PATTERN'.
  destruct H1 as [PATTERN_LHS PATTERN_RHS].
  unfold solve_rigid in STEP.
  destruct (spine E.(equation_lhs)) as [M Ms] eqn: SPINE.
  destruct (spine E.(equation_rhs)) as [M' Ms'] eqn: SPINE'.
  destruct (rigid_head_equal M M') eqn: EQUAL; [ | discriminate].
  destruct (pair_equations E.(equation_context) Ms Ms') as [Es' | ] eqn: PAIRS; [ | discriminate].
  inv STEP. obtain (EQ & ATOM) with EQUAL by rigid_head_equal_sound. subst M'.
  apply state_pattern_replace_pending; [exact PATTERN | ].
  rewrite Forall_app. split; [ | assumption]. eapply pair_equations_pattern; [ | | exact PAIRS].
  - assert (ATOM' : rigid_atom (fst (spine E.(equation_lhs)))) by now rewrite SPINE.
    pose proof (pattern_rigid_arguments E.(equation_context) (context_names E.(equation_context)) E.(equation_lhs) PATTERN_LHS ATOM') as ALL. now rewrite SPINE in ALL.
  - assert (ATOM' : rigid_atom (fst (spine E.(equation_rhs)))) by now rewrite SPINE'.
    pose proof (pattern_rigid_arguments E.(equation_context) (context_names E.(equation_context)) E.(equation_rhs) PATTERN_RHS ATOM') as ALL. now rewrite SPINE' in ALL.
Qed.

Lemma solve_heads_pattern (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  (PENDING : s.(pending_equations) = E :: Es')
  (STEP : solve_heads s E Es' = kernel_next s')
  : state_pattern s'.
Proof.
  unfold solve_heads in STEP. destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - eapply solve_flexible_pattern; [exact WELL_FORMED | exact PATTERN | exact PENDING | | exact STEP]. left. now split.
  - destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ] eqn: VIEW'.
    + eapply solve_flexible_pattern; [exact WELL_FORMED | exact PATTERN | exact PENDING | | exact STEP]. right. now splits.
    + eapply solve_rigid_pattern; [exact PATTERN | exact PENDING | exact STEP].
Qed.

Lemma kernel_lambda_pattern (s : kernel_state) (E : eqn) (Es : problem) (s' : kernel_state) (x : name) (x' : name) (A : term_type) (A' : term_type) (M : term) (M' : term)
  (PATTERN : state_pattern s)
  (PENDING : s.(pending_equations) = E :: Es)
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A' M')
  (STEP : kernel_step s = kernel_next s')
  : state_pattern s'.
Proof.
  obtain EQ with LHS RHS by equation_lambda_domains. subst A'.
  unfold kernel_step in STEP. rewrite PENDING in STEP. destruct (equation_equalb E) eqn: EQUAL.
  - inv STEP. eapply discard_equation_pattern; [exact PATTERN | exact PENDING].
  - unfold equation_readyb in STEP. rewrite LHS, RHS in STEP. destruct (typ_hasEqDec A A) as [EQ | NE]; [ | contradiction].
    set (x'' := Name.fresh_nm_variant1 (context_names E.(equation_context) ++ FVs M ++ FVs M' ++ [x; x'])) in STEP.
    destruct (checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M')) as [E' | ] eqn: CHECK; [ | discriminate].
    inv STEP. pose proof (lambda_fresh_spec E.(equation_context) x x' A M M') as (FRESH_CONTEXT & FRESH & FRESH').
    fold x'' in FRESH_CONTEXT, FRESH, FRESH'.
    apply state_pattern_replace_pending; [exact PATTERN | ].
    destruct PATTERN as [PATTERN POSTPONED]. rewrite PENDING in PATTERN. inv PATTERN.
    econs; [ | assumption]. eapply lambda_equation_pattern; eassumption.
Qed.

Lemma kernel_step_pattern (Es : problem) (s : kernel_state) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  (STEP : kernel_step s = kernel_next s')
  : state_pattern s'.
Proof.
  pose proof STEP as ORIGINAL. unfold kernel_step in STEP.
  destruct s.(pending_equations) as [ | E Es'] eqn: PENDING.
  - destruct (L.null s.(postponed_equations)); discriminate.
  - destruct (equation_equalb E) eqn: EQUAL.
    + injection STEP as <-. eapply discard_equation_pattern; eassumption.
    + assert (READY : equation_readyb E = true).
      { apply equation_pattern_ready. destruct PATTERN as [PATTERN POSTPONED]. rewrite PENDING in PATTERN. now inv PATTERN. }
      rewrite READY in STEP.
      destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS; try discriminate; try (eapply solve_heads_pattern; [exact WELL_FORMED | exact PATTERN | exact PENDING | exact STEP]).
      eapply kernel_lambda_pattern; [exact PATTERN | exact PENDING | exact LHS | exact RHS | exact ORIGINAL].
Qed.

End PATTERN_STATE.

Section SOLVER_VALIDITY.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma solve_heads_no_invalid (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : equation_pattern E)
  (PENDING : s.(pending_equations) = E :: Es')
  : solve_heads s E Es' ≠ kernel_failed invalid_problem.
Proof.
  unfold solve_heads. destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - eapply solve_flexible_no_invalid; [exact WELL_FORMED | exact PATTERN | exact PENDING | ]. left. now split.
  - destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ] eqn: VIEW'.
    + eapply solve_flexible_no_invalid; [exact WELL_FORMED | exact PATTERN | exact PENDING | ]. right. now splits.
    + apply solve_rigid_no_invalid.
Qed.

Lemma kernel_step_no_invalid (Es : problem) (s : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  : kernel_step s ≠ kernel_failed invalid_problem.
Proof.
  intros STEP. pose proof STEP as ORIGINAL. unfold kernel_step in STEP.
  destruct s.(pending_equations) as [ | E Es'] eqn: PENDING.
  - destruct PATTERN as [PATTERN POSTPONED]. rewrite POSTPONED in STEP. discriminate.
  - assert (PATTERN_E : equation_pattern E).
    { destruct PATTERN as [PATTERN POSTPONED]. rewrite PENDING in PATTERN. now inv PATTERN. }
    assert (READY : equation_readyb E = true) by now apply equation_pattern_ready.
    destruct (equation_equalb E) eqn: EQUAL; [discriminate | ]. rewrite READY in STEP.
    assert (NORMAL : equation_normal E).
    { destruct WELL_FORMED as [_ NORMAL _ _ _ _]. unfold kernel_constraints in NORMAL. rewrite Forall_app in NORMAL. destruct NORMAL as (NORMAL & POSTPONED). rewrite PENDING in NORMAL. now inv NORMAL. }
    destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS.
    all: try (eapply solve_heads_no_invalid; [exact WELL_FORMED | exact PATTERN_E | exact PENDING | exact STEP]).
    all: try (obtain (x'' & M''''' & EQ) with NORMAL LHS by equation_lambda_shape; rewrite RHS in EQ; discriminate).
    all: try (obtain (x'' & M''''' & EQ) with NORMAL RHS by equation_lambda_shape_right; rewrite LHS in EQ; discriminate).
    eapply kernel_lambda_no_invalid; [exact PENDING | exact LHS | exact RHS | exact ORIGINAL].
Qed.

Lemma run_kernel_no_invalid (Es : problem) (s : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  : run_kernel s ≠ answer_failed invalid_problem.
Proof.
  revert WELL_FORMED PATTERN. induction s using (well_founded_induction kernel_relation_well_founded).
  intros WELL_FORMED PATTERN RUN. rewrite run_kernel_unfold in RUN.
  destruct (kernel_step s) as [s' | sigma | reason] eqn: STEP.
  - eapply H; [exact STEP | | | exact RUN].
    + eapply kernel_step_well_formed; eassumption.
    + eapply kernel_step_pattern; eassumption.
  - discriminate.
  - injection RUN as EQ. subst reason. eapply kernel_step_no_invalid; eassumption.
Qed.

Lemma solve_no_invalid (Es : problem)
  (PATTERN : Forall equation_pattern (initial_state Es).(pending_equations))
  : solve Es ≠ answer_failed invalid_problem.
Proof.
  unfold solve. apply run_kernel_no_invalid with (Es := Es); [apply initial_state_well_formed | ].
  econs; [exact PATTERN | reflexivity].
Qed.

Lemma solve_failure (Es : problem) (reason : kernel_failure)
  (PATTERN : Forall equation_pattern (initial_state Es).(pending_equations))
  (RUN : solve Es = answer_failed reason)
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  assert (REASON : reason ≠ invalid_problem).
  { intros EQ. subst reason. eapply solve_no_invalid; [exact PATTERN | exact RUN]. }
  unfold solve in RUN.
  eapply run_kernel_failure; [apply initial_state_correct | apply initial_state_well_formed | exact REASON | exact RUN].
Qed.

Lemma solve_complete (Es : problem) (sigma : assignment)
  (PATTERN : Forall equation_pattern (initial_state Es).(pending_equations))
  (TYPED : assignment_typed sigma)
  (SOLVES : solves sigma Es)
  : exists sigma' : assignment, solve Es = answer_solved sigma' /\ most_general Es sigma'.
Proof.
  destruct (solve Es) as [sigma' | reason] eqn: RUN.
  - exists sigma'. split; [reflexivity | ]. now apply solve_most_general.
  - exfalso. exact (solve_failure Es reason PATTERN RUN sigma TYPED SOLVES).
Qed.

End SOLVER_VALIDITY.

(** Accessible anchors use only lambda bodies and rigid argument paths. *)

Section ANCHORS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).

Definition anchor_spineb (Gamma : ctx extended_language) (X : meta) (Ms : list (trm extended_language)) : bool :=
  match eta_variables Gamma (map fst Gamma) Ms with
  | Some xs => distinct_names xs && Nat.eqb (length xs) (type_arity (meta_signature X))
  | None => false
  end.

Variant anchor_spine (Gamma : ctx extended_language) (X : meta) (Ms : list (trm extended_language)) : Prop :=
  | anchor_spine_intro (xs : list name)
    (VARIABLES : Forall2 (fun M : trm extended_language => fun x : name => In x (map fst Gamma) /\ convertible Gamma M (Var_trm x)) Ms xs)
    (DISTINCT : NoDup xs)
    (ARITY : length xs = type_arity (meta_signature X)).

Lemma anchor_spineb_spec (Gamma : ctx extended_language) (X : meta) (Ms : list (trm extended_language))
  : anchor_spineb Gamma X Ms = true <-> anchor_spine Gamma X Ms.
Proof.
  unfold anchor_spineb.
  destruct (eta_variables Gamma (map fst Gamma) Ms) as [xs | ] eqn: VARIABLES.
  - rewrite andb_true_iff, distinct_names_iff, Nat.eqb_eq. split.
    + intros (DISTINCT & ARITY). eapply anchor_spine_intro with (xs := xs); [ | exact DISTINCT | exact ARITY].
      now rewrite <- eta_variables_spec.
    + intros [xs' VARIABLES' DISTINCT ARITY].
      rewrite <- eta_variables_spec in VARIABLES'.
      rewrite VARIABLES in VARIABLES'. injection VARIABLES' as <-. now split.
  - split; [discriminate | ]. intros [xs VARIABLES' DISTINCT ARITY].
    rewrite <- eta_variables_spec in VARIABLES'. congruence.
Qed.

(** A flexible head ends the search, including when its own spine is not a
    pattern. Only lambda bodies and subterms of rigid applications are visited. *)

Fixpoint accessible_metas (Gamma : ctx extended_language) (M : trm extended_language) : list meta :=
  match M with
  | Lam_trm x A M' => accessible_metas ((x, A) :: Gamma) M'
  | _ =>
    let '(M', Ms) := spine M in
    match M' with
    | Con_trm (flexible X) => if anchor_spineb Gamma X Ms then [X] else []
    | Var_trm _ | Con_trm (external _) =>
      match M with
      | App_trm M' M'' => accessible_metas Gamma M' ++ accessible_metas Gamma M''
      | _ => []
      end
    | _ => []
    end
  end.

Inductive accessible_anchor : ctx extended_language -> meta -> trm extended_language -> Prop :=
  | accessible_anchor_here (Gamma : ctx extended_language) (X : meta) (M : trm extended_language) (Ms : list (trm extended_language))
    (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
    (PATTERN : anchor_spine Gamma X Ms)
    : accessible_anchor Gamma X M
  | accessible_anchor_lam (Gamma : ctx extended_language) (X : meta) (x : name) (A : typ extended_language) (M : trm extended_language)
    (BODY : accessible_anchor ((x, A) :: Gamma) X M)
    : accessible_anchor Gamma X (Lam_trm x A M)
  | accessible_anchor_app_left (Gamma : ctx extended_language) (X : meta) (M : trm extended_language) (M' : trm extended_language)
    (RIGID : rigid_atomb (App_trm M M') = true)
    (FUNCTION : accessible_anchor Gamma X M)
    : accessible_anchor Gamma X (App_trm M M')
  | accessible_anchor_app_right (Gamma : ctx extended_language) (X : meta) (M : trm extended_language) (M' : trm extended_language)
    (RIGID : rigid_atomb (App_trm M M') = true)
    (ARGUMENT : accessible_anchor Gamma X M')
    : accessible_anchor Gamma X (App_trm M M').

Lemma accessible_metas_flexible (Gamma : ctx extended_language) (X : meta) (M : trm extended_language) (Ms : list (trm extended_language))
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  : accessible_metas Gamma M = if anchor_spineb Gamma X Ms then [X] else [].
Proof.
  destruct M as [x | M M' | x A M | [c | X']]; simpl in SPINE; try discriminate.
  - simpl. destruct (spine M) as [M'' Ms'] eqn: SPINE'.
    inv SPINE. reflexivity.
  - inv SPINE. reflexivity.
Qed.

Lemma accessible_metas_rigid_app (Gamma : ctx extended_language) (M : trm extended_language) (M' : trm extended_language)
  (RIGID : rigid_atomb (App_trm M M') = true)
  : accessible_metas Gamma (App_trm M M') = accessible_metas Gamma M ++ accessible_metas Gamma M'.
Proof.
  unfold rigid_atomb in RIGID. simpl in RIGID |- *.
  destruct (spine M) as [M'' Ms]. simpl in RIGID.
  destruct M'' as [x | M'' M''' | x A M'' | [c | X]]; try reflexivity; discriminate.
Qed.

Lemma accessible_metas_sound (Gamma : ctx extended_language) (X : meta) (M : trm extended_language)
  (IN : In X (accessible_metas Gamma M))
  : accessible_anchor Gamma X M.
Proof.
  revert Gamma IN. induction M as [x | M IH M' IH' | x A M IH | [c | X']]; intros Gamma IN; simpl in IN.
  - contradiction.
  - destruct (spine M) as [M'' Ms] eqn: SPINE.
    destruct M'' as [x | M'' M''' | x A M'' | [c | X']].
    + assert (RIGID : rigid_atomb (App_trm M M') = true).
      { unfold rigid_atomb. simpl. now rewrite SPINE. }
      rewrite in_app_iff in IN. destruct IN as [IN | IN].
      * eapply accessible_anchor_app_left; [exact RIGID | now apply IH].
      * eapply accessible_anchor_app_right; [exact RIGID | now apply IH'].
    + contradiction.
    + contradiction.
    + assert (RIGID : rigid_atomb (App_trm M M') = true).
      { unfold rigid_atomb. simpl. now rewrite SPINE. }
      rewrite in_app_iff in IN. destruct IN as [IN | IN].
      * eapply accessible_anchor_app_left; [exact RIGID | now apply IH].
      * eapply accessible_anchor_app_right; [exact RIGID | now apply IH'].
    + destruct (anchor_spineb Gamma X' (Ms ++ [M'])) eqn: PATTERN; [ | contradiction].
      destruct IN as [EQ | IN]; [subst X' | contradiction].
      eapply accessible_anchor_here with (Ms := Ms ++ [M']).
      * simpl. now rewrite SPINE.
      * now rewrite <- anchor_spineb_spec.
  - apply accessible_anchor_lam. now apply IH.
  - contradiction.
  - destruct (anchor_spineb Gamma X' []) eqn: PATTERN; [ | contradiction].
    destruct IN as [EQ | IN]; [subst X' | contradiction].
    eapply accessible_anchor_here with (Ms := []); [reflexivity | ]. now rewrite <- anchor_spineb_spec.
Qed.

Lemma accessible_metas_complete (Gamma : ctx extended_language) (X : meta) (M : trm extended_language)
  (ANCHOR : accessible_anchor Gamma X M)
  : In X (accessible_metas Gamma M).
Proof.
  induction ANCHOR.
  - rewrite accessible_metas_flexible with (X := X) (Ms := Ms) by exact SPINE.
    rewrite <- anchor_spineb_spec in PATTERN. rewrite PATTERN. now left.
  - exact IHANCHOR.
  - rewrite accessible_metas_rigid_app by exact RIGID. apply in_or_app. now left.
  - rewrite accessible_metas_rigid_app by exact RIGID. apply in_or_app. now right.
Qed.

Corollary accessible_metas_spec (Gamma : ctx extended_language) (X : meta) (M : trm extended_language)
  : In X (accessible_metas Gamma M) <-> accessible_anchor Gamma X M.
Proof.
  split; [apply accessible_metas_sound | apply accessible_metas_complete].
Qed.

Lemma spine_head_metas (X : meta) (M : trm extended_language)
  (IN : In X (metas (fst (spine M))))
  : In X (metas M).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X']]; simpl in *; try exact IN.
  apply in_or_app. left. apply IH.
  destruct (spine M) as [M'' Ms]. exact IN.
Qed.

Lemma accessible_anchor_in_metas (Gamma : ctx extended_language) (X : meta) (M : trm extended_language)
  (ANCHOR : accessible_anchor Gamma X M)
  : In X (metas M).
Proof.
  induction ANCHOR.
  - apply spine_head_metas. rewrite SPINE. simpl. now left.
  - exact IHANCHOR.
  - simpl. apply in_or_app. now left.
  - simpl. apply in_or_app. now right.
Qed.

Corollary accessible_metas_in_metas (Gamma : ctx extended_language) (X : meta) (M : trm extended_language)
  (IN : In X (accessible_metas Gamma M))
  : In X (metas M).
Proof.
  apply accessible_anchor_in_metas with (Gamma := Gamma). now rewrite <- accessible_metas_spec.
Qed.

Lemma accessible_anchor_flexible_iff (Gamma : ctx extended_language) (X : meta) (X' : meta) (M : trm extended_language) (Ms : list (trm extended_language))
  (SPINE : spine M = (@Con_trm extended_language (flexible X'), Ms))
  : accessible_anchor Gamma X M <-> (X = X' /\ anchor_spine Gamma X' Ms).
Proof.
  rewrite <- accessible_metas_spec.
  rewrite accessible_metas_flexible with (X := X') (Ms := Ms) by exact SPINE.
  rewrite <- anchor_spineb_spec. destruct (anchor_spineb Gamma X' Ms); simpl; intuition congruence.
Qed.

Corollary accessible_anchor_lam_iff (Gamma : ctx extended_language) (X : meta) (x : name) (A : typ extended_language) (M : trm extended_language)
  : accessible_anchor Gamma X (Lam_trm x A M) <-> accessible_anchor ((x, A) :: Gamma) X M.
Proof.
  rewrite <- !accessible_metas_spec. reflexivity.
Qed.

Lemma accessible_anchor_rigid_app_iff (Gamma : ctx extended_language) (X : meta) (M : trm extended_language) (M' : trm extended_language)
  (RIGID : rigid_atomb (App_trm M M') = true)
  : accessible_anchor Gamma X (App_trm M M') <-> (accessible_anchor Gamma X M \/ accessible_anchor Gamma X M').
Proof.
  rewrite <- !accessible_metas_spec.
  rewrite accessible_metas_rigid_app by exact RIGID. now rewrite <- in_app_iff.
Qed.

Lemma flexible_spine_blocks_other_metas (Gamma : ctx extended_language) (X : meta) (X' : meta) (M : trm extended_language) (Ms : list (trm extended_language))
  (SPINE : spine M = (@Con_trm extended_language (flexible X'), Ms))
  (DIFFERENT : (X ≠ X')%type)
  : ~ accessible_anchor Gamma X M.
Proof.
  rewrite accessible_anchor_flexible_iff with (X' := X') (Ms := Ms) by exact SPINE.
  intros (EQ & PATTERN). contradiction.
Qed.

Definition normalise_problem : problem -> problem :=
  map normalise_equation.

Definition normalised_support (Es : problem) : list meta :=
  problem_metas (normalise_problem Es).

Definition problem_accessible_metas : problem -> list meta :=
  flat_map (fun E : equation (L := extended_language) => accessible_metas E.(equation_context) E.(equation_lhs)).

Variant problem_anchor (Es : problem) (X : meta) : Prop :=
  | problem_anchor_intro (E : equation (L := extended_language))
    (IN : In E Es)
    (ANCHOR : accessible_anchor E.(equation_context) X E.(equation_lhs)).

Lemma problem_accessible_metas_spec (Es : problem) (X : meta)
  : In X (problem_accessible_metas Es) <-> problem_anchor Es X.
Proof.
  unfold problem_accessible_metas. rewrite in_flat_map. split.
  - intros (E & IN & ANCHOR). eapply problem_anchor_intro; [exact IN | ]. now rewrite <- accessible_metas_spec.
  - intros [E IN ANCHOR]. exists E. split; [exact IN | ]. now rewrite accessible_metas_spec.
Qed.

Lemma problem_accessible_metas_in_metas (Es : problem) (X : meta)
  (IN : In X (problem_accessible_metas Es))
  : In X (problem_metas Es).
Proof.
  rewrite problem_accessible_metas_spec in IN. destruct IN as [E IN ANCHOR].
  unfold problem_metas. rewrite in_flat_map. exists E. split; [exact IN | ].
  apply in_or_app. left. now apply accessible_anchor_in_metas with (Gamma := E.(equation_context)).
Qed.

(** Both support and accessibility are computed after raw STLC normalization,
    without interpretation-specific unfolding. The matching contract separately
    requires that these oriented right sides are ground; anchored does not
    assert completeness of general unification. *)

Definition anchored (Es : problem) : Prop :=
  forall X : meta, In X (normalised_support Es) -> problem_anchor (normalise_problem Es) X.

Definition anchoredb (Es : problem) : bool :=
  forallb (fun X : meta => meta_member X (problem_accessible_metas (normalise_problem Es))) (normalised_support Es).

Lemma anchoredb_spec (Es : problem)
  : anchoredb Es = true <-> anchored Es.
Proof.
  unfold anchoredb, anchored. rewrite forallb_forall. split; intros COVER X IN.
  - rewrite <- problem_accessible_metas_spec, <- meta_member_spec. now apply COVER.
  - rewrite meta_member_spec, problem_accessible_metas_spec. now apply COVER.
Qed.

Definition matching_problem (Es : problem) : Prop :=
  forall E : equation (L := extended_language), In E (normalise_problem Es) -> metas E.(equation_rhs) = [].

Definition matching_problemb (Es : problem) : bool :=
  forallb (fun E : equation (L := extended_language) => L.null (metas E.(equation_rhs))) (normalise_problem Es).

Lemma matching_problemb_spec (Es : problem)
  : matching_problemb Es = true <-> matching_problem Es.
Proof.
  unfold matching_problemb, matching_problem. rewrite forallb_forall. split; intros GROUND E IN.
  - obtain GROUND' with IN by GROUND. destruct (metas E.(equation_rhs)); [reflexivity | discriminate].
  - obtain GROUND' with IN by GROUND. rewrite GROUND'. reflexivity.
Qed.

Lemma normalise_problem_normal (Es : problem) (E : equation (L := extended_language))
  (IN : In E (normalise_problem Es))
  : equation_normal E.
Proof.
  unfold normalise_problem in IN. rewrite in_map_iff in IN. destruct IN as (E' & EQ & IN). subst E.
  apply normalise_equation_normal.
Qed.

Lemma anchored_support_iff (Es : problem)
  (ANCHORED : anchored Es)
  : forall X : meta, In X (normalised_support Es) <-> In X (problem_accessible_metas (normalise_problem Es)).
Proof.
  intros X. split.
  - intros IN. rewrite problem_accessible_metas_spec. now apply ANCHORED.
  - apply problem_accessible_metas_in_metas.
Qed.

End ANCHORS.

Section GENERIC_INJECTION.

Context {L : language}.

Lemma equality_Lam_same_inv (Gamma : ctx L) (x : name) (M : trm L) (M' : trm L) (A : typ L) (A' : typ L)
  (TYPING : Typing ((x, A) :: Gamma) M A')
  (TYPING' : Typing ((x, A) :: Gamma) M' A')
  (EQUAL : Gamma ⊢ Lam_trm x A M = Lam_trm x A M' ⦂ (A -> A')%typ)
  : (x, A) :: Gamma ⊢ M = M' ⦂ A'.
Proof.
  assert (EQUAL' : (x, A) :: Gamma ⊢ Lam_trm x A M = Lam_trm x A M' ⦂ (A -> A')%typ).
  { eapply equality_context_invariance; [exact EQUAL | ].
    intros x' A'' FREE LOOKUP. econs 2; [ | exact LOOKUP].
    rewrite Name.ne_iff. intros EQ. subst x'.
    rewrite !is_free_in_Lam_self in FREE. intuition discriminate.
  }
  assert (LOOKUP : Lookup x A ((x, A) :: Gamma)) by now econs 1.
  assert (ARGUMENT : Typing ((x, A) :: Gamma) (Var_trm x) A) by now econs 1.
  assert (BODY : Typing ((x, A) :: (x, A) :: Gamma) M A').
  { eapply Typing_weakening; [exact TYPING | ]. now apply _lams_lookup_shadow. }
  assert (BODY' : Typing ((x, A) :: (x, A) :: Gamma) M' A').
  { eapply Typing_weakening; [exact TYPING' | ]. now apply _lams_lookup_shadow. }
  eapply equality_transitive with (M' := subst_trm (one_subst x (Var_trm x)) M).
  - apply alpha_equiv_equality; [exact TYPING | ]. symmetry. apply alpha_equiv_one_subst_self.
  - eapply equality_transitive.
    + apply equality_symmetric. eapply equality_beta; [exact BODY | exact ARGUMENT].
    + eapply equality_transitive.
      * eapply equality_App; [exact EQUAL' | ]. econs 1. exact ARGUMENT.
      * eapply equality_transitive.
        { eapply equality_beta; [exact BODY' | exact ARGUMENT]. }
        { apply equality_symmetric. apply alpha_equiv_equality; [exact TYPING' | ].
          symmetry. apply alpha_equiv_one_subst_self.
        }
Qed.

Lemma spine_variables_lookup_context (Gamma : ctx L) (xs : list name) (A : typ L) (A' : typ L)
  (ARGUMENTS : spine_typing Gamma A (map Var_trm xs) A')
  : exists Psi : ctx L, lookup_context Gamma xs = Some Psi /\ A = arrows (map snd Psi) A'.
Proof.
  revert A ARGUMENTS. induction xs as [ | x xs IH]; intros A ARGUMENTS; inv ARGUMENTS.
  - exists []. now split.
  - obtain (Psi & FOUND & TYPE) with ARGUMENTS0 by IH.
    obtain LOOKUP with ARGUMENT by TypeInfer_eq_Some_intro. rewrite TypeInfer_Var in LOOKUP.
    exists ((x, A0) :: Psi). simpl. rewrite LOOKUP, FOUND. split; [reflexivity | ].
    simpl. now rewrite TYPE.
Qed.

(** Closing both heads permits eta inversion even when actual names shadow
    ambient declarations. Distinctness is essential; complete application is
    not needed for this injection lemma. *)

Lemma closed_apps_variables_injective (Gamma : ctx L) (M : trm L) (M' : trm L) (xs : list name) (A : typ L) (A' : typ L)
  (TYPING : Typing [] M A)
  (TYPING' : Typing [] M' A)
  (ARGUMENTS : spine_typing Gamma A (map Var_trm xs) A')
  (DISTINCT : NoDup xs)
  (EQUAL : Gamma ⊢ apps M (map Var_trm xs) = apps M' (map Var_trm xs) ⦂ A')
  : [] ⊢ M = M' ⦂ A.
Proof.
  obtain (Psi & FOUND & TYPE) with ARGUMENTS by spine_variables_lookup_context.
  obtain NAMES with FOUND by lookup_context_names.
  assert (CLOSED : forall x : name, is_free_in x M = false).
  { intros x. rewrite <- not_true_iff_false. intros FREE.
    obtain IN with TYPING FREE by typing_free_names. contradiction.
  }
  assert (CLOSED' : forall x : name, is_free_in x M' = false).
  { intros x. rewrite <- not_true_iff_false. intros FREE.
    obtain IN with TYPING' FREE by typing_free_names. contradiction.
  }
  assert (TYPING_GAMMA : Typing Gamma M A).
  { eapply Typing_weakening; [exact TYPING | ]. intros x A'' LOOKUP. inv LOOKUP. }
  assert (TYPING_GAMMA' : Typing Gamma M' A).
  { eapply Typing_weakening; [exact TYPING' | ]. intros x A'' LOOKUP. inv LOOKUP. }
  assert (EQUAL' : Gamma ⊢ M = M' ⦂ A).
  { rewrite TYPE in TYPING_GAMMA, TYPING_GAMMA' |- *.
    rewrite <- NAMES in DISTINCT, EQUAL.
    eapply equality_transitive.
    - apply equality_symmetric. eapply lams_eta; [exact DISTINCT | | exact TYPING_GAMMA].
      intros x IN. apply CLOSED.
    - eapply equality_transitive.
      + eapply lams_equality_lookups; [exact EQUAL | ].
        exact (lookup_context_lookups Gamma xs Psi FOUND).
      + eapply lams_eta; [exact DISTINCT | | exact TYPING_GAMMA'].
        intros x IN. apply CLOSED'.
  }
  eapply equality_context_invariance; [exact EQUAL' | ].
  intros x A'' FREE LOOKUP. exfalso. rewrite CLOSED, CLOSED' in FREE. destruct FREE; discriminate.
Qed.

Lemma spine_argument_height (M : trm L) (M' : trm L)
  (IN : In M' (snd (spine M)))
  : trm_height M' < trm_height M.
Proof.
  induction M as [x | M IH M'' IH' | x A M IH | c]; simpl in IN; try contradiction.
  destruct (spine M) as [M''' Ms] eqn: SPINE. simpl in IN, IH.
  rewrite in_app_iff in IN. destruct IN as [IN | [EQ | IN]]; [ | subst M' | contradiction].
  - obtain LT with IN by IH. simpl. lia.
  - simpl. lia.
Qed.

End GENERIC_INJECTION.

Section ANCHOR_IMAGES.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma _closed_eta_arguments_instantiated (sigma : assignment) (Gamma : context) (Ms : list term) (xs : list name)
  (TYPED : assignment_typed sigma)
  (VARIABLES : Forall2 (fun M : term => fun x : name => In x (map fst Gamma) /\ convertible Gamma M (Var_trm x)) Ms xs)
  : Forall2 (convertible Gamma) (map (_instantiate_closed sigma) Ms) (map Var_trm xs).
Proof.
  induction VARIABLES as [ | M x Ms xs VARIABLE VARIABLES IH]; simpl; [econs | ].
  econs; [ | exact IH]. destruct VARIABLE as (IN & [A TYPING TYPING' EQUAL]).
  eapply convertible_intro with (A := A).
  - now apply _instantiate_closed_typing.
  - exact TYPING'.
  - change (Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma (Var_trm x) ⦂ A).
    now apply _instantiate_closed_equality.
Qed.

Lemma _closed_instantiated_anchor_spine (sigma : assignment) (Gamma : context) (M : term) (X : meta) (Ms : list term) (xs : list name) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  (VARIABLES : Forall2 (fun M' : term => fun x : name => In x (map fst Gamma) /\ convertible Gamma M' (Var_trm x)) Ms xs)
  : Gamma ⊢ _instantiate_closed sigma M = apps (@lams extended_language (meta_context X) (sigma X)) (map Var_trm xs) ⦂ A.
Proof.
  pose proof (spine_reconstruct M) as RECONSTRUCT.
  rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
  rewrite <- RECONSTRUCT in TYPING |- *.
  change (Gamma ⊢ _instantiate_closed sigma (apps (@Con_trm extended_language (flexible X)) Ms) = apps (@lams extended_language (meta_context X) (sigma X)) (map Var_trm xs) ⦂ A).
  obtain TYPING_I with TYPED TYPING by _instantiate_closed_typing.
  change (Typing Gamma (_instantiate_closed sigma (apps (@Con_trm extended_language (flexible X)) Ms)) A) in TYPING_I.
  rewrite _instantiate_closed_apps in TYPING_I |- *. simpl in TYPING_I |- *.
  obtain [A' HEAD ARGUMENTS] with TYPING_I by typing_apps.
  eapply spine_typing_convertible_congr; [exact ARGUMENTS | | ].
  - now apply _closed_eta_arguments_instantiated.
  - econs 1. exact HEAD.
Qed.

Lemma anchor_image_unique (sigma : assignment) (sigma' : assignment) (Gamma : context) (M : term) (X : meta) (Ms : list term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (TYPING : Typing Gamma M A)
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  (PATTERN : anchor_spine Gamma X Ms)
  (EQUAL : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma' M ⦂ A)
  : @equality extended_language (meta_context X) (sigma X) (sigma' X) (meta_type X).
Proof.
  destruct PATTERN as [xs VARIABLES DISTINCT ARITY].
  obtain EQUAL_L with TYPED TYPING SPINE VARIABLES by _closed_instantiated_anchor_spine.
  obtain EQUAL_R with TYPED' TYPING SPINE VARIABLES by _closed_instantiated_anchor_spine.
  assert (EQUAL' : Gamma ⊢ apps (@lams extended_language (meta_context X) (sigma X)) (map Var_trm xs) = apps (@lams extended_language (meta_context X) (sigma' X)) (map Var_trm xs) ⦂ A).
  { eapply equality_transitive.
    - apply equality_symmetric. exact EQUAL_L.
    - eapply equality_transitive; [exact EQUAL | exact EQUAL_R].
  }
  obtain ([TYPING_APPS] & _) with EQUAL' by equality_typing.
  obtain [A' HEAD ARGUMENTS] with TYPING_APPS by typing_apps.
  assert (TYPING_HEAD : Typing [] (@lams extended_language (meta_context X) (sigma X)) (meta_signature X)).
  { exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)). }
  assert (TYPING_HEAD' : Typing [] (@lams extended_language (meta_context X) (sigma' X)) (meta_signature X)).
  { exact (@lams_closed_typing extended_language (meta_context X) (sigma' X) (meta_type X) (meta_context_nodup X) (TYPED' X)). }
  assert (TYPING_GAMMA : Typing Gamma (@lams extended_language (meta_context X) (sigma X)) (meta_signature X)).
  { eapply Typing_weakening; [exact TYPING_HEAD | ]. intros x A'' LOOKUP. inv LOOKUP. }
  obtain TYPE with HEAD TYPING_GAMMA by Typing_unique. subst A'.
  rewrite <- @lams_equality_iff with (L := extended_language) (NO_DUP := meta_context_nodup X) (TYPING := TYPED X) (TYPING' := TYPED' X).
  eapply closed_apps_variables_injective; [exact TYPING_HEAD | exact TYPING_HEAD' | exact ARGUMENTS | exact DISTINCT | exact EQUAL'].
Qed.

Lemma accessible_anchor_rigid_argument (Gamma : context) (M : term) (X : meta)
  (RIGID : rigid_atomb M = true)
  (ANCHOR : accessible_anchor Gamma X M)
  : exists M' : term, In M' (snd (spine M)) /\ accessible_anchor Gamma X M'.
Proof.
  revert Gamma RIGID ANCHOR. induction M as [x | M IH M' IH' | x A M IH | [c | X']]; intros Gamma RIGID ANCHOR.
  - rewrite <- accessible_metas_spec in ANCHOR. contradiction.
  - assert (RIGID' : rigid_atomb M = true).
    { unfold rigid_atomb in RIGID |- *. simpl in RIGID.
      destruct (spine M) as [M'' Ms]. exact RIGID.
    }
    rewrite accessible_anchor_rigid_app_iff in ANCHOR by exact RIGID.
    destruct ANCHOR as [ANCHOR | ANCHOR].
    + obtain (M'' & IN & ANCHOR') with RIGID' ANCHOR by IH.
      exists M''. split; [ | exact ANCHOR'].
      simpl. destruct (spine M) as [M''' Ms]. simpl in IN |- *.
      apply in_or_app. now left.
    + exists M'. split; [ | exact ANCHOR].
      simpl. destruct (spine M) as [M'' Ms]. simpl.
      apply in_or_app. right. now left.
  - discriminate.
  - rewrite <- accessible_metas_spec in ANCHOR. contradiction.
  - discriminate.
Qed.

Lemma _instantiate_closed_rigid_spine (sigma : assignment) (M : term)
  (RIGID : rigid_atomb M = true)
  : _instantiate_closed sigma M = apps (fst (spine M)) (map (_instantiate_closed sigma) (snd (spine M))).
Proof.
  pose proof (spine_reconstruct M) as RECONSTRUCT.
  rewrite <- RECONSTRUCT at 1.
  change (_instantiate_closed sigma (apps (fst (spine M)) (snd (spine M))) = apps (fst (spine M)) (map (_instantiate_closed sigma) (snd (spine M)))).
  rewrite _instantiate_closed_apps. f_equal.
  unfold rigid_atomb in RIGID.
  destruct (fst (spine M)) as [x | M' M'' | x A M' | [c | X]]; try discriminate; reflexivity.
Qed.

Lemma rigid_spine_head_neutral (Gamma : context) (M : term) (A : term_type)
  (RIGID : rigid_atomb M = true)
  (TYPING : Typing Gamma (fst (spine M)) A)
  : typNe Gamma (fst (spine M)) A.
Proof.
  unfold rigid_atomb in RIGID.
  destruct (fst (spine M)) as [x | M' M'' | x A' M' | [c | X]]; try discriminate.
  - econs 1. exact (Typing_encode TYPING).
  - econs 3. exact (Typing_encode TYPING).
Qed.

Corollary normal_rigid_basic (Gamma : context) (M : term) (A : term_type)
  (NORMAL : typNf Gamma M A)
  (RIGID : rigid_atomb M = true)
  : typ_ord A = 0.
Proof.
  destruct NORMAL; [exact ty_basic | discriminate].
Qed.

Lemma rigid_argument_equality (sigma : assignment) (sigma' : assignment) (Gamma : context) (M : term) (M' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (NORMAL : typNf Gamma M A)
  (RIGID : rigid_atomb M = true)
  (IN : In M' (snd (spine M)))
  (EQUAL : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma' M ⦂ A)
  : convertible Gamma (_instantiate_closed sigma M') (_instantiate_closed sigma' M').
Proof.
  obtain [TYPING] with NORMAL by typNf_Typing.
  obtain BASIC with NORMAL RIGID by normal_rigid_basic.
  obtain TYPING_I with TYPED TYPING by _instantiate_closed_typing.
  obtain TYPING_I' with TYPED' TYPING by _instantiate_closed_typing.
  rewrite _instantiate_closed_rigid_spine in TYPING_I, TYPING_I', EQUAL by exact RIGID.
  rewrite _instantiate_closed_rigid_spine with (sigma := sigma') in EQUAL by exact RIGID.
  obtain [A' HEAD ARGUMENTS] with TYPING_I by typing_apps.
  obtain NEUTRAL with RIGID HEAD by rigid_spine_head_neutral.
  assert (HEAD_SPINE : snd (spine (fst (spine M))) = []).
  { unfold rigid_atomb in RIGID.
    destruct (fst (spine M)) as [x | M'' M''' | x A'' M'' | [c | X]]; try discriminate; reflexivity.
  }
  change (Gamma ⊢ apps (fst (spine M)) (map (_instantiate_closed sigma) (snd (spine M))) = apps (fst (spine M)) (map (_instantiate_closed sigma') (snd (spine M))) ⦂ A) in EQUAL.
  rewrite rigid_spine_decomposition with (HEAD := HEAD_SPINE) (NEUTRAL := NEUTRAL) (T := TYPING_I) (T' := TYPING_I') (BASIC := BASIC) in EQUAL.
  remember (snd (spine M)) as Ms. clear HeqMs.
  clear TYPING_I TYPING_I' ARGUMENTS. revert IN EQUAL.
  induction Ms as [ | M'' Ms IH]; intros IN EQUAL; simpl in IN, EQUAL; [contradiction | ].
  inv EQUAL. destruct IN as [EQ | IN]; [now subst M'' | now apply IH].
Qed.

(** The induction descends into whole rigid-spine arguments, which remain
    eta-long normal. Partial function subterms need not be eta-long normal. *)

Lemma accessible_anchor_image_unique (sigma : assignment) (sigma' : assignment) (Gamma : context) (M : term) (X : meta) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (NORMAL : typNf Gamma M A)
  (ANCHOR : accessible_anchor Gamma X M)
  (EQUAL : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma' M ⦂ A)
  : @equality extended_language (meta_context X) (sigma X) (sigma' X) (meta_type X).
Proof.
  revert Gamma X A NORMAL ANCHOR EQUAL. pattern M. revert M. eapply trm_height_lt_ind.
  intros M IH Gamma X A NORMAL ANCHOR EQUAL.
  obtain [TYPING] with NORMAL by typNf_Typing.
  destruct (rigid_atomb M) eqn: RIGID.
  - obtain (M' & IN & ANCHOR') with RIGID ANCHOR by accessible_anchor_rigid_argument.
    obtain NORMAL_ARGS with NORMAL by typNf_spine_normal.
    rewrite Forall_forall in NORMAL_ARGS. obtain (A' & NORMAL') with IN by NORMAL_ARGS.
    obtain [A'' TYPING_I TYPING_I' EQUAL'] with TYPED TYPED' NORMAL RIGID IN EQUAL by rigid_argument_equality.
    obtain [TYPING'] with NORMAL' by typNf_Typing.
    obtain TYPING_I'' with TYPED TYPING' by _instantiate_closed_typing.
    obtain TYPE with TYPING_I TYPING_I'' by Typing_unique. subst A''.
    eapply IH; [ | exact NORMAL' | exact ANCHOR' | exact EQUAL'].
    now apply spine_argument_height.
  - destruct M as [x | M M' | x A' M | [c | X']].
    + discriminate.
    + destruct (spine M) as [M'' Ms] eqn: SPINE.
      unfold rigid_atomb in RIGID. simpl in RIGID. rewrite SPINE in RIGID.
      destruct M'' as [x | M'' M''' | x A'' M'' | [c | X']]; try discriminate.
      * rewrite <- accessible_metas_spec in ANCHOR. simpl in ANCHOR. rewrite SPINE in ANCHOR. contradiction.
      * rewrite <- accessible_metas_spec in ANCHOR. simpl in ANCHOR. rewrite SPINE in ANCHOR. contradiction.
      * assert (SPINE' : spine (App_trm M M') = (@Con_trm extended_language (flexible X'), Ms ++ [M'])).
        { simpl. now rewrite SPINE. }
        rewrite accessible_anchor_flexible_iff with (X' := X') (Ms := Ms ++ [M']) in ANCHOR by exact SPINE'.
        destruct ANCHOR as (EQ & PATTERN). subst X'.
        eapply anchor_image_unique; [exact TYPED | exact TYPED' | exact TYPING | exact SPINE' | exact PATTERN | exact EQUAL].
    + inv NORMAL.
      * inv u_typNe.
      * rewrite accessible_anchor_lam_iff in ANCHOR.
        obtain [BODY_TYPING] with v_typNf by typNf_Typing.
        obtain BODY_TYPING_I with TYPED BODY_TYPING by _instantiate_closed_typing.
        obtain BODY_TYPING_I' with TYPED' BODY_TYPING by _instantiate_closed_typing.
        simpl in EQUAL.
        obtain BODY_EQUAL with BODY_TYPING_I BODY_TYPING_I' EQUAL by equality_Lam_same_inv.
        eapply IH; [ | exact v_typNf | exact ANCHOR | exact BODY_EQUAL]. simpl. lia.
    + discriminate.
    + assert (SPINE : spine (@Con_trm extended_language (flexible X')) = (@Con_trm extended_language (flexible X'), [])) by reflexivity.
      rewrite accessible_anchor_flexible_iff with (X' := X') (Ms := []) in ANCHOR by exact SPINE.
      destruct ANCHOR as (EQ & PATTERN). subst X'.
      eapply anchor_image_unique; [exact TYPED | exact TYPED' | exact TYPING | exact SPINE | exact PATTERN | exact EQUAL].
Qed.

Lemma anchored_matching_solutions_unique (Es : problem) (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (MATCHING : matching_problem Es)
  (ANCHORED : anchored Es)
  (SOLVES : solves sigma Es)
  (SOLVES' : solves sigma' Es)
  : assignment_equiv_on (normalised_support Es) sigma sigma'.
Proof.
  assert (SOLVES_NORMAL : solves sigma (normalise_problem Es)).
  { unfold normalise_problem. now rewrite solves_normalise. }
  assert (SOLVES_NORMAL' : solves sigma' (normalise_problem Es)).
  { unfold normalise_problem. now rewrite solves_normalise. }
  intros X IN. obtain [E IN_E ANCHOR] with IN by ANCHORED.
  obtain [NORMAL NORMAL'] with IN_E by normalise_problem_normal.
  obtain GROUND with IN_E by MATCHING.
  obtain EQUAL with IN_E by SOLVES_NORMAL.
  obtain EQUAL' with IN_E by SOLVES_NORMAL'.
  assert (RHS_EQUAL : _instantiate_closed sigma E.(equation_rhs) = _instantiate_closed sigma' E.(equation_rhs)).
  { apply _instantiate_closed_ext. intros X' IN'. rewrite GROUND in IN'. contradiction. }
  eapply accessible_anchor_image_unique; [exact TYPED | exact TYPED' | exact NORMAL | exact ANCHOR | ].
  eapply equality_transitive; [exact EQUAL | ]. rewrite RHS_EQUAL.
  now apply equality_symmetric.
Qed.

Corollary anchored_matching_images_NbE_unique (Es : problem) (sigma : assignment) (sigma' : assignment) (X : meta)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (MATCHING : matching_problem Es)
  (ANCHORED : anchored Es)
  (SOLVES : solves sigma Es)
  (SOLVES' : solves sigma' Es)
  (IN : In X (normalised_support Es))
  : alpha_equiv (NbE (sigma X) (TYPED X)) (NbE (sigma' X) (TYPED' X)).
Proof.
  apply NbE_complete. eapply anchored_matching_solutions_unique; eassumption.
Qed.

End ANCHOR_IMAGES.

Section GENERIC_PATTERNS.

Context {L : language}.
Context (is_flexible : L.(constants) -> bool).

Lemma pattern_shape_apps_eta_variables (Gamma : ctx L) (xs : list name) (M : trm L) (xs' : list name) (Ms : list (trm L)) (xs'' : list name)
  (SHAPE : pattern_shape is_flexible Gamma xs M (flexible_pattern_view xs'))
  (VARIABLES : Forall2 (fun M' : trm L => fun x : name => In x xs /\ convertible Gamma M' (Var_trm x)) Ms xs'')
  (DISTINCT : NoDup (xs' ++ xs''))
  : pattern_shape is_flexible Gamma xs (apps M Ms) (flexible_pattern_view (xs' ++ xs'')).
Proof.
  revert M xs' SHAPE DISTINCT. induction VARIABLES as [ | M' x Ms xs'' VARIABLE VARIABLES IH]; intros M xs' SHAPE DISTINCT; simpl.
  - now rewrite app_nil_r.
  - destruct VARIABLE as (IN & EQUAL).
    replace (xs' ++ x :: xs'') with ((xs' ++ [x]) ++ xs'') by now rewrite <- app_assoc.
    apply IH.
    + eapply pattern_shape_FlexApp; [exact SHAPE | exact IN | exact EQUAL | ].
      intros IN'. pose proof (NoDup_app_disjoint xs' (x :: xs'') DISTINCT x IN') as NOT_IN.
      apply NOT_IN. now left.
    + now rewrite <- app_assoc.
Qed.

End GENERIC_PATTERNS.

Section READY.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Definition is_lambdab (M : term) : bool :=
  match M with
  | Lam_trm _ _ _ => true
  | _ => false
  end.

Corollary equation_readyb_decompose (E : eqn)
  : equation_readyb E = (is_lambdab E.(equation_lhs) && is_lambdab E.(equation_rhs)) || equation_patternb E || (rigid_atomb E.(equation_lhs) && rigid_atomb E.(equation_rhs)).
Proof.
  unfold equation_readyb. destruct E.(equation_lhs); destruct E.(equation_rhs); reflexivity.
Qed.

Definition readyb (E : eqn) : bool :=
  equation_equalb E || equation_readyb E.

Lemma anchor_spine_pattern (Gamma : context) (M : term) (X : meta) (Ms : list term)
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  (PATTERN : anchor_spine Gamma X Ms)
  : pattern (L := extended_language) is_flexible_symbol Gamma (map fst Gamma) M.
Proof.
  destruct PATTERN as [xs VARIABLES DISTINCT ARITY].
  pose proof (spine_reconstruct M) as RECONSTRUCT.
  rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT. rewrite <- RECONSTRUCT.
  eapply pattern_intro with (v := flexible_pattern_view xs).
  change (pattern_shape (L := extended_language) is_flexible_symbol Gamma (map fst Gamma) (apps (@Con_trm extended_language (flexible X)) Ms) (flexible_pattern_view ([] ++ xs))).
  eapply pattern_shape_apps_eta_variables; [now econs 3 | exact VARIABLES | exact DISTINCT].
Qed.

Lemma accessible_anchor_ready_shape (Gamma : context) (M : term) (X : meta)
  (ANCHOR : accessible_anchor Gamma X M)
  : is_lambdab M = true \/ rigid_atomb M = true \/ patternb (L := extended_language) is_flexible_symbol Gamma (map fst Gamma) M = true.
Proof.
  destruct (rigid_atomb M) eqn: RIGID.
  { right. now left. }
  destruct M as [x | M M' | x A M | [c | X']]; try discriminate.
  - right. right. destruct (spine M) as [M'' Ms] eqn: SPINE.
    unfold rigid_atomb in RIGID. simpl in RIGID. rewrite SPINE in RIGID.
    destruct M'' as [x | M'' M''' | x A M'' | [c | X']]; try discriminate.
    + rewrite <- accessible_metas_spec in ANCHOR. simpl in ANCHOR. rewrite SPINE in ANCHOR. contradiction.
    + rewrite <- accessible_metas_spec in ANCHOR. simpl in ANCHOR. rewrite SPINE in ANCHOR. contradiction.
    + assert (SPINE' : spine (App_trm M M') = (@Con_trm extended_language (flexible X'), Ms ++ [M'])).
      { simpl. now rewrite SPINE. }
      rewrite accessible_anchor_flexible_iff with (X' := X') (Ms := Ms ++ [M']) in ANCHOR by exact SPINE'.
      destruct ANCHOR as (EQ & PATTERN). rewrite patternb_spec.
      now apply anchor_spine_pattern with (X := X') (Ms := Ms ++ [M']).
  - now left.
  - right. right. assert (SPINE : spine (@Con_trm extended_language (flexible X')) = (@Con_trm extended_language (flexible X'), [])) by reflexivity.
    rewrite accessible_anchor_flexible_iff with (X' := X') (Ms := []) in ANCHOR by exact SPINE.
    destruct ANCHOR as (EQ & PATTERN). rewrite patternb_spec.
    now apply anchor_spine_pattern with (X := X') (Ms := []).
Qed.

Corollary normal_arrow_is_lambdab (Gamma : context) (M : term) (A : term_type) (A' : term_type)
  (NORMAL : typNf Gamma M (A -> A')%typ)
  : is_lambdab M = true.
Proof.
  obtain (x & M' & ->) with NORMAL by normal_arrow_lambda. reflexivity.
Qed.

Lemma ground_normal_basic_rigid (Gamma : context) (M : term) (A : term_type)
  (NORMAL : typNf Gamma M A)
  (BASIC : typ_ord A = 0)
  (GROUND : metas M = [])
  : rigid_atomb M = true.
Proof.
  destruct NORMAL as [M A NORMAL BASIC' | x M A A' NORMAL].
  2: { simpl in BASIC. lia. }
  clear BASIC BASIC'. induction NORMAL; simpl in GROUND.
  - reflexivity.
  - obtain (GROUND' & GROUND'') with GROUND by app_eq_nil.
    unfold rigid_atomb in IHNORMAL |- *. simpl. destruct (spine u) as [M'' Ms].
    now apply IHNORMAL.
  - destruct c as [c | X]; [reflexivity | discriminate].
Qed.

Lemma normal_matching_anchor_ready (E : eqn) (X : meta)
  (NORMAL : equation_normal E)
  (GROUND : metas E.(equation_rhs) = [])
  (ANCHOR : accessible_anchor E.(equation_context) X E.(equation_lhs))
  : readyb E = true.
Proof.
  destruct NORMAL as [NORMAL NORMAL'].
  obtain [LAM | [RIGID | PATTERN]] with ANCHOR by accessible_anchor_ready_shape.
  - assert (LAM' : is_lambdab E.(equation_rhs) = true).
    { remember E.(equation_lhs) as M eqn: EQ.
      destruct M as [x | M M' | x A M | c]; try discriminate.
      pose proof E.(equation_lhs_typing) as TYPING. rewrite <- EQ in TYPING.
      pose proof (Typing_encode TYPING) as (A' & BODY & TYPE). red in TYPE.
      rewrite TYPE in NORMAL'. now apply normal_arrow_is_lambdab with (Gamma := E.(equation_context)) (A := A) (A' := A').
    }
    unfold readyb. rewrite equation_readyb_decompose. rewrite LAM, LAM'. simpl. now rewrite !orb_true_r.
  - assert (RIGID' : rigid_atomb E.(equation_rhs) = true).
    { eapply ground_normal_basic_rigid; [exact NORMAL' | | exact GROUND]. now apply normal_rigid_basic with (Gamma := E.(equation_context)) (M := E.(equation_lhs)). }
    unfold readyb. rewrite equation_readyb_decompose. rewrite RIGID, RIGID'. simpl. now rewrite !orb_true_r.
  - assert (PATTERN' : patternb (L := extended_language) is_flexible_symbol E.(equation_context) (map fst E.(equation_context)) E.(equation_rhs) = true).
    { rewrite patternb_spec. now apply @ground_normal_pattern with (L := L) (A := E.(equation_type)). }
    unfold readyb. rewrite equation_readyb_decompose. unfold equation_patternb, context_names. rewrite PATTERN, PATTERN'. simpl. now rewrite !orb_true_r.
Qed.

Lemma normal_ground_ready (E : eqn)
  (NORMAL : equation_normal E)
  (GROUND : metas E.(equation_lhs) = [])
  (GROUND' : metas E.(equation_rhs) = [])
  : readyb E = true.
Proof.
  destruct NORMAL as [NORMAL NORMAL'].
  assert (PATTERN : equation_patternb E = true).
  { unfold equation_patternb, context_names. rewrite andb_true_iff, !patternb_spec. split.
    - now apply @ground_normal_pattern with (L := L) (A := E.(equation_type)).
    - now apply @ground_normal_pattern with (L := L) (A := E.(equation_type)).
  }
  unfold readyb. rewrite equation_readyb_decompose. rewrite PATTERN. now rewrite !orb_true_r.
Qed.

Lemma equation_ground_from_problem_metas (Es : problem) (E : eqn)
  (SUPPORT : problem_metas Es = [])
  (IN : In E Es)
  : metas E.(equation_lhs) = [] /\ metas E.(equation_rhs) = [].
Proof.
  assert (EMPTY : forall X : meta, ~ In X (metas E.(equation_lhs) ++ metas E.(equation_rhs))).
  { intros X IN'. assert (SUPPORT' : In X (problem_metas Es)).
    { unfold problem_metas. rewrite in_flat_map. exists E. now split. }
    rewrite SUPPORT in SUPPORT'. contradiction.
  }
  split.
  - destruct (metas E.(equation_lhs)) as [ | X Xs] eqn: OBS; [reflexivity | ]. exfalso.
    apply EMPTY with (X := X). apply in_or_app. left. simpl. now left.
  - destruct (metas E.(equation_rhs)) as [ | X Xs] eqn: OBS; [reflexivity | ]. exfalso.
    apply EMPTY with (X := X). apply in_or_app. right. simpl. now left.
Qed.

Lemma anchored_matching_progress (Es : problem)
  (NONEMPTY : (Es ≠ [])%type)
  (MATCHING : matching_problem Es)
  (ANCHORED : anchored Es)
  : exists E : eqn, In E (normalise_problem Es) /\ readyb E = true.
Proof.
  destruct (normalised_support Es) as [ | X Xs] eqn: SUPPORT.
  - destruct Es as [ | E Es]; [contradiction | ].
    exists (normalise_equation E). assert (IN : In (normalise_equation E) (normalise_problem (E :: Es))) by now left.
    split; [exact IN | ].
    obtain (GROUND & GROUND') with SUPPORT IN by equation_ground_from_problem_metas.
    apply normal_ground_ready; [apply normalise_equation_normal | exact GROUND | exact GROUND'].
  - assert (IN : In X (normalised_support Es)) by now rewrite SUPPORT; left.
    obtain [E IN_E ANCHOR] with IN by ANCHORED.
    exists E. split; [exact IN_E | ].
    eapply normal_matching_anchor_ready; [now apply normalise_problem_normal with (Es := Es) | now apply MATCHING | exact ANCHOR].
Qed.

End READY.

Section ANCHOR_TRANSPORT.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma spine_subst_variables (s : subst extended_language) (r : name -> name) (M : term)
  (VARIABLES : forall x : name, s x = Var_trm (r x))
  : spine (subst_trm s M) = (subst_trm s (fst (spine M)), map (subst_trm s) (snd (spine M))).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | c]; simpl.
  - rewrite VARIABLES. reflexivity.
  - rewrite IH. destruct (spine M) as [M'' Ms]. simpl. now rewrite map_app.
  - reflexivity.
  - reflexivity.
Qed.

Lemma rigid_spine_subst_variables (s : subst extended_language) (r : name -> name) (M : term)
  (VARIABLES : forall x : name, s x = Var_trm (r x))
  (RIGID : rigid_atomb M = true)
  : rigid_atomb (subst_trm s M) = true.
Proof.
  unfold rigid_atomb in RIGID |- *. rewrite spine_subst_variables with (r := r) by exact VARIABLES. simpl.
  destruct (fst (spine M)) as [x | M' M'' | x A M' | [c | X]]; try discriminate.
  - simpl. rewrite VARIABLES. reflexivity.
  - reflexivity.
Qed.

Lemma anchor_spine_pattern_shape (Gamma : context) (M : term) (X : meta) (Ms : list term) (xs : list name)
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  (VARIABLES : Forall2 (fun M' : term => fun x : name => In x (map fst Gamma) /\ convertible Gamma M' (Var_trm x)) Ms xs)
  (DISTINCT : NoDup xs)
  : pattern_shape (L := extended_language) is_flexible_symbol Gamma (map fst Gamma) M (flexible_pattern_view xs).
Proof.
  pose proof (spine_reconstruct M) as RECONSTRUCT.
  rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT. rewrite <- RECONSTRUCT.
  change (pattern_shape (L := extended_language) is_flexible_symbol Gamma (map fst Gamma) (apps (@Con_trm extended_language (flexible X)) Ms) (flexible_pattern_view ([] ++ xs))).
  eapply pattern_shape_apps_eta_variables; [now econs 3 | exact VARIABLES | exact DISTINCT].
Qed.

Lemma pattern_shape_accessible_anchor (Gamma : context) (M : term) (X : meta) (xs : list name)
  (SHAPE : pattern_shape (L := extended_language) is_flexible_symbol Gamma (map fst Gamma) M (flexible_pattern_view xs))
  (HEAD : fst (spine M) = @Con_trm extended_language (flexible X))
  (ARITY : length xs = type_arity (meta_signature X))
  : accessible_anchor Gamma X M.
Proof.
  obtain [c Ms FLEXIBLE SPINE VARIABLES DISTINCT] with SHAPE by pattern_shape_flexible_spine.
  rewrite SPINE in HEAD. simpl in HEAD. inv HEAD.
  eapply accessible_anchor_here; [exact SPINE | ].
  eapply anchor_spine_intro; [ | exact DISTINCT | exact ARITY].
  now rewrite <- eta_variables_spec.
Qed.

Lemma accessible_anchor_subst_variables (Gamma : context) (M : term) (X : meta)
  (ANCHOR : accessible_anchor Gamma X M)
  : forall Gamma' : context, forall s : subst extended_language, forall r : name -> name, (forall x : name, s x = Var_trm (r x)) -> (forall x : name, forall x' : name, is_free_in x M = true -> is_free_in x' M = true -> r x = r x' -> x = x') -> (forall x : name, forall A : term_type, is_free_in x M = true -> Lookup x A Gamma -> Typing Gamma' (s x) A) -> (forall x : name, is_free_in x M = true -> In x (map fst Gamma) -> In (r x) (map fst Gamma')) -> accessible_anchor Gamma' X (subst_trm s M).
Proof.
  induction ANCHOR; intros Gamma' s r VARS INJECTIVE TYPED SCOPE.
  - destruct PATTERN as [xs VARIABLES DISTINCT ARITY].
    obtain SHAPE with SPINE VARIABLES DISTINCT by anchor_spine_pattern_shape.
    assert (SHAPE' : pattern_shape (L := extended_language) is_flexible_symbol Gamma' (map fst Gamma') (subst_trm s M) (flexible_pattern_view (map r xs))).
    { eapply pattern_shape_subst_vars with (r := r) (v := flexible_pattern_view xs); eassumption. }
    eapply pattern_shape_accessible_anchor; [exact SHAPE' | | ].
    + rewrite spine_subst_variables with (r := r) by exact VARS. rewrite SPINE. reflexivity.
    + now rewrite length_map.
  - simpl. set (z := chi s (Lam_trm x A M)).
    set (r' := fun x' : name => if B.decide (x' = x) then z else r x').
    eapply accessible_anchor_lam. apply IHANCHOR with (r := r').
    + intros x'. unfold cons_subst, r'. destruct (B.decide (x' = x)); [reflexivity | apply VARS].
    + intros x' x'' FREE FREE' EQ. unfold r' in EQ.
      destruct (B.decide (x' = x)) as [EQ' | NE]; destruct (B.decide (x'' = x)) as [EQ'' | NE'].
      * congruence.
      * subst x'. assert (NOT_FREE : is_free_in z (s x'') = false).
        { unfold z. apply chi_not_free. rewrite <- is_free_in_iff. now apply is_free_in_Lam_intro. }
        rewrite VARS, EQ in NOT_FREE. rewrite is_free_in_Var_refl in NOT_FREE. discriminate.
      * subst x''. assert (NOT_FREE : is_free_in z (s x') = false).
        { unfold z. apply chi_not_free. rewrite <- is_free_in_iff. now apply is_free_in_Lam_intro. }
        rewrite VARS, <- EQ in NOT_FREE. rewrite is_free_in_Var_refl in NOT_FREE. discriminate.
      * apply INJECTIVE; [now apply is_free_in_Lam_intro | now apply is_free_in_Lam_intro | exact EQ].
    + apply substitution_body_typing. exact TYPED.
    + intros x' FREE IN. simpl in IN. unfold r'. destruct (B.decide (x' = x)) as [EQ | NE]; [now left | ].
      right. apply SCOPE; [now apply is_free_in_Lam_intro | ].
      destruct IN as [EQ | IN]; [congruence | exact IN].
  - simpl. eapply accessible_anchor_app_left.
    + change (rigid_atomb (subst_trm s (App_trm M M')) = true).
      now apply rigid_spine_subst_variables with (r := r).
    + apply IHANCHOR with (r := r); [exact VARS | | | ].
      * intros x x' FREE FREE' EQ. apply INJECTIVE; [now apply is_free_in_App_l | now apply is_free_in_App_l | exact EQ].
      * intros x A FREE LOOKUP. apply TYPED; [now apply is_free_in_App_l | exact LOOKUP].
      * intros x FREE IN. apply SCOPE; [now apply is_free_in_App_l | exact IN].
  - simpl. eapply accessible_anchor_app_right.
    + change (rigid_atomb (subst_trm s (App_trm M M')) = true).
      now apply rigid_spine_subst_variables with (r := r).
    + apply IHANCHOR with (r := r); [exact VARS | | | ].
      * intros x x' FREE FREE' EQ. apply INJECTIVE; [now apply is_free_in_App_r | now apply is_free_in_App_r | exact EQ].
      * intros x A FREE LOOKUP. apply TYPED; [now apply is_free_in_App_r | exact LOOKUP].
      * intros x FREE IN. apply SCOPE; [now apply is_free_in_App_r | exact IN].
Qed.

Lemma accessible_anchor_rename_body (Gamma : context) (x : name) (x' : name) (A : term_type) (M : term) (X : meta)
  (ANCHOR : accessible_anchor ((x, A) :: Gamma) X M)
  (FRESH : is_free_in x' (Lam_trm x A M) = false)
  : accessible_anchor ((x', A) :: Gamma) X (subst_trm (one_subst x (Var_trm x')) M).
Proof.
  set (r := fun x'' : name => if B.decide (x'' = x) then x' else x'').
  eapply accessible_anchor_subst_variables with (r := r); [exact ANCHOR | | | | ].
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
  - intros x'' FREE IN. simpl in IN. unfold r. destruct (B.decide (x'' = x)) as [EQ | NE]; [now left | ].
    right. destruct IN as [EQ | IN]; [congruence | exact IN].
Qed.

Lemma rigid_spineb_alpha (M : term) (M' : term)
  (RIGID : rigid_atomb M = true)
  (ALPHA : alpha_equiv M M')
  : rigid_atomb M' = true.
Proof.
  obtain (HEAD & ARGUMENTS) with ALPHA by alpha_equiv_spine.
  unfold rigid_atomb in RIGID |- *.
  destruct (fst (spine M)) as [x | M'' M''' | x A M'' | [c | X]]; try discriminate.
  - obtain EQ with HEAD by alpha_equiv_Var_inv. now rewrite EQ.
  - obtain EQ with HEAD by alpha_equiv_Con_inv. now rewrite EQ.
Qed.

Lemma accessible_anchor_alpha (Gamma : context) (M : term) (M' : term) (X : meta)
  (ANCHOR : accessible_anchor Gamma X M)
  (ALPHA : alpha_equiv M M')
  : accessible_anchor Gamma X M'.
Proof.
  revert Gamma X M' ANCHOR ALPHA. pattern M. revert M. eapply trm_height_lt_ind.
  intros M IH Gamma X N ANCHOR ALPHA. destruct ANCHOR.
  - destruct PATTERN as [xs VARIABLES DISTINCT ARITY].
    obtain SHAPE with SPINE VARIABLES DISTINCT by anchor_spine_pattern_shape.
    obtain SHAPE' with SHAPE ALPHA by pattern_shape_alpha.
    eapply pattern_shape_accessible_anchor; [exact SHAPE' | | exact ARITY].
    obtain (HEAD & ARGUMENTS) with ALPHA by alpha_equiv_spine.
    rewrite SPINE in HEAD. simpl in HEAD. now apply alpha_equiv_Con_inv.
  - obtain (x' & M' & x'' & EQ & BODY_ALPHA) with ALPHA by alpha_equiv_Lam_inv. subst N.
    assert (FRESH : is_free_in x' (Lam_trm x A M) = false).
    { rewrite alpha_equiv_is_free_in with (M' := Lam_trm x' A M') by exact ALPHA. apply is_free_in_Lam_self. }
    obtain RENAMED with ANCHOR FRESH by accessible_anchor_rename_body.
    assert (BODY_ALPHA' : alpha_equiv (subst_trm (one_subst x (Var_trm x')) M) M').
    { symmetry. eapply alpha_equiv_Lam_inv_body_left with (ty := A). now symmetry. }
    eapply accessible_anchor_lam. eapply IH; [ | exact RENAMED | exact BODY_ALPHA'].
    rewrite trm_height_rename. simpl. lia.
  - obtain (M'' & M''' & EQ & ALPHA' & ALPHA'') with ALPHA by alpha_equiv_App_inv. subst N.
    eapply accessible_anchor_app_left.
    + now apply rigid_spineb_alpha with (M := App_trm M M').
    + eapply IH; [ | exact ANCHOR | exact ALPHA']. simpl. lia.
  - obtain (M'' & M''' & EQ & ALPHA' & ALPHA'') with ALPHA by alpha_equiv_App_inv. subst N.
    eapply accessible_anchor_app_right.
    + now apply rigid_spineb_alpha with (M := App_trm M M').
    + eapply IH; [ | exact ANCHOR | exact ALPHA'']. simpl. lia.
Qed.

Corollary accessible_anchor_alpha_iff (Gamma : context) (M : term) (M' : term) (X : meta)
  (ALPHA : alpha_equiv M M')
  : accessible_anchor Gamma X M <-> accessible_anchor Gamma X M'.
Proof.
  split; intros ANCHOR; eapply accessible_anchor_alpha; [exact ANCHOR | exact ALPHA | exact ANCHOR | now symmetry].
Qed.

End ANCHOR_TRANSPORT.

Section FIXED_ANCHORS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Corollary rigid_spineb_app (M : term) (M' : term)
  : rigid_atomb (App_trm M M') = rigid_atomb M.
Proof.
  unfold rigid_atomb. simpl. destruct (spine M); reflexivity.
Qed.

Lemma anchor_instantiation_congr (sigma : assignment) (sigma' : assignment) (Gamma : context) (M : term) (X : meta) (Ms : list term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (TYPING : Typing Gamma M A)
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  (PATTERN : anchor_spine Gamma X Ms)
  (IMAGE : @equality extended_language (meta_context X) (sigma X) (sigma' X) (meta_type X))
  : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma' M ⦂ A.
Proof.
  destruct PATTERN as [xs VARIABLES DISTINCT ARITY].
  obtain EQUAL_L with TYPED TYPING SPINE VARIABLES by _closed_instantiated_anchor_spine.
  obtain EQUAL_R with TYPED' TYPING SPINE VARIABLES by _closed_instantiated_anchor_spine.
  assert (HEAD_EQUAL : Gamma ⊢ @lams extended_language (meta_context X) (sigma X) = @lams extended_language (meta_context X) (sigma' X) ⦂ meta_signature X).
  { eapply equality_weakening with (Gamma := []).
    - eapply @lams_closed_equality with (L := extended_language); [exact (meta_context_nodup X) | exact IMAGE].
    - intros x A' LOOKUP. inv LOOKUP.
  }
  obtain (_ & [TYPING_APPS]) with EQUAL_L by equality_typing.
  obtain [A' HEAD ARGUMENTS] with TYPING_APPS by typing_apps.
  obtain ([HEAD'] & _) with HEAD_EQUAL by equality_typing.
  obtain TYPE with HEAD HEAD' by Typing_unique. subst A'.
  eapply equality_transitive; [exact EQUAL_L | ].
  eapply equality_transitive.
  - eapply spine_typing_head_congr; [exact ARGUMENTS | exact HEAD_EQUAL].
  - now apply equality_symmetric.
Qed.

Lemma normal_anchor_normalise (Gamma : context) (M : term) (M' : term) (X : meta) (A : term_type)
  (TYPING : Typing Gamma M A)
  (NORMAL : typNf Gamma M' A)
  (ANCHOR : accessible_anchor Gamma X M')
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : accessible_anchor Gamma X (NbE M TYPING).
Proof.
  eapply accessible_anchor_alpha; [exact ANCHOR | ].
  rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A); [ | exact NORMAL | apply NbE_typNf].
  eapply equality_transitive with (M' := M); [now apply equality_symmetric | apply NbE_sound].
Qed.

Lemma root_anchor_instantiate_fixed (sigma : assignment) (Gamma : context) (M : term) (X : meta) (Ms : list term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (NORMAL : typNf Gamma M A)
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  (PATTERN : anchor_spine Gamma X Ms)
  (FIXED : @equality extended_language (meta_context X) (sigma X) (identity_assignment X) (meta_type X))
  : accessible_anchor Gamma X (NbE (_instantiate_closed sigma M) (_instantiate_closed_typing sigma Gamma M A TYPED TYPING)).
Proof.
  eapply normal_anchor_normalise with (M' := M); [exact NORMAL | | ].
  - eapply accessible_anchor_here; [exact SPINE | exact PATTERN].
  - eapply equality_transitive.
    + eapply anchor_instantiation_congr; [exact TYPED | apply identity_assignment_typed | exact TYPING | exact SPINE | exact PATTERN | exact FIXED].
    + now apply _instantiate_closed_identity.
Qed.

Variant rigid_anchor_instance (sigma : assignment) (Gamma : context) (M : term) (A : term_type) (X : meta) (X' : meta) : Prop :=
  | rigid_anchor_instance_intro (M' : term)
    (NORMAL : typNe Gamma M' A)
    (EQUAL : Gamma ⊢ _instantiate_closed sigma M = M' ⦂ A)
    (RIGID : rigid_atomb M' = true)
    (ANCHORS : accessible_anchor Gamma X M -> accessible_anchor Gamma X' M').

Lemma normalise_rigid_anchor_instance (sigma : assignment) (Gamma : context) (M : term) (A : term_type) (X : meta) (X' : meta)
  (TYPED : assignment_typed sigma)
  (NORMAL : typNe Gamma M A)
  (RIGID : rigid_atomb M = true)
  (ARGUMENTS : forall M' : term, forall A' : term_type, forall TYPING : Typing Gamma M' A', In M' (snd (spine M)) -> typNf Gamma M' A' -> accessible_anchor Gamma X M' -> accessible_anchor Gamma X' (NbE (_instantiate_closed sigma M') (_instantiate_closed_typing sigma Gamma M' A' TYPED TYPING)))
  : rigid_anchor_instance sigma Gamma M A X X'.
Proof.
  induction NORMAL.
  - eapply rigid_anchor_instance_intro with (M' := Var_trm x).
    + now econs 1.
    + econs 1. now econs 1.
    + reflexivity.
    + intros ANCHOR. rewrite <- accessible_metas_spec in ANCHOR. contradiction.
  - assert (RIGID' : rigid_atomb u = true) by now rewrite <- rigid_spineb_app with (M' := v).
    assert (ARGUMENTS' : forall M' : term, forall A' : term_type, forall TYPING : Typing Gamma M' A', In M' (snd (spine u)) -> typNf Gamma M' A' -> accessible_anchor Gamma X M' -> accessible_anchor Gamma X' (NbE (_instantiate_closed sigma M') (_instantiate_closed_typing sigma Gamma M' A' TYPED TYPING))).
    { intros M' A' TYPING IN NF ANCHOR. apply ARGUMENTS; [ | exact NF | exact ANCHOR].
      simpl. destruct (spine u) as [M'' Ms]. simpl in IN |- *. apply in_or_app. now left.
    }
    obtain [M' NF EQUAL RIGID'' ANCHORS] with RIGID' ARGUMENTS' by IHNORMAL.
    obtain [TYPING] with v_typNf by typNf_Typing.
    set (M'' := NbE (_instantiate_closed sigma v) (_instantiate_closed_typing sigma Gamma v ty TYPED TYPING)).
    eapply rigid_anchor_instance_intro with (M' := App_trm M' M'').
    + econs 2; [exact NF | apply NbE_typNf].
    + simpl. eapply equality_App; [exact EQUAL | apply NbE_sound].
    + now rewrite rigid_spineb_app.
    + intros ANCHOR. rewrite accessible_anchor_rigid_app_iff in ANCHOR by exact RIGID.
      destruct ANCHOR as [ANCHOR | ANCHOR].
      * eapply accessible_anchor_app_left; [now rewrite rigid_spineb_app | now apply ANCHORS].
      * eapply accessible_anchor_app_right; [now rewrite rigid_spineb_app | ].
        apply ARGUMENTS; [ | exact v_typNf | exact ANCHOR].
        simpl. destruct (spine u) as [M''' Ms]. simpl. apply in_or_app. right. now left.
  - destruct c as [c | X'']; [ | discriminate]. subst ty.
    eapply rigid_anchor_instance_intro with (M' := @Con_trm extended_language (external c)).
    + econs 3. reflexivity.
    + econs 1. econs 4.
    + reflexivity.
    + intros ANCHOR. rewrite <- accessible_metas_spec in ANCHOR. contradiction.
Qed.

Definition root_anchor_lift (sigma : assignment) (TYPED : assignment_typed sigma) (X : meta) (X' : meta) : Prop :=
  forall Gamma : context, forall M : term, forall Ms : list term, forall A : term_type, forall TYPING : Typing Gamma M A, typNf Gamma M A -> spine M = (@Con_trm extended_language (flexible X), Ms) -> anchor_spine Gamma X Ms -> accessible_anchor Gamma X' (NbE (_instantiate_closed sigma M) (_instantiate_closed_typing sigma Gamma M A TYPED TYPING)).

Lemma accessible_anchor_instantiate_lift (sigma : assignment) (Gamma : context) (M : term) (X : meta) (X' : meta) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (NORMAL : typNf Gamma M A)
  (ANCHOR : accessible_anchor Gamma X M)
  (ROOTS : root_anchor_lift sigma TYPED X X')
  : accessible_anchor Gamma X' (NbE (_instantiate_closed sigma M) (_instantiate_closed_typing sigma Gamma M A TYPED TYPING)).
Proof.
  revert Gamma A TYPING NORMAL ANCHOR. pattern M. revert M. eapply trm_height_lt_ind.
  intros M IH Gamma A TYPING NORMAL ANCHOR. pose proof NORMAL as NORMAL_FULL.
  destruct NORMAL as [M A NORMAL BASIC | x M A A' NORMAL].
  - destruct (rigid_atomb M) eqn: RIGID.
    + assert (ARGUMENTS : forall M' : term, forall A' : term_type, forall TYPING' : Typing Gamma M' A', In M' (snd (spine M)) -> typNf Gamma M' A' -> accessible_anchor Gamma X M' -> accessible_anchor Gamma X' (NbE (_instantiate_closed sigma M') (_instantiate_closed_typing sigma Gamma M' A' TYPED TYPING'))).
      { intros M' A' TYPING' IN NF ANCHOR'. eapply IH; [now apply spine_argument_height | exact NF | exact ANCHOR']. }
      obtain [M' NF EQUAL RIGID' ANCHORS] with TYPED NORMAL RIGID ARGUMENTS by normalise_rigid_anchor_instance.
      eapply normal_anchor_normalise with (M' := M'); [ | now apply ANCHORS | exact EQUAL].
      now econs 1.
    + destruct M as [x | M M' | x A' M | [c | X'']]; try discriminate.
      * destruct (spine M) as [M'' Ms] eqn: SPINE.
        unfold rigid_atomb in RIGID. simpl in RIGID. rewrite SPINE in RIGID.
        destruct M'' as [x | M'' M''' | x A' M'' | [c | X'']]; try discriminate.
        { rewrite <- accessible_metas_spec in ANCHOR. simpl in ANCHOR. rewrite SPINE in ANCHOR. contradiction. }
        { rewrite <- accessible_metas_spec in ANCHOR. simpl in ANCHOR. rewrite SPINE in ANCHOR. contradiction. }
        { assert (SPINE' : spine (App_trm M M') = (@Con_trm extended_language (flexible X''), Ms ++ [M'])).
          { simpl. now rewrite SPINE. }
          rewrite accessible_anchor_flexible_iff with (X' := X'') (Ms := Ms ++ [M']) in ANCHOR by exact SPINE'.
          destruct ANCHOR as (EQ & PATTERN). subst X''.
          eapply ROOTS; [exact NORMAL_FULL | exact SPINE' | exact PATTERN].
        }
      * inv NORMAL.
      * assert (SPINE : spine (@Con_trm extended_language (flexible X'')) = (@Con_trm extended_language (flexible X''), [])) by reflexivity.
        rewrite accessible_anchor_flexible_iff with (X' := X'') (Ms := []) in ANCHOR by exact SPINE.
        destruct ANCHOR as (EQ & PATTERN). subst X''.
        eapply ROOTS; [exact NORMAL_FULL | exact SPINE | exact PATTERN].
  - rewrite accessible_anchor_lam_iff in ANCHOR.
    obtain [BODY_TYPING] with NORMAL by typNf_Typing.
    set (M' := NbE (_instantiate_closed sigma M) (_instantiate_closed_typing sigma ((x, A) :: Gamma) M A' TYPED BODY_TYPING)).
    eapply normal_anchor_normalise with (M' := Lam_trm x A M').
    + econs 2. apply NbE_typNf.
    + econs 2. unfold M'. eapply IH; [ | exact NORMAL | exact ANCHOR]. simpl. lia.
    + simpl. apply @equality_Lam_same with (L := extended_language). apply NbE_sound.
Qed.

Lemma accessible_anchor_instantiate_fixed (sigma : assignment) (Gamma : context) (M : term) (X : meta) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (NORMAL : typNf Gamma M A)
  (ANCHOR : accessible_anchor Gamma X M)
  (FIXED : @equality extended_language (meta_context X) (sigma X) (identity_assignment X) (meta_type X))
  : accessible_anchor Gamma X (NbE (_instantiate_closed sigma M) (_instantiate_closed_typing sigma Gamma M A TYPED TYPING)).
Proof.
  eapply accessible_anchor_instantiate_lift; [exact NORMAL | exact ANCHOR | ].
  intros Gamma' M' Ms A' TYPING' NORMAL' SPINE PATTERN.
  eapply root_anchor_instantiate_fixed; [exact NORMAL' | exact SPINE | exact PATTERN | exact FIXED].
Qed.

Lemma accessible_anchor_single_assignment_other (Gamma : context) (M : term) (X : meta) (X' : meta) (M' : term) (A : term_type)
  (IMAGE_TYPING : @Typing extended_language (meta_context X') M' (meta_type X'))
  (TYPING : Typing Gamma M A)
  (NORMAL : typNf Gamma M A)
  (ANCHOR : accessible_anchor Gamma X M)
  (DIFFERENT : (X ≠ X')%type)
  : accessible_anchor Gamma X (NbE (_instantiate_closed (single_assignment X' M') M) (_instantiate_closed_typing (single_assignment X' M') Gamma M A (single_assignment_typed X' M' IMAGE_TYPING) TYPING)).
Proof.
  eapply accessible_anchor_instantiate_fixed; [exact NORMAL | exact ANCHOR | ].
  unfold single_assignment. rewrite assignment_update_other by exact DIFFERENT.
  econs 1. apply identity_assignment_typed.
Qed.

Lemma anchor_spine_convertible_arguments (Gamma : context) (Ms : list term) (Ms' : list term) (xs : list name)
  (VARIABLES : Forall2 (fun M : term => fun x : name => In x (map fst Gamma) /\ convertible Gamma M (Var_trm x)) Ms xs)
  (EQUALS : Forall2 (convertible Gamma) Ms Ms')
  : Forall2 (fun M : term => fun x : name => In x (map fst Gamma) /\ convertible Gamma M (Var_trm x)) Ms' xs.
Proof.
  revert Ms' EQUALS. induction VARIABLES; intros Ms' EQUALS; inv EQUALS; econs.
  - destruct H as (IN & EQUAL). split; [exact IN | ].
    eapply convertible_transitive; [ | exact EQUAL].
    now apply convertible_symmetric.
  - now apply IHVARIABLES.
Qed.

Lemma root_anchor_normalise (Gamma : context) (M : term) (X : meta) (Ms : list term) (A : term_type)
  (TYPING : Typing Gamma M A)
  (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
  (PATTERN : anchor_spine Gamma X Ms)
  : accessible_anchor Gamma X (NbE M TYPING).
Proof.
  destruct PATTERN as [xs VARIABLES DISTINCT ARITY].
  pose proof (spine_reconstruct M) as RECONSTRUCT.
  rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
  assert (TYPING_APPS : Typing Gamma (apps (@Con_trm extended_language (flexible X)) Ms) A) by now rewrite RECONSTRUCT.
  obtain [A' HEAD ARGUMENTS] with TYPING_APPS by typing_apps.
  obtain TYPE with HEAD by Typing_encode. change (A' = meta_signature X) in TYPE. subst A'.
  assert (ARITY' : type_arity (meta_signature X) = length Ms + type_arity A).
  { now apply spine_typing_arity with (Gamma := Gamma). }
  obtain LEN with VARIABLES by Forall2_length.
  assert (ZERO : type_arity A = 0) by lia.
  assert (BASIC : typ_ord A = 0) by now destruct A; simpl in *; lia.
  obtain [Ms' NORMAL EQUALS] with ARGUMENTS by normalise_arguments.
  eapply normal_anchor_normalise with (M' := apps (@Con_trm extended_language (flexible X)) Ms').
  - econs 1; [ | exact BASIC].
    eapply spine_normal_neutral; [exact NORMAL | ]. econs 3. reflexivity.
  - eapply accessible_anchor_here with (Ms := Ms').
    + rewrite spine_apps. reflexivity.
    + eapply anchor_spine_intro with (xs := xs); [ | exact DISTINCT | exact ARITY].
      now apply anchor_spine_convertible_arguments with (Ms := Ms).
  - rewrite <- RECONSTRUCT. eapply spine_typing_convertible_congr; [exact ARGUMENTS | exact EQUALS | ].
    econs 1. econs 4.
Qed.

Lemma anchor_normalise_from_root_result (Gamma : context) (M : term) (M' : term) (X : meta) (Ms : list term) (A : term_type)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (SPINE : spine M' = (@Con_trm extended_language (flexible X), Ms))
  (PATTERN : anchor_spine Gamma X Ms)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : accessible_anchor Gamma X (NbE M TYPING).
Proof.
  assert (ANCHOR : accessible_anchor Gamma X (NbE M' TYPING')) by now apply root_anchor_normalise with (Ms := Ms).
  eapply accessible_anchor_alpha; [exact ANCHOR | ]. symmetry. now apply NbE_complete.
Qed.

End FIXED_ANCHORS.

Section RESIDUAL_COVERAGE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Definition anchor_coverage (Es : problem) : Prop :=
  forall X : meta, In X (problem_metas Es) -> problem_anchor Es X.

Lemma problem_anchor_instantiate_fixed (Es : problem) (sigma : assignment) (X : meta)
  (TYPED : assignment_typed sigma)
  (NORMAL : Forall equation_normal Es)
  (ANCHOR : problem_anchor Es X)
  (FIXED : @equality extended_language (meta_context X) (sigma X) (identity_assignment X) (meta_type X))
  : problem_anchor (_instantiate_closed_problem sigma TYPED Es) X.
Proof.
  destruct ANCHOR as [E IN ANCHOR]. rewrite Forall_forall in NORMAL.
  obtain [NF NF'] with IN by NORMAL.
  eapply problem_anchor_intro with (E := normalise_equation (_instantiate_closed_equation sigma TYPED E)).
  - unfold _instantiate_closed_problem. rewrite in_map_iff. exists E. now split.
  - simpl. pose (TYPING := E.(equation_lhs_typing)).
    obtain ANCHOR' with TYPED TYPING NF ANCHOR FIXED by accessible_anchor_instantiate_fixed.
    eapply accessible_anchor_alpha; [exact ANCHOR' | ]. symmetry. apply semantic_normalise_alpha.
Qed.

Lemma binding_other_anchor_survives (E : eqn) (Es : problem) (sigma : assignment) (X : meta) (X' : meta) (Ms : list term)
  (TYPED : assignment_typed sigma)
  (NORMAL : Forall equation_normal Es)
  (ANCHOR : problem_anchor (E :: Es) X')
  (SPINE : spine E.(equation_lhs) = (@Con_trm extended_language (flexible X), Ms))
  (DIFFERENT : (X' ≠ X)%type)
  (FIXED : @equality extended_language (meta_context X') (sigma X') (identity_assignment X') (meta_type X'))
  : problem_anchor (_instantiate_closed_problem sigma TYPED Es) X'.
Proof.
  destruct ANCHOR as [E' IN ANCHOR]. destruct IN as [EQ | IN].
  - subst E'. exfalso. eapply flexible_spine_blocks_other_metas; [exact SPINE | exact DIFFERENT | exact ANCHOR].
  - apply problem_anchor_instantiate_fixed; [exact NORMAL | | exact FIXED].
    eapply problem_anchor_intro; [exact IN | exact ANCHOR].
Qed.

(** The support premises are precisely the obligations discharged by a ground
    binding: it introduces no metavariables and removes the bound metavariable.
    They do not assume anchor preservation in the residual problem. *)

Lemma binding_anchor_coverage (E : eqn) (Es : problem) (sigma : assignment) (X : meta) (Ms : list term)
  (TYPED : assignment_typed sigma)
  (NORMAL : Forall equation_normal Es)
  (COVERAGE : anchor_coverage (E :: Es))
  (SPINE : spine E.(equation_lhs) = (@Con_trm extended_language (flexible X), Ms))
  (FIXED : forall X' : meta, (X' ≠ X)%type -> @equality extended_language (meta_context X') (sigma X') (identity_assignment X') (meta_type X'))
  (SUPPORT : incl (problem_metas (_instantiate_closed_problem sigma TYPED Es)) (problem_metas (E :: Es)))
  (ELIMINATED : ~ In X (problem_metas (_instantiate_closed_problem sigma TYPED Es)))
  : anchor_coverage (_instantiate_closed_problem sigma TYPED Es).
Proof.
  intros X' IN. assert (DIFFERENT : (X' ≠ X)%type) by now intros EQ; subst X'.
  obtain IN' with IN by SUPPORT. obtain ANCHOR with IN' by COVERAGE.
  eapply binding_other_anchor_survives; [exact NORMAL | exact ANCHOR | exact SPINE | exact DIFFERENT | now apply FIXED].
Qed.

Lemma single_binding_anchor_coverage (E : eqn) (Es : problem) (X : meta) (M : term) (Ms : list term)
  (IMAGE_TYPING : @Typing extended_language (meta_context X) M (meta_type X))
  (NORMAL : Forall equation_normal Es)
  (COVERAGE : anchor_coverage (E :: Es))
  (SPINE : spine E.(equation_lhs) = (@Con_trm extended_language (flexible X), Ms))
  (SUPPORT : incl (problem_metas (_instantiate_closed_problem (single_assignment X M) (single_assignment_typed X M IMAGE_TYPING) Es)) (problem_metas (E :: Es)))
  (ELIMINATED : ~ In X (problem_metas (_instantiate_closed_problem (single_assignment X M) (single_assignment_typed X M IMAGE_TYPING) Es)))
  : anchor_coverage (_instantiate_closed_problem (single_assignment X M) (single_assignment_typed X M IMAGE_TYPING) Es).
Proof.
  eapply binding_anchor_coverage; [exact NORMAL | exact COVERAGE | exact SPINE | | exact SUPPORT | exact ELIMINATED].
  intros X' DIFFERENT. unfold single_assignment. rewrite assignment_update_other by exact DIFFERENT.
  econs 1. apply identity_assignment_typed.
Qed.

Lemma problem_anchor_instantiate_lift (Es : problem) (sigma : assignment) (X : meta) (X' : meta)
  (TYPED : assignment_typed sigma)
  (NORMAL : Forall equation_normal Es)
  (ANCHOR : problem_anchor Es X)
  (ROOTS : root_anchor_lift sigma TYPED X X')
  : problem_anchor (_instantiate_closed_problem sigma TYPED Es) X'.
Proof.
  destruct ANCHOR as [E IN ANCHOR]. rewrite Forall_forall in NORMAL.
  obtain [NF NF'] with IN by NORMAL.
  eapply problem_anchor_intro with (E := normalise_equation (_instantiate_closed_equation sigma TYPED E)).
  - unfold _instantiate_closed_problem. rewrite in_map_iff. exists E. now split.
  - simpl. pose (TYPING := E.(equation_lhs_typing)).
    obtain ANCHOR' with TYPED TYPING NF ANCHOR ROOTS by accessible_anchor_instantiate_lift.
    eapply accessible_anchor_alpha; [exact ANCHOR' | ]. symmetry. apply semantic_normalise_alpha.
Qed.

(** A pruning step retains the constraints while replacing X by X'. Its local
    beta law must map every pattern occurrence of X to a pattern occurrence of
    X'; anchor_normalise_from_root_result supplies that last normalization
    step. The support condition excludes all other new metavariables. *)

Lemma pruning_anchor_coverage (Es : problem) (sigma : assignment) (X : meta) (X' : meta)
  (TYPED : assignment_typed sigma)
  (NORMAL : Forall equation_normal Es)
  (COVERAGE : anchor_coverage Es)
  (BOUND : In X (problem_metas Es))
  (FIXED : forall X'' : meta, (X'' ≠ X)%type -> @equality extended_language (meta_context X'') (sigma X'') (identity_assignment X'') (meta_type X''))
  (ROOTS : root_anchor_lift sigma TYPED X X')
  (SUPPORT : forall X'' : meta, In X'' (problem_metas (_instantiate_closed_problem sigma TYPED Es)) -> (In X'' (problem_metas Es) /\ (X'' ≠ X)%type) \/ X'' = X')
  : anchor_coverage (_instantiate_closed_problem sigma TYPED Es).
Proof.
  intros X'' IN. obtain [(IN' & DIFFERENT) | EQ] with IN by SUPPORT.
  - obtain ANCHOR with IN' by COVERAGE.
    apply problem_anchor_instantiate_fixed; [exact NORMAL | exact ANCHOR | now apply FIXED].
  - subst X''. obtain ANCHOR with BOUND by COVERAGE.
    eapply problem_anchor_instantiate_lift; [exact NORMAL | exact ANCHOR | exact ROOTS].
Qed.

End RESIDUAL_COVERAGE.

Section SUPPORT.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation term := (trm extended_language).

Definition fresh_meta (n : nat) (X : meta) : meta :=
  (n + fst X, snd X).

Definition fresh_assignment (n : nat) : assignment :=
  fun X : meta => identity_assignment (fresh_meta n X).

Corollary fresh_assignment_typed (n : nat)
  : assignment_typed (fresh_assignment n).
Proof.
  intros X. exact (identity_assignment_typed (fresh_meta n X)).
Defined.

Lemma fresh_assignment_support (n : nat) (M : term) (X : meta)
  (IN : In X (metas (_instantiate_closed (fresh_assignment n) M)))
  : n <= fst X.
Proof.
  rewrite _metas_instantiate_closed in IN. destruct IN as (X' & IN & IN').
  unfold fresh_assignment in IN'. rewrite metas_identity_assignment in IN'.
  destruct IN' as [EQ | IN']; [subst X | contradiction]. unfold fresh_meta. simpl. lia.
Qed.

End SUPPORT.

Section GROUND_IMAGES.

Context {L : language}.

#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).

Lemma anchored_solution_image_ground (Es : problem) (sigma : assignment) (X : meta)
  (TYPED : assignment_typed sigma)
  (MATCHING : matching_problem Es)
  (ANCHORED : anchored Es)
  (SOLVES : solves sigma Es)
  (IN : In X (normalised_support Es))
  : metas (NbE (sigma X) (TYPED X)) = [].
Proof.
  set (n := S (maxs (map fst (metas (sigma X))))).
  set (sigma' := assignment_compose (fresh_assignment n) sigma).
  assert (TYPED' : assignment_typed sigma').
  { apply assignment_compose_typed; [apply fresh_assignment_typed | exact TYPED]. }
  assert (SOLVES' : solves sigma' Es).
  { apply solves_compose; [apply fresh_assignment_typed | exact SOLVES]. }
  assert (ALPHA : alpha_equiv (NbE (sigma X) (TYPED X)) (NbE (sigma' X) (TYPED' X))).
  { eapply anchored_matching_images_NbE_unique; [exact MATCHING | exact ANCHORED | exact SOLVES | exact SOLVES' | exact IN]. }
  obtain SUPPORT_EQ with ALPHA by metas_alpha.
  destruct (metas (NbE (sigma X) (TYPED X))) as [ | X' Xs] eqn: SUPPORT; [reflexivity | ].
  assert (IN' : In X' (metas (NbE (sigma X) (TYPED X)))) by now rewrite SUPPORT; left.
  obtain RAW_IN with IN' by NbE_metas.
  assert (BOUND : fst X' <= maxs (map fst (metas (sigma X)))).
  { apply in_maxs_ge. now apply in_map. }
  assert (IN'' : In X' (metas (NbE (sigma' X) (TYPED' X)))) by now rewrite <- SUPPORT_EQ; left.
  obtain RAW_IN' with IN'' by NbE_metas.
  unfold sigma', assignment_compose in RAW_IN'.
  obtain FRESH_BOUND with RAW_IN' by fresh_assignment_support.
  unfold n in FRESH_BOUND. lia.
Qed.

End GROUND_IMAGES.

Section TELESCOPE_RENAMING.

Context {L : language}.

Definition context_rename (Psi : ctx L) (xs : list name) (x : name) : name :=
  maybe x id (L.lookup x (combine (map fst Psi) xs)).

Lemma context_subst_rename (Psi : ctx L) (xs : list name) (x : name)
  : context_subst Psi (map (@Var_trm L) xs) x = Var_trm (context_rename Psi xs x).
Proof.
  revert xs. induction Psi as [ | [x' A] Psi IH]; intros [ | x'' xs]; simpl; try reflexivity.
  rewrite context_subst_cons. unfold cons_subst, context_rename. simpl.
  destruct (B.decide (x = x')); [reflexivity | exact (IH xs)].
Qed.

Lemma context_rename_variables (Psi : ctx L) (xs : list name)
  (NO_DUP : NoDup (map fst Psi))
  (LEN : length Psi = length xs)
  : map (context_rename Psi xs) (map fst Psi) = xs.
Proof.
  assert (LEN' : length Psi = length (map (@Var_trm L) xs)) by now rewrite length_map.
  obtain EQ with NO_DUP LEN' by context_subst_variables.
  eapply L.list_map_inj with (f := @Var_trm L).
  { intros x x' SAME. congruence. }
  rewrite map_map. rewrite <- EQ. apply map_ext. intros x. symmetry. apply context_subst_rename.
Qed.

Lemma context_rename_injective (Psi : ctx L) (xs : list name)
  (NO_DUP : NoDup (map fst Psi))
  (NO_DUP' : NoDup xs)
  (LEN : length Psi = length xs)
  : forall x : name, forall x' : name, In x (map fst Psi) -> In x' (map fst Psi) -> context_rename Psi xs x = context_rename Psi xs x' -> x = x'.
Proof.
  intros x x' IN IN' EQ.
  assert (DISTINCT : NoDup (map (context_rename Psi xs) (map fst Psi))).
  { rewrite context_rename_variables by assumption. exact NO_DUP'. }
  obtain (i & INDEX) with IN by In_nth_error.
  obtain (i' & INDEX') with IN' by In_nth_error.
  assert (INDEX'' : nth_error (map (context_rename Psi xs) (map fst Psi)) i = Some (context_rename Psi xs x)).
  { rewrite nth_error_map, INDEX. reflexivity. }
  assert (INDEX''' : nth_error (map (context_rename Psi xs) (map fst Psi)) i' = Some (context_rename Psi xs x')).
  { rewrite nth_error_map, INDEX'. reflexivity. }
  assert (BOUND : i < length (map (context_rename Psi xs) (map fst Psi))) by now rewrite <- nth_error_Some, INDEX''.
  rewrite NoDup_nth_error in DISTINCT.
  assert (SAME : i = i').
  { apply DISTINCT; [exact BOUND | ]. now rewrite INDEX'', INDEX''', EQ. }
  subst i'. congruence.
Qed.

Lemma lookup_context_lookup_back (Gamma : ctx L) (xs : list name) (Psi : ctx L) (x : name) (A : typ L)
  (FOUND : lookup_context Gamma xs = Some Psi)
  (NO_DUP : NoDup (map fst Psi))
  (IN : In x (map fst Psi))
  (LOOKUP : Lookup x A Gamma)
  : Lookup x A Psi.
Proof.
  apply LookupProp_to_Lookup.
  rewrite in_map_iff in IN. destruct IN as ([x' A'] & EQ & IN). simpl in EQ. subst x'.
  obtain LOOKUP' with FOUND IN by lookup_context_lookups.
  obtain EQ with LOOKUP LOOKUP' by Lookup_unique. subst A'.
  rewrite LookupProp_nodup by exact NO_DUP. exact IN.
Defined.

End TELESCOPE_RENAMING.

Section RESTRICTION_BETA.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation type_arity := (type_arity (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Variant restriction_root_result (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (M : term) (A : term_type) : Prop :=
  | restriction_root_result_intro (xs'' : list name)
    (DISTINCT : NoDup xs'')
    (LENGTH : length xs'' = length xs')
    (SUBSET : incl xs'' xs)
    (EQUAL : Gamma ⊢ M = apps (@Con_trm extended_language (flexible X)) (map (@Var_trm extended_language) xs'') ⦂ A).

Lemma restriction_image_beta (Gamma : context) (Gamma' : context) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (xs'' : list name) (M : term) (A : term_type)
  (TYPE : abstract_type Gamma xs A = Some (meta_signature X))
  (TYPE' : abstract_type Gamma xs' A = Some (meta_signature X'))
  (TYPE'' : abstract_type Gamma' xs'' A = Some (meta_signature X))
  (DISTINCT : NoDup xs)
  (DISTINCT' : NoDup xs')
  (DISTINCT'' : NoDup xs'')
  (SUBSET : incl xs' xs)
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) = Some M)
  : restriction_root_result Gamma' X' xs'' xs' (apps M (map (@Var_trm extended_language) xs'')) A.
Proof.
  obtain ARGUMENTS with TYPE'' by abstract_type_spine_typing.
  obtain ARGUMENTS' with TYPE' by abstract_type_spine_typing.
  assert (BODY : Typing Gamma (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) A).
  { eapply spine_typing_apps; [exact ARGUMENTS' | exact (@Con_typ extended_language Gamma (flexible X'))]. }
  unfold abstract_names in ABSTRACT. unfold abstract_type in TYPE.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. injection TYPE as TYPE.
  obtain NAMES with FOUND by lookup_context_names.
  assert (NO_DUP : NoDup (map fst Psi)) by now rewrite NAMES.
  assert (LENGTH : length Psi = length xs'').
  { obtain ARITY with ARGUMENTS by spine_typing_arity.
    rewrite <- TYPE, type_arity_arrows, !length_map in ARITY.
    change (length Psi + type_arity A = length xs'' + type_arity A) in ARITY. lia.
  }
  assert (BODY' : Typing Psi (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) A).
  { eapply Typing_context_invariance; [exact BODY | ].
    intros x A' FREE LOOKUP. eapply lookup_context_lookup_back; [exact FOUND | exact NO_DUP | | exact LOOKUP].
    rewrite NAMES. apply SUBSET. rewrite apps_variables_free in FREE.
    destruct FREE as [FREE | IN]; [discriminate | exact IN].
  }
  assert (LEN : length Psi = length (map (@Var_trm extended_language) xs'')) by now rewrite length_map.
  rewrite <- TYPE in ARGUMENTS.
  obtain (_ & TYPED) with ARGUMENTS LEN by spine_typing_context.
  obtain BETA with NO_DUP BODY' TYPED by lams_beta.
  rewrite subst_apps, !map_map in BETA.
  change (Gamma' ⊢ apps (lams Psi (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs'))) (map (@Var_trm extended_language) xs'') = apps (@Con_trm extended_language (flexible X')) (map (fun x : name => context_subst Psi (map (@Var_trm extended_language) xs'') x) xs') ⦂ A) in BETA.
  eapply restriction_root_result_intro with (xs'' := map (context_rename Psi xs'') xs').
  - eapply NoDup_map_inj; [exact DISTINCT' | ].
    intros x x' IN IN' EQ. eapply context_rename_injective with (Psi := Psi) (xs := xs''); [exact NO_DUP | exact DISTINCT'' | exact LENGTH | | | exact EQ].
    + rewrite NAMES. now apply SUBSET.
    + rewrite NAMES. now apply SUBSET.
  - apply length_map.
  - intros x IN. rewrite in_map_iff in IN. destruct IN as (x' & <- & IN).
    rewrite <- context_rename_variables with (Psi := Psi) by assumption. apply in_map. rewrite NAMES. now apply SUBSET.
  - rewrite map_map. replace (map (fun x : name => Var_trm (context_rename Psi xs'' x)) xs') with (map (fun x : name => context_subst Psi (map (@Var_trm extended_language) xs'') x) xs').
    + exact BETA.
    + apply map_ext. intros x. apply context_subst_rename.
Qed.

Lemma restriction_anchor_evaluate (Gamma : context) (Gamma' : context) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (xs'' : list name) (M : term) (M' : term) (A : term_type)
  (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
  (TYPE' : abstract_type Gamma xs' (type_result (meta_signature X)) = Some (meta_signature X'))
  (DISTINCT : NoDup xs)
  (DISTINCT' : NoDup xs')
  (SUBSET : incl xs' xs)
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) = Some M)
  (VIEW : flexible_view Gamma' M' = Some (X, xs''))
  (TYPING : Typing Gamma' M' A)
  : restriction_root_result Gamma' X' xs'' xs' (_instantiate_closed (single_assignment X (_binding_image X M)) M') A.
Proof.
  obtain RESULT with VIEW TYPING by flexible_view_result_type. subst A.
  obtain [Ms SPINE VARIABLES DISTINCT'' ARITY] with VIEW by flexible_view_sound.
  obtain TYPE'' with VIEW TYPING by flexible_view_type.
  obtain CLOSED with TYPE TYPE' SUBSET ABSTRACT by restriction_image_typed.
  pose proof (_binding_image_single_typed X M CLOSED) as TYPED.
  obtain EQUAL with TYPED VIEW TYPING by _closed_instantiated_flexible_spine.
  unfold single_assignment in EQUAL. rewrite assignment_update_same in EQUAL.
  obtain [xs''' DISTINCT''' LENGTH SUBSET' BETA] with TYPE TYPE' TYPE'' DISTINCT DISTINCT' DISTINCT'' SUBSET ABSTRACT by restriction_image_beta.
  eapply restriction_root_result_intro with (xs'' := xs'''); [exact DISTINCT''' | exact LENGTH | exact SUBSET' | ].
  eapply equality_transitive; [exact EQUAL | ].
  apply _binding_image_evaluate; [exact CLOSED | exact BETA].
Qed.

Lemma restriction_root_anchor_lift (Gamma : context) (X : meta) (X' : meta) (xs : list name) (xs' : list name) (M : term)
  (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
  (TYPE' : abstract_type Gamma xs' (type_result (meta_signature X)) = Some (meta_signature X'))
  (DISTINCT : NoDup xs)
  (DISTINCT' : NoDup xs')
  (SUBSET : incl xs' xs)
  (ABSTRACT : abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) = Some M)
  (TYPED : assignment_typed (single_assignment X (_binding_image X M)))
  : root_anchor_lift (single_assignment X (_binding_image X M)) TYPED X X'.
Proof.
  intros Gamma' M' Ms A TYPING NORMAL SPINE [xs'' VARIABLES DISTINCT'' ARITY].
  assert (VIEW : flexible_view Gamma' M' = Some (X, xs'')).
  { unfold flexible_view. rewrite SPINE.
    assert (ARGS : eta_variables Gamma' (context_names Gamma') Ms = Some xs'').
    { rewrite eta_variables_spec. exact VARIABLES. }
    rewrite ARGS. simpl.
    assert (CHECK : distinct_names xs'' && Nat.eqb (length xs'') (type_arity (meta_signature X)) = true).
    { rewrite andb_true_iff, distinct_names_iff, Nat.eqb_eq. now split. }
    now rewrite CHECK.
  }
  obtain [xs''' DISTINCT''' LENGTH SUBSET' EQUAL] with TYPE TYPE' DISTINCT DISTINCT' SUBSET ABSTRACT VIEW TYPING by restriction_anchor_evaluate.
  obtain (_ & [TYPING']) with EQUAL by equality_typing.
  eapply anchor_normalise_from_root_result with (M' := apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs''')).
  - exact TYPING'.
  - rewrite spine_apps. reflexivity.
  - eapply anchor_spine_intro with (xs := xs'''); [ | exact DISTINCT''' | ].
    + obtain [A' HEAD ARGUMENTS] with TYPING' by typing_apps.
      assert (ARGS : Forall (fun x : name => exists A'' : term_type, inhabited (Typing Gamma' (Var_trm x) A'')) xs''').
      { clear HEAD. induction xs''' as [ | x xs''' IH] in A', ARGUMENTS |- *; inv ARGUMENTS; econs.
        - exists A0. now econs.
        - now apply IH with (A' := A'0).
      }
      clear ARGUMENTS HEAD TYPING' EQUAL SUBSET' LENGTH DISTINCT''' TYPING.
      induction ARGS; simpl; econs; [ | exact IHARGS].
      destruct H as (A'' & [T]). split.
      * eapply typing_free_names; [exact T | ]. simpl. rewrite eqb_spec. reflexivity.
      * econs; [exact T | exact T | ]. econs 1. exact T.
    + obtain ARITY' with TYPE' by abstract_type_arity.
      rewrite type_result_arity in ARITY'. lia.
  - exact EQUAL.
Qed.

End RESTRICTION_BETA.

Section GROUND_MATCHING.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma _instantiate_closed_ground (sigma : assignment) (M : term)
  (GROUND : metas M = [])
  : _instantiate_closed sigma M = M.
Proof.
  obtain (M' & OBS) with GROUND by unembed_complete.
  obtain EQ with OBS by embed_unembed. rewrite <- EQ. apply _instantiate_closed_embed.
Qed.

Lemma ground_flexible_view (Gamma : context) (M : term)
  (GROUND : metas M = [])
  : flexible_view Gamma M = None.
Proof.
  destruct (flexible_view Gamma M) as [[X xs] | ] eqn: VIEW; [ | reflexivity].
  obtain IN with VIEW by flexible_view_meta. rewrite GROUND in IN. contradiction.
Qed.

Lemma ground_prune_scan (Gamma : context) (M : term) (A : term_type) (xs : list name) (Gamma' : context) (X : meta) (xs' : list name) (xs'' : list name)
  (TYPING : Typing Gamma M A)
  (GROUND : metas M = [])
  : prune_scan M Gamma xs ≠ pruning_restrict Gamma' X xs' xs''.
Proof.
  intros SCAN. obtain [TYPE DISTINCT SUBSET OCCURS] with TYPING SCAN by prune_scan_restrict_info.
  rewrite GROUND in OCCURS. contradiction.
Qed.

Variant matching_head_step (s : kernel_state) (E : eqn) (Es : problem) (s' : kernel_state) : Prop :=
  | matching_head_rigid
    (STEP : solve_rigid s E Es = kernel_next s')
  | matching_head_binding (X : meta) (xs : list name)
    (VIEW : flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs))
    (SCOPE : forall x : name, is_free_in x E.(equation_rhs) = true -> In x xs)
    (STEP : bind_meta s E.(equation_context) X xs E.(equation_rhs) Es = kernel_next s').

Lemma solve_heads_matching_step (s : kernel_state) (E : eqn) (Es : problem) (s' : kernel_state)
  (NORMAL : equation_normal E)
  (GROUND : metas E.(equation_rhs) = [])
  (STEP : solve_heads s E Es = kernel_next s')
  : matching_head_step s E Es s'.
Proof.
  assert (VIEW' : flexible_view E.(equation_context) E.(equation_rhs) = None) by now apply ground_flexible_view.
  unfold solve_heads in STEP. rewrite VIEW' in STEP.
  destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - unfold solve_flexible in STEP. rewrite VIEW', GROUND in STEP. simpl in STEP.
    destruct (prune_scan E.(equation_rhs) E.(equation_context) xs) as [ | Gamma X' xs' xs'' | reason] eqn: SCAN; [ | | discriminate].
    + eapply matching_head_binding; [exact VIEW | | exact STEP].
      destruct NORMAL as [NORMAL NORMAL']. eapply prune_scan_done_scope; [exact (or_intror NORMAL') | exact SCAN].
    + exfalso. eapply ground_prune_scan; [exact E.(equation_rhs_typing) | exact GROUND | exact SCAN].
  - now econs 1.
Qed.

Lemma _instantiate_closed_problem_ground_rhs (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  (GROUND : forall E : eqn, In E Es -> metas E.(equation_rhs) = [])
  : forall E : eqn, In E (_instantiate_closed_problem sigma TYPED Es) -> metas E.(equation_rhs) = [].
Proof.
  intros E IN. unfold _instantiate_closed_problem in IN. rewrite in_map_iff in IN.
  destruct IN as (E' & <- & IN). simpl.
  assert (EMPTY : metas (_instantiate_closed sigma E'.(equation_rhs)) = []).
  { rewrite _instantiate_closed_ground by now apply GROUND. now apply GROUND. }
  now apply semantic_normalise_ground.
Qed.

End GROUND_MATCHING.

Section STATE_ANCHORS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Variant state_anchored (s : kernel_state) : Prop :=
  | state_anchored_intro
    (MATCHING : forall E : eqn, In E (kernel_constraints s) -> metas E.(equation_rhs) = [])
    (COVERAGE : anchor_coverage (kernel_constraints s))
    (POSTPONED : forall E : eqn, In E s.(postponed_equations) -> equation_equalb E = false /\ equation_readyb E = false).

Lemma initial_state_anchored (Es : problem)
  (MATCHING : matching_problem Es)
  (ANCHORED : anchored Es)
  : state_anchored (initial_state Es).
Proof.
  econs; rewrite ?kernel_constraints_initial.
  - exact MATCHING.
  - exact ANCHORED.
  - intros E IN. contradiction.
Qed.

Lemma postpone_equation_anchored (s : kernel_state) (E : eqn) (Es : problem)
  (ANCHORED : state_anchored s)
  (PENDING : s.(pending_equations) = E :: Es)
  (EQUAL : equation_equalb E = false)
  (READY : equation_readyb E = false)
  : state_anchored (postpone_equation s E Es).
Proof.
  destruct ANCHORED as [MATCHING COVERAGE POSTPONED]. econs; simpl.
  - intros E' IN. apply MATCHING. now rewrite <- kernel_postponed_members with (E := E) (Es := Es).
  - intros X IN. assert (IN' : In X (problem_metas (kernel_constraints s))).
    { unfold problem_metas in IN |- *. rewrite in_flat_map in IN |- *.
      destruct IN as (E' & IN & META). exists E'. split; [ | exact META].
      now rewrite <- kernel_postponed_members with (E := E) (Es := Es).
    }
    obtain [E' MEMBER ANCHOR] with IN' by COVERAGE. eapply problem_anchor_intro; [ | exact ANCHOR].
    now rewrite kernel_postponed_members with (E := E) (Es := Es).
  - intros E' [<- | IN]; [now split | now apply POSTPONED].
Qed.

Lemma replace_equation_anchored (s : kernel_state) (E : eqn) (Es : problem) (Es' : problem)
  (ANCHORED : state_anchored s)
  (PENDING : s.(pending_equations) = E :: Es)
  (MATCHING : forall E' : eqn, In E' Es' -> metas E'.(equation_rhs) = [])
  (SUPPORT : incl (problem_metas Es') (metas E.(equation_lhs) ++ metas E.(equation_rhs)))
  (ANCHORS : forall X : meta, accessible_anchor E.(equation_context) X E.(equation_lhs) -> problem_anchor Es' X)
  : state_anchored (replace_pending s (Es' ++ Es)).
Proof.
  destruct ANCHORED as [MATCHING' COVERAGE POSTPONED]. econs; simpl.
  - intros E' IN. unfold kernel_constraints in IN. simpl in IN. rewrite !in_app_iff in IN.
    destruct IN as [[IN | IN] | IN].
    + now apply MATCHING.
    + apply MATCHING'. unfold kernel_constraints. rewrite PENDING. simpl. right. apply in_or_app. now left.
    + apply MATCHING'. unfold kernel_constraints. rewrite PENDING. simpl. right. apply in_or_app. now right.
  - intros X IN. assert (IN' : In X (problem_metas (kernel_constraints s))).
    { unfold kernel_constraints in IN |- *. simpl in IN. rewrite PENDING.
      unfold problem_metas in IN |- *. rewrite !flat_map_app in IN. simpl.
      rewrite !in_app_iff in IN. destruct IN as [[IN | IN] | IN].
      - apply in_or_app. left. now apply SUPPORT.
      - apply in_or_app. right. rewrite flat_map_app. apply in_or_app. now left.
      - apply in_or_app. right. rewrite flat_map_app. apply in_or_app. now right.
    }
    obtain [E' MEMBER ANCHOR] with IN' by COVERAGE.
    unfold kernel_constraints in MEMBER. rewrite PENDING in MEMBER. simpl in MEMBER.
    destruct MEMBER as [<- | MEMBER].
    + obtain [E' MEMBER ANCHOR'] with ANCHOR by ANCHORS.
      eapply problem_anchor_intro; [ | exact ANCHOR'].
      unfold kernel_constraints. simpl. rewrite !in_app_iff. tauto.
    + eapply problem_anchor_intro; [ | exact ANCHOR].
      unfold kernel_constraints. simpl. rewrite !in_app_iff in MEMBER |- *. rewrite in_app_iff. tauto.
  - exact POSTPONED.
Qed.

Lemma single_ground_binding_support (X : meta) (M : term) (Es : problem)
  (GROUND : metas M = [])
  (TYPED : assignment_typed (single_assignment X M))
  : incl (problem_metas (_instantiate_closed_problem (single_assignment X M) TYPED Es)) (remove meta_hasEqDec X (problem_metas Es)).
Proof.
  apply _instantiate_closed_problem_support. intros X' IN X'' IMAGE.
  unfold single_assignment, assignment_update in IMAGE.
  destruct (meta_hasEqDec X' X) as [EQ | NE].
  - rewrite GROUND in IMAGE. contradiction.
  - rewrite metas_identity_assignment in IMAGE. destruct IMAGE as [<- | IMAGE]; [ | contradiction].
    now apply in_in_remove.
Qed.

Lemma bind_meta_anchored (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state) (X : meta) (xs : list name)
  (WELL_FORMED : state_well_formed Es s)
  (ANCHORED : state_anchored s)
  (PENDING : s.(pending_equations) = E :: Es')
  (VIEW : flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs))
  (SCOPE : forall x : name, is_free_in x E.(equation_rhs) = true -> In x xs)
  (STEP : bind_meta s E.(equation_context) X xs E.(equation_rhs) Es' = kernel_next s')
  : state_anchored s'.
Proof.
  unfold bind_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (abstract_names E.(equation_context) xs E.(equation_rhs)) as [M | ] eqn: ABSTRACT; [ | discriminate].
  pose proof (flexible_binding_typed E.(equation_context) E.(equation_lhs) E.(equation_rhs) X xs M E.(equation_type) E.(equation_lhs_typing) E.(equation_rhs_typing) VIEW ABSTRACT SCOPE) as T_BINDING.
  pose proof (_binding_image_typing X M T_BINDING) as T_IMAGE.
  pose proof (single_assignment_typed X (_binding_image X M) T_IMAGE) as TYPED.
  obtain (PENDING' & POSTPONED' & ACCUMULATED) with TYPED STEP by apply_assignment_requeues.
  destruct ANCHORED as [MATCHING COVERAGE POSTPONED].
  assert (GROUND : metas E.(equation_rhs) = []).
  { apply MATCHING. unfold kernel_constraints. rewrite PENDING. simpl. now left. }
  assert (IMAGE : metas (_binding_image X M) = []).
  { rewrite _binding_image_metas, abstract_names_metas with (Gamma := E.(equation_context)) (xs := xs) (M := E.(equation_rhs)) by exact ABSTRACT. exact GROUND. }
  assert (REST_NORMAL : Forall equation_normal (Es' ++ s.(postponed_equations))).
  { destruct WELL_FORMED as [_ NORMAL _ _ _ _]. unfold kernel_constraints in NORMAL. rewrite PENDING in NORMAL. now inv NORMAL. }
  pose proof (single_ground_binding_support X (_binding_image X M) (Es' ++ s.(postponed_equations)) IMAGE TYPED) as SUPPORT.
  econs; unfold kernel_constraints; rewrite ?PENDING', ?POSTPONED', ?app_nil_r.
  - apply _instantiate_closed_problem_ground_rhs. intros E' IN. apply MATCHING.
    unfold kernel_constraints. rewrite PENDING. simpl. now right.
  - change (anchor_coverage (_instantiate_closed_problem (single_assignment X (_binding_image X M)) TYPED (Es' ++ s.(postponed_equations)))).
    obtain [Ms SPINE VARIABLES DISTINCT ARITY] with VIEW by flexible_view_sound.
    eapply binding_anchor_coverage with (E := E) (X := X) (Ms := Ms); [exact REST_NORMAL | | | | | ].
    + unfold kernel_constraints in COVERAGE. rewrite PENDING in COVERAGE. exact COVERAGE.
    + exact SPINE.
    + intros X' DIFFERENT. unfold single_assignment. rewrite assignment_update_other by exact DIFFERENT. econs 1. apply identity_assignment_typed.
    + intros X' IN. obtain IN' with IN by SUPPORT. obtain (IN'' & NE) with IN' by in_remove.
      unfold problem_metas. simpl. apply in_or_app. now right.
    + intros IN. obtain IN' with IN by SUPPORT. obtain (IN'' & NE) with IN' by in_remove. contradiction.
  - intros E' IN. contradiction.
Qed.

Lemma state_anchored_pending_empty (Es : problem) (s : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (ANCHORED : state_anchored s)
  (PENDING : s.(pending_equations) = [])
  : s.(postponed_equations) = [].
Proof.
  destruct WELL_FORMED as [TYPED NORMAL DISTINCT FRESH SUPPORT SUPPORT'].
  destruct ANCHORED as [MATCHING COVERAGE POSTPONED].
  destruct s.(postponed_equations) as [ | E' Es'] eqn: POST; [reflexivity | ]. exfalso.
  assert (READY : exists E : eqn, In E (kernel_constraints s) /\ readyb E = true).
  { destruct (problem_metas (kernel_constraints s)) as [ | X Xs] eqn: METAS.
    - assert (IN : In E' (kernel_constraints s)) by now unfold kernel_constraints; rewrite PENDING, POST; left.
      exists E'. split; [exact IN | ].
      obtain (GROUND & GROUND') with METAS IN by equation_ground_from_problem_metas.
      apply normal_ground_ready; [ | exact GROUND | exact GROUND'].
      rewrite Forall_forall in NORMAL. now apply NORMAL.
    - assert (IN : In X (problem_metas (kernel_constraints s))) by now rewrite METAS; left.
      obtain [E MEMBER ANCHOR] with IN by COVERAGE. exists E. split; [exact MEMBER | ].
      apply normal_matching_anchor_ready with (X := X); [ | now apply MATCHING | exact ANCHOR].
      rewrite Forall_forall in NORMAL. now apply NORMAL.
  }
  destruct READY as (E & IN & READY). unfold kernel_constraints in IN. rewrite PENDING in IN. simpl in IN.
  rewrite POST in IN.
  obtain (EQUAL & BLOCKED) with IN by POSTPONED. unfold readyb in READY. rewrite EQUAL, BLOCKED in READY. discriminate.
Qed.

Lemma discard_equal_equation_anchored (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (ANCHORED : state_anchored s)
  (PENDING : s.(pending_equations) = E :: Es')
  (EQUAL : equation_equalb E = true)
  : state_anchored (replace_pending s Es').
Proof.
  assert (NORMAL : equation_normal E).
  { destruct WELL_FORMED as [_ NORMAL _ _ _ _]. unfold kernel_constraints in NORMAL. rewrite PENDING in NORMAL. now inv NORMAL. }
  assert (GROUND : metas E.(equation_rhs) = []).
  { destruct ANCHORED as [MATCHING _ _]. apply MATCHING. unfold kernel_constraints. rewrite PENDING. simpl. now left. }
  destruct NORMAL as [NORMAL NORMAL']. rewrite equation_equalb_spec in EQUAL. unfold equation_holds in EQUAL.
  rewrite typNf_equality_iff_alpha with (M_NF := NORMAL) (M_NF' := NORMAL') in EQUAL.
  change (state_anchored (replace_pending s ([] ++ Es'))).
  eapply replace_equation_anchored; [exact ANCHORED | exact PENDING | | | ].
  - intros E' IN. contradiction.
  - apply incl_nil_l.
  - intros X ANCHOR. obtain IN with ANCHOR by accessible_anchor_in_metas.
    rewrite metas_alpha with (M' := E.(equation_rhs)) in IN by exact EQUAL. rewrite GROUND in IN. contradiction.
Qed.

Lemma pair_equations_matching (Gamma : context) (Ms : list term) (Ms' : list term) (Es : problem)
  (PAIRS : pair_equations Gamma Ms Ms' = Some Es)
  (GROUND : flat_map metas Ms' = [])
  : forall E : eqn, In E Es -> metas E.(equation_rhs) = [].
Proof.
  revert Ms' Es PAIRS GROUND. induction Ms as [ | M Ms IH]; intros Ms' Es PAIRS GROUND E IN; destruct Ms' as [ | M' Ms']; simpl in PAIRS; try discriminate.
  - inv PAIRS. contradiction.
  - destruct (checked_equation Gamma M M') as [E' | ] eqn: CHECK; [ | discriminate].
    destruct (pair_equations Gamma Ms Ms') as [Es' | ] eqn: PAIRS'; [ | discriminate]. inv PAIRS.
    simpl in GROUND. obtain (GROUND'' & GROUND') with GROUND by app_eq_nil.
    destruct IN as [<- | IN].
    + obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields. rewrite RHS. exact GROUND''.
    + eapply IH; [exact PAIRS' | exact GROUND' | exact IN].
Qed.

Lemma pair_equations_lhs_member (Gamma : context) (Ms : list term) (Ms' : list term) (Es : problem) (M : term)
  (PAIRS : pair_equations Gamma Ms Ms' = Some Es)
  (IN : In M Ms)
  : exists E : eqn, In E Es /\ E.(equation_context) = Gamma /\ E.(equation_lhs) = M.
Proof.
  revert Ms' Es PAIRS IN. induction Ms as [ | M' Ms IH]; intros Ms' Es PAIRS IN; destruct Ms' as [ | M'' Ms']; simpl in PAIRS; try discriminate; [contradiction | ].
  destruct (checked_equation Gamma M' M'') as [E | ] eqn: CHECK; [ | discriminate].
  destruct (pair_equations Gamma Ms Ms') as [Es' | ] eqn: PAIRS'; [ | discriminate]. inv PAIRS.
  destruct IN as [<- | IN].
  - obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields. exists E. splits; [now left | exact CONTEXT | exact LHS].
  - obtain (E' & IN' & CONTEXT & LHS) with PAIRS' IN by IH. exists E'. splits; [now right | exact CONTEXT | exact LHS].
Qed.

Lemma solve_rigid_anchored (s : kernel_state) (E : eqn) (Es : problem) (s' : kernel_state)
  (ANCHORED : state_anchored s)
  (PENDING : s.(pending_equations) = E :: Es)
  (STEP : solve_rigid s E Es = kernel_next s')
  : state_anchored s'.
Proof.
  assert (GROUND : metas E.(equation_rhs) = []).
  { destruct ANCHORED as [MATCHING _ _]. apply MATCHING. unfold kernel_constraints. rewrite PENDING. simpl. now left. }
  unfold solve_rigid in STEP.
  destruct (spine E.(equation_lhs)) as [M Ms] eqn: SPINE.
  destruct (spine E.(equation_rhs)) as [M' Ms'] eqn: SPINE'.
  destruct (rigid_head_equal M M') eqn: EQUAL; [ | discriminate].
  destruct (pair_equations E.(equation_context) Ms Ms') as [Es' | ] eqn: PAIRS; [ | discriminate].
  inv STEP. obtain (EQ & ATOM) with EQUAL by rigid_head_equal_sound. subst M'.
  rewrite metas_spine with (M := E.(equation_rhs)), SPINE' in GROUND. simpl in GROUND.
  obtain (GROUND'' & GROUND') with GROUND by app_eq_nil.
  eapply replace_equation_anchored; [exact ANCHORED | exact PENDING | | | ].
  - eapply pair_equations_matching; [exact PAIRS | exact GROUND'].
  - intros X IN. obtain IN' with PAIRS IN by pair_equations_metas.
    rewrite metas_spine with (M := E.(equation_lhs)), metas_spine with (M := E.(equation_rhs)), SPINE, SPINE'. simpl.
    rewrite in_app_iff in IN'. repeat rewrite in_app_iff. tauto.
  - intros X ANCHOR. assert (RIGID : rigid_atomb E.(equation_lhs) = true).
    { unfold rigid_atomb. rewrite SPINE. destruct ATOM; reflexivity. }
    obtain (M' & IN & ANCHOR') with RIGID ANCHOR by accessible_anchor_rigid_argument.
    rewrite SPINE in IN. simpl in IN.
    obtain (E' & MEMBER & CONTEXT & LHS) with PAIRS IN by pair_equations_lhs_member.
    eapply problem_anchor_intro; [exact MEMBER | ]. rewrite CONTEXT, LHS. exact ANCHOR'.
Qed.

Lemma kernel_lambda_anchored (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state) (x : name) (x' : name) (A : term_type) (A' : term_type) (M : term) (M' : term)
  (WELL_FORMED : state_well_formed Es s)
  (ANCHORED : state_anchored s)
  (PENDING : s.(pending_equations) = E :: Es')
  (LHS : E.(equation_lhs) = Lam_trm x A M)
  (RHS : E.(equation_rhs) = Lam_trm x' A' M')
  (STEP : kernel_step s = kernel_next s')
  : state_anchored s'.
Proof.
  obtain EQ with LHS RHS by equation_lambda_domains. subst A'.
  unfold kernel_step in STEP. rewrite PENDING in STEP. destruct (equation_equalb E) eqn: EQUAL.
  - inv STEP. eapply discard_equal_equation_anchored; eassumption.
  - unfold equation_readyb in STEP. rewrite LHS, RHS in STEP. destruct (typ_hasEqDec A A) as [EQ | NE]; [ | contradiction].
    set (x'' := Name.fresh_nm_variant1 (context_names E.(equation_context) ++ FVs M ++ FVs M' ++ [x; x'])) in STEP.
    destruct (checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M')) as [E' | ] eqn: CHECK; [ | discriminate].
    inv STEP. pose proof (lambda_fresh_spec E.(equation_context) x x' A M M') as (FRESH_CONTEXT & FRESH & FRESH').
    fold x'' in FRESH_CONTEXT, FRESH, FRESH'.
    obtain [CONTEXT LHS' RHS'] with CHECK by checked_equation_fields.
    change (state_anchored (replace_pending s ([E'] ++ Es'))).
    eapply replace_equation_anchored; [exact ANCHORED | exact PENDING | | | ].
    + intros E'' [<- | IN]; [ | contradiction]. rewrite RHS', metas_subst1_rename.
      destruct ANCHORED as [MATCHING _ _]. assert (IN : In E (kernel_constraints s)).
      { unfold kernel_constraints. rewrite PENDING. simpl. now left. }
      obtain GROUND with IN by MATCHING. rewrite RHS in GROUND. exact GROUND.
    + intros X IN. unfold problem_metas in IN. simpl in IN. rewrite app_nil_r, LHS', RHS', !metas_subst1_rename in IN.
      now rewrite LHS, RHS.
    + intros X ANCHOR. rewrite LHS, accessible_anchor_lam_iff in ANCHOR.
      eapply problem_anchor_intro with (E := E'); [now left | ]. rewrite CONTEXT, LHS'.
      eapply accessible_anchor_alpha with (M := subst_trm (one_subst x (Var_trm x'')) M).
      * eapply accessible_anchor_rename_body; [exact ANCHOR | exact FRESH].
      * symmetry. apply subst1_nice.
Qed.

Lemma solve_heads_anchored (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (ANCHORED : state_anchored s)
  (PENDING : s.(pending_equations) = E :: Es')
  (STEP : solve_heads s E Es' = kernel_next s')
  : state_anchored s'.
Proof.
  assert (NORMAL : equation_normal E).
  { destruct WELL_FORMED as [_ NORMAL _ _ _ _]. unfold kernel_constraints in NORMAL. rewrite PENDING in NORMAL. now inv NORMAL. }
  assert (GROUND : metas E.(equation_rhs) = []).
  { destruct ANCHORED as [MATCHING _ _]. apply MATCHING. unfold kernel_constraints. rewrite PENDING. simpl. now left. }
  obtain [RIGID | X xs VIEW SCOPE BINDING] with NORMAL GROUND STEP by solve_heads_matching_step.
  - eapply solve_rigid_anchored; eassumption.
  - eapply bind_meta_anchored; eassumption.
Qed.

Lemma kernel_step_anchored (Es : problem) (s : kernel_state) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (ANCHORED : state_anchored s)
  (STEP : kernel_step s = kernel_next s')
  : state_anchored s'.
Proof.
  pose proof STEP as ORIGINAL. unfold kernel_step in STEP.
  destruct s.(pending_equations) as [ | E Es'] eqn: PENDING.
  - destruct (L.null s.(postponed_equations)); discriminate.
  - destruct (equation_equalb E) eqn: EQUAL.
    + injection STEP as <-. eapply discard_equal_equation_anchored; eassumption.
    + destruct (equation_readyb E) eqn: READY.
      * destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS; try discriminate; try (eapply solve_heads_anchored; [exact WELL_FORMED | exact ANCHORED | exact PENDING | exact STEP]).
        eapply kernel_lambda_anchored; [exact WELL_FORMED | exact ANCHORED | exact PENDING | exact LHS | exact RHS | exact ORIGINAL].
      * injection STEP as <-. eapply postpone_equation_anchored; eassumption.
Qed.

Lemma solve_heads_ready_no_invalid (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem)
  (WELL_FORMED : state_well_formed Es s)
  (PENDING : s.(pending_equations) = E :: Es')
  (READY : equation_readyb E = true)
  : solve_heads s E Es' ≠ kernel_failed invalid_problem.
Proof.
  unfold solve_heads. destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - assert (PATTERN : equation_pattern E).
    { eapply equation_readyb_flexible; [exact READY | exact (or_introl VIEW)]. }
    eapply solve_flexible_no_invalid; [exact WELL_FORMED | exact PATTERN | exact PENDING | ]. left. now split.
  - destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ] eqn: VIEW'.
    + assert (PATTERN : equation_pattern E).
      { eapply equation_readyb_flexible; [exact READY | exact (or_intror VIEW')]. }
      eapply solve_flexible_no_invalid; [exact WELL_FORMED | exact PATTERN | exact PENDING | ]. right. now splits.
    + apply solve_rigid_no_invalid.
Qed.

Lemma kernel_step_anchored_no_invalid (Es : problem) (s : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (ANCHORED : state_anchored s)
  : kernel_step s ≠ kernel_failed invalid_problem.
Proof.
  intros STEP. pose proof STEP as ORIGINAL. unfold kernel_step in STEP.
  destruct s.(pending_equations) as [ | E Es'] eqn: PENDING.
  - obtain POSTPONED with WELL_FORMED ANCHORED PENDING by state_anchored_pending_empty. rewrite POSTPONED in STEP. discriminate.
  - destruct (equation_equalb E) eqn: EQUAL; [discriminate | ].
    destruct (equation_readyb E) eqn: READY; [ | discriminate].
    assert (NORMAL : equation_normal E).
    { destruct WELL_FORMED as [_ NORMAL _ _ _ _]. unfold kernel_constraints in NORMAL. rewrite PENDING in NORMAL. now inv NORMAL. }
    destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS.
    all: try (eapply solve_heads_ready_no_invalid; [exact WELL_FORMED | exact PENDING | exact READY | exact STEP]).
    all: try (obtain (x'' & M''''' & EQ) with NORMAL LHS by equation_lambda_shape; rewrite RHS in EQ; discriminate).
    all: try (obtain (x'' & M''''' & EQ) with NORMAL RHS by equation_lambda_shape_right; rewrite LHS in EQ; discriminate).
    eapply kernel_lambda_no_invalid; [exact PENDING | exact LHS | exact RHS | exact ORIGINAL].
Qed.

Lemma run_kernel_anchored_no_invalid (Es : problem) (s : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (ANCHORED : state_anchored s)
  : run_kernel s ≠ answer_failed invalid_problem.
Proof.
  revert WELL_FORMED ANCHORED. induction s using (well_founded_induction kernel_relation_well_founded).
  intros WELL_FORMED ANCHORED RUN. rewrite run_kernel_unfold in RUN.
  destruct (kernel_step s) as [s' | sigma | reason] eqn: STEP.
  - eapply H; [exact STEP | | | exact RUN].
    + eapply kernel_step_well_formed; eassumption.
    + eapply kernel_step_anchored; eassumption.
  - discriminate.
  - injection RUN as EQ. subst reason. eapply kernel_step_anchored_no_invalid; eassumption.
Qed.

Lemma solve_anchored_no_invalid (Es : problem)
  (MATCHING : matching_problem Es)
  (ANCHORED : anchored Es)
  : solve Es ≠ answer_failed invalid_problem.
Proof.
  unfold solve. apply run_kernel_anchored_no_invalid with (Es := Es); [apply initial_state_well_formed | ].
  now apply initial_state_anchored.
Qed.

Lemma solve_anchored_failure (Es : problem) (reason : kernel_failure)
  (MATCHING : matching_problem Es)
  (ANCHORED : anchored Es)
  (RUN : solve Es = answer_failed reason)
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  assert (REASON : reason ≠ invalid_problem).
  { intros EQ. subst reason. eapply solve_anchored_no_invalid; [exact MATCHING | exact ANCHORED | exact RUN]. }
  unfold solve in RUN.
  eapply run_kernel_failure; [apply initial_state_correct | apply initial_state_well_formed | exact REASON | exact RUN].
Qed.

Lemma solve_anchored_complete (Es : problem) (sigma : assignment)
  (MATCHING : matching_problem Es)
  (ANCHORED : anchored Es)
  (TYPED : assignment_typed sigma)
  (SOLVES : solves sigma Es)
  : exists sigma' : assignment, solve Es = answer_solved sigma' /\ most_general Es sigma'.
Proof.
  destruct (solve Es) as [sigma' | reason] eqn: RUN.
  - exists sigma'. split; [reflexivity | ]. now apply solve_most_general.
  - exfalso. exact (solve_anchored_failure Es reason MATCHING ANCHORED RUN sigma TYPED SOLVES).
Qed.

End STATE_ANCHORS.

Section DIRECT_PROBLEMS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Definition instantiate_equation (sigma : assignment) (TYPED : assignment_typed sigma) (E : eqn) : eqn :=
  {|
    equation_context := E.(equation_context);
    equation_type := E.(equation_type);
    equation_lhs := instantiate sigma E.(equation_lhs);
    equation_rhs := instantiate sigma E.(equation_rhs);
    equation_lhs_typing := instantiate_typing sigma _ _ _ TYPED E.(equation_lhs_typing);
    equation_rhs_typing := instantiate_typing sigma _ _ _ TYPED E.(equation_rhs_typing);
  |}.

Definition instantiate_problem (sigma : assignment) (TYPED : assignment_typed sigma) : problem -> problem :=
  map (fun E => normalise_equation (instantiate_equation sigma TYPED E)).

Lemma instantiate_equation_holds_closed (sigma : assignment) (E : eqn)
  (TYPED : assignment_typed sigma)
  : equation_holds (instantiate_equation sigma TYPED E) <-> equation_holds (_instantiate_closed_equation sigma TYPED E).
Proof.
  unfold equation_holds, instantiate_equation, _instantiate_closed_equation. simpl.
  split; intros EQUAL.
  - eapply equality_transitive.
    + apply equality_symmetric. apply instantiate_closed_equality; [exact TYPED | exact E.(equation_lhs_typing)].
    + eapply equality_transitive; [exact EQUAL | ].
      apply instantiate_closed_equality; [exact TYPED | exact E.(equation_rhs_typing)].
  - eapply equality_transitive.
    + apply instantiate_closed_equality; [exact TYPED | exact E.(equation_lhs_typing)].
    + eapply equality_transitive; [exact EQUAL | ].
      apply equality_symmetric. apply instantiate_closed_equality; [exact TYPED | exact E.(equation_rhs_typing)].
Qed.

Lemma instantiate_equation_holds (sigma : assignment) (E : eqn)
  (TYPED : assignment_typed sigma)
  : equation_holds (instantiate_equation sigma TYPED E) <-> solves sigma [E].
Proof.
  rewrite solves_cons by exact TYPED. unfold equation_holds, instantiate_equation. simpl.
  split; [intros EQUAL | now intros (EQUAL & SOLVES)]. split; [exact EQUAL | apply solves_nil].
Qed.

Corollary instantiate_normalise_holds (sigma : assignment) (E : eqn)
  (TYPED : assignment_typed sigma)
  : equation_holds (instantiate_equation sigma TYPED (normalise_equation E)) <-> equation_holds (instantiate_equation sigma TYPED E).
Proof.
  rewrite !instantiate_equation_holds_closed. now rewrite _instantiate_closed_normalise_holds.
Qed.

Lemma instantiate_equation_normal_alpha (sigma : assignment) (E : eqn)
  (TYPED : assignment_typed sigma)
  : alpha_equiv (normalise_equation (instantiate_equation sigma TYPED E)).(equation_lhs) (normalise_equation (_instantiate_closed_equation sigma TYPED E)).(equation_lhs) /\ alpha_equiv (normalise_equation (instantiate_equation sigma TYPED E)).(equation_rhs) (normalise_equation (_instantiate_closed_equation sigma TYPED E)).(equation_rhs).
Proof.
  split; simpl.
  - apply semantic_normalise_complete. apply instantiate_closed_equality; [exact TYPED | exact E.(equation_lhs_typing)].
  - apply semantic_normalise_complete. apply instantiate_closed_equality; [exact TYPED | exact E.(equation_rhs_typing)].
Qed.

Lemma instantiate_problem_closed_alpha (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  : Forall2 (fun E : eqn => fun E' : eqn => E.(equation_context) = E'.(equation_context) /\ E.(equation_type) = E'.(equation_type) /\ alpha_equiv E.(equation_lhs) E'.(equation_lhs) /\ alpha_equiv E.(equation_rhs) E'.(equation_rhs)) (instantiate_problem sigma TYPED Es) (_instantiate_closed_problem sigma TYPED Es).
Proof.
  unfold instantiate_problem, _instantiate_closed_problem.
  induction Es as [ | E Es IH]; simpl; [econs | ]. econs; [ | exact IH].
  pose proof (instantiate_equation_normal_alpha sigma E TYPED) as (LHS & RHS).
  simpl in LHS, RHS. splits; try reflexivity; assumption.
Qed.

Lemma instantiate_problem_closed_metas (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  : problem_metas (instantiate_problem sigma TYPED Es) = problem_metas (_instantiate_closed_problem sigma TYPED Es).
Proof.
  unfold problem_metas, instantiate_problem, _instantiate_closed_problem.
  induction Es as [ | E Es IH]; simpl; [reflexivity | ]. rewrite IH.
  pose proof (instantiate_equation_normal_alpha sigma E TYPED) as (LHS & RHS).
  simpl in LHS, RHS. f_equal. f_equal; now apply metas_alpha.
Qed.

Lemma solves_instantiate_problem_closed (Es : problem) (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  : solves sigma (instantiate_problem sigma' TYPED' Es) <-> solves sigma (_instantiate_closed_problem sigma' TYPED' Es).
Proof.
  unfold instantiate_problem, _instantiate_closed_problem.
  rewrite <- map_map with (f := instantiate_equation sigma' TYPED') (g := normalise_equation).
  rewrite <- map_map with (f := _instantiate_closed_equation sigma' TYPED') (g := normalise_equation).
  rewrite !solves_normalise with (TYPED := TYPED).
  unfold solves. split; intros SOLVES E IN; rewrite in_map_iff in IN; destruct IN as (E' & <- & IN).
  - assert (IN' : In (instantiate_equation sigma' TYPED' E') (map (instantiate_equation sigma' TYPED') Es)) by now apply in_map.
    obtain EQUAL with IN' by SOLVES. simpl in EQUAL |- *.
    eapply equality_transitive.
    + apply equality_symmetric. apply _instantiate_closed_equality; [exact TYPED | ].
      apply instantiate_closed_equality; [exact TYPED' | exact E'.(equation_lhs_typing)].
    + eapply equality_transitive; [exact EQUAL | ].
      apply _instantiate_closed_equality; [exact TYPED | ].
      apply instantiate_closed_equality; [exact TYPED' | exact E'.(equation_rhs_typing)].
  - assert (IN' : In (_instantiate_closed_equation sigma' TYPED' E') (map (_instantiate_closed_equation sigma' TYPED') Es)) by now apply in_map.
    obtain EQUAL with IN' by SOLVES. simpl in EQUAL |- *.
    eapply equality_transitive.
    + apply _instantiate_closed_equality; [exact TYPED | ].
      apply instantiate_closed_equality; [exact TYPED' | exact E'.(equation_lhs_typing)].
    + eapply equality_transitive; [exact EQUAL | ].
      apply equality_symmetric. apply _instantiate_closed_equality; [exact TYPED | ].
      apply instantiate_closed_equality; [exact TYPED' | exact E'.(equation_rhs_typing)].
Qed.

Corollary solves_instantiate_problem (Es : problem) (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  : solves sigma (instantiate_problem sigma' TYPED' Es) <-> solves (assignment_compose sigma sigma') Es.
Proof.
  rewrite solves_instantiate_problem_closed by exact TYPED. now apply _solves_instantiate_closed_problem.
Qed.

Corollary instantiate_problem_normal (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  : Forall equation_normal (instantiate_problem sigma TYPED Es).
Proof.
  unfold instantiate_problem. rewrite Forall_map. rewrite Forall_forall. intros E IN. apply normalise_equation_normal.
Qed.

Corollary instantiate_problem_support (sigma : assignment) (Es : problem) (Xs : list meta)
  (TYPED : assignment_typed sigma)
  (SUPPORT : forall X : meta, In X (problem_metas Es) -> incl (metas (sigma X)) Xs)
  : incl (problem_metas (instantiate_problem sigma TYPED Es)) Xs.
Proof.
  rewrite instantiate_problem_closed_metas. now apply _instantiate_closed_problem_support.
Qed.

Lemma instantiate_problem_pattern (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (PATTERN : Forall equation_pattern Es)
  : Forall equation_pattern (instantiate_problem sigma TYPED Es).
Proof.
  obtain PATTERN' with TYPED IMAGES PATTERN by _instantiate_closed_problem_pattern.
  unfold instantiate_problem. rewrite Forall_forall. intros E IN.
  rewrite in_map_iff in IN. destruct IN as (E' & <- & IN).
  assert (IN' : In (normalise_equation (_instantiate_closed_equation sigma TYPED E')) (_instantiate_closed_problem sigma TYPED Es)).
  { apply in_map with (f := fun E : eqn => normalise_equation (_instantiate_closed_equation sigma TYPED E)) (x := E'). exact IN. }
  rewrite Forall_forall in PATTERN'. obtain [LHS RHS] with IN' by PATTERN'.
  pose proof (instantiate_equation_normal_alpha sigma E' TYPED) as (LHS' & RHS').
  simpl in LHS, RHS, LHS', RHS'. econs; simpl.
  - eapply pattern_alpha; [exact LHS | now symmetry].
  - eapply pattern_alpha; [exact RHS | now symmetry].
Qed.

Lemma instantiate_problem_ground_rhs (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  (GROUND : forall E : eqn, In E Es -> metas E.(equation_rhs) = [])
  : forall E : eqn, In E (instantiate_problem sigma TYPED Es) -> metas E.(equation_rhs) = [].
Proof.
  intros E IN. unfold instantiate_problem in IN. rewrite in_map_iff in IN.
  destruct IN as (E' & <- & IN).
  pose proof (instantiate_equation_normal_alpha sigma E' TYPED) as (LHS & RHS).
  rewrite metas_alpha with (M' := (normalise_equation (_instantiate_closed_equation sigma TYPED E')).(equation_rhs)) by exact RHS.
  apply _instantiate_closed_problem_ground_rhs with (sigma := sigma) (TYPED := TYPED) (Es := Es); [exact GROUND | ].
  apply in_map with (f := fun E : eqn => normalise_equation (_instantiate_closed_equation sigma TYPED E)) (x := E'). exact IN.
Qed.

End DIRECT_PROBLEMS.

End HOPUSolver.

Module HOPUSessionKernel.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUInvariants.
Import HOPUSolver.

Section RUNNER.

Context {L : language}.

#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation kernel_failure := (kernel_failure (L := L)).
#[local] Abbreviation kernel_answer := (kernel_answer (L := L)).
#[local] Abbreviation problem := (problem (L := L)).

(** The existing kernel performs every unification step. This observer retains
    its terminal state, including the residual support and fresh supply. *)
Variant outcome : Type :=
  | finished (s : kernel_state)
  | stopped (reason : kernel_failure).

Definition transition (s : kernel_state) : kernel_state + outcome :=
  match kernel_step s with
  | kernel_next s' => inl s'
  | kernel_solved _ => inr (finished s)
  | kernel_failed reason => inr (stopped reason)
  end.

Lemma transition_normal (s : kernel_state)
  : SN.sn (SN.step_relation transition) s.
Proof.
  eapply SN.inverse_image_sn with (R' := fun p : nat * nat => fun p' : nat * nat => lexlt p' p) (f := kernel_measure).
  - intros s' s'' NEXT. unfold SN.step_relation, transition in NEXT.
    destruct (kernel_step s') as [s''' | sigma | reason] eqn: STEP; inv NEXT.
    eapply kernel_step_decreases. exact STEP.
  - exact (SN.sn_of_wf lexlt_wf (kernel_measure s)).
Defined.

Definition run (s : kernel_state) : outcome :=
  SN.run transition s (SN.sn_intro_deferred 50 (fun _ : unit => transition_normal s)).

Corollary run_deferred (s : kernel_state)
  : run s = SN.run transition s (transition_normal s).
Proof.
  apply SN.run_pirrel.
Qed.

Corollary run_spec (s : kernel_state) (result : outcome)
  : run s = result <-> SN.evaluates transition s result.
Proof.
  now setoid_rewrite SN.run_spec.
Qed.

Lemma run_unfold (s : kernel_state)
  : run s = match kernel_step s with kernel_next s' => run s' | kernel_solved _ => finished s | kernel_failed reason => stopped reason end.
Proof.
  destruct (kernel_step s) as [s' | sigma | reason] eqn: STEP; unfold run.
  - apply SN.run_next. unfold transition. now rewrite STEP.
  - apply SN.run_stop. unfold transition. now rewrite STEP.
  - apply SN.run_stop. unfold transition. now rewrite STEP.
Qed.

Definition erase (result : outcome) : kernel_answer :=
  match result with
  | finished s => answer_solved s.(accumulated_assignment)
  | stopped reason => answer_failed reason
  end.

Lemma run_erases (s : kernel_state)
  : erase (run s) = run_kernel s.
Proof.
  induction s using (well_founded_induction kernel_relation_well_founded).
  rewrite run_unfold, run_kernel_unfold.
  destruct (kernel_step s) as [s' | sigma | reason] eqn: STEP; simpl.
  - apply H. exact STEP.
  - obtain (EMPTY & EQ) with STEP by kernel_step_solved_fields. now subst sigma.
  - reflexivity.
Qed.

Lemma run_constraints_empty (s : kernel_state) (s' : kernel_state)
  (RUN : run s = finished s')
  : kernel_constraints s' = [].
Proof.
  revert s' RUN. induction s using (well_founded_induction kernel_relation_well_founded).
  intros s' RUN. rewrite run_unfold in RUN.
  destruct (kernel_step s) as [s'' | sigma | reason] eqn: STEP.
  - eapply H; [exact STEP | exact RUN].
  - injection RUN as <-. obtain (EMPTY & EQ) with STEP by kernel_step_solved_fields. exact EMPTY.
  - discriminate.
Qed.

Corollary run_empty (s : kernel_state) (s' : kernel_state)
  (RUN : run s = finished s')
  : s'.(pending_equations) = [].
Proof.
  obtain EMPTY with RUN by run_constraints_empty. unfold kernel_constraints in EMPTY. now apply app_eq_nil in EMPTY.
Qed.

Lemma run_preserves (Es : problem) (s : kernel_state) (s' : kernel_state)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (RUN : run s = finished s')
  : state_correct Es s' /\ state_well_formed Es s'.
Proof.
  revert s' CORRECT WELL_FORMED RUN. induction s using (well_founded_induction kernel_relation_well_founded).
  intros s' CORRECT WELL_FORMED RUN. rewrite run_unfold in RUN.
  destruct (kernel_step s) as [s'' | sigma | reason] eqn: STEP.
  - eapply H; [exact STEP | | | exact RUN].
    + eapply kernel_step_correct; eassumption.
    + eapply kernel_step_well_formed; eassumption.
  - injection RUN as <-. now split.
  - discriminate.
Qed.

Lemma run_most_general (Es : problem) (s : kernel_state) (s' : kernel_state)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (RUN : run s = finished s')
  : most_general Es s'.(accumulated_assignment).
Proof.
  obtain (CORRECT' & WELL_FORMED') with CORRECT WELL_FORMED RUN by run_preserves.
  eapply state_correct_empty; [exact CORRECT' | ]. eapply run_constraints_empty. exact RUN.
Qed.

Lemma run_failure (Es : problem) (s : kernel_state) (reason : kernel_failure)
  (CORRECT : state_correct Es s)
  (WELL_FORMED : state_well_formed Es s)
  (REASON : reason ≠ invalid_problem)
  (RUN : run s = stopped reason)
  : forall sigma : assignment, assignment_typed sigma -> ~ solves sigma Es.
Proof.
  eapply run_kernel_failure; [exact CORRECT | exact WELL_FORMED | exact REASON | ].
  rewrite <- run_erases, RUN. reflexivity.
Qed.

Lemma step_supply (s : kernel_state) (s' : kernel_state)
  (STEP : kernel_step s = kernel_next s')
  : s.(next_meta) <= s'.(next_meta).
Proof.
  unfold kernel_step, solve_heads, solve_flexible, solve_rigid, bind_meta, restrict_meta, apply_assignment, replace_pending in STEP.
  des_ifs; simpl; lia.
Qed.

Lemma run_supply (s : kernel_state) (s' : kernel_state)
  (RUN : run s = finished s')
  : s.(next_meta) <= s'.(next_meta).
Proof.
  revert s' RUN. induction s using (well_founded_induction kernel_relation_well_founded).
  intros s' RUN. rewrite run_unfold in RUN.
  destruct (kernel_step s) as [s'' | sigma | reason] eqn: STEP.
  - assert (LE : s''.(next_meta) <= s'.(next_meta)).
    { eapply H; [exact STEP | exact RUN]. }
    obtain LE' with STEP by step_supply. lia.
  - injection RUN as <-. reflexivity.
  - discriminate.
Qed.

Lemma step_ground_image (s : kernel_state) (s' : kernel_state) (X : meta)
  (GROUND : metas (s.(accumulated_assignment) X) = [])
  (STEP : kernel_step s = kernel_next s')
  : s'.(accumulated_assignment) X = s.(accumulated_assignment) X.
Proof.
  unfold kernel_step, solve_heads, solve_flexible, solve_rigid, bind_meta, restrict_meta, apply_assignment, replace_pending in STEP.
  des_ifs; simpl; try reflexivity.
  all: unfold assignment_compose; now apply _instantiate_closed_ground.
Qed.

Lemma run_ground_image (s : kernel_state) (s' : kernel_state) (X : meta)
  (GROUND : metas (s.(accumulated_assignment) X) = [])
  (RUN : run s = finished s')
  : s'.(accumulated_assignment) X = s.(accumulated_assignment) X.
Proof.
  revert s' GROUND RUN. induction s using (well_founded_induction kernel_relation_well_founded).
  intros s' GROUND RUN. rewrite run_unfold in RUN.
  destruct (kernel_step s) as [s'' | sigma | reason] eqn: STEP.
  - obtain EQ with GROUND STEP by step_ground_image.
    rewrite <- EQ. eapply H; [exact STEP | now rewrite EQ | exact RUN].
  - now injection RUN as <-.
  - discriminate.
Qed.

End RUNNER.

End HOPUSessionKernel.

Module HOPUSessionRenaming.

Import ChurchStyleStlc1.
Import HOPU.

Section RENAMING.

Context {L : language}.

#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation problem := (problem (L := L)).

(** Original input metavariables retain their identity. Private residuals move
    above the incoming namespace, with an inverse on the previous support. *)
Definition forward (Xs : list meta) (n : nat) : assignment :=
  fun X => if meta_member X Xs then identity_assignment X else identity_assignment (reindex_meta (n + fst X) X).

Definition backward (n : nat) : assignment :=
  fun X => if fst X <? n then identity_assignment X else identity_assignment (reindex_meta (fst X - n) X).

Lemma forward_typed (Xs : list meta) (n : nat)
  : assignment_typed (forward Xs n).
Proof.
  intros X. unfold forward. destruct (meta_member X Xs); [apply identity_assignment_typed | ].
  exact (identity_assignment_typed (reindex_meta (n + fst X) X)).
Defined.

Lemma backward_typed (n : nat)
  : assignment_typed (backward n).
Proof.
  intros X. unfold backward. destruct (fst X <? n); [apply identity_assignment_typed | ].
  exact (identity_assignment_typed (reindex_meta (fst X - n) X)).
Defined.

Lemma forward_original (Xs : list meta) (n : nat) (X : meta)
  (IN : In X Xs)
  : forward Xs n X = identity_assignment X.
Proof.
  unfold forward. assert (MEMBER : meta_member X Xs = true) by now rewrite meta_member_spec.
  now rewrite MEMBER.
Qed.

Lemma _closed_restore_meta (Xs : list meta) (n : nat) (X : meta)
  (BOUND : fst X < n)
  : @equality extended_language (meta_context X) (_instantiate_closed (backward n) (forward Xs n X)) (identity_assignment X) (meta_type X).
Proof.
  unfold forward. destruct (meta_member X Xs).
  - assert (EQ : backward n X = identity_assignment X).
    { unfold backward. rewrite <- Nat.ltb_lt in BOUND. now rewrite BOUND. }
    pose proof (assignment_compose_identity_right (backward n) X (backward_typed n)) as EQUAL.
    unfold assignment_compose in EQUAL. now rewrite EQ in EQUAL.
  - assert (EQ : backward n (reindex_meta (n + fst X) X) = identity_assignment X).
    { unfold backward. simpl. assert (BOUND' : (n + fst X <? n) = false).
      { rewrite Nat.ltb_ge. lia. }
      rewrite BOUND'. replace (n + fst X - n) with (fst X) by lia.
      now destruct X.
    }
    pose proof (assignment_compose_identity_right (backward n) (reindex_meta (n + fst X) X) (backward_typed n)) as EQUAL.
    unfold assignment_compose in EQUAL. now rewrite EQ in EQUAL.
Qed.

Lemma _closed_restore_term (Xs : list meta) (n : nat) (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPING : Typing Gamma M A)
  (BOUND : forall X : meta, In X (metas M) -> fst X < n)
  : Gamma ⊢ _instantiate_closed (backward n) (_instantiate_closed (forward Xs n) M) = M ⦂ A.
Proof.
  rewrite <- _instantiate_closed_compose.
  eapply equality_transitive with (M' := _instantiate_closed identity_assignment M).
  - apply _instantiate_closed_equiv_on.
    + apply assignment_compose_typed; [apply backward_typed | apply forward_typed].
    + apply identity_assignment_typed.
    + exact TYPING.
    + intros X IN. unfold assignment_compose. apply _closed_restore_meta. now apply BOUND.
  - now apply _instantiate_closed_identity.
Qed.

Corollary _closed_restore_term_normal (Xs : list meta) (n : nat) (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPING : Typing Gamma M A)
  (BOUND : forall X : meta, In X (metas M) -> fst X < n)
  : alpha_equiv (NbE (_instantiate_closed (backward n) (_instantiate_closed (forward Xs n) M)) (_instantiate_closed_typing (backward n) Gamma (_instantiate_closed (forward Xs n) M) A (backward_typed n) (_instantiate_closed_typing (forward Xs n) Gamma M A (forward_typed Xs n) TYPING))) (NbE M TYPING).
Proof.
  apply NbE_complete. now apply _closed_restore_term.
Qed.

Lemma _closed_forward_support (Xs : list meta) (n : nat) (M : trm extended_language) (X : meta)
  (IN : In X (metas (_instantiate_closed (forward Xs n) M)))
  : In X Xs \/ n <= fst X.
Proof.
  rewrite _metas_instantiate_closed in IN. destruct IN as (X' & IN & IN').
  unfold forward in IN'. destruct (meta_member X' Xs) eqn: MEMBER; rewrite metas_identity_assignment in IN'.
  - destruct IN' as [<- | IN']; [left | contradiction]. now rewrite <- meta_member_spec.
  - destruct IN' as [<- | IN']; [right | contradiction]. simpl. lia.
Qed.

Lemma _closed_forward_bound (Xs : list meta) (n : nat) (n' : nat) (M : trm extended_language)
  (BOUND : forall X, In X (metas M) -> fst X < n')
  : forall X, In X (metas (_instantiate_closed (forward Xs n) M)) -> fst X < n + n'.
Proof.
  intros X IN. rewrite _metas_instantiate_closed in IN. destruct IN as (X' & IN & IN').
  obtain LT with IN by BOUND. unfold forward in IN'. destruct (meta_member X' Xs); rewrite metas_identity_assignment in IN'.
  - destruct IN' as [<- | IN']; [lia | contradiction].
  - destruct IN' as [<- | IN']; [ | contradiction]. simpl. lia.
Qed.

Lemma most_general_forward (Es : problem) (Xs : list meta) (sigma : assignment) (n : nat)
  (GENERAL : most_general Es sigma)
  (BOUND : forall X, In X (problem_metas Es) -> forall X', In X' (metas (sigma X)) -> fst X' < n)
  : most_general Es (assignment_compose (forward Xs n) sigma).
Proof.
  destruct GENERAL as [TYPED SOUND GENERAL]. econs.
  - apply assignment_compose_typed; [apply forward_typed | exact TYPED].
  - apply solves_compose; [apply forward_typed | exact SOUND].
  - intros sigma' TYPED' SOLVES. obtain [rho TYPED'' FACTOR] with TYPED' SOLVES by GENERAL.
    eapply factors_through_intro with (rho := assignment_compose rho (backward n)).
    + apply assignment_compose_typed; [exact TYPED'' | apply backward_typed].
    + intros X IN. change (@equality extended_language (meta_context X) (sigma' X) (_instantiate_closed (assignment_compose rho (backward n)) (_instantiate_closed (forward Xs n) (sigma X))) (meta_type X)).
      rewrite _instantiate_closed_compose.
      eapply equality_transitive; [exact (FACTOR X IN) | ].
      apply _instantiate_closed_equality; [exact TYPED'' | ]. apply equality_symmetric.
      apply _closed_restore_term; [apply TYPED | ]. now apply BOUND.
Qed.

Lemma restore_meta (Xs : list meta) (n : nat) (X : meta)
  (BOUND : fst X < n)
  : @equality extended_language (meta_context X) (instantiate (backward n) (forward Xs n X)) (identity_assignment X) (meta_type X).
Proof.
  eapply equality_transitive.
  - apply instantiate_closed_equality; [apply backward_typed | apply forward_typed].
  - now apply _closed_restore_meta.
Qed.

Lemma restore_term (Xs : list meta) (n : nat) (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPING : Typing Gamma M A)
  (BOUND : forall X : meta, In X (metas M) -> fst X < n)
  : Gamma ⊢ instantiate (backward n) (instantiate (forward Xs n) M) = M ⦂ A.
Proof.
  eapply equality_transitive.
  - apply instantiate_equality; [apply backward_typed | ].
    apply instantiate_closed_equality; [apply forward_typed | exact TYPING].
  - eapply equality_transitive.
    + apply instantiate_closed_equality; [apply backward_typed | ].
      apply _instantiate_closed_typing; [apply forward_typed | exact TYPING].
    + now apply _closed_restore_term.
Qed.

Corollary restore_term_normal (Xs : list meta) (n : nat) (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPING : Typing Gamma M A)
  (BOUND : forall X : meta, In X (metas M) -> fst X < n)
  : alpha_equiv (NbE (instantiate (backward n) (instantiate (forward Xs n) M)) (instantiate_typing (backward n) Gamma (instantiate (forward Xs n) M) A (backward_typed n) (instantiate_typing (forward Xs n) Gamma M A (forward_typed Xs n) TYPING))) (NbE M TYPING).
Proof.
  apply NbE_complete. now apply restore_term.
Qed.

Lemma forward_support (Xs : list meta) (n : nat) (M : trm extended_language) (X : meta)
  (IN : In X (metas (instantiate (forward Xs n) M)))
  : In X Xs \/ n <= fst X.
Proof.
  apply _closed_forward_support with (M := M).
  rewrite _metas_instantiate_closed, <- in_flat_map.
  now apply metas_instantiate_incl.
Qed.

Lemma forward_bound (Xs : list meta) (n : nat) (n' : nat) (M : trm extended_language)
  (BOUND : forall X : meta, In X (metas M) -> fst X < n')
  : forall X : meta, In X (metas (instantiate (forward Xs n) M)) -> fst X < n + n'.
Proof.
  intros X IN. apply _closed_forward_bound with (Xs := Xs) (M := M); [exact BOUND | ].
  rewrite _metas_instantiate_closed, <- in_flat_map.
  now apply metas_instantiate_incl.
Qed.

End RENAMING.

End HOPUSessionRenaming.

Module HOPUSessionCore.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUInvariants.

Section FINITE_BINDINGS.

Context {L : language}.

#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation finite_assignment := (finite_assignment (L := L)).
#[local] Abbreviation problem := (problem (L := L)).

Definition snapshot (Xs : list meta) (sigma : assignment) : finite_assignment :=
  map (fun X => (X, sigma X)) Xs.

Lemma snapshot_lookup (Xs : list meta) (sigma : assignment) (X : meta)
  (IN : In X Xs)
  : assignment_of_list (snapshot Xs sigma) X = sigma X.
Proof.
  induction Xs as [ | X' Xs IH]; simpl in IN |- *; [contradiction | ].
  unfold assignment_update. destruct (meta_hasEqDec X X') as [EQ | NE]; [now subst X' | ].
  apply IH. destruct IN as [EQ | IN]; [congruence | exact IN].
Qed.

Lemma assignment_of_list_frame (sigma : finite_assignment) (X : meta)
  (NOT_IN : ~ In X (map fst sigma))
  : assignment_of_list sigma X = identity_assignment X.
Proof.
  induction sigma as [ | [X' M] sigma IH]; simpl in NOT_IN |- *; [reflexivity | ].
  unfold assignment_update. destruct (meta_hasEqDec X X') as [EQ | NE].
  - subst X'. exfalso. apply NOT_IN. now left.
  - apply IH. intros IN. apply NOT_IN. now right.
Qed.

Lemma assignment_of_list_app (sigma : finite_assignment) (sigma' : finite_assignment) (X : meta)
  : assignment_of_list (sigma ++ sigma') X = if in_dec meta_hasEqDec X (map fst sigma) then assignment_of_list sigma X else assignment_of_list sigma' X.
Proof.
  induction sigma as [ | [X' M] sigma IH]; simpl; [reflexivity | ].
  destruct (meta_hasEqDec X X') as [EQ | NE].
  - subst X'. des_ifs; intuition congruence.
  - destruct (in_dec meta_hasEqDec X (map fst sigma)) as [IN | NOT_IN].
    + rewrite IH. des_ifs; intuition congruence.
    + rewrite IH. des_ifs; intuition congruence.
Qed.

Corollary snapshot_domain (Xs : list meta) (sigma : assignment)
  : map fst (snapshot Xs sigma) = Xs.
Proof.
  unfold snapshot. rewrite map_map. apply map_id.
Qed.

Lemma snapshot_typed (Xs : list meta) (sigma : assignment)
  (TYPED : assignment_typed sigma)
  : finite_assignment_typed (snapshot Xs sigma).
Proof.
  intros X M IN. assert (EQ : M = sigma X).
  { unfold snapshot in IN. rewrite in_map_iff in IN.
    destruct IN as (X' & EQ & IN). now injection EQ as <- <-.
  }
  rewrite EQ. apply TYPED.
Defined.

Definition binding_support : finite_assignment -> list meta :=
  flat_map (fun binding => metas (snd binding)).

Lemma snapshot_support (Xs : list meta) (sigma : assignment) (X : meta)
  : In X (binding_support (snapshot Xs sigma)) <-> (exists X', In X' Xs /\ In X (metas (sigma X'))).
Proof.
  unfold binding_support, snapshot. rewrite in_flat_map. split.
  - intros (binding & IN & SUPPORT). rewrite in_map_iff in IN.
    destruct IN as (X' & <- & IN). now exists X'.
  - intros (X' & IN & SUPPORT). exists (X', sigma X'). split; [ | exact SUPPORT].
    rewrite in_map_iff. exists X'. now split.
Qed.

Lemma assignment_of_list_support (sigma : finite_assignment) (X : meta) (X' : meta)
  (IN : In X' (metas (assignment_of_list sigma X)))
  : In X' (binding_support sigma) \/ X' = X.
Proof.
  induction sigma as [ | [X'' M] sigma IH].
  - change (In X' (metas (identity_assignment X))) in IN.
    rewrite metas_identity_assignment in IN. destruct IN as [EQ | IN]; [now right | contradiction].
  - simpl in IN |- *. unfold assignment_update in IN. destruct (meta_hasEqDec X X'') as [EQ | NE].
    + left. apply in_or_app. now left.
    + obtain [SUPPORT | EQ] with IN by IH; [ | now right].
      left. apply in_or_app. now right.
Qed.

Lemma assignment_of_list_bound_support (sigma : finite_assignment) (X : meta) (X' : meta)
  (BOUND : In X (map fst sigma))
  (IN : In X' (metas (assignment_of_list sigma X)))
  : In X' (binding_support sigma).
Proof.
  induction sigma as [ | [X'' M] sigma IH]; simpl in BOUND; [contradiction | ].
  simpl in IN |- *. destruct (meta_hasEqDec X X'') as [EQ | NE].
  - apply in_or_app. now left.
  - apply in_or_app. right. apply IH; [ | exact IN].
    destruct BOUND as [EQ | BOUND]; [congruence | exact BOUND].
Qed.

Lemma most_general_ext (Es : problem) (sigma : assignment) (sigma' : assignment)
  (TYPED' : assignment_typed sigma')
  (AGREE : forall X : meta, In X (problem_metas Es) -> sigma' X = sigma X)
  (GENERAL : most_general Es sigma)
  : most_general Es sigma'.
Proof.
  destruct GENERAL as [TYPED SOUND GENERAL].
  econs.
  - exact TYPED'.
  - eapply solves_equiv_on; [exact TYPED | exact TYPED' | | exact SOUND].
    intros X IN. rewrite AGREE by exact IN. apply equality_refl. apply TYPED.
  - intros sigma'' TYPED'' SOLVES.
    obtain [rho TYPED_RHO FACTOR] with TYPED'' SOLVES by GENERAL.
    eapply factors_through_intro with (rho := rho); [exact TYPED_RHO | ].
    intros X IN. unfold assignment_compose. rewrite AGREE by exact IN. now apply FACTOR.
Qed.

Lemma most_general_snapshot (Es : problem) (Xs : list meta) (sigma : assignment)
  (COVERS : incl (problem_metas Es) Xs)
  (GENERAL : most_general Es sigma)
  : most_general Es (assignment_of_list (snapshot Xs sigma)).
Proof.
  pose proof GENERAL as [TYPED SOUND FACTOR].
  eapply most_general_ext; [ | | exact GENERAL].
  - apply assignment_of_list_typed. now apply snapshot_typed.
  - intros X IN. apply snapshot_lookup. now apply COVERS.
Qed.

End FINITE_BINDINGS.

Section SESSION.

Context {L : language}.

#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation finite_assignment := (finite_assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).

(** A session exposes finite bindings and keeps the original constraints.
    Its executable fields do not depend on proofs of the invariant. *)
#[projections(primitive)]
Record session : Type :=
  mk_session
  { constraints : problem
  ; bindings : finite_assignment
  ; fresh : nat
  } as s.

(** Valid bindings have indices below [fresh]. The guard avoids a list scan
    for fresh metavariables; [assignment_eq] states its validity premise. *)
Definition assignment (s : session) : @HOPU.assignment L :=
  fun X => if s.(fresh) <=? fst X then identity_assignment X else assignment_of_list s.(bindings) X.

Definition support (s : session) : list meta :=
  binding_support s.(bindings).

Variant valid (s : session) : Prop :=
  | valid_intro
    (TYPED : finite_assignment_typed s.(bindings))
    (DOMAIN : incl (map fst s.(bindings)) (problem_metas s.(constraints)))
    (COVERS : incl (problem_metas s.(constraints)) (map fst s.(bindings)))
    (GENERAL : most_general s.(constraints) (assignment s))
    (INPUT_BOUND : forall X, In X (problem_metas s.(constraints)) -> fst X < s.(fresh))
    (SUPPORT_BOUND : forall X, In X (support s) -> fst X < s.(fresh)).

Definition empty : session :=
  {| constraints := []; bindings := []; fresh := 0 |}.

Lemma empty_valid
  : valid empty.
Proof.
  econs.
  - intros X M IN. contradiction.
  - intros X IN. contradiction.
  - intros X IN. contradiction.
  - apply most_general_nil.
  - intros X IN. contradiction.
  - intros X IN. contradiction.
Qed.

(** A valid session binds only metavariables of its constraints, hence below
    its fresh bound. *)
Lemma domain_bound (s : session) (X : meta)
  (VALID : valid s)
  (IN : In X (map fst s.(bindings)))
  : fst X < s.(fresh).
Proof.
  destruct VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
  apply INPUT_BOUND. now apply DOMAIN.
Qed.

Lemma assignment_of_list_fresh (s : session) (X : meta)
  (VALID : valid s)
  (LE : s.(fresh) <= fst X)
  : assignment_of_list s.(bindings) X = identity_assignment X.
Proof.
  apply assignment_of_list_frame. intros IN.
  obtain LT with VALID IN by domain_bound. lia.
Qed.

Lemma assignment_eq_bounded (s : session) (X : meta)
  (BOUND : forall X', In X' (map fst s.(bindings)) -> fst X' < s.(fresh))
  : assignment s X = assignment_of_list s.(bindings) X.
Proof.
  unfold assignment. destruct (s.(fresh) <=? fst X) eqn: FRESH; [ | reflexivity].
  symmetry. apply assignment_of_list_frame. intros IN.
  rewrite Nat.leb_le in FRESH. obtain LT with IN by BOUND. lia.
Qed.

Lemma assignment_eq (s : session) (X : meta)
  (VALID : valid s)
  : assignment s X = assignment_of_list s.(bindings) X.
Proof.
  unfold assignment. destruct (s.(fresh) <=? fst X) eqn: FRESH; [ | reflexivity].
  symmetry. apply assignment_of_list_fresh; [exact VALID | now rewrite <- Nat.leb_le].
Qed.

Lemma assignment_below (s : session) (X : meta)
  (LT : fst X < s.(fresh))
  : assignment s X = assignment_of_list s.(bindings) X.
Proof.
  unfold assignment. assert (FRESH : (s.(fresh) <=? fst X) = false) by now rewrite Nat.leb_gt.
  now rewrite FRESH.
Qed.

Lemma assignment_fresh (s : session) (X : meta)
  (LE : s.(fresh) <= fst X)
  : assignment s X = identity_assignment X.
Proof.
  unfold assignment. assert (FRESH : (s.(fresh) <=? fst X) = true) by now rewrite Nat.leb_le.
  now rewrite FRESH.
Qed.

Lemma assignment_finite_typed (s : session)
  (TYPED : finite_assignment_typed s.(bindings))
  : HOPU.assignment_typed (assignment s).
Proof.
  intros X. apply Typing_retraction. econs. unfold assignment.
  destruct (s.(fresh) <=? fst X).
  - apply identity_assignment_typed.
  - now apply assignment_of_list_typed.
Defined.

Lemma assignment_typed (s : session)
  (VALID : valid s)
  : HOPU.assignment_typed (assignment s).
Proof.
  intros X. apply Typing_retraction.
  destruct VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
  econs. now apply assignment_finite_typed.
Defined.

Lemma assignment_frame (s : session) (X : meta)
  (VALID : valid s)
  (NOT_IN : ~ In X (problem_metas s.(constraints)))
  : assignment s X = identity_assignment X.
Proof.
  rewrite assignment_eq by exact VALID.
  destruct VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
  apply assignment_of_list_frame. intros IN. apply NOT_IN. now apply DOMAIN.
Qed.

(** A metavariable at or above the fresh bound is not bound, so only the
    others are looked up in the domain. *)
Definition new_metas (s : session) (Es : problem) : list meta :=
  let Xs := map fst s.(bindings) in
  nodup meta_hasEqDec (filter (fun X => if s.(fresh) <=? fst X then true else negb (meta_member X Xs)) (problem_metas Es)).

Lemma new_metas_spec (s : session) (Es : problem) (X : meta)
  (VALID : valid s)
  : In X (new_metas s Es) <-> (In X (problem_metas Es) /\ ~ In X (map fst s.(bindings))).
Proof.
  unfold new_metas. rewrite nodup_In, filter_In.
  split; intros (IN & NOT_IN); split; [exact IN | | exact IN | ].
  - intros IN'. obtain LT with VALID IN' by domain_bound.
    assert (FRESH : (s.(fresh) <=? fst X) = false) by now rewrite Nat.leb_gt.
    rewrite FRESH, negb_true_iff in NOT_IN. rewrite <- meta_member_spec in IN'. congruence.
  - destruct (s.(fresh) <=? fst X); [reflexivity | ].
    rewrite negb_true_iff. destruct (meta_member X (map fst s.(bindings))) eqn: MEMBER; [ | reflexivity].
    exfalso. apply NOT_IN. now rewrite <- meta_member_spec.
Qed.

(** Ground previous bindings are kept. The others may mention residuals that
    the extension instantiates, so they are read again from the kernel's
    assignment over the previous domain. *)
Definition previous_bindings (s : session) (s' : kernel_state) : finite_assignment :=
  if L.null (support s) then s.(bindings) else snapshot (map fst s.(bindings)) s'.(accumulated_assignment).

Corollary previous_bindings_domain (s : session) (s' : kernel_state)
  : map fst (previous_bindings s s') = map fst s.(bindings).
Proof.
  unfold previous_bindings. destruct (L.null (support s)); [reflexivity | apply snapshot_domain].
Qed.

(** The previous constraints lie below [s.(fresh)], so the fresh bound scans
    only the new input. *)
Definition save_extension (s : session) (Es : problem) (s' : kernel_state) : session :=
  {|
    constraints := s.(constraints) ++ Es;
    bindings := snapshot (new_metas s Es) s'.(accumulated_assignment) ++ previous_bindings s s';
    fresh := Nat.max s'.(next_meta) (Nat.max s.(fresh) (S (maxs (map fst (problem_metas Es)))))
  |}.

Lemma assignment_ground (s : session) (X : meta)
  (VALID : valid s)
  (GROUND : support s = [])
  (BOUND : In X (map fst s.(bindings)))
  : metas (assignment s X) = [].
Proof.
  destruct (metas (assignment s X)) as [ | X' Xs] eqn: IMAGE; [reflexivity | ].
  assert (IN : In X' (metas (assignment s X))) by now rewrite IMAGE; left.
  rewrite assignment_eq in IN by exact VALID.
  obtain SUPPORT with BOUND IN by assignment_of_list_bound_support.
  change (In X' (support s)) in SUPPORT. now rewrite GROUND in SUPPORT.
Qed.

Lemma save_extension_lookup (s : session) (Es : problem) (s' : kernel_state) (X : meta)
  (VALID : valid s)
  (PRESERVES : forall X' : meta, In X' (map fst s.(bindings)) -> support s = [] -> s'.(accumulated_assignment) X' = assignment s X')
  (IN : In X (problem_metas (s.(constraints) ++ Es)))
  : assignment (save_extension s Es s') X = s'.(accumulated_assignment) X.
Proof.
  rewrite assignment_below.
  2: { simpl. pose proof VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
    unfold problem_metas in IN. rewrite flat_map_app, in_app_iff in IN. destruct IN as [IN | IN].
    - obtain LT with IN by INPUT_BOUND. lia.
    - assert (BOUND : fst X <= maxs (map fst (problem_metas Es))).
      { apply in_maxs_ge. now apply in_map. }
      lia.
  }
  unfold save_extension. simpl. rewrite assignment_of_list_app, snapshot_domain.
  destruct (in_dec meta_hasEqDec X (new_metas s Es)) as [NEW | OLD]; [now apply snapshot_lookup | ].
  assert (BOUND : In X (map fst s.(bindings))).
  { pose proof VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
    unfold problem_metas in IN. rewrite flat_map_app, in_app_iff in IN. destruct IN as [IN | IN]; [now apply COVERS | ].
    destruct (in_dec meta_hasEqDec X (map fst s.(bindings))) as [BOUND | NOT_BOUND]; [exact BOUND | ].
    exfalso. apply OLD. rewrite new_metas_spec by exact VALID. now split.
  }
  unfold previous_bindings. destruct (L.null (support s)) eqn: GROUND.
  - rewrite L.null_spec in GROUND. rewrite <- assignment_eq by exact VALID. symmetry. now apply PRESERVES.
  - now apply snapshot_lookup.
Qed.

Lemma save_extension_valid (s : session) (Es : problem) (s' : kernel_state)
  (VALID : valid s)
  (PRESERVES : forall X : meta, In X (map fst s.(bindings)) -> support s = [] -> s'.(accumulated_assignment) X = assignment s X)
  (GENERAL : most_general (s.(constraints) ++ Es) s'.(accumulated_assignment))
  (WELL_FORMED : state_well_formed (s.(constraints) ++ Es) s')
  : valid (save_extension s Es s').
Proof.
  pose proof VALID as [TYPED DOMAIN COVERS GENERAL' INPUT_BOUND SUPPORT_BOUND].
  destruct WELL_FORMED as [TYPED' NORMAL DISTINCT FRESH PENDING SUPPORT].
  assert (OLD : forall X : meta, In X (map fst s.(bindings)) -> In X (problem_metas (s.(constraints) ++ Es))).
  { intros X IN. unfold problem_metas. rewrite flat_map_app, in_app_iff. left. now apply DOMAIN. }
  assert (NEW : forall X : meta, In X (new_metas s Es) -> In X (problem_metas (s.(constraints) ++ Es))).
  { intros X IN. rewrite new_metas_spec in IN by exact VALID. destruct IN as (IN & NOT_BOUND).
    unfold problem_metas. rewrite flat_map_app, in_app_iff. now right.
  }
  assert (TYPED'' : finite_assignment_typed (snapshot (new_metas s Es) s'.(accumulated_assignment) ++ previous_bindings s s')).
  { intros X M IN. apply Typing_retraction. rewrite in_app_iff in IN. unfold previous_bindings in IN.
    destruct (L.null (support s)); destruct IN as [IN | IN]; econs.
    - eapply snapshot_typed; [exact TYPED' | exact IN].
    - now apply TYPED.
    - eapply snapshot_typed; [exact TYPED' | exact IN].
    - eapply snapshot_typed; [exact TYPED' | exact IN].
  }
  econs; simpl.
  - exact TYPED''.
  - rewrite map_app, snapshot_domain, previous_bindings_domain. intros X IN. rewrite in_app_iff in IN.
    destruct IN as [IN | IN]; [now apply NEW | now apply OLD].
  - rewrite map_app, snapshot_domain, previous_bindings_domain. intros X IN. rewrite in_app_iff.
    destruct (in_dec meta_hasEqDec X (map fst s.(bindings))) as [BOUND | NOT_BOUND]; [now right | ].
    left. rewrite new_metas_spec by exact VALID. split; [ | exact NOT_BOUND].
    unfold problem_metas in IN. rewrite flat_map_app, in_app_iff in IN. destruct IN as [IN | IN]; [ | exact IN].
    exfalso. apply NOT_BOUND. now apply COVERS.
  - eapply most_general_ext; [ | | exact GENERAL].
    + now apply assignment_finite_typed.
    + intros X IN. exact (save_extension_lookup s Es s' X VALID PRESERVES IN).
  - intros X IN. unfold problem_metas in IN. rewrite flat_map_app, in_app_iff in IN. destruct IN as [IN | IN].
    + obtain LT with IN by INPUT_BOUND. lia.
    + assert (BOUND : fst X <= maxs (map fst (problem_metas Es))).
      { apply in_maxs_ge. apply in_map. exact IN. }
      lia.
  - intros X IN. change (In X (binding_support (snapshot (new_metas s Es) s'.(accumulated_assignment) ++ previous_bindings s s'))) in IN.
    unfold binding_support in IN. rewrite flat_map_app, in_app_iff in IN.
    change (In X (binding_support (snapshot (new_metas s Es) s'.(accumulated_assignment))) \/ In X (binding_support (previous_bindings s s'))) in IN.
    destruct IN as [IN | IN].
    + rewrite snapshot_support in IN. destruct IN as (X' & IN & IN').
      pose proof (NEW X' IN) as BOUND. obtain ACTIVE with BOUND IN' by SUPPORT. obtain LT with ACTIVE by FRESH. lia.
    + unfold previous_bindings in IN. destruct (L.null (support s)) eqn: GROUND.
      * rewrite L.null_spec in GROUND. change (In X (support s)) in IN. rewrite GROUND in IN. contradiction.
      * rewrite snapshot_support in IN. destruct IN as (X' & IN & IN').
        pose proof (OLD X' IN) as BOUND. obtain ACTIVE with BOUND IN' by SUPPORT. obtain LT with ACTIVE by FRESH. lia.
Qed.

End SESSION.

End HOPUSessionCore.

Module HOPUSessionExtension.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUInvariants.

Section EXTENSION.

Context {L : language}.

#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).

Definition assignment_support (sigma : assignment) : list meta -> list meta :=
  flat_map (fun X => metas (sigma X)).

Corollary assignment_support_spec (sigma : assignment) (Xs : list meta) (X : meta)
  : In X (assignment_support sigma Xs) <-> (exists X', In X' Xs /\ In X (metas (sigma X'))).
Proof.
  unfold assignment_support. now rewrite <- in_flat_map.
Qed.

Corollary problem_metas_app (Es : problem) (Es' : problem)
  : problem_metas (Es ++ Es') = problem_metas Es ++ problem_metas Es'.
Proof.
  apply flat_map_app.
Qed.

(** A new input may mention old input metavariables freely. Its other
    metavariables must be disjoint from the old solution's residual support. *)
Lemma resume_state_correct (Es : problem) (Es' : problem) (sigma : assignment) (s : kernel_state)
  (TYPED : assignment_typed sigma)
  (GENERAL : most_general Es sigma)
  (FRAME : forall X, ~ In X (problem_metas Es) -> sigma X = identity_assignment X)
  (DISJOINT : forall X, In X (problem_metas Es') -> ~ In X (problem_metas Es) -> forall X', In X' (problem_metas Es) -> ~ In X (metas (sigma X')))
  (ACCUMULATED : s.(accumulated_assignment) = sigma)
  (PENDING : s.(pending_equations) = _instantiate_closed_problem sigma TYPED Es')
  (POSTPONED : s.(postponed_equations) = [])
  : state_correct (Es ++ Es') s.
Proof.
  destruct GENERAL as [_ SOUND GENERAL]. econs.
  - rewrite ACCUMULATED. exact TYPED.
  - intros rho TYPED' SOLVES. rewrite ACCUMULATED. rewrite solves_app. split.
    + apply solves_compose; [exact TYPED' | exact SOUND].
    + unfold kernel_constraints in SOLVES. rewrite PENDING, POSTPONED, app_nil_r in SOLVES. now rewrite _solves_instantiate_closed_problem with (TYPED := TYPED') in SOLVES.
  - intros sigma' TYPED' SOLVES. rewrite solves_app in SOLVES. destruct SOLVES as (SOLVES & SOLVES').
    obtain [rho TYPED_RHO FACTOR] with TYPED' SOLVES by GENERAL.
    set (rho' := fun X : meta => if in_dec meta_hasEqDec X (assignment_support sigma (problem_metas Es)) then rho X else sigma' X).
    assert (TYPED_RHO' : assignment_typed rho').
    { intros X. unfold rho'. des_ifs. }
    assert (FACTOR' : assignment_equiv_on (problem_metas Es) sigma' (assignment_compose rho' sigma)).
    { intros X IN. eapply equality_transitive; [now apply FACTOR | ].
      unfold assignment_compose. apply _instantiate_closed_equiv_on; [exact TYPED_RHO | exact TYPED_RHO' | apply TYPED | ].
      intros X' IN'. unfold rho'. destruct (in_dec meta_hasEqDec X' (assignment_support sigma (problem_metas Es))) as [SUPPORT | NOT_IN].
      - apply equality_refl. apply TYPED_RHO.
      - exfalso. apply NOT_IN. rewrite assignment_support_spec. now exists X.
    }
    assert (FACTOR'' : assignment_equiv_on (problem_metas Es') sigma' (assignment_compose rho' sigma)).
    { intros X IN. destruct (in_dec meta_hasEqDec X (problem_metas Es)) as [IN' | NOT_IN].
      - now apply FACTOR'.
      - unfold assignment_compose. rewrite FRAME by exact NOT_IN.
        eapply equality_transitive with (M' := rho' X).
        + unfold rho'. destruct (in_dec meta_hasEqDec X (assignment_support sigma (problem_metas Es))) as [SUPPORT | NOT_IN'].
          * rewrite assignment_support_spec in SUPPORT. destruct SUPPORT as (X' & IN' & SUPPORT).
            exfalso. exact (DISJOINT X IN NOT_IN X' IN' SUPPORT).
          * apply equality_refl. apply TYPED'.
        + apply equality_symmetric. exact (assignment_compose_identity_right rho' X TYPED_RHO').
    }
    eapply residual_solution_intro with (rho := rho').
    + exact TYPED_RHO'.
    + unfold kernel_constraints. rewrite PENDING, POSTPONED, app_nil_r. rewrite _solves_instantiate_closed_problem; [ | exact TYPED_RHO'].
      eapply solves_equiv_on; [exact TYPED' | | exact FACTOR'' | exact SOLVES'].
      apply assignment_compose_typed; [exact TYPED_RHO' | exact TYPED].
    + rewrite ACCUMULATED, problem_metas_app. intros X IN. rewrite in_app_iff in IN.
      destruct IN as [IN | IN]; [now apply FACTOR' | now apply FACTOR''].
Qed.

(** The previous support [Xs] lies below [n], so the next index scans only
    the new input and its instantiation. *)
Definition resume (Es : problem) (Es' : problem) (sigma : assignment) (Es'' : problem) (Xs : list meta) (n : nat) : kernel_state :=
  {|
    active_metas := nodup meta_hasEqDec (Xs ++ problem_metas Es' ++ problem_metas Es'');
    pending_equations := Es'';
    postponed_equations := [];
    accumulated_assignment := sigma;
    next_meta := max n (S (maxs (map fst (problem_metas Es' ++ problem_metas Es''))))
  |}.

Definition ready (s : kernel_state) : bool :=
  forallb equation_patternb s.(pending_equations).

Lemma ready_spec (s : kernel_state)
  : ready s = true <-> Forall equation_pattern s.(pending_equations).
Proof.
  unfold ready. rewrite forallb_forall, Forall_forall. split; intros PATTERN E IN.
  - rewrite <- equation_patternb_spec. now apply PATTERN.
  - rewrite equation_patternb_spec. now apply PATTERN.
Qed.

Lemma resume_state_well_formed (Es : problem) (Es' : problem) (sigma : assignment) (Es'' : problem) (Xs : list meta) (n : nat)
  (TYPED : assignment_typed sigma)
  (PENDING : Es'' = _instantiate_closed_problem sigma TYPED Es')
  (SUPPORT : forall X, In X (problem_metas (Es ++ Es')) -> incl (metas (sigma X)) (Xs ++ problem_metas Es'))
  (BOUND : forall X, In X Xs -> fst X < n)
  : state_well_formed (Es ++ Es') (resume Es Es' sigma Es'' Xs n).
Proof.
  econs; simpl; unfold kernel_constraints; simpl; rewrite ?app_nil_r.
  - exact TYPED.
  - rewrite PENDING. apply _instantiate_closed_problem_normal.
  - apply NoDup_nodup.
  - intros X IN. rewrite nodup_In, in_app_iff in IN. destruct IN as [IN | IN].
    + obtain LT with IN by BOUND. lia.
    + assert (IN' : In (fst X) (map fst (problem_metas Es' ++ problem_metas Es''))) by now apply in_map.
      obtain LE with IN' by in_maxs_ge. lia.
  - intros X IN. rewrite nodup_In, !in_app_iff. tauto.
  - intros X IN X' IN'. obtain SUPPORT' with IN IN' by SUPPORT.
    rewrite in_app_iff in SUPPORT'. rewrite nodup_In, !in_app_iff. tauto.
Qed.

End EXTENSION.

End HOPUSessionExtension.

Module HOPUSessionFresh.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUSessionCore.
Import HOPUSessionRenaming.

Section FRESHNESS.

Context {L : language}.

#[local] Abbreviation session := (session (L := L)).
#[local] Abbreviation problem := (problem (L := L)).

Lemma assignment_image_bound (s : session) (X : meta) (X' : meta)
  (VALID : valid s)
  (IN : In X (problem_metas s.(constraints)))
  (SUPPORT : In X' (metas (assignment s X)))
  : fst X' < s.(fresh).
Proof.
  rewrite assignment_eq in SUPPORT by exact VALID.
  destruct VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
  obtain [SUPPORT' | EQ] with SUPPORT by assignment_of_list_support.
  - now apply SUPPORT_BOUND.
  - subst X'. now apply INPUT_BOUND.
Qed.

(** Reserve unused indices without renaming the existing residual namespace. *)
Definition reserve (s : session) (n : nat) : session :=
  {|
    constraints := s.(constraints);
    bindings := s.(bindings);
    fresh := Nat.max s.(fresh) n
  |}.

Lemma reserve_assignment (s : session) (n : nat) (X : meta)
  (VALID : valid s)
  : assignment (reserve s n) X = assignment s X.
Proof.
  rewrite assignment_eq with (s := s) by exact VALID.
  apply assignment_eq_bounded with (s := reserve s n). intros X' IN. simpl in IN |- *.
  obtain LT with VALID IN by domain_bound. lia.
Qed.

Lemma reserve_valid (s : session) (n : nat)
  (VALID : valid s)
  : valid (reserve s n).
Proof.
  pose proof VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND]. econs; simpl.
  - exact TYPED.
  - exact DOMAIN.
  - exact COVERS.
  - eapply most_general_ext; [ | | exact GENERAL].
    + now apply assignment_finite_typed.
    + intros X IN. now apply reserve_assignment.
  - intros X IN. obtain BOUND with IN by INPUT_BOUND. lia.
  - intros X IN. obtain BOUND with IN by SUPPORT_BOUND. lia.
Qed.

(** The domain of a valid session lists the original metavariables of its
    constraints, so it is reused instead of collecting them again. *)
Definition rebase (s : session) (n : nat) : session :=
  {|
    constraints := s.(constraints);
    bindings := snapshot (map fst s.(bindings)) (assignment_compose (forward (map fst s.(bindings)) n) (assignment s));
    fresh := n + s.(fresh)
  |}.

Lemma rebase_assignment (s : session) (n : nat) (X : meta)
  (VALID : valid s)
  (IN : In X (map fst s.(bindings)))
  : assignment (rebase s n) X = assignment_compose (forward (map fst s.(bindings)) n) (assignment s) X.
Proof.
  rewrite assignment_below; [now apply snapshot_lookup | ].
  simpl. obtain LT with VALID IN by domain_bound. lia.
Qed.

Lemma rebase_valid (s : session) (n : nat)
  (VALID : valid s)
  (LE : s.(fresh) <= n)
  : valid (rebase s n).
Proof.
  pose proof VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND]. econs; simpl.
  - apply snapshot_typed. apply assignment_compose_typed; [apply forward_typed | ].
    now apply HOPUSessionCore.assignment_typed.
  - rewrite snapshot_domain. exact DOMAIN.
  - rewrite snapshot_domain. exact COVERS.
  - eapply most_general_ext with (sigma := assignment_of_list (rebase s n).(bindings)).
    + apply assignment_finite_typed. apply snapshot_typed.
      apply assignment_compose_typed; [apply forward_typed | now apply HOPUSessionCore.assignment_typed].
    + intros X IN. apply assignment_eq_bounded. intros X' IN'. simpl in IN' |- *.
      rewrite snapshot_domain in IN'. obtain LT with VALID IN' by domain_bound. lia.
    + apply most_general_snapshot; [exact COVERS | ]. apply most_general_forward; [exact GENERAL | ].
      intros X IN X' IN'. obtain BOUND with VALID IN IN' by assignment_image_bound. lia.
  - intros X IN. obtain BOUND with IN by INPUT_BOUND. lia.
  - intros X IN. change (In X (binding_support (snapshot (map fst s.(bindings)) (assignment_compose (forward (map fst s.(bindings)) n) (assignment s))))) in IN.
    rewrite snapshot_support in IN. destruct IN as (X' & IN & IN').
    eapply _closed_forward_bound; [ | exact IN'].
    intros X'' IN''. eapply assignment_image_bound with (X := X'); [exact VALID | now apply DOMAIN | exact IN''].
Qed.

(** Only a collision between a new original and an existing private residual
    requires renaming. Unrelated extensions retain the current namespace. A
    metavariable at or above the fresh bound is neither bound nor in the
    support of a valid session, so it is not looked up. *)
Definition collision (s : session) (Es : problem) : bool :=
  let Xs' := support s in
  if L.null Xs' then
    false
  else
    let Xs := map fst s.(bindings) in
    existsb (fun X => if s.(fresh) <=? fst X then false else negb (meta_member X Xs) && meta_member X Xs') (problem_metas Es).

Lemma collision_spec (s : session) (Es : problem)
  (VALID : valid s)
  : collision s Es = true <-> (exists X, In X (problem_metas Es) /\ ~ In X (map fst s.(bindings)) /\ In X (support s)).
Proof.
  unfold collision. destruct (L.null (support s)) eqn: EMPTY.
  { rewrite L.null_spec in EMPTY. rewrite EMPTY. split; [discriminate | ].
    intros (X & IN & NOT_IN & SUPPORT). contradiction.
  }
  rewrite existsb_exists. split.
  - intros (X & IN & CHECK). destruct (s.(fresh) <=? fst X); [discriminate | ].
    rewrite andb_true_iff, negb_true_iff in CHECK. destruct CHECK as (OLD & SUPPORT).
    exists X. splits; [exact IN | | now rewrite <- meta_member_spec].
    intros IN'. assert (OLD' : meta_member X (map fst s.(bindings)) = true) by now rewrite meta_member_spec.
    congruence.
  - intros (X & IN & NOT_IN & SUPPORT). exists X. split; [exact IN | ].
    assert (FRESH : (s.(fresh) <=? fst X) = false).
    { rewrite Nat.leb_gt. destruct VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND]. now apply SUPPORT_BOUND. }
    rewrite FRESH, andb_true_iff, negb_true_iff. split; [ | now rewrite meta_member_spec].
    destruct (meta_member X (map fst s.(bindings))) eqn: OLD; [ | reflexivity].
    exfalso. apply NOT_IN. now rewrite <- meta_member_spec.
Qed.

Definition prepare_session (s : session) (Es : problem) : session :=
  if collision s Es then rebase s (Nat.max s.(fresh) (S (maxs (map fst (problem_metas Es))))) else s.

Corollary prepare_session_constraints (s : session) (Es : problem)
  : (prepare_session s Es).(constraints) = s.(constraints).
Proof.
  unfold prepare_session. des_ifs.
Qed.

Corollary prepare_session_fresh (s : session) (Es : problem)
  : s.(fresh) <= (prepare_session s Es).(fresh).
Proof.
  unfold prepare_session. destruct (collision s Es); simpl; lia.
Qed.

Lemma prepare_session_valid (s : session) (Es : problem)
  (VALID : valid s)
  : valid (prepare_session s Es).
Proof.
  unfold prepare_session. destruct (collision s Es); [ | exact VALID].
  apply rebase_valid; [exact VALID | lia].
Qed.

Lemma prepare_session_disjoint (s : session) (Es : problem)
  (VALID : valid s)
  : forall X, In X (problem_metas Es) -> ~ In X (problem_metas s.(constraints)) -> forall X', In X' (problem_metas s.(constraints)) -> ~ In X (metas (assignment (prepare_session s Es) X')).
Proof.
  pose proof VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
  intros X IN NOT_IN X' IN' SUPPORT. unfold prepare_session in SUPPORT.
  destruct (collision s Es) eqn: COLLISION.
  - rewrite rebase_assignment in SUPPORT by first [exact VALID | now apply COVERS].
    obtain [OLD | BOUND] with SUPPORT by _closed_forward_support.
    + apply NOT_IN. now apply DOMAIN.
    + assert (BOUND' : fst X <= maxs (map fst (problem_metas Es))).
      { apply in_maxs_ge. now apply in_map. }
      lia.
  - rewrite assignment_eq in SUPPORT by exact VALID.
    obtain [SUPPORT' | EQ] with SUPPORT by assignment_of_list_support.
    + assert (COLLISION' : collision s Es = true).
      { rewrite collision_spec by exact VALID. exists X. splits; [exact IN | | exact SUPPORT'].
        intros IN''. apply NOT_IN. now apply DOMAIN.
      }
      congruence.
    + subst X'. contradiction.
Qed.

End FRESHNESS.

End HOPUSessionFresh.

Module HOPUSession.

Include HOPUSessionCore.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUInvariants.
Import HOPUSolver.

Section API.

Context {L : language}.

#[local] Abbreviation session := (session (L := L)).
#[local] Abbreviation kernel_failure := (kernel_failure (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).

Variant answer : Type :=
  | solved (s : session)
  | failed (reason : kernel_failure).

Definition is_solved (result : answer) : bool :=
  match result with
  | solved _ => true
  | failed _ => false
  end.

Definition get_session (result : answer)
  (SUCCESS : is_solved result = true)
  : session.
Proof.
  destruct result as [s | reason]; [exact s | discriminate SUCCESS].
Defined.

Corollary get_session_spec (result : answer)
  (SUCCESS : is_solved result = true)
  : result = solved (get_session result SUCCESS).
Proof.
  destruct result as [s | reason]; [reflexivity | discriminate SUCCESS].
Qed.

Definition finish (s : session) (Es : problem) (st : kernel_state) : answer :=
  match HOPUSessionKernel.run st with
  | HOPUSessionKernel.finished st' => solved (save_extension s Es st')
  | HOPUSessionKernel.stopped reason => failed reason
  end.

(** Only new constraints are passed to the kernel. The previous bindings and
    fresh supply are retained; private residuals are renamed if they collide
    with a newly introduced input metavariable. *)
Definition extend (s : session) (Es : problem) : answer :=
  let s' := HOPUSessionFresh.prepare_session s Es in
  match _instantiate_closed_problem_checked (HOPUSessionCore.assignment s') Es with
  | Some Es' =>
    finish s' Es (HOPUSessionExtension.resume s'.(constraints) Es (HOPUSessionCore.assignment s') Es' (support s') s'.(fresh))
  | None => failed invalid_problem
  end.

Definition solve : problem -> answer :=
  extend empty.

(** Import an independent result through its original constraints. The left
    session is resumed; the right constraints are replayed without importing
    their private residual namespace. Shared original metavariables stay shared. *)
Definition merge (s : session) (s' : session) : answer :=
  extend s s'.(constraints).

(** Pattern support after applying the current assignment and NbE guarantees
    completeness. Other inputs use the same kernel with postponement. *)
Definition supported (s : session) (Es : problem) : Prop :=
  forall Es', _instantiate_closed_problem_checked (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s Es)) Es = Some Es' -> Forall equation_pattern Es'.

(** Anchored matching is read on the residual problem obtained from the current
    assignment after rebasing, not on the raw new input: every right side is
    ground and every metavariable has an accessible anchor. *)
Definition supported_anchored (s : session) (Es : problem) : Prop :=
  forall Es', _instantiate_closed_problem_checked (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s Es)) Es = Some Es' -> (forall E : equation (L := extended_language), In E Es' -> metas E.(equation_rhs) = []) /\ anchor_coverage Es'.

Definition supported_anchoredb (s : session) (Es : problem) : bool :=
  match _instantiate_closed_problem_checked (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s Es)) Es with
  | Some Es' => forallb (fun E : equation (L := extended_language) => L.null (metas E.(equation_rhs))) Es' && forallb (fun X : meta => meta_member X (problem_accessible_metas Es')) (problem_metas Es')
  | None => true
  end.

Lemma supported_anchoredb_spec (s : session) (Es : problem)
  (CHECK : supported_anchoredb s Es = true)
  : supported_anchored s Es.
Proof.
  unfold supported_anchoredb in CHECK. intros Es' INSTANTIATE. rewrite INSTANTIATE in CHECK.
  rewrite andb_true_iff, !forallb_forall in CHECK. destruct CHECK as [GROUND COVER]. split.
  - intros E IN. pose proof (GROUND E IN) as NULL. rewrite L.null_spec in NULL. exact NULL.
  - intros X IN. rewrite <- problem_accessible_metas_spec, <- meta_member_spec. now apply COVER.
Qed.

Lemma resume_correct (s : session) (Es : problem) (Es' : problem)
  (VALID : valid s)
  (CHECK : _instantiate_closed_problem_checked (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s Es)) Es = Some Es')
  : let s' := HOPUSessionFresh.prepare_session s Es in state_correct (s'.(constraints) ++ Es) (HOPUSessionExtension.resume s'.(constraints) Es (HOPUSessionCore.assignment s') Es' (support s') s'.(fresh)) /\ state_well_formed (s'.(constraints) ++ Es) (HOPUSessionExtension.resume s'.(constraints) Es (HOPUSessionCore.assignment s') Es' (support s') s'.(fresh)).
Proof.
  assert (VALID' : valid (HOPUSessionFresh.prepare_session s Es)) by now apply HOPUSessionFresh.prepare_session_valid.
  obtain TYPED with VALID' by HOPUSessionCore.assignment_typed.
  obtain PENDING with TYPED CHECK by _instantiate_closed_problem_checked_unique.
  assert (BOUND : forall X, In X (support (HOPUSessionFresh.prepare_session s Es)) -> fst X < (HOPUSessionFresh.prepare_session s Es).(fresh)).
  { destruct VALID' as [TYPED' DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND]. exact SUPPORT_BOUND. }
  split.
  - eapply HOPUSessionExtension.resume_state_correct with (sigma := HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s Es)) (TYPED := TYPED).
    + destruct VALID' as [TYPED' DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND]. exact GENERAL.
    + intros X NOT_IN. apply assignment_frame; [exact VALID' | exact NOT_IN].
    + rewrite HOPUSessionFresh.prepare_session_constraints. apply HOPUSessionFresh.prepare_session_disjoint. exact VALID.
    + reflexivity.
    + exact PENDING.
    + reflexivity.
  - eapply HOPUSessionExtension.resume_state_well_formed with (TYPED := TYPED); [exact PENDING | | exact BOUND].
    intros X IN X' IN'. rewrite assignment_eq in IN' by exact VALID'.
    rewrite HOPUSessionExtension.problem_metas_app, in_app_iff in IN.
    destruct IN as [IN | IN].
    + apply in_or_app. left. apply assignment_of_list_bound_support with (X := X); [ | exact IN'].
      destruct VALID' as [TYPED' DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND]. now apply COVERS.
    + obtain [SUPPORT | EQ] with IN' by assignment_of_list_support.
      * apply in_or_app. now left.
      * subst X'. apply in_or_app. now right.
Qed.

Lemma finish_valid (s : session) (Es : problem) (st : kernel_state) (s' : session)
  (VALID : valid s)
  (CORRECT : state_correct (s.(constraints) ++ Es) st)
  (WELL_FORMED : state_well_formed (s.(constraints) ++ Es) st)
  (ACCUMULATED : st.(accumulated_assignment) = HOPUSessionCore.assignment s)
  (RUN : finish s Es st = solved s')
  : valid s'.
Proof.
  unfold finish in RUN. destruct (HOPUSessionKernel.run st) as [st' | reason] eqn: RESULT; [ | discriminate].
  injection RUN as <-. apply save_extension_valid; [exact VALID | | | ].
  - intros X BOUND GROUND. rewrite <- ACCUMULATED.
    eapply HOPUSessionKernel.run_ground_image; [ | exact RESULT].
    rewrite ACCUMULATED. now apply assignment_ground.
  - eapply HOPUSessionKernel.run_most_general; eassumption.
  - obtain (CORRECT' & WELL_FORMED') with CORRECT WELL_FORMED RESULT by HOPUSessionKernel.run_preserves. exact WELL_FORMED'.
Qed.

Corollary finish_constraints (s : session) (Es : problem) (st : kernel_state) (s' : session)
  (RUN : finish s Es st = solved s')
  : s'.(constraints) = s.(constraints) ++ Es.
Proof.
  unfold finish in RUN. destruct (HOPUSessionKernel.run st); inv RUN.
  reflexivity.
Qed.

Lemma finish_fresh (s : session) (Es : problem) (st : kernel_state) (s' : session)
  (RUN : finish s Es st = solved s')
  : st.(next_meta) <= s'.(fresh).
Proof.
  unfold finish in RUN. destruct (HOPUSessionKernel.run st) as [st' | reason] eqn: RESULT; [ | discriminate].
  injection RUN as <-. obtain LE with RESULT by HOPUSessionKernel.run_supply.
  unfold save_extension. simpl. lia.
Qed.

Lemma finish_no_invalid (s : session) (Es : problem) (st : kernel_state)
  (WELL_FORMED : state_well_formed (s.(constraints) ++ Es) st)
  (PATTERN : state_pattern st)
  : finish s Es st ≠ failed invalid_problem.
Proof.
  unfold finish. destruct (HOPUSessionKernel.run st) as [st' | reason] eqn: RESULT; [discriminate | ].
  intros RUN. injection RUN as EQ. subst reason. eapply run_kernel_no_invalid; [exact WELL_FORMED | exact PATTERN | ].
  rewrite <- HOPUSessionKernel.run_erases, RESULT. reflexivity.
Qed.

Lemma finish_failure (s : session) (Es : problem) (st : kernel_state) (reason : kernel_failure)
  (CORRECT : state_correct (s.(constraints) ++ Es) st)
  (WELL_FORMED : state_well_formed (s.(constraints) ++ Es) st)
  (REASON : reason ≠ invalid_problem)
  (RUN : finish s Es st = failed reason)
  : forall sigma, HOPU.assignment_typed sigma -> ~ solves sigma (s.(constraints) ++ Es).
Proof.
  unfold finish in RUN. destruct (HOPUSessionKernel.run st) as [st' | reason'] eqn: RESULT; [discriminate | ].
  injection RUN as <-. eapply HOPUSessionKernel.run_failure; eassumption.
Qed.

Lemma finish_anchored_no_invalid (s : session) (Es : problem) (st : kernel_state)
  (WELL_FORMED : state_well_formed (s.(constraints) ++ Es) st)
  (ANCHORED : state_anchored st)
  : finish s Es st ≠ failed invalid_problem.
Proof.
  unfold finish. destruct (HOPUSessionKernel.run st) as [st' | reason] eqn: RESULT; [discriminate | ].
  intros RUN. injection RUN as EQ. subst reason. eapply run_kernel_anchored_no_invalid; [exact WELL_FORMED | exact ANCHORED | ].
  rewrite <- HOPUSessionKernel.run_erases, RESULT. reflexivity.
Qed.

Lemma extend_valid (s : session) (Es : problem) (s' : session)
  (VALID : valid s)
  (RUN : extend s Es = solved s')
  : valid s'.
Proof.
  unfold extend in RUN. destruct (_instantiate_closed_problem_checked _ Es) as [Es' | ] eqn: CHECK; [ | discriminate].
  obtain (CORRECT & WELL_FORMED) with VALID CHECK by resume_correct.
  eapply finish_valid; [ | exact CORRECT | exact WELL_FORMED | reflexivity | exact RUN].
  now apply HOPUSessionFresh.prepare_session_valid.
Qed.

Lemma extend_constraints (s : session) (Es : problem) (s' : session)
  (RUN : extend s Es = solved s')
  : s'.(constraints) = s.(constraints) ++ Es.
Proof.
  unfold extend in RUN. destruct (_instantiate_closed_problem_checked _ Es) as [Es' | ]; [ | discriminate].
  obtain EQ with RUN by finish_constraints. rewrite HOPUSessionFresh.prepare_session_constraints in EQ. exact EQ.
Qed.

Lemma extend_fresh (s : session) (Es : problem) (s' : session)
  (RUN : extend s Es = solved s')
  : s.(fresh) <= s'.(fresh).
Proof.
  unfold extend in RUN. destruct (_instantiate_closed_problem_checked _ Es) as [Es' | ]; [ | discriminate].
  obtain LE with RUN by finish_fresh. simpl in LE.
  pose proof (HOPUSessionFresh.prepare_session_fresh s Es) as LE'. lia.
Qed.

Lemma extend_most_general (s : session) (Es : problem) (s' : session)
  (VALID : valid s)
  (RUN : extend s Es = solved s')
  : most_general (s.(constraints) ++ Es) (HOPUSessionCore.assignment s').
Proof.
  obtain [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND] with VALID RUN by extend_valid.
  rewrite extend_constraints with (s := s) (Es := Es) in GENERAL by exact RUN. exact GENERAL.
Qed.

Lemma extend_failure (s : session) (Es : problem) (reason : kernel_failure)
  (VALID : valid s)
  (SUPPORTED : supported s Es)
  (RUN : extend s Es = failed reason)
  : forall sigma, HOPU.assignment_typed sigma -> ~ solves sigma (s.(constraints) ++ Es).
Proof.
  assert (VALID' : valid (HOPUSessionFresh.prepare_session s Es)) by now apply HOPUSessionFresh.prepare_session_valid.
  obtain TYPED with VALID' by HOPUSessionCore.assignment_typed.
  assert (CHECK : _instantiate_closed_problem_checked _ Es = Some (_instantiate_closed_problem _ TYPED Es)) by now apply _instantiate_closed_problem_checked_complete.
  obtain PATTERN with CHECK by SUPPORTED.
  unfold extend in RUN. rewrite CHECK in RUN.
  obtain (CORRECT & WELL_FORMED) with VALID CHECK by resume_correct.
  rewrite <- HOPUSessionFresh.prepare_session_constraints with (Es := Es).
  eapply finish_failure; [exact CORRECT | exact WELL_FORMED | | exact RUN].
  intros EQ. subst reason. eapply finish_no_invalid; [exact WELL_FORMED | | exact RUN].
  econs; [exact PATTERN | reflexivity].
Qed.

Lemma extend_complete (s : session) (Es : problem) (sigma : HOPU.assignment)
  (VALID : valid s)
  (SUPPORTED : supported s Es)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : solves sigma (s.(constraints) ++ Es))
  : exists s', extend s Es = solved s' /\ most_general (s.(constraints) ++ Es) (HOPUSessionCore.assignment s').
Proof.
  destruct (extend s Es) as [s' | reason] eqn: RUN.
  - exists s'. split; [reflexivity | ]. eapply extend_most_general; eassumption.
  - exfalso. exact (extend_failure s Es reason VALID SUPPORTED RUN sigma TYPED SOLVES).
Qed.

Lemma extend_solution_iff (s : session) (Es : problem) (s' : session) (sigma : HOPU.assignment)
  (VALID : valid s)
  (RUN : extend s Es = solved s')
  (TYPED : HOPU.assignment_typed sigma)
  : solves sigma (s.(constraints) ++ Es) <-> factors_through (problem_metas (s.(constraints) ++ Es)) sigma (HOPUSessionCore.assignment s').
Proof.
  obtain [TYPED' SOUND GENERAL] with VALID RUN by extend_most_general. split.
  - intros SOLVES. now apply GENERAL.
  - intros [rho TYPED_RHO FACTOR].
    eapply solves_equiv_on with (sigma := assignment_compose rho (HOPUSessionCore.assignment s')).
    + apply assignment_compose_typed; [exact TYPED_RHO | exact TYPED'].
    + exact TYPED.
    + intros X IN. apply equality_symmetric. now apply FACTOR.
    + apply solves_compose; [exact TYPED_RHO | exact SOUND].
Qed.

Lemma extend_no_invalid (s : session) (Es : problem)
  (VALID : valid s)
  (SUPPORTED : supported s Es)
  : extend s Es ≠ failed invalid_problem.
Proof.
  assert (VALID' : valid (HOPUSessionFresh.prepare_session s Es)) by now apply HOPUSessionFresh.prepare_session_valid.
  obtain TYPED with VALID' by HOPUSessionCore.assignment_typed.
  assert (CHECK : _instantiate_closed_problem_checked _ Es = Some (_instantiate_closed_problem _ TYPED Es)) by now apply _instantiate_closed_problem_checked_complete.
  obtain PATTERN with CHECK by SUPPORTED.
  unfold extend. rewrite CHECK.
  obtain (CORRECT & WELL_FORMED) with VALID CHECK by resume_correct.
  eapply finish_no_invalid; [exact WELL_FORMED | ]. econs; [exact PATTERN | reflexivity].
Qed.

Lemma extend_anchored_no_invalid (s : session) (Es : problem)
  (VALID : valid s)
  (ANCHORED : supported_anchored s Es)
  : extend s Es ≠ failed invalid_problem.
Proof.
  assert (VALID' : valid (HOPUSessionFresh.prepare_session s Es)) by now apply HOPUSessionFresh.prepare_session_valid.
  obtain TYPED with VALID' by HOPUSessionCore.assignment_typed.
  assert (CHECK : _instantiate_closed_problem_checked _ Es = Some (_instantiate_closed_problem _ TYPED Es)) by now apply _instantiate_closed_problem_checked_complete.
  obtain (MATCHING & COVERAGE) with CHECK by ANCHORED.
  unfold extend. rewrite CHECK.
  obtain (CORRECT & WELL_FORMED) with VALID CHECK by resume_correct.
  eapply finish_anchored_no_invalid; [exact WELL_FORMED | ].
  econs; simpl; unfold kernel_constraints; simpl; rewrite ?app_nil_r.
  - exact MATCHING.
  - exact COVERAGE.
  - intros E IN. contradiction.
Qed.

Lemma extend_anchored_failure (s : session) (Es : problem) (reason : kernel_failure)
  (VALID : valid s)
  (ANCHORED : supported_anchored s Es)
  (RUN : extend s Es = failed reason)
  : forall sigma, HOPU.assignment_typed sigma -> ~ solves sigma (s.(constraints) ++ Es).
Proof.
  assert (REASON : reason ≠ invalid_problem).
  { intros EQ. subst reason. eapply extend_anchored_no_invalid; [exact VALID | exact ANCHORED | exact RUN]. }
  assert (VALID' : valid (HOPUSessionFresh.prepare_session s Es)) by now apply HOPUSessionFresh.prepare_session_valid.
  obtain TYPED with VALID' by HOPUSessionCore.assignment_typed.
  assert (CHECK : _instantiate_closed_problem_checked _ Es = Some (_instantiate_closed_problem _ TYPED Es)) by now apply _instantiate_closed_problem_checked_complete.
  unfold extend in RUN. rewrite CHECK in RUN.
  obtain (CORRECT & WELL_FORMED) with VALID CHECK by resume_correct.
  rewrite <- HOPUSessionFresh.prepare_session_constraints with (Es := Es).
  eapply finish_failure; [exact CORRECT | exact WELL_FORMED | exact REASON | exact RUN].
Qed.

Lemma extend_anchored_complete (s : session) (Es : problem) (sigma : HOPU.assignment)
  (VALID : valid s)
  (ANCHORED : supported_anchored s Es)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : solves sigma (s.(constraints) ++ Es))
  : exists s', extend s Es = solved s' /\ most_general (s.(constraints) ++ Es) (HOPUSessionCore.assignment s').
Proof.
  destruct (extend s Es) as [s' | reason] eqn: RUN.
  - exists s'. split; [reflexivity | ]. eapply extend_most_general; eassumption.
  - exfalso. exact (extend_anchored_failure s Es reason VALID ANCHORED RUN sigma TYPED SOLVES).
Qed.

Corollary solve_valid (Es : problem) (s : session)
  (RUN : solve Es = solved s)
  : valid s.
Proof.
  eapply extend_valid; [apply empty_valid | exact RUN].
Qed.

Corollary solve_constraints (Es : problem) (s : session)
  (RUN : solve Es = solved s)
  : s.(constraints) = Es.
Proof.
  exact (extend_constraints empty Es s RUN).
Qed.

Corollary solve_most_general (Es : problem) (s : session)
  (RUN : solve Es = solved s)
  : most_general Es (HOPUSessionCore.assignment s).
Proof.
  eapply extend_most_general with (s := empty); [apply empty_valid | exact RUN].
Qed.

Corollary solve_complete (Es : problem) (sigma : HOPU.assignment)
  (SUPPORTED : supported empty Es)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : solves sigma Es)
  : exists s, solve Es = solved s /\ most_general Es (HOPUSessionCore.assignment s).
Proof.
  eapply extend_complete with (s := empty); [apply empty_valid | exact SUPPORTED | exact TYPED | exact SOLVES].
Qed.

Lemma solve_extend_most_general (Es : problem) (Es' : problem) (s : session) (s' : session)
  (SOLVE : solve Es = solved s)
  (EXTEND : extend s Es' = solved s')
  : most_general (Es ++ Es') (HOPUSessionCore.assignment s').
Proof.
  obtain VALID with SOLVE by solve_valid.
  obtain GENERAL with VALID EXTEND by extend_most_general.
  rewrite solve_constraints with (Es := Es) in GENERAL by exact SOLVE. exact GENERAL.
Qed.

Lemma solve_extend_solution_iff (Es : problem) (Es' : problem) (s : session) (s' : session) (sigma : HOPU.assignment)
  (SOLVE : solve Es = solved s)
  (EXTEND : extend s Es' = solved s')
  (TYPED : HOPU.assignment_typed sigma)
  : solves sigma (Es ++ Es') <-> factors_through (problem_metas (Es ++ Es')) sigma (HOPUSessionCore.assignment s').
Proof.
  obtain VALID with SOLVE by solve_valid.
  rewrite <- solve_constraints with (s := s) (Es := Es) by exact SOLVE.
  eapply extend_solution_iff; eassumption.
Qed.

Corollary merge_valid (s : session) (s' : session) (s'' : session)
  (VALID : valid s)
  (RUN : merge s s' = solved s'')
  : valid s''.
Proof.
  eapply extend_valid; [exact VALID | exact RUN].
Qed.

Corollary merge_most_general (s : session) (s' : session) (s'' : session)
  (VALID : valid s)
  (RUN : merge s s' = solved s'')
  : most_general (s.(constraints) ++ s'.(constraints)) (HOPUSessionCore.assignment s'').
Proof.
  eapply extend_most_general; [exact VALID | exact RUN].
Qed.

Lemma solves_permutation (sigma : HOPU.assignment) (Es : problem) (Es' : problem)
  (PERM : Permutation Es Es')
  : solves sigma Es <-> solves sigma Es'.
Proof.
  split; intros SOLVES E IN; apply SOLVES.
  - exact (Permutation_in E (Permutation_sym PERM) IN).
  - eapply Permutation_in; eassumption.
Qed.

Lemma problem_metas_permutation (Es : problem) (Es' : problem)
  (PERM : Permutation Es Es')
  : Permutation (problem_metas Es) (problem_metas Es').
Proof.
  now apply Permutation_flat_map.
Qed.

Lemma most_general_mutual_factors (Es : problem) (Es' : problem) (sigma : HOPU.assignment) (sigma' : HOPU.assignment)
  (PERM : Permutation Es Es')
  (MGU : most_general Es sigma)
  (MGU' : most_general Es' sigma')
  (Xs := problem_metas Es)
  : factors_through Xs sigma sigma' /\ factors_through Xs sigma' sigma.
Proof.
  destruct MGU as [TYPED SOLVES GENERAL], MGU' as [TYPED' SOLVES' GENERAL'].
  rewrite solves_permutation with (PERM := PERM) in SOLVES. rewrite <- solves_permutation with (PERM := PERM) in SOLVES'.
  subst Xs. split.
  - obtain [rho TYPED_RHO FACTOR] with TYPED SOLVES by GENERAL'.
    eapply factors_through_intro with (rho := rho); [exact TYPED_RHO | intros X IN]. apply FACTOR.
    eapply Permutation_in; [ | exact IN]. now apply problem_metas_permutation.
  - now apply GENERAL.
Qed.

Corollary solves_app_comm (sigma : HOPU.assignment) (Es : problem) (Es' : problem)
  : solves sigma (Es ++ Es') <-> solves sigma (Es' ++ Es).
Proof.
  rewrite !solves_app. tauto.
Qed.

(** Each result factors through the other on the metavariables of the two inputs. *)
Theorem merge_mutual_factors (s : session) (s' : session) (s'' : session) (s''' : session)
  (VALID : valid s)
  (VALID' : valid s')
  (RUN : merge s s' = solved s'')
  (RUN' : merge s' s = solved s''')
  (Xs := problem_metas (s.(constraints) ++ s'.(constraints)))
  : factors_through Xs (HOPUSessionCore.assignment s'') (HOPUSessionCore.assignment s''') /\ factors_through Xs (HOPUSessionCore.assignment s''') (HOPUSessionCore.assignment s'').
Proof.
  obtain GENERAL with VALID RUN by merge_most_general. obtain GENERAL' with VALID' RUN' by merge_most_general.
  subst Xs. eapply most_general_mutual_factors; [apply Permutation_app_comm | exact GENERAL | exact GENERAL'].
Qed.

Corollary merge_complete (s : session) (s' : session) (sigma : HOPU.assignment)
  (VALID : valid s)
  (SUPPORTED : supported s s'.(constraints))
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : solves sigma (s.(constraints) ++ s'.(constraints)))
  : exists s'', merge s s' = solved s'' /\ most_general (s.(constraints) ++ s'.(constraints)) (HOPUSessionCore.assignment s'').
Proof.
  eapply extend_complete; eassumption.
Qed.

Theorem merge_success_swap_supported (s : session) (s' : session) (s'' : session)
  (VALID : valid s)
  (VALID' : valid s')
  (RUN : merge s s' = solved s'')
  (SUPPORTED : supported s' s.(constraints))
  : exists s''', merge s' s = solved s'''.
Proof.
  obtain [TYPED SOLVES _] with VALID RUN by merge_most_general.
  rewrite solves_app_comm in SOLVES.
  obtain (s''' & RUN' & _) with VALID' SUPPORTED TYPED SOLVES by merge_complete.
  now exists s'''.
Qed.

Corollary merge_constraints (s : session) (s' : session) (s'' : session)
  (RUN : merge s s' = solved s'')
  : s''.(constraints) = s.(constraints) ++ s'.(constraints).
Proof.
  exact (extend_constraints s s'.(constraints) s'' RUN).
Qed.

Lemma merge_assoc_constraints (s : session) (s' : session) (s'' : session) (prefix : session) (suffix : session) (result : session) (result' : session)
  (PREFIX : merge s s' = solved prefix)
  (LEFT : merge prefix s'' = solved result)
  (SUFFIX : merge s' s'' = solved suffix)
  (RIGHT : merge s suffix = solved result')
  : result.(constraints) = result'.(constraints).
Proof.
  rewrite merge_constraints with (RUN := LEFT), merge_constraints with (RUN := RIGHT).
  rewrite merge_constraints with (RUN := PREFIX), merge_constraints with (RUN := SUFFIX).
  now rewrite app_assoc.
Qed.

(** Both successful bracketings have the same original constraints. Only the
    first input needs to be valid because merge replays its right operand. *)
Theorem merge_assoc_mutual_factors (s : session) (s' : session) (s'' : session) (prefix : session) (suffix : session) (result : session) (result' : session)
  (VALID : valid s)
  (PREFIX : merge s s' = solved prefix)
  (LEFT : merge prefix s'' = solved result)
  (SUFFIX : merge s' s'' = solved suffix)
  (RIGHT : merge s suffix = solved result')
  (Xs := problem_metas (s.(constraints) ++ s'.(constraints) ++ s''.(constraints)))
  : factors_through Xs (HOPUSessionCore.assignment result) (HOPUSessionCore.assignment result') /\ factors_through Xs (HOPUSessionCore.assignment result') (HOPUSessionCore.assignment result).
Proof.
  obtain VALID' with VALID PREFIX by merge_valid.
  obtain GENERAL with VALID' LEFT by merge_most_general.
  obtain GENERAL' with VALID RIGHT by merge_most_general.
  rewrite merge_constraints with (RUN := PREFIX), <- app_assoc in GENERAL.
  rewrite merge_constraints with (RUN := SUFFIX) in GENERAL'.
  subst Xs. eapply most_general_mutual_factors; [reflexivity | exact GENERAL | exact GENERAL'].
Qed.

Theorem merge_success_assoc_supported (s : session) (s' : session) (s'' : session) (prefix : session) (result : session)
  (VALID : valid s)
  (VALID' : valid s')
  (PREFIX : merge s s' = solved prefix)
  (LEFT : merge prefix s'' = solved result)
  (SUPPORTED : supported s' s''.(constraints))
  (SUPPORTED' : supported s (s'.(constraints) ++ s''.(constraints)))
  : exists suffix, exists result', merge s' s'' = solved suffix /\ merge s suffix = solved result'.
Proof.
  obtain VALID_PREFIX with VALID PREFIX by merge_valid.
  obtain [TYPED SOLVES _] with VALID_PREFIX LEFT by merge_most_general.
  rewrite merge_constraints with (RUN := PREFIX), <- app_assoc in SOLVES.
  assert (SOLVES_SUFFIX : solves (HOPUSessionCore.assignment result) (s'.(constraints) ++ s''.(constraints))) by now rewrite solves_app in SOLVES.
  obtain (suffix & SUFFIX & _) with VALID' SUPPORTED TYPED SOLVES_SUFFIX by merge_complete.
  rewrite <- merge_constraints with (RUN := SUFFIX) in SUPPORTED', SOLVES.
  obtain (result' & RIGHT & _) with VALID SUPPORTED' TYPED SOLVES by merge_complete.
  now exists suffix, result'.
Qed.

Theorem merge_success_unassoc_supported (s : session) (s' : session) (s'' : session) (suffix : session) (result : session)
  (VALID : valid s)
  (SUFFIX : merge s' s'' = solved suffix)
  (RIGHT : merge s suffix = solved result)
  (SUPPORTED : supported s s'.(constraints))
  (SUPPORTED' : forall prefix, merge s s' = solved prefix -> supported prefix s''.(constraints))
  : exists prefix, exists result', merge s s' = solved prefix /\ merge prefix s'' = solved result'.
Proof.
  obtain [TYPED SOLVES _] with VALID RIGHT by merge_most_general.
  rewrite merge_constraints with (RUN := SUFFIX), app_assoc in SOLVES.
  assert (SOLVES_PREFIX : solves (HOPUSessionCore.assignment result) (s.(constraints) ++ s'.(constraints))) by now rewrite solves_app in SOLVES.
  obtain (prefix & PREFIX & _) with VALID SUPPORTED TYPED SOLVES_PREFIX by merge_complete.
  obtain VALID_PREFIX with VALID PREFIX by merge_valid.
  obtain SUPPORTED_PREFIX with PREFIX by SUPPORTED'.
  rewrite <- merge_constraints with (RUN := PREFIX) in SOLVES.
  obtain (result' & LEFT & _) with VALID_PREFIX SUPPORTED_PREFIX TYPED SOLVES by merge_complete.
  now exists prefix, result'.
Qed.

Definition merge_answers (a : answer) (a' : answer) : answer :=
  match a, a' with
  | solved s, solved s' => merge s s'
  | failed reason, _ | _, failed reason => failed reason
  end.

Inductive merge_tree : Type :=
  | merge_empty
  | merge_leaf (s : session)
  | merge_node (t : merge_tree) (t' : merge_tree).

Fixpoint merge_tree_leaves (t : merge_tree) : list session :=
  match t with
  | merge_empty => []
  | merge_leaf s => [s]
  | merge_node t t' => merge_tree_leaves t ++ merge_tree_leaves t'
  end.

(** The right-associated tree of a list uses one leaf per input session. *)
Fixpoint merge_tree_of_list (ss : list session) : merge_tree :=
  match ss with
  | [] => merge_empty
  | s :: ss' => if L.null ss' then merge_leaf s else merge_node (merge_leaf s) (merge_tree_of_list ss')
  end.

Lemma merge_tree_leaves_of_list (ss : list session)
  : merge_tree_leaves (merge_tree_of_list ss) = ss.
Proof.
  induction ss as [ | s ss IH]; [reflexivity | ].
  destruct ss as [ | s' ss]; [reflexivity | ]. change (s :: merge_tree_leaves (merge_tree_of_list (s' :: ss)) = s :: s' :: ss). now rewrite IH.
Qed.

Fixpoint merge_tree_constraints (t : merge_tree) : problem :=
  match t with
  | merge_empty => []
  | merge_leaf s => s.(constraints)
  | merge_node t t' => merge_tree_constraints t ++ merge_tree_constraints t'
  end.

Fixpoint eval_merge_tree (t : merge_tree) : answer :=
  match t with
  | merge_empty => solved empty
  | merge_leaf s => solved s
  | merge_node t t' =>
    match eval_merge_tree t with
    | solved s => merge_answers (solved s) (eval_merge_tree t')
    | failed reason => failed reason
    end
  end.

Lemma merge_tree_node_solved (t : merge_tree) (t' : merge_tree) (s : session)
  : eval_merge_tree (merge_node t t') = solved s <-> (exists left, exists right, eval_merge_tree t = solved left /\ eval_merge_tree t' = solved right /\ merge left right = solved s).
Proof.
  cbn [eval_merge_tree]. split.
  - destruct (eval_merge_tree t) as [left | reason]; [ | discriminate].
    destruct (eval_merge_tree t') as [right | reason']; [ | discriminate].
    intros MERGE. now exists left, right.
  - intros (left & right & LEFT & RIGHT & MERGE). now rewrite LEFT, RIGHT.
Qed.

Lemma eval_merge_tree_constraints (t : merge_tree) (s : session)
  (RUN : eval_merge_tree t = solved s)
  : s.(constraints) = merge_tree_constraints t.
Proof.
  revert s RUN. induction t as [ | leaf | t IH t' IH']; intros s RUN.
  - now inv RUN.
  - now inv RUN.
  - rewrite merge_tree_node_solved in RUN. destruct RUN as (left & right & LEFT & RIGHT & MERGE).
    obtain EQ with LEFT by IH. obtain EQ' with RIGHT by IH'.
    cbn [merge_tree_constraints]. now rewrite merge_constraints with (RUN := MERGE), EQ, EQ'.
Qed.

Lemma eval_merge_tree_valid (t : merge_tree) (s : session)
  (VALID : Forall valid (merge_tree_leaves t))
  (RUN : eval_merge_tree t = solved s)
  : valid s.
Proof.
  revert s VALID RUN. induction t as [ | leaf | t IH t' IH']; intros s VALID RUN.
  - inv RUN. apply empty_valid.
  - inv RUN. now inv VALID.
  - cbn [merge_tree_leaves] in VALID. rewrite Forall_app in VALID. destruct VALID as (VALID & _).
    rewrite merge_tree_node_solved in RUN. destruct RUN as (left & right & LEFT & _ & MERGE).
    exact (merge_valid left right s (IH left VALID LEFT) MERGE).
Qed.

Theorem eval_merge_tree_most_general (t : merge_tree) (s : session)
  (VALID : Forall valid (merge_tree_leaves t))
  (RUN : eval_merge_tree t = solved s)
  : most_general (merge_tree_constraints t) (HOPUSessionCore.assignment s).
Proof.
  obtain [_ _ _ GENERAL _ _] with VALID RUN by eval_merge_tree_valid.
  now rewrite <- eval_merge_tree_constraints with (RUN := RUN).
Qed.

Lemma merge_tree_constraints_flat_map (t : merge_tree)
  : merge_tree_constraints t = flat_map constraints (merge_tree_leaves t).
Proof.
  induction t as [ | s | t IH t' IH']; simpl; [reflexivity | now rewrite app_nil_r | ].
  now rewrite flat_map_app, IH, IH'.
Qed.

Lemma merge_tree_constraints_permutation (t : merge_tree) (t' : merge_tree)
  (PERM : Permutation (merge_tree_leaves t) (merge_tree_leaves t'))
  : Permutation (merge_tree_constraints t) (merge_tree_constraints t').
Proof.
  rewrite !merge_tree_constraints_flat_map. now apply Permutation_flat_map.
Qed.

(** Leaf order may change the private residual names. Both assignments factor
    through each other on exactly the original metavariables. *)
Theorem merge_tree_mutual_factors (t : merge_tree) (t' : merge_tree) (s : session) (s' : session)
  (VALID : Forall valid (merge_tree_leaves t))
  (PERM : Permutation (merge_tree_leaves t) (merge_tree_leaves t'))
  (RUN : eval_merge_tree t = solved s)
  (RUN' : eval_merge_tree t' = solved s')
  (Xs := problem_metas (merge_tree_constraints t))
  : factors_through Xs (HOPUSessionCore.assignment s) (HOPUSessionCore.assignment s') /\ factors_through Xs (HOPUSessionCore.assignment s') (HOPUSessionCore.assignment s).
Proof.
  assert (VALID' : Forall valid (merge_tree_leaves t')) by now rewrite <- PERM.
  obtain GENERAL with VALID RUN by eval_merge_tree_most_general.
  obtain GENERAL' with VALID' RUN' by eval_merge_tree_most_general.
  obtain PERM' with PERM by merge_tree_constraints_permutation.
  subst Xs. exact (most_general_mutual_factors _ _ _ _ PERM' GENERAL GENERAL').
Qed.

End API.

End HOPUSession.

Module HOPUSessionPatterns.

Import ChurchStyleStlc1.
Import HOPU.
Import HOPUInvariants.
Import HOPUSolver.

Section PATTERNS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation session := (HOPUSessionCore.session (L := L)).
#[local] Abbreviation merge_tree := (HOPUSession.merge_tree (L := L)).
#[local] Abbreviation kernel_state := (kernel_state (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Lemma assignment_compose_pattern (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (IMAGES' : assignment_pattern sigma')
  : assignment_pattern (assignment_compose sigma sigma').
Proof.
  intros X. pose proof (IMAGES' X) as [M NORMAL PATTERN EQUAL].
  obtain [T] with NORMAL by typNf_Typing.
  obtain [M' NORMAL' PATTERN' EQUAL'] with TYPED IMAGES T PATTERN by _instantiate_closed_typed_pattern.
  eapply normal_pattern_result_intro with (M' := M'); [exact NORMAL' | exact PATTERN' | ].
  unfold assignment_compose. rewrite <- _instantiate_closed_lams.
  eapply equality_transitive; [ | exact EQUAL'].
  apply _instantiate_closed_equality; [exact TYPED | exact EQUAL].
Qed.

Lemma snapshot_pattern (Xs : list meta) (sigma : assignment)
  (IMAGES : assignment_pattern sigma)
  : assignment_pattern (assignment_of_list (HOPUSessionCore.snapshot Xs sigma)).
Proof.
  intros X. destruct (in_dec meta_hasEqDec X Xs) as [IN | NOT_IN].
  - rewrite HOPUSessionCore.snapshot_lookup by exact IN. apply IMAGES.
  - rewrite HOPUSessionCore.assignment_of_list_frame.
    + apply identity_assignment_pattern.
    + now rewrite HOPUSessionCore.snapshot_domain.
Qed.

Lemma forward_pattern (Xs : list meta) (n : nat)
  : assignment_pattern (HOPUSessionRenaming.forward Xs n).
Proof.
  intros X. unfold HOPUSessionRenaming.forward. destruct (meta_member X Xs).
  - apply identity_assignment_pattern.
  - exact (identity_assignment_pattern (reindex_meta (n + fst X) X)).
Qed.

Lemma assignment_of_bindings_pattern (s : session)
  (IMAGES : assignment_pattern (assignment_of_list s.(HOPUSessionCore.bindings)))
  : assignment_pattern (HOPUSessionCore.assignment s).
Proof.
  intros X. unfold HOPUSessionCore.assignment.
  destruct (s.(HOPUSessionCore.fresh) <=? fst X).
  - apply identity_assignment_pattern.
  - apply IMAGES.
Qed.

Corollary reserve_pattern (s : session) (n : nat)
  (VALID : HOPUSessionCore.valid s)
  (IMAGES : assignment_pattern (HOPUSessionCore.assignment s))
  : assignment_pattern (HOPUSessionCore.assignment (HOPUSessionFresh.reserve s n)).
Proof.
  intros X. rewrite HOPUSessionFresh.reserve_assignment by exact VALID. apply IMAGES.
Qed.

Lemma rebase_pattern (s : session) (n : nat)
  (IMAGES : assignment_pattern (HOPUSessionCore.assignment s))
  : assignment_pattern (HOPUSessionCore.assignment (HOPUSessionFresh.rebase s n)).
Proof.
  apply assignment_of_bindings_pattern. unfold HOPUSessionFresh.rebase. simpl.
  apply snapshot_pattern. apply assignment_compose_pattern.
  - apply HOPUSessionRenaming.forward_typed.
  - apply forward_pattern.
  - exact IMAGES.
Qed.

Lemma prepare_session_pattern (s : session) (Es : problem)
  (IMAGES : assignment_pattern (HOPUSessionCore.assignment s))
  : assignment_pattern (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s Es)).
Proof.
  unfold HOPUSessionFresh.prepare_session. destruct (HOPUSessionFresh.collision s Es).
  - now apply rebase_pattern.
  - exact IMAGES.
Qed.

Lemma _apply_assignment_images (s : kernel_state) (s' : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es : problem)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (IMAGES' : assignment_pattern s.(accumulated_assignment))
  (STEP : apply_assignment s sigma Xs n Es = kernel_next s')
  : assignment_pattern s'.(accumulated_assignment).
Proof.
  unfold apply_assignment in STEP. destruct (_instantiate_closed_problem_checked sigma (Es ++ s.(postponed_equations))); inv STEP.
  simpl. now apply assignment_compose_pattern.
Qed.

Lemma _bind_meta_images (s : kernel_state) (s' : kernel_state) (Gamma : context) (M : term) (M' : term) (A : term_type) (X : meta) (xs : list name) (Es : problem)
  (IMAGES : assignment_pattern s.(accumulated_assignment))
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) M')
  (SCOPE : forall x : name, is_free_in x M' = true -> In x xs)
  (STEP : bind_meta s Gamma X xs M' Es = kernel_next s')
  : assignment_pattern s'.(accumulated_assignment).
Proof.
  unfold bind_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (abstract_names Gamma xs M') as [M'' | ] eqn: ABSTRACT; [ | discriminate].
  obtain T_BINDING with T T' VIEW ABSTRACT SCOPE by flexible_binding_typed.
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M''))) by now apply _binding_image_single_typed.
  eapply _apply_assignment_images; [exact TYPED | | exact IMAGES | exact STEP].
  eapply single_assignment_abstract_pattern; [exact PATTERN | exact ABSTRACT | exact T_BINDING].
Qed.

Lemma _restrict_meta_images (s : kernel_state) (s' : kernel_state) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (Es : problem)
  (IMAGES : assignment_pattern s.(accumulated_assignment))
  (TYPE : abstract_type Gamma xs (type_result (meta_signature X)) = Some (meta_signature X))
  (SUBSET : incl xs' xs)
  (DISTINCT : NoDup xs')
  (STEP : restrict_meta s Gamma X xs xs' Es = kernel_next s')
  : assignment_pattern s'.(accumulated_assignment).
Proof.
  unfold restrict_meta in STEP. destruct (meta_member X s.(active_metas)); [ | discriminate].
  destruct (_restriction_meta s.(next_meta) Gamma xs' (type_result (meta_signature X))) as [X' | ] eqn: CREATED; [ | discriminate].
  destruct (abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs'))) as [M | ] eqn: ABSTRACT; [ | discriminate].
  obtain TYPE' with CREATED by _restriction_meta_type.
  assert (T : Typing [] M (meta_signature X)).
  { eapply restriction_image_typed with (X' := X'); [exact TYPE | exact TYPE' | exact SUBSET | exact ABSTRACT]. }
  assert (TYPED : assignment_typed (single_assignment X (_binding_image X M))) by now apply _binding_image_single_typed.
  assert (BODY : Typing Gamma (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) (type_result (meta_signature X))).
  { eapply spine_typing_apps.
    - eapply abstract_type_spine_typing. exact TYPE'.
    - exact (@Con_typ extended_language Gamma (flexible X')).
  }
  eapply _apply_assignment_images; [exact TYPED | | exact IMAGES | exact STEP].
  eapply restriction_assignment_pattern; [exact ABSTRACT | exact BODY | exact T | exact DISTINCT].
Qed.

Lemma _solve_flexible_images (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (X : meta) (xs : list name) (M : term) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  (IMAGES : assignment_pattern s.(accumulated_assignment))
  (PENDING : s.(pending_equations) = E :: Es')
  (ORIENT : (flexible_view E.(equation_context) E.(equation_lhs) = Some (X, xs) /\ M = E.(equation_rhs)) \/ (flexible_view E.(equation_context) E.(equation_lhs) = None /\ flexible_view E.(equation_context) E.(equation_rhs) = Some (X, xs) /\ M = E.(equation_lhs)))
  (STEP : solve_flexible s E Es' X xs M = kernel_next s')
  : assignment_pattern s'.(accumulated_assignment).
Proof.
  assert (PATTERN_E : equation_pattern E).
  { destruct PATTERN as [PATTERN POSTPONED]. rewrite PENDING in PATTERN. now inv PATTERN. }
  obtain [M' TYPING TYPING' VIEW ORIENT'] with ORIENT by flexible_orientation_info_from.
  obtain [NORMAL PATTERN' SUPPORT SUPPORT'] with WELL_FORMED PATTERN_E PENDING ORIENT' by oriented_pending_info_from.
  assert (LOCAL : (match prune_scan M E.(equation_context) xs with pruning_done => bind_meta s E.(equation_context) X xs M Es' | pruning_restrict Gamma X' xs' xs'' => restrict_meta s Gamma X' xs' xs'' (E :: Es') | pruning_failure reason => kernel_failed reason end) = kernel_next s' -> assignment_pattern s'.(accumulated_assignment)).
  { intros NEXT. destruct (prune_scan M E.(equation_context) xs) as [ | Gamma X' xs' xs'' | reason] eqn: SCAN; [ | | discriminate].
    - eapply _bind_meta_images; [exact IMAGES | exact TYPING | exact TYPING' | exact VIEW | exact PATTERN' | | exact NEXT].
      intros x FREE. eapply @prune_scan_done_scope with (L := L) (A := E.(equation_type)); [ | exact SCAN | exact FREE]. right. exact NORMAL.
    - obtain [TYPE DISTINCT SUBSET OCCURS] with TYPING' SCAN by prune_scan_restrict_info.
      eapply _restrict_meta_images; [exact IMAGES | exact TYPE | exact SUBSET | exact DISTINCT | exact NEXT].
  }
  unfold solve_flexible in STEP. destruct (flexible_view E.(equation_context) M) as [[X' xs'] | ] eqn: VIEW'.
  - destruct (meta_hasEqDec X X') as [EQ | NE].
    + subst X'. destruct (list_eq_dec name_hasEqDec xs xs') as [EQ | NE].
      * injection STEP as <-. exact IMAGES.
      * obtain TYPE with VIEW TYPING by flexible_view_type.
        obtain RESULT with VIEW TYPING by flexible_view_result_type. rewrite RESULT in TYPE.
        obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
        eapply _restrict_meta_images; [exact IMAGES | exact TYPE | apply common_positions_left | | exact STEP].
        now apply common_positions_nodup.
    + now apply LOCAL.
  - destruct (meta_member X (metas M)); [discriminate | now apply LOCAL].
Qed.

Lemma _solve_heads_images (Es : problem) (s : kernel_state) (E : eqn) (Es' : problem) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  (IMAGES : assignment_pattern s.(accumulated_assignment))
  (PENDING : s.(pending_equations) = E :: Es')
  (STEP : solve_heads s E Es' = kernel_next s')
  : assignment_pattern s'.(accumulated_assignment).
Proof.
  unfold solve_heads in STEP. destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - eapply _solve_flexible_images; [exact WELL_FORMED | exact PATTERN | exact IMAGES | exact PENDING | | exact STEP]. left. now split.
  - destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ] eqn: VIEW'.
    + eapply _solve_flexible_images; [exact WELL_FORMED | exact PATTERN | exact IMAGES | exact PENDING | | exact STEP]. right. now splits.
    + unfold solve_rigid in STEP. destruct (spine E.(equation_lhs)) as [M Ms]. destruct (spine E.(equation_rhs)) as [M' Ms'].
      destruct (rigid_head_equal M M'); [ | discriminate].
      destruct (pair_equations E.(equation_context) Ms Ms'); [ | discriminate].
      injection STEP as <-. exact IMAGES.
Qed.

Lemma kernel_step_assignment_pattern (Es : problem) (s : kernel_state) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  (IMAGES : assignment_pattern s.(accumulated_assignment))
  (STEP : kernel_step s = kernel_next s')
  : assignment_pattern s'.(accumulated_assignment).
Proof.
  unfold kernel_step in STEP. destruct s.(pending_equations) as [ | E Es'] eqn: PENDING.
  - destruct (L.null s.(postponed_equations)); discriminate.
  - destruct (equation_equalb E) eqn: EQUAL.
    + injection STEP as <-. exact IMAGES.
    + destruct (equation_readyb E) eqn: READY.
      * destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS; try discriminate; try (eapply _solve_heads_images; [exact WELL_FORMED | exact PATTERN | exact IMAGES | exact PENDING | exact STEP]).
        destruct (typ_hasEqDec A A'); [ | discriminate].
        destruct (checked_equation _ _ _); [ | discriminate].
        injection STEP as <-. exact IMAGES.
      * injection STEP as <-. exact IMAGES.
Qed.

Lemma run_assignment_pattern (Es : problem) (s : kernel_state) (s' : kernel_state)
  (WELL_FORMED : state_well_formed Es s)
  (PATTERN : state_pattern s)
  (IMAGES : assignment_pattern s.(accumulated_assignment))
  (RUN : HOPUSessionKernel.run s = HOPUSessionKernel.finished s')
  : assignment_pattern s'.(accumulated_assignment).
Proof.
  revert s' WELL_FORMED PATTERN IMAGES RUN. induction s using (well_founded_induction kernel_relation_well_founded).
  intros s' WELL_FORMED PATTERN IMAGES RUN. rewrite HOPUSessionKernel.run_unfold in RUN.
  destruct (kernel_step s) as [s'' | sigma | reason] eqn: STEP.
  - eapply H; [exact STEP | | | | exact RUN].
    + eapply kernel_step_well_formed; eassumption.
    + eapply kernel_step_pattern; eassumption.
    + eapply kernel_step_assignment_pattern; eassumption.
  - injection RUN as <-. exact IMAGES.
  - discriminate.
Qed.

Lemma save_extension_pattern (s : session) (Es : problem) (st : kernel_state)
  (VALID : HOPUSessionCore.valid s)
  (IMAGES : assignment_pattern (HOPUSessionCore.assignment s))
  (IMAGES' : assignment_pattern st.(accumulated_assignment))
  : assignment_pattern (HOPUSessionCore.assignment (HOPUSessionCore.save_extension s Es st)).
Proof.
  apply assignment_of_bindings_pattern. unfold HOPUSessionCore.save_extension. simpl.
  intros X. rewrite HOPUSessionCore.assignment_of_list_app.
  destruct (in_dec meta_hasEqDec X (map fst (HOPUSessionCore.snapshot (HOPUSessionCore.new_metas s Es) st.(accumulated_assignment)))).
  - now apply snapshot_pattern.
  - unfold HOPUSessionCore.previous_bindings. destruct (L.null (HOPUSessionCore.support s)).
    + rewrite <- HOPUSessionCore.assignment_eq by exact VALID. apply IMAGES.
    + now apply snapshot_pattern.
Qed.

Lemma finish_assignment_pattern (s : session) (Es : problem) (st : kernel_state) (s' : HOPUSessionCore.session)
  (VALID : HOPUSessionCore.valid s)
  (WELL_FORMED : state_well_formed (s.(HOPUSessionCore.constraints) ++ Es) st)
  (PATTERN : state_pattern st)
  (IMAGES : assignment_pattern st.(accumulated_assignment))
  (ACCUMULATED : st.(accumulated_assignment) = HOPUSessionCore.assignment s)
  (RUN : HOPUSession.finish s Es st = HOPUSession.solved s')
  : assignment_pattern (HOPUSessionCore.assignment s').
Proof.
  unfold HOPUSession.finish in RUN. destruct (HOPUSessionKernel.run st) as [st' | reason] eqn: RESULT; [ | discriminate].
  injection RUN as <-. apply save_extension_pattern.
  - exact VALID.
  - now rewrite <- ACCUMULATED.
  - eapply run_assignment_pattern; eassumption.
Qed.

Lemma extend_assignment_pattern (s : session) (Es : problem) (s' : HOPUSessionCore.session)
  (VALID : HOPUSessionCore.valid s)
  (SUPPORTED : HOPUSession.supported s Es)
  (IMAGES : assignment_pattern (HOPUSessionCore.assignment s))
  (RUN : HOPUSession.extend s Es = HOPUSession.solved s')
  : assignment_pattern (HOPUSessionCore.assignment s').
Proof.
  unfold HOPUSession.extend in RUN. destruct (_instantiate_closed_problem_checked _ Es) as [Es' | ] eqn: CHECK; [ | discriminate].
  obtain (CORRECT & WELL_FORMED) with VALID CHECK by HOPUSession.resume_correct.
  eapply finish_assignment_pattern; [ | exact WELL_FORMED | | | reflexivity | exact RUN].
  - now apply HOPUSessionFresh.prepare_session_valid.
  - econs; simpl; [now apply SUPPORTED | reflexivity].
  - simpl. now apply prepare_session_pattern.
Qed.

Lemma instantiate_normal_pattern (sigma : assignment) (Gamma : context) (xs : list name) (M : term) (A : term_type) (T : Typing Gamma M A) (T' : Typing Gamma (instantiate sigma M) A)
  (TYPED : assignment_typed sigma)
  (IMAGES : assignment_pattern sigma)
  (PATTERN : pattern (L := extended_language) is_flexible_symbol Gamma xs M)
  : pattern (L := extended_language) is_flexible_symbol Gamma xs (semantic_normalise Gamma (instantiate sigma M) A T').
Proof.
  obtain [M' NORMAL PATTERN' EQUAL] with TYPED IMAGES T PATTERN by _instantiate_closed_typed_pattern.
  eapply pattern_alpha; [exact PATTERN' | ].
  rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A); [ | exact NORMAL | apply semantic_normalise_normal].
  eapply equality_transitive.
  - apply equality_symmetric. eapply equality_transitive; [ | exact EQUAL].
    apply instantiate_closed_equality; [exact TYPED | exact T].
  - apply semantic_normalise_sound.
Qed.

Lemma pattern_problem_supported (s : session) (Es : problem)
  (VALID : HOPUSessionCore.valid s)
  (IMAGES : assignment_pattern (HOPUSessionCore.assignment s))
  (PATTERN : Forall equation_pattern Es)
  : HOPUSession.supported s Es.
Proof.
  intros Es' CHECK.
  assert (VALID' : HOPUSessionCore.valid (HOPUSessionFresh.prepare_session s Es)) by now apply HOPUSessionFresh.prepare_session_valid.
  obtain TYPED with VALID' by HOPUSessionCore.assignment_typed.
  obtain EQ with TYPED CHECK by _instantiate_closed_problem_checked_unique.
  rewrite EQ. apply _instantiate_closed_problem_pattern; [ | exact PATTERN]. now apply prepare_session_pattern.
Qed.

Variant pattern_session (s : session) : Prop :=
  | pattern_session_intro
    (VALID : HOPUSessionCore.valid s)
    (IMAGES : assignment_pattern (HOPUSessionCore.assignment s))
    (PATTERN : Forall equation_pattern s.(HOPUSessionCore.constraints)).

Lemma empty_pattern_session
  : pattern_session (@HOPUSessionCore.empty L).
Proof.
  econs; [apply HOPUSessionCore.empty_valid | apply identity_assignment_pattern | econs].
Qed.

Lemma extend_preserves_pattern_session (s : session) (Es : problem) (s' : session)
  (SESSION : pattern_session s)
  (PATTERN : Forall equation_pattern Es)
  (RUN : HOPUSession.extend s Es = HOPUSession.solved s')
  : pattern_session s'.
Proof.
  destruct SESSION as [VALID IMAGES PATTERN']. econs.
  - eapply HOPUSession.extend_valid; eassumption.
  - eapply extend_assignment_pattern; [exact VALID | | exact IMAGES | exact RUN].
    now apply pattern_problem_supported.
  - rewrite HOPUSession.extend_constraints with (RUN := RUN), Forall_app. now split.
Qed.

Corollary solve_pattern_session (Es : problem) (s : session)
  (PATTERN : Forall equation_pattern Es)
  (RUN : HOPUSession.solve Es = HOPUSession.solved s)
  : pattern_session s.
Proof.
  eapply extend_preserves_pattern_session; [apply empty_pattern_session | exact PATTERN | exact RUN].
Qed.

Corollary merge_preserves_pattern_session (s : session) (s' : session) (s'' : session)
  (SESSION : pattern_session s)
  (SESSION' : pattern_session s')
  (RUN : HOPUSession.merge s s' = HOPUSession.solved s'')
  : pattern_session s''.
Proof.
  destruct SESSION' as [_ _ PATTERN]. eapply extend_preserves_pattern_session; eassumption.
Qed.

Lemma eval_merge_tree_pattern_session (t : merge_tree) (s : session)
  (PATTERN : Forall pattern_session (HOPUSession.merge_tree_leaves t))
  (RUN : HOPUSession.eval_merge_tree t = HOPUSession.solved s)
  : pattern_session s.
Proof.
  revert s PATTERN RUN. induction t as [ | s | t IH t' IH']; intros s' PATTERN RUN.
  - injection RUN as <-. apply empty_pattern_session.
  - injection RUN as <-. now inv PATTERN.
  - simpl in PATTERN. rewrite Forall_app in PATTERN. destruct PATTERN as (PATTERN & PATTERN').
    rewrite HOPUSession.merge_tree_node_solved in RUN. destruct RUN as (s & s'' & RUN & RUN' & MERGE).
    eapply merge_preserves_pattern_session with (s := s) (s' := s''); [now apply IH | now apply IH' | exact MERGE].
Qed.

Theorem merge_tree_success_supported (t : merge_tree)
  (PATTERN : Forall pattern_session (HOPUSession.merge_tree_leaves t))
  : (exists s, HOPUSession.eval_merge_tree t = HOPUSession.solved s) <-> (exists sigma, exists _ : assignment_typed sigma, solves sigma (HOPUSession.merge_tree_constraints t)).
Proof.
  split.
  - intros (s & RUN). obtain [VALID _ _] with PATTERN RUN by eval_merge_tree_pattern_session.
    destruct VALID as [_ _ _ [TYPED SOLVES _] _ _]. exists (HOPUSessionCore.assignment s), TYPED.
    now rewrite <- HOPUSession.eval_merge_tree_constraints with (RUN := RUN).
  - intros (sigma & TYPED & SOLVES). revert PATTERN SOLVES. induction t as [ | s | t IH t' IH']; intros PATTERN SOLVES.
    + now exists HOPUSessionCore.empty.
    + now exists s.
    + simpl in PATTERN, SOLVES. rewrite Forall_app in PATTERN. destruct PATTERN as (PATTERN & PATTERN').
      rewrite solves_app in SOLVES. destruct SOLVES as (SOLVES & SOLVES').
      obtain (s & RUN) with PATTERN SOLVES by IH. obtain (s' & RUN') with PATTERN' SOLVES' by IH'.
      obtain [VALID IMAGES _] with PATTERN RUN by eval_merge_tree_pattern_session.
      obtain [_ _ INPUT] with PATTERN' RUN' by eval_merge_tree_pattern_session.
      assert (SUPPORTED : HOPUSession.supported s s'.(HOPUSessionCore.constraints)) by now apply pattern_problem_supported.
      assert (BOTH : solves sigma (s.(HOPUSessionCore.constraints) ++ s'.(HOPUSessionCore.constraints))).
      { rewrite solves_app, HOPUSession.eval_merge_tree_constraints with (RUN := RUN), HOPUSession.eval_merge_tree_constraints with (RUN := RUN'). now split. }
      obtain (s'' & MERGE & _) with VALID SUPPORTED TYPED BOTH by HOPUSession.merge_complete.
      exists s''. rewrite HOPUSession.merge_tree_node_solved. now exists s, s'.
Qed.

Theorem merge_tree_success_permutation (t : merge_tree) (t' : merge_tree)
  (PATTERN : Forall pattern_session (HOPUSession.merge_tree_leaves t))
  (PERM : Permutation (HOPUSession.merge_tree_leaves t) (HOPUSession.merge_tree_leaves t'))
  : (exists s, HOPUSession.eval_merge_tree t = HOPUSession.solved s) <-> (exists s', HOPUSession.eval_merge_tree t' = HOPUSession.solved s').
Proof.
  assert (PATTERN' : Forall pattern_session (HOPUSession.merge_tree_leaves t')) by now rewrite <- PERM.
  rewrite merge_tree_success_supported with (PATTERN := PATTERN), merge_tree_success_supported with (PATTERN := PATTERN').
  obtain PERM' with PERM by HOPUSession.merge_tree_constraints_permutation.
  split; intros (sigma & TYPED & SOLVES); exists sigma, TYPED.
  - now rewrite <- HOPUSession.solves_permutation with (PERM := PERM').
  - now rewrite HOPUSession.solves_permutation with (PERM := PERM').
Qed.

Corollary merge_success_assoc_pattern (s : session) (s' : session) (s'' : session)
  (SESSION : pattern_session s)
  (SESSION' : pattern_session s')
  (PATTERN : Forall equation_pattern s''.(HOPUSessionCore.constraints))
  : (exists prefix, exists result, HOPUSession.merge s s' = HOPUSession.solved prefix /\ HOPUSession.merge prefix s'' = HOPUSession.solved result) <-> (exists suffix, exists result', HOPUSession.merge s' s'' = HOPUSession.solved suffix /\ HOPUSession.merge s suffix = HOPUSession.solved result').
Proof.
  destruct SESSION' as [VALID' IMAGES' PATTERN']. split.
  - intros (prefix & result & PREFIX & LEFT). destruct SESSION as [VALID IMAGES _].
    eapply HOPUSession.merge_success_assoc_supported; [exact VALID | exact VALID' | exact PREFIX | exact LEFT | | ].
    + now apply pattern_problem_supported.
    + apply pattern_problem_supported; [exact VALID | exact IMAGES | ]. rewrite Forall_app. now split.
  - intros (suffix & result' & SUFFIX & RIGHT).
    assert (VALID : HOPUSessionCore.valid s) by now destruct SESSION.
    eapply HOPUSession.merge_success_unassoc_supported; [exact VALID | exact SUFFIX | exact RIGHT | | ].
    + destruct SESSION as [_ IMAGES _]. now apply pattern_problem_supported.
    + intros prefix PREFIX. obtain [VALID_PREFIX IMAGES_PREFIX _] with SESSION PATTERN' PREFIX by extend_preserves_pattern_session.
      now apply pattern_problem_supported.
Qed.

End PATTERNS.

End HOPUSessionPatterns.
