Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUInvariants.
Require Import PnV.System.HOPUSolver.
Require Import PnV.System.Copy.

(** The copy kernel: a depth-first solver for copy goals with ground inputs on
    HOPUSession, terminating by strong normalisation like the HOPU kernel. The
    specification is Copy.copy in Copy.v.

    Argument goals are solved before their head equation, preserving pattern
    support for arbitrary higher-order substitution images. *)

Module CopySolver.

Import DoNotations.
Import ChurchStyleStlc1.
Import HOPU.
Import Copy.

#[local] Open Scope monad_scope.

Section SOLVER.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation meta_context_data := (meta_context_data (L := L)).
#[local] Abbreviation check_meta_context := (check_meta_context (L := L)).
#[local] Abbreviation kernel_failure := (kernel_failure (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation session := (HOPUSessionCore.session (L := L)).

(** A goal [copy input output] under its own eigenvariable context and assumptions.
    The input is ground and in eta-long normal form; the output is a pattern. *)
#[projections(primitive)]
Record goal : Type :=
  mk_goal
  { goal_context : context
  ; goal_assumptions : assumptions (L := extended_language)
  ; goal_input : term
  ; goal_output : term
  } as g.

Variant task : Type :=
  | copy_task (g : goal)
  | equation_task (E : equation (L := extended_language)).

#[projections(primitive)]
Record state : Type :=
  mk_state
  { pending : list task
  ; current : session
  } as st.

(** The occurrence [X[Gamma]] of a metavariable whose context is [Gamma]. *)
Definition occurrence (X : meta) (Gamma : context) : term :=
  apps (@Con_trm extended_language (flexible X)) (map Var_trm (map fst Gamma)).

Fixpoint arrow_arguments (A : typ L) (n : nat) : option (list (typ L)) :=
  match n with
  | O => Some []
  | S n' =>
    match A with
    | StlcLang.bty _ _ => None
    | StlcLang.arr _ D C => option_map (cons D) (arrow_arguments C n')
    end
  end.

(** The argument types of a head applied to [n] arguments. *)
Definition argument_types (Gamma : context) (h : term) (n : nat) : option (list (typ L)) := do
  'A <- TypeInfer Gamma h;
  arrow_arguments A n.

(** One new metavariable per argument, with the current context as its context. *)
Definition fresh_outputs (Psi : meta_context_data) (Gamma : context) (n : nat) (As : list (typ L)) : list term * nat :=
  (map (fun p : nat * typ L => occurrence (n + fst p, (Psi, snd p)) Gamma) (combine (seq 0 (length As)) As), n + length As).

(** The copy of a head: a constant is its own copy, a variable is copied by its assumption. *)
Definition head_image (h : term) (Delta : assumptions (L := extended_language)) : option term :=
  match h with
  | Var_trm x => L.lookup x Delta
  | Con_trm (external c) => Some h
  | _ => None
  end.

(** A binder opens with a new eigenvariable and the assumption [copy x' x'].
    A rigid head first copies its arguments, then unifies the output with the
    copied head applied to their answers. Delaying that equation keeps arbitrary
    higher-order assumption images within the pattern-unification interface. *)
Definition expand (g : goal) (s : session) : option (list task * session) := do
  'Psi <- check_meta_context g.(goal_context);
  match g.(goal_input) with
  | Lam_trm x A v => do
    let x' := Name.fresh_nm_variant1 (map fst g.(goal_context));
    ret ([copy_task (mk_goal ((x', A) :: g.(goal_context)) ((x', Var_trm x') :: g.(goal_assumptions)) (subst1 x (Var_trm x') v) (App_trm g.(goal_output) (Var_trm x')))], s)
  | _ => do
    let (h, us) := spine g.(goal_input);
    'N <- head_image h g.(goal_assumptions);
    'As <- argument_types g.(goal_context) h (length us);
    let (Us, n) := fresh_outputs Psi g.(goal_context) s.(HOPUSessionCore.fresh) As;
    'E <- checked_equation g.(goal_context) g.(goal_output) (apps N Us);
    ret (map (fun p : term * term => copy_task (mk_goal g.(goal_context) g.(goal_assumptions) (fst p) (snd p))) (combine us Us) ++ [equation_task E], HOPUSessionFresh.reserve s n)
  end.

Definition step (st : state) : state + option session :=
  match st.(pending) with
  | [] => inr (Some st.(current))
  | copy_task g :: gs =>
    match expand g st.(current) with
    | Some (gs', s') => inl (mk_state (gs' ++ gs) s')
    | None => inr None
    end
  | equation_task E :: gs =>
    match HOPUSession.extend st.(current) [E] with
    | HOPUSession.solved s' => inl (mk_state gs s')
    | HOPUSession.failed _ => inr None
    end
  end.

Definition task_weight (t : task) : nat :=
  match t with
  | copy_task g => 2 * trm_size g.(goal_input)
  | equation_task _ => 1
  end.

Definition measure (st : state) : nat :=
  list_sum (map task_weight st.(pending)).

Corollary _trm_size_nodes (M : term)
  : trm_size M = term_nodes M.
Proof.
  reflexivity.
Qed.

Lemma _argument_goals_size (Gamma : context) (Delta : assumptions (L := extended_language)) (Ms : list term) (Ms' : list term)
  : list_sum (map task_weight (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine Ms Ms'))) <= 2 * terms_nodes Ms.
Proof.
  revert Ms'. induction Ms as [ | M Ms IH]; intros [ | M' Ms']; simpl; try lia.
  rewrite _trm_size_nodes. pose proof (IH Ms') as LE. lia.
Qed.

Lemma _expand_size (g : goal) (s : session) (gs : list task) (s' : session)
  (EXPAND : expand g s = Some (gs, s'))
  : list_sum (map task_weight gs) < task_weight (copy_task g).
Proof.
  destruct g as [Gamma Delta M P]. unfold expand, bind, pure, B.option_isMonad, B.maybe in EXPAND. cbn [goal_context goal_assumptions goal_input goal_output] in *.
  destruct (check_meta_context Gamma) as [Psi | ] eqn: CONTEXT; [ | discriminate].
  pose proof (spine_nodes M) as NODES.
  pose proof (term_nodes_positive (fst (spine M))) as POSITIVE.
  destruct M as [x | M M' | x A M | c].
  3: { inv EXPAND. simpl. rewrite subst1_preserves_size. lia. }
  all: cbn [task_weight goal_input].
  all: rewrite !_trm_size_nodes.
  all: destruct (spine _) as [h us] eqn: SPINE.
  all: simpl in NODES, POSITIVE.
  all: destruct (head_image h Delta) as [N | ] eqn: HEAD; [ | discriminate].
  all: destruct (argument_types Gamma h (length us)) as [As | ] eqn: TYPES; [ | discriminate].
  all: destruct (fresh_outputs Psi Gamma s.(HOPUSessionCore.fresh) As) as [Us n] eqn: OUTPUTS.
  all: destruct (checked_equation Gamma P (apps N Us)) as [E | ] eqn: CHECK; [ | discriminate].
  all: inv EXPAND.
  all: rewrite map_app, list_sum_app.
  all: pose proof (_argument_goals_size Gamma Delta us Us) as LE.
  all: simpl term_nodes; cbn [map task_weight].
  all: replace (list_sum [1]) with 1 by reflexivity.
  all: lia.
Qed.

Lemma step_decreases (st : state) (st' : state)
  (STEP : step st = inl st')
  : measure st' < measure st.
Proof.
  destruct st as [gs s]. unfold step in STEP. simpl in STEP.
  destruct gs as [ | [g | E] gs]; [discriminate | | ].
  - destruct (expand g s) as [[gs' s'] | ] eqn: EXPAND; [ | discriminate].
    inv STEP. unfold measure. simpl.
    rewrite map_app, list_sum_app.
    obtain LT with EXPAND by _expand_size.
    change (list_sum (map task_weight gs') < 2 * trm_size g.(goal_input)) in LT. lia.
  - destruct (HOPUSession.extend s [E]) as [s' | reason]; inv STEP.
    unfold measure. simpl. lia.
Qed.

Variant _expansion : goal -> session -> list task -> session -> Prop :=
  | _expansion_lam (Gamma : context) (Delta : assumptions (L := extended_language)) (x : name) (A : typ L) (M : term) (P : term) (s : session) (Psi : meta_context_data)
    (CONTEXT : check_meta_context Gamma = Some Psi)
    : _expansion (mk_goal Gamma Delta (@Lam_trm extended_language x A M) P) s [copy_task (mk_goal ((Name.fresh_nm_variant1 (map fst Gamma), A) :: Gamma) ((Name.fresh_nm_variant1 (map fst Gamma), Var_trm (Name.fresh_nm_variant1 (map fst Gamma))) :: Delta) (subst1 x (Var_trm (Name.fresh_nm_variant1 (map fst Gamma))) M) (App_trm P (Var_trm (Name.fresh_nm_variant1 (map fst Gamma)))))] s
  | _expansion_head (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (P : term) (s : session) (Psi : meta_context_data) (h : term) (us : list term) (N : term) (As : list (typ L)) (Us : list term) (n : nat) (E : equation (L := extended_language))
    (CONTEXT : check_meta_context Gamma = Some Psi)
    (SPINE : spine M = (h, us))
    (HEAD : head_image h Delta = Some N)
    (TYPES : argument_types Gamma h (length us) = Some As)
    (OUTPUTS : fresh_outputs Psi Gamma s.(HOPUSessionCore.fresh) As = (Us, n))
    (CHECK : checked_equation Gamma P (apps N Us) = Some E)
    : _expansion (mk_goal Gamma Delta M P) s (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us) ++ [equation_task E]) (HOPUSessionFresh.reserve s n).

Lemma _expand_spec (g : goal) (s : session) (ts : list task) (s' : session)
  (EXPAND : expand g s = Some (ts, s'))
  : _expansion g s ts s'.
Proof.
  destruct g as [Gamma Delta M P]. unfold expand, bind, pure, B.option_isMonad, B.maybe in EXPAND. cbn [goal_context goal_assumptions goal_input goal_output] in *.
  destruct (check_meta_context Gamma) as [Psi | ] eqn: CONTEXT; [ | discriminate].
  destruct M as [x | M M' | x A M | c].
  3: { inv EXPAND. eapply _expansion_lam. exact CONTEXT. }
  all: destruct (spine _) as [h us] eqn: SPINE.
  all: destruct (head_image h Delta) as [N | ] eqn: HEAD; [ | discriminate].
  all: destruct (argument_types Gamma h (length us)) as [As | ] eqn: TYPES; [ | discriminate].
  all: destruct (fresh_outputs Psi Gamma s.(HOPUSessionCore.fresh) As) as [Us n] eqn: OUTPUTS.
  all: destruct (checked_equation Gamma P (apps N Us)) as [E | ] eqn: CHECK; [ | discriminate].
  all: inv EXPAND; eapply _expansion_head; eassumption.
Qed.

Lemma _expand_session (g : goal) (s : session) (ts : list task) (s' : session)
  (VALID : HOPUSessionCore.valid s)
  (EXPAND : expand g s = Some (ts, s'))
  : HOPUSessionCore.valid s' /\ s.(HOPUSessionCore.fresh) <= s'.(HOPUSessionCore.fresh) /\ s'.(HOPUSessionCore.constraints) = s.(HOPUSessionCore.constraints).
Proof.
  obtain EXPANSION with EXPAND by _expand_spec. destruct EXPANSION.
  - splits; [exact VALID | lia | reflexivity].
  - unfold fresh_outputs in OUTPUTS. injection OUTPUTS as <- <-.
    split.
    + now apply HOPUSessionFresh.reserve_valid.
    + simpl. split; [lia | reflexivity].
Qed.

Lemma _expand_fresh (g : goal) (s : session) (ts : list task) (s' : session)
  (EXPAND : expand g s = Some (ts, s'))
  : s.(HOPUSessionCore.fresh) <= s'.(HOPUSessionCore.fresh).
Proof.
  obtain EXPANSION with EXPAND by _expand_spec. destruct EXPANSION; simpl; lia.
Qed.

Lemma step_fresh (st : state) (st' : state)
  (STEP : step st = inl st')
  : st.(current).(HOPUSessionCore.fresh) <= st'.(current).(HOPUSessionCore.fresh).
Proof.
  destruct st as [ts s]. unfold step in STEP. simpl in STEP.
  destruct ts as [ | [g | E] ts]; [discriminate | | ].
  - destruct (expand g s) as [[ts' s'] | ] eqn: EXPAND; [ | discriminate].
    inv STEP. eapply _expand_fresh. exact EXPAND.
  - destruct (HOPUSession.extend s [E]) as [s' | reason] eqn: EXTEND; inv STEP.
    eapply HOPUSession.extend_fresh. exact EXTEND.
Qed.

Lemma step_valid (st : state) (st' : state)
  (VALID : HOPUSessionCore.valid st.(current))
  (STEP : step st = inl st')
  : HOPUSessionCore.valid st'.(current).
Proof.
  destruct st as [ts s]. unfold step in STEP. simpl in STEP, VALID.
  destruct ts as [ | [g | E] ts]; [discriminate | | ].
  - destruct (expand g s) as [[ts' s'] | ] eqn: EXPAND; [ | discriminate].
    inv STEP. obtain (VALID' & FRESH & CONSTRAINTS) with VALID EXPAND by _expand_session. exact VALID'.
  - destruct (HOPUSession.extend s [E]) as [s' | reason] eqn: EXTEND; inv STEP.
    eapply HOPUSession.extend_valid; [exact VALID | exact EXTEND].
Qed.

Lemma transition_normal (st : state)
  : SN.sn (SN.step_relation step) st.
Proof.
  eapply SN.inverse_image_sn with (R' := fun n : nat => fun n' : nat => n' < n) (f := measure).
  - intros st' st'' NEXT. eapply step_decreases. exact NEXT.
  - exact (SN.sn_of_wf lt_wf (measure st)).
Defined.

Definition run (st : state) : option session :=
  SN.run step st (SN.sn_intro_deferred 50 (fun _ : unit => transition_normal st)).

Definition initial (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (P : term) : state :=
  mk_state [copy_task (mk_goal Gamma Delta M P)] (HOPUSessionFresh.rebase HOPUSessionCore.empty (S (maxs (map fst (metas M ++ metas P))))).

(** The input is normalised before the run; the output pattern is given by the caller. *)
Definition copy_run (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (A : typ L) (TYPING : Typing Gamma M A) (P : term) : option session :=
  run (initial Gamma Delta (semantic_normalise Gamma M A TYPING) P).

Definition copy_run_infer (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (P : term) : option session := do
  '(@existT _ _ A T) <- infer_typing Gamma M;
  copy_run Gamma Delta M A (T tt) P.

(** ** Diagnostics

    [run] reports every failure as [None]. The diagnostic run keeps the reason:
    an ill-formed goal, a variable head without an assumption, a head outside
    the fragment of variables and constants, or the failure of the unification
    kernel, whose reason distinguishes a rigid clash. A goal is ill-formed when
    its context repeats a name ([check_meta_context]), when its head cannot be
    typed with as many arguments as its spine has ([argument_types]), or when
    the equation between its output and the copied term is ill-typed
    ([checked_equation]). Erasing the reason gives [run] back. *)

Variant diagnosis : Type :=
  | ill_formed_goal
  | missing_assumption (x : name)
  | outside_fragment
  | unification_failure (reason : kernel_failure).

Definition expand_diagnostic (g : goal) (s : session) : diagnosis + (list task * session) :=
  match check_meta_context g.(goal_context) with
  | None => inl ill_formed_goal
  | Some Psi =>
    match g.(goal_input) with
    | Lam_trm x A v =>
      let x' := Name.fresh_nm_variant1 (map fst g.(goal_context)) in
      inr ([copy_task (mk_goal ((x', A) :: g.(goal_context)) ((x', Var_trm x') :: g.(goal_assumptions)) (subst1 x (Var_trm x') v) (App_trm g.(goal_output) (Var_trm x')))], s)
    | _ =>
      let (h, us) := spine g.(goal_input) in
      match head_image h g.(goal_assumptions) with
      | None =>
        match h with
        | Var_trm x => inl (missing_assumption x)
        | _ => inl outside_fragment
        end
      | Some N =>
        match argument_types g.(goal_context) h (length us) with
        | None => inl ill_formed_goal
        | Some As =>
          let (Us, n) := fresh_outputs Psi g.(goal_context) s.(HOPUSessionCore.fresh) As in
          match checked_equation g.(goal_context) g.(goal_output) (apps N Us) with
          | None => inl ill_formed_goal
          | Some E => inr (map (fun p : term * term => copy_task (mk_goal g.(goal_context) g.(goal_assumptions) (fst p) (snd p))) (combine us Us) ++ [equation_task E], HOPUSessionFresh.reserve s n)
          end
        end
      end
    end
  end.

Definition erase_expansion (result : diagnosis + (list task * session)) : option (list task * session) :=
  match result with
  | inl _ => None
  | inr p => Some p
  end.

Lemma expand_diagnostic_erase (g : goal) (s : session)
  : erase_expansion (expand_diagnostic g s) = expand g s.
Proof.
  destruct g as [Gamma Delta M P]. unfold expand_diagnostic, expand, bind, pure, B.option_isMonad, B.maybe. cbn [goal_context goal_assumptions goal_input goal_output].
  destruct (check_meta_context Gamma) as [Psi | ]; [ | reflexivity].
  destruct M as [x | M M' | x A M | c]; [ | | reflexivity | ].
  all: destruct (spine _) as [h us].
  all: destruct (head_image h Delta) as [N | ]; [ | destruct h; reflexivity].
  all: destruct (argument_types Gamma h (length us)) as [As | ]; [ | reflexivity].
  all: destruct (fresh_outputs Psi Gamma s.(HOPUSessionCore.fresh) As) as [Us n].
  all: destruct (checked_equation Gamma P (apps N Us)) as [E | ]; reflexivity.
Qed.

Definition step_diagnostic (st : state) : state + (diagnosis + session) :=
  match st.(pending) with
  | [] => inr (inr st.(current))
  | copy_task g :: gs =>
    match expand_diagnostic g st.(current) with
    | inr (gs', s') => inl (mk_state (gs' ++ gs) s')
    | inl reason => inr (inl reason)
    end
  | equation_task E :: gs =>
    match HOPUSession.extend st.(current) [E] with
    | HOPUSession.solved s' => inl (mk_state gs s')
    | HOPUSession.failed reason => inr (inl (unification_failure reason))
    end
  end.

Definition erase_diagnostic (result : diagnosis + session) : option session :=
  match result with
  | inl _ => None
  | inr s => Some s
  end.

Lemma step_diagnostic_erase (st : state)
  : step st = match step_diagnostic st with inl st' => inl st' | inr result => inr (erase_diagnostic result) end.
Proof.
  destruct st as [gs s]. unfold step, step_diagnostic. simpl.
  destruct gs as [ | [g | E] gs]; [reflexivity | | ].
  - rewrite <- expand_diagnostic_erase. destruct (expand_diagnostic g s) as [reason | [gs' s']]; reflexivity.
  - destruct (HOPUSession.extend s [E]) as [s' | reason]; reflexivity.
Qed.

Lemma transition_normal_diagnostic (st : state)
  : SN.sn (SN.step_relation step_diagnostic) st.
Proof.
  eapply SN.inverse_image_sn with (R' := fun n : nat => fun n' : nat => n' < n) (f := measure).
  - intros st' st'' NEXT. eapply step_decreases. rewrite step_diagnostic_erase. unfold SN.step_relation in NEXT. rewrite NEXT. reflexivity.
  - exact (SN.sn_of_wf lt_wf (measure st)).
Defined.

Definition run_diagnostic (st : state) : diagnosis + session :=
  SN.run step_diagnostic st (SN.sn_intro_deferred 50 (fun _ : unit => transition_normal_diagnostic st)).

Lemma evaluates_erase (st : state) (result : diagnosis + session)
  (EVALUATES : SN.evaluates step_diagnostic st result)
  : SN.evaluates step st (erase_diagnostic result).
Proof.
  induction EVALUATES as [st result STOP | st st' result NEXT REST IH].
  - eapply SN.evaluates_stop. rewrite step_diagnostic_erase, STOP. reflexivity.
  - eapply SN.evaluates_next; [ | exact IH]. rewrite step_diagnostic_erase, NEXT. reflexivity.
Qed.

Theorem run_diagnostic_erase (st : state)
  : erase_diagnostic (run_diagnostic st) = run st.
Proof.
  unfold run_diagnostic, run. symmetry.
  eapply SN.run_complete. eapply evaluates_erase. eapply SN.run_sound.
Qed.

Definition copy_run_diagnostic (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (A : typ L) (TYPING : Typing Gamma M A) (P : term) : diagnosis + session :=
  run_diagnostic (initial Gamma Delta (semantic_normalise Gamma M A TYPING) P).

Corollary copy_run_diagnostic_erase (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (A : typ L) (TYPING : Typing Gamma M A) (P : term)
  : erase_diagnostic (copy_run_diagnostic Gamma Delta M A TYPING P) = copy_run Gamma Delta M A TYPING P.
Proof.
  unfold copy_run_diagnostic, copy_run. apply run_diagnostic_erase.
Qed.

Lemma copy_ground (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (M' : term)
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (GROUND : metas M = [])
  (GROUND' : Forall (fun p : name * term => metas (snd p) = []) Delta)
  (COPY : copy Gamma Delta M M')
  : metas M' = [].
Proof.
  obtain ALPHA with SCOPED SCOPED' COPY by _copy_subst_sound.
  rewrite metas_alpha with (M' := subst_trm (assumption_subst Delta) M) by exact ALPHA.
  assert (SUPPORT : incl (metas (subst_trm (assumption_subst Delta) M)) []).
  { apply metas_subst_incl.
    - rewrite GROUND. apply incl_refl.
    - intros x. unfold assumption_subst.
      destruct (L.lookup x Delta) as [N | ] eqn: LOOKUP; simpl; [ | apply incl_nil_l].
      obtain IN with LOOKUP by _copy_lookup_in.
      rewrite Forall_forall in GROUND'. obtain EMPTY with IN by GROUND'.
      simpl in EMPTY. change (incl (metas N) []). rewrite EMPTY. apply incl_refl.
  }
  destruct (metas (subst_trm (assumption_subst Delta) M)) as [ | X Xs]; [reflexivity | ].
  exfalso. exact (SUPPORT X (or_introl eq_refl)).
Qed.

Lemma normalise_equal_ground (Gamma : context) (M : term) (M' : term) (A : typ L) (TYPING : Typing Gamma M A)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  (GROUND : metas M' = [])
  : metas (semantic_normalise Gamma M A TYPING) = [].
Proof.
  obtain (_ & [TYPING']) with EQUAL by equality_typing.
  assert (ALPHA : alpha_equiv (semantic_normalise Gamma M A TYPING) (semantic_normalise Gamma M' A TYPING')).
  { apply semantic_normalise_complete. exact EQUAL. }
  rewrite metas_alpha with (M' := semantic_normalise Gamma M' A TYPING') by exact ALPHA.
  now apply HOPUInvariants.semantic_normalise_ground.
Qed.

Lemma _closed_normal_pattern (sigma : assignment) (Gamma : context) (xs : list name) (M : term) (A : typ L) (T : Typing Gamma (_instantiate_closed sigma M) A)
  (TYPED : assignment_typed sigma)
  (IMAGES : HOPUInvariants.assignment_pattern sigma)
  (OUTPUT : HOPUInvariants.normal_pattern_result (L := extended_language) is_flexible_symbol Gamma xs M A)
  : pattern (L := extended_language) is_flexible_symbol Gamma xs (semantic_normalise Gamma (_instantiate_closed sigma M) A T).
Proof.
  destruct OUTPUT as [M' NORMAL PATTERN EQUAL].
  assert (T' : Typing Gamma M' A).
  { apply Typing_retraction. now apply typNf_Typing. }
  obtain [M'' NORMAL' PATTERN' EQUAL'] with TYPED IMAGES T' PATTERN by HOPUInvariants._instantiate_closed_typed_pattern.
  eapply HOPUInvariants.pattern_alpha; [exact PATTERN' | ].
  rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A); [ | exact NORMAL' | apply semantic_normalise_normal].
  eapply equality_transitive; [ | apply semantic_normalise_sound].
  apply equality_symmetric. eapply equality_transitive; [ | exact EQUAL'].
  apply _instantiate_closed_equality; [exact TYPED | exact EQUAL].
Qed.

(** A solution of a goal: a typed assignment under which the output is (beta-eta
    equal to) a copy of the input. *)
Variant solution (g : goal) (sigma : assignment) : Prop :=
  | solution_intro (N : term) (A : typ L)
    (EQUAL : g.(goal_context) ⊢ instantiate sigma g.(goal_output) = N ⦂ A)
    (COPY : copy g.(goal_context) g.(goal_assumptions) g.(goal_input) N).

Definition task_solution (t : task) (sigma : assignment) : Prop :=
  match t with
  | copy_task g => solution g sigma
  | equation_task E => solves sigma [E]
  end.

Definition copying_goals : list task -> list goal :=
  L.mapMaybe (fun t => match t with copy_task g => Some g | equation_task _ => None end).

Variant solutions (st : state) (sigma : assignment) : Prop :=
  | solutions_intro
    (TYPED : assignment_typed sigma)
    (SOLVES : solves sigma st.(current).(HOPUSessionCore.constraints))
    (GOALS : Forall (fun t => task_solution t sigma) st.(pending)).

Definition output_typed (g : goal) : Prop :=
  forall A : typ L, typNf g.(goal_context) g.(goal_input) A -> inhabited (Typing g.(goal_context) g.(goal_output) A).

(** The output stays a pattern after the current assignment and normalisation. *)
Definition output_pattern (s : session) (g : goal) : Prop :=
  forall A : typ L, forall T : Typing g.(goal_context) (instantiate (HOPUSessionCore.assignment s) g.(goal_output)) A, pattern (L := extended_language) is_flexible_symbol g.(goal_context) (context_names g.(goal_context)) (semantic_normalise g.(goal_context) (instantiate (HOPUSessionCore.assignment s) g.(goal_output)) A T).

Variant goal_invariant (g : goal) : Prop :=
  | goal_invariant_intro (A : typ L)
    (DISTINCT : NoDup (map fst g.(goal_context)))
    (GROUND : metas g.(goal_input) = [])
    (NORMAL : typNf g.(goal_context) g.(goal_input) A)
    (SCOPED : assumptions_scoped g.(goal_context) g.(goal_assumptions))
    (TYPED : assumptions_typed g.(goal_context) g.(goal_assumptions))
    (IMAGES : Forall (fun p : name * term => metas (snd p) = []) g.(goal_assumptions))
    (OUTPUT : HOPUInvariants.normal_pattern_result (L := extended_language) is_flexible_symbol g.(goal_context) (context_names g.(goal_context)) g.(goal_output) A).

Definition task_invariant (t : task) : Prop :=
  match t with
  | copy_task g => goal_invariant g
  | equation_task E => HOPUInvariants.normal_pattern_result (L := extended_language) is_flexible_symbol E.(equation_context) (context_names E.(equation_context)) E.(equation_lhs) E.(equation_type)
  end.

Definition task_metas (t : task) : list meta :=
  match t with
  | copy_task g => metas g.(goal_output)
  | equation_task E => metas E.(equation_lhs) ++ metas E.(equation_rhs)
  end.

Definition equation_ground (sigma : assignment) (E : equation (L := extended_language)) : Prop :=
  forall T : Typing E.(equation_context) (instantiate sigma E.(equation_rhs)) E.(equation_type), metas (semantic_normalise E.(equation_context) (instantiate sigma E.(equation_rhs)) E.(equation_type) T) = [].

(** A delayed right-hand side is ground once all the preceding tasks are solved.
    This is a dependency property of the stack, independent of run. *)
Definition ordered_ground (s : session) (ts : list task) : Prop :=
  forall prefix : list task, forall E : equation (L := extended_language), forall suffix : list task, ts = prefix ++ equation_task E :: suffix -> forall sigma : assignment, assignment_typed sigma -> solves sigma s.(HOPUSessionCore.constraints) -> Forall (fun t => task_solution t sigma) prefix -> equation_ground sigma E.

Variant state_invariant (st : state) : Prop :=
  | state_invariant_intro
    (VALID : HOPUSessionCore.valid st.(current))
    (IMAGES : HOPUInvariants.assignment_pattern (HOPUSessionCore.assignment st.(current)))
    (TASKS : Forall task_invariant st.(pending))
    (FRESH : Forall (fun t => forall X : meta, In X (task_metas t) -> fst X < st.(current).(HOPUSessionCore.fresh)) st.(pending))
    (ORDERED : ordered_ground st.(current) st.(pending)).

Lemma _equation_supported (s : session) (E : equation (L := extended_language))
  (VALID : HOPUSessionCore.valid s)
  (IMAGES : HOPUInvariants.assignment_pattern (HOPUSessionCore.assignment s))
  (OUTPUT : task_invariant (equation_task E))
  (GROUND : forall sigma : assignment, assignment_typed sigma -> solves sigma s.(HOPUSessionCore.constraints) -> equation_ground sigma E)
  : HOPUSession.supported s [E].
Proof.
  intros Es CHECK.
  assert (VALID' : HOPUSessionCore.valid (HOPUSessionFresh.prepare_session s [E])) by now apply HOPUSessionFresh.prepare_session_valid.
  obtain TYPED with VALID' by HOPUSessionCore.assignment_typed.
  assert (IMAGES' : HOPUInvariants.assignment_pattern (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s [E]))).
  { now apply HOPUSessionPatterns.prepare_session_pattern. }
  assert (SOLVES : solves (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s [E])) s.(HOPUSessionCore.constraints)).
  { rewrite <- HOPUSessionFresh.prepare_session_constraints with (Es := [E]).
    destruct VALID' as [TYPED' DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
    destruct GENERAL as [TYPED'' SOUND GENERAL]. exact SOUND.
  }
  obtain PENDING with TYPED CHECK by HOPUInvariants._instantiate_closed_problem_checked_unique. subst Es.
  unfold _instantiate_closed_problem. simpl map. econs; [ | econs].
  econs; cbn [normalise_equation _instantiate_closed_equation equation_context equation_lhs equation_rhs equation_type].
  - apply _closed_normal_pattern; [exact TYPED | exact IMAGES' | exact OUTPUT].
  - eapply HOPUInvariants.ground_normal_pattern; [apply semantic_normalise_normal | ].
    pose (T := instantiate_typing _ _ _ _ TYPED E.(equation_rhs_typing)).
    assert (EMPTY : metas (semantic_normalise E.(equation_context) (instantiate (HOPUSessionCore.assignment (HOPUSessionFresh.prepare_session s [E])) E.(equation_rhs)) E.(equation_type) T) = []).
    { apply GROUND; [exact TYPED | exact SOLVES]. }
    eapply normalise_equal_ground; [ | exact EMPTY].
    eapply equality_transitive; [ | apply semantic_normalise_sound].
    apply equality_symmetric. apply instantiate_closed_equality; [exact TYPED | apply equation_rhs_typing].
Qed.

Corollary _front_supported (s : session) (E : equation (L := extended_language)) (ts : list task)
  (INVARIANT : state_invariant (mk_state (equation_task E :: ts) s))
  : HOPUSession.supported s [E].
Proof.
  destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED]. inv TASKS.
  eapply _equation_supported; [exact VALID | exact IMAGES | eassumption | ].
  intros sigma TYPED SOLVES.
  eapply ORDERED with (prefix := []) (suffix := ts); [reflexivity | exact TYPED | exact SOLVES | econs].
Qed.

Lemma _ground_dependencies_app (sigma : assignment) (ts : list task) (ts' : list task)
  (BEFORE : forall prefix : list task, forall E : equation (L := extended_language), forall suffix : list task, ts = prefix ++ equation_task E :: suffix -> Forall (fun t => task_solution t sigma) prefix -> equation_ground sigma E)
  (AFTER : Forall (fun t => task_solution t sigma) ts -> forall prefix : list task, forall E : equation (L := extended_language), forall suffix : list task, ts' = prefix ++ equation_task E :: suffix -> Forall (fun t => task_solution t sigma) prefix -> equation_ground sigma E)
  : forall prefix : list task, forall E : equation (L := extended_language), forall suffix : list task, ts ++ ts' = prefix ++ equation_task E :: suffix -> Forall (fun t => task_solution t sigma) prefix -> equation_ground sigma E.
Proof.
  induction ts as [ | t ts IH]; intros prefix E suffix SPLIT SOLUTIONS.
  - apply AFTER with (prefix := prefix) (suffix := suffix); [econs | exact SPLIT | exact SOLUTIONS].
  - destruct prefix as [ | t' prefix].
    + simpl in SPLIT. injection SPLIT as EQ EQ'. subst t.
      apply BEFORE with (prefix := []) (suffix := ts); [reflexivity | econs].
    + simpl in SPLIT. injection SPLIT as <- SPLIT. inv SOLUTIONS.
      eapply IH with (prefix := prefix) (suffix := suffix); [ | | exact SPLIT | eassumption].
      * intros prefix' E' suffix' SPLIT' SOLUTIONS'.
        apply BEFORE with (prefix := t :: prefix') (suffix := suffix'); simpl; [now rewrite SPLIT' | ].
        econs; eassumption.
      * intros SOLUTIONS' prefix' E' suffix' SPLIT' SOLUTIONS''.
        apply AFTER with (prefix := prefix') (suffix := suffix'); [ | exact SPLIT' | exact SOLUTIONS''].
        econs; eassumption.
Qed.

Lemma _ordered_equation (s : session) (s' : session) (E : equation (L := extended_language)) (ts : list task)
  (ORDERED : ordered_ground s (equation_task E :: ts))
  (CONSTRAINTS : s'.(HOPUSessionCore.constraints) = s.(HOPUSessionCore.constraints) ++ [E])
  : ordered_ground s' ts.
Proof.
  intros prefix E' suffix SPLIT sigma TYPED SOLVES SOLUTIONS.
  rewrite CONSTRAINTS, solves_app in SOLVES. destruct SOLVES as (SOLVES & SOLVES').
  apply ORDERED with (prefix := equation_task E :: prefix) (suffix := suffix); [now rewrite SPLIT | exact TYPED | exact SOLVES | ].
  econs; [exact SOLVES' | exact SOLUTIONS].
Qed.

Lemma _argument_types_length (Gamma : context) (h : term) (n : nat) (As : list (typ L))
  (TYPES : argument_types Gamma h n = Some As)
  : length As = n.
Proof.
  unfold argument_types in TYPES. destruct (TypeInfer Gamma h) as [A | ]; [ | discriminate].
  revert A As TYPES. induction n as [ | n IH]; intros A As TYPES; simpl in TYPES.
  - destruct A; simpl in TYPES; inv TYPES; reflexivity.
  - destruct A as [b | A A']; [discriminate | ]. simpl in TYPES.
    destruct (arrow_arguments A' n) as [As' | ] eqn: ARGS; [ | discriminate].
    inv TYPES. simpl. f_equal. eapply IH. exact ARGS.
Qed.

Lemma _fresh_outputs_length (Psi : meta_context_data) (Gamma : context) (n : nat) (As : list (typ L)) (Us : list term) (n' : nat)
  (OUTPUTS : fresh_outputs Psi Gamma n As = (Us, n'))
  : length Us = length As.
Proof.
  unfold fresh_outputs in OUTPUTS. injection OUTPUTS as <- <-.
  rewrite length_map, length_combine, length_seq. apply Nat.min_id.
Qed.

Lemma _argument_solutions (Gamma : context) (Delta : assumptions (L := extended_language)) (sigma : assignment) (us : list term) (Us : list term)
  (LENGTH : length us = length Us)
  (SOLUTIONS : Forall (fun t => task_solution t sigma) (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us)))
  : exists Ns, Forall2 (copy Gamma Delta) us Ns /\ Forall2 (convertible Gamma) (map (instantiate sigma) Us) Ns.
Proof.
  revert Us LENGTH SOLUTIONS. induction us as [ | u us IH]; intros [ | U Us] LENGTH SOLUTIONS; simpl in LENGTH; try discriminate.
  - exists []. split; econs.
  - inv SOLUTIONS. unfold task_solution in H1. simpl in H1.
    destruct H1 as [N A EQUAL COPY].
    assert (LENGTH' : length us = length Us) by lia.
    obtain (Ns & COPIES & EQUALS) with LENGTH' H2 by IH.
    exists (N :: Ns). split.
    + econs; eassumption.
    + simpl. econs; [ | exact EQUALS].
      obtain ([TYPING] & [TYPING']) with EQUAL by equality_typing.
      econs; eassumption.
Qed.

Lemma _head_image_copy_ground (Gamma : context) (Delta : assumptions (L := extended_language)) (h : term) (N : term)
  (HEAD : head_image h Delta = Some N)
  (GROUND : Forall (fun p : name * term => metas (snd p) = []) Delta)
  : copy Gamma Delta h N /\ metas N = [].
Proof.
  destruct h as [x | h h' | x A h | [c | X]]; simpl in HEAD; try discriminate.
  - split.
    + eapply copy_hyp; [exact HEAD | reflexivity].
    + obtain IN with HEAD by _copy_lookup_in. rewrite Forall_forall in GROUND.
      exact (GROUND (x, N) IN).
  - inv HEAD. split; [apply copy_con | reflexivity].
Qed.

Lemma _expanded_head_solution (Gamma : context) (Delta : assumptions (L := extended_language)) (h : term) (us : list term) (N : term) (Us : list term) (P : term) (E : equation (L := extended_language)) (sigma : assignment)
  (TYPED : assignment_typed sigma)
  (HEAD : head_image h Delta = Some N)
  (GROUND : Forall (fun p : name * term => metas (snd p) = []) Delta)
  (LENGTH : length us = length Us)
  (CHECK : checked_equation Gamma P (apps N Us) = Some E)
  (SOLUTIONS : Forall (fun t => task_solution t sigma) (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us) ++ [equation_task E]))
  : solution (mk_goal Gamma Delta (apps h us) P) sigma.
Proof.
  rewrite Forall_app in SOLUTIONS. destruct SOLUTIONS as (SOLUTIONS & EQUATION).
  inv EQUATION. change (solves sigma [E]) in H1.
  obtain (Ns & COPIES & EQUALS) with LENGTH SOLUTIONS by _argument_solutions.
  obtain (HEAD_COPY & HEAD_GROUND) with HEAD GROUND by _head_image_copy_ground.
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
  pose proof E.(equation_rhs_typing) as T_RHS. rewrite CONTEXT, RHS in T_RHS.
  rewrite solves_cons in H1 by exact TYPED. destruct H1 as (EQUAL & _).
  rewrite CONTEXT, LHS, RHS in EQUAL.
  assert (APPLICATION : Gamma ⊢ instantiate sigma (apps N Us) = apps N (map (instantiate sigma) Us) ⦂ E.(equation_type)).
  { rewrite <- instantiate_ground with (sigma := sigma) (M := N) at 2 by exact HEAD_GROUND.
    eapply instantiate_apps; [exact TYPED | exact T_RHS].
  }
  obtain (_ & [T_ARGS]) with APPLICATION by equality_typing.
  obtain [A T_HEAD ARGUMENTS] with T_ARGS by typing_apps.
  eapply solution_intro with (N := apps N Ns) (A := E.(equation_type)).
  - eapply equality_transitive; [exact EQUAL | ].
    eapply equality_transitive; [exact APPLICATION | ].
    eapply spine_typing_convertible_congr; [exact ARGUMENTS | exact EQUALS | ].
    apply equality_refl. exact T_HEAD.
  - eapply copy_apps; [exact HEAD_COPY | exact COPIES].
Qed.

Lemma _expanded_lam_solution (Gamma : context) (Delta : assumptions (L := extended_language)) (x : name) (x' : name) (A : typ L) (B : typ L) (M : term) (P : term) (sigma : assignment)
  (TYPED : assignment_typed sigma)
  (OUTPUT : Typing Gamma P (A -> B)%typ)
  (FRESH : ~ In x' (map fst Gamma))
  (SOLUTION : solution (mk_goal ((x', A) :: Gamma) ((x', Var_trm x') :: Delta) (subst1 x (Var_trm x') M) (App_trm P (Var_trm x'))) sigma)
  : solution (mk_goal Gamma Delta (@Lam_trm extended_language x A M) P) sigma.
Proof.
  destruct SOLUTION as [N B' EQUAL COPY]. simpl in EQUAL, COPY.
  assert (OUTPUT' : Typing (L := extended_language) ((x', A) :: Gamma) P (A -> B)%typ).
  { eapply Typing_weakening; [exact OUTPUT | ]. intros y C LOOKUP.
    eapply @Lookup_S with (L := extended_language); [ | exact LOOKUP]. rewrite Name.ne_iff. intros EQ. subst y.
    contradiction FRESH. eapply lookup_name_in. exact LOOKUP.
  }
  assert (T_APP : Typing (L := extended_language) ((x', A) :: Gamma) (App_trm P (Var_trm x')) B).
  { econs 2; [exact OUTPUT' | ]. econs 1. eapply @Lookup_Z with (L := extended_language); reflexivity. }
  pose proof (instantiate_typing sigma ((x', A) :: Gamma) (App_trm P (Var_trm x')) B TYPED T_APP) as T_IAPP.
  obtain ([T_IAPP'] & [T_N]) with EQUAL by equality_typing.
  obtain EQ with T_IAPP T_IAPP' by Typing_unique. subst B'.
  pose proof (instantiate_apps sigma ((x', A) :: Gamma) P [Var_trm x'] B TYPED T_APP) as APPLICATION.
  simpl apps in APPLICATION. simpl map in APPLICATION. rewrite instantiate_var in APPLICATION.
  pose proof (instantiate_typing sigma Gamma P (A -> B)%typ TYPED OUTPUT) as T_OUTPUT.
  assert (FRESH_OUTPUT : is_free_in x' (instantiate sigma P) = false).
  { destruct (is_free_in x' (instantiate sigma P)) eqn: FREE; [ | reflexivity].
    exfalso. contradiction FRESH. eapply typing_free_names; [exact T_OUTPUT | exact FREE].
  }
  eapply solution_intro with (N := @Lam_trm extended_language x' A N) (A := (A -> B)%typ).
  - eapply equality_transitive with (M' := @Lam_trm extended_language x' A (App_trm (instantiate sigma P) (Var_trm x'))).
    + apply equality_symmetric. eapply @equality_eta with (L := extended_language); [exact FRESH_OUTPUT | exact T_OUTPUT].
    + eapply @equality_Lam_same with (L := extended_language). eapply equality_transitive; [ | exact EQUAL].
      now apply equality_symmetric.
  - eapply copy_lam with (x' := x').
    + exact FRESH.
    + simpl. apply remove_In.
    + rewrite subst1_nil. exact COPY.
Qed.

Lemma _expand_sound (g : goal) (s : session) (ts : list task) (s' : session) (sigma : assignment)
  (INVARIANT : goal_invariant g)
  (TYPED : assignment_typed sigma)
  (EXPAND : expand g s = Some (ts, s'))
  (SOLUTIONS : Forall (fun t => task_solution t sigma) ts)
  : solution g sigma.
Proof.
  obtain EXPANSION with EXPAND by _expand_spec. destruct EXPANSION.
  - destruct INVARIANT as [C DISTINCT GROUND NORMAL SCOPED ASSUMPTIONS IMAGES OUTPUT].
    obtain [T_INPUT] with NORMAL by typNf_Typing.
    obtain (B & T_BODY & EQ) with T_INPUT by Typing_encode. red in EQ. subst C.
    destruct OUTPUT as [P' NORMAL' PATTERN EQUAL].
    obtain ([T_OUTPUT] & _) with EQUAL by equality_typing.
    inv SOLUTIONS. eapply _expanded_lam_solution; [exact TYPED | exact T_OUTPUT | | exact H1].
    apply Name.fresh_nm_variant1_notin.
  - destruct INVARIANT as [C DISTINCT GROUND NORMAL SCOPED ASSUMPTIONS IMAGES OUTPUT].
    pose proof (spine_reconstruct M) as RECONSTRUCT. rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
    replace (mk_goal Gamma Delta M P) with (mk_goal Gamma Delta (apps h us) P) by now rewrite RECONSTRUCT.
    eapply _expanded_head_solution; [exact TYPED | exact HEAD | exact IMAGES | | exact CHECK | exact SOLUTIONS].
    obtain LENGTH with TYPES by _argument_types_length.
    obtain LENGTH' with OUTPUTS by _fresh_outputs_length. lia.
Qed.

Lemma _goal_copy_ground (g : goal) (N : term)
  (INVARIANT : goal_invariant g)
  (COPY : copy g.(goal_context) g.(goal_assumptions) g.(goal_input) N)
  : metas N = [].
Proof.
  destruct INVARIANT as [A DISTINCT GROUND NORMAL SCOPED TYPED IMAGES OUTPUT].
  eapply copy_ground; [ | exact SCOPED | exact GROUND | exact IMAGES | exact COPY].
  intros x FREE. rewrite <- is_free_in_iff in FREE.
  obtain [T] with NORMAL by typNf_Typing. eapply typing_free_names; eassumption.
Qed.

Lemma _argument_copies_ground (Gamma : context) (Delta : assumptions (L := extended_language)) (us : list term) (Us : list term) (Ns : list term)
  (LENGTH : length us = length Us)
  (STATIC : Forall task_invariant (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us)))
  (COPIES : Forall2 (copy Gamma Delta) us Ns)
  : Forall (fun N : term => metas N = []) Ns.
Proof.
  revert Us LENGTH STATIC. induction COPIES as [ | u N us Ns COPY COPIES IH]; intros [ | U Us] LENGTH STATIC; simpl in LENGTH; try discriminate.
  - econs.
  - inv STATIC. econs.
    + eapply _goal_copy_ground with (g := mk_goal Gamma Delta u U); [exact H1 | exact COPY].
    + eapply IH with (Us := Us); [lia | exact H2].
Qed.

Lemma _expanded_equation_ground (Gamma : context) (Delta : assumptions (L := extended_language)) (h : term) (us : list term) (N : term) (Us : list term) (P : term) (E : equation (L := extended_language)) (sigma : assignment)
  (TYPED : assignment_typed sigma)
  (HEAD : head_image h Delta = Some N)
  (GROUND : Forall (fun p : name * term => metas (snd p) = []) Delta)
  (LENGTH : length us = length Us)
  (CHECK : checked_equation Gamma P (apps N Us) = Some E)
  (STATIC : Forall task_invariant (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us)))
  (SOLUTIONS : Forall (fun t => task_solution t sigma) (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us)))
  : equation_ground sigma E.
Proof.
  obtain (Ns & COPIES & EQUALS) with LENGTH SOLUTIONS by _argument_solutions.
  obtain EMPTY with LENGTH STATIC COPIES by _argument_copies_ground.
  obtain (HEAD_COPY & HEAD_GROUND) with HEAD GROUND by _head_image_copy_ground.
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields.
  pose proof E.(equation_rhs_typing) as T_RHS. rewrite CONTEXT, RHS in T_RHS.
  assert (APPLICATION : Gamma ⊢ instantiate sigma (apps N Us) = apps N (map (instantiate sigma) Us) ⦂ E.(equation_type)).
  { rewrite <- instantiate_ground with (sigma := sigma) (M := N) at 2 by exact HEAD_GROUND.
    eapply instantiate_apps; [exact TYPED | exact T_RHS].
  }
  obtain (_ & [T_ARGS]) with APPLICATION by equality_typing.
  obtain [A T_HEAD ARGUMENTS] with T_ARGS by typing_apps.
  unfold equation_ground. rewrite CONTEXT, RHS. intros T.
  eapply normalise_equal_ground with (M' := apps N Ns).
  - eapply equality_transitive; [exact APPLICATION | ].
    eapply spine_typing_convertible_congr; [exact ARGUMENTS | exact EQUALS | ].
    apply equality_refl. exact T_HEAD.
  - rewrite HOPUInvariants.metas_apps_empty by exact EMPTY. exact HEAD_GROUND.
Qed.

Lemma _ground_after_copies (sigma : assignment) (ts : list task) (E : equation (L := extended_language))
  (COPYING : Forall (fun t => match t with copy_task _ => True | equation_task _ => False end) ts)
  (READY : Forall (fun t => task_solution t sigma) ts -> equation_ground sigma E)
  : forall prefix : list task, forall E' : equation (L := extended_language), forall suffix : list task, ts ++ [equation_task E] = prefix ++ equation_task E' :: suffix -> Forall (fun t => task_solution t sigma) prefix -> equation_ground sigma E'.
Proof.
  induction COPYING as [ | [g | E''] ts COPY COPYING IH]; intros prefix E' suffix SPLIT SOLUTIONS; [ | | contradiction].
  - destruct prefix as [ | t prefix].
    + simpl in SPLIT. injection SPLIT as EQ EQ'. subst E'. apply READY. econs.
    + assert (LENGTH := f_equal (@length task) SPLIT). simpl in LENGTH. rewrite length_app in LENGTH. simpl in LENGTH. lia.
  - destruct prefix as [ | t prefix]; [discriminate SPLIT | ].
    simpl in SPLIT. injection SPLIT as EQ SPLIT. subst t. inv SOLUTIONS.
    apply IH with (prefix := prefix) (suffix := suffix); [ | exact SPLIT | eassumption].
    intros SOLUTIONS'. apply READY. econs; eassumption.
Qed.

Lemma _expanded_ordered (g : goal) (s : session) (ts : list task) (s' : session)
  (INVARIANT : goal_invariant g)
  (EXPAND : expand g s = Some (ts, s'))
  (STATIC : Forall task_invariant ts)
  : ordered_ground s' ts.
Proof.
  obtain EXPANSION with EXPAND by _expand_spec. destruct EXPANSION; intros prefix E' suffix SPLIT sigma TYPED SOLVES SOLUTIONS.
  - destruct prefix as [ | t prefix]; [discriminate SPLIT | ].
    assert (LENGTH := f_equal (@length task) SPLIT). simpl in LENGTH. rewrite length_app in LENGTH. simpl in LENGTH. lia.
  - destruct INVARIANT as [A DISTINCT GROUND NORMAL SCOPED ASSUMPTIONS IMAGES OUTPUT].
    rewrite Forall_app in STATIC. destruct STATIC as (STATIC & EQUATION).
    eapply _ground_after_copies; [ | | exact SPLIT | exact SOLUTIONS].
    + rewrite Forall_map. rewrite Forall_forall. intros p IN. exact I.
    + intros ARGUMENTS. eapply _expanded_equation_ground; [exact TYPED | exact HEAD | exact IMAGES | | exact CHECK | exact STATIC | exact ARGUMENTS].
      obtain LENGTH with TYPES by _argument_types_length.
      obtain LENGTH' with OUTPUTS by _fresh_outputs_length. lia.
Qed.

Lemma _ordered_expand (g : goal) (s : session) (ts : list task) (s' : session) (rest : list task)
  (INVARIANT : goal_invariant g)
  (EXPAND : expand g s = Some (ts, s'))
  (STATIC : Forall task_invariant ts)
  (CONSTRAINTS : s'.(HOPUSessionCore.constraints) = s.(HOPUSessionCore.constraints))
  (ORDERED : ordered_ground s (copy_task g :: rest))
  : ordered_ground s' (ts ++ rest).
Proof.
  intros prefix E suffix SPLIT sigma TYPED SOLVES SOLUTIONS.
  eapply _ground_dependencies_app; [ | | exact SPLIT | exact SOLUTIONS].
  - intros prefix' E' suffix' SPLIT' SOLUTIONS'.
    eapply _expanded_ordered; [exact INVARIANT | exact EXPAND | exact STATIC | exact SPLIT' | exact TYPED | exact SOLVES | exact SOLUTIONS'].
  - intros SOLUTIONS' prefix' E' suffix' SPLIT' SOLUTIONS''.
    apply ORDERED with (prefix := copy_task g :: prefix') (suffix := suffix'); [now rewrite SPLIT' | exact TYPED | now rewrite <- CONSTRAINTS | ].
    econs; [ | exact SOLUTIONS''].
    eapply _expand_sound; [exact INVARIANT | exact TYPED | exact EXPAND | exact SOLUTIONS'].
Qed.

Lemma _occurrence_typing (Gamma : context) (Psi : meta_context_data) (n : nat) (A : typ L)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  : inhabited (Typing Gamma (occurrence (n, (Psi, A)) Gamma) A).
Proof.
  obtain EQ with CONTEXT by check_meta_context_sound.
  rewrite <- EQ. econs. exact (identity_assignment_typed (n, (Psi, A))).
Qed.

Lemma _fresh_output_patterns (Gamma : context) (Psi : meta_context_data) (n : nat) (As : list (typ L)) (Us : list term) (n' : nat)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (OUTPUTS : fresh_outputs Psi Gamma n As = (Us, n'))
  : Forall2 (fun A => fun U => HOPUInvariants.normal_pattern_result (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) U A) As Us.
Proof.
  unfold fresh_outputs in OUTPUTS. injection OUTPUTS as <- <-.
  generalize 0 as k. induction As as [ | A As IH]; intros k; simpl; econs.
  - pose proof (_occurrence_typing Gamma Psi (n + k) A CONTEXT) as [T].
    eapply HOPUInvariants.typed_pattern_normal.
    + exact T.
    + eapply HOPUInvariants.flexible_apps_variables_pattern.
      * exact T.
      * obtain EQ with CONTEXT by check_meta_context_sound.
        rewrite <- EQ. exact (meta_context_data_nodup Psi).
  - apply IH.
Qed.

Lemma _arrow_argument_typings (Gamma : context) (A : typ L) (A' : typ L) (us : list term) (As : list (typ L))
  (ARGS : spine_typing Gamma A us A')
  (TYPES : arrow_arguments A (length us) = Some As)
  : Forall2 (fun u => fun B => inhabited (Typing Gamma u B)) us As.
Proof.
  revert As TYPES. induction ARGS; intros As TYPES; simpl in TYPES.
  - destruct A; simpl in TYPES; inv TYPES; econs.
  - destruct (arrow_arguments A' (length Ms)) as [As' | ] eqn: REST; [ | discriminate].
    inv TYPES. econs; [now econs | ]. apply IHARGS. reflexivity.
Qed.

Lemma _head_argument_typings (Gamma : context) (M : term) (A : typ L) (h : term) (us : list term) (As : list (typ L))
  (T : Typing Gamma M A)
  (SPINE : spine M = (h, us))
  (TYPES : argument_types Gamma h (length us) = Some As)
  : Forall2 (fun u => fun B => inhabited (Typing Gamma u B)) us As.
Proof.
  pose proof (spine_reconstruct M) as RECONSTRUCT. rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
  rewrite <- RECONSTRUCT in T. obtain [B HEAD ARGS] with T by typing_apps.
  unfold argument_types in TYPES. rewrite TypeInfer_eq_Some_intro with (TYPING := HEAD) in TYPES.
  eapply _arrow_argument_typings; eassumption.
Qed.

Lemma _spine_ground_arguments (M : term) (h : term) (us : list term)
  (SPINE : spine M = (h, us))
  (GROUND : metas M = [])
  : Forall (fun u => metas u = []) us.
Proof.
  rewrite HOPUInvariants.metas_spine, SPINE in GROUND. simpl in GROUND.
  obtain (_ & GROUND') with GROUND by app_eq_nil.
  rewrite Forall_forall. intros u IN. destruct (metas u) as [ | X Xs] eqn: METAS; [reflexivity | ].
  assert (IN' : In X (flat_map metas us)).
  { rewrite in_flat_map. exists u. split; [exact IN | ]. rewrite METAS. now left. }
  rewrite GROUND' in IN'. contradiction.
Qed.

Lemma _argument_tasks_invariant (Gamma : context) (Delta : assumptions (L := extended_language)) (us : list term) (As : list (typ L)) (Us : list term)
  (DISTINCT : NoDup (map fst Gamma))
  (SCOPED : assumptions_scoped Gamma Delta)
  (TYPED : assumptions_typed Gamma Delta)
  (IMAGES : Forall (fun p : name * term => metas (snd p) = []) Delta)
  (GROUND : Forall (fun u => metas u = []) us)
  (NORMAL : Forall (fun u => exists A, typNf Gamma u A) us)
  (INPUTS : Forall2 (fun u => fun A => inhabited (Typing Gamma u A)) us As)
  (OUTPUTS : Forall2 (fun A => fun U => HOPUInvariants.normal_pattern_result (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) U A) As Us)
  : Forall task_invariant (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us)).
Proof.
  revert Us OUTPUTS GROUND NORMAL. induction INPUTS as [ | u A us As [T] INPUTS IH]; intros Us OUTPUTS GROUND NORMAL; inv OUTPUTS; simpl; econs.
  - rewrite Forall_cons_iff in GROUND, NORMAL.
    destruct GROUND as [GROUND GROUND']. destruct NORMAL as ((A' & NORMAL') & NORMAL'').
    obtain [T'] with NORMAL' by typNf_Typing.
    obtain EQ with T T' by Typing_unique. subst A'.
    econs; eassumption.
  - eapply IH.
    + eassumption.
    + now apply Forall_inv_tail in GROUND.
    + now apply Forall_inv_tail in NORMAL.
Qed.

Lemma _lookup_fresh_context (Gamma : context) (x : name) (A : typ L) (x' : name) (A' : typ L)
  (FRESH : ~ In x (map fst Gamma))
  (LOOKUP : Lookup (L := extended_language) x' A' Gamma)
  : Lookup (L := extended_language) x' A' ((x, A) :: Gamma).
Proof.
  eapply @Lookup_S with (L := extended_language); [ | exact LOOKUP]. rewrite Name.ne_iff. intros EQ. subst x'.
  apply FRESH. exact (@lookup_name_in extended_language Gamma x A' LOOKUP).
Defined.

Lemma _assumptions_fresh_context (Gamma : context) (Delta : assumptions (L := extended_language)) (x : name) (A : typ L)
  (FRESH : ~ In x (map fst Gamma))
  (TYPED : assumptions_typed Gamma Delta)
  : assumptions_typed (L := extended_language) ((x, A) :: Gamma) ((x, Var_trm x) :: Delta).
Proof.
  econs.
  - exists A. split; econs.
    + apply @Lookup_Z with (L := extended_language); reflexivity.
    + apply @Var_typ with (L := extended_language). apply @Lookup_Z with (L := extended_language); reflexivity.
  - unfold assumptions_typed in TYPED. rewrite Forall_forall in TYPED |- *. intros [x' M] IN.
    obtain (A' & [LOOKUP] & [T]) with IN by TYPED.
    exists A'. split; econs.
    + now apply _lookup_fresh_context.
    + eapply Typing_weakening; [exact T | ]. intros x'' A'' LOOKUP'.
      now apply _lookup_fresh_context.
Qed.

Lemma _output_fresh_application (Gamma : context) (x : name) (A : typ L) (B : typ L) (P : term)
  (FRESH : ~ In x (map fst Gamma))
  (OUTPUT : HOPUInvariants.normal_pattern_result (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) P (A -> B)%typ)
  : HOPUInvariants.normal_pattern_result (L := extended_language) is_flexible_symbol ((x, A) :: Gamma) (context_names ((x, A) :: Gamma)) (App_trm P (Var_trm x)) B.
Proof.
  destruct OUTPUT as [P' NORMAL PATTERN EQUAL].
  obtain [T] with NORMAL by typNf_Typing.
  assert (FRESH' : is_free_in x P' = false).
  { rewrite <- not_true_iff_false. intros FREE. apply FRESH. eapply typing_free_names; eassumption. }
  assert (NORMAL' : typNf (L := extended_language) ((x, A) :: Gamma) P' (A -> B)%typ).
  { eapply HOPUInvariants.typNf_context; [exact NORMAL | ].
    intros x' A' FREE LOOKUP. now apply _lookup_fresh_context.
  }
  assert (PATTERN' : pattern (L := extended_language) is_flexible_symbol ((x, A) :: Gamma) (context_names ((x, A) :: Gamma)) P').
  { destruct PATTERN as [v SHAPE]. econs. eapply HOPUInvariants.pattern_shape_context; [exact SHAPE | | ].
    - intros x' A' FREE LOOKUP. now apply _lookup_fresh_context.
    - intros x' FREE IN. now right.
  }
  assert (ARGS : spine_typing (L := extended_language) ((x, A) :: Gamma) (A -> B)%typ [Var_trm x] B).
  { eapply @spine_typing_cons with (L := extended_language).
    - apply @Var_typ with (L := extended_language). apply @Lookup_Z with (L := extended_language); reflexivity.
    - apply @spine_typing_nil with (L := extended_language).
  }
  assert (DISTINCT : NoDup [x]) by now repeat econs.
  assert (SCOPE : incl [x] (context_names ((x, A) :: Gamma))).
  { intros x' [<- | CONTRA]; [now left | contradiction]. }
  assert (FRESH'' : forall x', In x' [x] -> is_free_in x' P' = false).
  { intros x' [<- | CONTRA]; [exact FRESH' | contradiction]. }
  pose proof (@HOPUInvariants.normal_pattern_apply_vars extended_language is_flexible_symbol ((x, A) :: Gamma) (context_names ((x, A) :: Gamma)) P' (A -> B)%typ [x] B NORMAL' PATTERN' ARGS DISTINCT SCOPE FRESH'') as [P'' NORMAL'' PATTERN'' EQUAL'].
  eapply HOPUInvariants.normal_pattern_result_intro with (M' := P''); [exact NORMAL'' | exact PATTERN'' | ].
  eapply equality_transitive; [ | exact EQUAL'].
  eapply equality_App.
  - eapply equality_weakening; [exact EQUAL | ]. intros x' A' LOOKUP.
    now apply _lookup_fresh_context.
  - apply equality_refl. apply @Var_typ with (L := extended_language). apply @Lookup_Z with (L := extended_language); reflexivity.
Qed.

Lemma _lam_goal_invariant (Gamma : context) (Delta : assumptions (L := extended_language)) (x : name) (x' : name) (A : typ L) (M : term) (P : term)
  (INVARIANT : goal_invariant (mk_goal Gamma Delta (@Lam_trm extended_language x A M) P))
  (FRESH : ~ In x' (map fst Gamma))
  : goal_invariant (mk_goal ((x', A) :: Gamma) ((x', Var_trm x') :: Delta) (subst1 x (Var_trm x') M) (App_trm P (Var_trm x'))).
Proof.
  destruct INVARIANT as [B DISTINCT GROUND NORMAL SCOPED TYPED IMAGES OUTPUT]. simpl in *.
  inv NORMAL; [inv u_typNe | ]. econs; cbn [goal_context goal_input goal_assumptions goal_output].
  - simpl. now econs.
  - rewrite HOPUInvariants.metas_subst1_rename. exact GROUND.
  - eapply @typNf_subst1_rename_body with (L := extended_language); [eassumption | ].
    rewrite <- not_true_iff_false. intros FREE. apply FRESH.
    eapply typing_free_names; [ | exact FREE].
    apply @Lam_typ with (L := extended_language). apply Typing_retraction. eapply typNf_Typing; eassumption.
  - now apply @_copy_assumptions_open_scoped with (L := extended_language).
  - now apply _assumptions_fresh_context.
  - econs; [reflexivity | exact IMAGES].
  - now apply _output_fresh_application.
Qed.

Lemma _expand_invariant (g : goal) (s : session) (ts : list task) (s' : session)
  (INVARIANT : goal_invariant g)
  (EXPAND : expand g s = Some (ts, s'))
  : Forall task_invariant ts.
Proof.
  obtain EXPANSION with EXPAND by _expand_spec. destruct EXPANSION.
  - econs; [ | econs]. eapply _lam_goal_invariant; [exact INVARIANT | ].
    apply Name.fresh_nm_variant1_notin.
  - destruct INVARIANT as [A DISTINCT GROUND NORMAL SCOPED TYPED IMAGES OUTPUT]. simpl in *.
    obtain [T] with NORMAL by typNf_Typing.
    obtain INPUTS with T SPINE TYPES by _head_argument_typings.
    obtain PATTERNS with CONTEXT OUTPUTS by _fresh_output_patterns.
    obtain GROUND' with SPINE GROUND by _spine_ground_arguments.
    pose proof (HOPUInvariants.typNf_spine_normal Gamma M A NORMAL) as NORMAL'.
    rewrite SPINE in NORMAL'. simpl in NORMAL'.
    rewrite Forall_app. split.
    + eapply _argument_tasks_invariant; eassumption.
    + econs; [ | econs]. unfold task_invariant.
      obtain [CONTEXT' LHS RHS] with CHECK by checked_equation_fields.
      pose proof E.(equation_lhs_typing) as T'. rewrite CONTEXT', LHS in T'.
      pose proof OUTPUT as [P' NORMAL'' PATTERN' EQUAL].
      obtain ([T''] & _) with EQUAL by equality_typing.
      obtain EQ with T'' T' by Typing_unique.
      rewrite CONTEXT', LHS, <- EQ. exact OUTPUT.
Qed.

Lemma _fresh_output_meta_bound (Psi : meta_context_data) (Gamma : context) (n : nat) (As : list (typ L)) (Us : list term) (n' : nat) (U : term) (X : meta)
  (OUTPUTS : fresh_outputs Psi Gamma n As = (Us, n'))
  (IN : In U Us)
  (MEMBER : In X (metas U))
  : fst X < n'.
Proof.
  unfold fresh_outputs in OUTPUTS. injection OUTPUTS as <- <-.
  rewrite in_map_iff in IN. destruct IN as ([k A] & <- & IN).
  unfold occurrence in MEMBER. rewrite metas_apps_variables in MEMBER. simpl in MEMBER.
  destruct MEMBER as [EQ | CONTRA]; [subst X | contradiction]. simpl.
  rewrite in_combine_seq in IN.
  assert (LT : k < length As).
  { rewrite <- nth_error_Some. now rewrite IN. }
  lia.
Qed.

Lemma _expand_metas (g : goal) (s : session) (ts : list task) (s' : session)
  (INVARIANT : goal_invariant g)
  (FRESH : forall X, In X (metas g.(goal_output)) -> fst X < s.(HOPUSessionCore.fresh))
  (EXPAND : expand g s = Some (ts, s'))
  : Forall (fun t => forall X, In X (task_metas t) -> fst X < s'.(HOPUSessionCore.fresh)) ts.
Proof.
  obtain EXPANSION with EXPAND by _expand_spec. destruct EXPANSION.
  - econs; [ | econs]. intros X IN. simpl in IN. rewrite app_nil_r in IN. now apply FRESH.
  - destruct INVARIANT as [A DISTINCT GROUND NORMAL SCOPED TYPED IMAGES OUTPUT]. simpl in FRESH.
    assert (BOUND : forall U, In U Us -> forall X, In X (metas U) -> fst X < n).
    { intros U IN X MEMBER. eapply _fresh_output_meta_bound; eassumption. }
    assert (SUPPLY : s.(HOPUSessionCore.fresh) <= n).
    { unfold fresh_outputs in OUTPUTS. injection OUTPUTS as EQ EQ'. lia. }
    assert (GROUND' : metas N = []).
    { destruct h as [x | h h' | x A' h | [c | X]]; simpl in HEAD; try discriminate.
      - obtain IN with HEAD by _copy_lookup_in. rewrite Forall_forall in IMAGES.
        exact (IMAGES (x, N) IN).
      - injection HEAD as <-. reflexivity.
    }
    rewrite Forall_app. split.
    + rewrite Forall_map, Forall_forall. intros [u U] IN X MEMBER. simpl in MEMBER |- *.
      obtain IN' with IN by in_combine_r.
      obtain LT with IN' MEMBER by BOUND. lia.
    + econs; [ | econs]. intros X IN. simpl in IN |- *.
      obtain [CONTEXT' LHS RHS] with CHECK by checked_equation_fields.
      rewrite LHS, RHS, metas_apps, GROUND' in IN. simpl in IN.
      rewrite in_app_iff in IN. destruct IN as [IN | IN].
      * obtain LT with IN by FRESH. lia.
      * rewrite in_flat_map in IN. destruct IN as (U & IN & MEMBER).
        obtain LT with IN MEMBER by BOUND. lia.
Qed.

Lemma _arrow_arguments_exists (Gamma : context) (A : typ L) (A' : typ L) (us : list term)
  (ARGS : spine_typing Gamma A us A')
  : exists As, arrow_arguments A (length us) = Some As.
Proof.
  induction ARGS; simpl.
  - destruct A; now exists [].
  - destruct IHARGS as (As & TYPES). rewrite TYPES. now exists (A :: As).
Qed.

Lemma _replace_spine_typing (Gamma : context) (A : typ L) (A' : typ L) (us : list term) (As : list (typ L)) (Us : list term)
  (ARGS : spine_typing Gamma A us A')
  (TYPES : arrow_arguments A (length us) = Some As)
  (OUTPUTS : Forall2 (fun A => fun U => HOPUInvariants.normal_pattern_result (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) U A) As Us)
  : inhabited (spine_typing Gamma A Us A').
Proof.
  revert As Us TYPES OUTPUTS. induction ARGS; intros As Us TYPES OUTPUTS; simpl in TYPES.
  - destruct A; inv TYPES; inv OUTPUTS; econs; econs.
  - destruct (arrow_arguments A' (length Ms)) as [As' | ] eqn: REST; [ | discriminate].
    inv TYPES. inv OUTPUTS.
    match goal with H : HOPUInvariants.normal_pattern_result _ _ _ _ _ |- _ => destruct H as [N NORMAL PATTERN EQUAL] end.
    obtain ([T] & _) with EQUAL by equality_typing.
    pose proof (IHARGS As' l' eq_refl H3) as [ARGS'].
    econs. now econs.
Qed.

Lemma _expand_exists (g : goal) (s : session) (sigma : assignment)
  (INVARIANT : goal_invariant g)
  (TYPED : assignment_typed sigma)
  (SOLUTION : solution g sigma)
  : exists ts, exists s', expand g s = Some (ts, s').
Proof.
  destruct g as [Gamma Delta M P].
  destruct INVARIANT as [A DISTINCT GROUND NORMAL SCOPED ASSUMPTIONS IMAGES OUTPUT].
  destruct SOLUTION as [M' A' EQUAL COPY].
  cbn [goal_context goal_assumptions goal_input goal_output] in *.
  obtain (Psi & CONTEXT) with DISTINCT by (@check_meta_context_complete L).
  destruct NORMAL as [M A NE BASIC | x M A A'' NORMAL].
  - pose proof (HOPUInvariants.ground_neutral_pattern Gamma M A NE (context_names Gamma) GROUND) as SHAPE.
    obtain RIGID with SHAPE by HOPUInvariants.pattern_shape_rigid_atom.
    destruct (spine M) as [h us] eqn: SPINE. simpl in RIGID.
    pose proof (spine_reconstruct M) as RECONSTRUCT. rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
    obtain [T] with NE by typNe_Typing. rewrite <- RECONSTRUCT in T, COPY.
    obtain [B HEAD ARGS] with T by typing_apps.
    obtain (N' & Ns & EQ & HEAD_COPY & COPIES) with COPY by copy_apps_inv.
    assert (HEAD_IMAGE : exists N, head_image h Delta = Some N /\ copy Gamma Delta h N).
    { destruct RIGID.
      - inv HEAD_COPY. exists N. split; [exact HYP | ]. econs 1; [exact HYP | reflexivity].
      - exists (@Con_trm extended_language (external c)). split; [reflexivity | econs].
    }
    destruct HEAD_IMAGE as (N & IMAGE & HEAD_COPY').
    obtain [HEAD'] with ASSUMPTIONS HEAD_COPY' HEAD by copy_typing.
    obtain (As & TYPES) with ARGS by _arrow_arguments_exists.
    assert (TYPES' : argument_types Gamma h (length us) = Some As).
    { unfold argument_types. rewrite TypeInfer_eq_Some_intro with (TYPING := HEAD). exact TYPES. }
    destruct (fresh_outputs Psi Gamma s.(HOPUSessionCore.fresh) As) as [Us n] eqn: OUTPUTS.
    obtain PATTERNS with CONTEXT OUTPUTS by _fresh_output_patterns.
    obtain [ARGS'] with ARGS TYPES PATTERNS by _replace_spine_typing.
    obtain T' with ARGS' HEAD' by spine_typing_apps.
    destruct OUTPUT as [P' NORMAL' PATTERN EQUAL'].
    obtain ([T_P] & _) with EQUAL' by equality_typing.
    obtain (E & CHECK) with T_P T' by HOPUInvariants.checked_equation_complete.
    unfold expand, bind, pure, B.option_isMonad, B.maybe. cbn [goal_context goal_assumptions goal_input goal_output]. rewrite CONTEXT.
    destruct M; try (inv NE).
    all: rewrite SPINE, IMAGE, TYPES', OUTPUTS, CHECK.
    all: now eexists _, _.
  - unfold expand, bind, pure, B.option_isMonad, B.maybe. cbn [goal_context goal_assumptions goal_input goal_output]. rewrite CONTEXT.
    now eexists _, _.
Qed.

Lemma step_invariant (st : state) (st' : state)
  (INVARIANT : state_invariant st)
  (STEP : step st = inl st')
  : state_invariant st'.
Proof.
  destruct st as [ts s]. unfold step in STEP. simpl in STEP.
  destruct ts as [ | [g | E] ts]; [discriminate | | ].
  - destruct (expand g s) as [[ts' s'] | ] eqn: EXPAND; [ | discriminate].
    inv STEP. destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED].
    cbn [current pending] in *.
    rewrite Forall_cons_iff in TASKS, FRESH.
    destruct TASKS as (STATIC & TAIL). destruct FRESH as (BOUND & BOUNDS).
    obtain (VALID' & LE & CONSTRAINTS) with VALID EXPAND by _expand_session.
    obtain STATIC' with STATIC EXPAND by _expand_invariant.
    econs; cbn [current pending].
    + exact VALID'.
    + obtain EXPANSION with EXPAND by _expand_spec. destruct EXPANSION.
      * exact IMAGES.
      * now apply HOPUSessionPatterns.reserve_pattern.
    + rewrite Forall_app. split; assumption.
    + rewrite Forall_app. split.
      * eapply _expand_metas; [exact STATIC | exact BOUND | exact EXPAND].
      * rewrite Forall_forall in BOUNDS |- *. intros t IN X MEMBER.
        pose proof (BOUNDS t IN X MEMBER) as LT. lia.
    + eapply _ordered_expand; eassumption.
  - obtain SUPPORTED with INVARIANT by _front_supported.
    destruct (HOPUSession.extend s [E]) as [s' | reason] eqn: EXTEND; [ | discriminate].
    inv STEP. destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED].
    cbn [current pending] in *.
    rewrite Forall_cons_iff in TASKS, FRESH.
    destruct TASKS as (STATIC & TAIL). destruct FRESH as (BOUND & BOUNDS).
    obtain LE with EXTEND by HOPUSession.extend_fresh.
    econs; cbn [current pending].
    + eapply HOPUSession.extend_valid; eassumption.
    + eapply HOPUSessionPatterns.extend_assignment_pattern; eassumption.
    + exact TAIL.
    + rewrite Forall_forall in BOUNDS |- *. intros t IN X MEMBER.
      pose proof (BOUNDS t IN X MEMBER) as LT. lia.
    + eapply _ordered_equation; [exact ORDERED | ].
      now eapply HOPUSession.extend_constraints.
Qed.

(** A step creates no solutions. *)
Lemma step_sound (st : state) (st' : state) (sigma : assignment)
  (INVARIANT : state_invariant st)
  (STEP : step st = inl st')
  (SOLUTIONS : solutions st' sigma)
  : solutions st sigma.
Proof.
  destruct st as [ts s]. destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED].
  unfold step in STEP. simpl in STEP.
  destruct ts as [ | [g | E] ts]; [discriminate | | ].
  - destruct (expand g s) as [[ts' s'] | ] eqn: EXPAND; [ | discriminate].
    inv STEP. destruct SOLUTIONS as [TYPED SOLVES GOALS]. simpl in SOLVES, GOALS.
    obtain (VALID' & FRESH' & CONSTRAINTS) with VALID EXPAND by _expand_session.
    rewrite CONSTRAINTS in SOLVES. rewrite Forall_app in GOALS. destruct GOALS as (GOALS & TAIL).
    inv TASKS. econs; [exact TYPED | exact SOLVES | ].
    econs; [ | exact TAIL]. eapply _expand_sound; eassumption.
  - destruct (HOPUSession.extend s [E]) as [s' | reason] eqn: EXTEND; inv STEP.
    destruct SOLUTIONS as [TYPED SOLVES GOALS]. simpl in SOLVES, GOALS.
    rewrite HOPUSession.extend_constraints with (s := s) (Es := [E]) in SOLVES by exact EXTEND.
    rewrite solves_app in SOLVES. destruct SOLVES as (SOLVES & EQUATION).
    econs; [exact TYPED | exact SOLVES | ]. econs; [exact EQUATION | exact GOALS].
Qed.

Definition agrees_below (n : nat) (sigma : assignment) (sigma' : assignment) : Prop :=
  forall X : meta, fst X < n -> sigma X = sigma' X.

Corollary agrees_below_refl (n : nat) (sigma : assignment)
  : agrees_below n sigma sigma.
Proof.
  intros X LT. reflexivity.
Qed.

Lemma _expanded_lam_complete (Gamma : context) (Delta : assumptions (L := extended_language)) (x : name) (x' : name) (A : typ L) (B : typ L) (M : term) (P : term) (sigma : assignment)
  (FRESH : ~ In x' (map fst Gamma))
  (SCOPED : scoped Gamma (@Lam_trm extended_language x A M))
  (SCOPED' : assumptions_scoped Gamma Delta)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma P (A -> B)%typ)
  (SOLUTION : solution (mk_goal Gamma Delta (@Lam_trm extended_language x A M) P) sigma)
  : solution (mk_goal ((x', A) :: Gamma) ((x', Var_trm x') :: Delta) (subst1 x (Var_trm x') M) (App_trm P (Var_trm x'))) sigma.
Proof.
  destruct SOLUTION as [N C EQUAL COPY]. simpl in EQUAL, COPY.
  assert (SHAPE : exists y : name, exists M' : term, N = @Lam_trm extended_language y A M').
  { inv COPY. eauto. }
  destruct SHAPE as (y & M' & EQ). subst N.
  obtain ([TYPING_I] & [TYPING_N]) with EQUAL by equality_typing.
  assert (EQ : C = (A -> B)%typ).
  { eapply @Typing_unique with (L := extended_language); [exact TYPING_I | ]. now apply instantiate_typing. }
  subst C.
  assert (LE : @le_ctx extended_language Gamma ((x', A) :: Gamma)) by now apply @HOPU.le_ctx_fresh_cons with (L := extended_language).
  assert (TYPING_P' : Typing (L := extended_language) ((x', A) :: Gamma) P (A -> B)%typ).
  { eapply Typing_weakening; [exact TYPING | exact LE]. }
  assert (TYPING_X : Typing (L := extended_language) ((x', A) :: Gamma) (Var_trm x') A).
  { econs 1. exact (@Lookup_Z extended_language x' A Gamma x' A eq_refl eq_refl). }
  assert (TYPING_N' : Typing (L := extended_language) ((x', A) :: Gamma) (@Lam_trm extended_language y A M') (A -> B)%typ).
  { eapply Typing_weakening; [exact TYPING_N | exact LE]. }
  obtain (B' & TYPING_BODY & EQ) with TYPING_N' by Typing_encode.
  injection EQ as <-.
  eapply solution_intro with (N := subst1 y (Var_trm x') M') (A := B).
  - change (@equality extended_language ((x', A) :: Gamma) (instantiate sigma (App_trm P (Var_trm x'))) (subst1 y (Var_trm x') M') B).
    eapply equality_transitive with (M' := App_trm (instantiate sigma P) (Var_trm x')).
    + change (@equality extended_language ((x', A) :: Gamma) (instantiate sigma (apps P [Var_trm x'])) (apps (instantiate sigma P) (map (instantiate sigma) [Var_trm x'])) B).
      apply instantiate_apps; [exact TYPED | ]. simpl. now apply @App_typ with (L := extended_language) (ty1 := A).
    + eapply equality_transitive with (M' := App_trm (@Lam_trm extended_language y A M') (Var_trm x')).
      * eapply equality_App.
        { eapply equality_weakening; [exact EQUAL | exact LE]. }
        { now apply equality_refl. }
      * assert (BETA : @equality extended_language ((x', A) :: Gamma) (App_trm (@Lam_trm extended_language y A M') (Var_trm x')) (subst_trm (one_subst y (Var_trm x')) M') B).
        { apply equality_beta; [exact TYPING_BODY | exact TYPING_X]. }
        obtain (_ & [TYPING_BODY']) with BETA by equality_typing.
        eapply equality_transitive; [exact BETA | ].
        apply alpha_equiv_equality; [exact TYPING_BODY' | ]. symmetry. apply subst1_nice.
  - eapply @copy_lam_inv with (L := extended_language); eassumption.
Qed.

Lemma _indexed_assignment_extension (Gamma : context) (Psi : meta_context_data) (As : list (typ L)) (Ns : list term) (sigma : assignment) (n : nat)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (TYPED : assignment_typed sigma)
  (TYPINGS : Forall2 (fun A => fun N => inhabited (Typing Gamma N A)) As Ns)
  : forall k, exists sigma', inhabited (assignment_typed sigma') /\ agrees_below (n + k) sigma sigma' /\ Forall2 (fun p : nat * typ L => fun N => n + k <= n + fst p /\ sigma' (n + fst p, (Psi, snd p)) = N) (combine (seq k (length As)) As) Ns.
Proof.
  obtain CONTEXT_EQ with CONTEXT by check_meta_context_sound.
  induction TYPINGS as [ | A N As Ns [T_N] TYPINGS IH]; intros k.
  - exists sigma. splits; [now econs | apply agrees_below_refl | econs].
  - pose proof (IH (S k)) as (sigma' & [TYPED'] & AGREE & IMAGES).
    set (X := (n + k, (Psi, A))).
    assert (T_X : Typing (L := extended_language) (meta_context X) N (meta_type X)).
    { unfold X, meta_context, meta_type. simpl. now rewrite CONTEXT_EQ. }
    exists (assignment_update X N sigma'). split.
    + econs. apply assignment_update_typed; [exact T_X | exact TYPED'].
    + split.
      * intros X' LT. unfold assignment_update. destruct (meta_hasEqDec X' X) as [EQ | NE].
        { subst X'. unfold X in LT. simpl in LT. lia. }
        apply AGREE. lia.
      * simpl. econs.
        { simpl. split; [lia | ]. apply assignment_update_same. }
        eapply Forall2_impl; [ | exact IMAGES]. intros [i A'] N' [BOUND IMAGE]. simpl in *.
        split; [lia | ]. unfold assignment_update. destruct (meta_hasEqDec (n + i, (Psi, A')) X) as [EQ | NE]; [ | exact IMAGE].
        unfold X in EQ. injection EQ as EQ _. lia.
Qed.

Lemma occurrence_assignment (Gamma : context) (Psi : meta_context_data) (A : typ L) (n : nat) (sigma : assignment)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (TYPED : assignment_typed sigma)
  : Gamma ⊢ instantiate sigma (occurrence (n, (Psi, A)) Gamma) = sigma (n, (Psi, A)) ⦂ A.
Proof.
  obtain EQ with CONTEXT by check_meta_context_sound.
  obtain [TYPING] with CONTEXT by _occurrence_typing.
  eapply equality_transitive; [now apply instantiate_closed_equality | ].
  unfold occurrence. rewrite _instantiate_closed_apps, map_map. simpl.
  change (Gamma ⊢ apps (@lams extended_language (proj1_sig Psi) (sigma (n, (Psi, A)))) (map Var_trm (map fst Gamma)) = sigma (n, (Psi, A)) ⦂ A).
  rewrite EQ. apply lams_beta_variables.
  - pose proof (TYPED (n, (Psi, A))) as IMAGE. change (Typing (L := extended_language) (proj1_sig Psi) (sigma (n, (Psi, A))) A) in IMAGE. now rewrite EQ in IMAGE.
  - intros x B IN. apply LookupProp_to_Lookup. rewrite LookupProp_nodup; [exact IN | ].
    rewrite <- EQ. exact (@meta_context_data_nodup L Psi).
Qed.

Lemma _fresh_outputs_complete (Gamma : context) (Psi : meta_context_data) (As : list (typ L)) (Ns : list term) (sigma : assignment) (n : nat)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (TYPED : assignment_typed sigma)
  (TYPINGS : Forall2 (fun A => fun N => inhabited (Typing Gamma N A)) As Ns)
  : exists sigma', inhabited (assignment_typed sigma') /\ agrees_below n sigma sigma' /\ Forall2 (fun U => fun N => convertible Gamma (instantiate sigma' U) N) (fst (fresh_outputs Psi Gamma n As)) Ns.
Proof.
  pose proof (_indexed_assignment_extension Gamma Psi As Ns sigma n CONTEXT TYPED TYPINGS 0) as (sigma' & [TYPED'] & AGREE & IMAGES).
  exists sigma'. split; [now econs | ]. split; [now rewrite Nat.add_0_r in AGREE | ].
  unfold fresh_outputs. simpl fst. clear TYPINGS.
  induction IMAGES as [ | [i A] N ps Ns [BOUND IMAGE] IMAGES IH]; simpl; [econs | ].
  econs; [ | exact IH].
  pose proof (occurrence_assignment Gamma Psi A (n + i) sigma' CONTEXT TYPED') as EQUAL.
  simpl in IMAGE. rewrite IMAGE in EQUAL. obtain ([T_U] & [T_N]) with EQUAL by equality_typing.
  econs; eassumption.
Qed.

Lemma _head_image_copy_alpha (Gamma : context) (Delta : assumptions (L := extended_language)) (h : term) (N : term) (N' : term)
  (HEAD : head_image h Delta = Some N)
  (COPY : copy Gamma Delta h N')
  : alpha_equiv N N'.
Proof.
  destruct h as [x | h h' | x A h | [c | X]]; simpl in HEAD; try discriminate.
  - inv COPY. rewrite HEAD in HYP. injection HYP as <-. exact ALPHA.
  - inv HEAD. inv COPY. reflexivity.
Qed.

Lemma _argument_copy_typings (Gamma : context) (Delta : assumptions (L := extended_language)) (us : list term) (Ns : list term) (As : list (typ L))
  (ASSUMPTIONS : assumptions_typed Gamma Delta)
  (COPIES : Forall2 (copy Gamma Delta) us Ns)
  (TYPINGS : Forall2 (fun u => fun A => inhabited (Typing Gamma u A)) us As)
  : Forall2 (fun A => fun N => inhabited (Typing Gamma N A)) As Ns.
Proof.
  revert As TYPINGS. induction COPIES; intros As TYPINGS; inv TYPINGS; [econs | ].
  econs; [ | now apply IHCOPIES]. destruct H2 as [T]. eapply copy_typing; eassumption.
Qed.

Lemma _argument_solutions_intro (Gamma : context) (Delta : assumptions (L := extended_language)) (us : list term) (Us : list term) (Ns : list term) (sigma : assignment)
  (COPIES : Forall2 (copy Gamma Delta) us Ns)
  (EQUALS : Forall2 (fun U => fun N => convertible Gamma (instantiate sigma U) N) Us Ns)
  : Forall (fun t => task_solution t sigma) (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us)).
Proof.
  revert Us EQUALS. induction COPIES; intros Us EQUALS; inv EQUALS; simpl; [econs | ].
  econs; [ | now apply IHCOPIES]. destruct H3 as [A T_U T_N EQUAL].
  eapply solution_intro with (N := y) (A := A); eassumption.
Qed.

Lemma _solution_agree (g : goal) (sigma : assignment) (sigma' : assignment) (n : nat)
  (AGREE : agrees_below n sigma sigma')
  (BOUND : forall X, In X (metas g.(goal_output)) -> fst X < n)
  (SOLUTION : solution g sigma)
  : solution g sigma'.
Proof.
  destruct SOLUTION as [N A EQUAL COPY]. eapply solution_intro with (N := N) (A := A); [ | exact COPY].
  rewrite <- instantiate_ext with (sigma := sigma); [exact EQUAL | ].
  intros X IN. apply AGREE. now apply BOUND.
Qed.

Lemma _solves_agree (Es : problem) (sigma : assignment) (sigma' : assignment) (n : nat)
  (AGREE : agrees_below n sigma sigma')
  (BOUND : forall X, In X (problem_metas Es) -> fst X < n)
  (SOLVES : solves sigma Es)
  : solves sigma' Es.
Proof.
  intros E IN. obtain EQUAL with IN by SOLVES.
  rewrite <- _instantiate_closed_ext with (sigma := sigma) (M := E.(equation_lhs)).
  - rewrite <- _instantiate_closed_ext with (sigma := sigma) (M := E.(equation_rhs)); [exact EQUAL | ].
    intros X IN'. apply AGREE. apply BOUND. unfold problem_metas. rewrite in_flat_map.
    exists E. split; [exact IN | ]. apply in_or_app. now right.
  - intros X IN'. apply AGREE. apply BOUND. unfold problem_metas. rewrite in_flat_map.
    exists E. split; [exact IN | ]. apply in_or_app. now left.
Qed.

Lemma _task_solution_agree (t : task) (sigma : assignment) (sigma' : assignment) (n : nat)
  (AGREE : agrees_below n sigma sigma')
  (BOUND : forall X, In X (task_metas t) -> fst X < n)
  (SOLUTION : task_solution t sigma)
  : task_solution t sigma'.
Proof.
  destruct t as [g | E].
  - eapply _solution_agree; eassumption.
  - eapply _solves_agree; [exact AGREE | | exact SOLUTION].
    intros X IN. unfold problem_metas in IN. simpl in IN. rewrite app_nil_r in IN. now apply BOUND.
Qed.

Lemma _fresh_head_solutions (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (P : term) (Psi : meta_context_data) (h : term) (us : list term) (N : term) (As : list (typ L)) (Us : list term) (n : nat) (n' : nat) (E : equation (L := extended_language)) (sigma : assignment)
  (INVARIANT : goal_invariant (mk_goal Gamma Delta M P))
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (TYPED : assignment_typed sigma)
  (SPINE : spine M = (h, us))
  (HEAD : head_image h Delta = Some N)
  (TYPES : argument_types Gamma h (length us) = Some As)
  (OUTPUTS : fresh_outputs Psi Gamma n As = (Us, n'))
  (CHECK : checked_equation Gamma P (apps N Us) = Some E)
  (FRESH : forall X, In X (metas P) -> fst X < n)
  (SOLUTION : solution (mk_goal Gamma Delta M P) sigma)
  : exists sigma', inhabited (assignment_typed sigma') /\ agrees_below n sigma sigma' /\ Forall (fun t => task_solution t sigma') (map (fun p : term * term => copy_task (mk_goal Gamma Delta (fst p) (snd p))) (combine us Us) ++ [equation_task E]).
Proof.
  destruct INVARIANT as [C DISTINCT GROUND NORMAL SCOPED ASSUMPTIONS IMAGES OUTPUT].
  obtain [T_INPUT] with NORMAL by typNf_Typing.
  destruct SOLUTION as [M' A EQUAL COPY]. simpl in EQUAL, COPY, T_INPUT.
  pose proof (spine_reconstruct M) as RECONSTRUCT. rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
  rewrite <- RECONSTRUCT in COPY. obtain (N' & Ns & EQ & HEAD_COPY & COPIES) with COPY by copy_apps_inv. subst M'.
  obtain ARGUMENTS with T_INPUT SPINE TYPES by _head_argument_typings.
  obtain TYPINGS with ASSUMPTIONS COPIES ARGUMENTS by _argument_copy_typings.
  pose proof (_fresh_outputs_complete Gamma Psi As Ns sigma n CONTEXT TYPED TYPINGS) as (sigma' & [TYPED'] & AGREE & EQUALS).
  rewrite OUTPUTS in EQUALS. simpl in EQUALS.
  exists sigma'. split; [now econs | ]. split; [exact AGREE | ].
  rewrite Forall_app. split.
  - eapply _argument_solutions_intro; [exact COPIES | exact EQUALS].
  - econs; [ | econs]. change (solves sigma' [E]). rewrite solves_cons by exact TYPED'.
    split; [ | intros E' IN; contradiction].
    obtain [CONTEXT' LHS RHS] with CHECK by checked_equation_fields.
    pose proof E.(equation_lhs_typing) as T_P. rewrite CONTEXT', LHS in T_P.
    pose proof E.(equation_rhs_typing) as T_RHS. rewrite CONTEXT', RHS in T_RHS.
    pose proof (instantiate_typing sigma Gamma P E.(equation_type) TYPED T_P) as T_IP.
    obtain ([T_IP'] & _) with EQUAL by equality_typing.
    obtain EQ with T_IP T_IP' by Typing_unique. subst A.
    assert (P_EQ : instantiate sigma P = instantiate sigma' P).
    { apply instantiate_ext. intros X IN. apply AGREE. now apply FRESH. }
    rewrite P_EQ in EQUAL. rewrite CONTEXT', LHS, RHS.
    eapply equality_transitive; [exact EQUAL | ]. apply equality_symmetric.
    obtain (HEAD_COPY' & HEAD_GROUND) with HEAD IMAGES by _head_image_copy_ground.
    assert (APPLICATION : Gamma ⊢ instantiate sigma' (apps N Us) = apps N (map (instantiate sigma') Us) ⦂ E.(equation_type)).
    { rewrite <- instantiate_ground with (sigma := sigma') (M := N) at 2 by exact HEAD_GROUND.
      eapply instantiate_apps; [exact TYPED' | exact T_RHS].
    }
    eapply equality_transitive; [exact APPLICATION | ].
    obtain (_ & [T_ARGS]) with APPLICATION by equality_typing.
    obtain [B T_HEAD ARGS] with T_ARGS by typing_apps.
    eapply spine_typing_convertible_congr; [exact ARGS | | ].
    + clear - EQUALS. induction EQUALS; simpl; econs; eassumption.
    + apply alpha_equiv_equality; [exact T_HEAD | ]. eapply _head_image_copy_alpha; eassumption.
Qed.

Lemma _expand_solutions (g : goal) (s : session) (ts : list task) (s' : session) (sigma : assignment)
  (INVARIANT : goal_invariant g)
  (TYPED : assignment_typed sigma)
  (EXPAND : expand g s = Some (ts, s'))
  (FRESH : forall X, In X (metas g.(goal_output)) -> fst X < s.(HOPUSessionCore.fresh))
  (SOLUTION : solution g sigma)
  : exists sigma', inhabited (assignment_typed sigma') /\ agrees_below s.(HOPUSessionCore.fresh) sigma sigma' /\ Forall (fun t => task_solution t sigma') ts.
Proof.
  obtain EXPANSION with EXPAND by _expand_spec. destruct EXPANSION.
  - exists sigma. split; [now econs | ]. split; [apply agrees_below_refl | ].
    econs; [ | econs]. destruct INVARIANT as [C DISTINCT GROUND NORMAL SCOPED ASSUMPTIONS IMAGES OUTPUT].
    obtain [T_INPUT] with NORMAL by typNf_Typing.
    obtain (B & T_BODY & EQ) with T_INPUT by Typing_encode. red in EQ. subst C.
    destruct OUTPUT as [P' NORMAL' PATTERN EQUAL]. obtain ([T_OUTPUT] & _) with EQUAL by equality_typing.
    eapply _expanded_lam_complete; [apply Name.fresh_nm_variant1_notin | | exact SCOPED | exact TYPED | exact T_OUTPUT | exact SOLUTION].
    intros x' FREE. rewrite <- is_free_in_iff in FREE. eapply typing_free_names; [exact T_INPUT | exact FREE].
  - eapply _fresh_head_solutions; eassumption.
Qed.

Lemma _step_solutions (st : state) (st' : state) (sigma : assignment)
  (INVARIANT : state_invariant st)
  (SOLUTIONS : solutions st sigma)
  (STEP : step st = inl st')
  : exists sigma', agrees_below st.(current).(HOPUSessionCore.fresh) sigma sigma' /\ solutions st' sigma'.
Proof.
  destruct st as [ts s]. destruct ts as [ | [g | E] ts]; [discriminate | | ].
  - destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED].
    inv TASKS. rename H1 into INVARIANT_G. rename H2 into TASKS.
    inv FRESH. rename H1 into FRESH_G. rename H2 into FRESH_TS.
    destruct SOLUTIONS as [TYPED SOLVES GOALS]. inv GOALS.
    rename H1 into SOLUTION. rename H2 into SOLUTIONS_TS.
    unfold step in STEP. cbn [pending current] in STEP.
    destruct (expand g s) as [[ts' s'] | ] eqn: EXPAND; [ | discriminate]. injection STEP as <-.
    obtain (sigma' & [TYPED'] & AGREE & SOLUTIONS') with INVARIANT_G TYPED EXPAND FRESH_G SOLUTION by _expand_solutions.
    exists sigma'. split; [exact AGREE | ]. econs; [exact TYPED' | | ].
    + obtain (VALID' & LE & CONSTRAINTS) with VALID EXPAND by _expand_session.
      simpl. rewrite CONSTRAINTS. eapply _solves_agree; [exact AGREE | | exact SOLVES].
      destruct VALID as [TYPED_S DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND]. exact INPUT_BOUND.
    + simpl. rewrite Forall_app. split; [exact SOLUTIONS' | ].
      rewrite Forall_forall in FRESH_TS. rewrite Forall_forall in SOLUTIONS_TS. rewrite Forall_forall.
      intros t IN. eapply _task_solution_agree; [exact AGREE | now apply FRESH_TS | now apply SOLUTIONS_TS].
  - destruct SOLUTIONS as [TYPED SOLVES GOALS]. inv GOALS.
    unfold step in STEP. cbn [pending current] in STEP.
    destruct (HOPUSession.extend s [E]) as [s' | reason] eqn: EXTEND; [ | discriminate]. injection STEP as <-.
    exists sigma. split; [apply agrees_below_refl | ]. econs; [exact TYPED | | exact H2]. simpl.
    rewrite HOPUSession.extend_constraints with (s := s) (Es := [E]) by exact EXTEND.
    rewrite solves_app. split; assumption.
Qed.

(** A step loses no solutions: a solution extends on the new metavariables to a
    solution of the next state, and a state with a solution does not fail. *)
Lemma step_complete (st : state) (sigma : assignment)
  (INVARIANT : state_invariant st)
  (SOLUTIONS : solutions st sigma)
  : ~ (step st = inr None) /\ (forall st' : state, step st = inl st' -> exists sigma' : assignment, agrees_below st.(current).(HOPUSessionCore.fresh) sigma sigma' /\ solutions st' sigma').
Proof.
  split.
  - intros FAILURE. destruct st as [ts s]. destruct ts as [ | [g | E] ts]; [discriminate | | ].
    + destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED]. inv TASKS.
      destruct SOLUTIONS as [TYPED SOLVES GOALS]. inv GOALS.
      pose proof (_expand_exists g s sigma H1 TYPED H3) as (ts' & s' & EXPAND).
      unfold step in FAILURE. cbn [pending current] in FAILURE. rewrite EXPAND in FAILURE. discriminate FAILURE.
    + obtain SUPPORTED with INVARIANT by _front_supported.
      destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED].
      destruct SOLUTIONS as [TYPED SOLVES GOALS]. inv GOALS.
      unfold step in FAILURE. cbn [pending current] in FAILURE.
      destruct (HOPUSession.extend s [E]) as [s' | reason] eqn: EXTEND; [discriminate | ].
      eapply HOPUSession.extend_failure; [exact VALID | exact SUPPORTED | exact EXTEND | exact TYPED | ].
      rewrite solves_app. split; assumption.
  - intros st' STEP. eapply _step_solutions; eassumption.
Qed.

Lemma _evaluates_sound (st : state) (result : option session)
  (EVALUATES : SN.evaluates step st result)
  : forall s, state_invariant st -> result = Some s -> HOPUSessionCore.valid s /\ solutions st (HOPUSessionCore.assignment s).
Proof.
  induction EVALUATES as [st result STOP | st st' result NEXT REST IH]; intros s INVARIANT RESULT.
  - subst result. destruct st as [gs current]. destruct gs as [ | [g | E] gs].
    + simpl in STOP. injection STOP as <-.
      destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED].
      split; [exact VALID | ]. econs.
      * now apply HOPUSessionCore.assignment_typed.
      * destruct VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
        destruct GENERAL as [TYPED' SOUND GENERAL]. exact SOUND.
      * econs.
    + unfold step in STOP. simpl in STOP.
      destruct (expand g current) as [[gs' s'] | ]; discriminate STOP.
    + unfold step in STOP. simpl in STOP.
      destruct (HOPUSession.extend current [E]) as [s' | reason]; discriminate STOP.
  - assert (INVARIANT' : state_invariant st').
    { eapply step_invariant; [exact INVARIANT | exact NEXT]. }
    obtain [VALID SOLUTIONS] with INVARIANT' RESULT by IH.
    split; [exact VALID | ]. eapply step_sound; eassumption.
Qed.

Theorem run_sound (st : state) (s : session)
  (INVARIANT : state_invariant st)
  (RUN : run st = Some s)
  : HOPUSessionCore.valid s /\ solutions st (HOPUSessionCore.assignment s).
Proof.
  pose proof (SN.run_sound step st (SN.sn_intro_deferred 50 (fun _ : unit => transition_normal st))) as EVALUATES.
  eapply _evaluates_sound; [exact EVALUATES | exact INVARIANT | exact RUN].
Qed.

Lemma _evaluates_complete (st : state) (result : option session)
  (EVALUATES : SN.evaluates step st result)
  : forall sigma, state_invariant st -> solutions st sigma -> exists s : session, result = Some s /\ exists sigma' : assignment, agrees_below st.(current).(HOPUSessionCore.fresh) sigma sigma' /\ factors_through (problem_metas s.(HOPUSessionCore.constraints)) sigma' (HOPUSessionCore.assignment s).
Proof.
  induction EVALUATES as [st result STOP | st st' result NEXT REST IH]; intros sigma INVARIANT SOLUTIONS.
  - obtain [NO_FAILURE COMPLETE] with INVARIANT SOLUTIONS by step_complete.
    destruct st as [ts s]. destruct ts as [ | [g | E] ts].
    + simpl in STOP. injection STOP as <-. exists s. split; [reflexivity | ].
      exists sigma. split; [apply agrees_below_refl | ].
      destruct INVARIANT as [VALID IMAGES TASKS FRESH ORDERED].
      destruct VALID as [TYPED DOMAIN COVERS GENERAL INPUT_BOUND SUPPORT_BOUND].
      destruct GENERAL as [TYPED' SOUND GENERAL].
      destruct SOLUTIONS as [TYPED'' SOLVES GOALS]. apply GENERAL; assumption.
    + unfold step in STOP, NO_FAILURE. simpl in STOP, NO_FAILURE.
      destruct (expand g s) as [[ts' s'] | ]; [discriminate STOP | ].
      exfalso. apply NO_FAILURE. reflexivity.
    + unfold step in STOP, NO_FAILURE. simpl in STOP, NO_FAILURE.
      destruct (HOPUSession.extend s [E]) as [s' | reason]; [discriminate STOP | ].
      exfalso. apply NO_FAILURE. reflexivity.
  - obtain [NO_FAILURE COMPLETE] with INVARIANT SOLUTIONS by step_complete.
    obtain (sigma' & AGREE & SOLUTIONS') with NEXT by COMPLETE.
    assert (INVARIANT' : state_invariant st').
    { eapply step_invariant; [exact INVARIANT | exact NEXT]. }
    obtain (s & RESULT & sigma'' & AGREE' & FACTOR) with INVARIANT' SOLUTIONS' by IH.
    exists s. split; [exact RESULT | ]. exists sigma''. split; [ | exact FACTOR].
    intros X LT. rewrite AGREE by exact LT. apply AGREE'.
    obtain LE with NEXT by step_fresh. lia.
Qed.

(** Fresh auxiliary metavariables may extend the input solution. Agreement below
    the initial fresh boundary preserves every original metavariable. *)
Theorem run_complete (st : state) (sigma : assignment)
  (INVARIANT : state_invariant st)
  (SOLUTIONS : solutions st sigma)
  : exists s : session, run st = Some s /\ exists sigma' : assignment, agrees_below st.(current).(HOPUSessionCore.fresh) sigma sigma' /\ factors_through (problem_metas s.(HOPUSessionCore.constraints)) sigma' (HOPUSessionCore.assignment s).
Proof.
  pose proof (SN.run_sound step st (SN.sn_intro_deferred 50 (fun _ : unit => transition_normal st))) as EVALUATES.
  eapply _evaluates_complete; [exact EVALUATES | exact INVARIANT | exact SOLUTIONS].
Qed.

Corollary run_failure (st : state)
  (INVARIANT : state_invariant st)
  (RUN : run st = None)
  : forall sigma : assignment, ~ solutions st sigma.
Proof.
  intros sigma SOLUTIONS.
  pose proof (run_complete st sigma INVARIANT SOLUTIONS) as (s & RUN' & FACTORS).
  rewrite RUN in RUN'. discriminate RUN'.
Qed.

Import HOPUInvariants.

Lemma identity_assumptions_typed (Gamma : context)
  (DISTINCT : NoDup (map fst Gamma))
  : assumptions_typed Gamma (identity_assumptions (map fst Gamma)).
Proof.
  unfold assumptions_typed, identity_assumptions. rewrite Forall_forall.
  intros [x M] IN. rewrite in_map_iff in IN. destruct IN as (x' & EQ & IN). injection EQ as <- <-.
  rewrite in_map_iff in IN. destruct IN as ([x A] & EQ & IN). simpl in EQ. subst x'.
  assert (LOOKUP : Lookup x A Gamma).
  { apply LookupProp_to_Lookup. now rewrite LookupProp_nodup. }
  exists A. split; econs; [exact LOOKUP | now apply Var_typ].
Qed.

Lemma identity_assumptions_ground (xs : list name)
  : Forall (fun p : name * term => metas (snd p) = []) (identity_assumptions xs).
Proof.
  unfold identity_assumptions. rewrite Forall_map, Forall_forall. intros x IN. reflexivity.
Qed.

Lemma occurrence_pattern (Gamma : context) (Psi : meta_context_data) (A : typ L) (n : nat)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  : normal_pattern_result (L := extended_language) is_flexible_symbol Gamma (context_names Gamma) (occurrence (n, (Psi, A)) Gamma) A.
Proof.
  obtain [TYPING] with CONTEXT by _occurrence_typing.
  obtain EQ with CONTEXT by check_meta_context_sound.
  assert (DISTINCT : NoDup (map fst Gamma)).
  { rewrite <- EQ. exact (@meta_context_data_nodup L Psi). }
  apply typed_pattern_normal; [exact TYPING | ].
  apply flexible_apps_variables_pattern with (A := A); assumption.
Qed.

Lemma initial_valid (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (P : term)
  : HOPUSessionCore.valid (initial Gamma Delta M P).(current).
Proof.
  apply HOPUSessionFresh.rebase_valid; [apply HOPUSessionCore.empty_valid | simpl; lia].
Qed.

Lemma initial_assignment_pattern (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (P : term)
  : assignment_pattern (HOPUSessionCore.assignment (initial Gamma Delta M P).(current)).
Proof.
  unfold initial. simpl current. apply HOPUSessionPatterns.rebase_pattern.
  change (assignment_pattern identity_assignment). apply identity_assignment_pattern.
Qed.

Lemma initial_invariant (Gamma : context) (Delta : assumptions (L := extended_language)) (M : term) (P : term)
  (GOAL : goal_invariant (mk_goal Gamma Delta M P))
  : state_invariant (initial Gamma Delta M P).
Proof.
  econs.
  - apply initial_valid.
  - apply initial_assignment_pattern.
  - econs; [exact GOAL | econs].
  - econs; [ | econs]. intros X IN.
    assert (BOUND : fst X <= maxs (map fst (metas M ++ metas P))).
    { apply in_maxs_ge. apply in_map. apply in_or_app. now right. }
    simpl. lia.
  - intros prefix E suffix EQ sigma TYPED SOLVES GOALS.
    destruct prefix as [ | t prefix]; [discriminate EQ | ].
    pose proof (f_equal (@length task) EQ) as LENGTH. simpl in LENGTH.
    rewrite length_app in LENGTH. simpl in LENGTH. lia.
Qed.

Lemma initial_copy_invariant (Gamma : context) (Psi : meta_context_data) (M : term) (A : typ L) (TYPING : Typing Gamma M A) (n : nat)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (GROUND : metas M = [])
  : state_invariant (initial Gamma (identity_assumptions (map fst Gamma)) (semantic_normalise Gamma M A TYPING) (occurrence (n, (Psi, A)) Gamma)).
Proof.
  obtain EQ with CONTEXT by check_meta_context_sound.
  assert (DISTINCT : NoDup (map fst Gamma)).
  { rewrite <- EQ. exact (@meta_context_data_nodup L Psi). }
  apply initial_invariant. eapply goal_invariant_intro with (A := A).
  - exact DISTINCT.
  - now apply semantic_normalise_ground.
  - apply semantic_normalise_normal.
  - apply _identity_assumptions_scoped.
  - now apply identity_assumptions_typed.
  - apply identity_assumptions_ground.
  - now apply occurrence_pattern.
Qed.

Lemma initial_subst_invariant (Gamma : context) (Psi : meta_context_data) (x : name) (A : typ L) (B : typ L) (M : term) (N : term) (TYPING : Typing (L := extended_language) ((x, A) :: Gamma) M B) (TYPING' : Typing Gamma N A) (n : nat)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (FRESH : ~ In x (map fst Gamma))
  (GROUND : metas M = [])
  (GROUND' : metas N = [])
  : state_invariant (initial ((x, A) :: Gamma) ((x, N) :: identity_assumptions (map fst Gamma)) (semantic_normalise (L := extended_language) ((x, A) :: Gamma) M B TYPING) (occurrence (n, (Psi, B)) Gamma)).
Proof.
  obtain EQ with CONTEXT by check_meta_context_sound.
  assert (DISTINCT : NoDup (map fst Gamma)).
  { rewrite <- EQ. exact (@meta_context_data_nodup L Psi). }
  assert (DISTINCT' : NoDup (map fst ((x, A) :: Gamma))) by now econs.
  assert (ASSUMPTIONS : assumptions_typed (L := extended_language) ((x, A) :: Gamma) ((x, N) :: identity_assumptions (map fst Gamma))).
  { econs.
    - exists A. split; econs.
      + exact (@Lookup_Z extended_language x A Gamma x A eq_refl eq_refl).
      + eapply @Typing_shadowing with (L := extended_language); [exact TYPING' | ].
        rewrite <- not_true_iff_false. intros FREE. apply FRESH. now apply typing_free_names with (M := N) (A := A).
    - pose proof (identity_assumptions_typed ((x, A) :: Gamma) DISTINCT') as ID.
      exact (Forall_inv_tail ID).
  }
  assert (TYPING_P : Typing (L := extended_language) ((x, A) :: Gamma) (occurrence (n, (Psi, B)) Gamma) B).
  { apply Typing_retraction. obtain [TYPING_P] with CONTEXT by _occurrence_typing. econs.
    eapply @Typing_shadowing with (L := extended_language); [exact TYPING_P | ].
    rewrite <- not_true_iff_false. intros FREE. apply FRESH.
    now apply typing_free_names with (M := occurrence (n, (Psi, B)) Gamma) (A := B).
  }
  apply initial_invariant. eapply goal_invariant_intro with (A := B).
  - exact DISTINCT'.
  - now apply semantic_normalise_ground.
  - apply semantic_normalise_normal.
  - now apply _copy_assumptions_typed_scoped.
  - exact ASSUMPTIONS.
  - econs; [exact GROUND' | apply identity_assumptions_ground].
  - apply typed_pattern_normal; [exact TYPING_P | ].
    apply flexible_apps_variables_pattern with (A := B); assumption.
Qed.

(** The copy of a ground term is the term itself, computed by the kernel. *)
Theorem copy_by_computation (Gamma : context) (Psi : meta_context_data) (M : term) (A : typ L) (TYPING : Typing Gamma M A) (n : nat)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (GROUND : metas M = [])
  : exists s : session, copy_run Gamma (identity_assumptions (map fst Gamma)) M A TYPING (occurrence (n, (Psi, A)) Gamma) = Some s /\ Gamma ⊢ HOPUSessionCore.assignment s (n, (Psi, A)) = M ⦂ A.
Proof.
  set (M' := semantic_normalise Gamma M A TYPING).
  set (st := initial Gamma (identity_assumptions (map fst Gamma)) M' (occurrence (n, (Psi, A)) Gamma)).
  assert (INVARIANT : state_invariant st) by now apply initial_copy_invariant.
  obtain EQ with CONTEXT by check_meta_context_sound.
  assert (TYPING' : Typing Gamma M' A) by apply semantic_normalise_typing.
  assert (SCOPED : scoped Gamma M').
  { intros x FREE. rewrite <- is_free_in_iff in FREE. now apply typing_free_names with (M := M') (A := A). }
  set (sigma := single_assignment (n, (Psi, A)) M').
  assert (TYPED : assignment_typed sigma).
  { apply single_assignment_typed. change (Typing (L := extended_language) (proj1_sig Psi) M' A). now rewrite EQ. }
  assert (SOLUTIONS : solutions st sigma).
  { econs.
    - exact TYPED.
    - intros E IN. contradiction.
    - econs; [ | econs]. eapply solution_intro with (N := M') (A := A).
      + change (Gamma ⊢ instantiate sigma (occurrence (n, (Psi, A)) Gamma) = M' ⦂ A).
        pose proof (occurrence_assignment Gamma Psi A n sigma CONTEXT TYPED) as EQUAL.
        unfold sigma, single_assignment in EQUAL. rewrite assignment_update_same in EQUAL. exact EQUAL.
      + rewrite copy_identity; [reflexivity | exact SCOPED].
  }
  obtain (s & RUN & REST) with INVARIANT SOLUTIONS by run_complete.
  obtain [VALID SOLUTIONS'] with INVARIANT RUN by run_sound.
  exists s. split; [exact RUN | ].
  destruct SOLUTIONS' as [TYPED' SOLVES GOALS]. obtain GOAL with GOALS by Forall_inv. destruct GOAL as [M'' B EQUAL COPY].
  change (Gamma ⊢ instantiate (HOPUSessionCore.assignment s) (occurrence (n, (Psi, A)) Gamma) = M'' ⦂ B) in EQUAL.
  change (copy Gamma (identity_assumptions (map fst Gamma)) M' M'') in COPY.
  pose proof (_occurrence_typing Gamma Psi n A CONTEXT) as [TYPING_P].
  obtain ([TYPING_I] & _) with EQUAL by equality_typing.
  assert (EQ_TYPE : B = A).
  { eapply @Typing_unique with (L := extended_language); [exact TYPING_I | ]. now apply instantiate_typing. }
  subst B.
  eapply equality_transitive.
  - apply equality_symmetric. now apply occurrence_assignment.
  - eapply equality_transitive; [exact EQUAL | ].
    eapply equality_transitive with (M' := M').
    + apply equality_symmetric. apply alpha_equiv_equality; [exact TYPING' | ]. rewrite copy_identity in COPY by exact SCOPED. exact COPY.
    + apply equality_symmetric. apply semantic_normalise_sound.
Qed.

Lemma _substitution_beta (Gamma : context) (x : name) (A : typ L) (B : typ L) (M : term) (N : term)
  (TYPING : Typing (L := extended_language) ((x, A) :: Gamma) M B)
  (TYPING' : Typing Gamma N A)
  : Gamma ⊢ App_trm (@Lam_trm extended_language x A M) N = subst1 x N M ⦂ B.
Proof.
  assert (BETA : Gamma ⊢ App_trm (@Lam_trm extended_language x A M) N = subst_trm (one_subst x N) M ⦂ B) by now apply equality_beta.
  obtain (_ & [TYPING'']) with BETA by equality_typing.
  eapply equality_transitive; [exact BETA | ]. apply alpha_equiv_equality; [exact TYPING'' | ].
  symmetry. apply subst1_nice.
Qed.

(** The textbook's [subst R N P :- pi x\ copy x N => copy (R x) P], computed by the
    kernel: the query metavariable lives outside the scope of [x]. *)
Theorem subst_by_computation (Gamma : context) (Psi : meta_context_data) (x : name) (A : typ L) (B : typ L) (M : term) (N : term) (TYPING : Typing (L := extended_language) ((x, A) :: Gamma) M B) (TYPING' : Typing Gamma N A) (n : nat)
  (CONTEXT : check_meta_context Gamma = Some Psi)
  (FRESH : ~ In x (map fst Gamma))
  (GROUND : metas M = [])
  (GROUND' : metas N = [])
  : exists s : session, copy_run ((x, A) :: Gamma) ((x, N) :: identity_assumptions (map fst Gamma)) M B TYPING (occurrence (n, (Psi, B)) Gamma) = Some s /\ Gamma ⊢ HOPUSessionCore.assignment s (n, (Psi, B)) = subst1 x N M ⦂ B.
Proof.
  set (M' := semantic_normalise (L := extended_language) ((x, A) :: Gamma) M B TYPING).
  set (N' := subst1 x N M').
  set (Delta := (x, N) :: identity_assumptions (map fst Gamma)).
  set (P := occurrence (n, (Psi, B)) Gamma).
  set (st := initial ((x, A) :: Gamma) Delta M' P).
  assert (INVARIANT : state_invariant st) by now apply initial_subst_invariant.
  obtain EQ with CONTEXT by check_meta_context_sound.
  assert (TYPING_M : Typing (L := extended_language) ((x, A) :: Gamma) M' B) by apply semantic_normalise_typing.
  pose proof (_substitution_beta Gamma x A B M' N TYPING_M TYPING') as BETA.
  obtain (_ & [TYPING_N]) with BETA by equality_typing. fold N' in TYPING_N, BETA.
  assert (LE : @le_ctx extended_language Gamma ((x, A) :: Gamma)) by now apply @le_ctx_fresh_cons with (L := extended_language).
  assert (SCOPED : scoped Gamma N).
  { intros z FREE. rewrite <- is_free_in_iff in FREE. now apply typing_free_names with (M := N) (A := A). }
  assert (SCOPED' : scoped (L := extended_language) ((x, A) :: Gamma) M').
  { intros z FREE. rewrite <- is_free_in_iff in FREE. now apply typing_free_names with (M := M') (A := B). }
  set (sigma := single_assignment (n, (Psi, B)) N').
  assert (TYPED : assignment_typed sigma).
  { apply single_assignment_typed. change (Typing (L := extended_language) (proj1_sig Psi) N' B). now rewrite EQ. }
  assert (SOLUTIONS : solutions st sigma).
  { econs.
    - exact TYPED.
    - intros E IN. contradiction.
    - econs; [ | econs]. eapply solution_intro with (N := N') (A := B).
      + change (@equality extended_language ((x, A) :: Gamma) (instantiate sigma P) N' B).
        eapply equality_weakening; [ | exact LE].
        pose proof (occurrence_assignment Gamma Psi B n sigma CONTEXT TYPED) as EQUAL.
        unfold sigma, single_assignment in EQUAL. rewrite assignment_update_same in EQUAL. exact EQUAL.
      + apply @copy_subst1 with (L := extended_language); [exact FRESH | exact SCOPED | exact SCOPED' | reflexivity].
  }
  obtain (s & RUN & REST) with INVARIANT SOLUTIONS by run_complete.
  obtain [VALID SOLUTIONS'] with INVARIANT RUN by run_sound.
  exists s. split; [exact RUN | ].
  destruct SOLUTIONS' as [TYPED' SOLVES GOALS]. obtain GOAL with GOALS by Forall_inv. destruct GOAL as [M'' B' EQUAL COPY].
  change (@equality extended_language ((x, A) :: Gamma) (instantiate (HOPUSessionCore.assignment s) P) M'' B') in EQUAL.
  change (copy (L := extended_language) ((x, A) :: Gamma) Delta M' M'') in COPY.
  pose proof (_occurrence_typing Gamma Psi n B CONTEXT) as [TYPING_P]. fold P in TYPING_P.
  assert (TYPING_P' : Typing (L := extended_language) ((x, A) :: Gamma) P B).
  { eapply Typing_weakening; [exact TYPING_P | exact LE]. }
  obtain ([TYPING_I] & [TYPING_COPY]) with EQUAL by equality_typing.
  assert (EQ_TYPE : B' = B).
  { eapply @Typing_unique with (L := extended_language); [exact TYPING_I | ]. now apply instantiate_typing. }
  subst B'.
  assert (ALPHA : alpha_equiv M'' N').
  { unfold Delta in COPY. rewrite @copy_subst1 with (L := extended_language) in COPY by assumption. exact COPY. }
  assert (EQUAL' : @equality extended_language ((x, A) :: Gamma) (HOPUSessionCore.assignment s (n, (Psi, B))) N' B).
  { eapply equality_transitive.
    - apply equality_symmetric. eapply equality_weakening; [ | exact LE]. now apply occurrence_assignment.
    - eapply equality_transitive; [exact EQUAL | ]. apply alpha_equiv_equality; assumption.
  }
  assert (TYPING_IMAGE : Typing Gamma (HOPUSessionCore.assignment s (n, (Psi, B))) B).
  { pose proof (TYPED' (n, (Psi, B))) as IMAGE. change (Typing (L := extended_language) (proj1_sig Psi) (HOPUSessionCore.assignment s (n, (Psi, B))) B) in IMAGE. now rewrite EQ in IMAGE. }
  assert (EQUAL'' : Gamma ⊢ HOPUSessionCore.assignment s (n, (Psi, B)) = N' ⦂ B).
  { eapply equality_context_invariance; [exact EQUAL' | ]. intros z C FREE LOOKUP.
    assert (NE : ~ z = x).
    { intros EQ'. subst z. apply FRESH. destruct FREE as [FREE | FREE].
      - now apply typing_free_names with (M := HOPUSessionCore.assignment s (n, (Psi, B))) (A := B).
      - now apply typing_free_names with (M := N') (A := B).
    }
    pattern LOOKUP. revert LOOKUP. apply @Lookup_cons with (L := extended_language).
    - intros EQ' EQ''. contradiction.
    - intros NE' LOOKUP. exact LOOKUP.
  }
  eapply equality_transitive; [exact EQUAL'' | ].
  assert (BETA' : Gamma ⊢ N' = App_trm (@Lam_trm extended_language x A M') N ⦂ B) by now apply equality_symmetric.
  eapply equality_transitive; [exact BETA' | ].
  eapply equality_transitive with (M' := App_trm (@Lam_trm extended_language x A M) N).
  - apply @equality_App with (L := extended_language) (A := A).
    + apply equality_Lam_same. apply equality_symmetric. apply semantic_normalise_sound.
    + now apply equality_refl.
  - now apply _substitution_beta.
Qed.

End SOLVER.

End CopySolver.
