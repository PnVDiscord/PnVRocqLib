Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.

Import FactsAboutCFG.

(** Checkpoints use the ALPS transition function and its existing
    initial strong-normalisation certificate. *)
Module PGSCheckpoint.

Section DATA.

Context {N : Type} {T : Type}.

#[projections(primitive)]
Record checkpoint : Type :=
  mk_checkpoint
  { checkpoint_state : nat
  ; checkpoint_stack : list (nat * raw_parse_tree N T)
  } as cp.

Definition save (state : PGS.RunState N T) : checkpoint :=
  mk_checkpoint state.(PGS.runner_state) state.(PGS.runner_stack).

Definition resume (cp : checkpoint) : list T -> PGS.RunState N T :=
  PGS.mk_run_state cp.(checkpoint_state) cp.(checkpoint_stack).

Definition replace_input (state : PGS.RunState N T) : list T -> PGS.RunState N T :=
  resume (save state).

Definition lookahead_input (t : T_aug T) : list T :=
  match t with
  | EOF => []
  | of_T t' => [t']
  end.

Definition trial (cp : checkpoint) (t : T_aug T) : PGS.RunState N T :=
  resume cp (lookahead_input t).

Corollary resume_save (state : PGS.RunState N T)
  : resume (save state) state.(PGS.runner_input) = state.
Proof.
  destruct state. reflexivity.
Qed.

Definition shifted (state : PGS.RunState N T) (state' : PGS.RunState N T) : bool :=
  Nat.ltb (length state'.(PGS.runner_input)) (length state.(PGS.runner_input)).

#[projections(primitive)]
Record located_state : Type :=
  mk_located_state
  { current : PGS.RunState N T
  ; last_shift : checkpoint
  ; consumed : nat
  } as state.

#[projections(primitive)]
Record failure_info : Type :=
  mk_failure_info
  { failure_error : PGS.ParseError N T
  ; failure_configuration : PGS.RunState N T
  ; failure_checkpoint : checkpoint
  ; token_index : nat
  } as info.

Definition erase_result (result : failure_info + raw_parse_tree N T) : PGS.ParseError N T + raw_parse_tree N T :=
  match result with
  | inl info => inl info.(failure_error)
  | inr tau => inr tau
  end.

End DATA.

#[global] Arguments checkpoint : clear implicits.
#[global] Arguments failure_info : clear implicits.
#[global] Arguments located_state : clear implicits.

Section TABLE.

Context {N : Type} {T : Type}.
Context (P : PGS.Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

(** A shift pushes a leaf and a reduction pushes a node. Inspect the
    result of the action without a second table lookup or a traversal
    of either remaining input. [shifted] is used only in proofs. *)
Definition shift_action (state' : PGS.RunState N T) : bool :=
  match state'.(PGS.runner_stack) with
  | (_, PtLeaf _) :: _ => true
  | _ => false
  end.

Lemma shift_action_spec (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEP : PGS.run_step P state = inl state')
  : shift_action state' = shifted state state'.
Proof.
  rewrite PGS.parsing_step_spec in STEP. destruct STEP; unfold shifted; simpl.
  - symmetry. rewrite Nat.ltb_lt. lia.
  - now rewrite Nat.ltb_irrefl.
Qed.

Lemma step_input_shape (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEP : PGS.run_step P state = inl state')
  : state'.(PGS.runner_input) = state.(PGS.runner_input) \/ exists t : T, state.(PGS.runner_input) = t :: state'.(PGS.runner_input).
Proof.
  rewrite PGS.parsing_step_spec in STEP. destruct STEP; simpl.
  - right. now exists t.
  - now left.
Qed.

Corollary same_input_not_shifted (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (SAME : state'.(PGS.runner_input) = state.(PGS.runner_input))
  : shifted state state' = false.
Proof.
  unfold shifted. rewrite SAME. apply Nat.ltb_irrefl.
Qed.

Lemma not_shifted_same_input (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEP : PGS.run_step P state = inl state')
  (SAME : shifted state state' = false)
  : state'.(PGS.runner_input) = state.(PGS.runner_input).
Proof.
  obtain [EQ | (t & EQ)] with STEP by step_input_shape; [exact EQ | ].
  unfold shifted in SAME. rewrite EQ in SAME. simpl in SAME.
  rewrite Nat.ltb_ge in SAME. lia.
Qed.

Definition probe_step (state : PGS.RunState N T) : PGS.RunState N T + bool :=
  match PGS.run_step P state with
  | inl state' => if shift_action state' then inr true else inl state'
  | inr (inl _) => inr false
  | inr (inr _) => inr true
  end.

Lemma probe_step_refines (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEP : probe_step state = inl state')
  : PGS.run_step P state = inl state'.
Proof.
  unfold probe_step in STEP.
  destruct (PGS.run_step P state) as [state'' | [error | tau]] eqn: NEXT; try discriminate.
  destruct (shift_action state''); [discriminate | ].
  now injection STEP as <-.
Qed.

Definition probe_normal (state : PGS.RunState N T)
  (NORMAL : SN.sn (SN.step_relation (PGS.run_step P)) state)
  : SN.sn (SN.step_relation probe_step) state.
Proof.
  eapply SN.subrelation_sn; [ | exact NORMAL].
  intros state' state'' STEP. now eapply probe_step_refines.
Defined.

(** Expose proof constructors before consulting the certificate, as in ALPS.
    The final thunk retains the complete SN proof: 50 is a proof-expansion
    depth, never a limit on the number of parser or probe transitions. *)
Definition probe (state : PGS.RunState N T) (NORMAL : SN.sn (SN.step_relation (PGS.run_step P)) state) : bool :=
  SN.run probe_step state (SN.sn_intro_deferred 50 (fun _ : unit => probe_normal state NORMAL)).

Inductive expected_from : PGS.RunState N T -> Prop :=
  | expected_shift (state : PGS.RunState N T) (state' : PGS.RunState N T)
    (STEP : PGS.run_step P state = inl state')
    (SHIFTED : shifted state state' = true)
    : expected_from state
  | expected_accept (state : PGS.RunState N T) (tau : raw_parse_tree N T)
    (ACCEPT : PGS.run_step P state = inr (inr tau))
    : expected_from state
  | expected_reduce (state : PGS.RunState N T) (state' : PGS.RunState N T)
    (STEP : PGS.run_step P state = inl state')
    (SAME : state'.(PGS.runner_input) = state.(PGS.runner_input))
    (REST : expected_from state')
    : expected_from state.

Lemma expected_from_evaluates (state : PGS.RunState N T)
  (EXPECTED : expected_from state)
  : SN.evaluates probe_step state true.
Proof.
  induction EXPECTED as [state state' STEP SHIFTED | state tau ACCEPT | state state' STEP SAME REST IH].
  - apply SN.evaluates_stop. unfold probe_step. now rewrite STEP, shift_action_spec with (STEP := STEP), SHIFTED.
  - apply SN.evaluates_stop. unfold probe_step. now rewrite ACCEPT.
  - eapply SN.evaluates_next; [ | exact IH]. unfold probe_step.
    now rewrite STEP, shift_action_spec with (STEP := STEP), same_input_not_shifted with (SAME := SAME).
Qed.

Lemma evaluates_expected_from (state : PGS.RunState N T)
  (EVALUATES : SN.evaluates probe_step state true)
  : expected_from state.
Proof.
  remember true as result eqn: RESULT in EVALUATES.
  induction EVALUATES as [state result STOP | state state' result STEP REST IH]; subst result.
  - unfold probe_step in STOP.
    destruct (PGS.run_step P state) as [state' | [error | tau]] eqn: NEXT; try discriminate.
    + rewrite shift_action_spec with (STEP := NEXT) in STOP. destruct (shifted state state') eqn: SHIFTED; [ | discriminate].
      eapply expected_shift; [exact NEXT | exact SHIFTED].
    + eapply expected_accept. exact NEXT.
  - unfold probe_step in STEP.
    destruct (PGS.run_step P state) as [state'' | [error | tau]] eqn: NEXT; try discriminate.
    rewrite shift_action_spec with (STEP := NEXT) in STEP. destruct (shifted state state'') eqn: SHIFTED; [discriminate | ].
    injection STEP as <-. eapply expected_reduce; [exact NEXT | | ].
    + eapply not_shifted_same_input; [exact NEXT | exact SHIFTED].
    + now apply IH.
Qed.

Theorem probe_exact (state : PGS.RunState N T) (NORMAL : SN.sn (SN.step_relation (PGS.run_step P)) state)
  : probe state NORMAL = true <-> expected_from state.
Proof.
  unfold probe. rewrite SN.run_spec. split.
  - apply evaluates_expected_from.
  - apply expected_from_evaluates.
Qed.

Variant reduction (state : PGS.RunState N T) (state' : PGS.RunState N T) : Prop :=
  | reduction_intro
    (STEP : PGS.run_step P state = inl state')
    (SAME : state'.(PGS.runner_input) = state.(PGS.runner_input)).

Corollary reduction_input (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEP : reduction state state')
  : state'.(PGS.runner_input) = state.(PGS.runner_input).
Proof.
  destruct STEP. assumption.
Qed.

Lemma reductions_input (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEPS : rtc reduction state state')
  : state'.(PGS.runner_input) = state.(PGS.runner_input).
Proof.
  induction STEPS as [ | state' state'' STEPS IH STEP]; [reflexivity | ].
  now rewrite reduction_input with (STEP := STEP).
Qed.

Lemma reduction_transport (state : PGS.RunState N T) (state' : PGS.RunState N T) (x : list T)
  (STEP : reduction state state')
  (LOOK : PGS.input_lookahead state.(PGS.runner_input) = PGS.input_lookahead x)
  : reduction (replace_input state x) (replace_input state' x).
Proof.
  destruct STEP as [STEP SAME]. rewrite PGS.parsing_step_spec in STEP.
  destruct STEP as [q stack t x' q' ACTION | q stack x' A omega q' taus stack' q'' ACTION POP GOTO NONZERO].
  - simpl in SAME. apply f_equal with (f := @length T) in SAME. simpl in SAME. lia.
  - econs; [ | reflexivity]. rewrite PGS.parsing_step_spec.
    cbn [replace_input save resume]. eapply PGS.parsing_reduce; [ | exact POP | exact GOTO | exact NONZERO].
    simpl in LOOK. rewrite <- LOOK. exact ACTION.
Qed.

Lemma reductions_transport (state : PGS.RunState N T) (state' : PGS.RunState N T) (x : list T)
  (STEPS : rtc reduction state state')
  (LOOK : PGS.input_lookahead state.(PGS.runner_input) = PGS.input_lookahead x)
  : rtc reduction (replace_input state x) (replace_input state' x).
Proof.
  induction STEPS as [ | state' state'' STEPS IH STEP]; [econs | ].
  eapply rtc_step; [exact IH | ]. eapply reduction_transport; [exact STEP | ].
  now rewrite reductions_input with (STEPS := STEPS).
Qed.

Lemma reductions_run (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEPS : rtc reduction state state')
  : rtc (SN.step_relation (PGS.run_step P)) state state'.
Proof.
  induction STEPS as [ | state' state'' STEPS IH [STEP SAME]]; [econs | ].
  eapply rtc_step; [exact IH | exact STEP].
Qed.

Lemma shift_transport (state : PGS.RunState N T) (state' : PGS.RunState N T) (t : T) (x : list T) (x' : list T)
  (STEP : PGS.run_step P state = inl state')
  (SHIFTED : shifted state state' = true)
  (INPUT : state.(PGS.runner_input) = t :: x)
  : PGS.run_step P (replace_input state (t :: x')) = inl (replace_input state' x').
Proof.
  rewrite PGS.parsing_step_spec in STEP.
  destruct STEP as [q stack t' x'' q' ACTION | q stack x'' A omega q' taus stack' q'' ACTION POP GOTO NONZERO].
  - simpl in INPUT. injection INPUT as <- <-. rewrite PGS.parsing_step_spec.
    cbn [replace_input save resume]. now eapply PGS.parsing_shift.
  - unfold shifted in SHIFTED. simpl in SHIFTED. rewrite Nat.ltb_irrefl in SHIFTED. discriminate.
Qed.

Lemma expected_from_transport (state : PGS.RunState N T)
  (EXPECTED : expected_from state)
  : forall x : list T, PGS.input_lookahead state.(PGS.runner_input) = PGS.input_lookahead x -> expected_from (replace_input state x).
Proof.
  induction EXPECTED as [state state' STEP SHIFTED | state tau ACCEPT | state state' STEP SAME REST IH]; intros x LOOK.
  - obtain [SAME | (t & INPUT)] with STEP by step_input_shape.
    + rewrite same_input_not_shifted with (SAME := SAME) in SHIFTED. discriminate.
    + rewrite INPUT in LOOK. destruct x as [ | t' x].
      * discriminate LOOK.
      * cbn [PGS.input_lookahead L.hd_error maybe B.maybe] in LOOK. injection LOOK as <-.
        eapply expected_shift with (state' := replace_input state' x).
        { eapply shift_transport; [exact STEP | exact SHIFTED | exact INPUT]. }
        { unfold shifted. simpl. rewrite Nat.ltb_lt. lia. }
  - assert (EMPTY : state.(PGS.runner_input) = []).
    { rewrite PGS.parsing_accept_spec in ACCEPT. destruct ACCEPT. reflexivity. }
    rewrite EMPTY in LOOK. destruct x as [ | t x].
    + unfold replace_input. rewrite <- EMPTY, resume_save. eapply expected_accept. exact ACCEPT.
    + discriminate LOOK.
  - obtain REDUCE with STEP SAME by reduction_intro.
    obtain [STEP' SAME'] with REDUCE LOOK by reduction_transport.
    eapply expected_reduce; [exact STEP' | exact SAME' | ].
    apply IH. now rewrite SAME.
Qed.

Theorem expected_from_suffix (cp : checkpoint N T) (t : T) (suffix : list T)
  : expected_from (resume cp (t :: suffix)) <-> expected_from (trial cp (of_T t)).
Proof.
  split; intros EXPECTED.
  - change (expected_from (replace_input (resume cp (t :: suffix)) [t])).
    eapply expected_from_transport; [exact EXPECTED | reflexivity].
  - change (expected_from (replace_input (trial cp (of_T t)) (t :: suffix))).
    eapply expected_from_transport; [exact EXPECTED | reflexivity].
Qed.

Definition checkpoint_reachable (prefix : list T) (cp : checkpoint N T) : Prop :=
  forall suffix : list T, rtc (SN.step_relation (PGS.run_step P)) (PGS.run_initial P (prefix ++ suffix)) (resume cp suffix).

Corollary checkpoint_initial
  : checkpoint_reachable [] (save (PGS.run_initial P [])).
Proof.
  intros suffix. econs.
Qed.

Lemma checkpoint_after_shift (prefix : list T) (cp : checkpoint N T) (state : PGS.RunState N T) (state' : PGS.RunState N T) (t : T) (x : list T)
  (REACHABLE : checkpoint_reachable prefix cp)
  (PENDING : rtc reduction (resume cp (t :: x)) state)
  (STEP : PGS.run_step P state = inl state')
  (SHIFTED : shifted state state' = true)
  : checkpoint_reachable (prefix ++ [t]) (save state').
Proof.
  intros suffix. rewrite <- L.app_assoc. simpl.
  assert (INPUT : state.(PGS.runner_input) = t :: x).
  { exact (reductions_input (resume cp (t :: x)) state PENDING). }
  assert (PENDING' : rtc reduction (resume cp (t :: suffix)) (replace_input state (t :: suffix))).
  { change (rtc reduction (replace_input (resume cp (t :: x)) (t :: suffix)) (replace_input state (t :: suffix))).
    eapply reductions_transport; [exact PENDING | reflexivity].
  }
  eapply rtc_step with (y := replace_input state (t :: suffix)).
  - eapply rtc_trans with (y := resume cp (t :: suffix)); [apply REACHABLE | ].
    apply reductions_run. exact PENDING'.
  - exact (shift_transport state state' t x suffix STEP SHIFTED INPUT).
Qed.

Definition trial_normal (TERMINATES : PGS.initial_termination P) (prefix : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable prefix cp) (t : T_aug T) : SN.sn (SN.step_relation (PGS.run_step P)) (trial cp t) :=
  SN.sn_rtc_inv (PGS.run_initial P (prefix ++ lookahead_input t)) (trial cp t) (REACHABLE (lookahead_input t)) (TERMINATES (prefix ++ lookahead_input t)).

Definition expected (TERMINATES : PGS.initial_termination P) (prefix : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable prefix cp) : list (T_aug T) -> list (T_aug T) :=
  L.filter (fun t : T_aug T => probe (trial cp t) (trial_normal TERMINATES prefix cp REACHABLE t)).

Corollary expected_exact_operational (TERMINATES : PGS.initial_termination P) (prefix : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable prefix cp) (alphabet : list (T_aug T)) (t : T_aug T)
  : L.In t (expected TERMINATES prefix cp REACHABLE alphabet) <-> (L.In t alphabet /\ expected_from (trial cp t)).
Proof.
  unfold expected. rewrite L.filter_In, probe_exact. reflexivity.
Qed.

Definition located_step (state : located_state N T) : located_state N T + (failure_info N T + raw_parse_tree N T) :=
  match PGS.run_step P state.(current) with
  | inl state' =>
    if shift_action state' then
      inl (mk_located_state state' (save state') (S state.(consumed)))
    else
      inl (mk_located_state state' state.(last_shift) state.(consumed))
  | inr (inl error) => inr (inl (mk_failure_info error state.(current) state.(last_shift) state.(consumed)))
  | inr (inr tau) => inr (inr tau)
  end.

Lemma located_step_refines (state : located_state N T) (state' : located_state N T)
  (STEP : located_step state = inl state')
  : PGS.run_step P state.(current) = inl state'.(current).
Proof.
  unfold located_step in STEP.
  destruct (PGS.run_step P state.(current)) as [state'' | [error | tau]] eqn: NEXT; try discriminate.
  destruct (shift_action state''); injection STEP as <-; reflexivity.
Qed.

Definition located_normal (state : located_state N T)
  (NORMAL : SN.sn (SN.step_relation (PGS.run_step P)) state.(current))
  : SN.sn (SN.step_relation located_step) state.
Proof.
  eapply SN.inverse_image_sn with (f := current); [ | exact NORMAL].
  intros state' state'' STEP. now eapply located_step_refines.
Defined.

Definition located_initial (x : list T) : located_state N T :=
  mk_located_state (PGS.run_initial P x) (save (PGS.run_initial P x)) 0.

Definition run_located_table (TERMINATES : PGS.initial_termination P) (x : list T) : failure_info N T + raw_parse_tree N T :=
  SN.run located_step (located_initial x) (SN.sn_intro_deferred 50 (fun _ : unit => located_normal (located_initial x) (TERMINATES x))).

Lemma located_evaluates_erases (state : located_state N T) (result : failure_info N T + raw_parse_tree N T)
  (RUN : SN.evaluates located_step state result)
  : SN.evaluates (PGS.run_step P) state.(current) (erase_result result).
Proof.
  induction RUN as [state result STOP | state state' result STEP REST IH].
  - unfold located_step in STOP.
    destruct (PGS.run_step P state.(current)) as [state' | [error | tau]] eqn: NEXT.
    + destruct (shift_action state'); discriminate.
    + injection STOP as <-. apply SN.evaluates_stop. exact NEXT.
    + injection STOP as <-. apply SN.evaluates_stop. exact NEXT.
  - eapply SN.evaluates_next; [ | exact IH]. now eapply located_step_refines.
Qed.

Variant located_invariant (input : list T) (state : located_state N T) : Prop :=
  | located_invariant_intro (prefix : list T) (suffix : list T)
    (DECOMPOSE : input = prefix ++ suffix)
    (INPUT : state.(current).(PGS.runner_input) = suffix)
    (COUNT : state.(consumed) = length prefix)
    (REACHABLE : checkpoint_reachable prefix state.(last_shift))
    (PENDING : rtc reduction (resume state.(last_shift) suffix) state.(current)).

Lemma located_initial_invariant (input : list T)
  : located_invariant input (located_initial input).
Proof.
  eapply located_invariant_intro with (prefix := []) (suffix := input); try reflexivity.
  apply checkpoint_initial.
Qed.

Lemma located_step_invariant (input : list T) (state : located_state N T) (state' : located_state N T)
  (INVARIANT : located_invariant input state)
  (STEP : located_step state = inl state')
  : located_invariant input state'.
Proof.
  destruct INVARIANT as [prefix suffix DECOMPOSE INPUT COUNT REACHABLE PENDING].
  unfold located_step in STEP.
  destruct (PGS.run_step P state.(current)) as [state'' | [error | tau]] eqn: NEXT; try discriminate.
  rewrite shift_action_spec with (STEP := NEXT) in STEP.
  destruct (shifted state.(current) state'') eqn: SHIFTED; injection STEP as <-; simpl.
  - obtain [SAME | (t & INPUT')] with NEXT by step_input_shape.
    + rewrite same_input_not_shifted with (SAME := SAME) in SHIFTED. discriminate.
    + assert (SUFFIX : suffix = t :: state''.(PGS.runner_input)) by congruence.
      eapply located_invariant_intro with (prefix := prefix ++ [t]) (suffix := state''.(PGS.runner_input)); simpl.
      * rewrite <- L.app_assoc. simpl. now rewrite <- SUFFIX.
      * reflexivity.
      * rewrite L.length_app. simpl. lia.
      * eapply checkpoint_after_shift; [exact REACHABLE | | exact NEXT | exact SHIFTED].
        now rewrite <- SUFFIX.
      * rewrite resume_save. econs.
  - assert (SAME : state''.(PGS.runner_input) = state.(current).(PGS.runner_input)) by now eapply not_shifted_same_input.
    eapply located_invariant_intro with (prefix := prefix) (suffix := suffix); simpl.
    + exact DECOMPOSE.
    + now rewrite SAME.
    + exact COUNT.
    + exact REACHABLE.
    + eapply rtc_step; [exact PENDING | ]. now econs.
Qed.

Variant failure_invariant (input : list T) (info : failure_info N T) : Prop :=
  | failure_invariant_intro (prefix : list T) (suffix : list T)
    (DECOMPOSE : input = prefix ++ suffix)
    (INPUT : info.(failure_configuration).(PGS.runner_input) = suffix)
    (COUNT : info.(token_index) = length prefix)
    (REACHABLE : checkpoint_reachable prefix info.(failure_checkpoint))
    (PENDING : rtc reduction (resume info.(failure_checkpoint) suffix) info.(failure_configuration))
    (FAILURE : PGS.run_step P info.(failure_configuration) = inr (inl info.(failure_error))).

Lemma located_evaluates_failure (input : list T) (state : located_state N T) (info : failure_info N T)
  (INVARIANT : located_invariant input state)
  (RUN : SN.evaluates located_step state (inl info))
  : failure_invariant input info.
Proof.
  remember (inl info) as result eqn: RESULT in RUN.
  revert info INVARIANT RESULT.
  induction RUN as [state result STOP | state state' result STEP REST IH]; intros info INVARIANT RESULT; subst result.
  - unfold located_step in STOP.
    destruct (PGS.run_step P state.(current)) as [state' | [error | tau]] eqn: NEXT.
    + destruct (shift_action state'); discriminate.
    + injection STOP as <-. destruct INVARIANT as [prefix suffix DECOMPOSE INPUT COUNT REACHABLE PENDING].
      eapply failure_invariant_intro; eassumption.
    + discriminate.
  - apply IH; [ | reflexivity]. eapply located_step_invariant; [exact INVARIANT | exact STEP].
Qed.

Theorem run_located_table_failure (TERMINATES : PGS.initial_termination P) (input : list T) (info : failure_info N T)
  (FAILURE : run_located_table TERMINATES input = inl info)
  : failure_invariant input info.
Proof.
  eapply located_evaluates_failure; [apply located_initial_invariant | ].
  unfold run_located_table in FAILURE. now rewrite SN.run_spec in FAILURE.
Qed.

Lemma failure_prefix (input : list T) (info : failure_info N T)
  (INVARIANT : failure_invariant input info)
  : checkpoint_reachable (L.firstn info.(token_index) input) info.(failure_checkpoint).
Proof.
  destruct INVARIANT as [prefix suffix DECOMPOSE INPUT COUNT REACHABLE PENDING FAILURE].
  rewrite COUNT, DECOMPOSE, L.firstn_app, L.firstn_all, Nat.sub_diag. simpl.
  now rewrite L.app_nil_r.
Qed.

End TABLE.

Section PREPARED.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition run_located (prepared : PGS.PreparedParser N T) : list T -> failure_info N T + raw_parse_tree N T :=
  run_located_table prepared.(PGS.prepared_table) prepared.(PGS.prepared_termination).

Theorem run_located_erases (prepared : PGS.PreparedParser N T) (input : list T)
  : erase_result (run_located prepared input) = PGS.run prepared input.
Proof.
  symmetry. rewrite PGS.run_spec. unfold run_located, run_located_table.
  eapply located_evaluates_erases with (state := located_initial prepared.(PGS.prepared_table) input).
  apply SN.run_sound.
Qed.

Corollary run_located_checkpoint_reachable (prepared : PGS.PreparedParser N T) (input : list T) (info : failure_info N T)
  (FAILURE : run_located prepared input = inl info)
  : checkpoint_reachable prepared.(PGS.prepared_table) (L.firstn info.(token_index) input) info.(failure_checkpoint).
Proof.
  apply failure_prefix. eapply run_located_table_failure. exact FAILURE.
Qed.

End PREPARED.

End PGSCheckpoint.
