Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Data.HsOrd.
Require Import PnV.Data.Automata.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.
Require Import PnV.System.AdvancedPGS.
Require Import PnV.System.PGSCheckpointExpected.
Require Import PnV.System.ConflictCertificate.

Module ActionFidelity.

Import FactsAboutCFG.
Import PGS.
Import DoNotations.
#[local] Open Scope monad_scope.

Section TABLES.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition map_action (kappa : nat -> nat) (a : action N T) : action N T :=
  match a with
  | Shift q => Shift (kappa q)
  | Reduce A omega => Reduce A omega
  end.

Context (P : Parser N T) (P' : Parser N T) (kappa : nat -> nat).

(** The finite domains include all shift and goto destinations, even
    targets without an action row. EOF is always tested. *)
Definition terminals : list (T_aug T) :=
  dedup (parser_tokens P ++ parser_tokens P').

Definition cells : list (nat * T_aug T) :=
  L.list_prod (parser_states P) terminals.

Definition agrees (q : nat) (t : T_aug T) : Prop :=
  option_map (map_action kappa) (action_at P q t) = action_at P' (kappa q) t.

Definition action_faithful : Prop :=
  forall q, L.In q (parser_states P) -> forall t, agrees q t.

Definition same_action (cell : nat * T_aug T) : bool :=
  let '(q, t) := cell in Prelude.eqb (option_map (map_action kappa) (action_at P q t)) (action_at P' (kappa q) t).

Definition check_action_fidelity : bool :=
  L.forallb same_action cells.

Definition mismatches : list (nat * T_aug T) :=
  L.filter (fun cell => negb (same_action cell)) cells.

Definition check_mismatch (cell : nat * T_aug T) : bool :=
  L.existsb (Prelude.eqb (fst cell)) (parser_states P) && negb (same_action cell).

Corollary same_action_spec (q : nat) (t : T_aug T)
  : same_action (q, t) = true <-> agrees q t.
Proof.
  unfold same_action, agrees. rewrite eqb_eq. reflexivity.
Qed.

Lemma mismatch_terminal (q : nat) (t : T_aug T)
  (DIFFERENT : ~ agrees q t)
  : L.In t terminals.
Proof.
  unfold terminals. rewrite in_dedup_iff, L.in_app_iff. unfold agrees in DIFFERENT.
  destruct (action_at P q t) as [a | ] eqn: ACTION.
  - left. eapply parser_tokens_action. exact ACTION.
  - destruct (action_at P' (kappa q) t) as [a | ] eqn: ACTION'; [ | contradiction].
    right. eapply parser_tokens_action. exact ACTION'.
Qed.

Theorem check_action_fidelity_spec
  : check_action_fidelity = true <-> action_faithful.
Proof.
  unfold check_action_fidelity, cells. rewrite L.forallb_forall. split.
  - intros CHECK q IN t. destruct (same_action (q, t)) eqn: SAME.
    + now rewrite <- same_action_spec.
    + assert (DIFFERENT : ~ agrees q t) by now rewrite <- same_action_spec, SAME.
      obtain TOKEN with DIFFERENT by mismatch_terminal.
      assert (CELL : L.In (q, t) (L.list_prod (parser_states P) terminals)) by now apply L.in_prod.
      obtain YES with CELL by CHECK. congruence.
  - intros ALL [q t] IN. rewrite L.in_prod_iff in IN. rewrite same_action_spec. now apply ALL.
Qed.

Theorem mismatch_check_spec (q : nat) (t : T_aug T)
  : check_mismatch (q, t) = true <-> L.In q (parser_states P) /\ ~ agrees q t.
Proof.
  unfold check_mismatch. simpl fst. rewrite Bool.andb_true_iff, L.existsb_exists, Bool.negb_true_iff, <- Bool.not_true_iff_false, same_action_spec.
  split.
  - intros ((q' & IN & SAME) & DIFF). rewrite eqb_eq in SAME. now subst q'.
  - intros (IN & DIFF). split; [ | exact DIFF]. exists q. now rewrite eqb_eq.
Qed.

Theorem mismatches_spec (cell : nat * T_aug T)
  : L.In cell mismatches <-> check_mismatch cell = true.
Proof.
  destruct cell as [q t]. unfold mismatches, cells.
  rewrite L.filter_In, L.in_prod_iff, Bool.negb_true_iff, <- Bool.not_true_iff_false, same_action_spec, mismatch_check_spec.
  split; [tauto | ]. intros (IN & DIFF). obtain MEM with DIFF by mismatch_terminal. tauto.
Qed.

Theorem action_check_failure_witness
  : check_action_fidelity = false <-> exists cell, check_mismatch cell = true.
Proof.
  unfold check_action_fidelity. rewrite <- Bool.not_true_iff_false, L.forallb_forall.
  split.
  - intros FAIL. destruct mismatches as [ | cell rest] eqn: CELLS.
    + contradiction FAIL. intros cell IN. destruct (same_action cell) eqn: SAME; [reflexivity | ].
      assert (BAD : L.In cell mismatches).
      { unfold mismatches. now rewrite L.filter_In, SAME. }
      rewrite CELLS in BAD. contradiction.
    + exists cell. rewrite <- mismatches_spec, CELLS. now left.
  - intros (cell & BAD) ALL. rewrite <- mismatches_spec in BAD. unfold mismatches in BAD.
    rewrite L.filter_In, Bool.negb_true_iff in BAD. destruct BAD as (IN & DIFF). obtain YES with IN by ALL. congruence.
Qed.

Section REPORT.

Context {Fingerprint : Type} (fingerprint : nat -> Fingerprint).

(** The witness is a cell, never a precomputed action. All fields used
    for presentation are taken from the tables and the projection. *)
#[projections(primitive)]
Record CellReport : Type :=
  mk_cell_report
  { cell_id : nat * T_aug T
  ; item_set : Fingerprint
  ; projected_state : nat
  ; canonical_action : option (action N T)
  ; projected_action : option (action N T)
  ; merged_action : option (action N T)
  } as entry.

Definition describe (cell : nat * T_aug T) : CellReport :=
  let '(q, t) := cell in
  let a := action_at P q t in
  mk_cell_report cell (fingerprint q) (kappa q) a (option_map (map_action kappa) a) (action_at P' (kappa q) t).

Definition report : list CellReport :=
  map describe mismatches.

Corollary report_erasure
  : map cell_id report = mismatches.
Proof.
  unfold report. rewrite L.map_map. induction mismatches as [ | [q t] rest IH]; simpl; congruence.
Qed.

Theorem report_different (entry : CellReport)
  (IN : L.In entry report)
  : entry = describe entry.(cell_id) /\ entry.(projected_action) ≠ entry.(merged_action).
Proof.
  unfold report in IN. rewrite L.in_map_iff in IN. destruct IN as ([q t] & <- & CELL).
  rewrite mismatches_spec, mismatch_check_spec in CELL. now split.
Qed.

End REPORT.

Definition check_structure : bool :=
  let states := parser_states P' in
  let symbols := dedup (parser_nonterminals P ++ parser_nonterminals P') in
  Nat.eqb (kappa 0) 0 && Nat.eqb (kappa P.(start_state)) P'.(start_state) && L.forallb (fun q => Bool.eqb (Nat.eqb (kappa q) 0) (Nat.eqb q 0) && L.existsb (Nat.eqb (kappa q)) states && L.forallb (fun A => Nat.eqb (kappa (goto_at P q A)) (goto_at P' (kappa q) A)) symbols) (parser_states P).

Variant structural : Prop :=
  | structural_intro
    (ZERO : kappa 0 = 0)
    (START : kappa P.(start_state) = P'.(start_state))
    (NONZERO : forall q, L.In q (parser_states P) -> Nat.eqb (kappa q) 0 = Nat.eqb q 0)
    (INSIDE : forall q, L.In q (parser_states P) -> L.In (kappa q) (parser_states P'))
    (GOTO : forall q, L.In q (parser_states P) -> forall A, kappa (goto_at P q A) = goto_at P' (kappa q) A).

Theorem check_structure_spec
  : check_structure = true <-> structural.
Proof.
  unfold check_structure. rewrite !Bool.andb_true_iff, !Nat.eqb_eq, L.forallb_forall. split.
  - intros ((ZERO & START) & EACH). econs; [exact ZERO | exact START | | | ]; intros q IN; obtain ROW with IN by EACH.
    + rewrite !Bool.andb_true_iff, Bool.eqb_true_iff in ROW. tauto.
    + rewrite !Bool.andb_true_iff, L.existsb_exists in ROW. destruct ROW as ((_ & (q' & IN' & EQ)) & _).
      now rewrite Nat.eqb_eq in EQ; rewrite EQ.
    + intros A. rewrite Bool.andb_true_iff, L.forallb_forall in ROW. destruct ROW as (_ & NEXT).
      destruct (Nat.eq_dec (goto_at P q A) 0) as [EMPTY | PRESENT].
      * destruct (Nat.eq_dec (goto_at P' (kappa q) A) 0) as [EMPTY' | PRESENT']; [congruence | ].
        rewrite <- Nat.eqb_eq. apply NEXT. rewrite in_dedup_iff, L.in_app_iff. right. eapply parser_nonterminals_goto. exact PRESENT'.
      * rewrite <- Nat.eqb_eq. apply NEXT. rewrite in_dedup_iff, L.in_app_iff. left. eapply parser_nonterminals_goto. exact PRESENT.
  - intros [ZERO START NONZERO INSIDE GOTO]. split; [now split | ]. intros q IN.
    rewrite !Bool.andb_true_iff, Bool.eqb_true_iff, L.existsb_exists, L.forallb_forall. splits.
    + now apply NONZERO.
    + exists (kappa q). rewrite Nat.eqb_eq. split; [now apply INSIDE | reflexivity].
    + intros A _. rewrite Nat.eqb_eq. now apply GOTO.
Qed.

Definition lalr_faithful : bool :=
  check_structure && check_action_fidelity.

Definition frame_map (frame : nat * raw_parse_tree N T) : nat * raw_parse_tree N T :=
  (kappa (fst frame), snd frame).

Definition project (state : RunState N T) : RunState N T :=
  mk_run_state (kappa state.(runner_state)) (map frame_map state.(runner_stack)) state.(runner_input).

Definition map_error (error : ParseError N T) : ParseError N T :=
  match error with
  | UnexpectedToken q t => UnexpectedToken (kappa q) t
  | StackUnderflow q A => StackUnderflow (kappa q) A
  | InvalidGoto q A => InvalidGoto (kappa q) A
  | InvalidAcceptance q => InvalidAcceptance (kappa q)
  end.

#[local] Abbreviation result := (ParseError N T + raw_parse_tree N T)%type.

Definition map_result : result -> result :=
  either (fun error => inl (map_error error)) inr.

Definition map_step : RunState N T + result -> RunState N T + result :=
  either (fun state => inl (project state)) (fun out => inr (map_result out)).

Definition inside (state : RunState N T) : Prop :=
  L.Forall (fun q => L.In q (parser_states P)) (snd (erase_run_state state)).

Corollary initial_inside (x : list T)
  : inside (run_initial P x).
Proof.
  econs; [apply parser_states_start | econs].
Qed.

Corollary step_inside (state : RunState N T) (state' : RunState N T)
  (IN : inside state)
  (STEP : run_step P state = inl state')
  : inside state'.
Proof.
  eapply parser_erased_states; [ | exact IN]. now rewrite run_step_erased, STEP.
Qed.

Lemma pop_projection (n : nat) (q : nat) (stack : list (nat * raw_parse_tree N T)) (taus : list (raw_parse_tree N T))
  : pop_count n (kappa q) (map frame_map stack) taus = option_map (fun '(q', taus', stack') => (kappa q', taus', map frame_map stack')) (pop_count n q stack taus).
Proof.
  revert q stack taus. induction n as [ | n IH]; intros q [ | [q' tau] stack] taus; try reflexivity.
  simpl. now apply IH.
Qed.

Lemma projection_step (state : RunState N T)
  (STRUCTURE : structural)
  (EQUAL : agrees state.(runner_state) (input_lookahead state.(runner_input)))
  (IN : inside state)
  : run_step P' (project state) = map_step (run_step P state).
Proof.
  destruct STRUCTURE as [ZERO START NONZERO INSIDE GOTO]. destruct state as [q stack x].
  unfold project, run_step, run_step_using, id. unfold agrees in EQUAL.
  cbn [runner_state runner_stack runner_input] in EQUAL |- *. rewrite <- EQUAL.
  destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ] eqn: ACTION; [ | | reflexivity].
  - destruct x as [ | t x]; [ | reflexivity].
    destruct stack as [ | [q'' tau] stack]; [reflexivity | ]. destruct stack; reflexivity.
  - cbn [option_map map_action encode_action]. rewrite pop_projection.
    destruct (pop_count (length omega) q stack []) as [[[q' taus] stack'] | ] eqn: POP; [ | reflexivity].
    assert (STATE : L.In q' (parser_states P)).
    { change (L.Forall (fun s => L.In s (parser_states P)) (q :: map fst stack)) in IN.
      change (pop_trees omega q stack [] = Some (q', taus, stack')) in POP.
      obtain REST with POP by pop_trees_states.
      rewrite <- L.firstn_skipn with (n := length omega), REST, L.Forall_app, L.Forall_cons_iff in IN. tauto.
    }
    cbn [option_map]. rewrite <- GOTO by exact STATE.
    destruct (Nat.eq_dec (goto_at P q' A) 0) as [NONE | SOME].
    + rewrite NONE, ZERO. reflexivity.
    + obtain TARGET with SOME by parser_states_goto. rewrite NONZERO by exact TARGET.
      destruct (Nat.eqb (goto_at P q' A) 0); reflexivity.
Qed.

Section SIMULATION.

Hypothesis STRUCTURE : structural.
Hypothesis FAITHFUL : action_faithful.

Lemma simulate_step (state : RunState N T)
  (IN : inside state)
  : run_step P' (project state) = map_step (run_step P state).
Proof.
  apply projection_step; [exact STRUCTURE | | exact IN]. apply FAITHFUL.
  unfold inside, erase_run_state in IN. cbn [snd] in IN. now rewrite L.Forall_cons_iff in IN.
Qed.

Theorem simulate_evaluation (state : RunState N T) (out : result)
  (IN : inside state)
  (EVAL : SN.evaluates (run_step P) state out)
  : SN.evaluates (run_step P') (project state) (map_result out).
Proof.
  revert IN. induction EVAL as [state out STOP | state state' out NEXT REST IH]; intros IN.
  - apply SN.evaluates_stop. now rewrite simulate_step, STOP.
  - eapply SN.evaluates_next with (x' := project state').
    + now rewrite simulate_step, NEXT.
    + apply IH. eapply step_inside; [exact IN | exact NEXT].
Qed.

Theorem reflect_evaluation (state : RunState N T) (out : result)
  (IN : inside state)
  (EVAL : SN.evaluates (run_step P') (project state) out)
  : exists out', out = map_result out' /\ SN.evaluates (run_step P) state out'.
Proof.
  remember (project state) as target eqn: EQ. revert state IN EQ.
  induction EVAL as [target out STOP | target target' out NEXT REST IH]; intros state IN ->.
  - rewrite simulate_step in STOP by exact IN. destruct (run_step P state) as [state' | out'] eqn: STEP; [discriminate | ].
    exists out'. split; [now inv STOP | ]. now apply SN.evaluates_stop.
  - rewrite simulate_step in NEXT by exact IN. destruct (run_step P state) as [state' | out'] eqn: STEP; [ | discriminate].
    injection NEXT as <-. obtain IN' with IN STEP by step_inside.
    pose proof (IH state' IN' eq_refl) as (out' & EQ & EVAL). exists out'. split; [exact EQ | ].
    eapply SN.evaluates_next; [exact STEP | exact EVAL].
Qed.

Corollary initial_project (x : list T)
  : project (run_initial P x) = run_initial P' x.
Proof.
  destruct STRUCTURE as [_ START _ _ _]. unfold project, run_initial. simpl. now rewrite START.
Qed.

End SIMULATION.

(** This equivalence concerns finite accepting executions. Neither table
    needs a termination certificate, and kappa may identify states. *)
Theorem lalr_faithful_sound (x : list T) (tau : raw_parse_tree N T)
  (FAITHFUL : lalr_faithful = true)
  : SN.evaluates (run_step P) (run_initial P x) (inr tau) <-> SN.evaluates (run_step P') (run_initial P' x) (inr tau).
Proof.
  unfold lalr_faithful in FAITHFUL. rewrite Bool.andb_true_iff, check_structure_spec, check_action_fidelity_spec in FAITHFUL.
  destruct FAITHFUL as (STRUCTURE & ACTION). rewrite <- initial_project by exact STRUCTURE.
  pose proof (initial_inside x) as IN. split.
  - intros EVAL. exact (simulate_evaluation STRUCTURE ACTION _ _ IN EVAL).
  - intros EVAL. obtain ([error | tau'] & EQ & ACCEPT) with STRUCTURE ACTION IN EVAL by reflect_evaluation; [discriminate | ].
    injection EQ as ->. exact ACCEPT.
Qed.

(** A trace certifies each nonterminal step with the action actually
    selected on the current input. The last observation is checked
    separately so that missing actions can witness rejection. *)
Definition current_action (parser : Parser N T) (state : RunState N T) : option (action N T) :=
  action_at parser state.(runner_state) (input_lookahead state.(runner_input)).

Definition replay (parser : Parser N T) : list (action N T) -> RunState N T -> option (RunState N T) :=
  fix go (trace : list (action N T)) (state : RunState N T) {struct trace} : option (RunState N T) :=
    match trace with
    | [] => Some state
    | a :: rest =>
      if Prelude.eqb (current_action parser state) (Some a) then
        match run_step parser state with
        | inl state' => go rest state'
        | inr _ => None
        end
      else
        None
    end.

Lemma replay_steps (parser : Parser N T) (trace : list (action N T)) (state : RunState N T) (state' : RunState N T)
  (REPLAY : replay parser trace state = Some state')
  : rtc (SN.step_relation (run_step parser)) state state'.
Proof.
  revert state REPLAY. induction trace as [ | a trace IH]; intros state REPLAY.
  - injection REPLAY as <-. econs.
  - cbn [replay] in REPLAY. destruct (Prelude.eqb _ _) in REPLAY; [ | discriminate].
    destruct (run_step parser state) as [next | out] eqn: STEP; [ | discriminate].
    eapply rtc_cons; [exact STEP | now apply IH].
Qed.

Lemma replay_projection (trace : list (action N T)) (state : RunState N T) (state' : RunState N T) (target : RunState N T)
  (STRUCTURE : structural)
  (IN : inside state)
  (TRACE : replay P trace state = Some state')
  (MAPPED : replay P' (map (map_action kappa) trace) (project state) = Some target)
  : target = project state'.
Proof.
  revert state IN TRACE MAPPED. induction trace as [ | a trace IH]; intros state IN TRACE MAPPED.
  - now inv TRACE; inv MAPPED.
  - cbn [replay map] in TRACE, MAPPED.
    destruct (Prelude.eqb (current_action P state) (Some a)) eqn: CHOICE; [ | discriminate].
    destruct (Prelude.eqb (current_action P' (project state)) (Some (map_action kappa a))) eqn: CHOICE'; [ | discriminate].
    rewrite eqb_eq in CHOICE, CHOICE'. unfold current_action in CHOICE, CHOICE'.
    assert (SAME : agrees state.(runner_state) (input_lookahead state.(runner_input))).
    { unfold agrees. rewrite CHOICE. exact (eq_sym CHOICE'). }
    rewrite projection_step with (STRUCTURE := STRUCTURE) (EQUAL := SAME) (IN := IN) in MAPPED.
    destruct (run_step P state) as [next | out] eqn: STEP; [ | discriminate].
    eapply IH; [ | exact TRACE | exact MAPPED]. eapply step_inside; [exact IN | exact STEP].
Qed.

Definition check_executed (x : list T) (trace : list (action N T)) (cell : nat * T_aug T) : bool :=
  if check_structure && check_mismatch cell then
    match replay P trace (run_initial P x), replay P' (map (map_action kappa) trace) (run_initial P' x) with
    | Some state, Some _ => Prelude.eqb (state.(runner_state), input_lookahead state.(runner_input)) cell
    | _, _ => false
    end
  else
    false.

Variant executed (x : list T) (trace : list (action N T)) (cell : nat * T_aug T) : Prop :=
  | executed_intro (state : RunState N T)
    (REPLAY : replay P trace (run_initial P x) = Some state)
    (MAPPED : replay P' (map (map_action kappa) trace) (run_initial P' x) = Some (project state))
    (REACHED : rtc (SN.step_relation (run_step P)) (run_initial P x) state)
    (REACHED' : rtc (SN.step_relation (run_step P')) (run_initial P' x) (project state))
    (CELL : (state.(runner_state), input_lookahead state.(runner_input)) = cell)
    (MISMATCH : option_map (map_action kappa) (current_action P state) ≠ current_action P' (project state)).

Theorem check_executed_sound (x : list T) (trace : list (action N T)) (cell : nat * T_aug T)
  (CHECK : check_executed x trace cell = true)
  : executed x trace cell.
Proof.
  destruct cell as [q t]. unfold check_executed in CHECK.
  destruct (check_structure && check_mismatch (q, t)) eqn: FIRST; [ | discriminate].
  rewrite Bool.andb_true_iff, check_structure_spec, mismatch_check_spec in FIRST.
  destruct FIRST as (STRUCTURE & _ & DIFFERENT).
  destruct (replay P trace (run_initial P x)) as [state | ] eqn: TRACE; [ | discriminate].
  destruct (replay P' _ _) as [target | ] eqn: MAPPED; [ | discriminate]. rewrite eqb_eq in CHECK.
  assert (MAP : replay P' (map (map_action kappa) trace) (project (run_initial P x)) = Some target).
  { now rewrite initial_project by exact STRUCTURE. }
  pose proof (initial_inside x) as IN. obtain -> with STRUCTURE IN TRACE MAP by replay_projection.
  eapply executed_intro with (state := state); [exact TRACE | exact MAPPED | | | exact CHECK | ].
  - eapply replay_steps. exact TRACE.
  - eapply replay_steps. exact MAPPED.
  - injection CHECK as <- <-. exact DIFFERENT.
Qed.

Lemma same_input_reductions (parser : Parser N T) (state : RunState N T) (state' : RunState N T)
  (STEPS : rtc (SN.step_relation (run_step parser)) state state')
  : length state'.(runner_input) <= length state.(runner_input) /\ (state'.(runner_input) = state.(runner_input) -> rtc (PGSCheckpoint.reduction parser) state state').
Proof.
  induction STEPS as [ | state' state'' STEPS IH STEP].
  - split; [lia | ]. intros _. econs.
  - unfold SN.step_relation in STEP. destruct IH as (BOUND & SAME).
    obtain [EQ | (t & SHIFT)] with STEP by PGSCheckpoint.step_input_shape.
    + split; [now rewrite EQ | ]. intros INPUT. eapply rtc_step with (y := state').
      * apply SAME. congruence.
      * now econs.
    + rewrite SHIFT in BOUND. simpl in BOUND. split; [lia | ]. intros EQ. rewrite EQ in BOUND. lia.
Qed.

Variant rejects (parser : Parser N T) (state : RunState N T) : Prop :=
  | rejects_intro (error : ParseError N T)
    (EVAL : SN.evaluates (run_step parser) state (inl error)).

Lemma missing_rejects (parser : Parser N T) (state : RunState N T)
  (ABSENT : current_action parser state = None)
  : rejects parser state.
Proof.
  exists (UnexpectedToken state.(runner_state) (input_lookahead state.(runner_input))).
  apply SN.evaluates_stop. unfold run_step, run_step_using. unfold current_action in ABSENT. now rewrite ABSENT.
Qed.

Lemma delayed_rejects (parser : Parser N T) (state : RunState N T) (state' : RunState N T) (x : list T)
  (PATH : rtc (PGSCheckpoint.reduction parser) state state')
  (ABSENT : current_action parser state' = None)
  (LOOK : input_lookahead state.(runner_input) = input_lookahead x)
  : rejects parser (PGSCheckpoint.replace_input state x).
Proof.
  obtain STEPS with PATH LOOK by PGSCheckpoint.reductions_transport.
  obtain INPUT with PATH by PGSCheckpoint.reductions_input.
  assert (MISSING : current_action parser (PGSCheckpoint.replace_input state' x) = None).
  { unfold current_action, PGSCheckpoint.replace_input, PGSCheckpoint.resume, PGSCheckpoint.save.
    cbn [PGSCheckpoint.checkpoint_state runner_state runner_input]. rewrite <- LOOK, <- INPUT. exact ABSENT.
  }
  obtain [error REJECT] with MISSING by missing_rejects. exists error.
  eapply SN.evaluates_before_steps; [ | exact REJECT]. now apply PGSCheckpoint.reductions_run.
Qed.

Definition check_delayed (x : list T) (trace : list (action N T)) (cell : nat * T_aug T) (reductions : list (action N T)) : bool :=
  if check_executed x trace cell then
    match replay P trace (run_initial P x) with
    | None => false
    | Some state =>
      match current_action P state, replay P' reductions (project state) with
      | None, Some target => Prelude.eqb target.(runner_input) state.(runner_input) && Prelude.eqb (current_action P' target) None
      | _, _ => false
      end
    end
  else
    false.

Variant delayed (x : list T) (trace : list (action N T)) (cell : nat * T_aug T) (reductions : list (action N T)) : Prop :=
  | delayed_intro (state : RunState N T) (target : RunState N T)
    (VISIT : executed x trace cell)
    (TRACE : replay P trace (run_initial P x) = Some state)
    (LOCATION : (state.(runner_state), input_lookahead state.(runner_input)) = cell)
    (EMPTY : current_action P state = None)
    (REDUCTIONS : replay P' reductions (project state) = Some target)
    (PATH : rtc (PGSCheckpoint.reduction P') (project state) target)
    (ERROR : current_action P' target = None)
    (SAME_INPUT : target.(runner_input) = state.(runner_input))
    (REJECT : rejects P (run_initial P x) /\ rejects P' (run_initial P' x))
    (ALL : forall y, input_lookahead y = snd cell -> rejects P (PGSCheckpoint.replace_input state y) /\ rejects P' (PGSCheckpoint.replace_input (project state) y)).

(** The suffix quantifier is local to the actual stack, including the
    states exposed by the reductions. At EOF only [] has this lookahead. *)
Theorem check_delayed_sound (x : list T) (trace : list (action N T)) (cell : nat * T_aug T) (reductions : list (action N T))
  (CHECK : check_delayed x trace cell reductions = true)
  : delayed x trace cell reductions.
Proof.
  unfold check_delayed in CHECK. destruct (check_executed x trace cell) eqn: FIRST; [ | discriminate].
  obtain VISIT with FIRST by check_executed_sound.
  destruct VISIT as [state TRACE MAPPED REACHED REACHED' CELL MISMATCH]. rewrite TRACE in CHECK.
  destruct (current_action P state) as [a | ] eqn: EMPTY; [discriminate | ].
  destruct (replay P' reductions (project state)) as [target | ] eqn: REDUCTIONS; [ | discriminate].
  rewrite Bool.andb_true_iff, !eqb_eq in CHECK. destruct CHECK as (SAME & ERROR).
  obtain RUN with REDUCTIONS by replay_steps. obtain (_ & REST) with RUN by same_input_reductions.
  assert (PATH : rtc (PGSCheckpoint.reduction P') (project state) target) by now apply REST.
  eapply delayed_intro with (state := state) (target := target); try assumption.
  - now apply check_executed_sound.
  - obtain [error REJECT] with EMPTY by missing_rejects. obtain [error' REJECT'] with ERROR by missing_rejects. split.
    + exists error. eapply SN.evaluates_before_steps; [exact REACHED | exact REJECT].
    + exists error'. eapply SN.evaluates_before_steps; [exact REACHED' | ]. eapply SN.evaluates_before_steps; [exact RUN | exact REJECT'].
  - intros y LOOK. rewrite <- CELL in LOOK. simpl in LOOK. split.
    + eapply delayed_rejects with (state' := state); [econs | exact EMPTY | now symmetry].
    + eapply delayed_rejects; [exact PATH | exact ERROR | now symmetry].
Qed.

(** The action trace ends immediately before the terminal observation.
    A missing last observation is an incomplete witness. *)
Definition outcome (parser : Parser N T) (x : list T) (trace : list (action N T)) : option result := do
  'state <- replay parser trace (run_initial parser x);
  match run_step parser state with
  | inr out => ret out
  | inl _ => None
  end.

Lemma outcome_sound (parser : Parser N T) (x : list T) (trace : list (action N T)) (out : result)
  (CHECK : outcome parser x trace = Some out)
  : SN.evaluates (run_step parser) (run_initial parser x) out.
Proof.
  unfold outcome in CHECK. destruct (replay parser trace _) as [state | ] eqn: RUN; simpl in CHECK; [ | discriminate].
  destruct (run_step parser state) as [next | out'] eqn: STOP; [discriminate | ]. injection CHECK as <-.
  eapply SN.evaluates_before_steps with (x' := state); [ | now apply SN.evaluates_stop].
  eapply replay_steps. exact RUN.
Qed.

Definition observe : result -> option (raw_parse_tree N T) :=
  either (fun _ => None) Some.

Definition check_difference (x : list T) (trace : list (action N T)) (trace' : list (action N T)) : bool :=
  match outcome P x trace, outcome P' x trace' with
  | Some (inl _), Some (inr _) | Some (inr _), Some (inl _) => true
  | Some (inr tau), Some (inr tau') => negb (TreeCheck.tree_eqb tau tau')
  | _, _ => false
  end.

Theorem check_difference_sound (x : list T) (trace : list (action N T)) (trace' : list (action N T))
  (CHECK : check_difference x trace trace' = true)
  : exists out, exists out', SN.evaluates (run_step P) (run_initial P x) out /\ SN.evaluates (run_step P') (run_initial P' x) out' /\ observe out ≠ observe out'.
Proof.
  unfold check_difference in CHECK.
  destruct (outcome P x trace) as [out | ] eqn: LEFT; [ | discriminate].
  destruct (outcome P' x trace') as [out' | ] eqn: RIGHT; [ | now destruct out].
  exists out, out'. splits.
  - eapply outcome_sound. exact LEFT.
  - eapply outcome_sound. exact RIGHT.
  - destruct out as [error | tau], out' as [error' | tau']; try discriminate.
    rewrite Bool.negb_true_iff, TreeCheck.tree_eqb_neq in CHECK. intros EQ. now injection EQ.
Qed.

End TABLES.

Section PREPARED.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Context (prepared : PreparedParser N T) (prepared' : PreparedParser N T).

Theorem prepared_observations (kappa : nat -> nat) (x : list T)
  (FAITHFUL : lalr_faithful prepared.(prepared_table) prepared'.(prepared_table) kappa = true)
  : observe (run prepared x) = observe (run prepared' x).
Proof.
  assert (SAME : forall tau, run prepared x = inr tau <-> run prepared' x = inr tau).
  { intros tau. rewrite !run_spec. exact (lalr_faithful_sound _ _ kappa x tau FAITHFUL). }
  destruct (run prepared x) as [error | tau], (run prepared' x) as [error' | tau']; [reflexivity | | | ].
  - pose proof (SAME tau') as EQ. intuition congruence.
  - pose proof (SAME tau) as EQ. intuition congruence.
  - pose proof (SAME tau) as EQ. intuition congruence.
Qed.

Theorem prepared_difference (x : list T) (trace : list (action N T)) (trace' : list (action N T))
  (CHECK : check_difference prepared.(prepared_table) prepared'.(prepared_table) x trace trace' = true)
  : observe (run prepared x) ≠ observe (run prepared' x).
Proof.
  obtain (out & out' & LEFT & RIGHT & DIFF) with CHECK by check_difference_sound.
  rewrite <- run_spec in LEFT, RIGHT. now rewrite LEFT, RIGHT.
Qed.

End PREPARED.

End ActionFidelity.

Module GeneratedFidelity.

Import FactsAboutCFG.
Import AdvancedPGS.

Section GENERATED.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation CellReport := (@ActionFidelity.CellReport N T (list (LR0Item.t * T_aug T))).
#[local] Opaque LR0.item_discovery LR1.item_states.

Variant Comparison : Type :=
  | CanonicalFailure (error : PGS.BuildError N T)
  | MergedFailure (error : PGS.BuildError N T)
  | ProjectionFailure
  | Ready (P : PGS.Parser N T) (P' : PGS.Parser N T).

(** Table comparison needs neither a termination plan nor an input.
    Build errors and an invalid alignment are distinct from mismatches. *)
Definition compare_tables : Comparison :=
  match PGS.build_LR1 G with
  | inl error => CanonicalFailure error
  | inr P =>
    match PGS.build G with
    | inl error => MergedFailure error
    | inr P' => if ActionFidelity.check_structure P P' (LR1.core_map G) then Ready P P' else ProjectionFailure
    end
  end.

Theorem compare_tables_spec (P : PGS.Parser N T) (P' : PGS.Parser N T)
  : compare_tables = Ready P P' <-> PGS.build_LR1 G = inr P /\ PGS.build G = inr P' /\ ActionFidelity.structural P P' (LR1.core_map G).
Proof.
  unfold compare_tables. rewrite <- ActionFidelity.check_structure_spec. split.
  - destruct (PGS.build_LR1 G) as [error | Q]; [discriminate | ].
    destruct (PGS.build G) as [error | Q']; [discriminate | ].
    destruct (ActionFidelity.check_structure Q Q' (LR1.core_map G)) eqn: ALIGNED; [ | discriminate].
    intros EQ. injection EQ as -> ->. now splits.
  - intros (BUILD & BUILD' & ALIGNED). now rewrite BUILD, BUILD', ALIGNED.
Qed.

Definition lalr_faithful : bool :=
  match compare_tables with
  | Ready P P' => ActionFidelity.check_action_fidelity P P' (LR1.core_map G)
  | _ => false
  end.

Definition diagnose : Comparison * list CellReport :=
  let result := compare_tables in
  match result with
  | Ready P P' => (result, ActionFidelity.report P P' (LR1.core_map G) (LR1.state_items G))
  | _ => (result, [])
  end.

Corollary diagnose_erasure
  : fst diagnose = compare_tables.
Proof.
  unfold diagnose. now destruct compare_tables.
Qed.

Corollary diagnose_mismatches (P : PGS.Parser N T) (P' : PGS.Parser N T) (cell : nat * T_aug T)
  (READY : compare_tables = Ready P P')
  : L.In cell (map ActionFidelity.cell_id (snd diagnose)) <-> ActionFidelity.check_mismatch P P' (LR1.core_map G) cell = true.
Proof.
  unfold diagnose. rewrite READY. cbn [snd]. now rewrite ActionFidelity.report_erasure, ActionFidelity.mismatches_spec.
Qed.

Theorem diagnose_faithful_iff (P : PGS.Parser N T) (P' : PGS.Parser N T)
  (READY : compare_tables = Ready P P')
  : lalr_faithful = true <-> snd diagnose = [].
Proof.
  unfold lalr_faithful. rewrite READY. rewrite <- Bool.not_false_iff_true, ActionFidelity.action_check_failure_witness.
  split.
  - intros NONE. destruct (snd diagnose) as [ | entry entries] eqn: REPORT; [reflexivity | ].
    contradiction NONE. exists entry.(ActionFidelity.cell_id).
    rewrite <- diagnose_mismatches with (READY := READY), REPORT. now left.
  - intros EMPTY (cell & MISMATCH). rewrite <- diagnose_mismatches with (READY := READY), EMPTY in MISMATCH. now destruct MISMATCH.
Qed.

Definition check_path (gamma : list Sigma) (cell : nat * T_aug T) : bool :=
  match compare_tables with
  | Ready P P' => ActionFidelity.check_mismatch P P' (LR1.core_map G) cell && Nat.eqb (LR1.state G gamma) (fst cell) && negb (Nat.eqb (fst cell) 0)
  | _ => false
  end.

Theorem check_path_spec (P : PGS.Parser N T) (P' : PGS.Parser N T) (gamma : list Sigma) (cell : nat * T_aug T)
  (READY : compare_tables = Ready P P')
  : check_path gamma cell = true <-> L.In cell (map ActionFidelity.cell_id (snd diagnose)) /\ LR0.reaches (LR1.machine G) (fst cell) gamma (LR1.machine G).(LR0.start_state).
Proof.
  assert (BUILD : PGS.build_LR1 G = inr P).
  { rewrite compare_tables_spec in READY. tauto. }
  obtain (GOOD & PRODUCTIVE & _) with BUILD by PGS.build_LR1_inr.
  unfold check_path. rewrite READY, !Bool.andb_true_iff, Nat.eqb_eq, Bool.negb_true_iff, Nat.eqb_neq.
  rewrite diagnose_mismatches with (READY := READY), LR1.reaches_state by assumption. tauto.
Qed.

Theorem lalr_faithful_sound (x : list T) (tau : raw_parse_tree N T)
  (FAITHFUL : lalr_faithful = true)
  : selected_parse_tree G x tau <-> lr1_selected_parse_tree G x tau.
Proof.
  unfold lalr_faithful in FAITHFUL.
  destruct compare_tables as [error | error | | P P'] eqn: READY; try discriminate.
  rewrite compare_tables_spec in READY. destruct READY as (BUILD & BUILD' & ALIGNED).
  rewrite <- build_LR1_selected_iff with (BUILD := BUILD).
  rewrite <- build_LALR_selected_iff with (BUILD := BUILD').
  rewrite <- !PGS.parsing_run_spec. symmetry.
  assert (CHECK : ActionFidelity.lalr_faithful P P' (LR1.core_map G) = true).
  { unfold ActionFidelity.lalr_faithful. now rewrite Bool.andb_true_iff, ActionFidelity.check_structure_spec. }
  exact (ActionFidelity.lalr_faithful_sound _ _ _ x tau CHECK).
Qed.

End GENERATED.

#[global] Arguments CanonicalFailure {N} {T} error.
#[global] Arguments MergedFailure {N} {T} error.
#[global] Arguments ProjectionFailure {N} {T}.
#[global] Arguments Ready {N} {T} P P'.

End GeneratedFidelity.
