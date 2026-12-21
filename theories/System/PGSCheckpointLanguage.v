Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.HsOrd.
Require Import PnV.Data.Automata.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.
Require Import PnV.System.PGSCheckpointExpected.
Require Import PnV.System.PGSCheckpointViability.

#[local] Infix "\in" := E.In : type_scope.

Module PGSCheckpointLanguage.

Import FactsAboutCFG.
Import PGSCheckpoint.
Import PGSCheckpointViability.

Section OPERATIONAL.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Context (P : PGS.Parser N T).

Lemma evaluates_success_expected (state : PGS.RunState N T) (result : PGS.ParseError N T + raw_parse_tree N T)
  (RUN : SN.evaluates (PGS.run_step P) state result)
  (SUCCESS : exists tau, result = inr tau)
  : expected_from P state.
Proof.
  revert SUCCESS. induction RUN as [state result STOP | state state' result STEP REST IH]; intros SUCCESS.
  - destruct SUCCESS as [tau ->]. eapply expected_accept. exact STOP.
  - pose proof STEP as PARSE. rewrite PGS.parsing_step_spec in PARSE.
    destruct PARSE.
    + eapply expected_shift; [exact STEP | ]. unfold shifted. simpl. rewrite Nat.ltb_lt. lia.
    + eapply expected_reduce; [exact STEP | reflexivity | ]. eapply IH. exact SUCCESS.
Qed.

Corollary accepted_implies_expected (state : PGS.RunState N T) (tau : raw_parse_tree N T)
  (RUN : SN.evaluates (PGS.run_step P) state (inr tau))
  : expected_from P state.
Proof.
  eapply evaluates_success_expected; [exact RUN | now exists tau].
Qed.

Lemma expected_terminal_path (state : PGS.RunState N T)
  (EXPECTED : expected_from P state)
  : forall t, state.(PGS.runner_input) = [t] -> exists state', rtc (SN.step_relation (PGS.run_step P)) state state' /\ state'.(PGS.runner_input) = [].
Proof.
  induction EXPECTED as [state state' STEP SHIFTED | state tau ACCEPT | state state' STEP SAME EXPECTED IH]; intros t INPUT.
  - pose proof STEP as PARSE. rewrite PGS.parsing_step_spec in PARSE.
    destruct PARSE.
    + simpl in INPUT. injection INPUT as <- <-.
      eexists. split.
      * econs 2; [econs 1 | exact STEP].
      * reflexivity.
    + unfold shifted in SHIFTED. simpl in SHIFTED. rewrite Nat.ltb_irrefl in SHIFTED. discriminate.
  - rewrite PGS.parsing_accept_spec in ACCEPT. destruct ACCEPT. discriminate INPUT.
  - assert (INPUT' : state'.(PGS.runner_input) = [t]) by now rewrite SAME.
    obtain (state'' & STEPS & EMPTY) with INPUT' by IH.
    exists state''. split; [ | exact EMPTY].
    eapply rtc_cons; [exact STEP | exact STEPS].
Qed.

Lemma expected_eof_run (state : PGS.RunState N T)
  (EXPECTED : expected_from P state)
  (EMPTY : state.(PGS.runner_input) = [])
  : exists tau, SN.evaluates (PGS.run_step P) state (inr tau).
Proof.
  revert EMPTY. induction EXPECTED as [state state' STEP SHIFTED | state tau ACCEPT | state state' STEP SAME EXPECTED IH]; intros EMPTY.
  - unfold shifted in SHIFTED. rewrite Nat.ltb_lt in SHIFTED. rewrite EMPTY in SHIFTED. simpl in SHIFTED. lia.
  - exists tau. eapply SN.evaluates_stop. exact ACCEPT.
  - assert (EMPTY' : state'.(PGS.runner_input) = []) by now rewrite SAME.
    obtain (tau & RUN) with EMPTY' by IH.
    exists tau. eapply SN.evaluates_next; [exact STEP | exact RUN].
Qed.

Lemma expected_after_reduction (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (REDUCTION : reduction P state state')
  (EXPECTED : expected_from P state)
  : expected_from P state'.
Proof.
  destruct REDUCTION as [STEP SAME].
  destruct EXPECTED as [state state'' STEP' SHIFTED | state tau ACCEPT | state state'' STEP' SAME' REST].
  - rewrite STEP in STEP'. injection STEP' as <-.
    unfold shifted in SHIFTED. rewrite SAME, Nat.ltb_irrefl in SHIFTED. discriminate.
  - congruence.
  - rewrite STEP in STEP'. injection STEP' as <-. exact REST.
Qed.

Lemma expected_after_reductions (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEPS : rtc (reduction P) state state')
  (EXPECTED : expected_from P state)
  : expected_from P state'.
Proof.
  induction STEPS as [ | state' state'' STEPS IH STEP].
  - exact EXPECTED.
  - eapply expected_after_reduction; [exact STEP | exact IH].
Qed.

Corollary failure_not_expected (state : PGS.RunState N T) (error : PGS.ParseError N T)
  (FAILURE : PGS.run_step P state = inr (inl error))
  : ~ expected_from P state.
Proof.
  intros EXPECTED. destruct EXPECTED; congruence.
Qed.

End OPERATIONAL.

Section GRAMMAR.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : PGS.Parser N T) (BUILD : PGS.build G = inr P).

Lemma checkpoint_terminal_sound (prefix : list T) (cp : checkpoint N T) (t : T)
  (REACHABLE : checkpoint_reachable P prefix cp)
  (EXPECTED : expected_from P (trial cp (of_T t)))
  : language_prefix G (prefix ++ [t]).
Proof.
  assert (INPUT : (trial cp (of_T t)).(PGS.runner_input) = [t]) by reflexivity.
  obtain (state & PATH & EMPTY) with EXPECTED INPUT by expected_terminal_path.
  assert (STEPS : rtc (SN.step_relation (PGS.run_step P)) (PGS.run_initial P (prefix ++ [t])) state).
  { eapply rtc_trans; [exact (REACHABLE [t]) | exact PATH]. }
  obtain [STACK YIELD] with BUILD STEPS by PGS.grammar_run_steps.
  rewrite EMPTY in YIELD. simpl in YIELD. rewrite L.app_nil_r in YIELD.
  eapply built_grammar_stack_language_prefix; [exact BUILD | exact STACK | exact YIELD].
Qed.

Lemma checkpoint_eof_sound (prefix : list T) (cp : checkpoint N T)
  (REACHABLE : checkpoint_reachable P prefix cp)
  (EXPECTED : expected_from P (trial cp EOF))
  : prefix \in language G.
Proof.
  assert (EMPTY : (trial cp EOF).(PGS.runner_input) = []) by reflexivity.
  obtain (tau & RUN) with EXPECTED EMPTY by expected_eof_run.
  pose proof (REACHABLE []) as STEPS. rewrite L.app_nil_r in STEPS.
  obtain VALID with BUILD STEPS by PGS.grammar_run_steps.
  rewrite PGS.parsing_run_spec in RUN.
  obtain (TREE & ROOT & YIELD) with BUILD VALID RUN by PGS.grammar_parsing_run.
  obtain (GOOD & _) with BUILD by PGS.build_inr.
  eapply parse_tree_language; [exact GOOD | ]. econs; eassumption.
Qed.

Lemma checkpoint_prefix (prefix : list T) (cp : checkpoint N T)
  (REACHABLE : checkpoint_reachable P prefix cp)
  : language_prefix G prefix.
Proof.
  pose proof (REACHABLE []) as STEPS. rewrite L.app_nil_r in STEPS.
  obtain [STACK YIELD] with BUILD STEPS by PGS.grammar_run_steps.
  simpl in YIELD. rewrite L.app_nil_r in YIELD.
  eapply built_grammar_stack_language_prefix; [exact BUILD | exact STACK | exact YIELD].
Qed.

Theorem expected_checkpoint_sound (TERMINATES : PGS.initial_termination P) (prefix : list T) (cp : checkpoint N T)
  (REACHABLE : checkpoint_reachable P prefix cp)
  : (forall t : T, L.In (of_T t) (expected P TERMINATES prefix cp REACHABLE (terminal_symbols (G_aug G))) -> language_prefix G (prefix ++ [t])) /\ (L.In EOF (expected P TERMINATES prefix cp REACHABLE (terminal_symbols (G_aug G))) -> prefix \in language G).
Proof.
  split.
  - intros t IN. rewrite expected_exact_operational in IN. destruct IN as [_ EXPECTED].
    eapply checkpoint_terminal_sound; [exact REACHABLE | exact EXPECTED].
  - intros IN. rewrite expected_exact_operational in IN. destruct IN as [_ EXPECTED].
    eapply checkpoint_eof_sound; [exact REACHABLE | exact EXPECTED].
Qed.

Context (UNIQUE : PGS.conflict_free G (LALR1.construct G)).

Lemma checkpoint_terminal_complete (prefix : list T) (cp : checkpoint N T) (t : T)
  (REACHABLE : checkpoint_reachable P prefix cp)
  (PREFIX : language_prefix G (prefix ++ [t]))
  : expected_from P (trial cp (of_T t)).
Proof.
  destruct PREFIX as [suffix LANGUAGE].
  rewrite <- L.app_assoc in LANGUAGE. simpl in LANGUAGE.
  obtain (tau & TREE) with LANGUAGE by language_parse_tree.
  obtain RUN with BUILD UNIQUE TREE by PGS.build_parsing_complete.
  rewrite <- PGS.parsing_run_spec in RUN.
  pose proof (REACHABLE (t :: suffix)) as STEPS.
  obtain REST with STEPS RUN by SN.evaluates_after_steps.
  obtain EXPECTED with REST by accepted_implies_expected.
  rewrite expected_from_suffix in EXPECTED. exact EXPECTED.
Qed.

Lemma checkpoint_eof_complete (prefix : list T) (cp : checkpoint N T)
  (REACHABLE : checkpoint_reachable P prefix cp)
  (LANGUAGE : prefix \in language G)
  : expected_from P (trial cp EOF).
Proof.
  obtain (tau & TREE) with LANGUAGE by language_parse_tree.
  obtain RUN with BUILD UNIQUE TREE by PGS.build_parsing_complete.
  rewrite <- PGS.parsing_run_spec in RUN.
  pose proof (REACHABLE []) as STEPS. rewrite L.app_nil_r in STEPS.
  obtain REST with STEPS RUN by SN.evaluates_after_steps.
  eapply accepted_implies_expected. exact REST.
Qed.

Theorem checkpoint_language_exact (prefix : list T) (cp : checkpoint N T)
  (REACHABLE : checkpoint_reachable P prefix cp)
  : (forall t : T, expected_from P (trial cp (of_T t)) <-> language_prefix G (prefix ++ [t])) /\ (expected_from P (trial cp EOF) <-> prefix \in language G).
Proof.
  split.
  - intros t. split.
    + eapply checkpoint_terminal_sound. exact REACHABLE.
    + eapply checkpoint_terminal_complete. exact REACHABLE.
  - split.
    + eapply checkpoint_eof_sound. exact REACHABLE.
    + eapply checkpoint_eof_complete. exact REACHABLE.
Qed.

Lemma prefix_terminal_declared (prefix : list T) (t : T)
  (PREFIX : language_prefix G (prefix ++ [t]))
  : L.In t G.(CFG.terminal_symbols).
Proof.
  destruct PREFIX as (suffix & DECLARED & DERIVES).
  rewrite L.Forall_forall in DECLARED. eapply DECLARED.
  rewrite !L.in_app_iff. left. right. now left.
Qed.

Theorem expected_checkpoint_exact (TERMINATES : PGS.initial_termination P) (prefix : list T) (cp : checkpoint N T)
  (REACHABLE : checkpoint_reachable P prefix cp)
  : (forall t : T, L.In (of_T t) (expected P TERMINATES prefix cp REACHABLE (terminal_symbols (G_aug G))) <-> language_prefix G (prefix ++ [t])) /\ (L.In EOF (expected P TERMINATES prefix cp REACHABLE (terminal_symbols (G_aug G))) <-> prefix \in language G).
Proof.
  split.
  - intros t. rewrite expected_exact_operational. split.
    + intros [_ EXPECTED]. eapply checkpoint_terminal_sound; [exact REACHABLE | exact EXPECTED].
    + intros PREFIX. split.
      * right. eapply L.in_map. eapply prefix_terminal_declared. exact PREFIX.
      * eapply checkpoint_terminal_complete; [exact REACHABLE | exact PREFIX].
  - rewrite expected_exact_operational. split.
    + intros [_ EXPECTED]. eapply checkpoint_eof_sound; [exact REACHABLE | exact EXPECTED].
    + intros LANGUAGE. split; [now left | ].
      eapply checkpoint_eof_complete; [exact REACHABLE | exact LANGUAGE].
Qed.

Theorem failure_boundary (input : list T) (info : failure_info N T)
  (INVARIANT : failure_invariant P input info)
  : exists prefix, exists suffix, input = prefix ++ suffix /\ info.(token_index) = length prefix /\ language_prefix G prefix /\ match suffix with [] => ~ prefix \in language G | t :: _ => ~ language_prefix G (prefix ++ [t]) end.
Proof.
  destruct INVARIANT as [prefix suffix DECOMPOSE INPUT COUNT REACHABLE PENDING FAILURE].
  assert (REJECT : ~ expected_from P (resume info.(failure_checkpoint) suffix)).
  { intros EXPECTED.
    obtain EXPECTED' with PENDING EXPECTED by expected_after_reductions.
    eapply failure_not_expected with (P := P); [exact FAILURE | exact EXPECTED'].
  }
  exists prefix, suffix. splits; [exact DECOMPOSE | exact COUNT | | ].
  - eapply checkpoint_prefix. exact REACHABLE.
  - destruct suffix as [ | t suffix].
    + intros LANGUAGE. apply REJECT.
      eapply checkpoint_eof_complete; [exact REACHABLE | exact LANGUAGE].
    + intros PREFIX. apply REJECT. rewrite expected_from_suffix.
      eapply checkpoint_terminal_complete; [exact REACHABLE | exact PREFIX].
Qed.

End GRAMMAR.

Section PREPARED.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Definition expected_at_error (prepared : PGS.PreparedParser N T) (input : list T) (info : failure_info N T) (FAIL : run_located prepared input = inl info) : list (T_aug T) :=
  expected prepared.(PGS.prepared_table) prepared.(PGS.prepared_termination) (L.firstn info.(token_index) input) info.(failure_checkpoint) (run_located_checkpoint_reachable prepared input info FAIL) (terminal_symbols (G_aug G)).

Theorem expected_sound (prepared : PGS.PreparedParser N T) (input : list T) (info : failure_info N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (FAIL : run_located prepared input = inl info)
  : (forall t : T, L.In (of_T t) (expected_at_error prepared input info FAIL) -> language_prefix G (L.firstn info.(token_index) input ++ [t])) /\ (L.In EOF (expected_at_error prepared input info FAIL) -> L.firstn info.(token_index) input \in language G).
Proof.
  unfold expected_at_error.
  eapply expected_checkpoint_sound. exact BUILD.
Qed.

Theorem expected_exact (prepared : PGS.PreparedParser N T) (input : list T) (info : failure_info N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (UNIQUE : PGS.conflict_free G (LALR1.construct G))
  (FAIL : run_located prepared input = inl info)
  : (forall t : T, L.In (of_T t) (expected_at_error prepared input info FAIL) <-> language_prefix G (L.firstn info.(token_index) input ++ [t])) /\ (L.In EOF (expected_at_error prepared input info FAIL) <-> L.firstn info.(token_index) input \in language G).
Proof.
  unfold expected_at_error.
  eapply expected_checkpoint_exact; [exact BUILD | exact UNIQUE].
Qed.

Theorem syntax_error_viable (prepared : PGS.PreparedParser N T) (input : list T) (info : failure_info N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (FAIL : run_located prepared input = inl info)
  : language_prefix G (L.firstn info.(token_index) input).
Proof.
  obtain REACHABLE with FAIL by run_located_checkpoint_reachable.
  eapply checkpoint_prefix; [exact BUILD | exact REACHABLE].
Qed.

Theorem syntax_error_earliest (prepared : PGS.PreparedParser N T) (input : list T) (info : failure_info N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (UNIQUE : PGS.conflict_free G (LALR1.construct G))
  (FAIL : run_located prepared input = inl info)
  : language_prefix G (L.firstn info.(token_index) input) /\ match L.nth_error input info.(token_index) with Some t => ~ language_prefix G (L.firstn (S info.(token_index)) input) | None => info.(token_index) = length input /\ ~ input \in language G end.
Proof.
  obtain INVARIANT with FAIL by run_located_table_failure.
  obtain (prefix & suffix & DECOMPOSE & COUNT & PREFIX & BAD) with BUILD UNIQUE INVARIANT by failure_boundary.
  rewrite COUNT, DECOMPOSE.
  assert (FIRST : L.firstn (length prefix) (prefix ++ suffix) = prefix).
  { rewrite L.firstn_app, L.firstn_all, Nat.sub_diag. simpl. now rewrite L.app_nil_r. }
  rewrite FIRST. split; [exact PREFIX | ].
  rewrite L.nth_error_app2 by lia. rewrite Nat.sub_diag.
  destruct suffix as [ | t suffix].
  - simpl. rewrite L.app_nil_r. split; [reflexivity | exact BAD].
  - change (~ language_prefix G (L.firstn (S (length prefix)) (prefix ++ t :: suffix))).
    rewrite L.firstn_app, L.firstn_all2 by lia.
    replace (S (length prefix) - length prefix) with 1 by lia.
    exact BAD.
Qed.

End PREPARED.

End PGSCheckpointLanguage.
