Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Data.HsOrd.
Require Import PnV.Data.Automata.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.
Require Import PnV.System.AdvancedPGS.
Require Import PnV.System.PGSCheckpointExpected.
Require Import PnV.System.PGSCheckpointViability.
Require Import PnV.System.PGSCheckpointLanguage.

Import FactsAboutCFG.
Import PGSCheckpoint.

#[local] Infix "\in" := E.In : type_scope.

(** Runnable diagnostics.  The caller supplies the grammar, its prepared
    parser, and input.  Checkpoint reachability and trial termination are
    derived inside the function; no failure equation is a user argument. *)
Module PGSCheckpointDiagnostics.

Section DATA.

Context {N : Type} {T : Type}.

#[projections(primitive)]
Record SyntaxErrorInfo : Type :=
  mk_syntax_error_info
  { details : failure_info N T
  ; expected_tokens : list (T_aug T)
  } as info.

Definition forget_expected (result : SyntaxErrorInfo + raw_parse_tree N T) : failure_info N T + raw_parse_tree N T :=
  match result with
  | inl info => inl info.(details)
  | inr tau => inr tau
  end.

Definition erase_diagnostic (result : SyntaxErrorInfo + raw_parse_tree N T) : PGS.ParseError N T + raw_parse_tree N T :=
  erase_result (forget_expected result).

End DATA.

#[global] Arguments SyntaxErrorInfo : clear implicits.

Section DIAGNOSTICS.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Definition decorate (prepared : PGS.PreparedParser N T) (input : list T) (result : failure_info N T + raw_parse_tree N T) (RESULT : run_located prepared input = result) : SyntaxErrorInfo N T + raw_parse_tree N T :=
  match result as result' return run_located prepared input = result' -> SyntaxErrorInfo N T + raw_parse_tree N T with
  | inl info => fun FAILURE => inl (mk_syntax_error_info info (PGSCheckpointLanguage.expected_at_error G prepared input info FAILURE))
  | inr tau => fun _ => inr tau
  end RESULT.

Definition run_with_expected (prepared : PGS.PreparedParser N T) (input : list T) : SyntaxErrorInfo N T + raw_parse_tree N T :=
  decorate prepared input (run_located prepared input) eq_refl.

Corollary decorate_forget (prepared : PGS.PreparedParser N T) (input : list T) (result : failure_info N T + raw_parse_tree N T) (RESULT : run_located prepared input = result)
  : forget_expected (decorate prepared input result RESULT) = result.
Proof.
  destruct result; reflexivity.
Qed.

Corollary run_with_expected_forget (prepared : PGS.PreparedParser N T) (input : list T)
  : forget_expected (run_with_expected prepared input) = run_located prepared input.
Proof.
  unfold run_with_expected. apply decorate_forget.
Qed.

Corollary run_with_expected_erases (prepared : PGS.PreparedParser N T) (input : list T)
  : erase_diagnostic (run_with_expected prepared input) = PGS.run prepared input.
Proof.
  unfold erase_diagnostic. rewrite run_with_expected_forget. apply run_located_erases.
Qed.

Corollary run_with_expected_located (prepared : PGS.PreparedParser N T) (input : list T) (info : SyntaxErrorInfo N T)
  (FAILURE : run_with_expected prepared input = inl info)
  : run_located prepared input = inl info.(details).
Proof.
  now rewrite <- run_with_expected_forget, FAILURE.
Qed.

Lemma decorate_failure (prepared : PGS.PreparedParser N T) (input : list T) (result : failure_info N T + raw_parse_tree N T) (RESULT : run_located prepared input = result) (info : SyntaxErrorInfo N T)
  (FAILURE : decorate prepared input result RESULT = inl info)
  : exists FAIL : run_located prepared input = inl info.(details), info.(expected_tokens) = PGSCheckpointLanguage.expected_at_error G prepared input info.(details) FAIL.
Proof.
  destruct result as [info' | tau]; cbn [decorate] in FAILURE; [ | discriminate].
  injection FAILURE as <-. now exists RESULT.
Qed.

Lemma decorate_expected_sound (prepared : PGS.PreparedParser N T) (input : list T) (result : failure_info N T + raw_parse_tree N T) (RESULT : run_located prepared input = result) (info : SyntaxErrorInfo N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (FAILURE : decorate prepared input result RESULT = inl info)
  : (forall t : T, L.In (of_T t) info.(expected_tokens) -> PGSCheckpointViability.language_prefix G (L.firstn info.(details).(token_index) input ++ [t])) /\ (L.In EOF info.(expected_tokens) -> L.firstn info.(details).(token_index) input \in language G).
Proof.
  obtain (FAIL & ->) with FAILURE by decorate_failure.
  exact (PGSCheckpointLanguage.expected_sound G prepared input info.(details) BUILD FAIL).
Qed.

Theorem expected_report_sound (prepared : PGS.PreparedParser N T) (input : list T) (info : SyntaxErrorInfo N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (FAILURE : run_with_expected prepared input = inl info)
  : (forall t : T, L.In (of_T t) info.(expected_tokens) -> PGSCheckpointViability.language_prefix G (L.firstn info.(details).(token_index) input ++ [t])) /\ (L.In EOF info.(expected_tokens) -> L.firstn info.(details).(token_index) input \in language G).
Proof.
  unfold run_with_expected in FAILURE.
  eapply decorate_expected_sound; [exact BUILD | exact FAILURE].
Qed.

Lemma decorate_expected_exact (prepared : PGS.PreparedParser N T) (input : list T) (result : failure_info N T + raw_parse_tree N T) (RESULT : run_located prepared input = result) (info : SyntaxErrorInfo N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (UNIQUE : PGS.conflict_free G (LALR1.construct G))
  (FAILURE : decorate prepared input result RESULT = inl info)
  : (forall t : T, L.In (of_T t) info.(expected_tokens) <-> PGSCheckpointViability.language_prefix G (L.firstn info.(details).(token_index) input ++ [t])) /\ (L.In EOF info.(expected_tokens) <-> L.firstn info.(details).(token_index) input \in language G).
Proof.
  obtain (FAIL & ->) with FAILURE by decorate_failure.
  exact (PGSCheckpointLanguage.expected_exact G prepared input info.(details) BUILD UNIQUE FAIL).
Qed.

Theorem expected_report_exact (prepared : PGS.PreparedParser N T) (input : list T) (info : SyntaxErrorInfo N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (UNIQUE : PGS.conflict_free G (LALR1.construct G))
  (FAILURE : run_with_expected prepared input = inl info)
  : (forall t : T, L.In (of_T t) info.(expected_tokens) <-> PGSCheckpointViability.language_prefix G (L.firstn info.(details).(token_index) input ++ [t])) /\ (L.In EOF info.(expected_tokens) <-> L.firstn info.(details).(token_index) input \in language G).
Proof.
  unfold run_with_expected in FAILURE.
  eapply decorate_expected_exact; [exact BUILD | exact UNIQUE | exact FAILURE].
Qed.

Lemma priority_evaluation (P : PGS.Parser N T) (x : list T)
  (BUILD : PGS.build G = inr P)
  : x \in AdvancedPGS.priority_language G <-> (exists tau, SN.evaluates (PGS.run_step P) (PGS.run_initial P x) (inr tau)).
Proof.
  split.
  - intros [tau TREE SAFE]. exists tau. rewrite PGS.parsing_run_spec.
    rewrite AdvancedPGS.build_LALR_selected_iff with (BUILD := BUILD), AdvancedPGS.build_selected_priority_iff with (BUILD := BUILD).
    now split.
  - intros (tau & RUN). rewrite PGS.parsing_run_spec in RUN.
    rewrite AdvancedPGS.build_LALR_selected_iff with (BUILD := BUILD), AdvancedPGS.build_selected_priority_iff with (BUILD := BUILD) in RUN.
    destruct RUN as (TREE & SAFE). eapply AdvancedPGS.priority_language_intro; [exact TREE | exact SAFE].
Qed.

(** For a priority-resolved table every extension that can still win is
    reported, and EOF is exact for the selected language. A shift alone
    need not admit a successful continuation. *)
Theorem expected_priority (P : PGS.Parser N T) (NORMAL : PGS.initial_termination P) (x : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P x cp)
  (BUILD : PGS.build G = inr P)
  : let ts := expected P NORMAL x cp REACHABLE (terminal_symbols (G_aug G)) in (forall t, forall y, (x ++ t :: y) \in AdvancedPGS.priority_language G -> L.In (of_T t) ts) /\ (L.In EOF ts <-> x \in AdvancedPGS.priority_language G).
Proof.
  split.
  - intros t y LANGUAGE. rewrite priority_evaluation with (BUILD := BUILD) in LANGUAGE. destruct LANGUAGE as (tau & RUN).
    pose proof (REACHABLE (t :: y)) as STEPS. obtain REST with STEPS RUN by SN.evaluates_after_steps.
    obtain EXPECTED with REST by PGSCheckpointLanguage.accepted_implies_expected.
    rewrite expected_from_suffix in EXPECTED. rewrite expected_exact_operational. split; [ | exact EXPECTED].
    right. apply L.in_map. eapply PGSCheckpointLanguage.prefix_terminal_declared.
    eapply PGSCheckpointLanguage.checkpoint_terminal_sound; [exact BUILD | exact REACHABLE | exact EXPECTED].
  - pose proof (REACHABLE []) as STEPS. rewrite L.app_nil_r in STEPS.
    rewrite expected_exact_operational, priority_evaluation with (BUILD := BUILD). split.
    + intros (_ & EXPECTED). assert (EMPTY : (trial cp EOF).(PGS.runner_input) = []) by reflexivity.
      obtain (tau & RUN) with EXPECTED EMPTY by PGSCheckpointLanguage.expected_eof_run.
      exists tau. eapply SN.evaluates_before_steps; [exact STEPS | exact RUN].
    + intros (tau & RUN). split; [now left | ].
      obtain REST with STEPS RUN by SN.evaluates_after_steps.
      eapply PGSCheckpointLanguage.accepted_implies_expected. exact REST.
Qed.

Corollary expected_report_priority (prepared : PGS.PreparedParser N T) (input : list T) (info : SyntaxErrorInfo N T)
  (BUILD : PGS.build G = inr prepared.(PGS.prepared_table))
  (FAILURE : run_with_expected prepared input = inl info)
  : let x := L.firstn info.(details).(token_index) input in (forall t, forall y, (x ++ t :: y) \in AdvancedPGS.priority_language G -> L.In (of_T t) info.(expected_tokens)) /\ (L.In EOF info.(expected_tokens) <-> x \in AdvancedPGS.priority_language G).
Proof.
  unfold run_with_expected in FAILURE.
  obtain (FAIL & ->) with FAILURE by decorate_failure. now apply expected_priority.
Qed.

End DIAGNOSTICS.

End PGSCheckpointDiagnostics.
