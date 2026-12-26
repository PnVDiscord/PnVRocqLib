Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.HsOrd.
Require Import PnV.Data.Automata.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.
Require Import PnV.System.AdvancedPGS.
Require Import PnV.System.PGSCheckpointExpected.
Require Import PnV.System.PGSCheckpointViability.
Require Import PnV.System.PGSCheckpointDiagnostics.
Require Import PnV.System.FrontendFeedback.

Module PGSExpectedCheckpointExamples.

Import FactsAboutCFG.

#[local] Infix "\in" := E.In : type_scope.
#[local] Existing Instance HsOrd_implies_EqDec | 0.
#[local] Abbreviation Sigma := (N_aug nat + T_aug nat)%type.

(** Nonterminals 0, 1, 2 denote S, A, B. Terminals 0 through 6 denote
    a, b, c, d, e, f, g. All priorities are absent. *)
Definition rules : list (nat * list (nat + nat)) :=
  [ (0, [inr 0; inl 1; inr 3])
  ; (0, [inr 1; inl 1; inr 4])
  ; (0, [inr 0; inl 2; inr 5])
  ; (0, [inr 1; inl 2; inr 6])
  ; (1, [inr 2])
  ; (2, [inr 2])
  ].

Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1; 2] [0; 1; 2; 3; 4; 5; 6] rules 0 (fun _ => None) (fun _ => None).

Definition tm (t : nat) : Sigma :=
  inr (of_T t).

Definition ac : list Sigma :=
  [tm 0; tm 2].

Definition bc : list Sigma :=
  [tm 1; tm 2].

Corollary grammar_well_formed
  : isCFG G.
Proof.
  pose proof (PGS.check_CFG_spec G) as GOOD. rewrite <- GOOD. reflexivity.
Qed.

Corollary grammar_productive
  : isAllProductive G.
Proof.
  pose proof (PGS.find_unproductive_None G grammar_well_formed) as PRODUCTIVE.
  rewrite <- PRODUCTIVE. vm_compute. reflexivity.
Qed.

(** ALPS uses the augmented rule S' -> S EOF. Its post-EOF target adds one
    state to the conventional 13-state table for the rule S' -> S. *)
Example alps_state_count
  : length (LALR1.construct G).(LALR1.lr0).(LR0.states) = 14.
Proof.
  vm_compute. reflexivity.
Qed.

Example ordinary_state_count
  : length (L.filter (fun q => negb (Nat.eqb q (LALR1.construct G).(LALR1.lr0).(LR0.final_state))) (LALR1.construct G).(LALR1.lr0).(LR0.states)) = 13.
Proof.
  vm_compute. reflexivity.
Qed.

Definition candidate_count_ok : bool :=
  L.forallb (fun q => L.forallb (fun t => Nat.leb (length (PGS.candidates G (LALR1.construct G) q t)) 1) (terminal_symbols (G_aug G))) (LALR1.construct G).(LALR1.lr0).(LR0.states).

Example candidate_count_ok_true
  : candidate_count_ok = true.
Proof.
  vm_compute. reflexivity.
Qed.

Section CONFLICT_FREE.

#[local] Opaque LR0.item_discovery.

Lemma grammar_conflict_free
  : PGS.conflict_free G (LALR1.construct G).
Proof.
  intros q t a a' CANDIDATE CANDIDATE'.
  obtain [STATE TERMINAL] with CANDIDATE by PGS.candidate_inside.
  pose proof candidate_count_ok_true as COUNT. unfold candidate_count_ok in COUNT.
  rewrite L.forallb_forall in COUNT. obtain ROW with STATE by COUNT.
  rewrite L.forallb_forall in ROW. obtain SIZE with TERMINAL by ROW.
  rewrite Nat.leb_le in SIZE.
  pose proof (PGS.candidates_spec G (LALR1.construct G) q t a) as MEMBER.
  pose proof (PGS.candidates_spec G (LALR1.construct G) q t a') as MEMBER'.
  rewrite <- MEMBER in CANDIDATE. rewrite <- MEMBER' in CANDIDATE'.
  clear STATE TERMINAL COUNT ROW MEMBER MEMBER'.
  destruct (PGS.candidates G (LALR1.construct G) q t) as [ | a'' [ | a''' actions]]; simpl in SIZE, CANDIDATE, CANDIDATE'; try lia; intuition congruence.
Qed.

End CONFLICT_FREE.

Corollary grammar_isLALR1
  : AdvancedPGS.isLALR1 G.
Proof.
  exact (proj2 (AdvancedPGS.grammar_LALR1_iff_conflict_free G grammar_well_formed grammar_productive) grammar_conflict_free).
Qed.

(** This constant is obtained by evaluating the actual generator. Its
    provenance is checked again by [table_generated]. *)
Definition table : PGS.Parser nat nat :=
  Eval vm_compute in either (fun _ => PGS.mk 0 [] []) id (PGS.build G).

Example table_generated
  : PGS.build G = inr table.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary table_termination
  : PGS.termination_condition table.
Proof.
  exact (AdvancedPGS.generated_termination_condition G table table_generated grammar_conflict_free).
Qed.

Corollary prepared_exists
  : exists prepared : PGS.PreparedParser nat nat, PGS.build_prepared G = inr prepared.
Proof.
  exact (AdvancedPGS.build_prepared_conflict_free G grammar_well_formed grammar_productive grammar_conflict_free).
Qed.

Definition parse : list nat -> PGS.ParseError nat nat + raw_parse_tree nat nat :=
  PGS.run_with_termination table table_termination.

(** This nonrecursive helper extracts the intermediate configurations for
    the four separately checked transition equations below. *)
Definition trace_next (state : PGS.RunState nat nat) : PGS.RunState nat nat :=
  either id (fun _ => state) (PGS.run_step table state).

Definition initial_ace : PGS.RunState nat nat :=
  PGS.run_initial table [0; 2; 4].

Definition after_a : PGS.RunState nat nat :=
  Eval vm_compute in trace_next initial_ace.

Definition checkpoint_ac : PGS.RunState nat nat :=
  Eval vm_compute in trace_next after_a.

Definition failure_ace : PGS.RunState nat nat :=
  Eval vm_compute in trace_next checkpoint_ac.

Example ace_state_numbers
  : (initial_ace.(PGS.runner_state), after_a.(PGS.runner_state), checkpoint_ac.(PGS.runner_state), failure_ace.(PGS.runner_state)) = (1, 4, 14, 5).
Proof.
  reflexivity.
Qed.

Example ace_shift_a
  : PGS.run_step table initial_ace = inl after_a.
Proof.
  vm_compute. reflexivity.
Qed.

Example ace_shift_c
  : PGS.run_step table after_a = inl checkpoint_ac.
Proof.
  vm_compute. reflexivity.
Qed.

Example ace_wrong_reduction_action
  : PGS.action_at table checkpoint_ac.(PGS.runner_state) (of_T 4) = Some (PGS.Reduce (of_N 1) [tm 2]).
Proof.
  vm_compute. reflexivity.
Qed.

Example ace_wrong_reduction_step
  : PGS.run_step table checkpoint_ac = inl failure_ace.
Proof.
  vm_compute. reflexivity.
Qed.

Example ace_unexpected_token
  : PGS.run_step table failure_ace = inr (inl (PGS.UnexpectedToken failure_ace.(PGS.runner_state) (of_T 4))).
Proof.
  vm_compute. reflexivity.
Qed.

Example reduction_preserves_input
  : checkpoint_ac.(PGS.runner_input) = [4] /\ failure_ace.(PGS.runner_input) = [4].
Proof.
  vm_compute. split; reflexivity.
Qed.

Example rejects_ace
  : parse [0; 2; 4] = inl (PGS.UnexpectedToken failure_ace.(PGS.runner_state) (of_T 4)).
Proof.
  vm_compute. reflexivity.
Qed.

Example checkpoint_action_row
  : L.map (PGS.action_at table checkpoint_ac.(PGS.runner_state)) [of_T 3; of_T 4; of_T 5; of_T 6] = [Some (PGS.Reduce (of_N 1) [tm 2]); Some (PGS.Reduce (of_N 1) [tm 2]); Some (PGS.Reduce (of_N 2) [tm 2]); Some (PGS.Reduce (of_N 2) [tm 2])].
Proof.
  vm_compute. reflexivity.
Qed.

Definition mk_tree (t : nat) (A : nat) (t' : nat) : raw_parse_tree nat nat :=
  PtNode (of_N 0) [PtLeaf (of_T t); PtNode (of_N A) [PtLeaf (of_T 2)]; PtLeaf (of_T t')].

Definition tau_acd : raw_parse_tree nat nat :=
  mk_tree 0 1 3.

Definition tau_bce : raw_parse_tree nat nat :=
  mk_tree 1 1 4.

Definition tau_acf : raw_parse_tree nat nat :=
  mk_tree 0 2 5.

Definition tau_bcg : raw_parse_tree nat nat :=
  mk_tree 1 2 6.

Example accepts_acd
  : parse [0; 2; 3] = inr tau_acd.
Proof.
  vm_compute. reflexivity.
Qed.

Example accepts_bce
  : parse [1; 2; 4] = inr tau_bce.
Proof.
  vm_compute. reflexivity.
Qed.

Example accepts_acf
  : parse [0; 2; 5] = inr tau_acf.
Proof.
  vm_compute. reflexivity.
Qed.

Example accepts_bcg
  : parse [1; 2; 6] = inr tau_bcg.
Proof.
  vm_compute. reflexivity.
Qed.

Lemma prepared_parse (prepared : PGS.PreparedParser nat nat) (x : list nat)
  (BUILT : PGS.build_prepared G = inr prepared)
  : PGS.run prepared x = parse x.
Proof.
  obtain BUILD with BUILT by PGS.build_prepared_table.
  rewrite table_generated in BUILD. injection BUILD as TABLE.
  rewrite PGS.run_operational_spec, <- TABLE.
  unfold parse. rewrite <- PGS.run_with_termination_operational. reflexivity.
Qed.

Lemma core_items (I : LR0Item.t)
  : (LR0Item.valid_prefix G ac I <-> (I = (5, 1) \/ I = (6, 1))) /\ (LR0Item.valid_prefix G bc I <-> (I = (5, 1) \/ I = (6, 1))).
Proof.
  pose proof (LR0Item.goto_word_valid_prefix_iff G ac I grammar_well_formed grammar_productive) as AC.
  pose proof (LR0Item.goto_word_valid_prefix_iff G bc I grammar_well_formed grammar_productive) as BC.
  rewrite <- AC, <- BC. vm_compute. intuition congruence.
Qed.

Corollary ac_bc_same_core
  : AdvancedPGS.same_core G ac bc.
Proof.
  intros I. destruct (core_items I) as [AC BC]. now rewrite AC, BC.
Qed.

Lemma _inner_reduction (t : nat) (A : nat) (t' : nat)
  (RULE : L.In (of_N 0, [tm t; inl (of_N A); tm t']) (production_rules (G_aug G)))
  (REDUCE : L.In (of_N A, [tm 2]) (production_rules (G_aug G)))
  : lr1_reduction G [tm t; tm 2] (of_T t') (of_N A) [tm 2].
Proof.
  destruct (G_aug_isCFG G grammar_well_formed) as [_ RULES].
  obtain [_ SYMBOLS] with RULE by RULES. rewrite !L.Forall_cons_iff in SYMBOLS.
  destruct SYMBOLS as (PREFIX & _ & LOOKAHEAD & _). rewrite in_vocabulary_iff in LOOKAHEAD.
  eapply lr1_reduction_intro with (alpha := [tm t]) (z := [EOF]); [exact REDUCE | discriminate | | | reflexivity | ].
  - econs; [exact PREFIX | econs].
  - econs; [exact LOOKAHEAD | ]. econs; [now left | econs].
  - exact (rm_derives_start_production G [tm t; inl (of_N A); tm t'] RULE).
Qed.

Corollary lr1_reductions_ac
  : lr1_reduction G ac (of_T 3) (of_N 1) [tm 2] /\ lr1_reduction G ac (of_T 5) (of_N 2) [tm 2].
Proof.
  split; eapply _inner_reduction; simpl; tauto.
Qed.

Corollary lr1_reductions_bc
  : lr1_reduction G bc (of_T 4) (of_N 1) [tm 2] /\ lr1_reduction G bc (of_T 6) (of_N 2) [tm 2].
Proof.
  split; eapply _inner_reduction; simpl; tauto.
Qed.

Corollary merged_candidate_ac_e
  : AdvancedPGS.grammar_candidate G ac (of_T 4) (AdvancedPGS.GrammarReduce (of_N 1) [tm 2]).
Proof.
  eapply AdvancedPGS.lr1_reduction_same_core_candidate; [exact ac_bc_same_core | exact (proj1 lr1_reductions_bc)].
Qed.

Lemma _middle_children (A : nat) (taus : raw_parse_forest nat nat)
  (MIDDLE : A = 1 \/ A = 2)
  (VALID : tree_valid G (PtNode (of_N A) taus))
  : taus = [PtLeaf (of_T 2)].
Proof.
  inv VALID. destruct MIDDLE as [-> | ->]; enumerate_membership RULE.
  all: destruct taus as [ | tau [ | tau' taus]]; try discriminate.
  all: destruct tau; simpl in *; congruence.
Qed.

Lemma _start_children (taus : raw_parse_forest nat nat) (t : nat) (A : nat) (t' : nat)
  (ROOTS : [tm t; inl (of_N A); tm t'] = forest_roots taus)
  (CHILDREN : forest_valid G taus)
  (MIDDLE : A = 1 \/ A = 2)
  : PtNode (of_N 0) taus = mk_tree t A t'.
Proof.
  destruct taus as [ | tau [ | tau' [ | tau'' [ | tau''' taus]]]]; try discriminate.
  destruct tau as [t'' | B taus], tau' as [t''' | B' taus'], tau'' as [t'''' | B'' taus'']; try discriminate.
  simpl in ROOTS. injection ROOTS as <- <- <-.
  rewrite forest_valid_forall, L.Forall_cons_iff in CHILDREN. destruct CHILDREN as [_ CHILDREN].
  rewrite L.Forall_cons_iff in CHILDREN. destruct CHILDREN as [VALID _].
  now rewrite _middle_children with (MIDDLE := MIDDLE) (VALID := VALID).
Qed.

Corollary _tree_yield (x : list nat) (t : nat) (A : nat) (t' : nat)
  (YIELD : yield (mk_tree t A t') = map of_T x)
  : x = [t; 2; t'].
Proof.
  eapply L.list_map_inj with (f := of_T); [congruence | exact (eq_sym YIELD)].
Qed.

Definition cfg_parses : list (list nat * raw_parse_tree nat nat) :=
  [ ([0; 2; 3], tau_acd)
  ; ([1; 2; 4], tau_bce)
  ; ([0; 2; 5], tau_acf)
  ; ([1; 2; 6], tau_bcg)
  ].

Theorem cfg_parse_tree_iff (x : list nat) (tau : raw_parse_tree nat nat)
  : parse_tree G x tau <-> L.In (x, tau) cfg_parses.
Proof.
  split.
  - intros [VALID ROOT YIELD]. destruct tau as [t | A taus]; [discriminate | ].
    simpl in ROOT. injection ROOT as ->. inv VALID. enumerate_membership RULE.
    all: erewrite _start_children with (CHILDREN := CHILDREN) in YIELD |- * by eauto.
    all: obtain -> with YIELD by _tree_yield; simpl; tauto.
  - intros IN. enumerate_membership IN; econs; try reflexivity; repeat first [eapply tree_valid_node | eapply tree_valid_leaf | eapply forest_valid_cons | eapply forest_valid_nil]; simpl; tauto.
Qed.

Corollary cfg_language_iff (x : list nat)
  : x \in language G <-> L.In x (map fst cfg_parses).
Proof.
  rewrite <- parse_tree_language_iff by exact grammar_well_formed. rewrite L.in_map_iff. split.
  - intros (tau & TREE). exists (x, tau). rewrite <- cfg_parse_tree_iff. now split.
  - intros ([x' tau] & <- & IN). exists tau. now rewrite cfg_parse_tree_iff.
Qed.

Theorem language_prefix_ac (t : nat)
  : PGSCheckpointViability.language_prefix G [0; 2; t] <-> (t = 3 \/ t = 5).
Proof.
  split.
  - intros [z WORD]. rewrite cfg_language_iff in WORD.
    simpl in WORD. repeat destruct WORD as [WORD | WORD]; try contradiction; inv WORD; auto.
  - intros [-> | ->]; eapply PGSCheckpointViability.language_prefix_intro with (z := []); rewrite cfg_language_iff; simpl; tauto.
Qed.

Corollary ac_is_not_complete
  : ~ [0; 2] \in language G.
Proof.
  rewrite cfg_language_iff. simpl. intuition discriminate.
Qed.

(** The numerical constructor expansion accelerates proof reduction. The
    proved [table_termination] remains its fallback, so this is not fuel. *)
Definition probe_at (state : PGS.RunState nat nat) (t : T_aug nat) : bool :=
  PGSCheckpoint.probe table (PGSCheckpoint.trial (PGSCheckpoint.save state) t) (SN.sn_intro_generator 10 (PGS.run_step_hasSN table table_termination) (PGSCheckpoint.trial (PGSCheckpoint.save state) t)).

Definition expected_at (state : PGS.RunState nat nat) : list (T_aug nat) :=
  L.filter (probe_at state) (terminal_symbols (G_aug G)).

Example expected_at_failure
  : expected_at failure_ace = [of_T 3].
Proof.
  vm_compute. reflexivity.
Qed.

Example expected_at_checkpoint
  : expected_at checkpoint_ac = [of_T 3; of_T 5].
Proof.
  vm_compute. reflexivity.
Qed.

Lemma checkpoint_ac_reachable
  : PGSCheckpoint.checkpoint_reachable table [0; 2] (PGSCheckpoint.save checkpoint_ac).
Proof.
  intros suffix.
  eapply rtc_step with (y := PGSCheckpoint.resume (PGSCheckpoint.save after_a) (2 :: suffix)).
  - eapply rtc_step with (y := PGS.run_initial table ([0; 2] ++ suffix)); [econs 1 | reflexivity].
  - reflexivity.
Qed.

Definition initial_termination : PGS.initial_termination table :=
  PGS.initial_termination_of_condition table table_termination.

(** The reachability certificate above is deliberately opaque. This tests
    the executable public API, including its certificate handling. *)
Definition checkpoint_expected : list (T_aug nat) :=
  PGSCheckpoint.expected table initial_termination [0; 2] (PGSCheckpoint.save checkpoint_ac) checkpoint_ac_reachable (terminal_symbols (G_aug G)).

Example checkpoint_expected_computes
  : checkpoint_expected = [of_T 3; of_T 5].
Proof.
  vm_compute. reflexivity.
Qed.

Definition info_ace : PGSCheckpoint.failure_info nat nat :=
  PGSCheckpoint.mk_failure_info (PGS.UnexpectedToken failure_ace.(PGS.runner_state) (of_T 4)) failure_ace (PGSCheckpoint.save checkpoint_ac) 2.

Example located_ace_computes
  : PGSCheckpoint.run_located_table table initial_termination [0; 2; 4] = inl info_ace.
Proof.
  vm_compute. reflexivity.
Qed.

Lemma prepared_located_ace (prepared : PGS.PreparedParser nat nat)
  (BUILT : PGS.build_prepared G = inr prepared)
  : PGSCheckpoint.run_located prepared [0; 2; 4] = inl info_ace.
Proof.
  destruct prepared as [P runtime GENERATED NORMAL].
  assert (TABLE : P = table).
  { obtain BUILD with BUILT by PGS.build_prepared_table.
    change (PGS.build G = inr P) in BUILD. rewrite table_generated in BUILD.
    now injection BUILD.
  }
  subst P. change (PGSCheckpoint.run_located_table table NORMAL [0; 2; 4] = inl info_ace).
  rewrite <- located_ace_computes. unfold PGSCheckpoint.run_located_table.
  eapply SN.run_pirrel.
Qed.

(** This entry point invokes the actual ALPS prepared-parser builder. No
    manually supplied table or termination certificate is its argument. *)
Definition diagnostic (x : list nat) : option (PGSCheckpointDiagnostics.SyntaxErrorInfo nat nat + raw_parse_tree nat nat) :=
  either (fun _ => None) (fun prepared => Some (PGSCheckpointDiagnostics.run_with_expected G prepared x)) (PGS.build_prepared G).

Example diagnostic_ace_computes
  : diagnostic [0; 2; 4] = Some (inl (PGSCheckpointDiagnostics.mk_syntax_error_info info_ace [of_T 3; of_T 5])).
Proof.
  vm_compute. reflexivity.
Qed.

Definition info_ac : PGSCheckpoint.failure_info nat nat :=
  PGSCheckpoint.mk_failure_info (PGS.UnexpectedToken checkpoint_ac.(PGS.runner_state) EOF) (PGSCheckpoint.resume (PGSCheckpoint.save checkpoint_ac) []) (PGSCheckpoint.save checkpoint_ac) 2.

Example diagnostic_eof_computes
  : diagnostic [0; 2] = Some (inl (PGSCheckpointDiagnostics.mk_syntax_error_info info_ac [of_T 3; of_T 5])).
Proof.
  vm_compute. reflexivity.
Qed.

Definition info_empty : PGSCheckpoint.failure_info nat nat :=
  PGSCheckpoint.mk_failure_info (PGS.UnexpectedToken table.(PGS.start_state) EOF) (PGS.run_initial table []) (PGSCheckpoint.save (PGS.run_initial table [])) 0.

Example diagnostic_empty_computes
  : diagnostic [] = Some (inl (PGSCheckpointDiagnostics.mk_syntax_error_info info_empty [of_T 0; of_T 1])).
Proof.
  vm_compute. reflexivity.
Qed.

Definition info_first : PGSCheckpoint.failure_info nat nat :=
  PGSCheckpoint.mk_failure_info (PGS.UnexpectedToken table.(PGS.start_state) (of_T 2)) (PGS.run_initial table [2]) (PGSCheckpoint.save (PGS.run_initial table [2])) 0.

Example diagnostic_first_token_computes
  : diagnostic [2] = Some (inl (PGSCheckpointDiagnostics.mk_syntax_error_info info_first [of_T 0; of_T 1])).
Proof.
  vm_compute. reflexivity.
Qed.

Example diagnostic_success_computes
  : diagnostic [0; 2; 3] = Some (inr tau_acd).
Proof.
  vm_compute. reflexivity.
Qed.

Theorem failure_expected_is_inexact
  : ~ (forall t : nat, L.In (of_T t) (expected_at failure_ace) <-> PGSCheckpointViability.language_prefix G [0; 2; t]).
Proof.
  intros EXACT. pose proof (EXACT 5) as MEMBER.
  assert (PREFIX : PGSCheckpointViability.language_prefix G [0; 2; 5]).
  { rewrite language_prefix_ac. now right. }
  rewrite <- MEMBER, expected_at_failure in PREFIX. simpl in PREFIX. intuition congruence.
Qed.

Theorem checkpoint_expected_exact
  : (forall t : nat, L.In (of_T t) checkpoint_expected <-> PGSCheckpointViability.language_prefix G [0; 2; t]) /\ (L.In EOF checkpoint_expected <-> [0; 2] \in language G).
Proof.
  rewrite checkpoint_expected_computes. split.
  - intros t. rewrite language_prefix_ac. simpl. intuition congruence.
  - simpl. split; [intuition discriminate | ].
    intros WORD. contradiction ac_is_not_complete.
Qed.

End PGSExpectedCheckpointExamples.

Module PGSDefaultExamples.

Import FactsAboutCFG.
Import PGSCheckpoint.
Import PGSDefault.

#[local] Existing Instance HsOrd_implies_EqDec | 0.

(** S -> A a, A -> B, B -> epsilon. The initial two reductions build
    the complete A subtree before the first token is requested. *)
Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1; 2] [0] [(0, [inl 1; inr 0]); (1, [inl 2]); (2, [])] 0 (fun _ => None) (fun _ => None).

Definition pending (prepared : PGS.PreparedParser nat nat) : raw_parse_forest nat nat :=
  let P := prepared.(PGS.prepared_table) in
  let cp := save (PGS.run_initial P []) in
  let d := before_fetch G P (no_ties G) eq_refl cp (fun t => fun _ => trial_normal P prepared.(PGS.prepared_termination) [] cp (checkpoint_initial P) t) in
  PGS.stack_forest d.(destination).(checkpoint_stack).

Definition prefix : raw_parse_tree nat nat :=
  PtNode (of_N 1) [PtNode (of_N 2) []].

Example two_defaults_before_fetch
  : either (fun _ => []) pending (PGS.build_prepared G) = [prefix].
Proof.
  vm_compute. reflexivity.
Qed.

Definition parse (x : list nat) : option (failure_info nat nat + raw_parse_tree nat nat) :=
  either (fun _ => None) (fun prepared => Some (run_default G prepared x)) (PGS.build_prepared G).

Example accept_after_defaults
  : parse [0] = Some (inr (PtNode (of_N 0) [prefix; PtLeaf (of_T 0)])).
Proof.
  vm_compute. reflexivity.
Qed.

Definition failure_at (x : list nat) : option (nat * raw_parse_forest nat nat) :=
  match parse x with
  | Some (inl info) => Some (info.(token_index), PGS.stack_forest info.(failure_configuration).(PGS.runner_stack))
  | _ => None
  end.

Example missing_first_token
  : failure_at [] = Some (0, []).
Proof.
  vm_compute. reflexivity.
Qed.

Example extra_token
  : failure_at [0; 0] = Some (1, [prefix; PtLeaf (of_T 0)]).
Proof.
  vm_compute. reflexivity.
Qed.

End PGSDefaultExamples.
