Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.HsOrd.
Require Import PnV.Data.Automata.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.
Require Import PnV.System.AdvancedPGS.
Require Import PnV.System.ActionFidelity.
Require Import PnV.Applications.C99.
Require Import PnV.Applications.PGSPriorityExamples.
Require Import PnV.Applications.PGSConflictExamples.

Module ALPSFidelityExample.

Import FactsAboutCFG.
Import AdvancedPGS.
#[local] Existing Instance HsOrd_implies_EqDec | 0.

(** Nonterminals 0 and 1 denote S and A. Terminals 0 through 4 denote
    a through e. The grammar has no priority annotations. *)
Definition rules : list (nat * list (nat + nat)) :=
  [ (0, [inr 0; inl 1; inr 3])
  ; (0, [inr 1; inl 1; inr 4])
  ; (1, [inr 2])
  ].

Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1] [0; 1; 2; 3; 4] rules 0 (fun _ => None) (fun _ => None).

Definition mk_tree (t : nat) (t' : nat) : raw_parse_tree nat nat :=
  PtNode (of_N 0) [PtLeaf (of_T t); PtNode (of_N 1) [PtLeaf (of_T 2)]; PtLeaf (of_T t')].

Definition tau_acd : raw_parse_tree nat nat :=
  mk_tree 0 3.

Definition tau_bce : raw_parse_tree nat nat :=
  mk_tree 1 4.

Definition parse (x : list nat) : option (PGS.ParseError nat nat + raw_parse_tree nat nat) :=
  either (fun _ => None) (fun prepared => Some (PGS.run prepared x)) (PGS.build_prepared G).

Example accepts_acd
  : parse [0; 2; 3] = Some (inr tau_acd).
Proof.
  vm_compute. reflexivity.
Qed.

Example accepts_bce
  : parse [1; 2; 4] = Some (inr tau_bce).
Proof.
  vm_compute. reflexivity.
Qed.

Example rejects_ace
  : exists q : nat, parse [0; 2; 4] = Some (inl (PGS.UnexpectedToken q (of_T 4))).
Proof.
  eexists. vm_compute. reflexivity.
Qed.

Example rejects_bcd
  : exists q : nat, parse [1; 2; 3] = Some (inl (PGS.UnexpectedToken q (of_T 3))).
Proof.
  eexists. vm_compute. reflexivity.
Qed.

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

Example lalr_state_count
  : length (LALR1.construct G).(LALR1.lr0).(LR0.states) = 10.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary lalr_states
  : (LALR1.construct G).(LALR1.lr0).(LR0.states) = [1; 2; 3; 4; 5; 6; 7; 8; 9; 10].
Proof.
  vm_compute. reflexivity.
Qed.

Theorem grammar_conflict_free
  : PGS.conflict_free G (LALR1.construct G).
Proof.
  intros q t a a' CANDIDATE CANDIDATE'.
  obtain [STATE TERMINAL] with CANDIDATE by PGS.candidate_inside.
  rewrite lalr_states in STATE.
  change (L.In t [EOF; of_T 0; of_T 1; of_T 2; of_T 3; of_T 4]) in TERMINAL.
  rewrite <- PGS.candidates_spec with (N_hasEqDec := HsOrd_implies_EqDec HsOrd_nat) (T_hasEqDec := HsOrd_implies_EqDec HsOrd_nat) in CANDIDATE, CANDIDATE'.
  destruct q as [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | q]]]]]]]]]]].
  all: simpl in STATE; try solve [exfalso; clear - STATE; intuition discriminate].
  all: destruct t as [ | [ | [ | [ | [ | [ | t]]]]]].
  all: vm_compute in CANDIDATE, CANDIDATE'; intuition congruence.
Qed.

#[local] Abbreviation Sigma := (N_aug nat + T_aug nat)%type.

Definition tm (t : nat) : Sigma :=
  inr (of_T t).

Definition ac : list Sigma :=
  [tm 0; tm 2].

Definition bc : list Sigma :=
  [tm 1; tm 2].

Definition redA : grammar_action nat nat :=
  GrammarReduce (of_N 1) [tm 2].

Definition _contexts : list (list Sigma * N_aug nat * list (T_aug nat)) :=
  [ ([], start_symbol', [])
  ; ([], of_N 0, [EOF])
  ; ([tm 0], of_N 1, [of_T 3; EOF])
  ; ([tm 1], of_N 1, [of_T 4; EOF])
  ].

Lemma _rightmost_context (alpha : list Sigma) (A : N_aug nat) (z : list (T_aug nat))
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
  : L.In (alpha, A, z) _contexts.
Proof.
  eapply rm_contexts_closed; [now left | | exact CONTEXT].
  enumerate_contexts.
Qed.

Lemma core_items (I : LR0Item.t)
  : (LR0Item.valid_prefix G ac I <-> I = (3, 1)) /\ (LR0Item.valid_prefix G bc I <-> I = (3, 1)).
Proof.
  pose proof (LR0Item.goto_word_valid_prefix_iff G ac I grammar_well_formed grammar_productive) as AC.
  pose proof (LR0Item.goto_word_valid_prefix_iff G bc I grammar_well_formed grammar_productive) as BC.
  rewrite <- AC, <- BC. vm_compute. intuition congruence.
Qed.

Corollary ac_bc_same_core
  : same_core G ac bc.
Proof.
  intros I. pose proof (core_items I) as [AC BC]. now rewrite AC, BC.
Qed.

Lemma _inner_reduction (t : nat) (t' : nat)
  (RULE : L.In (of_N 0, [tm t; inl (of_N 1); tm t']) (production_rules (G_aug G)))
  : lr1_reduction G [tm t; tm 2] (of_T t') (of_N 1) [tm 2].
Proof.
  pose proof (G_aug_isCFG G grammar_well_formed) as [_ RULES].
  obtain [_ SYMBOLS] with RULE by RULES. rewrite !L.Forall_cons_iff in SYMBOLS.
  destruct SYMBOLS as (PREFIX & _ & LOOKAHEAD & _). rewrite in_vocabulary_iff in LOOKAHEAD.
  eapply lr1_reduction_intro with (alpha := [tm t]) (z := [EOF]); [ | discriminate | | | reflexivity | ].
  - simpl. tauto.
  - econs; [exact PREFIX | econs].
  - econs; [exact LOOKAHEAD | ]. econs; [now left | econs].
  - exact (rm_derives_start_production G [tm t; inl (of_N 1); tm t'] RULE).
Qed.

Corollary lr1_reduction_ac_d
  : lr1_reduction G ac (of_T 3) (of_N 1) [tm 2].
Proof.
  eapply _inner_reduction. simpl; tauto.
Qed.

Corollary lr1_reduction_bc_e
  : lr1_reduction G bc (of_T 4) (of_N 1) [tm 2].
Proof.
  eapply _inner_reduction. simpl; tauto.
Qed.

Theorem no_lr1_reduction_ac_e (A : N_aug nat) (omega : list Sigma)
  : ~ lr1_reduction G ac (of_T 4) A omega.
Proof.
  intros [alpha z RULE SOURCE ALPHA TERMINALS PREFIX CONTEXT].
  assert (IN : L.In (alpha, A, of_T 4 :: z) _contexts) by now eapply _rightmost_context.
  enumerate_membership IN; enumerate_membership RULE; discriminate.
Qed.

Theorem no_lr1_reduction_bc_d (A : N_aug nat) (omega : list Sigma)
  : ~ lr1_reduction G bc (of_T 3) A omega.
Proof.
  intros [alpha z RULE SOURCE ALPHA TERMINALS PREFIX CONTEXT].
  assert (IN : L.In (alpha, A, of_T 3 :: z) _contexts) by now eapply _rightmost_context.
  enumerate_membership IN; enumerate_membership RULE; discriminate.
Qed.

Theorem no_shift_ac (t : T_aug nat)
  : ~ grammar_candidate G ac t GrammarShift.
Proof.
  intros CANDIDATE. inv CANDIDATE.
  pose proof (core_items I) as [AC _]. rewrite AC in PREFIX. subst I. discriminate.
Qed.

Corollary merged_candidate_ac_e
  : grammar_candidate G ac (of_T 4) redA.
Proof.
  eapply lr1_reduction_same_core_candidate; [exact ac_bc_same_core | exact lr1_reduction_bc_e].
Qed.

Corollary merged_candidate_bc_d
  : grammar_candidate G bc (of_T 3) redA.
Proof.
  eapply lr1_reduction_same_core_candidate with (gamma' := ac); [ | exact lr1_reduction_ac_d].
  intros I. symmetry. apply ac_bc_same_core.
Qed.

Corollary grammar_lalr1
  : isLALR1 G.
Proof.
  rewrite grammar_LALR1_iff_conflict_free; [exact grammar_conflict_free | exact grammar_well_formed | exact grammar_productive].
Qed.

Theorem merged_wins_ac_e
  : grammar_wins G ac (of_T 4) redA.
Proof.
  econs; [exact merged_candidate_ac_e | ].
  intros a CANDIDATE DIFFERENT. exfalso. apply DIFFERENT.
  eapply grammar_lalr1; [ | exact CANDIDATE | exact merged_candidate_ac_e].
  repeat econs; simpl; tauto.
Qed.

Theorem no_exact_action_ac_e (a : grammar_action nat nat)
  : ~ exact_candidate G ac (of_T 4) a.
Proof.
  destruct a as [ | A omega]; simpl.
  - intros EXACT. apply no_shift_ac with (t := of_T 4). now apply exact_candidate_incl.
  - exact (no_lr1_reduction_ac_e A omega).
Qed.

Corollary action_discrepancy
  : grammar_wins G ac (of_T 4) redA /\ forall a, ~ exact_candidate G ac (of_T 4) a.
Proof.
  split; [exact merged_wins_ac_e | exact no_exact_action_ac_e].
Qed.

Example generated_merged_action
  : either (fun _ => None) (fun P => PGS.action_at P 10 (of_T 4)) (PGS.build G) = Some (PGS.Reduce (of_N 1) [tm 2]).
Proof.
  vm_compute. reflexivity.
Qed.

Example generated_post_reduction_error
  : either (fun _ => None) (fun P => PGS.action_at P 5 (of_T 4)) (PGS.build G) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example ac_bc_generated_state
  : L.fold_left (LALR1.construct G).(LALR1.lr0).(LR0.transition) ac (LALR1.construct G).(LALR1.lr0).(LR0.start_state) = 10 /\ L.fold_left (LALR1.construct G).(LALR1.lr0).(LR0.transition) bc (LALR1.construct G).(LALR1.lr0).(LR0.start_state) = 10.
Proof.
  vm_compute. now split.
Qed.

Lemma _middle_children (taus : raw_parse_forest nat nat)
  (VALID : tree_valid G (PtNode (of_N 1) taus))
  : taus = [PtLeaf (of_T 2)].
Proof.
  inv VALID. enumerate_membership RULE.
  destruct taus as [ | tau [ | tau' taus]]; try discriminate.
  destruct tau; simpl in *; congruence.
Qed.

Lemma _start_children (taus : raw_parse_forest nat nat) (t : nat) (t' : nat)
  (ROOTS : [inr (of_T t); inl (of_N 1); inr (of_T t')] = forest_roots taus)
  (CHILDREN : forest_valid G taus)
  : PtNode (of_N 0) taus = mk_tree t t'.
Proof.
  destruct taus as [ | tau [ | tau' [ | tau'' [ | tau''' taus]]]]; try discriminate.
  destruct tau as [t'' | A taus], tau' as [t''' | A' taus'], tau'' as [t'''' | A'' taus'']; try discriminate.
  simpl in ROOTS. injection ROOTS as <- <- <-.
  rewrite forest_valid_forall, L.Forall_cons_iff in CHILDREN. destruct CHILDREN as [_ CHILDREN].
  rewrite L.Forall_cons_iff in CHILDREN. destruct CHILDREN as [VALID _].
  now rewrite _middle_children with (VALID := VALID).
Qed.

Corollary _tree_yield (x : list nat) (t : nat) (t' : nat)
  (YIELD : yield (mk_tree t t') = map of_T x)
  : x = [t; 2; t'].
Proof.
  eapply L.list_map_inj with (f := of_T); [congruence | exact (eq_sym YIELD)].
Qed.

Definition cfg_parses : list (list nat * raw_parse_tree nat nat) :=
  [ ([0; 2; 3], tau_acd)
  ; ([1; 2; 4], tau_bce)
  ].

Theorem cfg_parse_tree_iff (x : list nat) (tau : raw_parse_tree nat nat)
  : parse_tree G x tau <-> L.In (x, tau) cfg_parses.
Proof.
  split.
  - intros [VALID ROOT YIELD]. destruct tau as [t | A taus]; [discriminate | ].
    simpl in ROOT. injection ROOT as ->. inv VALID. enumerate_membership RULE.
    all: erewrite _start_children with (CHILDREN := CHILDREN) in YIELD |- * by eauto.
    all: obtain -> with YIELD by _tree_yield; simpl; tauto.
  - intros IN. enumerate_membership IN; econs; try reflexivity;
    repeat first [eapply tree_valid_node | eapply tree_valid_leaf | eapply forest_valid_cons | eapply forest_valid_nil]; simpl; tauto.
Qed.

Corollary build_succeeds
  : exists prepared : PGS.PreparedParser nat nat, PGS.build_prepared G = inr prepared.
Proof.
  eapply build_prepared_conflict_free; [exact grammar_well_formed | exact grammar_productive | exact grammar_conflict_free].
Qed.

Theorem prepared_tree_iff (prepared : PGS.PreparedParser nat nat) (x : list nat) (tau : raw_parse_tree nat nat)
  (BUILT : PGS.build_prepared G = inr prepared)
  : PGS.run prepared x = inr tau <-> L.In (x, tau) cfg_parses.
Proof.
  rewrite PGS.build_prepared_parse_tree_iff with (BUILT := BUILT) by exact grammar_conflict_free.
  exact (cfg_parse_tree_iff x tau).
Qed.

Theorem prepared_language_iff (prepared : PGS.PreparedParser nat nat) (x : list nat)
  (BUILT : PGS.build_prepared G = inr prepared)
  : (exists tau, PGS.run prepared x = inr tau) <-> (x = [0; 2; 3] \/ x = [1; 2; 4]).
Proof.
  split.
  - intros (tau & RUN). rewrite prepared_tree_iff with (BUILT := BUILT) in RUN.
    enumerate_membership RUN; auto.
  - intros [-> | ->].
    + exists tau_acd. rewrite prepared_tree_iff with (BUILT := BUILT). now left.
    + exists tau_bce. rewrite prepared_tree_iff with (BUILT := BUILT). now right; left.
Qed.

End ALPSFidelityExample.

Module GeneratedFidelityExamples.

Import GeneratedFidelity.
Import FactsAboutCFG.
Import AdvancedPGS.

#[local] Existing Instance HsOrd_implies_EqDec | 0.

Definition paired (G : CFG.t nat nat) (test : PGS.Parser nat nat -> PGS.Parser nat nat -> bool) : bool :=
  match compare_tables G with
  | Ready P P' => test P P'
  | _ => false
  end.

Definition canonical (G : CFG.t nat nat) (x : list nat) : option (PGS.ParseError nat nat + raw_parse_tree nat nat) :=
  either (fun _ => None) (fun prepared => Some (PGS.run prepared x)) (PGS.build_prepared_LR1 G).

Module ExtraReductions.

Import ALPSFidelityExample.

Definition ace : list nat :=
  [0; 2; 4].

Definition bcd : list nat :=
  [1; 2; 3].

Definition cell_ac : nat * T_aug nat :=
  (LR1.state G ac, of_T 4).

Definition cell_bc : nat * T_aug nat :=
  (LR1.state G bc, of_T 3).

Definition trace_ac : list (PGS.action nat nat) :=
  [PGS.Shift (LR1.state G [tm 0]); PGS.Shift (LR1.state G ac)].

Definition trace_bc : list (PGS.action nat nat) :=
  [PGS.Shift (LR1.state G [tm 1]); PGS.Shift (LR1.state G bc)].

Definition reduce_A : list (PGS.action nat nat) :=
  [PGS.Reduce (of_N 1) [tm 2]].

Example generated_counts
  : length (LR1.construct G).(LALR1.lr0).(LR0.states) = 11 /\ paired G (fun P => fun P' => Nat.eqb (length P.(PGS.action_rows)) 12 && Nat.eqb (length P'.(PGS.action_rows)) 11) = true.
Proof.
  vm_compute. now split.
Qed.

Example distinct_contexts
  : LR1.state G ac ≠ LR1.state G bc /\ LR1.core_map G (LR1.state G ac) = LR1.core_map G (LR1.state G bc) /\ LR1.state_items G (LR1.state G ac) = [((3, 1), of_T 3)] /\ LR1.state_items G (LR1.state G bc) = [((3, 1), of_T 4)].
Proof.
  vm_compute. splits; congruence.
Qed.

Example canonical_results
  : canonical G [0; 2; 3] = Some (inr tau_acd) /\ canonical G [1; 2; 4] = Some (inr tau_bce) /\ canonical G ace = Some (inl (PGS.UnexpectedToken (fst cell_ac) (snd cell_ac))) /\ canonical G bcd = Some (inl (PGS.UnexpectedToken (fst cell_bc) (snd cell_bc))).
Proof.
  vm_compute. now splits.
Qed.

Example exact_mismatches
  : map ActionFidelity.cell_id (snd (diagnose G)) = [cell_bc; cell_ac].
Proof.
  vm_compute. reflexivity.
Qed.

Corollary mismatch_iff (P : PGS.Parser nat nat) (P' : PGS.Parser nat nat) (cell : nat * T_aug nat)
  (READY : compare_tables G = Ready P P')
  : ActionFidelity.check_mismatch P P' (LR1.core_map G) cell = true <-> (cell = cell_ac \/ cell = cell_bc).
Proof.
  rewrite <- diagnose_mismatches with (READY := READY), exact_mismatches. simpl. intuition congruence.
Qed.

Example failed_action_check
  : lalr_faithful G = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example static_paths
  : check_path G ac cell_ac = true /\ check_path G bc cell_bc = true /\ check_path G bc cell_ac = false.
Proof.
  vm_compute. now splits.
Qed.

Example execution_search
  : paired G (fun P => fun P' => Prelude.eqb (ActionFidelity.find_execution P P' (LR1.core_map G) 2 ace) (Some (trace_ac, cell_ac)) && Prelude.eqb (ActionFidelity.find_execution P P' (LR1.core_map G) 2 bcd) (Some (trace_bc, cell_bc))) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example exhausted_search
  : paired G (fun P => fun P' => Prelude.eqb (ActionFidelity.find_execution P P' (LR1.core_map G) 1 ace) None && ActionFidelity.check_executed P P' (LR1.core_map G) ace trace_ac cell_ac) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition delayed_checks (P : PGS.Parser nat nat) (P' : PGS.Parser nat nat) : bool :=
  ActionFidelity.check_delayed P P' (LR1.core_map G) ace trace_ac cell_ac reduce_A && ActionFidelity.check_delayed P P' (LR1.core_map G) bcd trace_bc cell_bc reduce_A.

Example both_delayed
  : paired G delayed_checks = true.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem delayed_rejections (P : PGS.Parser nat nat) (P' : PGS.Parser nat nat)
  (READY : compare_tables G = Ready P P')
  : ActionFidelity.delayed P P' (LR1.core_map G) ace trace_ac cell_ac reduce_A /\ ActionFidelity.delayed P P' (LR1.core_map G) bcd trace_bc cell_bc reduce_A.
Proof.
  pose proof both_delayed as CHECK. unfold paired in CHECK. rewrite READY in CHECK.
  unfold delayed_checks in CHECK. rewrite Bool.andb_true_iff in CHECK.
  split; apply ActionFidelity.check_delayed_sound; tauto.
Qed.

(** A viable prefix alone cannot witness execution. Even a genuine
    execution mismatch need not change the final observation. *)
Example invalid_evidence
  : paired G (fun P => fun P' => negb (ActionFidelity.check_executed P P' (LR1.core_map G) ace [] cell_ac) && negb (ActionFidelity.check_delayed P P' (LR1.core_map G) ace trace_ac cell_ac []) && negb (ActionFidelity.check_difference P P' ace trace_ac (map (ActionFidelity.map_action (LR1.core_map G)) trace_ac ++ reduce_A))) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary grammar_lr1
  : isLR1 G.
Proof.
  exact (grammar_LALR1_isLR1 G grammar_well_formed grammar_productive grammar_lalr1).
Qed.

Corollary canonical_tree_iff (prepared : PGS.PreparedParser nat nat) (x : list nat) (tau : raw_parse_tree nat nat)
  (BUILT : PGS.build_prepared_LR1 G = inr prepared)
  : PGS.run prepared x = inr tau <-> L.In (x, tau) cfg_parses.
Proof.
  rewrite build_prepared_LR1_parse_tree_iff with (BUILT := BUILT) by exact grammar_lr1. apply cfg_parse_tree_iff.
Qed.

Corollary all_inputs (prepared : PGS.PreparedParser nat nat) (prepared' : PGS.PreparedParser nat nat) (x : list nat) (tau : raw_parse_tree nat nat)
  (BUILT : PGS.build_prepared_LR1 G = inr prepared)
  (BUILT' : PGS.build_prepared G = inr prepared')
  : PGS.run prepared x = inr tau <-> PGS.run prepared' x = inr tau.
Proof.
  now rewrite canonical_tree_iff with (BUILT := BUILT), prepared_tree_iff with (BUILT := BUILT').
Qed.

Theorem equivalent_but_unfaithful
  : lalr_faithful G = false /\ exists prepared, exists prepared', PGS.build_prepared_LR1 G = inr prepared /\ PGS.build_prepared G = inr prepared' /\ forall x, forall tau, PGS.run prepared x = inr tau <-> PGS.run prepared' x = inr tau.
Proof.
  split; [exact failed_action_check | ]. destruct build_succeeds as [prepared' BUILT'].
  pose proof canonical_results as (ACD & _). unfold canonical in ACD.
  destruct (PGS.build_prepared_LR1 G) as [error | prepared] eqn: BUILT; [discriminate | ].
  exists prepared, prepared'. splits; [reflexivity | exact BUILT' | ]. intros x tau. now apply all_inputs.
Qed.

Theorem rejected_extensions (prepared : PGS.PreparedParser nat nat) (prepared' : PGS.PreparedParser nat nat) (x : list nat) (z : list nat)
  (BUILT : PGS.build_prepared_LR1 G = inr prepared)
  (BUILT' : PGS.build_prepared G = inr prepared')
  (PREFIX : x = ace \/ x = bcd)
  : exists error, exists error', PGS.run prepared (x ++ z) = inl error /\ PGS.run prepared' (x ++ z) = inl error'.
Proof.
  assert (ABSENT : forall tau, ~ L.In (x ++ z, tau) cfg_parses).
  { intros tau. destruct PREFIX as [-> | ->]; simpl; intuition congruence. }
  destruct (PGS.run prepared (x ++ z)) as [error | tau] eqn: RUN.
  - destruct (PGS.run prepared' (x ++ z)) as [error' | tau] eqn: RUN'.
    + exists error, error'. split; reflexivity.
    + rewrite prepared_tree_iff with (BUILT := BUILT') in RUN'. contradiction (ABSENT tau).
  - rewrite canonical_tree_iff with (BUILT := BUILT) in RUN. contradiction (ABSENT tau).
Qed.

End ExtraReductions.

Module ChangedTrees.

Import PGSLALRPriorityCounterexample.

(** The canonical trace uses B. The merged table chooses A, follows
    its goto, and rejects the next token without shifting it. *)
Definition trace (t : nat) (t' : nat) : list (PGS.action nat nat) :=
  let gamma := [tm t; inl (of_N 2); tm t'] in
  [PGS.Shift (LR1.state G [tm t]); PGS.Shift (LR1.state G [tm t; tm 2]); PGS.Reduce (of_N 2) [tm 2]; PGS.Shift (LR1.state G gamma); PGS.Reduce (of_N 0) gamma].

Definition merged_trace (t : nat) : list (PGS.action nat nat) :=
  [PGS.Shift (LR1.core_map G (LR1.state G [tm t])); PGS.Shift (LR1.core_map G (LR1.state G [tm t; tm 2])); PGS.Reduce (of_N 1) [tm 2]].

Definition difference_checks (P : PGS.Parser nat nat) (P' : PGS.Parser nat nat) : bool :=
  ActionFidelity.check_difference P P' [0; 2; 4] (trace 0 4) (merged_trace 0) && ActionFidelity.check_difference P P' [1; 2; 3] (trace 1 3) (merged_trace 1).

Example generated_differences
  : lalr_faithful G = false /\ paired G difference_checks = true.
Proof.
  vm_compute. now split.
Qed.

Example incomplete_trace
  : paired G (fun P => fun P' => negb (ActionFidelity.check_difference P P' [0; 2; 4] (trace 0 4) [])) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example both_canonical_acceptances
  : canonical G [0; 2; 4] = Some (inr tau_ace) /\ canonical G [1; 2; 3] = Some (inr tau_bcd).
Proof.
  vm_compute. now split.
Qed.

Corollary canonical_tree_iff (prepared : PGS.PreparedParser nat nat) (x : list nat) (tau : raw_parse_tree nat nat)
  (BUILT : PGS.build_prepared_LR1 G = inr prepared)
  : PGS.run prepared x = inr tau <-> L.In (x, tau) cfg_parses.
Proof.
  rewrite build_prepared_LR1_parse_tree_iff with (BUILT := BUILT) by exact grammar_isLR1. apply cfg_parse_tree_iff.
Qed.

Theorem observation_differences (prepared : PGS.PreparedParser nat nat) (prepared' : PGS.PreparedParser nat nat)
  (BUILT : PGS.build_prepared_LR1 G = inr prepared)
  (BUILT' : PGS.build_prepared G = inr prepared')
  : ActionFidelity.observe (PGS.run prepared [0; 2; 4]) ≠ ActionFidelity.observe (PGS.run prepared' [0; 2; 4]) /\ ActionFidelity.observe (PGS.run prepared [1; 2; 3]) ≠ ActionFidelity.observe (PGS.run prepared' [1; 2; 3]).
Proof.
  obtain BUILD with BUILT by PGS.build_prepared_LR1_table. obtain BUILD' with BUILT' by PGS.build_prepared_table.
  pose proof generated_differences as (_ & CHECK). unfold paired in CHECK.
  rewrite compare_tables_ready with (BUILD := BUILD) (BUILD' := BUILD') in CHECK.
  unfold difference_checks in CHECK. rewrite Bool.andb_true_iff in CHECK. destruct CHECK as (ACE & BCD).
  split; eapply ActionFidelity.prepared_difference; eassumption.
Qed.

End ChangedTrees.

Module Renumbering.

Definition P : PGS.Parser nat nat :=
  PGS.mk 1 [[]; [(of_T 0, Some (PGS.Shift 2))]; [(EOF, Some (PGS.Shift 3))]; []] [[]; [(of_N 0, 2)]; []; []].

Definition P' : PGS.Parser nat nat :=
  PGS.mk 2 [[]; [(EOF, Some (PGS.Shift 3))]; [(of_T 0, Some (PGS.Shift 1))]; []] [[]; []; [(of_N 0, 1)]; []].

Definition swap (q : nat) : nat :=
  match q with 1 => 2 | 2 => 1 | _ => q end.

Example renumbered
  : PGS.action_at P 1 (of_T 0) ≠ PGS.action_at P' 2 (of_T 0) /\ ActionFidelity.lalr_faithful P P' swap = true /\ ActionFidelity.lalr_faithful P P' id = false.
Proof.
  vm_compute. splits; congruence.
Qed.

Theorem all_inputs (x : list nat) (tau : raw_parse_tree nat nat)
  : PGS.parsing_run P (PGS.run_initial P x) (inr tau) <-> PGS.parsing_run P' (PGS.run_initial P' x) (inr tau).
Proof.
  rewrite <- !PGS.parsing_run_spec. pose proof renumbered as (_ & FAITHFUL & _).
  exact (ActionFidelity.lalr_faithful_sound P P' swap x tau FAITHFUL).
Qed.

End Renumbering.

Module Preparation.

Example resolved_only_in_canonical
  : canonical LR1NotLALR.G [0; 2; 4] = Some (inr PGSLALRPriorityCounterexample.tau_ace) /\ exists q, exists t, exists actions, compare_tables LR1NotLALR.G = MergedFailure (PGS.ReduceReduceConflict q t actions).
Proof.
  vm_compute. split; [reflexivity | ]. repeat eexists.
Qed.

Example unresolved_in_canonical
  : exists q, exists t, exists actions, compare_tables AmbiguousExpression.G = CanonicalFailure (PGS.ShiftReduceConflict q t actions).
Proof.
  vm_compute. repeat eexists.
Qed.

Example invalid_grammar
  : compare_tables (CFG.mk nat nat [] [] [] 0 (fun _ => None) (fun _ => None)) = CanonicalFailure PGS.NotCFG.
Proof.
  vm_compute. reflexivity.
Qed.

Example unproductive
  : compare_tables (CFG.mk nat nat [0] [] [] 0 (fun _ => None) (fun _ => None)) = CanonicalFailure (PGS.UnproductiveNonterminal start_symbol').
Proof.
  vm_compute. reflexivity.
Qed.

(** The extra nonterminal has no production. Grammar checking must
    reject it before exploring any canonical states of C99. *)
Definition unproductive_c99 : CFG.t nat nat :=
  let G := C99Syntax.grammar in
  CFG.mk nat nat (999 :: G.(CFG.nonterminal_symbols)) G.(CFG.terminal_symbols) G.(CFG.production_rules) G.(CFG.start_symbol) G.(CFG.terminal_priority) G.(CFG.production_priority).

Example reject_before_discovery
  : compare_tables unproductive_c99 = CanonicalFailure (PGS.UnproductiveNonterminal (of_N 999)).
Proof.
  timeout 10 vm_compute. reflexivity.
Qed.

Import PGSPriorityExamples.

Example nonassociative
  : lalr_faithful (grammar CFG.NonAssoc) = true /\ exists q, canonical (grammar CFG.NonAssoc) [0; 1; 0; 1; 0] = Some (inl (PGS.UnexpectedToken q (of_T 1))).
Proof.
  vm_compute. split; [reflexivity | ]. eexists. reflexivity.
Qed.

Corollary nonassociative_selection (x : list nat) (tau : raw_parse_tree nat nat)
  : selected_parse_tree (grammar CFG.NonAssoc) x tau <-> lr1_selected_parse_tree (grammar CFG.NonAssoc) x tau.
Proof.
  exact (GeneratedFidelity.lalr_faithful_sound _ x tau (proj1 nonassociative)).
Qed.

Example undeclared_and_eof
  : paired (grammar CFG.NonAssoc) (fun P => fun P' => ActionFidelity.same_action P P' (LR1.core_map (grammar CFG.NonAssoc)) (P.(PGS.start_state), of_T 99) && ActionFidelity.same_action P P' (LR1.core_map (grammar CFG.NonAssoc)) (LR1.state (grammar CFG.NonAssoc) [inl (of_N 0)], EOF)) = true.
Proof.
  vm_compute. reflexivity.
Qed.

End Preparation.

End GeneratedFidelityExamples.
