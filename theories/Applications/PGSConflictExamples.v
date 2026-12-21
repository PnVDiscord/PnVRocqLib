Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.HsOrd.
Require Import PnV.Data.Automata.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.
Require Import PnV.System.AdvancedPGS.
Require Import PnV.System.ConflictCertificate.

Import FactsAboutCFG.
Import AdvancedPGS.
#[local] Existing Instance HsOrd_implies_EqDec | 0.

Module UnambiguousNotLR1.

#[local] Infix "\in" := E.In : type_scope.
#[local] Abbreviation Sigma := (N_aug nat + T_aug nat)%type.

(** S = 0, A = 1, B = 2; a = 0, b = 1. *)
Definition rules : list (nat * list (nat + nat)) :=
  [(0, [inl 1; inr 0; inr 0]); (0, [inl 2; inr 0; inr 1]); (1, []); (2, [])].

Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1; 2] [0; 1] rules 0 (fun _ => None) (fun _ => None).

Definition tm (t : nat) : Sigma :=
  inr (of_T t).

Definition tau_aa : raw_parse_tree nat nat :=
  PtNode (of_N 0) [PtNode (of_N 1) []; PtLeaf (of_T 0); PtLeaf (of_T 0)].

Definition tau_ab : raw_parse_tree nat nat :=
  PtNode (of_N 0) [PtNode (of_N 2) []; PtLeaf (of_T 0); PtLeaf (of_T 1)].

Corollary grammar_well_formed
  : isCFG G.
Proof.
  pose proof (PGS.check_CFG_spec G) as GOOD. rewrite <- GOOD. reflexivity.
Qed.

Lemma grammar_productive
  : isAllProductive G.
Proof.
  pose proof (PGS.find_unproductive_None G grammar_well_formed) as PRODUCTIVE.
  rewrite <- PRODUCTIVE. vm_compute. reflexivity.
Qed.

Lemma _empty_children (A : nat) (taus : raw_parse_forest nat nat)
  (SOURCE : A = 1 \/ A = 2)
  (VALID : tree_valid G (PtNode (of_N A) taus))
  : taus = [].
Proof.
  inv VALID. destruct SOURCE as [-> | ->]; enumerate_membership RULE.
  all: destruct taus; [reflexivity | discriminate].
Qed.

Lemma _start_children (A : nat) (t : nat) (taus : raw_parse_forest nat nat)
  (SOURCE : A = 1 \/ A = 2)
  (ROOTS : [inl (of_N A); tm 0; tm t] = forest_roots taus)
  (CHILDREN : forest_valid G taus)
  : taus = [PtNode (of_N A) []; PtLeaf (of_T 0); PtLeaf (of_T t)].
Proof.
  destruct taus as [ | tau [ | tau' [ | tau'' [ | tau''' taus]]]]; try discriminate.
  destruct tau as [t' | B taus], tau' as [t'' | B' taus'], tau'' as [t''' | B'' taus'']; try discriminate.
  simpl in ROOTS. injection ROOTS as <- <- <-.
  rewrite forest_valid_forall, L.Forall_cons_iff in CHILDREN.
  destruct CHILDREN as [VALID _].
  now rewrite _empty_children with (SOURCE := SOURCE) (VALID := VALID).
Qed.

Corollary _yield_word (x : list nat) (t : nat)
  (YIELD : [of_T 0; of_T t] = map of_T x)
  : x = [0; t].
Proof.
  eapply L.list_map_inj with (f := of_T); [congruence | exact (eq_sym YIELD)].
Qed.

Theorem parse_tree_exact (x : list nat) (tau : raw_parse_tree nat nat)
  : parse_tree G x tau <-> (x = [0; 0] /\ tau = tau_aa) \/ (x = [0; 1] /\ tau = tau_ab).
Proof.
  split.
  - intros [VALID ROOT YIELD]. destruct tau as [t | A taus]; [discriminate | ].
    simpl in ROOT. injection ROOT as ->. inv VALID. enumerate_membership RULE.
    + assert (CHILDREN' : taus = [PtNode (of_N 1) []; PtLeaf (of_T 0); PtLeaf (of_T 0)]).
      { eapply _start_children; [now left | reflexivity || assumption | exact CHILDREN]. }
      subst taus. left. split; [exact (_yield_word x 0 YIELD) | reflexivity].
    + assert (CHILDREN' : taus = [PtNode (of_N 2) []; PtLeaf (of_T 0); PtLeaf (of_T 1)]).
      { eapply _start_children; [now right | reflexivity || assumption | exact CHILDREN]. }
      subst taus. right. split; [exact (_yield_word x 1 YIELD) | reflexivity].
  - intros [[-> ->] | [-> ->]]; econs; try reflexivity; repeat first [eapply tree_valid_node | eapply tree_valid_leaf | eapply forest_valid_cons | eapply forest_valid_nil]; simpl; tauto.
Qed.

Corollary grammar_unambiguous (x : list nat) (tau : raw_parse_tree nat nat) (tau' : raw_parse_tree nat nat)
  (PARSE : parse_tree G x tau)
  (PARSE' : parse_tree G x tau')
  : tau = tau'.
Proof.
  rewrite parse_tree_exact in PARSE, PARSE'. intuition congruence.
Qed.

Theorem language_exact (x : list nat)
  : x \in language G <-> x = [0; 0] \/ x = [0; 1].
Proof.
  rewrite <- parse_tree_language_iff by exact grammar_well_formed.
  split.
  - intros [tau PARSE]. rewrite parse_tree_exact in PARSE. tauto.
  - intros [-> | ->].
    + exists tau_aa. rewrite parse_tree_exact. now left.
    + exists tau_ab. rewrite parse_tree_exact. now right.
Qed.

Corollary context_A
  : rtc (rm_derive G) [inl start_symbol'] [inl (of_N 1); tm 0; tm 0; inr EOF].
Proof.
  apply rm_derives_start_production with (omega := [inl (of_N 1); tm 0; tm 0]). simpl; tauto.
Qed.

Corollary context_B
  : rtc (rm_derive G) [inl start_symbol'] [inl (of_N 2); tm 0; tm 1; inr EOF].
Proof.
  apply rm_derives_start_production with (omega := [inl (of_N 2); tm 0; tm 1]). simpl; tauto.
Qed.

Lemma reduce_A
  : lr1_reduction G [] (of_T 0) (of_N 1) [].
Proof.
  eapply lr1_reduction_intro with (alpha := []) (z := [of_T 0; EOF]); try reflexivity.
  - simpl; tauto.
  - discriminate.
  - econs.
  - repeat econs; simpl; tauto.
  - exact context_A.
Qed.

Lemma reduce_B
  : lr1_reduction G [] (of_T 0) (of_N 2) [].
Proof.
  eapply lr1_reduction_intro with (alpha := []) (z := [of_T 1; EOF]); try reflexivity.
  - simpl; tauto.
  - discriminate.
  - econs.
  - repeat econs; simpl; tauto.
  - exact context_B.
Qed.

Theorem grammar_not_LR1
  : ~ isLR1 G.
Proof.
  intros LR1.
  assert (STEP : rm_derive G [inl (of_N 1); tm 0; tm 0; inr EOF] [tm 0; tm 0; inr EOF]).
  { eapply rm_derive_intro with (alpha := []) (z := [of_T 0; of_T 0; EOF]) (omega := []); repeat econs; simpl; tauto. }
  assert (STEP' : rm_derive G [inl (of_N 2); tm 0; tm 1; inr EOF] [tm 0; tm 1; inr EOF]).
  { eapply rm_derive_intro with (alpha := []) (z := [of_T 0; of_T 1; EOF]) (omega := []); repeat econs; simpl; tauto. }
  pose proof (LR1 [] [] [] (of_N 1) (of_N 2) [of_T 0; of_T 0; EOF] [of_T 0; of_T 1; EOF] [of_T 0; of_T 1; EOF] context_A STEP context_B STEP' eq_refl) as [IMPOSSIBLE _].
  discriminate.
Qed.

Corollary unambiguous_non_LR1
  : (forall x : list nat, forall tau : raw_parse_tree nat nat, forall tau' : raw_parse_tree nat nat, parse_tree G x tau -> parse_tree G x tau' -> tau = tau') /\ ~ isLR1 G.
Proof.
  split; [exact grammar_unambiguous | exact grammar_not_LR1].
Qed.

Definition build_diagnostic : option (nat * T_aug nat * list (PGS.action nat nat)) :=
  match PGS.build G with
  | inl (PGS.ReduceReduceConflict q t actions) => Some (q, t, actions)
  | _ => None
  end.

Example generated_reduce_reduce
  : build_diagnostic = Some (1, of_T 0, [PGS.Reduce (of_N 1) []; PGS.Reduce (of_N 2) []]).
Proof.
  vm_compute. reflexivity.
Qed.

Example initial_state
  : (LALR1.construct G).(LALR1.lr0).(LR0.start_state) = 1.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary candidate_A
  : grammar_candidate G [] (of_T 0) (GrammarReduce (of_N 1) []).
Proof.
  apply lr1_reduction_candidate. exact reduce_A.
Qed.

Corollary candidate_B
  : grammar_candidate G [] (of_T 0) (GrammarReduce (of_N 2) []).
Proof.
  apply lr1_reduction_candidate. exact reduce_B.
Qed.

Theorem grammar_not_LALR1
  : ~ isLALR1 G.
Proof.
  intros LALR.
  pose proof (LALR [] (of_T 0) (GrammarReduce (of_N 1) []) (GrammarReduce (of_N 2) []) (L.Forall_nil _) candidate_A candidate_B) as IMPOSSIBLE.
  discriminate.
Qed.

Example initial_candidates
  : PGS.candidates G (LALR1.construct G) 1 (of_T 0) = [PGS.Reduce (of_N 1) []; PGS.Reduce (of_N 2) []].
Proof.
  vm_compute. reflexivity.
Qed.

Theorem no_initial_shift (t : T_aug nat)
  : ~ grammar_candidate G [] t GrammarShift.
Proof.
  intros SHIFT. inv SHIFT.
  pose proof (LR0Item.goto_word_valid_prefix_iff G [] I grammar_well_formed grammar_productive) as PREFIX'.
  rewrite <- PREFIX' in PREFIX. vm_compute in PREFIX.
  repeat destruct PREFIX as [PREFIX | PREFIX]; try contradiction; subst I; discriminate NEXT.
Qed.

Definition witness_A : NotLR1.witness nat nat :=
  NotLR1.ReduceWitness (of_N 1) [] [] [of_T 0; EOF] [0; 1].

Definition witness_B : NotLR1.witness nat nat :=
  NotLR1.ReduceWitness (of_N 2) [] [] [of_T 1; EOF] [0; 2].

Definition certificate : NotLR1.t nat nat :=
  NotLR1.mk [] (of_T 0) witness_A witness_B.

Example certificate_accepted
  : NotLR1.check G certificate = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary certified_not_LR1
  : ~ isLR1 G.
Proof.
  exact (NotLR1.check_sound G certificate grammar_well_formed grammar_productive certificate_accepted).
Qed.

Example duplicate_action_rejected
  : NotLR1.check G (NotLR1.mk [] (of_T 0) witness_A witness_A) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example wrong_prefix_rejected
  : NotLR1.check G (NotLR1.mk [tm 0] (of_T 0) witness_A witness_B) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example wrong_lookahead_rejected
  : NotLR1.check G (NotLR1.mk [] (of_T 1) witness_A witness_B) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example wrong_replay_rejected
  : NotLR1.check G (NotLR1.mk [] (of_T 0) witness_A (NotLR1.ReduceWitness (of_N 2) [] [] [of_T 1; EOF] [0; 1])) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example nonexistent_rule_rejected
  : NotLR1.check G (NotLR1.mk [] (of_T 0) witness_A (NotLR1.ReduceWitness (of_N 2) [] [] [of_T 1; EOF] [0; 99])) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem no_ambiguity_witness
  : ~ exists x : list nat, exists tau : raw_parse_tree nat nat, exists tau' : raw_parse_tree nat nat, parse_tree G x tau /\ parse_tree G x tau' /\ tau ≠ tau'.
Proof.
  intros (x & tau & tau' & PARSE & PARSE' & DIFFERENT).
  apply DIFFERENT. exact (grammar_unambiguous x tau tau' PARSE PARSE').
Qed.

End UnambiguousNotLR1.

Module LR1NotLALR.

#[local] Abbreviation Sigma := (N_aug nat + T_aug nat)%type.

Definition tm (t : nat) : Sigma :=
  inr (of_T t).

Definition rules : list (nat * list (nat + nat)) :=
  [ (0, [inr 0; inl 1; inr 3])
  ; (0, [inr 1; inl 1; inr 4])
  ; (0, [inr 0; inl 2; inr 4])
  ; (0, [inr 1; inl 2; inr 3])
  ; (1, [inr 2])
  ; (2, [inr 2])
  ].

Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1; 2] [0; 1; 2; 3; 4] rules 0 (fun _ => None) (fun _ => None).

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

Definition _contexts : list (list Sigma * N_aug nat * list (T_aug nat)) :=
  [ ([], start_symbol', [])
  ; ([], of_N 0, [EOF])
  ; ([tm 0], of_N 1, [of_T 3; EOF])
  ; ([tm 1], of_N 1, [of_T 4; EOF])
  ; ([tm 0], of_N 2, [of_T 4; EOF])
  ; ([tm 1], of_N 2, [of_T 3; EOF])
  ].

Lemma _rightmost_context (alpha : list Sigma) (A : N_aug nat) (z : list (T_aug nat))
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
  : L.In (alpha, A, z) _contexts.
Proof.
  remember (alpha ++ inl A :: map inr z) as gamma eqn: EQ.
  revert alpha A z EQ. induction CONTEXT as [ | gamma gamma' CONTEXT IH STEP]; intros alpha A z EQ.
  - destruct alpha as [ | X alpha]; [ | now destruct alpha].
    simpl in EQ. injection EQ as <- EQ. destruct z; [now left | discriminate].
  - destruct STEP as [beta y B omega BETA DECLARED RULE].
    rewrite word_terminal_string with (G := G) in EQ, IH.
    assert (IN : L.In (beta, B, y) _contexts) by now eapply IH.
    enumerate_membership IN; enumerate_membership RULE.
    all: repeat (destruct alpha as [ | X alpha]; simpl in EQ; first [discriminate EQ | injection EQ as <- EQ]).
    all: repeat (destruct z as [ | t z]; simpl in EQ; first [discriminate EQ | injection EQ as <- EQ | solve [simpl; tauto]]).
Qed.

Definition _reductions : list (list Sigma * T_aug nat * N_aug nat * list Sigma) :=
  [ ([tm 0; inl (of_N 1); tm 3], EOF, of_N 0, [tm 0; inl (of_N 1); tm 3])
  ; ([tm 1; inl (of_N 1); tm 4], EOF, of_N 0, [tm 1; inl (of_N 1); tm 4])
  ; ([tm 0; inl (of_N 2); tm 4], EOF, of_N 0, [tm 0; inl (of_N 2); tm 4])
  ; ([tm 1; inl (of_N 2); tm 3], EOF, of_N 0, [tm 1; inl (of_N 2); tm 3])
  ; ([tm 0; tm 2], of_T 3, of_N 1, [tm 2])
  ; ([tm 1; tm 2], of_T 4, of_N 1, [tm 2])
  ; ([tm 0; tm 2], of_T 4, of_N 2, [tm 2])
  ; ([tm 1; tm 2], of_T 3, of_N 2, [tm 2])
  ].

Lemma _reduction_cases (gamma : list Sigma) (t : T_aug nat) (A : N_aug nat) (omega : list Sigma)
  (REDUCE : lr1_reduction G gamma t A omega)
  : L.In (gamma, t, A, omega) _reductions.
Proof.
  destruct REDUCE as [alpha z RULE SOURCE ALPHA TERMINALS PREFIX CONTEXT].
  assert (IN : L.In (alpha, A, t :: z) _contexts) by now eapply _rightmost_context.
  enumerate_membership IN; enumerate_membership RULE; try subst gamma; simpl; tauto.
Qed.

Theorem actions_unique
  : lr1_actions_unique G.
Proof.
  econs.
  - intros gamma t A omega A' omega' SYMBOLS REDUCE REDUCE'.
    obtain IN with REDUCE by _reduction_cases.
    obtain IN' with REDUCE' by _reduction_cases.
    enumerate_membership IN; enumerate_membership IN'; now split.
  - intros gamma t A omega I SYMBOLS REDUCE PREFIX NEXT.
    obtain IN with REDUCE by _reduction_cases.
    pose proof (LR0Item.goto_word_valid_prefix_iff G gamma I grammar_well_formed grammar_productive) as PREFIX'.
    rewrite <- PREFIX' in PREFIX.
    enumerate_membership IN; vm_compute in PREFIX; repeat destruct PREFIX as [PREFIX | PREFIX]; try contradiction; inv PREFIX; discriminate.
Qed.

Corollary grammar_lr1
  : isLR1 G.
Proof.
  eapply lr1_actions_unique_isLR1 with (N_hasEqDec := HsOrd_implies_EqDec HsOrd_nat) (T_hasEqDec := HsOrd_implies_EqDec HsOrd_nat); [exact grammar_well_formed | exact grammar_productive | exact actions_unique].
Qed.

Definition ac : list Sigma :=
  [tm 0; tm 2].

Definition bc : list Sigma :=
  [tm 1; tm 2].

Lemma core_items (I : LR0Item.t)
  : (LR0Item.valid_prefix G ac I <-> I = (5, 1) \/ I = (6, 1)) /\ (LR0Item.valid_prefix G bc I <-> I = (5, 1) \/ I = (6, 1)).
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

Lemma _inner_reduction (t : nat) (t' : nat) (A : nat)
  (RULE : L.In (of_N 0, [tm t; inl (of_N A); tm t']) (production_rules (G_aug G)))
  (RULE' : L.In (of_N A, [tm 2]) (production_rules (G_aug G)))
  : lr1_reduction G [tm t; tm 2] (of_T t') (of_N A) [tm 2].
Proof.
  pose proof (G_aug_isCFG G grammar_well_formed) as [_ RULES].
  obtain [_ SYMBOLS] with RULE by RULES. rewrite !L.Forall_cons_iff in SYMBOLS.
  destruct SYMBOLS as (PREFIX & _ & LOOKAHEAD & _). rewrite in_vocabulary_iff in LOOKAHEAD.
  eapply lr1_reduction_intro with (alpha := [tm t]) (z := [EOF]); [exact RULE' | discriminate | | | reflexivity | ].
  - econs; [exact PREFIX | econs].
  - econs; [exact LOOKAHEAD | ]. econs; [now left | econs].
  - exact (rm_derives_start_production G [tm t; inl (of_N A); tm t'] RULE).
Qed.

Corollary ac_d_reduce_A
  : lr1_reduction G ac (of_T 3) (of_N 1) [tm 2].
Proof.
  eapply _inner_reduction; simpl; tauto.
Qed.

Corollary bc_d_reduce_B
  : lr1_reduction G bc (of_T 3) (of_N 2) [tm 2].
Proof.
  eapply _inner_reduction; simpl; tauto.
Qed.

Theorem grammar_not_lalr1
  : ~ isLALR1 G.
Proof.
  intros LALR.
  assert (CANDIDATE : grammar_candidate G ac (of_T 3) (GrammarReduce (of_N 1) [tm 2])).
  { eapply lr1_reduction_candidate. exact ac_d_reduce_A. }
  assert (CANDIDATE' : grammar_candidate G ac (of_T 3) (GrammarReduce (of_N 2) [tm 2])).
  { eapply lr1_reduction_same_core_candidate; [exact ac_bc_same_core | exact bc_d_reduce_B]. }
  assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) ac).
  { unfold ac. rewrite !L.Forall_cons_iff. splits; [ | | econs]; simpl; tauto. }
  obtain EQ with SYMBOLS CANDIDATE CANDIDATE' by LALR. discriminate.
Qed.

Example build_reports_reduce_reduce
  : match PGS.build G with inl (PGS.ReduceReduceConflict _ _ _) => true | _ => false end = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary every_notlr1_certificate_rejected (cert : NotLR1.t nat nat)
  : NotLR1.check G cert = false.
Proof.
  exact (NotLR1.LR1_rejects G cert grammar_well_formed grammar_productive grammar_lr1).
Qed.

Definition witness_A_ac_d : NotLR1.witness nat nat :=
  NotLR1.ReduceWitness (of_N 1) [tm 2] [tm 0] [EOF] [0; 1].

Definition witness_B_bc_d : NotLR1.witness nat nat :=
  NotLR1.ReduceWitness (of_N 2) [tm 2] [tm 1] [EOF] [0; 4].

Example exact_witness_A_accepted
  : NotLR1.check_witness G ac (of_T 3) witness_A_ac_d = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example exact_witness_B_accepted
  : NotLR1.check_witness G bc (of_T 3) witness_B_bc_d = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example merged_witness_B_rejected
  : NotLR1.check_witness G ac (of_T 3) witness_B_bc_d = false.
Proof.
  vm_compute. reflexivity.
Qed.

Definition spurious_notlr1_certificate : NotLR1.t nat nat :=
  NotLR1.mk ac (of_T 3) witness_A_ac_d witness_B_bc_d.

Example spurious_notlr1_certificate_rejected
  : NotLR1.check G spurious_notlr1_certificate = false.
Proof.
  vm_compute. reflexivity.
Qed.

End LR1NotLALR.

Module AmbiguousExpression.

#[local] Abbreviation Sigma := (N_aug nat + T_aug nat)%type.

(** E = 0; a = 0, plus = 1. Priorities are absent. *)
Definition rules : list (nat * list (nat + nat)) :=
  [(0, [inl 0; inr 1; inl 0]); (0, [inr 0])].

Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0] [0; 1] rules 0 (fun _ => None) (fun _ => None).

Definition tm (t : nat) : Sigma :=
  inr (of_T t).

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

Definition atom : raw_parse_tree nat nat :=
  PtNode (of_N 0) [PtLeaf (of_T 0)].

Definition plus (tau : raw_parse_tree nat nat) (tau' : raw_parse_tree nat nat) : raw_parse_tree nat nat :=
  PtNode (of_N 0) [tau; PtLeaf (of_T 1); tau'].

Definition tau_left : raw_parse_tree nat nat :=
  plus (plus atom atom) atom.

Definition tau_right : raw_parse_tree nat nat :=
  plus atom (plus atom atom).

Definition word : list nat :=
  [0; 1; 0; 1; 0].

Definition ambiguity_certificate : Ambiguity.t nat nat :=
  Ambiguity.mk word tau_left tau_right.

Example ambiguity_accepted
  : Ambiguity.check G ambiguity_certificate = true.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem distinct_trees
  : parse_tree G word tau_left /\ parse_tree G word tau_right /\ tau_left ≠ tau_right.
Proof.
  splits.
  - pose proof (TreeCheck.parse_treeb_spec G word tau_left) as PARSE. rewrite <- PARSE. vm_compute. reflexivity.
  - pose proof (TreeCheck.parse_treeb_spec G word tau_right) as PARSE. rewrite <- PARSE. vm_compute. reflexivity.
  - discriminate.
Qed.

Corollary grammar_ambiguous
  : exists x : list nat, exists tau : raw_parse_tree nat nat, exists tau' : raw_parse_tree nat nat, parse_tree G x tau /\ parse_tree G x tau' /\ tau ≠ tau'.
Proof.
  exact (Ambiguity.check_sound G ambiguity_certificate ambiguity_accepted).
Qed.

Definition prefix : list Sigma :=
  [inl (of_N 0); tm 1; inl (of_N 0)].

Definition reduction : NotLR1.witness nat nat :=
  NotLR1.ReduceWitness (of_N 0) prefix [] [of_T 0; EOF] [0; 1; 2].

Definition not_lr1_certificate : NotLR1.t nat nat :=
  NotLR1.mk prefix (of_T 1) (NotLR1.ShiftWitness (1, 1)) reduction.

Example not_lr1_accepted
  : NotLR1.check G not_lr1_certificate = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary grammar_not_lr1
  : ~ isLR1 G.
Proof.
  exact (NotLR1.check_sound G not_lr1_certificate grammar_well_formed grammar_productive not_lr1_accepted).
Qed.

Theorem grammar_not_lalr1
  : ~ isLALR1 G.
Proof.
  intros LALR. apply grammar_not_lr1.
  eapply grammar_LALR1_isLR1 with (N_hasEqDec := HsOrd_implies_EqDec HsOrd_nat) (T_hasEqDec := HsOrd_implies_EqDec HsOrd_nat); [exact grammar_well_formed | exact grammar_productive | exact LALR].
Qed.

Example build_reports_shift_reduce
  : match PGS.build G with inl (PGS.ShiftReduceConflict _ _ _) => true | _ => false end = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example reversed_certificate_accepted
  : NotLR1.check G (NotLR1.mk prefix (of_T 1) reduction (NotLR1.ShiftWitness (1, 1))) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example identical_trees_rejected
  : Ambiguity.check G (Ambiguity.mk word tau_left tau_left) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example different_yield_rejected
  : Ambiguity.check G (Ambiguity.mk [0] tau_left tau_right) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example invalid_tree_rejected
  : Ambiguity.check G (Ambiguity.mk word tau_left (PtNode (of_N 0) [PtLeaf (of_T 0); PtLeaf (of_T 1); PtLeaf (of_T 0); PtLeaf (of_T 1); PtLeaf (of_T 0)])) = false.
Proof.
  vm_compute. reflexivity.
Qed.

End AmbiguousExpression.

Module NotLR1Mutations.

Example invalid_shift_item_rejected
  : NotLR1.check_witness UnambiguousNotLR1.G [] (of_T 0) (NotLR1.ShiftWitness (99, 0)) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example augmented_start_reduction_rejected
  : NotLR1.check_witness UnambiguousNotLR1.G [inl (of_N 0); inr EOF] EOF (NotLR1.ReduceWitness start_symbol' [inl (of_N 0); inr EOF] [] [] []) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example undeclared_prefix_nonterminal_rejected
  : NotLR1.check UnambiguousNotLR1.G (NotLR1.mk [inl (of_N 99)] (of_T 0) UnambiguousNotLR1.witness_A UnambiguousNotLR1.witness_B) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example undeclared_lookahead_rejected
  : NotLR1.check UnambiguousNotLR1.G (NotLR1.mk [] (of_T 99) UnambiguousNotLR1.witness_A UnambiguousNotLR1.witness_B) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example undeclared_reduction_nonterminal_rejected
  : NotLR1.check_witness UnambiguousNotLR1.G [] (of_T 0) (NotLR1.ReduceWitness (of_N 99) [] [] [of_T 0; EOF] [0; 1]) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example undeclared_replay_suffix_rejected
  : NotLR1.check_witness UnambiguousNotLR1.G [] (of_T 0) (NotLR1.ReduceWitness (of_N 1) [] [] [of_T 99; EOF] [0; 1]) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Module DuplicateContext.

(** A duplicated S production changes evidence encodings, but not the
    semantic reduction A -> epsilon. *)
Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1; 2] [0; 1] (UnambiguousNotLR1.rules ++ [(0, [inl 1; inr 0; inr 0])]) 0 (fun _ => None) (fun _ => None).

Definition witness : NotLR1.witness nat nat :=
  NotLR1.ReduceWitness (of_N 1) [] [] [of_T 0; EOF] [0; 1].

Definition witness' : NotLR1.witness nat nat :=
  NotLR1.ReduceWitness (of_N 1) [] [] [of_T 0; EOF] [0; 5].

Example first_evidence_accepted
  : NotLR1.check_witness G [] (of_T 0) witness = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example second_evidence_accepted
  : NotLR1.check_witness G [] (of_T 0) witness' = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example evidence_encodings_distinct
  : witness ≠ witness'.
Proof.
  discriminate.
Qed.

Example semantic_actions_equal
  : NotLR1.different witness witness' = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example same_action_with_different_evidence_rejected
  : NotLR1.check G (NotLR1.mk [] (of_T 0) witness witness') = false.
Proof.
  vm_compute. reflexivity.
Qed.

End DuplicateContext.

Module MultipleShiftItems.

Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0] [0; 1] [(0, [inr 0]); (0, [inr 0; inr 1])] 0 (fun _ => None) (fun _ => None).

Definition witness : NotLR1.witness nat nat :=
  NotLR1.ShiftWitness (1, 0).

Definition witness' : NotLR1.witness nat nat :=
  NotLR1.ShiftWitness (2, 0).

Example first_shift_accepted
  : NotLR1.check_witness G [] (of_T 0) witness = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example second_shift_accepted
  : NotLR1.check_witness G [] (of_T 0) witness' = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example same_shift_action_rejected
  : NotLR1.check G (NotLR1.mk [] (of_T 0) witness witness') = false.
Proof.
  vm_compute. reflexivity.
Qed.

End MultipleShiftItems.

Module RightmostEnforcement.

(** S -> A B a, A -> epsilon, B -> epsilon. *)
Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1; 2] [0] [(0, [inl 1; inl 2; inr 0]); (1, []); (2, [])] 0 (fun _ => None) (fun _ => None).

Example valid_rightmost_replay
  : ConflictReplay.rm_replay G [0; 1; 3; 2] = Some [inr (of_T 0); inr EOF].
Proof.
  vm_compute. reflexivity.
Qed.

Example leftmost_step_rejected
  : ConflictReplay.rm_replay G [0; 1; 2] = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example terminal_only_step_rejected
  : ConflictReplay.rm_replay G [0; 1; 3; 2; 3] = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example rule_index_out_of_range_rejected
  : ConflictReplay.rm_replay G [0; 1; 99] = None.
Proof.
  vm_compute. reflexivity.
Qed.

End RightmostEnforcement.

Module ShiftReduceOrders.

(** S -> A a | a, A -> epsilon has a genuine shift/reduce conflict. *)
Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1] [0] [(0, [inl 1; inr 0]); (0, [inr 0]); (1, [])] 0 (fun _ => None) (fun _ => None).

Definition witness : NotLR1.witness nat nat :=
  NotLR1.ShiftWitness (2, 0).

Definition witness' : NotLR1.witness nat nat :=
  NotLR1.ReduceWitness (of_N 1) [] [] [EOF] [0; 1].

Example shift_reduce_order_accepted
  : NotLR1.check G (NotLR1.mk [] (of_T 0) witness witness') = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example reduce_shift_order_accepted
  : NotLR1.check G (NotLR1.mk [] (of_T 0) witness' witness) = true.
Proof.
  vm_compute. reflexivity.
Qed.

End ShiftReduceOrders.

End NotLR1Mutations.

Module LALRCertificateRegression.

Example equal_cores_accepted
  : NotLALR1.same_coreb LR1NotLALR.G LR1NotLALR.ac LR1NotLALR.bc = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example unequal_cores_rejected
  : NotLALR1.same_coreb LR1NotLALR.G LR1NotLALR.ac [] = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example merged_candidate_accepted
  : NotLALR1.check_witness LR1NotLALR.G LR1NotLALR.ac (of_T 3) LR1NotLALR.witness_B_bc_d = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example merged_candidate_not_exact
  : NotLR1.check_witness LR1NotLALR.G LR1NotLALR.ac (of_T 3) LR1NotLALR.witness_B_bc_d = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example lalr_only_certificate_accepted
  : NotLALR1.check LR1NotLALR.G LR1NotLALR.spurious_notlr1_certificate = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example lalr_only_certificate_rejected_as_notlr1
  : NotLR1.check LR1NotLALR.G LR1NotLALR.spurious_notlr1_certificate = false.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem certified_not_LALR1_but_LR1
  : ~ isLALR1 LR1NotLALR.G /\ isLR1 LR1NotLALR.G.
Proof.
  split.
  - exact (NotLALR1.check_sound LR1NotLALR.G LR1NotLALR.spurious_notlr1_certificate LR1NotLALR.grammar_well_formed LR1NotLALR.grammar_productive lalr_only_certificate_accepted).
  - exact LR1NotLALR.grammar_lr1.
Qed.

Example unrelated_prefix_rejected
  : NotLALR1.check LR1NotLALR.G (NotLR1.mk [] (of_T 3) LR1NotLALR.witness_A_ac_d LR1NotLALR.witness_B_bc_d) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example unambiguous_notlr1_certificate_also_notlalr1
  : NotLALR1.check UnambiguousNotLR1.G UnambiguousNotLR1.certificate = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary unambiguous_notlr1_certified_notlalr1
  : ~ isLALR1 UnambiguousNotLR1.G.
Proof.
  exact (NotLALR1.check_sound UnambiguousNotLR1.G UnambiguousNotLR1.certificate UnambiguousNotLR1.grammar_well_formed UnambiguousNotLR1.grammar_productive unambiguous_notlr1_certificate_also_notlalr1).
Qed.

End LALRCertificateRegression.

Module ClassificationRegression.

Theorem all_ambiguity_certificates_rejected (cert : Ambiguity.t nat nat)
  : Ambiguity.check UnambiguousNotLR1.G cert = false.
Proof.
  destruct (Ambiguity.check UnambiguousNotLR1.G cert) eqn: CHECK; [ | reflexivity].
  exfalso. apply UnambiguousNotLR1.no_ambiguity_witness.
  exact (Ambiguity.check_sound UnambiguousNotLR1.G cert CHECK).
Qed.

Corollary notlr1_accepted_while_every_ambiguity_certificate_rejected
  : NotLR1.check UnambiguousNotLR1.G UnambiguousNotLR1.certificate = true /\ forall cert : Ambiguity.t nat nat, Ambiguity.check UnambiguousNotLR1.G cert = false.
Proof.
  split; [exact UnambiguousNotLR1.certificate_accepted | exact all_ambiguity_certificates_rejected].
Qed.

Example ambiguous_grammar_notlalr_certificate_accepted
  : NotLALR1.check AmbiguousExpression.G AmbiguousExpression.not_lr1_certificate = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary ambiguous_grammar_accepts_all_three_labels
  : NotLALR1.check AmbiguousExpression.G AmbiguousExpression.not_lr1_certificate = true /\ NotLR1.check AmbiguousExpression.G AmbiguousExpression.not_lr1_certificate = true /\ Ambiguity.check AmbiguousExpression.G AmbiguousExpression.ambiguity_certificate = true.
Proof.
  splits; [exact ambiguous_grammar_notlalr_certificate_accepted | exact AmbiguousExpression.not_lr1_accepted | exact AmbiguousExpression.ambiguity_accepted].
Qed.

Corollary lalr_only_accepted_while_every_notlr1_certificate_rejected
  : NotLALR1.check LR1NotLALR.G LR1NotLALR.spurious_notlr1_certificate = true /\ forall cert : NotLR1.t nat nat, NotLR1.check LR1NotLALR.G cert = false.
Proof.
  split; [exact LALRCertificateRegression.lalr_only_certificate_accepted | exact LR1NotLALR.every_notlr1_certificate_rejected].
Qed.

End ClassificationRegression.

Module GeneratedExplanations.

Definition diagnostic (G : CFG.t nat nat) (depth : nat) : option (Explanation.t nat nat) :=
  either snd (fun _ => None) (build_explained G depth).

Example lalr_only
  : match diagnostic LR1NotLALR.G 2 with Some (Explanation.NotLALR cert) => NotLALR1.check LR1NotLALR.G cert | _ => false end = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example merged_prefix_is_shortest
  : match PGS.build LR1NotLALR.G, diagnostic LR1NotLALR.G 2 with inl (PGS.ReduceReduceConflict q _ _), Some (Explanation.NotLALR cert) => Explanation.shortest_prefix LR1NotLALR.G q = Some LR1NotLALR.bc /\ cert.(NotLR1.prefix) = LR1NotLALR.bc | _, _ => False end.
Proof.
  vm_compute. now split.
Qed.

Example exact_conflict
  : match diagnostic UnambiguousNotLR1.G 2 with Some (Explanation.NotLR cert) => NotLR1.check UnambiguousNotLR1.G cert | _ => false end = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** An ambiguous grammar also has a certificate at the reported cell.
    It comes first, and the ambiguity search still finds two trees. *)
Example ambiguous_sum
  : match diagnostic AmbiguousExpression.G 3 with Some (Explanation.NotLR cert) => NotLR1.check AmbiguousExpression.G cert | _ => false end = true /\ L.existsb (Explanation.check AmbiguousExpression.G) (Explanation.ambiguities AmbiguousExpression.G 3) = true.
Proof.
  vm_compute. now split.
Qed.

Example exhausted
  : diagnostic AmbiguousExpression.G 0 = None.
Proof.
  vm_compute. reflexivity.
Qed.

(** Terminals 0 through 6 denote if, a, then, else, c, d and b. *)
Definition dangling_else : CFG.t nat nat :=
  CFG.mk nat nat [0; 1] (L.seq 0 7) [(0, [inr 0; inl 1; inr 2; inl 0]); (0, [inr 0; inl 1; inr 2; inl 0; inr 3; inl 0]); (0, [inr 4]); (0, [inr 5]); (1, [inr 1]); (1, [inr 6])] 0 (fun _ => None) (fun _ => None).

Example ambiguous_else
  : match diagnostic dangling_else 3 with Some (Explanation.NotLR cert) => NotLR1.check dangling_else cert | _ => false end = true.
Proof.
  vm_compute. reflexivity.
Qed.

Definition nested_if (result : Explanation.t nat nat) : bool :=
  match result with
  | Explanation.Ambiguous cert => Prelude.eqb cert.(Ambiguity.input) [0; 1; 2; 0; 6; 2; 4; 3; 5] && Ambiguity.check dangling_else cert
  | _ => false
  end.

Example if_a_then_if_b_then_c_else_d
  : L.existsb nested_if (Explanation.ambiguities dangling_else 3) = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** S = 0, A = 1, B = 2, C = 3 and D = 4; a = 0 and b = 1. Generation
    reports the reduce-reduce conflict of A and B on a. The grammar is
    ambiguous only on b, and the explanation is the one of the cell. *)
Definition cell_first : CFG.t nat nat :=
  CFG.mk nat nat [0; 1; 2; 3; 4] [0; 1] [(0, [inl 1; inr 0; inr 0]); (0, [inl 2; inr 0; inr 1]); (0, [inl 3; inr 1]); (0, [inl 4; inr 1]); (1, []); (2, []); (3, []); (4, [])] 0 (fun _ => None) (fun _ => None).

Example reported_cell_first
  : match PGS.build cell_first, diagnostic cell_first 2 with inl (PGS.ReduceReduceConflict _ t _), Some (Explanation.NotLR cert) => cert.(NotLR1.lookahead) = t /\ NotLR1.check cell_first cert = true /\ L.existsb (Explanation.check cell_first) (Explanation.ambiguities cell_first 2) = true | _, _ => False end.
Proof.
  vm_compute. now splits.
Qed.

End GeneratedExplanations.
