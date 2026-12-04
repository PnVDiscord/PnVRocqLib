Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.HsOrd.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.
Require Import PnV.System.AdvancedPGS.

Module PGSPriorityExamples.

Import FactsAboutCFG.
Import AdvancedPGS.

(** In the grammar [A -> atom | A + A | A * A], tokens 0, 1 and 2 stand for
    [atom], [+] and [*]. Multiplication binds more tightly than addition. *)
Definition terminal_priority (assoc : CFG.assoc) (t : nat) : option (nat * CFG.assoc) :=
  match t with
  | 1 => Some (0, assoc)
  | 2 => Some (1, CFG.LeftAssoc)
  | _ => None
  end.

Definition production_priority (rho : nat * list (nat + nat)) : option nat :=
  match snd rho with
  | [inl _; inr 1; inl _] => Some 0
  | [inl _; inr 2; inl _] => Some 1
  | _ => None
  end.

Definition grammar (assoc : CFG.assoc) : CFG.t nat nat :=
  CFG.mk nat nat [0] [0; 1; 2] [(0, [inr 0]); (0, [inl 0; inr 1; inl 0]); (0, [inl 0; inr 2; inl 0])] 0 (terminal_priority assoc) production_priority.

Definition atom : raw_parse_tree nat nat :=
  PtNode (of_N 0) [PtLeaf (of_T 0)].

Definition binary (t : nat) (tau : raw_parse_tree nat nat) (tau' : raw_parse_tree nat nat) : raw_parse_tree nat nat :=
  PtNode (of_N 0) [tau; PtLeaf (of_T t); tau'].

Definition parse (assoc : CFG.assoc) (x : list nat) : option (PGS.ParseError nat nat + raw_parse_tree nat nat) :=
  either (fun _ => None) (fun prepared => Some (PGS.run prepared x)) (PGS.build_prepared (grammar assoc)).

Example left_associative
  : parse CFG.LeftAssoc [0; 1; 0; 1; 0] = Some (inr (binary 1 (binary 1 atom atom) atom)).
Proof.
  vm_compute. reflexivity.
Qed.

Example right_associative
  : parse CFG.RightAssoc [0; 1; 0; 1; 0] = Some (inr (binary 1 atom (binary 1 atom atom))).
Proof.
  vm_compute. reflexivity.
Qed.

Example nonassociative
  : exists q : nat, parse CFG.NonAssoc [0; 1; 0; 1; 0] = Some (inl (PGS.UnexpectedToken q (of_T 1))).
Proof.
  eexists. vm_compute. reflexivity.
Qed.

Example mixed_priority
  : parse CFG.LeftAssoc [0; 1; 0; 2; 0] = Some (inr (binary 1 atom (binary 2 atom atom))).
Proof.
  vm_compute. reflexivity.
Qed.

(** The other grouping is also a parse of the very same input and grammar. *)
Example mixed_priority_alternative
  : parse_tree (grammar CFG.LeftAssoc) [0; 1; 0; 2; 0] (binary 2 (binary 1 atom atom) atom).
Proof.
  econs; [ | reflexivity | reflexivity].
  unfold binary, atom. repeat first [eapply tree_valid_node | eapply tree_valid_leaf | eapply forest_valid_cons | eapply forest_valid_nil]; simpl; tauto.
Qed.

(** In the alternative tree the left child reduces at [A + A] with [*]
    still unread. The item [A -> A . * A] permits a competing shift. *)
Lemma shift_before_multiplication
  : grammar_candidate (grammar CFG.LeftAssoc) [inl (of_N 0); inr (of_T 1); inl (of_N 0)] (of_T 2) GrammarShift.
Proof.
  eapply grammar_candidate_shift with (I := (3, 1)); [ | reflexivity].
  eapply LR0Item.valid_prefix_intro with (A := of_N 0) (alpha := [inl (of_N 0); inr (of_T 1)]) (beta := [inl (of_N 0)]) (omega := [inr (of_T 2); inl (of_N 0)]) (z := [EOF]); try reflexivity.
  - repeat econs; simpl; tauto.
  - repeat econs; simpl; tauto.
  - eapply rtc_step with (y := [inl (of_N 0); inr EOF]).
    + econs 2; [econs 1 | ].
      eapply rm_derive_intro with (alpha := []) (z := []) (omega := [inl (of_N 0); inr EOF]); try econs; simpl; tauto.
    + eapply rm_derive_intro with (alpha := []) (z := [EOF]) (omega := [inl (of_N 0); inr (of_T 1); inl (of_N 0)]); repeat econs; simpl; tauto.
Qed.

Example premature_addition
  : priority_violation (grammar CFG.LeftAssoc) [inl (of_N 0); inr (of_T 1); inl (of_N 0)] (of_T 2) (GrammarReduce (of_N 0) [inl (of_N 0); inr (of_T 1); inl (of_N 0)]).
Proof.
  eapply priority_violation_intro with (a' := GrammarShift); [exact shift_before_multiplication | discriminate | ].
  intros [p p' REDUCE SHIFT GREATER]. change (Some 1 = Some p) in REDUCE. change (Some 2 = Some p') in SHIFT.
  injection REDUCE as <-. injection SHIFT as <-. lia.
Qed.

Example mixed_priority_offending_subtree
  : tree_priority_violation (grammar CFG.LeftAssoc) [] EOF (binary 2 (binary 1 atom atom) atom).
Proof.
  apply tree_violation_children. apply forest_violation_head. apply tree_violation_reduce. exact premature_addition.
Qed.

Example mixed_priority_no_offending_subtree
  : ~ tree_priority_violation (grammar CFG.LeftAssoc) [] EOF (binary 1 atom (binary 2 atom atom)).
Proof.
  pose proof mixed_priority as RUN. unfold parse in RUN.
  destruct (PGS.build_prepared (grammar CFG.LeftAssoc)) as [error | prepared] eqn: BUILT; [discriminate | ].
  injection RUN as RUN. rewrite build_prepared_priority_iff with (BUILT := BUILT) in RUN.
  exact (proj2 RUN).
Qed.

End PGSPriorityExamples.

Module PGSLALRPriorityCounterexample.

Import FactsAboutCFG.
Import AdvancedPGS.
#[local] Infix "\in" := E.In : type_scope.

#[local] Existing Instance HsOrd_implies_EqDec | 0.

(** Nonterminals 0, 1, 2 denote S, A, B. Terminals 0 through 4 denote a through e.
    After ac and bc, the completed items for A -> c and B -> c share one core. *)
Definition rules : list (nat * list (nat + nat)) :=
  [ (0, [inr 0; inl 1; inr 3])
  ; (0, [inr 1; inl 1; inr 4])
  ; (0, [inr 0; inl 2; inr 4])
  ; (0, [inr 1; inl 2; inr 3])
  ; (1, [inr 2])
  ; (2, [inr 2])
  ].

Definition production_priority (rho : nat * list (nat + nat)) : option nat :=
  match rho with
  | (1, [inr 2]) => Some 1
  | (2, [inr 2]) => Some 0
  | _ => None
  end.

Definition G : CFG.t nat nat :=
  CFG.mk nat nat [0; 1; 2] [0; 1; 2; 3; 4] rules 0 (fun _ => None) production_priority.

#[local] Abbreviation Sigma := (N_aug nat + T_aug nat)%type.

Definition tm (t : nat) : Sigma :=
  inr (of_T t).

Definition ac : list Sigma :=
  [tm 0; tm 2].

Definition bc : list Sigma :=
  [tm 1; tm 2].

Definition redA : grammar_action nat nat :=
  GrammarReduce (of_N 1) [tm 2].

Definition redB : grammar_action nat nat :=
  GrammarReduce (of_N 2) [tm 2].

Definition mk_tree (t : nat) (A : nat) (t' : nat) : raw_parse_tree nat nat :=
  PtNode (of_N 0) [PtLeaf (of_T t); PtNode (of_N A) [PtLeaf (of_T 2)]; PtLeaf (of_T t')].

Definition tau_acd : raw_parse_tree nat nat :=
  mk_tree 0 1 3.

Definition tau_bce : raw_parse_tree nat nat :=
  mk_tree 1 1 4.

Definition tau_ace : raw_parse_tree nat nat :=
  mk_tree 0 2 4.

Definition tau_bcd : raw_parse_tree nat nat :=
  mk_tree 1 2 3.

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
  pose proof (PGS.find_unproductive_None G grammar_well_formed) as PRODUCTIVE. rewrite <- PRODUCTIVE. vm_compute. reflexivity.
Qed.

(** The reachable rightmost contexts, before applying the rule at the
    indicated nonterminal. Terminal sentential forms have no such context. *)
Definition _contexts : list (list Sigma * N_aug nat * list (T_aug nat)) :=
  [ ([], start_symbol', [])
  ; ([], of_N 0, [EOF])
  ; ([tm 0], of_N 1, [of_T 3; EOF])
  ; ([tm 1], of_N 1, [of_T 4; EOF])
  ; ([tm 0], of_N 2, [of_T 4; EOF])
  ; ([tm 1], of_N 2, [of_T 3; EOF])
  ].

#[local] Tactic Notation "enumerate_membership" hyp(IN) :=
  simpl in IN; repeat destruct IN as [IN | IN]; try contradiction; inv IN.

Lemma _rightmost_context (alpha : list Sigma) (A : N_aug nat) (z : list (T_aug nat))
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
  : L.In (alpha, A, z) _contexts.
Proof.
  remember (alpha ++ inl A :: map inr z) as gamma eqn: EQ.
  revert alpha A z EQ. induction CONTEXT as [ | gamma gamma' CONTEXT IH STEP]; intros alpha A z EQ.
  - destruct alpha as [ | X alpha]; [ | destruct alpha; discriminate].
    simpl in EQ. injection EQ as <- EQ. destruct z; [now left | discriminate].
  - destruct STEP as [beta y B omega BETA DECLARED RULE].
    rewrite word_terminal_string with (G := G) in EQ, IH.
    assert (IN : L.In (beta, B, y) _contexts) by now eapply IH.
    enumerate_membership IN; enumerate_membership RULE.
    all: repeat (destruct alpha as [ | X alpha]; simpl in EQ; first [discriminate EQ | injection EQ as <- EQ]).
    all: repeat (destruct z as [ | t z]; simpl in EQ; first [discriminate EQ | injection EQ as <- EQ | solve [simpl; tauto]]).
Qed.

(** In each of the six contexts the handle boundary and one lookahead
    identify the production used in a rightmost step. *)
Theorem grammar_isLR1
  : isLR1 G.
Proof.
  intros alpha beta gamma A B x y z CONTEXT STEP CONTEXT' STEP' LOOKAHEAD.
  obtain IN with CONTEXT by _rightmost_context.
  obtain IN' with CONTEXT' by _rightmost_context.
  obtain (_ & _ & RULE) with STEP by rm_derive_same_context.
  obtain (omega & _ & _ & RULE' & EQ) with STEP' by rm_derive_context.
  clear CONTEXT CONTEXT' STEP STEP'.
  enumerate_membership IN; enumerate_membership RULE; enumerate_membership IN'; enumerate_membership RULE'; simpl in EQ; try discriminate EQ.
  all: destruct z as [ | t z]; simpl in LOOKAHEAD, EQ; try discriminate; try (injection LOOKAHEAD as <-); try discriminate EQ.
  all: repeat (destruct z as [ | ? z]; simpl in EQ; try discriminate EQ); splits; congruence.
Qed.

(** The augmented grammar numbers A -> c and B -> c as rules 5 and 6. *)
Lemma core_items (I : LR0Item.t)
  : (LR0Item.valid_prefix G ac I <-> I = (5, 1) \/ I = (6, 1)) /\ (LR0Item.valid_prefix G bc I <-> I = (5, 1) \/ I = (6, 1)).
Proof.
  pose proof (LR0Item.goto_word_valid_prefix_iff G ac I grammar_well_formed grammar_productive) as AC.
  pose proof (LR0Item.goto_word_valid_prefix_iff G bc I grammar_well_formed grammar_productive) as BC.
  rewrite <- AC, <- BC.
  vm_compute. intuition congruence.
Qed.

Corollary ac_bc_same_core
  : same_core G ac bc.
Proof.
  intros I. destruct (core_items I) as [AC BC]. now rewrite AC, BC.
Qed.

Lemma _start_context (omega : list Sigma)
  (RULE : L.In (of_N 0, omega) (production_rules (G_aug G)))
  : rtc (rm_derive G) [inl start_symbol'] (omega ++ [inr EOF]).
Proof.
  eapply rtc_step with (y := [inl (of_N 0); inr EOF]).
  - econs 2; [econs 1 | ].
    eapply rm_derive_intro with (alpha := []) (z := []) (omega := [inl (of_N 0); inr EOF]); [econs | econs | now left].
  - eapply rm_derive_intro with (alpha := []) (z := [EOF]) (omega := omega); [econs | | exact RULE].
    econs; [now left | econs].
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
  - exact (_start_context [tm t; inl (of_N A); tm t'] RULE).
Qed.

(** Before core merging the two reductions exchange lookaheads. *)
Corollary lr1_reductions_ac
  : lr1_reduction G ac (of_T 3) (of_N 1) [tm 2] /\ lr1_reduction G ac (of_T 4) (of_N 2) [tm 2].
Proof.
  split; eapply _inner_reduction; simpl; tauto.
Qed.

Corollary lr1_reductions_bc
  : lr1_reduction G bc (of_T 4) (of_N 1) [tm 2] /\ lr1_reduction G bc (of_T 3) (of_N 2) [tm 2].
Proof.
  split; eapply _inner_reduction; simpl; tauto.
Qed.

(** The competing reduction comes from the exact context at the other prefix. *)
Corollary merged_candidate_ac_e
  : grammar_candidate G ac (of_T 4) redA.
Proof.
  eapply lr1_reduction_same_core_candidate; [exact ac_bc_same_core | exact (proj1 lr1_reductions_bc)].
Qed.

Lemma merged_candidate_bc_d
  : grammar_candidate G bc (of_T 3) redA.
Proof.
  eapply lr1_reduction_same_core_candidate with (gamma' := ac); [ | exact (proj1 lr1_reductions_ac)].
  intros I. symmetry. apply ac_bc_same_core.
Qed.

Lemma merged_candidate_actions (gamma : list Sigma) (t : T_aug nat) (a : grammar_action nat nat)
  (PREFIX : gamma = ac \/ gamma = bc)
  (CANDIDATE : grammar_candidate G gamma t a)
  : a = redA \/ a = redB.
Proof.
  assert (ITEMS : forall I, LR0Item.valid_prefix G gamma I <-> I = (5, 1) \/ I = (6, 1)).
  { intros I. destruct PREFIX as [-> | ->]; [exact (proj1 (core_items I)) | exact (proj2 (core_items I))]. }
  destruct CANDIDATE as [I ITEM NEXT | A omega alpha z RULE SOURCE ALPHA TERMINALS CORE CONTEXT].
  - rewrite ITEMS in ITEM. destruct ITEM as [-> | ->]; discriminate.
  - obtain (r & INDEX) with RULE by L.In_nth_error.
    assert (ITEM : LR0Item.valid_prefix G gamma (r, length omega)).
    { unfold same_core in CORE. rewrite CORE. eapply LR0Item.valid_prefix_intro with (A := A) (beta := omega) (omega := []) (alpha := alpha) (z := t :: z); try assumption; try reflexivity.
      rewrite L.app_nil_r. exact INDEX.
    }
    rewrite ITEMS in ITEM. destruct ITEM as [EQ | EQ]; injection EQ as -> DOT; simpl in INDEX; injection INDEX as <- <-; auto.
Qed.

Theorem merged_reduction_wins (gamma : list Sigma) (t : nat)
  (PREFIX : gamma = ac \/ gamma = bc)
  (LOOKAHEAD : t = 3 \/ t = 4)
  : grammar_wins G gamma (of_T t) redA.
Proof.
  econs.
  - destruct PREFIX as [-> | ->], LOOKAHEAD as [-> | ->].
    + eapply lr1_reduction_candidate. exact (proj1 lr1_reductions_ac).
    + exact merged_candidate_ac_e.
    + exact merged_candidate_bc_d.
    + eapply lr1_reduction_candidate. exact (proj1 lr1_reductions_bc).
  - intros a CANDIDATE DIFFERENT. obtain [EQ | ->] with PREFIX CANDIDATE by merged_candidate_actions; [contradiction | ].
    eapply grammar_outranks_intro with (p := 3) (p' := 1); [reflexivity | reflexivity | lia].
Qed.

Theorem grammar_not_lalr1
  : ~ isLALR1 G.
Proof.
  intros LALR.
  assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) ac) by now repeat econs; simpl; tauto.
  assert (CANDIDATE : grammar_candidate G ac (of_T 4) redB).
  { eapply lr1_reduction_candidate. exact (proj2 lr1_reductions_ac). }
  pose proof (LALR ac (of_T 4) redA redB SYMBOLS merged_candidate_ac_e CANDIDATE) as EQ. discriminate.
Qed.

Lemma _B_loses_to_A (gamma : list Sigma) (t : T_aug nat)
  (CANDIDATE : grammar_candidate G gamma t redA)
  : priority_violation G gamma t redB.
Proof.
  eapply priority_violation_intro with (a' := redA); [exact CANDIDATE | discriminate | ].
  intros [p p' RANK RANK' GREATER].
  change (Some 1 = Some p) in RANK. change (Some 3 = Some p') in RANK'.
  injection RANK as <-. injection RANK' as <-. lia.
Qed.

Lemma _B_subtree_violation (t : nat) (t' : nat)
  (CANDIDATE : grammar_candidate G [tm t; tm 2] (of_T t') redA)
  : tree_priority_violation G [] EOF (mk_tree t 2 t').
Proof.
  apply tree_violation_children. apply forest_violation_tail. apply forest_violation_head.
  apply tree_violation_reduce. exact (_B_loses_to_A [tm t; tm 2] (of_T t') CANDIDATE).
Qed.

Corollary ace_priority_violation
  : tree_priority_violation G [] EOF tau_ace.
Proof.
  exact (_B_subtree_violation 0 4 merged_candidate_ac_e).
Qed.

Corollary bcd_priority_violation
  : tree_priority_violation G [] EOF tau_bcd.
Proof.
  exact (_B_subtree_violation 1 3 merged_candidate_bc_d).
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
  ; ([0; 2; 4], tau_ace)
  ; ([1; 2; 3], tau_bcd)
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

Corollary cfg_unambiguous (x : list nat) (tau : raw_parse_tree nat nat) (tau' : raw_parse_tree nat nat)
  (TREE : parse_tree G x tau)
  (TREE' : parse_tree G x tau')
  : tau = tau'.
Proof.
  rewrite cfg_parse_tree_iff in TREE, TREE'. enumerate_membership TREE; enumerate_membership TREE'; reflexivity.
Qed.

Corollary discarded_cfg_trees
  : parse_tree G [0; 2; 4] tau_ace /\ parse_tree G [1; 2; 3] tau_bcd.
Proof.
  split; rewrite cfg_parse_tree_iff; simpl; tauto.
Qed.

Theorem merged_tree_exclusion (prepared : PGS.PreparedParser nat nat)
  (BUILT : PGS.build_prepared G = inr prepared)
  : PGS.run prepared [0; 2; 4] ≠ inr tau_ace /\ PGS.run prepared [1; 2; 3] ≠ inr tau_bcd.
Proof.
  split; intros RUN; rewrite build_prepared_priority_iff with (BUILT := BUILT) in RUN.
  - exact (proj2 RUN ace_priority_violation).
  - exact (proj2 RUN bcd_priority_violation).
Qed.

Theorem prepared_cfg_language_incomplete
  : exists prepared : PGS.PreparedParser nat nat, exists x : list nat, PGS.build_prepared G = inr prepared /\ (exists tau, parse_tree G x tau) /\ (exists err, PGS.run prepared x = inl err).
Proof.
  destruct rejects_ace as (q & REJECTED). unfold parse in REJECTED.
  destruct (PGS.build_prepared G) as [err | prepared]; [discriminate | ].
  exists prepared, [0; 2; 4]. splits; [reflexivity | | ].
  - exists tau_ace. exact (proj1 discarded_cfg_trees).
  - exists (PGS.UnexpectedToken q (of_T 4)). now injection REJECTED.
Qed.

Corollary cfg_language_iff (x : list nat)
  : x \in language G <-> L.In x (map fst cfg_parses).
Proof.
  rewrite <- parse_tree_language_iff by exact grammar_well_formed. rewrite L.in_map_iff. split.
  - intros (tau & TREE). exists (x, tau). rewrite <- cfg_parse_tree_iff. now split.
  - intros ([x' tau] & <- & IN). exists tau. now rewrite cfg_parse_tree_iff.
Qed.

Theorem prepared_language_iff (prepared : PGS.PreparedParser nat nat) (x : list nat)
  (BUILT : PGS.build_prepared G = inr prepared)
  : (exists tau, PGS.run prepared x = inr tau) <-> x = [0; 2; 3] \/ x = [1; 2; 4].
Proof.
  split.
  - intros (tau & RUN). rewrite build_prepared_priority_iff with (BUILT := BUILT) in RUN.
    destruct RUN as [TREE SAFE]. rewrite cfg_parse_tree_iff in TREE. enumerate_membership TREE.
    + now left.
    + now right.
    + contradiction SAFE. exact ace_priority_violation.
    + contradiction SAFE. exact bcd_priority_violation.
  - pose proof accepts_acd as ACD. pose proof accepts_bce as BCE.
    unfold parse in ACD, BCE. rewrite BUILT in ACD, BCE. intros [-> | ->].
    + exists tau_acd. now injection ACD.
    + exists tau_bce. now injection BCE.
Qed.

Corollary grammar_lacks_priority_coverage
  : ~ priority_coverage G.
Proof.
  intros COVER. destruct prepared_cfg_language_incomplete as (prepared & x & BUILT & (tau & TREE) & err & FAILURE).
  rewrite build_prepared_priority_coverage_iff with (BUILT := BUILT) in COVER.
  assert (WORD : x \in language G) by now rewrite <- parse_tree_language_iff by exact grammar_well_formed; exists tau.
  rewrite <- COVER in WORD. destruct WORD as (tau' & RUN). congruence.
Qed.

End PGSLALRPriorityCounterexample.
