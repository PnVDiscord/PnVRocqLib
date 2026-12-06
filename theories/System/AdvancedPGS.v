Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.Control.CFGrammar.
Require Import PnV.Data.Automata.
Require Import PnV.System.PGS.

#[local] Infix "\in" := E.In : type_scope.

Module AdvancedPGS.

Import FactsAboutCFG.
Import PGS.
#[local] Open Scope type_scope.

Section GRAMMAR_LALR.
Context {N : Type} {T : Type} (G : CFG.t N T).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Definition same_core (gamma : list Sigma) (gamma' : list Sigma) : Prop :=
  forall I, LR0Item.valid_prefix G gamma I <-> LR0Item.valid_prefix G gamma' I.

Variant grammar_action : Type :=
  | GrammarShift
  | GrammarReduce (A : N_aug N) (omega : list Sigma).

Variant grammar_candidate (gamma : list Sigma) (t : T_aug T) : grammar_action -> Prop :=
  | grammar_candidate_shift (I : LR0Item.t)
    (PREFIX : LR0Item.valid_prefix G gamma I)
    (NEXT : LR0Item.next G I = Some (inr t))
    : grammar_candidate gamma t GrammarShift
  | grammar_candidate_reduce (A : N_aug N) (omega : list Sigma) (alpha : list Sigma) (z : list (T_aug T))
    (RULE : L.In (A, omega) (production_rules (G_aug G)))
    (SOURCE : A ≠ start_symbol')
    (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
    (TERMINALS : L.Forall (fun t' => L.In t' (terminal_symbols (G_aug G))) (t :: z))
    (CORE : same_core gamma (alpha ++ omega))
    (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z))
    : grammar_candidate gamma t (GrammarReduce A omega).

Definition isLALR1 : Prop :=
  forall gamma, forall t, forall a, forall a', L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma -> grammar_candidate gamma t a -> grammar_candidate gamma t a' -> a = a'.

Lemma lr1_reduction_same_core_candidate (gamma : list Sigma) (gamma' : list Sigma) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (CORE : same_core gamma gamma')
  (REDUCE : lr1_reduction G gamma' t A omega)
  : grammar_candidate gamma t (GrammarReduce A omega).
Proof.
  destruct REDUCE as [alpha z RULE SOURCE ALPHA TERMINALS -> CONTEXT].
  eapply grammar_candidate_reduce with (alpha := alpha) (z := z); assumption.
Qed.

Corollary lr1_reduction_candidate (gamma : list Sigma) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (REDUCE : lr1_reduction G gamma t A omega)
  : grammar_candidate gamma t (GrammarReduce A omega).
Proof.
  eapply lr1_reduction_same_core_candidate; [ | exact REDUCE]. intros I. reflexivity.
Qed.

Theorem grammar_LALR1_actions_unique
  (LALR : isLALR1)
  : lr1_actions_unique G.
Proof.
  econs.
  - intros gamma t A omega A' omega' SYMBOLS REDUCE REDUCE'.
    obtain CANDIDATE with REDUCE by lr1_reduction_candidate.
    obtain CANDIDATE' with REDUCE' by lr1_reduction_candidate.
    obtain EQ with SYMBOLS CANDIDATE CANDIDATE' by LALR.
    injection EQ as EQ EQ'. now split.
  - intros gamma t A omega I SYMBOLS REDUCE PREFIX NEXT.
    obtain CANDIDATE with REDUCE by lr1_reduction_candidate.
    assert (SHIFT : grammar_candidate gamma t GrammarShift).
    { eapply grammar_candidate_shift with (I := I); [exact PREFIX | exact NEXT]. }
    obtain EQ with SYMBOLS CANDIDATE SHIFT by LALR. discriminate.
Qed.

Definition erase_action (a : PGS.action N T) : grammar_action :=
  match a with
  | PGS.Shift _ => GrammarShift
  | PGS.Reduce A omega => GrammarReduce A omega
  end.

End GRAMMAR_LALR.

#[global] Arguments grammar_action : clear implicits.

Section GRAMMAR_LALR_CORRESPONDENCE.
Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

Lemma grammar_candidate_nonempty (gamma : list Sigma) (t : T_aug T) (a : grammar_action N T)
  (CANDIDATE : grammar_candidate G gamma t a)
  : exists I, LR0Item.valid_prefix G gamma I.
Proof.
  destruct CANDIDATE as [I PREFIX NEXT | A omega alpha z RULE SOURCE ALPHA TERMINALS CORE CONTEXT].
  - now exists I.
  - obtain (r & INDEX) with RULE by L.In_nth_error.
    exists (r, length omega). unfold same_core in CORE. rewrite CORE.
    eapply LR0Item.valid_prefix_intro with (A := A) (beta := omega) (omega := []) (alpha := alpha) (z := t :: z).
    + rewrite L.app_nil_r. exact INDEX.
    + reflexivity.
    + reflexivity.
    + exact ALPHA.
    + exact TERMINALS.
    + exact CONTEXT.
Qed.

Lemma grammar_candidate_symbols (gamma : list Sigma) (t : T_aug T) (a : grammar_action N T)
  (GOOD : isCFG G)
  (CANDIDATE : grammar_candidate G gamma t a)
  : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma.
Proof.
  obtain (I & PREFIX) with CANDIDATE by grammar_candidate_nonempty.
  destruct PREFIX as [A beta omega alpha z RULE DOT -> ALPHA TERMINALS CONTEXT].
  assert (PRODUCTION : L.In (A, beta ++ omega) (production_rules (G_aug G))).
  { eapply L.nth_error_In. exact RULE. }
  obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with PRODUCTION by RULES.
  rewrite L.Forall_app in RHS |- *. tauto.
Qed.

Lemma same_core_states (q : nat) (q' : nat) (gamma : list Sigma) (gamma' : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PATH : LR0.reaches M q gamma M.(LR0.start_state))
  (PATH' : LR0.reaches M q' gamma' M.(LR0.start_state))
  : same_core G gamma gamma' <-> q = q'.
Proof.
  obtain SYMBOLS with PATH by LR0.construct_reaches_symbols.
  obtain SYMBOLS' with PATH' by LR0.construct_reaches_symbols.
  unfold same_core. split.
  - intros CORE. eapply LR0.state_items_ext.
    + eapply LR0.reaches_target. exact PATH.
    + eapply LR0.reaches_target. exact PATH'.
    + intros I. rewrite LR0.construct_item_spec with (cs := gamma) by assumption.
      rewrite LR0.construct_item_spec with (cs := gamma') by assumption. eapply CORE.
  - intros EQ. subst q'. intros I.
    rewrite <- LR0.construct_item_spec with (q := q) (N_hasEqDec := N_hasEqDec) (T_hasEqDec := T_hasEqDec) (cs := gamma) by assumption.
    rewrite <- LR0.construct_item_spec with (q := q) (N_hasEqDec := N_hasEqDec) (T_hasEqDec := T_hasEqDec) (cs := gamma') by assumption.
    reflexivity.
Qed.

Lemma grammar_shift_spec (q : nat) (gamma : list Sigma) (t : T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PATH : LR0.reaches M q gamma M.(LR0.start_state))
  : grammar_candidate G gamma t GrammarShift <-> M.(LR0.transition) q (inr t) ≠ 0.
Proof.
  obtain STATE with PATH by LR0.reaches_target.
  obtain SYMBOLS with PATH by LR0.construct_reaches_symbols.
  split.
  - intros CANDIDATE. inv CANDIDATE.
    assert (ITEM : L.In I (LR0.state_items G q)).
    { rewrite LR0.construct_item_spec with (cs := gamma) by assumption. exact PREFIX. }
    obtain [TARGET _] with GOOD STATE ITEM NEXT by LR0.construct_item_transition.
    obtain [_ FRESH _ _ _ _ _] with GOOD by LR0.construct_isGood.
    intros ZERO. now rewrite ZERO in TARGET.
  - intros TARGET. obtain SYMBOL with TARGET by LR0.construct_transition_symbol.
    obtain ITEMS with STATE by LR0.state_items_valid.
    rewrite <- LR0.encode_state_items with (G := G) (N_hasEqDec := N_hasEqDec) (T_hasEqDec := T_hasEqDec) (q := q) in TARGET by exact STATE.
    rewrite LR0.construct_transition_encode in TARGET by assumption.
    assert (NONEMPTY : exists I, L.In I (LR0Item.goto G (LR0.state_items G q) (inr t))).
    { destruct (LR0Item.goto G (LR0.state_items G q) (inr t)) as [ | I Is].
      - rewrite LR0.encode_empty in TARGET. contradiction.
      - exists I. now left.
    }
    destruct NONEMPTY as (I' & IN). rewrite LR0Item.goto_spec in IN.
    destruct IN as (I & ITEM & NEXT & REST).
    eapply grammar_candidate_shift with (I := I); [ | exact NEXT].
    eapply LR0.construct_valid_prefix; [exact GOOD | exact PRODUCTIVE | exact SYMBOLS | exact PATH | exact ITEM].
Qed.

Lemma grammar_reduce_spec (q : nat) (gamma : list Sigma) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PATH : LR0.reaches M q gamma M.(LR0.start_state))
  : grammar_candidate G gamma t (GrammarReduce A omega) <-> PGS.candidate G (LALR1.construct G) q t (PGS.Reduce A omega).
Proof.
  split.
  - intros CANDIDATE. inv CANDIDATE.
    obtain (r & INDEX) with RULE by L.In_nth_error.
    assert (PREFIX : LR0Item.valid_prefix G (alpha ++ omega) (r, length omega)).
    { eapply LR0Item.valid_prefix_intro with (A := A) (beta := omega) (omega := []) (alpha := alpha) (z := t :: z).
      - rewrite L.app_nil_r. exact INDEX.
      - reflexivity.
      - reflexivity.
      - exact ALPHA.
      - exact TERMINALS.
      - exact CONTEXT.
    }
    assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ omega)).
    { rewrite L.Forall_app. split; [exact ALPHA | ].
      obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with RULE by RULES. exact RHS.
    }
    obtain (q' & PATH' & ITEM) with GOOD SYMBOLS PREFIX by LR0.construct_path_of_valid_prefix.
    obtain EQ with GOOD PRODUCTIVE PATH PATH' CORE by same_core_states. subst q'.
    assert (REDUCE : LALR1.can_reduce G (LALR1.construct G) q t A omega).
    { rewrite LALR1.construct_can_reduce_grammar_iff by assumption.
      exists alpha, z. now splits.
    }
    destruct REDUCE as [[STATE REDUCE] LOOKAHEAD]. now econs.
  - intros CANDIDATE. inv CANDIDATE.
    obtain STATE with REDUCE by LR0.construct_reduce_source.
    obtain [_ _ _ _ _ _ RULES] with GOOD by LR0.construct_isGood.
    obtain (A' & EQ & RULE) with STATE REDUCE by RULES. injection EQ as <-.
    obtain SOURCE with REDUCE by LR0.construct_reduce_nonstart.
    assert (CAN : LALR1.can_reduce G (LALR1.construct G) q t A omega).
    { econs; [now econs | exact LOOKAHEAD]. }
    rewrite LALR1.construct_can_reduce_grammar_iff in CAN by assumption.
    destruct CAN as (alpha & z & ALPHA & TERMINALS & PATH' & CONTEXT).
    eapply grammar_candidate_reduce with (alpha := alpha) (z := z); try assumption.
    rewrite same_core_states with (q := q) (q' := q) by assumption. reflexivity.
Qed.

Definition concrete_action (q : nat) (t : T_aug T) (a : grammar_action N T) : PGS.action N T :=
  match a with
  | GrammarShift => PGS.Shift (M.(LR0.transition) q (inr t))
  | GrammarReduce A omega => PGS.Reduce A omega
  end.

Corollary erase_concrete_action (q : nat) (t : T_aug T) (a : grammar_action N T)
  : erase_action (concrete_action q t a) = a.
Proof.
  now destruct a.
Qed.

Corollary candidate_concrete (q : nat) (t : T_aug T) (a : PGS.action N T)
  (CANDIDATE : PGS.candidate G (LALR1.construct G) q t a)
  : a = concrete_action q t (erase_action a).
Proof.
  destruct CANDIDATE; reflexivity.
Qed.

Lemma candidate_grammar (q : nat) (gamma : list Sigma) (t : T_aug T) (a : PGS.action N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PATH : LR0.reaches M q gamma M.(LR0.start_state))
  (CANDIDATE : PGS.candidate G (LALR1.construct G) q t a)
  : grammar_candidate G gamma t (erase_action a).
Proof.
  destruct a as [q' | A omega].
  - inv CANDIDATE. change (grammar_candidate G gamma t GrammarShift).
    rewrite grammar_shift_spec with (q := q) by assumption. exact TARGET.
  - change (grammar_candidate G gamma t (GrammarReduce A omega)).
    rewrite grammar_reduce_spec with (q := q) by assumption. exact CANDIDATE.
Qed.

Lemma grammar_candidate_concrete (q : nat) (gamma : list Sigma) (t : T_aug T) (a : grammar_action N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PATH : LR0.reaches M q gamma M.(LR0.start_state))
  (CANDIDATE : grammar_candidate G gamma t a)
  : PGS.candidate G (LALR1.construct G) q t (concrete_action q t a).
Proof.
  destruct a as [ | A omega].
  - change (PGS.candidate G (LALR1.construct G) q t (PGS.Shift (M.(LR0.transition) q (inr t)))).
    econs. rewrite <- grammar_shift_spec with (gamma := gamma) by assumption. exact CANDIDATE.
  - change (PGS.candidate G (LALR1.construct G) q t (PGS.Reduce A omega)).
    rewrite <- grammar_reduce_spec with (gamma := gamma) by assumption. exact CANDIDATE.
Qed.

Theorem grammar_candidate_spec (q : nat) (gamma : list Sigma) (t : T_aug T) (a : grammar_action N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PATH : LR0.reaches M q gamma M.(LR0.start_state))
  : grammar_candidate G gamma t a <-> exists a', PGS.candidate G (LALR1.construct G) q t a' /\ erase_action a' = a.
Proof.
  split.
  - intros CANDIDATE. exists (concrete_action q t a). split.
    + eapply grammar_candidate_concrete; [exact GOOD | exact PRODUCTIVE | exact PATH | exact CANDIDATE].
    + eapply erase_concrete_action.
  - intros (a' & CANDIDATE & <-). eapply candidate_grammar; [exact GOOD | exact PRODUCTIVE | exact PATH | exact CANDIDATE].
Qed.

Theorem grammar_LALR1_iff_conflict_free
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : isLALR1 G <-> PGS.conflict_free G (LALR1.construct G).
Proof.
  split.
  - intros LALR q t a a' CANDIDATE CANDIDATE'.
    assert (STATE : L.In q M.(LR0.states)).
    { destruct CANDIDATE as [TARGET | A omega REDUCE LOOKAHEAD].
      - eapply LR0.construct_transition_source. exact TARGET.
      - eapply LR0.construct_reduce_source. exact REDUCE.
    }
    obtain (gamma & SYMBOLS & PATH) with GOOD STATE by LR0.construct_reachable.
    obtain GRAMMAR with GOOD PRODUCTIVE PATH CANDIDATE by candidate_grammar.
    obtain GRAMMAR' with GOOD PRODUCTIVE PATH CANDIDATE' by candidate_grammar.
    obtain EQ with SYMBOLS GRAMMAR GRAMMAR' by LALR.
    obtain CONCRETE with CANDIDATE by candidate_concrete.
    obtain CONCRETE' with CANDIDATE' by candidate_concrete.
    rewrite CONCRETE, CONCRETE'. now rewrite EQ.
  - intros FREE gamma t a a' SYMBOLS CANDIDATE CANDIDATE'.
    obtain (I & PREFIX) with CANDIDATE by grammar_candidate_nonempty.
    obtain (q & PATH & ITEM) with GOOD SYMBOLS PREFIX by LR0.construct_path_of_valid_prefix.
    obtain CONCRETE with GOOD PRODUCTIVE PATH CANDIDATE by grammar_candidate_concrete.
    obtain CONCRETE' with GOOD PRODUCTIVE PATH CANDIDATE' by grammar_candidate_concrete.
    obtain EQ with CONCRETE CONCRETE' by FREE.
    assert (ERASE : erase_action (concrete_action q t a) = erase_action (concrete_action q t a')) by now rewrite EQ.
    rewrite !erase_concrete_action in ERASE. exact ERASE.
Qed.

Theorem grammar_LALR1_isLR1
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (LALR : isLALR1 G)
  : isLR1 G.
Proof.
  eapply lr1_actions_unique_isLR1 with (N_hasEqDec := N_hasEqDec) (T_hasEqDec := T_hasEqDec); [exact GOOD | exact PRODUCTIVE | ].
  now eapply grammar_LALR1_actions_unique.
Qed.

Corollary conflict_free_isLR1
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (UNIQUE : PGS.conflict_free G (LALR1.construct G))
  : isLR1 G.
Proof.
  eapply grammar_LALR1_isLR1; [exact GOOD | exact PRODUCTIVE | ].
  now rewrite grammar_LALR1_iff_conflict_free.
Qed.

End GRAMMAR_LALR_CORRESPONDENCE.

#[local] Open Scope nat_scope.

Section GRAMMAR_SELECTION.
Context {N : Type} {T : Type} (G : CFG.t N T).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Definition grammar_rank (t : T_aug T) (a : grammar_action N T) : option nat :=
  match a with
  | GrammarShift =>
    match (G_aug G).(CFG.terminal_priority) t with
    | Some (p, CFG.LeftAssoc) => Some (2 * p)
    | Some (p, CFG.NonAssoc) => Some (2 * p + 1)
    | Some (p, CFG.RightAssoc) => Some (2 * p + 2)
    | None => None
    end
  | GrammarReduce A omega => option_map (fun p => 2 * p + 1) ((G_aug G).(CFG.production_priority) (A, omega))
  end.

Variant grammar_outranks (t : T_aug T) (a : grammar_action N T) (a' : grammar_action N T) : Prop :=
  | grammar_outranks_intro (p : nat) (p' : nat)
    (RANK : grammar_rank t a = Some p)
    (RANK' : grammar_rank t a' = Some p')
    (GREATER : p' < p)
    : grammar_outranks t a a'.

Variant grammar_wins (gamma : list Sigma) (t : T_aug T) (a : grammar_action N T) : Prop :=
  | grammar_wins_intro
    (CANDIDATE : grammar_candidate G gamma t a)
    (DOMINANT : forall a', grammar_candidate G gamma t a' -> a' ≠ a -> grammar_outranks t a a')
    : grammar_wins gamma t a.

Definition grammar_lookahead (x : list T) : T_aug T :=
  match x with
  | [] => EOF
  | t :: _ => of_T t
  end.

Inductive selected_parse : raw_parse_forest N T -> list T -> raw_parse_tree N T -> Prop :=
  | selected_parse_accept (tau : raw_parse_tree N T)
    (SELECTED : grammar_wins [tree_root tau] EOF GrammarShift)
    : selected_parse [tau] [] tau
  | selected_parse_shift (taus : raw_parse_forest N T) (t : T) (x : list T) (tau : raw_parse_tree N T)
    (SELECTED : grammar_wins (forest_roots taus) (of_T t) GrammarShift)
    (REST : selected_parse (taus ++ [PtLeaf (of_T t)]) x tau)
    : selected_parse taus (t :: x) tau
  | selected_parse_reduce (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T) (A : N_aug N) (x : list T) (tau : raw_parse_tree N T)
    (SELECTED : grammar_wins (forest_roots (taus ++ taus')) (grammar_lookahead x) (GrammarReduce A (forest_roots taus')))
    (REST : selected_parse (taus ++ [PtNode A taus']) x tau)
    : selected_parse (taus ++ taus') x tau.

Definition selected_parse_tree : list T -> raw_parse_tree N T -> Prop :=
  selected_parse [].

Corollary grammar_outranks_irreflexive (t : T_aug T) (a : grammar_action N T)
  (ORDER : grammar_outranks t a a)
  : False.
Proof.
  destruct ORDER as [p p' RANK RANK' GREATER]. rewrite RANK in RANK'. injection RANK' as <-. lia.
Qed.

Lemma grammar_nonassoc_no_winner (gamma : list Sigma) (t : T_aug T) (A : N_aug N) (omega : list Sigma) (p : nat)
  (NONASSOC : (G_aug G).(CFG.terminal_priority) t = Some (p, CFG.NonAssoc))
  (PRIORITY : (G_aug G).(CFG.production_priority) (A, omega) = Some p)
  (SHIFT : grammar_candidate G gamma t GrammarShift)
  (REDUCE : grammar_candidate G gamma t (GrammarReduce A omega))
  (TOP : forall a, grammar_candidate G gamma t a -> grammar_rank t a = Some (2 * p + 1) \/ grammar_outranks t GrammarShift a)
  : forall a, ~ grammar_wins gamma t a.
Proof.
  intros a [CANDIDATE DOMINANT].
  assert (SHIFT_RANK : grammar_rank t GrammarShift = Some (2 * p + 1)) by now unfold grammar_rank; rewrite NONASSOC.
  assert (REDUCE_RANK : grammar_rank t (GrammarReduce A omega) = Some (2 * p + 1)) by now unfold grammar_rank; rewrite PRIORITY.
  destruct a as [ | A' omega'].
  - assert (DIFFERENT : GrammarReduce A omega ≠ @GrammarShift N T) by discriminate.
    obtain ORDER with REDUCE DIFFERENT by DOMINANT. destruct ORDER as [p' p'' RANK RANK' GREATER].
    rewrite SHIFT_RANK in RANK. rewrite REDUCE_RANK in RANK'. injection RANK as <-. injection RANK' as <-. lia.
  - assert (DIFFERENT : @GrammarShift N T ≠ GrammarReduce A' omega') by discriminate.
    obtain ORDER with SHIFT DIFFERENT by DOMINANT. destruct ORDER as [p' p'' RANK RANK' GREATER].
    rewrite SHIFT_RANK in RANK'. injection RANK' as <-.
    obtain [TIED | LOWER] with CANDIDATE by TOP.
    + rewrite TIED in RANK. injection RANK as <-. lia.
    + destruct LOWER as [p'' p''' RANK' RANK'' GREATER']. rewrite SHIFT_RANK in RANK'.
      rewrite RANK in RANK''. injection RANK' as <-. injection RANK'' as <-. lia.
Qed.

End GRAMMAR_SELECTION.

Section POLICY_CORRESPONDENCE.
Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Corollary grammar_rank_erase (t : T_aug T) (a : PGS.action N T)
  : grammar_rank G t (erase_action a) = PGS.rank G t a.
Proof.
  now destruct a.
Qed.

Lemma grammar_outranks_erase (t : T_aug T) (a : PGS.action N T) (a' : PGS.action N T)
  : grammar_outranks G t (erase_action a) (erase_action a') <-> PGS.outranks G t a a'.
Proof.
  split; intros [p p' RANK RANK' GREATER]; econs; try exact GREATER.
  - now rewrite grammar_rank_erase in RANK.
  - now rewrite grammar_rank_erase in RANK'.
  - now rewrite grammar_rank_erase.
  - now rewrite grammar_rank_erase.
Qed.

Corollary candidate_erase_injective (M : LALR1.LALR1Automaton G nat) (q : nat) (t : T_aug T) (a : PGS.action N T) (a' : PGS.action N T)
  (CANDIDATE : PGS.candidate G M q t a)
  (CANDIDATE' : PGS.candidate G M q t a')
  (SAME : erase_action a = erase_action a')
  : a = a'.
Proof.
  destruct CANDIDATE, CANDIDATE'; simpl in SAME; congruence.
Qed.

Lemma grammar_wins_correspondence (M : LALR1.LALR1Automaton G nat) (gamma : list (N_aug N + T_aug T)) (q : nat) (t : T_aug T)
  (SOUND : forall a, PGS.candidate G M q t a -> grammar_candidate G gamma t (erase_action a))
  (COMPLETE : forall a, grammar_candidate G gamma t a -> exists a', PGS.candidate G M q t a' /\ erase_action a' = a)
  : forall a, grammar_wins G gamma t a <-> exists a', PGS.wins G t (PGS.candidates G M q t) a' /\ erase_action a' = a.
Proof.
  intros a. split.
  - intros [CANDIDATE DOMINANT]. obtain (a' & CANDIDATE' & SAME) with CANDIDATE by COMPLETE.
    exists a'. split; [ | exact SAME]. econs.
    + rewrite PGS.candidates_spec. exact CANDIDATE'.
    + intros a'' MEMBER DIFFERENT. rewrite PGS.candidates_spec in MEMBER.
      rewrite <- grammar_outranks_erase. rewrite SAME.
      eapply DOMINANT.
      * eapply SOUND. exact MEMBER.
      * intros SAME'. apply DIFFERENT. eapply candidate_erase_injective; [exact MEMBER | exact CANDIDATE' | ].
        now rewrite SAME', SAME.
  - intros (a' & [CANDIDATE DOMINANT] & SAME). rewrite PGS.candidates_spec in CANDIDATE.
    econs.
    + rewrite <- SAME. eapply SOUND. exact CANDIDATE.
    + intros a'' MEMBER DIFFERENT. obtain (a''' & MEMBER' & SAME') with MEMBER by COMPLETE.
      rewrite <- SAME, <- SAME', grammar_outranks_erase.
      eapply DOMINANT.
      * rewrite PGS.candidates_spec. exact MEMBER'.
      * intros EQ. subst a'''. apply DIFFERENT. now rewrite <- SAME', SAME.
Qed.

End POLICY_CORRESPONDENCE.

Section GENERATED_SELECTION.
Context {N : Type} {T : Type} (G : CFG.t N T) (P : PGS.Parser N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (BUILD : PGS.build G = inr P).
#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).
#[local] Abbreviation grammar_stack := (PGS.grammar_stack G).
#[local] Abbreviation grammar_run_state := (PGS.grammar_run_state G).
#[local] Opaque LR0.item_discovery.

Lemma grammar_selection_table (q : nat) (stack : Stack) (t : T_aug T) (a : grammar_action N T)
  (STACK : grammar_stack q stack)
  : grammar_wins G (forest_roots (PGS.stack_forest stack)) t a <-> exists a', PGS.action_at P q t = Some a' /\ erase_action a' = a.
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by PGS.build_inr.
  obtain PATH with GOOD STACK by PGS.grammar_stack_path.
  assert (SOUND : forall a', PGS.candidate G (LALR1.construct G) q t a' -> grammar_candidate G (forest_roots (PGS.stack_forest stack)) t (erase_action a')).
  { intros a' CANDIDATE. eapply candidate_grammar; [exact GOOD | exact PRODUCTIVE | exact PATH | exact CANDIDATE]. }
  assert (COMPLETE : forall a', grammar_candidate G (forest_roots (PGS.stack_forest stack)) t a' -> exists a'', PGS.candidate G (LALR1.construct G) q t a'' /\ erase_action a'' = a').
  { intros a' CANDIDATE. rewrite <- grammar_candidate_spec; [exact CANDIDATE | exact GOOD | exact PRODUCTIVE | exact PATH]. }
  rewrite grammar_wins_correspondence with (M := LALR1.construct G) (q := q) by assumption.
  split; intros (a' & WIN & SAME); exists a'; split; try exact SAME.
  - rewrite PGS.build_action; [exact WIN | exact BUILD].
  - rewrite <- PGS.build_action; [exact WIN | exact BUILD].
Qed.

Lemma selected_pop (q : nat) (stack : Stack) (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
  (STACK : grammar_stack q stack)
  (FOREST : PGS.stack_forest stack = taus ++ taus')
  : exists q', exists stack', PGS.stack_pop (forest_roots taus') q stack q' taus' stack' /\ PGS.stack_forest stack' = taus.
Proof.
  pose proof (f_equal (@length (raw_parse_tree N T)) FOREST) as LENGTH.
  unfold PGS.stack_forest in LENGTH. rewrite L.length_rev, L.length_map, L.length_app in LENGTH.
  assert (BOUND : length (forest_roots taus') <= length stack).
  { unfold forest_roots. rewrite L.length_map. lia. }
  destruct (PGS.pop_trees (forest_roots taus') q stack []) as [[[q' taus''] stack'] | ] eqn: POP.
  - rewrite PGS.stack_pop_spec in POP.
    obtain (_ & _ & LENGTH' & FOREST') with POP STACK by PGS.grammar_stack_pop.
    rewrite FOREST in FOREST'.
    assert (LENGTH'' : length taus = length (PGS.stack_forest stack')).
    { pose proof (f_equal (@length (raw_parse_tree N T)) FOREST') as TOTAL.
      rewrite !L.length_app in TOTAL. unfold forest_roots in LENGTH'. rewrite L.length_map in LENGTH'. lia.
    }
    obtain [SAME SAME'] with FOREST' LENGTH'' by L.app_eq_length_inv.
    subst taus''. exists q', stack'. split; [exact POP | now symmetry].
  - rewrite PGS.pop_trees_underflow in POP. lia.
Qed.

Corollary grammar_lookahead_runner (x : list T)
  : grammar_lookahead x = PGS.input_lookahead x.
Proof.
  now destruct x.
Qed.

Lemma parsing_selected (x : list T) (state : PGS.RunState N T) (tau : raw_parse_tree N T)
  (VALID : grammar_run_state x state)
  (RUN : PGS.parsing_run P state (inr tau))
  : selected_parse G (PGS.stack_forest state.(PGS.runner_stack)) state.(PGS.runner_input) tau.
Proof.
  remember (inr tau) as result eqn: RESULT. revert tau VALID RESULT.
  induction RUN; intros tau' VALID RESULT.
  - injection RESULT as <-. destruct ACCEPT as [q q' q'' tau ACTION].
    destruct VALID as [STACK YIELD]. simpl in STACK |- *. econs.
    rewrite grammar_selection_table with (q := q) (stack := [(q'', tau)]); [ | exact STACK]. exists (PGS.Shift q'). now split.
  - discriminate.
  - assert (VALID' : grammar_run_state x state').
    { eapply PGS.grammar_parsing_step; [exact BUILD | exact VALID | exact STEP]. }
    obtain REST with VALID' RESULT by IHRUN.
    destruct VALID as [STACK YIELD].
    destruct STEP as [q stack t x' q' ACTION | q stack x' A omega q' taus stack' q'' ACTION POP GOTO NONZERO]; simpl in STACK, REST |- *.
    + rewrite PGS.stack_forest_cons in REST. econs 2; [ | exact REST].
      rewrite grammar_selection_table with (q := q) (stack := stack); [ | exact STACK]. exists (PGS.Shift q'). now split.
    + obtain (ROOTS & TREE) with STACK ACTION POP by PGS.grammar_reduction_children.
      obtain (_ & _ & _ & FOREST) with POP STACK by PGS.grammar_stack_pop.
      rewrite FOREST. econs 3; [ | exact REST].
      rewrite <- FOREST, ROOTS, grammar_lookahead_runner.
      rewrite grammar_selection_table with (q := q) (stack := stack); [ | exact STACK]. exists (PGS.Reduce A omega). now split.
Qed.

Lemma selected_parsing (taus : raw_parse_forest N T) (x : list T) (tau : raw_parse_tree N T)
  (SELECTED : selected_parse G taus x tau)
  : forall x', forall q, forall stack, grammar_run_state x' (PGS.mk_run_state q stack x) -> PGS.stack_forest stack = taus -> PGS.parsing_run P (PGS.mk_run_state q stack x) (inr tau).
Proof.
  induction SELECTED as [tau WIN | taus t x tau WIN SELECTED IH | taus taus' A x tau WIN SELECTED IH]; intros x' q stack VALID FOREST.
  pose proof VALID as [STACK YIELD]. simpl in STACK.
  - change (grammar_wins G (forest_roots [tau]) EOF GrammarShift) in WIN.
    rewrite <- FOREST in WIN. obtain (a & ACTION & SAME) with STACK WIN by grammar_selection_table.
    destruct a as [q' | A omega]; [ | discriminate].
    assert (LENGTH : length stack = 1).
    { pose proof (f_equal (@length (raw_parse_tree N T)) FOREST) as LENGTH.
      unfold PGS.stack_forest in LENGTH. now rewrite L.length_rev, L.length_map in LENGTH.
    }
    destruct stack as [ | [q'' tau'] stack]; [discriminate | ].
    destruct stack as [ | frame stack]; [ | discriminate].
    change ([tau'] = [tau]) in FOREST. injection FOREST as <-.
    eapply PGS.parsing_run_accept. eapply PGS.parsing_accept_intro. exact ACTION.
  - pose proof VALID as [STACK YIELD]. simpl in STACK.
    rewrite <- FOREST in WIN. obtain (a & ACTION & SAME) with STACK WIN by grammar_selection_table.
    destruct a as [q' | A omega]; [ | discriminate].
    assert (STEP : PGS.parsing_step P (PGS.mk_run_state q stack (t :: x)) (PGS.mk_run_state q' ((q, PtLeaf (of_T t)) :: stack) x)) by now econs.
    eapply PGS.parsing_run_next; [exact STEP | ]. eapply IH.
    + eapply PGS.grammar_parsing_step; [exact BUILD | exact VALID | exact STEP].
    + now rewrite PGS.stack_forest_cons, FOREST.
  - pose proof VALID as [STACK YIELD]. simpl in STACK.
    rewrite <- FOREST, grammar_lookahead_runner in WIN.
    obtain (a & ACTION & SAME) with STACK WIN by grammar_selection_table.
    destruct a as [q'' | A' omega]; [discriminate | ]. simpl in SAME. injection SAME as -> ->.
    obtain (q' & stack' & POP & FOREST') with STACK FOREST by selected_pop.
    assert (NONZERO : PGS.goto_at P q' A ≠ 0).
    { eapply PGS.grammar_reduction_goto; [exact BUILD | exact STACK | exact ACTION | exact POP]. }
    assert (STEP : PGS.parsing_step P (PGS.mk_run_state q stack x) (PGS.mk_run_state (PGS.goto_at P q' A) ((q', PtNode A taus') :: stack') x)).
    { eapply PGS.parsing_reduce; [exact ACTION | exact POP | reflexivity | exact NONZERO]. }
    eapply PGS.parsing_run_next; [exact STEP | ]. eapply IH.
    + eapply PGS.grammar_parsing_step; [exact BUILD | exact VALID | exact STEP].
    + now rewrite PGS.stack_forest_cons, FOREST'.
Qed.

Theorem build_run_selected_iff (TERMINATES : PGS.termination_condition P) (x : list T) (tau : raw_parse_tree N T)
  : PGS.run_with_termination P TERMINATES x = inr tau <-> selected_parse_tree G x tau.
Proof.
  rewrite PGS.run_with_termination_operational. split.
  - intros RUN. eapply parsing_selected with (state := PGS.run_initial P x); [ | exact RUN].
    eapply PGS.grammar_run_initial. exact BUILD.
  - intros SELECTED. eapply selected_parsing with (x' := x); [exact SELECTED | | reflexivity].
    eapply PGS.grammar_run_initial. exact BUILD.
Qed.

Theorem build_run_selected_failure_iff (TERMINATES : PGS.termination_condition P) (x : list T)
  : (exists error, PGS.run_with_termination P TERMINATES x = inl error) <-> ~ (exists tau, selected_parse_tree G x tau).
Proof.
  split.
  - intros (error & FAILURE) (tau & TREE). rewrite <- build_run_selected_iff with (TERMINATES := TERMINATES) in TREE. congruence.
  - intros NONE. destruct (PGS.run_with_termination P TERMINATES x) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. now rewrite <- build_run_selected_iff with (TERMINATES := TERMINATES).
Qed.

End GENERATED_SELECTION.

Section PREPARED_SELECTION.
Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Theorem build_prepared_selected_iff (prepared : PGS.PreparedParser N T) (x : list T) (tau : raw_parse_tree N T)
  (BUILT : PGS.build_prepared G = inr prepared)
  : PGS.run prepared x = inr tau <-> selected_parse_tree G x tau.
Proof.
  obtain BUILD with BUILT by PGS.build_prepared_table.
  rewrite PGS.run_operational_spec. split.
  - intros RUN. eapply parsing_selected with (state := PGS.run_initial prepared.(PGS.prepared_table) x); [exact BUILD | | exact RUN].
    eapply PGS.grammar_run_initial. exact BUILD.
  - intros SELECTED. eapply selected_parsing with (x' := x); [exact BUILD | exact SELECTED | | reflexivity].
    eapply PGS.grammar_run_initial. exact BUILD.
Qed.

Theorem build_prepared_selected_failure_iff (prepared : PGS.PreparedParser N T) (x : list T)
  (BUILT : PGS.build_prepared G = inr prepared)
  : (exists error, PGS.run prepared x = inl error) <-> ~ (exists tau, selected_parse_tree G x tau).
Proof.
  split.
  - intros (error & FAILURE) (tau & TREE). rewrite <- build_prepared_selected_iff with (prepared := prepared) in TREE by exact BUILT. congruence.
  - intros NONE. destruct (PGS.run prepared x) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. now rewrite <- build_prepared_selected_iff with (prepared := prepared) by exact BUILT.
Qed.

Corollary build_prepared_selected_sound (prepared : PGS.PreparedParser N T) (x : list T) (tau : raw_parse_tree N T)
  (BUILT : PGS.build_prepared G = inr prepared)
  (SELECTED : selected_parse_tree G x tau)
  : parse_tree G x tau.
Proof.
  rewrite <- build_prepared_selected_iff with (prepared := prepared) in SELECTED by exact BUILT.
  eapply PGS.build_prepared_sound; [exact BUILT | exact SELECTED].
Qed.

End PREPARED_SELECTION.

#[local] Open Scope type_scope.

Section SHIFT_REDUCE_PRIORITIES.
Context {N : Type} {T : Type} (G : CFG.t N T).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Open Scope nat_scope.

Lemma grammar_outranks_rank (t : T_aug T) (a : grammar_action N T) (a' : grammar_action N T)
  : grammar_outranks G t a a' <-> match grammar_rank G t a, grammar_rank G t a' with Some p, Some p' => p' < p | _, _ => False end.
Proof.
  split.
  - intros [p p' RANK RANK' GREATER]. now rewrite RANK, RANK'.
  - destruct (grammar_rank G t a) as [p | ] eqn: RANK, (grammar_rank G t a') as [p' | ] eqn: RANK'; try contradiction.
    intros GREATER. eapply grammar_outranks_intro; [exact RANK | exact RANK' | exact GREATER].
Qed.

Lemma grammar_shift_outranks_reduce (t : T_aug T) (A : N_aug N) (omega : list Sigma) (p : nat) (p' : nat) (assoc : CFG.assoc)
  (TOKEN : (G_aug G).(CFG.terminal_priority) t = Some (p, assoc))
  (RULE : (G_aug G).(CFG.production_priority) (A, omega) = Some p')
  : grammar_outranks G t GrammarShift (GrammarReduce A omega) <-> p' < p \/ p' = p /\ assoc = CFG.RightAssoc.
Proof.
  rewrite grammar_outranks_rank. unfold grammar_rank. rewrite TOKEN, RULE.
  destruct assoc; simpl; split.
  - intros ORDER. left. lia.
  - intros [ORDER | [_ SAME]]; [lia | discriminate].
  - intros ORDER. destruct (lt_dec p' p) as [GREATER | BOUND]; [now left | ].
    right. split; [lia | reflexivity].
  - intros [ORDER | [SAME _]]; lia.
  - intros ORDER. left. lia.
  - intros [ORDER | [_ SAME]]; [lia | discriminate].
Qed.

Lemma grammar_reduce_outranks_shift (t : T_aug T) (A : N_aug N) (omega : list Sigma) (p : nat) (p' : nat) (assoc : CFG.assoc)
  (TOKEN : (G_aug G).(CFG.terminal_priority) t = Some (p, assoc))
  (RULE : (G_aug G).(CFG.production_priority) (A, omega) = Some p')
  : grammar_outranks G t (GrammarReduce A omega) GrammarShift <-> p < p' \/ p = p' /\ assoc = CFG.LeftAssoc.
Proof.
  rewrite grammar_outranks_rank. unfold grammar_rank. rewrite TOKEN, RULE.
  destruct assoc; simpl; split.
  - intros ORDER. destruct (lt_dec p p') as [GREATER | BOUND]; [now left | ].
    right. split; [lia | reflexivity].
  - intros [ORDER | [SAME _]]; lia.
  - intros ORDER. left. lia.
  - intros [ORDER | [_ SAME]]; [lia | discriminate].
  - intros ORDER. left. lia.
  - intros [ORDER | [_ SAME]]; [lia | discriminate].
Qed.

End SHIFT_REDUCE_PRIORITIES.

Section TREE_PRIORITY.
Context {N : Type} {T : Type}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

(** A child sees the roots of its completed left siblings and the first
    terminal of its right siblings, or the enclosing lookahead if they yield nothing. *)
Context (W : list Sigma -> T_aug T -> grammar_action N T -> Prop).

Inductive tree_priority : list Sigma -> T_aug T -> raw_parse_tree N T -> Prop :=
  | tree_priority_leaf (alpha : list Sigma) (t : T_aug T) (t' : T_aug T)
    (SHIFT : W alpha t' GrammarShift)
    : tree_priority alpha t (PtLeaf t')
  | tree_priority_node (alpha : list Sigma) (t : T_aug T) (A : N_aug N) (taus : raw_parse_forest N T)
    (CHILDREN : forest_priority alpha t taus)
    (REDUCE : W (alpha ++ forest_roots taus) t (GrammarReduce A (forest_roots taus)))
    : tree_priority alpha t (PtNode A taus)
with forest_priority : list Sigma -> T_aug T -> raw_parse_forest N T -> Prop :=
  | forest_priority_nil (alpha : list Sigma) (t : T_aug T)
    : forest_priority alpha t []
  | forest_priority_cons (alpha : list Sigma) (t : T_aug T) (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
    (TREE : tree_priority alpha (List.hd t (yield taus)) tau)
    (REST : forest_priority (alpha ++ [tree_root tau]) t taus)
    : forest_priority alpha t (tau :: taus).

Scheme tree_priority_ind' := Induction for tree_priority Sort Prop
with forest_priority_ind' := Induction for forest_priority Sort Prop.

Combined Scheme tree_forest_priority_ind from tree_priority_ind', forest_priority_ind'.

Lemma forest_priority_cons_iff (alpha : list Sigma) (t : T_aug T) (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
  : forest_priority alpha t (tau :: taus) <-> tree_priority alpha (List.hd t (yield taus)) tau /\ forest_priority (alpha ++ [tree_root tau]) t taus.
Proof.
  split.
  - intros FOREST. inv FOREST. now split.
  - intros [TREE REST]. now econs.
Qed.

Lemma forest_priority_app (alpha : list Sigma) (t : T_aug T) (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
  : forest_priority alpha t (taus ++ taus') <-> forest_priority alpha (List.hd t (yield taus')) taus /\ forest_priority (alpha ++ forest_roots taus) t taus'.
Proof.
  revert alpha. induction taus as [ | tau taus IH]; intros alpha.
  - simpl. rewrite L.app_nil_r. split.
    + intros REST. split; [econs | exact REST].
    + intros [_ REST]. exact REST.
  - change ((tau :: taus) ++ taus') with (tau :: (taus ++ taus')).
    rewrite !forest_priority_cons_iff. unfold raw_parse_forest in *. rewrite yield_forest_app, IH, forest_roots_cons.
    replace ((alpha ++ [tree_root tau]) ++ forest_roots taus) with (alpha ++ tree_root tau :: forest_roots taus) by now rewrite <- L.app_assoc.
    assert (HEAD : forall x : list (T_aug T), forall y : list (T_aug T), List.hd t (x ++ y) = List.hd (List.hd t y) x) by now intros [ | t' x] y.
    rewrite HEAD. tauto.
Qed.

Lemma forest_priority_singleton (alpha : list Sigma) (t : T_aug T) (tau : raw_parse_tree N T)
  : forest_priority alpha t [tau] <-> tree_priority alpha t tau.
Proof.
  rewrite forest_priority_cons_iff. simpl. split.
  - intros [TREE _]. exact TREE.
  - intros TREE. split; [exact TREE | econs].
Qed.

End TREE_PRIORITY.

Lemma tree_forest_priority_mono {N : Type} {T : Type} (W : list (N_aug N + T_aug T) -> T_aug T -> grammar_action N T -> Prop) (W' : list (N_aug N + T_aug T) -> T_aug T -> grammar_action N T -> Prop)
  (INCL : forall alpha, forall t, forall a, W alpha t a -> W' alpha t a)
  : (forall alpha, forall t, forall tau, tree_priority W alpha t tau -> tree_priority W' alpha t tau) /\ (forall alpha, forall t, forall taus, forest_priority W alpha t taus -> forest_priority W' alpha t taus).
Proof.
  apply tree_forest_priority_ind; intros; econs; eauto.
Qed.

Section TREE_CANDIDATES.
Context {N : Type} {T : Type} (G : CFG.t N T).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

(** A distinct candidate witnesses a violation whenever the tree's action
    fails to outrank it, including a tie or an unranked conflict. *)
Variant priority_violation (alpha : list Sigma) (t : T_aug T) (a : grammar_action N T) : Prop :=
  | priority_violation_intro (a' : grammar_action N T)
    (CANDIDATE : grammar_candidate G alpha t a')
    (DISTINCT : a' ≠ a)
    (ORDER : ~ grammar_outranks G t a a')
    : priority_violation alpha t a.

Lemma grammar_outranks_dec (t : T_aug T) (a : grammar_action N T) (a' : grammar_action N T)
  : {grammar_outranks G t a a'} + {~ grammar_outranks G t a a'}.
Proof.
  pose proof (grammar_outranks_rank G t a a') as ORDER.
  destruct (grammar_rank G t a) as [p | ], (grammar_rank G t a') as [p' | ]; try (right; exact (proj1 ORDER)).
  destruct (lt_dec p' p) as [GREATER | BOUND].
  - left. exact (proj2 ORDER GREATER).
  - right. intros BETTER. exact (BOUND (proj1 ORDER BETTER)).
Defined.

Theorem grammar_wins_iff_no_priority_violation (alpha : list Sigma) (t : T_aug T) (a : grammar_action N T)
  : grammar_wins G alpha t a <-> grammar_candidate G alpha t a /\ ~ priority_violation alpha t a.
Proof.
  split.
  - intros [CANDIDATE DOMINANT]. split; [exact CANDIDATE | ].
    intros [a' CANDIDATE' DISTINCT ORDER]. exact (ORDER (DOMINANT a' CANDIDATE' DISTINCT)).
  - intros [CANDIDATE SAFE]. econs; [exact CANDIDATE | ]. intros a' CANDIDATE' DISTINCT.
    destruct (grammar_outranks_dec t a a') as [DOMINANT | ORDER]; [exact DOMINANT | ].
    exfalso. apply SAFE. eapply priority_violation_intro; [exact CANDIDATE' | exact DISTINCT | exact ORDER].
Qed.

Lemma _rule_shift_candidate (alpha : list Sigma) (A : N_aug N) (beta : list Sigma) (t : T_aug T) (omega : list Sigma) (z : list (T_aug T))
  (RULE : L.In (A, beta ++ inr t :: omega) (production_rules (G_aug G)))
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (TERMINALS : L.Forall (fun t' => L.In t' (terminal_symbols (G_aug G))) z)
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
  : grammar_candidate G (alpha ++ beta) t GrammarShift.
Proof.
  obtain (r & INDEX) with RULE by L.In_nth_error.
  eapply grammar_candidate_shift with (I := (r, length beta)).
  - eapply LR0Item.valid_prefix_intro with (alpha := alpha) (A := A) (beta := beta) (omega := inr t :: omega) (z := z); try reflexivity; assumption.
  - change (LR0Item.rule G (r, length beta) = Some (A, beta ++ inr t :: omega)) in INDEX.
    unfold LR0Item.next, B.dollar. rewrite INDEX. simpl.
    now rewrite L.nth_error_app2, Nat.sub_diag by lia.
Qed.

Lemma parse_tree_accept_candidate (x : list T) (tau : raw_parse_tree N T)
  (TREE : parse_tree G x tau)
  : grammar_candidate G [tree_root tau] EOF GrammarShift.
Proof.
  destruct TREE as [_ ROOT _]. rewrite ROOT.
  change (grammar_candidate G ([] ++ [inl (of_N G.(CFG.start_symbol))]) EOF GrammarShift).
  eapply _rule_shift_candidate with (A := start_symbol') (omega := []) (z := []); [now left | econs | econs | econs 1].
Qed.

Lemma _tree_forest_candidates
  (GOOD : isCFG G)
  : (forall tau, tree_valid G tau -> forall alpha : list Sigma, forall z : list (T_aug T), L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha -> L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z -> z ≠ [] -> tree_root tau ≠ inl start_symbol' -> rtc (rm_derive G) [inl start_symbol'] (alpha ++ tree_root tau :: map inr z) -> (forall t : T_aug T, tree_root tau = inr t -> grammar_candidate G alpha t GrammarShift) -> tree_priority (grammar_candidate G) alpha (List.hd EOF z) tau) /\ (forall taus, forest_valid G taus -> forall alpha : list Sigma, forall A : N_aug N, forall beta : list Sigma, forall z : list (T_aug T), L.In (A, beta ++ forest_roots taus) (production_rules (G_aug G)) -> L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha -> L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z -> z ≠ [] -> rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z) -> forest_priority (grammar_candidate G) (alpha ++ beta) (List.hd EOF z) taus).
Proof.
  apply tree_forest_valid_ind.
  - intros t TERMINAL alpha z ALPHA TERMINALS NONEMPTY FRESH CONTEXT SHIFT.
    econs. now apply SHIFT.
  - intros A taus RULE VALID IH alpha [ | t z] ALPHA TERMINALS NONEMPTY FRESH CONTEXT SHIFT; [contradiction | ].
    econs.
    + rewrite <- L.app_nil_r with (l := alpha).
      exact (IH alpha A [] (t :: z) RULE ALPHA TERMINALS NONEMPTY CONTEXT).
    + apply lr1_reduction_candidate.
      assert (SOURCE : A ≠ start_symbol') by now intros EQ; subst A.
      eapply lr1_reduction_intro with (alpha := alpha) (z := z); try assumption; reflexivity.
  - intros alpha A beta z RULE ALPHA TERMINALS NONEMPTY CONTEXT. econs.
  - intros tau taus TREE IH FOREST IH' alpha A beta z RULE ALPHA TERMINALS NONEMPTY CONTEXT.
    rewrite forest_roots_cons in RULE.
    obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ SYMBOLS] with RULE by RULES.
    rewrite L.Forall_app in SYMBOLS. destruct SYMBOLS as [BETA ROOTS].
    assert (PREFIX : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ beta)) by now rewrite L.Forall_app.
    assert (DERIVES : rtc (rm_derive G) [inl start_symbol'] ((alpha ++ beta) ++ tree_root tau :: forest_roots taus ++ map inr z)).
    { rewrite <- L.app_assoc.
      change (rtc (rm_derive G) [inl start_symbol'] (alpha ++ beta ++ (tree_root tau :: forest_roots taus) ++ map inr z)).
      rewrite L.app_assoc with (l := beta).
      econs 2; [exact CONTEXT | ]. rewrite <- word_terminal_string with (G := G).
      eapply rm_derive_intro; [exact ALPHA | exact TERMINALS | exact RULE].
    }
    assert (ROOT : L.In (tree_root tau) (vocabulary (G_aug G))) by now inv ROOTS.
    pose proof (forest_head_context G (alpha ++ beta) tau taus z GOOD FOREST PREFIX ROOT TERMINALS DERIVES) as HEAD.
    econs.
    + change (tree_priority (grammar_candidate G) (alpha ++ beta) (List.hd (List.hd EOF z) (yield taus)) tau).
      replace (List.hd (List.hd EOF z) (yield taus)) with (List.hd EOF (yield taus ++ z)) by now destruct (yield taus).
      apply IH; [exact PREFIX | | | | exact HEAD | ].
      * rewrite L.Forall_app. split; [ | exact TERMINALS]. now eapply forest_valid_yield.
      * intros EMPTY. obtain [_ EMPTY'] with EMPTY by L.app_eq_nil. contradiction.
      * obtain [FRESH _] with RULE by production_fresh. intros EQ. apply FRESH.
        rewrite L.in_app_iff. right. now left.
      * intros t EQ. rewrite EQ in RULE. eapply _rule_shift_candidate; [exact RULE | exact ALPHA | exact TERMINALS | exact CONTEXT].
    + rewrite <- L.app_assoc. change (forest_priority (grammar_candidate G) (alpha ++ beta ++ [tree_root tau]) (List.hd EOF z) taus).
      eapply IH' with (A := A); [ | exact ALPHA | exact TERMINALS | exact NONEMPTY | exact CONTEXT].
      now rewrite <- L.app_assoc.
Qed.

Theorem parse_tree_candidates (x : list T) (tau : raw_parse_tree N T)
  (GOOD : isCFG G)
  (TREE : parse_tree G x tau)
  : tree_priority (grammar_candidate G) [] EOF tau.
Proof.
  destruct TREE as [VALID ROOT YIELD].
  pose proof (_tree_forest_candidates GOOD) as [TREE _].
  change (tree_priority (grammar_candidate G) [] (List.hd EOF [EOF]) tau).
  eapply TREE; [exact VALID | econs | | discriminate | | | ].
  - econs; [now left | econs].
  - rewrite ROOT. discriminate.
  - rewrite ROOT. econs 2; [econs 1 | ].
    change (rm_derive G ([] ++ [inl start_symbol'] ++ map inr ([] : list (T_aug T))) ([] ++ [inl (of_N G.(CFG.start_symbol)); inr EOF] ++ map inr ([] : list (T_aug T)))).
    rewrite <- word_terminal_string with (G := G).
    eapply rm_derive_intro; [econs | econs | now left].
  - rewrite ROOT. intros t EQ. discriminate.
Qed.

End TREE_CANDIDATES.

Section SUBTREE_PRIORITY.
Context {N : Type} {T : Type} (G : CFG.t N T).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

(** Each propagation constructor locates the child containing the offending action. *)
Inductive tree_priority_violation : list Sigma -> T_aug T -> raw_parse_tree N T -> Prop :=
  | tree_violation_shift (alpha : list Sigma) (t : T_aug T) (t' : T_aug T)
    (VIOLATION : priority_violation G alpha t' GrammarShift)
    : tree_priority_violation alpha t (PtLeaf t')
  | tree_violation_reduce (alpha : list Sigma) (t : T_aug T) (A : N_aug N) (taus : raw_parse_forest N T)
    (VIOLATION : priority_violation G (alpha ++ forest_roots taus) t (GrammarReduce A (forest_roots taus)))
    : tree_priority_violation alpha t (PtNode A taus)
  | tree_violation_children (alpha : list Sigma) (t : T_aug T) (A : N_aug N) (taus : raw_parse_forest N T)
    (CHILDREN : forest_priority_violation alpha t taus)
    : tree_priority_violation alpha t (PtNode A taus)
with forest_priority_violation : list Sigma -> T_aug T -> raw_parse_forest N T -> Prop :=
  | forest_violation_head (alpha : list Sigma) (t : T_aug T) (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
    (TREE : tree_priority_violation alpha (List.hd t (yield taus)) tau)
    : forest_priority_violation alpha t (tau :: taus)
  | forest_violation_tail (alpha : list Sigma) (t : T_aug T) (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
    (REST : forest_priority_violation (alpha ++ [tree_root tau]) t taus)
    : forest_priority_violation alpha t (tau :: taus).

Lemma _tree_forest_priority_iff_no_violation
  : (forall alpha, forall t, forall tau, tree_priority (grammar_candidate G) alpha t tau -> (tree_priority (grammar_wins G) alpha t tau <-> ~ tree_priority_violation alpha t tau)) /\ (forall alpha, forall t, forall taus, forest_priority (grammar_candidate G) alpha t taus -> (forest_priority (grammar_wins G) alpha t taus <-> ~ forest_priority_violation alpha t taus)).
Proof.
  apply tree_forest_priority_ind.
  - intros alpha t t' SHIFT. split.
    + intros TREE BAD. inv TREE. inv BAD. rewrite grammar_wins_iff_no_priority_violation in SHIFT0. tauto.
    + intros SAFE. econs. rewrite grammar_wins_iff_no_priority_violation. split; [exact SHIFT | ].
      intros BAD. apply SAFE. now apply tree_violation_shift.
  - intros alpha t A taus CHILDREN IH REDUCE. split.
    + intros TREE BAD. inv TREE. inv BAD.
      * rewrite grammar_wins_iff_no_priority_violation in REDUCE0. tauto.
      * rewrite IH in CHILDREN0. contradiction.
    + intros SAFE. econs.
      * rewrite IH. intros BAD. apply SAFE. now apply tree_violation_children.
      * rewrite grammar_wins_iff_no_priority_violation. split; [exact REDUCE | ].
        intros BAD. apply SAFE. now apply tree_violation_reduce.
  - intros alpha t. split.
    + intros FOREST BAD. inv BAD.
    + intros SAFE. econs.
  - intros alpha t tau taus TREE IH FOREST IH'. rewrite forest_priority_cons_iff, IH, IH'. split.
    + intros [HEAD TAIL] BAD. inv BAD; contradiction.
    + intros SAFE. split; intros BAD; apply SAFE; [now apply forest_violation_head | now apply forest_violation_tail].
Qed.

Corollary tree_priority_iff_no_violation (alpha : list Sigma) (t : T_aug T) (tau : raw_parse_tree N T)
  (CANDIDATE : tree_priority (grammar_candidate G) alpha t tau)
  : tree_priority (grammar_wins G) alpha t tau <-> ~ tree_priority_violation alpha t tau.
Proof.
  exact (proj1 _tree_forest_priority_iff_no_violation alpha t tau CANDIDATE).
Qed.

End SUBTREE_PRIORITY.

Section PRIORITY_VIOLATION_CASES.
Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Context (GOOD : isCFG G) (PRODUCTIVE : isAllProductive G).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Opaque LR0.item_discovery.

Lemma priority_violation_cases (alpha : list Sigma) (t : T_aug T) (a : grammar_action N T)
  (CANDIDATE : grammar_candidate G alpha t a)
  : priority_violation G alpha t a \/ ~ priority_violation G alpha t a.
Proof.
  obtain SYMBOLS with GOOD CANDIDATE by grammar_candidate_symbols.
  obtain (I & PREFIX) with CANDIDATE by grammar_candidate_nonempty.
  obtain (q & PATH & _) with GOOD SYMBOLS PREFIX by LR0.construct_path_of_valid_prefix.
  obtain CONCRETE with GOOD PRODUCTIVE PATH CANDIDATE by grammar_candidate_concrete.
  set (a' := concrete_action G q t a) in *.
  assert (ERASE : erase_action a' = a) by apply erase_concrete_action.
  destruct (L.forallb (fun a'' => Prelude.eqb a' a'' || PGS.outranksb G t a' a'') (PGS.candidates G (LALR1.construct G) q t)) eqn: TEST.
  - right. intros [a'' CANDIDATE' DIFFERENT ORDER]. apply ORDER.
    rewrite grammar_candidate_spec with (PATH := PATH) in CANDIDATE' by assumption.
    destruct CANDIDATE' as (b & MEMBER & <-). rewrite <- ERASE, grammar_outranks_erase.
    rewrite PGS.dominant_test in TEST. eapply TEST.
    + rewrite PGS.candidates_spec. exact MEMBER.
    + congruence.
  - left. rewrite L.forallb_spec in TEST. destruct TEST as (b & MEMBER & TEST).
    rewrite orb_false_iff, eqb_neq in TEST. destruct TEST as [DIFFERENT ORDER].
    rewrite PGS.candidates_spec in MEMBER. eapply priority_violation_intro with (a' := erase_action b).
    + eapply candidate_grammar; [exact GOOD | exact PRODUCTIVE | exact PATH | exact MEMBER].
    + intros SAME. apply DIFFERENT. eapply candidate_erase_injective; [exact CONCRETE | exact MEMBER | congruence].
    + rewrite <- ERASE, grammar_outranks_erase, <- PGS.outranksb_spec. congruence.
Qed.

Lemma _tree_forest_priority_violation_cases
  : (forall alpha, forall t, forall tau, tree_priority (grammar_candidate G) alpha t tau -> tree_priority_violation G alpha t tau \/ ~ tree_priority_violation G alpha t tau) /\ (forall alpha, forall t, forall taus, forest_priority (grammar_candidate G) alpha t taus -> forest_priority_violation G alpha t taus \/ ~ forest_priority_violation G alpha t taus).
Proof.
  apply tree_forest_priority_ind.
  - intros alpha t t' SHIFT. obtain [BAD | SAFE] with SHIFT by priority_violation_cases.
    + left. now apply tree_violation_shift.
    + right. intros BAD. inv BAD. contradiction.
  - intros alpha t A taus CHILDREN [BAD | SAFE] REDUCE.
    + left. now apply tree_violation_children.
    + obtain [BAD | SAFE'] with REDUCE by priority_violation_cases.
      * left. now apply tree_violation_reduce.
      * right. intros BAD. inv BAD; contradiction.
  - intros alpha t. right. intros BAD. inv BAD.
  - intros alpha t tau taus TREE [BAD | SAFE] REST IH.
    + left. now apply forest_violation_head.
    + destruct IH as [BAD | SAFE'].
      * left. now apply forest_violation_tail.
      * right. intros BAD. inv BAD; contradiction.
Qed.

Corollary parse_tree_priority_violation_cases (x : list T) (tau : raw_parse_tree N T)
  (TREE : parse_tree G x tau)
  : tree_priority_violation G [] EOF tau \/ ~ tree_priority_violation G [] EOF tau.
Proof.
  obtain CANDIDATE with GOOD TREE by parse_tree_candidates.
  exact (proj1 _tree_forest_priority_violation_cases [] EOF tau CANDIDATE).
Qed.

End PRIORITY_VIOLATION_CASES.

Section SELECTED_TREE_PRIORITY.
Context {N : Type} {T : Type} (G : CFG.t N T).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Lemma selected_parse_priority (taus : raw_parse_forest N T) (x : list T) (tau : raw_parse_tree N T)
  (SELECTED : selected_parse G taus x tau)
  (FOREST : forest_priority (grammar_wins G) [] (grammar_lookahead x) taus)
  : yield tau = yield taus ++ map of_T x /\ tree_priority (grammar_wins G) [] EOF tau /\ grammar_wins G [tree_root tau] EOF GrammarShift.
Proof.
  revert FOREST. induction SELECTED as [tau WIN | taus t x tau WIN SELECTED IH | taus taus' A x tau WIN SELECTED IH]; intros FOREST.
  - rewrite forest_priority_singleton in FOREST. split; [ | now split].
    change (yield tau = (yield tau ++ []) ++ []). now rewrite !L.app_nil_r.
  - assert (EXT : forest_priority (grammar_wins G) [] (grammar_lookahead x) (taus ++ [PtLeaf (of_T t)])).
    { rewrite forest_priority_app, forest_priority_singleton. split; [exact FOREST | now econs]. }
    obtain (YIELD & TREE & ACCEPT) with EXT by IH. split; [ | now split].
    unfold raw_parse_forest in *. rewrite YIELD, yield_forest_insert, yield_leaf. now rewrite <- L.app_assoc.
  - rewrite forest_priority_app in FOREST. destruct FOREST as [PREFIX CHILDREN].
    assert (EXT : forest_priority (grammar_wins G) [] (grammar_lookahead x) (taus ++ [PtNode A taus'])).
    { rewrite forest_priority_app, forest_priority_singleton. split.
      - change (forest_priority (grammar_wins G) [] (List.hd (grammar_lookahead x) (yield taus' ++ [])) taus).
        now rewrite L.app_nil_r.
      - econs; [exact CHILDREN | ]. simpl. now rewrite <- forest_roots_app.
    }
    obtain (YIELD & TREE & ACCEPT) with EXT by IH. split; [ | now split].
    unfold raw_parse_forest in *. rewrite YIELD, yield_forest_insert, yield_node, L.app_nil_r, yield_forest_app. reflexivity.
Qed.

Corollary selected_parse_tree_priority (x : list T) (tau : raw_parse_tree N T)
  (SELECTED : selected_parse_tree G x tau)
  : yield tau = map of_T x /\ tree_priority (grammar_wins G) [] EOF tau /\ grammar_wins G [tree_root tau] EOF GrammarShift.
Proof.
  eapply selected_parse_priority with (taus := []); [exact SELECTED | econs].
Qed.

(** A subtree consumes exactly its yield and leaves its root on the forest.
    The continuation may still have siblings or enclosing reductions to process. *)
Lemma tree_forest_priority_replay
  : (forall alpha : list Sigma, forall t : T_aug T, forall tau : raw_parse_tree N T, tree_priority (grammar_wins G) alpha t tau -> forall taus : raw_parse_forest N T, forall x : list T, forall y : list T, forall tau' : raw_parse_tree N T, alpha = forest_roots taus -> t = grammar_lookahead y -> yield tau = map of_T x -> selected_parse G (taus ++ [tau]) y tau' -> selected_parse G taus (x ++ y) tau') /\ (forall alpha : list Sigma, forall t : T_aug T, forall taus : raw_parse_forest N T, forest_priority (grammar_wins G) alpha t taus -> forall taus' : raw_parse_forest N T, forall x : list T, forall y : list T, forall tau' : raw_parse_tree N T, alpha = forest_roots taus' -> t = grammar_lookahead y -> yield taus = map of_T x -> selected_parse G (taus' ++ taus) y tau' -> selected_parse G taus' (x ++ y) tau').
Proof.
  apply tree_forest_priority_ind.
  - intros alpha t t' SHIFT taus [ | t'' x] y tau' -> -> YIELD REST; [discriminate | ].
    rewrite yield_leaf in YIELD. injection YIELD as -> EMPTY. destruct x; [ | discriminate].
    now eapply selected_parse_shift.
  - intros alpha t A taus CHILDREN IH REDUCE taus' x y tau' -> -> YIELD REST.
    eapply IH; [reflexivity | reflexivity | exact YIELD | ].
    eapply selected_parse_reduce with (A := A); [now rewrite forest_roots_app | exact REST].
  - intros alpha t taus' [ | t' x] y tau' -> -> YIELD REST; [now rewrite L.app_nil_r in REST | discriminate].
  - intros alpha t tau taus TREE IH FOREST IH' taus' x y tau' -> -> YIELD REST.
    change (yield tau ++ yield taus = map of_T x) in YIELD. symmetry in YIELD.
    obtain (x' & x'' & -> & HEAD & TAIL) with YIELD by L.map_eq_app.
    rewrite <- L.app_assoc. eapply IH; [reflexivity | | now symmetry | ].
    + rewrite <- TAIL. now destruct x''.
    + eapply IH'; [now rewrite forest_roots_app | reflexivity | now symmetry | ].
      now rewrite <- L.app_assoc.
Qed.

Theorem selected_parse_tree_iff_tree_priority (x : list T) (tau : raw_parse_tree N T)
  : selected_parse_tree G x tau <-> yield tau = map of_T x /\ tree_priority (grammar_wins G) [] EOF tau /\ grammar_wins G [tree_root tau] EOF GrammarShift.
Proof.
  split; [apply selected_parse_tree_priority | ]. intros (YIELD & TREE & ACCEPT).
  pose proof tree_forest_priority_replay as [REPLAY _].
  unfold selected_parse_tree. rewrite <- L.app_nil_r with (l := x).
  eapply REPLAY with (tau := tau) (alpha := []) (t := EOF); [exact TREE | reflexivity | reflexivity | exact YIELD | ].
  now apply selected_parse_accept.
Qed.

End SELECTED_TREE_PRIORITY.

Section GENERATED_ACCEPT.

Context {N : Type} {T : Type} (G : CFG.t N T) (P : PGS.Parser N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

(** EOF has no precedence. A successful build must therefore leave the
    augmented start production's final shift as the only candidate here. *)
Lemma build_accept_wins
  (BUILD : PGS.build G = inr P)
  : grammar_wins G [inl (of_N G.(CFG.start_symbol))] EOF GrammarShift.
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by PGS.build_inr.
  obtain PATH with GOOD by LR0.construct_start_accept_path.
  change (LR0.reaches M M.(LR0.final_state) ([inl (of_N G.(CFG.start_symbol))] ++ [inr EOF]) M.(LR0.start_state)) in PATH.
  rewrite LR0.reaches_app in PATH. destruct PATH as (q & PREFIX & EDGE).
  obtain TARGET with EDGE by LR0.reaches_target.
  obtain [_ FRESH _ _ _ _ _] with GOOD by LR0.construct_isGood.
  obtain NEXT with EDGE by LR0.reaches_fold.
  change (M.(LR0.transition) q (inr EOF) = M.(LR0.final_state)) in NEXT.
  assert (NONZERO : M.(LR0.transition) q (inr EOF) ≠ 0).
  { rewrite NEXT. intros ZERO. eapply FRESH. rewrite ZERO in TARGET. exact TARGET. }
  assert (SHIFT : PGS.candidate G (LALR1.construct G) q EOF (PGS.Shift M.(LR0.final_state))).
  { rewrite <- NEXT. econs. exact NONZERO. }
  assert (MEMBER : L.In (PGS.Shift M.(LR0.final_state)) (PGS.candidates G (LALR1.construct G) q EOF)).
  { now rewrite PGS.candidates_spec. }
  destruct (PGS.action_at P q EOF) as [a | ] eqn: ACTION.
  - rewrite PGS.build_action in ACTION by exact BUILD. destruct ACTION as [_ DOMINANT].
    assert (SAME : a = PGS.Shift M.(LR0.final_state)).
    { destruct (Prelude.eqb (PGS.Shift M.(LR0.final_state)) a) eqn: EQ.
      - rewrite eqb_eq in EQ. now symmetry.
      - rewrite eqb_neq in EQ. obtain [p p' RANK RANK' LT] with MEMBER EQ by DOMINANT. discriminate RANK'.
    }
    subst a. econs.
    + exact (candidate_grammar G q _ EOF _ GOOD PRODUCTIVE PREFIX SHIFT).
    + intros a' CANDIDATE DIFFERENT.
      rewrite grammar_candidate_spec with (PATH := PREFIX) in CANDIDATE by assumption.
      destruct CANDIDATE as (a & CANDIDATE & <-).
      rewrite <- PGS.candidates_spec in CANDIDATE. change (grammar_outranks G EOF (erase_action (PGS.Shift M.(LR0.final_state))) (erase_action a)). rewrite grammar_outranks_erase.
      eapply DOMINANT; [exact CANDIDATE | ]. intros EQ. subst a. contradiction DIFFERENT. reflexivity.
  - rewrite PGS.build_no_action in ACTION by exact BUILD. destruct ACTION as [EMPTY | BLOCKED].
    + rewrite EMPTY in MEMBER. contradiction.
    + destruct BLOCKED as [p q' a NONASSOC SHIFT' TIED OTHER TIE TOP]. discriminate NONASSOC.
Qed.

End GENERATED_ACCEPT.

Section TREE_SELECTION.
Context {N : Type} {T : Type} (G : CFG.t N T).

Variant priority_language (x : list T) : Prop :=
  | priority_language_intro (tau : raw_parse_tree N T)
    (TREE : parse_tree G x tau)
    (SAFE : ~ tree_priority_violation G [] EOF tau)
    : priority_language x.

Definition priority_coverage : Prop :=
  forall x, x \in language G -> x \in priority_language.

Corollary priority_language_sound (x : list T)
  (GOOD : isCFG G)
  (PRIORITY : x \in priority_language)
  : x \in language G.
Proof.
  destruct PRIORITY as [tau TREE SAFE]. eapply parse_tree_language; [exact GOOD | exact TREE].
Qed.

Lemma LALR1_parse_tree_priority_safe (x : list T) (tau : raw_parse_tree N T)
  (GOOD : isCFG G)
  (LALR : isLALR1 G)
  (TREE : parse_tree G x tau)
  : ~ tree_priority_violation G [] EOF tau.
Proof.
  assert (WINS : forall alpha, forall t, forall a, grammar_candidate G alpha t a -> grammar_wins G alpha t a).
  { intros alpha t a CANDIDATE. obtain SYMBOLS with GOOD CANDIDATE by grammar_candidate_symbols.
    econs; [exact CANDIDATE | ]. intros a' CANDIDATE' DIFFERENT. contradiction DIFFERENT.
    eapply LALR; [exact SYMBOLS | exact CANDIDATE' | exact CANDIDATE].
  }
  obtain CANDIDATES with GOOD TREE by parse_tree_candidates.
  rewrite <- tree_priority_iff_no_violation by exact CANDIDATES.
  exact (proj1 (tree_forest_priority_mono _ _ WINS) [] EOF tau CANDIDATES).
Qed.

Corollary LALR1_priority_coverage
  (GOOD : isCFG G)
  (LALR : isLALR1 G)
  : priority_coverage.
Proof.
  intros x LANGUAGE. obtain (tau & TREE) with LANGUAGE by language_parse_tree.
  eapply priority_language_intro; [exact TREE | ].
  eapply LALR1_parse_tree_priority_safe; [exact GOOD | exact LALR | exact TREE].
Qed.

Theorem parse_tree_selected_iff_no_violation (x : list T) (tau : raw_parse_tree N T)
  (GOOD : isCFG G)
  (TREE : parse_tree G x tau)
  : selected_parse_tree G x tau <-> ~ tree_priority_violation G [] EOF tau /\ ~ priority_violation G [tree_root tau] EOF GrammarShift.
Proof.
  obtain CANDIDATES with GOOD TREE by parse_tree_candidates.
  obtain ACCEPT with TREE by parse_tree_accept_candidate.
  destruct TREE as [VALID ROOT YIELD].
  rewrite selected_parse_tree_iff_tree_priority, tree_priority_iff_no_violation by exact CANDIDATES.
  rewrite grammar_wins_iff_no_priority_violation. tauto.
Qed.

Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Lemma build_selected_priority_iff (P : PGS.Parser N T) (x : list T) (tau : raw_parse_tree N T)
  (BUILD : PGS.build G = inr P)
  : selected_parse_tree G x tau <-> parse_tree G x tau /\ ~ tree_priority_violation G [] EOF tau.
Proof.
  obtain [GOOD _] with BUILD by PGS.build_inr.
  assert (SOUND : selected_parse_tree G x tau -> parse_tree G x tau).
  { intros SELECTED. pose proof (PGS.grammar_run_initial G P BUILD x) as INITIAL.
    assert (RUN : PGS.parsing_run P (PGS.run_initial P x) (inr tau)).
    { eapply selected_parsing with (x' := x); [exact BUILD | exact SELECTED | exact INITIAL | reflexivity]. }
    obtain (VALID & ROOT & YIELD) with BUILD INITIAL RUN by PGS.grammar_parsing_run. now econs.
  }
  split.
  - intros SELECTED. obtain TREE with SELECTED by SOUND. split; [exact TREE | ].
    rewrite parse_tree_selected_iff_no_violation in SELECTED by assumption. exact (proj1 SELECTED).
  - intros [TREE SAFE]. rewrite parse_tree_selected_iff_no_violation by assumption.
    destruct TREE as [VALID ROOT YIELD]. rewrite ROOT. split; [exact SAFE | ].
    pose proof (build_accept_wins G P BUILD) as ACCEPT.
    rewrite grammar_wins_iff_no_priority_violation in ACCEPT. exact (proj2 ACCEPT).
Qed.

Corollary build_run_priority_iff (P : PGS.Parser N T) (TERMINATES : PGS.termination_condition P) (x : list T) (tau : raw_parse_tree N T)
  (BUILD : PGS.build G = inr P)
  : PGS.run_with_termination P TERMINATES x = inr tau <-> parse_tree G x tau /\ ~ tree_priority_violation G [] EOF tau.
Proof.
  rewrite build_run_selected_iff by exact BUILD. exact (build_selected_priority_iff P x tau BUILD).
Qed.

Theorem build_prepared_priority_iff (prepared : PGS.PreparedParser N T) (x : list T) (tau : raw_parse_tree N T)
  (BUILT : PGS.build_prepared G = inr prepared)
  : PGS.run prepared x = inr tau <-> parse_tree G x tau /\ ~ tree_priority_violation G [] EOF tau.
Proof.
  obtain BUILD with BUILT by PGS.build_prepared_table.
  rewrite build_prepared_selected_iff by exact BUILT. exact (build_selected_priority_iff _ x tau BUILD).
Qed.

Corollary build_prepared_priority_unique (prepared : PGS.PreparedParser N T) (x : list T) (tau : raw_parse_tree N T) (tau' : raw_parse_tree N T)
  (BUILT : PGS.build_prepared G = inr prepared)
  (TREE : parse_tree G x tau)
  (SAFE : ~ tree_priority_violation G [] EOF tau)
  (TREE' : parse_tree G x tau')
  (SAFE' : ~ tree_priority_violation G [] EOF tau')
  : tau = tau'.
Proof.
  assert (RUN : PGS.run prepared x = inr tau) by now rewrite build_prepared_priority_iff with (BUILT := BUILT).
  assert (RUN' : PGS.run prepared x = inr tau') by now rewrite build_prepared_priority_iff with (BUILT := BUILT).
  congruence.
Qed.

Theorem build_prepared_priority_failure_iff (prepared : PGS.PreparedParser N T) (x : list T)
  (BUILT : PGS.build_prepared G = inr prepared)
  : (exists error, PGS.run prepared x = inl error) <-> forall tau, parse_tree G x tau -> tree_priority_violation G [] EOF tau.
Proof.
  obtain [GOOD PRODUCTIVE] with BUILT by PGS.build_prepared_grammar. split.
  - intros (error & FAILURE) tau TREE.
    obtain [BAD | SAFE] with GOOD PRODUCTIVE TREE by parse_tree_priority_violation_cases; [exact BAD | ].
    assert (RUN : PGS.run prepared x = inr tau) by now rewrite build_prepared_priority_iff with (BUILT := BUILT).
    congruence.
  - intros VIOLATES. destruct (PGS.run prepared x) as [error | tau] eqn: RUN; [now exists error | ].
    rewrite build_prepared_priority_iff with (BUILT := BUILT) in RUN. destruct RUN as [TREE SAFE].
    contradiction SAFE. eapply VIOLATES. exact TREE.
Qed.

Theorem build_prepared_priority_language_iff (prepared : PGS.PreparedParser N T) (x : list T)
  (BUILT : PGS.build_prepared G = inr prepared)
  : (exists tau, PGS.run prepared x = inr tau) <-> x \in priority_language.
Proof.
  split.
  - intros (tau & RUN). rewrite build_prepared_priority_iff with (BUILT := BUILT) in RUN.
    destruct RUN as [TREE SAFE]. eapply priority_language_intro; [exact TREE | exact SAFE].
  - intros [tau TREE SAFE]. exists tau. now rewrite build_prepared_priority_iff with (BUILT := BUILT).
Qed.

Theorem build_prepared_priority_coverage_iff (prepared : PGS.PreparedParser N T)
  (BUILT : PGS.build_prepared G = inr prepared)
  : priority_coverage <-> forall x, (exists tau, PGS.run prepared x = inr tau) <-> x \in language G.
Proof.
  unfold priority_coverage. split.
  - intros COVER x. rewrite build_prepared_priority_language_iff with (BUILT := BUILT). split; [ | apply COVER].
    obtain [GOOD _] with BUILT by PGS.build_prepared_grammar.
    intros PRIORITY. eapply priority_language_sound; [exact GOOD | exact PRIORITY].
  - intros LANGUAGE x WORD. rewrite <- build_prepared_priority_language_iff with (BUILT := BUILT).
    now rewrite LANGUAGE.
Qed.

End TREE_SELECTION.

Section SUMMARY_COMPLETENESS.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable t : T_aug T.

Definition summary_progress (stack : list nat) (result : head_result N) (rest : list nat) : Prop :=
  match result with
  | HeadStop => True
  | HeadPop n A => forall stack', pop_goto P n A rest = Some stack' -> positive_steps (reduction_step P t) stack stack'
  end.

Lemma summaries_of_sn (stack : list nat)
  (NORMAL : SN.sn (reduction_step P t) stack)
  : (forall q, forall rest, stack = q :: rest -> exists result, head_summary P t q result /\ summary_progress stack result rest) /\ (forall q, forall q', forall rest, stack = q' :: q :: rest -> exists result, chain_summary P t q q' result /\ summary_progress stack result rest).
Proof.
  obtain NORMAL' with NORMAL by SN.positive_steps_sn.
  clear NORMAL. induction NORMAL' as [stack NEXT IH].
  assert (HEAD : forall q, forall rest, stack = q :: rest -> exists result, head_summary P t q result /\ summary_progress stack result rest).
  { intros q rest EQ. subst stack.
    destruct (action_at P q t) as [[q' | A [ | X omega]] | ] eqn: ACTION.
    - exists HeadStop. split; [ | exact I]. eapply head_summary_stop. intros A omega EQ. congruence.
    - assert (STEP : reduction_step P t (q :: rest) (goto_at P q A :: q :: rest)).
      { econs. unfold reduction_next. rewrite ACTION. reflexivity. }
      assert (STEPS : positive_steps (reduction_step P t) (q :: rest) (goto_at P q A :: q :: rest)) by now eapply positive_steps_once.
      obtain [_ CHAIN] with STEPS by IH.
      pose proof (CHAIN q (goto_at P q A) rest eq_refl) as (result & SUMMARY & PROGRESS).
      exists result. split.
      + eapply head_summary_push; [exact ACTION | exact SUMMARY].
      + destruct result as [ | n A']; [exact I | ]. intros stack' POP.
        eapply positive_steps_cons; [exact STEP | ]. eapply PROGRESS. exact POP.
    - exists (HeadPop (length omega) A). split.
      + eapply head_summary_pop. exact ACTION.
      + intros stack' POP. eapply positive_steps_once. econs.
        unfold reduction_next. rewrite ACTION. exact POP.
    - exists HeadStop. split; [ | exact I]. eapply head_summary_stop. intros A omega EQ. congruence.
  }
  split; [exact HEAD | ]. intros q q' rest EQ. subst stack.
  pose proof (HEAD q' (q :: rest) eq_refl) as (result & SUMMARY & PROGRESS).
  destruct result as [ | [ | n] A].
  - exists HeadStop. split; [now eapply chain_summary_stop | exact I].
  - assert (STEPS : positive_steps (reduction_step P t) (q' :: q :: rest) (goto_at P q A :: q :: rest)).
    { eapply PROGRESS. reflexivity. }
    obtain [_ CHAIN] with STEPS by IH.
    pose proof (CHAIN q (goto_at P q A) rest eq_refl) as (result & SUMMARY' & PROGRESS').
    exists result. split.
    + eapply chain_summary_next; [exact SUMMARY | exact SUMMARY'].
    + destruct result as [ | n A']; [exact I | ]. intros stack' POP.
      destruct STEPS as [stack'' FIRST REST].
      obtain STEPS' with POP by PROGRESS'. destruct STEPS' as [stack''' FIRST' REST'].
      econs; [exact FIRST | ]. eapply rtc_trans; [exact REST | ].
      eapply rtc_cons; [exact FIRST' | exact REST'].
  - exists (HeadPop n A). split; [now eapply chain_summary_pop | ].
    intros stack' POP. eapply PROGRESS. exact POP.
Qed.

Corollary head_summary_of_sn (q : nat) (stack : list nat)
  (NORMAL : SN.sn (reduction_step P t) (q :: stack))
  : exists result, head_summary P t q result.
Proof.
  obtain [HEAD _] with NORMAL by summaries_of_sn.
  pose proof (HEAD q stack eq_refl) as (result & SUMMARY & _).
  now exists result.
Qed.

Corollary chain_summary_of_sn (q : nat) (q' : nat) (stack : list nat)
  (NORMAL : SN.sn (reduction_step P t) (q' :: q :: stack))
  : exists result, chain_summary P t q q' result.
Proof.
  obtain [_ CHAIN] with NORMAL by summaries_of_sn.
  pose proof (CHAIN q q' stack eq_refl) as (result & SUMMARY & _).
  now exists result.
Qed.

End SUMMARY_COMPLETENESS.

Section FINITE_ACCEPTANCE.
Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : Parser N T) (BUILD : build G = inr P) (UNIQUE : conflict_free G (LALR1.construct G)).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

Theorem build_parsing_complete (x : list T) (tau : raw_parse_tree N T)
  (TREE : parse_tree G x tau)
  : parsing_run P (run_initial P x) (inr tau).
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  destruct TREE as [VALID ROOT YIELD].
  obtain PATH with GOOD by LR0.construct_start_accept_path.
  change (LR0.reaches M M.(LR0.final_state) ([inl (of_N G.(CFG.start_symbol))] ++ [inr EOF]) M.(LR0.start_state)) in PATH.
  rewrite LR0.reaches_app in PATH. destruct PATH as (q & HEAD & EOF_PATH).
  assert (PREFIX : LR0.reaches M M.(LR0.start_state) [] M.(LR0.start_state)).
  { econs 1. eapply LR0.reaches_source. exact HEAD. }
  assert (CONTEXT : rtc (rm_derive G) [inl start_symbol'] ([] ++ tree_root tau :: map inr (input_suffix []))).
  { rewrite ROOT. econs 2; [econs 1 | ].
    change (rm_derive G ([] ++ [inl start_symbol'] ++ map inr ([] : list (T_aug T))) ([] ++ [inl (of_N G.(CFG.start_symbol)); inr EOF] ++ map inr ([] : list (T_aug T)))).
    rewrite <- word_terminal_string with (G := G).
    eapply rm_derive_intro; [econs | econs | now left].
  }
  assert (TAIL : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (input_suffix [])).
  { econs; [now left | econs]. }
  assert (STEPS : rtc (parsing_step P) (mk_run_state M.(LR0.start_state) [] (x ++ [])) (mk_run_state q [(M.(LR0.start_state), tau)] [])).
  { eapply tree_forest_progress; [exact BUILD | exact UNIQUE | exact VALID | econs | exact PREFIX | | exact CONTEXT | exact TAIL | exact YIELD | ].
    - rewrite ROOT. exact HEAD.
    - rewrite ROOT. discriminate.
  }
  rewrite L.app_nil_r in STEPS.
  unfold run_initial.
  rewrite build_start with (BUILD := BUILD).
  eapply parsing_run_prefix; [exact STEPS | ].
  eapply parsing_run_accept. eapply parsing_accept_intro. eapply complete_shift; [exact BUILD | exact UNIQUE | exact EOF_PATH].
Qed.

Lemma build_parsing_language_complete (x : list T)
  (LANGUAGE : x \in language G)
  : exists tau, parsing_run P (run_initial P x) (inr tau).
Proof.
  obtain (tau & TREE) with LANGUAGE by language_parse_tree.
  exists tau. now eapply build_parsing_complete.
Qed.

Theorem built_conflict_free_unambiguous (x : list T) (tau : raw_parse_tree N T) (tau' : raw_parse_tree N T)
  (TREE : parse_tree G x tau)
  (TREE' : parse_tree G x tau')
  : tau = tau'.
Proof.
  obtain RUN with TREE by build_parsing_complete.
  obtain RUN' with TREE' by build_parsing_complete.
  obtain EQ with RUN RUN' by parsing_run_deterministic. now injection EQ.
Qed.

End FINITE_ACCEPTANCE.

Section PARSING_PREFIX.
Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Lemma parsing_run_step_cancel (state : RunState N T) (state' : RunState N T) (result : ParseError N T + raw_parse_tree N T)
  (STEP : parsing_step P state state')
  (RUN : parsing_run P state result)
  : parsing_run P state' result.
Proof.
  rewrite <- parsing_step_spec in STEP.
  destruct RUN as [state tau ACCEPT | state error FAILURE | state state'' result STEP' REST].
  - rewrite <- parsing_accept_spec with (N_hasEqDec := N_hasEqDec) in ACCEPT. congruence.
  - rewrite <- parsing_failure_spec in FAILURE. congruence.
  - rewrite <- parsing_step_spec in STEP'. rewrite STEP in STEP'. injection STEP' as <-. exact REST.
Qed.

Lemma parsing_run_steps_cancel (state : RunState N T) (state' : RunState N T) (result : ParseError N T + raw_parse_tree N T)
  (STEPS : rtc (parsing_step P) state state')
  (RUN : parsing_run P state result)
  : parsing_run P state' result.
Proof.
  induction STEPS as [ | state' state'' STEPS IH STEP].
  - exact RUN.
  - eapply parsing_run_step_cancel; [exact STEP | exact IH].
Qed.

End PARSING_PREFIX.

Section EPSILON_REALIZATION.
Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : Parser N T) (BUILD : build G = inr P) (UNIQUE : conflict_free G (LALR1.construct G)).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

Theorem built_epsilon_realization (q : nat) (t : T_aug T) (A : N_aug N)
  (ACTION : action_at P q t = Some (Reduce A []))
  : exists stack, exists y, exists tau, input_lookahead y = t /\ parsing_run P (mk_run_state q stack y) (inr tau).
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  obtain [[STATE REDUCE] LOOKAHEAD] with BUILD ACTION by build_reduce.
  obtain SOURCE with REDUCE by LR0.construct_reduce_nonstart.
  obtain [_ _ _ _ _ _ RULES] with GOOD by LR0.construct_isGood.
  obtain (A' & EQ & RULE) with STATE REDUCE by RULES. injection EQ as <-.
  obtain (alpha & z & ALPHA & TERMINALS & PATH & DERIVES) with BUILD ACTION by build_reduce_sound.
  rewrite L.app_nil_r in PATH.
  change (rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr (t :: z))) in DERIVES.
  obtain (y & SUFFIX & START_FRESH & EOF_FRESH) with SOURCE DERIVES by rm_derives_context_source.
  change (t :: z = input_suffix y) in SUFFIX.
  assert (LOOK : input_lookahead y = t).
  { destruct y as [ | t' y].
    - change (t :: z = [EOF]) in SUFFIX. change (EOF = t). congruence.
    - change (t :: z = of_T t' :: (map of_T y ++ [EOF])) in SUFFIX. change (of_T t' = t). congruence.
  }
  assert (TAIL : L.Forall (fun t' => L.In t' (terminal_symbols (G_aug G))) (input_suffix y)).
  { now rewrite <- SUFFIX. }
  assert (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ map inr (input_suffix y))).
  { econs 2; [exact DERIVES | ]. rewrite <- SUFFIX.
    change (rm_derive G (alpha ++ [inl A] ++ map inr (t :: z)) (alpha ++ [] ++ map inr (t :: z))).
    rewrite <- word_terminal_string with (G := G).
    eapply rm_derive_intro; [exact ALPHA | exact TERMINALS | exact RULE].
  }
  obtain (x & taus & VALID & ROOTS & YIELD & X) with GOOD PRODUCTIVE ALPHA START_FRESH EOF_FRESH by source_productive_forest.
  assert (Y : L.Forall (fun t' => L.In t' (terminal_symbols G)) y).
  { unfold input_suffix in TAIL. rewrite L.Forall_app in TAIL. destruct TAIL as [Y _].
    now eapply source_terminals.
  }
  assert (LANGUAGE : x ++ y \in language G).
  { split; [now rewrite L.Forall_app | ]. eapply augmented_implies_language.
    obtain DERIVES' with GOOD VALID by forest_valid_rm_derives. rewrite ROOTS, YIELD in DERIVES'.
    assert (EMPTY : L.Forall (fun X => L.In X (vocabulary (G_aug G))) []) by econs.
    obtain [_ SUFFIX_DERIVES] with EMPTY TAIL DERIVES' by rm_derives_closure.
    rewrite word_terminal_string in SUFFIX_DERIVES.
    assert (FULL : rtc (rm_derive G) [inl start_symbol'] (map inr (map of_T x) ++ map inr (input_suffix y))).
    { eapply rtc_trans; [exact CONTEXT | exact SUFFIX_DERIVES]. }
    obtain FULL' with FULL by rm_derives_implies_derives.
    rewrite word_source_terminal_string with (G := G), word_terminal_string with (G := G).
    unfold input_suffix in FULL'. repeat rewrite L.map_app in FULL'. repeat rewrite L.map_app.
    repeat rewrite <- L.app_assoc in FULL'. repeat rewrite <- L.app_assoc. exact FULL'.
  }
  obtain (tau & RUN) with BUILD UNIQUE LANGUAGE by build_parsing_language_complete.
  assert (INITIAL : LR0.reaches M M.(LR0.start_state) [] M.(LR0.start_state)).
  { econs 1. eapply LR0.reaches_source. exact PATH. }
  assert (EMPTY : L.Forall (fun X => L.In X (vocabulary (G_aug G))) []) by econs.
  assert (PATH' : LR0.reaches M q (forest_roots taus) M.(LR0.start_state)).
  { now rewrite ROOTS. }
  assert (CONTEXT' : rtc (rm_derive G) [inl start_symbol'] ([] ++ forest_roots taus ++ map inr (input_suffix y))).
  { now rewrite ROOTS. }
  assert (FRESH : ~ L.In (inl start_symbol') (forest_roots taus)) by now rewrite ROOTS.
  pose proof (tree_forest_progress G P BUILD UNIQUE) as [_ PROGRESS].
  pose proof (PROGRESS taus VALID [] M.(LR0.start_state) q [] x y EMPTY INITIAL PATH' CONTEXT' TAIL YIELD FRESH) as (stack & PUSH & STEPS).
  assert (STEPS' : rtc (parsing_step P) (run_initial P (x ++ y)) (mk_run_state q stack y)).
  { unfold run_initial. rewrite build_start with (BUILD := BUILD).
    exact STEPS.
  }
  exists stack, y, tau. split; [exact LOOK | ].
  eapply parsing_run_steps_cancel; [exact STEPS' | exact RUN].
Qed.

End EPSILON_REALIZATION.

Section ACCEPTING_REDUCTION.
Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Lemma parsing_accepting_reduction_sn (state : RunState N T) (tau : raw_parse_tree N T)
  (RUN : parsing_run P state (inr tau))
  : SN.sn (reduction_step P (input_lookahead state.(runner_input))) (state.(runner_state) :: map fst state.(runner_stack)).
Proof.
  remember (inr tau) as result eqn: RESULT. revert tau RESULT.
  induction RUN as [state tau ACCEPT | state error FAILURE | state state' result STEP RUN IH]; intros tau' RESULT.
  - destruct ACCEPT as [q q' q'' tau ACTION].
    change (SN.sn (reduction_step P EOF) (q :: map fst [(q'', tau)])).
    econs. intros stack' [NEXT]. unfold reduction_next in NEXT. rewrite ACTION in NEXT. discriminate.
  - discriminate.
  - subst result. pose proof (IH tau' eq_refl) as NORMAL.
    destruct STEP as [q stack t x q' ACTION | q stack x A omega q' taus stack' q'' ACTION POP GOTO NONZERO].
    + change (SN.sn (reduction_step P (of_T t)) (q :: map fst stack)).
      econs. intros stack'' [NEXT]. unfold reduction_next in NEXT. rewrite ACTION in NEXT. discriminate.
    + change (SN.sn (reduction_step P (input_lookahead x)) (q :: map fst stack)).
      econs. intros stack'' [NEXT]. unfold reduction_next in NEXT. rewrite ACTION in NEXT.
      rewrite <- stack_pop_spec in POP.
      obtain SKIP with POP by pop_trees_states.
      unfold pop_goto in NEXT. rewrite SKIP, GOTO in NEXT. injection NEXT as <-.
      exact NORMAL.
Qed.

End ACCEPTING_REDUCTION.

Section GENERATED_HEADS.
Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : Parser N T) (BUILD : build G = inr P) (UNIQUE : conflict_free G (LALR1.construct G)).

Theorem generated_head_summaries (t : T_aug T) (q : nat)
  : exists result, head_summary P t q result.
Proof.
  destruct (action_at P q t) as [[q' | A [ | X omega]] | ] eqn: ACTION.
  - exists HeadStop. eapply head_summary_stop. intros A omega EQ. congruence.
  - obtain (stack & y & tau & LOOK & RUN) with BUILD UNIQUE ACTION by built_epsilon_realization.
    obtain NORMAL with RUN by parsing_accepting_reduction_sn.
    change (SN.sn (reduction_step P (input_lookahead y)) (q :: map fst stack)) in NORMAL.
    rewrite LOOK in NORMAL. eapply head_summary_of_sn. exact NORMAL.
  - exists (HeadPop (length omega) A). eapply head_summary_pop with (X := X) (rhs := omega). exact ACTION.
  - exists HeadStop. eapply head_summary_stop. intros A omega EQ. congruence.
Qed.

End GENERATED_HEADS.

Section ACCESSIBLE_UNIQUENESS.
Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : PGS.Parser N T) (BUILD : PGS.build G = inr P) (UNIQUE : PGS.conflict_free G (LALR1.construct G)).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Theorem built_accessible_tree_unambiguous (alpha : list Sigma) (A : N_aug N) (z : list (T_aug T)) (tau : raw_parse_tree N T) (tau' : raw_parse_tree N T)
  (SOURCE : A ≠ start_symbol')
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
  (VALID : tree_valid G tau)
  (VALID' : tree_valid G tau')
  (ROOT : tree_root tau = inl A)
  (ROOT' : tree_root tau' = inl A)
  (YIELD : yield tau = yield tau')
  : tau = tau'.
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by PGS.build_inr.
  obtain (y & SUFFIX & START & END) with SOURCE CONTEXT by rm_derives_context_source.
  obtain DERIVES with CONTEXT by rm_derives_implies_derives.
  assert (INITIAL : L.Forall (fun X => L.In X (vocabulary (G_aug G))) [inl start_symbol']).
  { econs; [ | econs]. rewrite in_vocabulary_iff with (G := G_aug G). now left. }
  obtain SYMBOLS with GOOD INITIAL DERIVES by derives_declared.
  rewrite L.Forall_app, L.Forall_cons_iff in SYMBOLS. destruct SYMBOLS as (ALPHA & _ & Z).
  rewrite L.Forall_map in Z.
  assert (TERMINALS : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z).
  { rewrite L.Forall_forall in Z |- *. intros t IN. obtain SYMBOL with IN by Z.
    now rewrite in_vocabulary_iff with (G := G_aug G) in SYMBOL.
  }
  rewrite SUFFIX, L.Forall_app in TERMINALS. destruct TERMINALS as [TERMINALS _].
  assert (DERIVES' : rtc (derive G) [inl (of_N G.(CFG.start_symbol))] (alpha ++ inl A :: map inr (map of_T y))).
  { eapply augmented_context_derives. rewrite SUFFIX, L.map_app in DERIVES.
    rewrite <- L.app_assoc. exact DERIVES.
  }
  obtain (x & taus & FOREST & ROOTS & PREFIX_YIELD & X) with GOOD PRODUCTIVE ALPHA START END by source_productive_forest.
  obtain (x' & TREE_YIELD) with GOOD VALID ROOT SOURCE by nonstart_tree_source_yield.
  assert (LEAVES : forest_valid G (map (@PtLeaf N T) (map of_T y))) by now eapply forest_valid_leaves.
  assert (FOREST' : forest_valid G (taus ++ tau :: map (@PtLeaf N T) (map of_T y))).
  { rewrite forest_valid_app. split; [exact FOREST | ]. now econs. }
  assert (FOREST'' : forest_valid G (taus ++ tau' :: map (@PtLeaf N T) (map of_T y))).
  { rewrite forest_valid_app. split; [exact FOREST | ]. now econs. }
  assert (ROOTS' : forest_roots (taus ++ tau :: map (@PtLeaf N T) (map of_T y)) = alpha ++ inl A :: map inr (map of_T y)).
  { now rewrite forest_roots_app, forest_roots_cons, forest_roots_leaves, ROOTS, ROOT. }
  assert (ROOTS'' : forest_roots (taus ++ tau' :: map (@PtLeaf N T) (map of_T y)) = alpha ++ inl A :: map inr (map of_T y)).
  { now rewrite forest_roots_app, forest_roots_cons, forest_roots_leaves, ROOTS, ROOT'. }
  obtain (taus' & taus'' & FOREST''' & FOREST'''' & ROOTS''' & ROOTS'''' & YIELD' & YIELD'' & INJECTIVE) with DERIVES' FOREST' FOREST'' ROOTS' ROOTS'' by forest_derives_joint.
  obtain (tau'' & SAME & ROOT'') with ROOTS''' by forest_roots_singleton.
  obtain (tau''' & SAME' & ROOT''') with ROOTS'''' by forest_roots_singleton.
  subst taus' taus''.
  rewrite forest_valid_forall, L.Forall_cons_iff in FOREST''', FOREST''''.
  destruct FOREST''' as [VALID'' _], FOREST'''' as [VALID''' _].
  change (yield tau'' ++ [] = yield (taus ++ tau :: map (@PtLeaf N T) (map of_T y))) in YIELD'.
  change (yield tau''' ++ [] = yield (taus ++ tau' :: map (@PtLeaf N T) (map of_T y))) in YIELD''.
  rewrite L.app_nil_r, yield_forest_insert in YIELD', YIELD''.
  unfold raw_parse_forest in YIELD', YIELD'', PREFIX_YIELD.
  rewrite yield_forest_leaves, PREFIX_YIELD, TREE_YIELD in YIELD'.
  rewrite yield_forest_leaves, PREFIX_YIELD, <- YIELD, TREE_YIELD in YIELD''.
  assert (TREE : parse_tree G (x ++ x' ++ y) tau'').
  { econs; [exact VALID'' | exact ROOT'' | ]. rewrite YIELD', !L.map_app. reflexivity. }
  assert (TREE' : parse_tree G (x ++ x' ++ y) tau''').
  { econs; [exact VALID''' | exact ROOT''' | ]. rewrite YIELD'', !L.map_app. reflexivity. }
  obtain SAME with BUILD UNIQUE TREE TREE' by built_conflict_free_unambiguous.
  assert (SAME' : [tau''] = [tau''']) by now rewrite SAME.
  obtain SAME'' with SAME' by INJECTIVE. obtain SAME''' with SAME'' by L.app_inv_head.
  now injection SAME'''.
Qed.

End ACCESSIBLE_UNIQUENESS.

Section GENERATED_STACKS.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

Lemma forest_path_stack (taus : raw_parse_forest N T) (q : nat) (q' : nat) (stack : list (nat * raw_parse_tree N T))
  (TREES : forest_valid G taus)
  (PATH : LR0.reaches M q' (forest_roots taus) q)
  (STACK : grammar_stack G q stack)
  : exists stack', grammar_stack G q' stack'.
Proof.
  revert q q' stack PATH STACK.
  induction TREES as [ | tau taus TREE TREES IH]; intros q q' stack PATH STACK.
  - rewrite LR0.reaches_nil_iff in PATH. destruct PATH as [_ <-]. now exists stack.
  - rewrite forest_roots_cons, LR0.reaches_cons_iff in PATH. destruct PATH as [_ REST]. eapply IH; [exact REST | ].
    eapply grammar_stack_push; [exact STACK | exact TREE | reflexivity | ].
    eapply LR0.reaches_source. exact REST.
Qed.

Lemma reachable_grammar_stack (q : nat)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (STATE : L.In q M.(LR0.states))
  : exists stack, grammar_stack G q stack.
Proof.
  obtain (alpha & SYMBOLS & PATH) with GOOD STATE by LR0.construct_reachable.
  obtain (z & TERMINALS & DERIVES) with GOOD PRODUCTIVE SYMBOLS by all_productive_word.
  obtain DERIVES' with DERIVES by rm_derives_implies_derives.
  obtain (taus & TREES & ROOTS & YIELD) with TERMINALS DERIVES' by derives_forest.
  rewrite <- ROOTS in PATH. eapply forest_path_stack; [exact TREES | exact PATH | econs].
Qed.

Context (P : Parser N T) (BUILD : build G = inr P).

Lemma built_zero_action (t : T_aug T)
  : action_at P 0 t = None.
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  obtain [_ FRESH _ _ _ _ _] with GOOD by LR0.construct_isGood.
  destruct (action_at P 0 t) as [[q | A omega] | ] eqn: ACTION; [ | | reflexivity].
  - obtain (_ & STATE & _) with BUILD ACTION by build_shift. contradiction.
  - obtain [[STATE _] _] with BUILD ACTION by build_reduce. contradiction.
Qed.

Lemma built_goto_stack (q : nat) (A : N_aug N)
  (NONZERO : goto_at P q A ≠ 0)
  : exists stack, exists tau, grammar_stack G (goto_at P q A) ((q, tau) :: stack) /\ tree_valid G tau /\ tree_root tau = inl A.
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  pose proof (build_goto G P q A BUILD) as EDGE.
  change (goto_at P q A = M.(LR0.transition) q (inl A)) in EDGE.
  assert (NONZERO' : M.(LR0.transition) q (inl A) ≠ 0) by now rewrite <- EDGE.
  obtain STATE with NONZERO' by LR0.construct_transition_source.
  obtain SYMBOL with NONZERO' by LR0.construct_transition_symbol.
  obtain (stack & STACK) with GOOD PRODUCTIVE STATE by reachable_grammar_stack.
  obtain (tau & TREE & ROOT) with GOOD PRODUCTIVE SYMBOL by productive_symbol_tree.
  exists stack, tau. splits; [ | exact TREE | exact ROOT].
  eapply grammar_stack_push; [exact STACK | exact TREE | | ].
  - rewrite ROOT. symmetry. exact EDGE.
  - obtain [_ _ _ _ CLOSED _ _] with GOOD by LR0.construct_isGood.
    pose proof (CLOSED q (inl A) STATE) as [TARGET | ZERO].
    + rewrite EDGE. exact TARGET.
    + contradiction.
Qed.

End GENERATED_STACKS.

Section INCOMING_SYMBOL.
Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : Parser N T) (BUILD : build G = inr P).
#[local] Opaque LR0.item_discovery.

Lemma grammar_stack_goto_root (q : nat) (A : N_aug N) (tau : raw_parse_tree N T) (stack : list (nat * raw_parse_tree N T))
  (STACK : grammar_stack G (goto_at P q A) ((q, tau) :: stack))
  (TARGET : goto_at P q A ≠ 0)
  : tree_root tau = inl A.
Proof.
  inv STACK. pose proof (build_goto G P q A BUILD) as GOTO.
  eapply LR0.construct_incoming_unique with (q := q) (q' := q).
  - rewrite EDGE. exact TARGET.
  - now rewrite EDGE, GOTO.
Qed.

End INCOMING_SYMBOL.

Section SUMMARY_PROGRESS.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable t : T_aug T.

Lemma summaries_progress
  : (forall q, forall result, head_summary P t q result -> forall stack, summary_progress P t (q :: stack) result stack) /\ (forall q, forall q', forall result, chain_summary P t q q' result -> forall stack, summary_progress P t (q' :: q :: stack) result stack).
Proof.
  apply summary_ind.
  - intros q STOP stack. exact I.
  - intros q A X omega ACTION stack stack' POP. eapply positive_steps_once. econs.
    unfold reduction_next. rewrite ACTION. exact POP.
  - intros q A result ACTION CHAIN IH stack.
    destruct result as [ | n A']; [exact I | ]. intros stack' POP.
    eapply positive_steps_cons with (x' := goto_at P q A :: q :: stack).
    + econs. unfold reduction_next. rewrite ACTION. reflexivity.
    + eapply IH. exact POP.
  - intros q q' HEAD IH stack. exact I.
  - intros q q' n A HEAD IH stack stack' POP. eapply IH. exact POP.
  - intros q q' A result HEAD IH CHAIN IH' stack.
    destruct result as [ | n A']; [exact I | ]. intros stack' POP.
    eapply positive_steps_trans with (x' := goto_at P q A :: q :: stack).
    + eapply IH. reflexivity.
    + eapply IH'. exact POP.
Qed.

End SUMMARY_PROGRESS.

Section LOCAL_STACKS.

Context {N : Type} {T : Type}.
#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Corollary stack_pop_append (omega : list Sigma) (q : nat) (stack : Stack) (q' : nat) (taus : raw_parse_forest N T) (stack' : Stack) (stack'' : Stack)
  (POP : stack_pop omega q stack q' taus stack')
  : stack_pop omega q (stack ++ stack'') q' taus (stack' ++ stack'').
Proof.
  induction POP; simpl; econs. exact IHPOP.
Qed.

Lemma stack_pop_forest (omega : list Sigma) (q : nat) (stack : Stack) (q' : nat) (taus : raw_parse_forest N T) (stack' : Stack)
  (POP : stack_pop omega q stack q' taus stack')
  : stack_forest stack = stack_forest stack' ++ taus.
Proof.
  induction POP.
  - now rewrite L.app_nil_r.
  - rewrite stack_forest_cons, IHPOP, L.app_assoc. reflexivity.
Qed.

Context (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable t : T_aug T.

Definition local_controls (state : nat * Stack) : list nat :=
  fst state :: map fst (snd state).

Variant local_reduction : nat * Stack -> nat * Stack -> Prop :=
  | local_reduction_intro (q : nat) (stack : Stack) (A : N_aug N) (omega : list Sigma) (q' : nat) (taus : raw_parse_forest N T) (stack' : Stack)
    (ACTION : action_at P q t = Some (Reduce A omega))
    (POP : stack_pop omega q stack q' taus stack')
    : local_reduction (q, stack) (goto_at P q' A, (q', PtNode A taus) :: stack').

Lemma reduction_local (q : nat) (stack : Stack) (controls : list nat)
  (STEP : reduction_step P t (q :: map fst stack) controls)
  : exists q', exists stack', controls = q' :: map fst stack' /\ local_reduction (q, stack) (q', stack').
Proof.
  destruct STEP as [NEXT]. unfold reduction_next in NEXT.
  destruct (action_at P q t) as [[q' | A omega] | ] eqn: ACTION; try discriminate.
  destruct (pop_trees omega q stack []) as [[[q' taus] stack'] | ] eqn: POP.
  - obtain STATES with POP by pop_trees_states.
    unfold pop_goto in NEXT. rewrite STATES in NEXT. injection NEXT as <-.
    exists (goto_at P q' A), ((q', PtNode A taus) :: stack'). split; [reflexivity | ].
    econs; [exact ACTION | ]. now rewrite <- stack_pop_spec.
  - rewrite pop_trees_underflow in POP. unfold pop_goto in NEXT.
    rewrite L.skipn_all2 in NEXT; [discriminate | ]. simpl. rewrite L.length_map. lia.
Qed.

Lemma reductions_local (controls : list nat) (controls' : list nat)
  (STEPS : rtc (reduction_step P t) controls controls')
  : forall q, forall stack, controls = q :: map fst stack -> exists q', exists stack', controls' = q' :: map fst stack' /\ rtc local_reduction (q, stack) (q', stack').
Proof.
  induction STEPS as [ | controls' controls'' STEPS IH STEP]; intros q stack EQ.
  - exists q, stack. split; [exact EQ | econs 1].
  - obtain (q' & stack' & EQ' & STEPS') with EQ by IH.
    rewrite EQ' in STEP. obtain (q'' & stack'' & EQ'' & STEP') with STEP by reduction_local.
    exists q'', stack''. split; [exact EQ'' | ]. econs 2; [exact STEPS' | exact STEP'].
Qed.

Lemma positive_reductions_local (q : nat) (stack : Stack) (controls : list nat)
  (STEPS : positive_steps (reduction_step P t) (q :: map fst stack) controls)
  : exists q', exists stack', controls = q' :: map fst stack' /\ positive_steps local_reduction (q, stack) (q', stack').
Proof.
  destruct STEPS as [controls' FIRST REST].
  obtain (q' & stack' & EQ & STEP) with FIRST by reduction_local.
  pose proof (reductions_local _ _ REST q' stack' EQ) as (q'' & stack'' & EQ' & STEPS).
  exists q'', stack''. split; [exact EQ' | ]. econs; [exact STEP | exact STEPS].
Qed.

Lemma local_reduction_forest (state : nat * Stack) (state' : nat * Stack)
  (STEP : local_reduction state state')
  : forest_reduction (stack_forest (snd state)) (stack_forest (snd state')).
Proof.
  destruct STEP as [q stack A omega q' taus stack' ACTION POP]. simpl.
  rewrite stack_forest_cons, stack_pop_forest with (q := q) (q' := q') (omega := omega) (taus := taus) (stack' := stack') by exact POP.
  econs.
Qed.

Lemma forest_reduction_yield (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
  (STEP : forest_reduction taus taus')
  : yield taus' = yield taus.
Proof.
  destruct STEP. unfold raw_parse_forest. rewrite !yield_forest_app.
  change (yield taus ++ (yield taus' ++ []) = yield taus ++ yield taus').
  now rewrite L.app_nil_r.
Qed.

End LOCAL_STACKS.

Section LOCAL_GRAMMAR.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : Parser N T) (BUILD : build G = inr P).
#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

Lemma local_reduction_grammar (t : T_aug T) (state : nat * Stack) (state' : nat * Stack) (stack : Stack)
  (GRAMMAR : grammar_stack G (fst state) (snd state ++ stack))
  (STEP : local_reduction P t state state')
  : grammar_stack G (fst state') (snd state' ++ stack).
Proof.
  destruct STEP as [q stack' A omega q' taus stack'' ACTION POP]. simpl in *.
  pose proof (stack_pop_append omega q stack' q' taus stack'' stack POP) as POP'.
  obtain (REST & TREES & LENGTH & FOREST) with POP' GRAMMAR by grammar_stack_pop.
  obtain [_ TREE] with BUILD GRAMMAR ACTION POP' by grammar_reduction_children.
  obtain NONZERO with BUILD GRAMMAR ACTION POP' by grammar_reduction_goto.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  pose proof (build_goto G P q' A BUILD) as EDGE.
  change (goto_at P q' A = M.(LR0.transition) q' (inl A)) in EDGE.
  obtain SOURCE with GOOD REST by grammar_stack_state.
  obtain [_ _ _ _ CLOSED _ _] with GOOD by LR0.construct_isGood.
  pose proof (CLOSED q' (inl A) SOURCE) as [TARGET | ZERO].
  - eapply grammar_stack_push; [exact REST | exact TREE | | ].
    + symmetry. exact EDGE.
    + rewrite EDGE. exact TARGET.
  - contradiction NONZERO. congruence.
Qed.

Lemma local_reductions_grammar (t : T_aug T) (state : nat * Stack) (state' : nat * Stack) (stack : Stack)
  (GRAMMAR : grammar_stack G (fst state) (snd state ++ stack))
  (STEPS : positive_steps (local_reduction P t) state state')
  : grammar_stack G (fst state') (snd state' ++ stack).
Proof.
  destruct STEPS as [state'' FIRST REST].
  obtain GRAMMAR' with GRAMMAR FIRST by local_reduction_grammar.
  revert GRAMMAR'. induction REST as [ | state' state''' REST IH STEP]; intros GRAMMAR'.
  - exact GRAMMAR'.
  - eapply local_reduction_grammar; [now eapply IH | exact STEP].
Qed.

End LOCAL_GRAMMAR.

Section HEAD_TREE_WRAP.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : Parser N T) (BUILD : build G = inr P).
#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

Lemma forest_reductions_yield (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
  (STEPS : positive_steps forest_reduction taus taus')
  : yield taus' = yield taus.
Proof.
  destruct STEPS as [taus'' FIRST REST].
  obtain YIELD with FIRST by forest_reduction_yield.
  revert YIELD. induction REST as [ | taus' taus''' REST IH STEP]; intros YIELD.
  - exact YIELD.
  - obtain YIELD' with YIELD by IH. obtain YIELD'' with STEP by forest_reduction_yield. congruence.
Qed.

Theorem head_pop_tree (q : nat) (t : T_aug T) (A : N_aug N) (A' : N_aug N) (tau : raw_parse_tree N T) (stack : Stack)
  (SUMMARY : head_summary P t (goto_at P q A) (HeadPop 0 A'))
  (STACK : grammar_stack G (goto_at P q A) ((q, tau) :: stack))
  : exists tau', grammar_stack G (goto_at P q A') ((q, tau') :: stack) /\ tree_valid G tau' /\ tree_root tau' = inl A' /\ yield tau' = yield tau /\ positive_steps tree_child tau' tau.
Proof.
  pose proof (summaries_progress P t) as [HEAD _].
  pose proof (HEAD _ _ SUMMARY [q]) as PROGRESS.
  pose proof (PROGRESS [goto_at P q A'; q] eq_refl) as STEPS.
  change (positive_steps (reduction_step P t) (goto_at P q A :: map fst [(q, tau)]) [goto_at P q A'; q]) in STEPS.
  obtain (q' & stack' & EQ & STEPS') with STEPS by positive_reductions_local.
  destruct stack' as [ | [q'' tau'] stack']; [discriminate EQ | ].
  destruct stack' as [ | [q''' tau''] stack']; [ | discriminate EQ].
  simpl in EQ. injection EQ as <- <-.
  assert (STACK' : grammar_stack G (goto_at P q A') ((q, tau') :: stack)).
  { change (grammar_stack G (fst (goto_at P q A', [(q, tau')])) (snd (goto_at P q A', [(q, tau')]) ++ stack)).
    eapply local_reductions_grammar with (state := (goto_at P q A, [(q, tau)])); [exact BUILD | exact STACK | exact STEPS'].
  }
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  obtain STATE with GOOD STACK' by grammar_stack_state.
  obtain [_ FRESH _ _ _ _ _] with GOOD by LR0.construct_isGood.
  assert (NONZERO : goto_at P q A' ≠ 0).
  { intros ZERO. rewrite ZERO in STATE. contradiction. }
  obtain ROOT with BUILD STACK' NONZERO by grammar_stack_goto_root.
  assert (TREE : tree_valid G tau').
  { inv STACK'. exact TREE. }
  assert (FOREST : positive_steps forest_reduction [tau] [tau']).
  { change (positive_steps forest_reduction (stack_forest (snd (goto_at P q A, [(q, tau)]))) (stack_forest (snd (goto_at P q A', [(q, tau')])))).
    eapply positive_steps_map with (f := fun state : nat * Stack => stack_forest (snd state)); [ | exact STEPS']. intros state state' STEP.
    eapply local_reduction_forest. exact STEP.
  }
  obtain INSIDE with FOREST by forest_reductions_growth.
  obtain YIELD with FOREST by forest_reductions_yield.
  change (yield tau' ++ [] = yield tau ++ []) in YIELD.
  rewrite !L.app_nil_r in YIELD.
  exists tau'. now splits.
Qed.

End HEAD_TREE_WRAP.

#[local] Open Scope nat_scope.

Section CERTIFICATE_COMPLETENESS.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable t : T_aug T.

Definition request_summary (request : summary_request) (result : head_result N) : Prop :=
  match request with
  | CheckHead q => head_summary P t q result
  | CheckChain q q' => chain_summary P t q q' result
  end.

Inductive request_edge : summary_request -> summary_request -> Prop :=
  | request_edge_push (q : nat) (A : N_aug N)
    (ACTION : action_at P q t = Some (Reduce A []))
    : request_edge (CheckHead q) (CheckChain q (goto_at P q A))
  | request_edge_head (q : nat) (q' : nat)
    : request_edge (CheckChain q q') (CheckHead q')
  | request_edge_next (q : nat) (q' : nat) (A : N_aug N)
    (HEAD : head_summary P t q' (HeadPop 0 A))
    : request_edge (CheckChain q q') (CheckChain q (goto_at P q A)).

Lemma summaries_have_sn_dependencies
  : (forall q, forall result, head_summary P t q result -> SN.sn request_edge (CheckHead q)) /\ (forall q, forall q', forall result, chain_summary P t q q' result -> SN.sn request_edge (CheckChain q q')).
Proof.
  pose proof (summary_deterministic P t) as [HEAD_DETERMINISTIC CHAIN_DETERMINISTIC].
  apply summary_ind.
  - intros q STOP. econs. intros request EDGE. inv EDGE.
    exfalso. eapply STOP. exact ACTION.
  - intros q A X omega ACTION. econs. intros request EDGE. inv EDGE.
    rewrite ACTION in ACTION0. discriminate.
  - intros q A result ACTION CHAIN IH. econs. intros request EDGE. inv EDGE.
    rewrite ACTION in ACTION0. inv ACTION0. exact IH.
  - intros q q' HEAD IH. econs. intros request EDGE. inv EDGE.
    + exact IH.
    + obtain EQ with HEAD HEAD0 by HEAD_DETERMINISTIC. discriminate.
  - intros q q' n A HEAD IH. econs. intros request EDGE. inv EDGE.
    + exact IH.
    + obtain EQ with HEAD HEAD0 by HEAD_DETERMINISTIC. discriminate.
  - intros q q' A result HEAD IH CHAIN IH'. econs. intros request EDGE. inv EDGE.
    + exact IH.
    + obtain EQ with HEAD HEAD0 by HEAD_DETERMINISTIC. inv EQ. exact IH'.
Qed.

Lemma request_summary_sn (request : summary_request) (result : head_result N)
  (SUMMARY : request_summary request result)
  : SN.sn request_edge request.
Proof.
  pose proof summaries_have_sn_dependencies as [HEAD CHAIN].
  destruct request; simpl in SUMMARY.
  - eapply HEAD. exact SUMMARY.
  - eapply CHAIN. exact SUMMARY.
Qed.

Lemma request_summary_lookup (cache : summary_cache N) (request : summary_request) (result : head_result N)
  (VALID : summary_cache_valid P t cache)
  (LOOKUP : summary_request_lookup cache request = Some result)
  : request_summary request result.
Proof.
  destruct VALID as [HEADS CHAINS]. destruct request; simpl in LOOKUP |- *.
  - eapply HEADS. exact LOOKUP.
  - eapply CHAINS. exact LOOKUP.
Qed.

Lemma summary_dependency_edge (cache : summary_cache N) (request : summary_request) (request' : summary_request)
  (VALID : summary_cache_valid P t cache)
  (DEPENDENCY : summary_dependency P t cache request = inl request')
  : request_edge request request'.
Proof.
  destruct VALID as [HEADS CHAINS]. destruct request as [q | q q']; unfold summary_dependency, B.dollar in DEPENDENCY; cbn beta iota zeta in DEPENDENCY.
  - destruct (action_at P q t) as [[q' | A [ | X omega]] | ] eqn: ACTION; try discriminate.
    cbn [summary_request_lookup] in DEPENDENCY.
    destruct (lookup_chain cache q (goto_at P q A)); cbn [maybe B.maybe] in DEPENDENCY; [discriminate | ].
    inv DEPENDENCY. now eapply request_edge_push.
  - destruct (lookup_head cache q') as [[ | [ | n] A] | ] eqn: HEAD; try discriminate.
    + cbn [summary_request_lookup] in DEPENDENCY.
      destruct (lookup_chain cache q (goto_at P q A)); cbn [maybe B.maybe] in DEPENDENCY; [discriminate | ].
      inv DEPENDENCY. eapply request_edge_next. eapply HEADS. exact HEAD.
    + inv DEPENDENCY. eapply request_edge_head.
Qed.

Lemma summary_dependency_done (cache : summary_cache N) (request : summary_request) (result : head_result N)
  (DEPENDENCY : summary_dependency P t cache request = inr result)
  : check_summary P t cache request = Some (summary_request_store cache request result).
Proof.
  destruct request as [q | q q']; unfold summary_dependency, B.dollar in DEPENDENCY; cbn beta iota zeta in DEPENDENCY.
  - unfold check_summary, infer_head. destruct (action_at P q t) as [[q' | A [ | X omega]] | ]; cbn [summary_request_lookup] in DEPENDENCY.
    + inv DEPENDENCY. reflexivity.
    + destruct (lookup_chain cache q (goto_at P q A)); cbn [maybe B.maybe] in DEPENDENCY |- *; [ | discriminate].
      inv DEPENDENCY. reflexivity.
    + inv DEPENDENCY. reflexivity.
    + inv DEPENDENCY. reflexivity.
  - unfold check_summary, infer_chain. destruct (lookup_head cache q') as [[ | [ | n] A] | ]; cbn [summary_request_lookup] in DEPENDENCY.
    + inv DEPENDENCY. reflexivity.
    + destruct (lookup_chain cache q (goto_at P q A)); cbn [maybe B.maybe] in DEPENDENCY |- *; [ | discriminate].
      inv DEPENDENCY. reflexivity.
    + inv DEPENDENCY. reflexivity.
    + discriminate.
Qed.

Lemma request_rtc_front (request : summary_request) (request' : summary_request)
  (PATH : rtc request_edge request request')
  : request = request' \/ exists request'', request_edge request request'' /\ rtc request_edge request'' request'.
Proof.
  induction PATH as [ | request' request'' PATH IH EDGE].
  - now left.
  - destruct IH as [EQ | (request''' & FIRST & REST)].
    + subst request'. right. exists request''. split; [exact EDGE | econs].
    + right. exists request'''. split; [exact FIRST | ]. econs 2; [exact REST | exact EDGE].
Qed.

Lemma request_sn_no_cycle (request : summary_request)
  (NORMAL : SN.sn request_edge request)
  : forall request', request_edge request request' -> rtc request_edge request' request -> False.
Proof.
  induction NORMAL as [request NEXT IH]. intros request' EDGE PATH.
  obtain [EQ | (request'' & FIRST & REST)] with PATH by request_rtc_front.
  - subst request'. eapply IH; [exact EDGE | exact EDGE | econs].
  - eapply IH; [exact EDGE | exact FIRST | ]. econs 2; [exact REST | exact EDGE].
Qed.

Definition request_eq_dec : hasEqDec summary_request.
Proof.
  pose proof nat_hasEqDec as NAT. red in NAT |- *. decide equality.
Defined.

Corollary summary_request_key_injective (request : summary_request) (request' : summary_request)
  (EQ : summary_request_key request = summary_request_key request')
  : request = request'.
Proof.
  rewrite <- summary_request_of_key_key with (request := request).
  rewrite EQ. eapply summary_request_of_key_key.
Qed.

Corollary request_lookup_store (cache : summary_cache N) (request : summary_request) (result : head_result N)
  : summary_request_lookup (summary_request_store cache request result) request = Some result.
Proof.
  destruct request; simpl.
  - eapply lookup_head_insert_eq.
  - eapply lookup_chain_insert_eq.
Qed.

Lemma request_lookup_store_other (cache : summary_cache N) (request : summary_request) (result : head_result N) (request' : summary_request)
  (DIFFERENT : request' ≠ request)
  : summary_request_lookup (summary_request_store cache request result) request' = summary_request_lookup cache request'.
Proof.
  destruct request as [q | q q'], request' as [q'' | q'' q''']; cbn [summary_request_lookup summary_request_store]; try reflexivity.
  - eapply lookup_head_insert_ne. intros EQ. subst q''. contradiction.
  - eapply lookup_chain_insert_ne. intros EQ. inv EQ. contradiction.
Qed.

Lemma request_lookup_store_missing (cache : summary_cache N) (request : summary_request) (result : head_result N) (request' : summary_request)
  (MISSING : summary_request_lookup (summary_request_store cache request result) request' = None)
  : summary_request_lookup cache request' = None /\ request' ≠ request.
Proof.
  destruct (request_eq_dec request' request) as [-> | DIFFERENT].
  - rewrite request_lookup_store in MISSING. discriminate.
  - rewrite request_lookup_store_other in MISSING by exact DIFFERENT. now split.
Qed.

Lemma check_summaries_app (requests : list summary_request) (requests' : list summary_request) (cache : summary_cache N)
  : check_summaries P t (requests ++ requests') cache = maybe None (check_summaries P t requests') (check_summaries P t requests cache).
Proof.
  revert cache. induction requests as [ | request requests IH]; intros cache; simpl.
  - reflexivity.
  - destruct (check_summary P t cache request); simpl; [eapply IH | reflexivity].
Qed.

Definition certificate_states : list nat :=
  0 :: L.seq 0 (length P.(action_rows)) ++ L.seq 0 (length P.(goto_rows)) ++ L.concat (L.map (L.map snd) P.(goto_rows)).

Lemma generation_goto_requests_spec (request : summary_request)
  : L.In request (generation_goto_requests P) <-> exists q, exists row, exists A, exists q', L.nth_error P.(goto_rows) q = Some row /\ L.In (A, q') row /\ request = CheckChain q q'.
Proof.
  unfold generation_goto_requests, B.dollar. rewrite L.in_concat. split.
  - intros (requests & ROW & MEMBER). rewrite mapi_from_spec in ROW.
    destruct ROW as (q & row & INDEX & EQ). simpl in EQ. subst requests.
    rewrite L.in_map_iff in MEMBER. destruct MEMBER as ([A q'] & EQ & MEMBER). simpl in EQ.
    exists q, row, A, q'. splits; [exact INDEX | exact MEMBER | now symmetry].
  - intros (q & row & A & q' & INDEX & MEMBER & ->).
    exists (L.map (fun cell => CheckChain q (snd cell)) row). split.
    + rewrite mapi_from_spec. exists q, row. split; [exact INDEX | reflexivity].
    + eapply L.in_map with (f := fun cell => CheckChain q (snd cell)) in MEMBER. exact MEMBER.
Qed.

Lemma certificate_goto_states (request : summary_request)
  (MEMBER : L.In request (generation_goto_requests P))
  : match request with CheckHead q => False | CheckChain q q' => L.In q certificate_states /\ L.In q' certificate_states end.
Proof.
  rewrite generation_goto_requests_spec in MEMBER. destruct MEMBER as (q & row & A & q' & INDEX & MEMBER & ->). split.
  - unfold certificate_states. right. rewrite L.in_app_iff. right. rewrite L.in_app_iff. left.
    rewrite L.in_seq. split; [lia | ]. setoid_rewrite <- L.nth_error_Some. rewrite INDEX. discriminate.
  - unfold certificate_states. right. rewrite L.in_app_iff. right. rewrite L.in_app_iff. right.
    rewrite L.in_concat. exists (L.map snd row). split.
    + eapply L.in_map. eapply L.nth_error_In. exact INDEX.
    + eapply L.in_map with (f := snd) in MEMBER. exact MEMBER.
Qed.

Corollary generation_allowed_spec (request : summary_request)
  : FS.mem (summary_request_key request) (generation_allowed P (generation_goto_requests P)) = true <-> L.In (summary_request_key request) (L.map (fun q => summary_request_key (CheckHead q)) (FSet.data (FS.fromList certificate_states)) ++ L.map (fun q => summary_request_key (CheckChain q 0)) (FSet.data (FS.fromList certificate_states)) ++ L.map summary_request_key (generation_goto_requests P)).
Proof.
  unfold generation_allowed, certificate_states, B.dollar. rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff. reflexivity.
Qed.

Lemma generation_allowed_head (q : nat)
  (STATE : L.In q certificate_states)
  : FS.mem (summary_request_key (CheckHead q)) (generation_allowed P (generation_goto_requests P)) = true.
Proof.
  rewrite generation_allowed_spec, L.in_app_iff. left. eapply L.in_map with (f := fun q => summary_request_key (CheckHead q)).
  now rewrite FS.in_fromList_eq_iff.
Qed.

Lemma generation_allowed_zero (q : nat)
  (STATE : L.In q certificate_states)
  : FS.mem (summary_request_key (CheckChain q 0)) (generation_allowed P (generation_goto_requests P)) = true.
Proof.
  rewrite generation_allowed_spec, L.in_app_iff. right. rewrite L.in_app_iff. left.
  eapply L.in_map with (f := fun q => summary_request_key (CheckChain q 0)). now rewrite FS.in_fromList_eq_iff.
Qed.

Corollary generation_allowed_goto (request : summary_request)
  (MEMBER : L.In request (generation_goto_requests P))
  : FS.mem (summary_request_key request) (generation_allowed P (generation_goto_requests P)) = true.
Proof.
  rewrite generation_allowed_spec, L.in_app_iff. right. rewrite L.in_app_iff. right. now eapply L.in_map.
Qed.

Lemma generation_allowed_states (request : summary_request)
  (ALLOWED : FS.mem (summary_request_key request) (generation_allowed P (generation_goto_requests P)) = true)
  : match request with CheckHead q => L.In q certificate_states | CheckChain q q' => L.In q certificate_states /\ L.In q' certificate_states end.
Proof.
  rewrite generation_allowed_spec, !L.in_app_iff in ALLOWED.
  destruct ALLOWED as [MEMBER | [MEMBER | MEMBER]].
  - rewrite L.in_map_iff in MEMBER. destruct MEMBER as (q & EQ & STATE).
    rewrite FS.in_fromList_eq_iff in STATE.
    obtain SAME with EQ by summary_request_key_injective. subst request. exact STATE.
  - rewrite L.in_map_iff in MEMBER. destruct MEMBER as (q & EQ & STATE).
    rewrite FS.in_fromList_eq_iff in STATE.
    obtain SAME with EQ by summary_request_key_injective. subst request.
    split; [exact STATE | now left].
  - rewrite L.in_map_iff in MEMBER. destruct MEMBER as (request' & EQ & MEMBER).
    obtain SAME with EQ by summary_request_key_injective. subst request'.
    obtain STATES with MEMBER by certificate_goto_states. destruct request; [contradiction | exact STATES].
Qed.

Lemma generation_goto_allowed (q : nat) (A : N_aug N)
  (STATE : L.In q certificate_states)
  : FS.mem (summary_request_key (CheckChain q (goto_at P q A))) (generation_allowed P (generation_goto_requests P)) = true.
Proof.
  unfold goto_at, lookup_goto. destruct (L.nth_error P.(goto_rows) q) as [row | ] eqn: INDEX; cbn [maybe B.maybe].
  - destruct (L.find (fun cell => Prelude.eqb (fst cell) A) row) as [[A' q'] | ] eqn: FOUND; cbn [maybe B.maybe snd].
    + eapply generation_allowed_goto. rewrite generation_goto_requests_spec.
      obtain [MEMBER _] with FOUND by L.find_some. exists q, row, A', q'. now splits.
    + now eapply generation_allowed_zero.
  - now eapply generation_allowed_zero.
Qed.

Lemma generation_allowed_edge (request : summary_request) (request' : summary_request)
  (ALLOWED : FS.mem (summary_request_key request) (generation_allowed P (generation_goto_requests P)) = true)
  (EDGE : request_edge request request')
  : FS.mem (summary_request_key request') (generation_allowed P (generation_goto_requests P)) = true.
Proof.
  obtain STATES with ALLOWED by generation_allowed_states. destruct EDGE; simpl in STATES.
  - now eapply generation_goto_allowed.
  - eapply generation_allowed_head. exact (proj2 STATES).
  - eapply generation_goto_allowed. exact (proj1 STATES).
Qed.

Lemma generation_roots_member (request : summary_request)
  (MEMBER : L.In request (generation_roots (generation_goto_requests P)))
  : request = CheckHead 0 \/ L.In request (generation_goto_requests P).
Proof.
  unfold generation_roots, B.dollar in MEMBER. destruct MEMBER as [EQ | MEMBER]; [now left | ].
  rewrite L.in_map_iff in MEMBER. destruct MEMBER as (key & EQ & MEMBER).
  rewrite FS.in_fromList_eq_iff, L.in_mapMaybe_iff in MEMBER. destruct MEMBER as (request' & MEMBER & KEY).
  destruct request' as [q | q [ | q']]; try discriminate.
  - injection KEY as <-. change (summary_request_of_key (summary_request_key (CheckHead q)) = request) in EQ.
    rewrite summary_request_of_key_key in EQ. subst request. now right.
  - injection KEY as <-. change (summary_request_of_key (summary_request_key (CheckChain q (S q'))) = request) in EQ.
    rewrite summary_request_of_key_key in EQ. subst request. now right.
Qed.

Lemma generation_roots_allowed (request : summary_request)
  (MEMBER : L.In request (generation_roots (generation_goto_requests P)))
  : FS.mem (summary_request_key request) (generation_allowed P (generation_goto_requests P)) = true.
Proof.
  obtain [-> | MEMBER'] with MEMBER by generation_roots_member.
  - eapply generation_allowed_head. now left.
  - now eapply generation_allowed_goto.
Qed.

Lemma generation_roots_goto (q : nat) (q' : nat)
  (MEMBER : L.In (CheckChain q q') (generation_goto_requests P))
  (NONZERO : q' ≠ 0)
  : L.In (CheckChain q q') (generation_roots (generation_goto_requests P)).
Proof.
  unfold generation_roots, B.dollar. right. rewrite L.in_map_iff.
  exists (summary_request_key (CheckChain q q')). split; [eapply summary_request_of_key_key | ].
  rewrite FS.in_fromList_eq_iff, L.in_mapMaybe_iff.
  exists (CheckChain q q'). split; [exact MEMBER | ]. destruct q'; [contradiction | reflexivity].
Qed.

Variable roots : list summary_request.

Variant generation_logged (state : generation_state N) : Prop :=
  | generation_logged_intro
    (LOG : check_summaries P t (L.rev state.(generation_log)) empty_summary_cache = Some state.(generation_cache))
    (PENDING : forall request, L.In request roots -> summary_request_lookup state.(generation_cache) request = None -> L.In request state.(generation_tasks))
    : generation_logged state.

Lemma generation_initial_logged
  : generation_logged (generation_initial (N := N) roots).
Proof.
  econs; simpl.
  - reflexivity.
  - intros request MEMBER MISSING. exact MEMBER.
Qed.

Lemma generation_logged_step (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (state : generation_state N) (state' : generation_state N)
  (LOGGED : generation_logged state)
  (NEXT : generation_step P t allowed state = inl state')
  : generation_logged state'.
Proof.
  destruct state as [cache seen tasks log]. destruct LOGGED as [LOG PENDING].
  cbn [generation_cache generation_seen generation_tasks generation_log] in LOG, PENDING.
  destruct tasks as [ | request tasks]; [discriminate | ].
  unfold generation_step in NEXT. cbn [generation_cache generation_seen generation_tasks generation_log] in NEXT.
  destruct (summary_request_lookup cache request) as [result | ] eqn: LOOKUP.
  - inv NEXT. econs; simpl; [exact LOG | ].
    intros request' MEMBER MISSING. obtain [EQ | MEMBER'] with MEMBER MISSING by PENDING; [congruence | exact MEMBER'].
  - destruct (FS.mem (summary_request_key request) seen) eqn: SEEN.
    + destruct (summary_dependency P t cache request) as [request' | result] eqn: DEPENDENCY.
      * destruct (FS.mem (summary_request_key request') allowed && negb (FS.mem (summary_request_key request') seen)); [ | discriminate].
        inv NEXT. econs; simpl; [exact LOG | ]. intros request'' MEMBER MISSING.
        right. eapply PENDING; [exact MEMBER | exact MISSING].
      * inv NEXT. econs; cbn [generation_cache generation_tasks generation_log].
        { simpl. rewrite check_summaries_app, LOG. simpl.
          rewrite summary_dependency_done with (result := result) by exact DEPENDENCY. reflexivity.
        }
        { intros request' MEMBER MISSING.
          obtain [MISSING' DIFFERENT] with MISSING by request_lookup_store_missing.
          obtain [EQ | MEMBER'] with MEMBER MISSING' by PENDING; [congruence | exact MEMBER'].
        }
    + destruct (FS.mem (summary_request_key request) allowed); [ | discriminate].
      inv NEXT. econs; [exact LOG | exact PENDING].
Qed.

Lemma generation_step_finished (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (state : generation_state N) (requests : list summary_request)
  (STOP : generation_step P t allowed state = inr (Some requests))
  : state.(generation_tasks) = [] /\ requests = L.rev state.(generation_log).
Proof.
  destruct state as [cache seen tasks log]. destruct tasks as [ | request tasks].
  - simpl in STOP. inv STOP. split; [reflexivity | ]. symmetry. eapply L.rev_alt.
  - unfold generation_step in STOP. cbn [generation_cache generation_seen generation_tasks generation_log] in STOP.
    destruct (summary_request_lookup cache request); [discriminate | ].
    destruct (FS.mem (summary_request_key request) seen).
    + destruct (summary_dependency P t cache request); [ | discriminate].
      destruct (FS.mem (summary_request_key s) allowed && negb (FS.mem (summary_request_key s) seen)); discriminate.
    + destruct (FS.mem (summary_request_key request) allowed); discriminate.
Qed.

Lemma generation_evaluates_logged (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (state : generation_state N) (requests : list summary_request)
  (EVALUATES : SN.evaluates (generation_step P t allowed) state (Some requests))
  (LOGGED : generation_logged state)
  : exists cache, check_summaries P t requests empty_summary_cache = Some cache /\ forall request, L.In request roots -> exists result, summary_request_lookup cache request = Some result.
Proof.
  remember (Some requests) as result eqn: RESULT. revert requests LOGGED RESULT.
  induction EVALUATES as [state result STOP | state state' result NEXT REST IH]; intros requests LOGGED RESULT.
  - subst result. obtain [EMPTY EQ] with STOP by generation_step_finished.
    destruct LOGGED as [LOG PENDING]. subst requests. exists state.(generation_cache). split; [exact LOG | ].
    intros request MEMBER. destruct (summary_request_lookup state.(generation_cache) request) as [result | ] eqn: LOOKUP; [now exists result | ].
    obtain IN with MEMBER LOOKUP by PENDING. now rewrite EMPTY in IN.
  - eapply IH; [ | exact RESULT]. eapply generation_logged_step; [exact LOGGED | exact NEXT].
Qed.

Lemma summary_dependency_missing (cache : summary_cache N) (request : summary_request) (request' : summary_request)
  (DEPENDENCY : summary_dependency P t cache request = inl request')
  : summary_request_lookup cache request' = None.
Proof.
  destruct request as [q | q q']; unfold summary_dependency, B.dollar in DEPENDENCY; cbn beta iota zeta in DEPENDENCY.
  - destruct (action_at P q t) as [[q' | A [ | X omega]] | ]; try discriminate.
    cbn [summary_request_lookup] in DEPENDENCY.
    destruct (lookup_chain cache q (goto_at P q A)) eqn: LOOKUP; cbn [maybe B.maybe] in DEPENDENCY; [discriminate | ].
    inv DEPENDENCY. exact LOOKUP.
  - destruct (lookup_head cache q') as [[ | [ | n] A] | ] eqn: HEAD; try discriminate.
    + cbn [summary_request_lookup] in DEPENDENCY.
      destruct (lookup_chain cache q (goto_at P q A)) eqn: LOOKUP; cbn [maybe B.maybe] in DEPENDENCY; [discriminate | ].
      inv DEPENDENCY. exact LOOKUP.
    + inv DEPENDENCY. exact HEAD.
Qed.

Lemma request_seen_add (seen : fset (BinNums.N + BinNums.N * BinNums.N)) (request : summary_request) (request' : summary_request)
  : FS.mem (summary_request_key request') (FS.add (summary_request_key request) seen) = true <-> request = request' \/ FS.mem (summary_request_key request') seen = true.
Proof.
  rewrite !FS.mem_eq_spec, FS.in_add_eq_iff. split.
  - intros [EQ | MEMBER].
    + left. now eapply summary_request_key_injective.
    + now right.
  - intros [-> | MEMBER]; [now left | now right].
Qed.

Inductive active_requests : list summary_request -> Prop :=
  | active_requests_nil
    : active_requests []
  | active_requests_cons (request : summary_request) (requests : list summary_request)
    (REST : active_requests requests)
    (PARENTS : forall request', L.In request' requests -> rtc request_edge request' request)
    : active_requests (request :: requests).

Variant generation_safe (state : generation_state N) : Prop :=
  | generation_safe_intro (active : list summary_request) (pending : list summary_request)
    (CACHE : summary_cache_valid P t state.(generation_cache))
    (TASKS : state.(generation_tasks) = active ++ pending)
    (ACTIVE : forall request, L.In request active -> FS.mem (summary_request_key request) state.(generation_seen) = true /\ summary_request_lookup state.(generation_cache) request = None /\ SN.sn request_edge request)
    (PENDING : forall request, L.In request pending -> SN.sn request_edge request)
    (PATHS : active_requests active)
    (DISTINCT : L.NoDup active)
    (SEEN : forall request, FS.mem (summary_request_key request) state.(generation_seen) = true -> summary_request_lookup state.(generation_cache) request = None -> L.In request active)
    (ALLOWED : forall request, L.In request state.(generation_tasks) -> FS.mem (summary_request_key request) (generation_allowed P (generation_goto_requests P)) = true)
    : generation_safe state.

Lemma generation_initial_safe
  (NORMAL : forall request, L.In request roots -> SN.sn request_edge request)
  (ALLOWED : forall request, L.In request roots -> FS.mem (summary_request_key request) (generation_allowed P (generation_goto_requests P)) = true)
  : generation_safe (generation_initial (N := N) roots).
Proof.
  eapply generation_safe_intro with (active := []) (pending := roots); simpl.
  - eapply empty_summary_cache_valid.
  - reflexivity.
  - intros request IN. contradiction.
  - exact NORMAL.
  - econs.
  - econs.
  - intros request SEEN MISSING. discriminate.
  - exact ALLOWED.
Qed.

Lemma generation_safe_progress (state : generation_state N)
  (SAFE : generation_safe state)
  : match generation_step P t (generation_allowed P (generation_goto_requests P)) state with inl state' => generation_safe state' | inr (Some requests) => True | inr None => False end.
Proof.
  destruct state as [cache seen tasks log]. destruct SAFE as [active pending CACHE TASKS ACTIVE PENDING PATHS DISTINCT SEEN ALLOWED].
  cbn [generation_cache generation_seen generation_tasks generation_log] in *.
  destruct tasks as [ | request tasks]; [exact I | ].
  unfold generation_step. cbn [generation_cache generation_seen generation_tasks generation_log].
  destruct active as [ | request' active].
  - simpl in TASKS. subst pending. destruct (summary_request_lookup cache request) as [result | ] eqn: LOOKUP.
    + eapply generation_safe_intro with (active := []) (pending := tasks); cbn [generation_cache generation_seen generation_tasks].
      * exact CACHE.
      * reflexivity.
      * exact ACTIVE.
      * intros request' MEMBER. eapply PENDING. now right.
      * exact PATHS.
      * exact DISTINCT.
      * exact SEEN.
      * intros request' MEMBER. eapply ALLOWED. now right.
    + assert (FRESH : FS.mem (summary_request_key request) seen = false).
      { destruct (FS.mem (summary_request_key request) seen) eqn: MEMBER; [ | reflexivity].
        obtain IMPOSSIBLE with MEMBER LOOKUP by SEEN. contradiction.
      }
      assert (ALLOWED' : FS.mem (summary_request_key request) (generation_allowed P (generation_goto_requests P)) = true).
      { eapply ALLOWED. now left. }
      rewrite FRESH, ALLOWED'. eapply generation_safe_intro with (active := [request]) (pending := tasks); cbn [generation_cache generation_seen generation_tasks].
      * exact CACHE.
      * reflexivity.
      * intros request' [<- | MEMBER]; [ | contradiction]. splits.
        { rewrite request_seen_add. now left. }
        { exact LOOKUP. }
        { eapply PENDING. now left. }
      * intros request' MEMBER. eapply PENDING. now right.
      * econs; [econs | ]. intros request' MEMBER. contradiction.
      * econs.
        { simpl. tauto. }
        { econs. }
      * intros request' MEMBER MISSING. rewrite request_seen_add in MEMBER.
        destruct MEMBER as [-> | MEMBER]; [now left | ]. obtain IMPOSSIBLE with MEMBER MISSING by SEEN. contradiction.
      * exact ALLOWED.
  - simpl in TASKS. injection TASKS as <- TASKS. subst tasks.
    assert (MEMBER : L.In request (request :: active)) by now left.
    obtain (PRESENT & MISSING & NORMAL) with MEMBER by ACTIVE. rewrite MISSING, PRESENT.
    inv PATHS. inv DISTINCT.
    destruct (summary_dependency P t cache request) as [request' | result] eqn: DEPENDENCY.
    + obtain EDGE with CACHE DEPENDENCY by summary_dependency_edge.
      obtain MISSING' with DEPENDENCY by summary_dependency_missing.
      assert (ALLOWED' : FS.mem (summary_request_key request') (generation_allowed P (generation_goto_requests P)) = true).
      { eapply generation_allowed_edge; [ | exact EDGE]. eapply ALLOWED. now left. }
      assert (FRESH : FS.mem (summary_request_key request') seen = false).
      { destruct (FS.mem (summary_request_key request') seen) eqn: FOUND; [ | reflexivity].
        obtain [EQ | PARENT] with FOUND MISSING' by SEEN.
        - subst request'. exfalso. eapply request_sn_no_cycle; [exact NORMAL | exact EDGE | econs].
        - obtain PATH with PARENT by PARENTS. exfalso. eapply request_sn_no_cycle; [exact NORMAL | exact EDGE | exact PATH].
      }
      rewrite ALLOWED', FRESH. cbn [negb andb].
      eapply generation_safe_intro with (active := request' :: request :: active) (pending := pending); cbn [generation_cache generation_seen generation_tasks].
      * exact CACHE.
      * reflexivity.
      * intros request'' [<- | MEMBER']; splits.
        { rewrite request_seen_add. now left. }
        { exact MISSING'. }
        { eapply SN.sn_inv; [exact NORMAL | exact EDGE]. }
        { obtain [FOUND _] with MEMBER' by ACTIVE. rewrite request_seen_add. now right. }
        { obtain (_ & NONE & _) with MEMBER' by ACTIVE. exact NONE. }
        { obtain (_ & _ & NORMAL') with MEMBER' by ACTIVE. exact NORMAL'. }
      * exact PENDING.
      * econs.
        { econs; [exact REST | exact PARENTS]. }
        { intros request'' [<- | PARENT].
          - econs 2; [econs | exact EDGE].
          - obtain PATH with PARENT by PARENTS. econs 2; [exact PATH | exact EDGE].
        }
      * econs.
        { intros MEMBER'. obtain [FOUND _] with MEMBER' by ACTIVE. congruence. }
        { now econs. }
      * intros request'' FOUND NONE. rewrite request_seen_add in FOUND.
        destruct FOUND as [-> | FOUND]; [now left | ]. right. eapply SEEN; [exact FOUND | exact NONE].
      * intros request'' [<- | MEMBER']; [exact ALLOWED' | ]. now eapply ALLOWED.
    + obtain CHECK with DEPENDENCY by summary_dependency_done.
      eapply generation_safe_intro with (active := active) (pending := pending); cbn [generation_cache generation_seen generation_tasks].
      * eapply check_summary_sound; [exact CACHE | exact CHECK].
      * reflexivity.
      * intros request' MEMBER'.
        assert (MEMBER'' : L.In request' (request :: active)) by now right.
        obtain (FOUND & NONE & NORMAL') with MEMBER'' by ACTIVE. splits; [exact FOUND | | exact NORMAL'].
        rewrite request_lookup_store_other; [exact NONE | ]. intros ->. contradiction.
      * exact PENDING.
      * exact REST.
      * assumption.
      * intros request' FOUND NONE. obtain [NONE' DIFFERENT] with NONE by request_lookup_store_missing.
        obtain [EQ | MEMBER'] with FOUND NONE' by SEEN; [congruence | exact MEMBER'].
      * intros request' MEMBER'. eapply ALLOWED. now right.
Qed.

Lemma generation_evaluates_safe (state : generation_state N) (result : option (list summary_request))
  (EVALUATES : SN.evaluates (generation_step P t (generation_allowed P (generation_goto_requests P))) state result)
  (SAFE : generation_safe state)
  : B.isSome result = true.
Proof.
  induction EVALUATES as [state result STOP | state state' result NEXT REST IH].
  - obtain PROGRESS with SAFE by generation_safe_progress. rewrite STOP in PROGRESS. destruct result; [reflexivity | contradiction].
  - eapply IH. obtain PROGRESS with SAFE by generation_safe_progress. now rewrite NEXT in PROGRESS.
Qed.

End CERTIFICATE_COMPLETENESS.

Section CHECKABLE_PLANS.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable t : T_aug T.

Lemma check_termination_zero (requests : list summary_request)
  (CHECK : check_termination P t requests = true)
  : head_summary P t 0 HeadStop.
Proof.
  rewrite check_termination_unfold in CHECK. destruct (check_summaries P t requests empty_summary_cache) as [cache | ] eqn: SUMMARIES; [ | discriminate].
  cbn [maybe B.maybe] in CHECK. rewrite summary_cache_covers_unfold in CHECK.
  destruct (lookup_head cache 0) as [[ | n A] | ] eqn: ZERO; try discriminate.
  eapply checked_head_summary; [exact SUMMARIES | exact ZERO].
Qed.

Lemma completed_roots_check (requests : list summary_request) (cache : summary_cache N)
  (SUMMARIES : check_summaries P t requests empty_summary_cache = Some cache)
  (ROOTS : forall request, L.In request (generation_roots (generation_goto_requests P)) -> exists result, summary_request_lookup cache request = Some result)
  (ZERO : head_summary P t 0 HeadStop)
  : check_termination P t requests = true.
Proof.
  assert (ROOT : L.In (CheckHead 0) (generation_roots (generation_goto_requests P))) by now left.
  obtain (result & LOOKUP) with ROOT by ROOTS.
  change (lookup_head cache 0 = Some result) in LOOKUP.
  obtain HEAD with SUMMARIES LOOKUP by checked_head_summary.
  pose proof (summary_deterministic P t) as [HEAD_DETERMINISTIC CHAIN_DETERMINISTIC].
  obtain EQ with HEAD ZERO by HEAD_DETERMINISTIC. subst result.
  rewrite check_termination_unfold, SUMMARIES. cbn [maybe B.maybe]. rewrite summary_cache_covers_unfold, LOOKUP.
  rewrite L.forallb_forall. intros [q row] INDEX. cbn [fst snd].
  rewrite L.forallb_forall. intros [A q'] MEMBER. cbn [fst snd].
  destruct (Nat.eqb q' 0) eqn: IS_ZERO; [reflexivity | ].
  assert (ROOT' : L.In (CheckChain q q') (generation_roots (generation_goto_requests P))).
  { eapply generation_roots_goto.
    - rewrite generation_goto_requests_spec. exists q, row, A, q'. splits; [ | exact MEMBER | reflexivity].
      now rewrite <- in_combine_seq.
    - now rewrite <- Nat.eqb_neq.
  }
  obtain (result & FOUND) with ROOT' by ROOTS.
  change (lookup_chain cache q q' = Some result) in FOUND. rewrite FOUND. reflexivity.
Qed.

Lemma lookahead_request_sn (request : summary_request)
  (TERMINATES : lookahead_terminates P t)
  : SN.sn (request_edge P t) request.
Proof.
  destruct request as [q | q q'].
  - pose proof (terminating_head P t q TERMINATES) as (result & SUMMARY).
    eapply request_summary_sn with (result := result). exact SUMMARY.
  - pose proof (terminating_chain P t q q' TERMINATES) as (result & SUMMARY).
    eapply request_summary_sn with (result := result). exact SUMMARY.
Qed.

Lemma generate_lookahead_complete
  (TERMINATES : lookahead_terminates P t)
  : exists requests, generate_lookahead P (generation_allowed P (generation_goto_requests P)) (generation_roots (generation_goto_requests P)) t = Some (t, requests).
Proof.
  unfold generate_lookahead.
  set (state := generation_initial (N := N) (generation_roots (generation_goto_requests P))).
  set (NORMAL := SN.sn_intro_generator 20 (generation_step_hasSN P t (generation_allowed P (generation_goto_requests P))) state).
  pose proof (SN.run_sound (generation_step P t (generation_allowed P (generation_goto_requests P))) state NORMAL) as EVALUATES.
  assert (SAFE : generation_safe P t state).
  { eapply generation_initial_safe.
    - intros request MEMBER. now eapply lookahead_request_sn.
    - intros request MEMBER. now eapply generation_roots_allowed.
  }
  obtain TOTAL with EVALUATES SAFE by generation_evaluates_safe.
  destruct (SN.run (generation_step P t (generation_allowed P (generation_goto_requests P))) state NORMAL) as [requests | ]; [now exists requests | discriminate].
Qed.

Lemma generate_lookahead_checks (requests : list summary_request)
  (ZERO : head_summary P t 0 HeadStop)
  (GENERATED : generate_lookahead P (generation_allowed P (generation_goto_requests P)) (generation_roots (generation_goto_requests P)) t = Some (t, requests))
  : check_termination P t requests = true.
Proof.
  unfold generate_lookahead in GENERATED.
  set (state := generation_initial (N := N) (generation_roots (generation_goto_requests P))) in *.
  set (NORMAL := SN.sn_intro_generator 20 (generation_step_hasSN P t (generation_allowed P (generation_goto_requests P))) state) in *.
  pose proof (SN.run_sound (generation_step P t (generation_allowed P (generation_goto_requests P))) state NORMAL) as EVALUATES.
  destruct (SN.run (generation_step P t (generation_allowed P (generation_goto_requests P))) state NORMAL) as [requests' | ]; [ | discriminate].
  inv GENERATED.
  assert (LOGGED : generation_logged P t (generation_roots (generation_goto_requests P)) state) by eapply generation_initial_logged.
  obtain (cache & SUMMARIES & ROOTS) with EVALUATES LOGGED by generation_evaluates_logged.
  eapply completed_roots_check; [exact SUMMARIES | exact ROOTS | exact ZERO].
Qed.

End CHECKABLE_PLANS.

Section PLAN_GENERATION.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Lemma generation_lookaheads_cell (row : list (T_aug T * option (action N T))) (t : T_aug T) (entry : option (action N T))
  (ROW : L.In row P.(action_rows))
  (CELL : L.In (t, entry) row)
  : L.In t (generation_lookaheads P).
Proof.
  rewrite generation_lookaheads_member, L.in_concat.
  exists (L.map fst row). split; [now eapply L.in_map | ].
  eapply L.in_map with (f := fst) in CELL. exact CELL.
Qed.

Lemma check_parser_lookahead (plan : list (T_aug T * list summary_request)) (t : T_aug T)
  (CHECK : check_parser_termination P plan = true)
  (MEMBER : L.In t (generation_lookaheads P))
  : exists requests, check_termination P t requests = true.
Proof.
  rewrite generation_lookaheads_member, L.in_concat in MEMBER.
  destruct MEMBER as (z & ROW & TOKEN). rewrite L.in_map_iff in ROW.
  destruct ROW as (row & EQ & ROW). subst z. rewrite L.in_map_iff in TOKEN.
  destruct TOKEN as ([t' entry] & EQ & CELL). simpl in EQ. subst t'.
  rewrite check_parser_termination_unfold, andb_true_iff in CHECK. destruct CHECK as [VALID COVERS].
  rewrite L.forallb_forall in VALID, COVERS. obtain COVER with ROW by COVERS.
  rewrite L.forallb_forall in COVER. obtain FOUND with CELL by COVER.
  rewrite L.existsb_exists in FOUND. destruct FOUND as ([t' requests] & PLAN & SAME).
  cbn [fst] in SAME. rewrite eqb_eq in SAME. subst t'.
  exists requests. obtain CHECKED with PLAN by VALID. exact CHECKED.
Qed.

Lemma action_lookahead_member (q : nat) (t : T_aug T) (a : action N T)
  (ACTION : action_at P q t = Some a)
  : L.In t (generation_lookaheads P).
Proof.
  unfold action_at, lookup_action in ACTION.
  destruct (L.nth_error P.(action_rows) q) as [row | ] eqn: INDEX; [ | discriminate].
  cbn [maybe B.maybe] in ACTION.
  destruct (L.find (fun cell => Prelude.eqb (fst cell) t) row) as [[t' entry] | ] eqn: FOUND; [ | discriminate].
  obtain [CELL SAME] with FOUND by L.find_some. cbn [fst] in SAME. rewrite eqb_eq in SAME. subst t'.
  eapply generation_lookaheads_cell; [ | exact CELL]. eapply L.nth_error_In. exact INDEX.
Qed.

Lemma check_parser_termination_zero (plan : list (T_aug T * list summary_request))
  (CHECK : check_parser_termination P plan = true)
  : forall t, head_summary P t 0 HeadStop.
Proof.
  intros t. destruct (L.in_dec (T_aug_hasEqDec T_hasEqDec) t (generation_lookaheads P)) as [MEMBER | ABSENT].
  - obtain (requests & CHECKED) with CHECK MEMBER by check_parser_lookahead. eapply check_termination_zero. exact CHECKED.
  - econs. intros A omega ACTION. contradiction ABSENT. eapply action_lookahead_member. exact ACTION.
Qed.

Lemma generate_lookahead_key (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (roots : list summary_request) (t : T_aug T) (t' : T_aug T) (requests : list summary_request)
  (GENERATED : generate_lookahead P allowed roots t = Some (t', requests))
  : t' = t.
Proof.
  unfold generate_lookahead in GENERATED.
  destruct (SN.run (generation_step P t allowed) (generation_initial (N := N) roots) (SN.sn_intro_generator 20 (generation_step_hasSN P t allowed) (generation_initial (N := N) roots))); [ | discriminate].
  now inv GENERATED.
Qed.

Lemma generate_lookaheads_complete (z : list (T_aug T))
  (TERMINATES : forall t, L.In t z -> lookahead_terminates P t)
  : exists plan, traverse (generate_lookahead P (generation_allowed P (generation_goto_requests P)) (generation_roots (generation_goto_requests P))) z = Some plan.
Proof.
  induction z as [ | t z IH].
  - exists []. reflexivity.
  - assert (HEAD_TERMINATES : lookahead_terminates P t) by now eapply TERMINATES; left.
    obtain (requests & HEAD) with HEAD_TERMINATES by generate_lookahead_complete.
    assert (REST_TERMINATES : forall t', L.In t' z -> lookahead_terminates P t').
    { intros t' MEMBER. eapply TERMINATES. now right. }
    obtain (plan & REST) with REST_TERMINATES by IH.
    exists ((t, requests) :: plan). simpl. now rewrite HEAD, REST.
Qed.

Theorem generate_termination_plan_raw_complete
  (TERMINATES : termination_condition P)
  : exists plan, generate_termination_plan_raw P = Some plan.
Proof.
  rewrite generate_termination_plan_raw_unfold. unfold B.dollar. eapply generate_lookaheads_complete.
  intros t MEMBER. eapply TERMINATES.
Qed.

Lemma generate_lookaheads_sound (z : list (T_aug T)) (plan : list (T_aug T * list summary_request))
  (ZERO : forall t, head_summary P t 0 HeadStop)
  (GENERATED : traverse (generate_lookahead P (generation_allowed P (generation_goto_requests P)) (generation_roots (generation_goto_requests P))) z = Some plan)
  : L.map fst plan = z /\ L.forallb (fun entry => check_termination P (fst entry) (snd entry)) plan = true.
Proof.
  revert plan GENERATED. induction z as [ | t z IH]; intros plan GENERATED; simpl in GENERATED.
  - inv GENERATED. now split.
  - destruct (generate_lookahead P (generation_allowed P (generation_goto_requests P)) (generation_roots (generation_goto_requests P)) t) as [[t' requests] | ] eqn: HEAD; [ | discriminate].
    destruct (traverse (generate_lookahead P (generation_allowed P (generation_goto_requests P)) (generation_roots (generation_goto_requests P))) z) as [plan' | ] eqn: REST; [ | discriminate].
    inv GENERATED. obtain SAME with HEAD by generate_lookahead_key. subst t'.
    assert (CHECK : check_termination P t requests = true).
    { eapply generate_lookahead_checks; [eapply ZERO | exact HEAD]. }
    assert (REST' : Some plan' = Some plan') by reflexivity.
    obtain [KEYS VALID] with REST' by IH. simpl. rewrite KEYS, CHECK, VALID. now split.
Qed.

Theorem generate_termination_plan_raw_checks (plan : list (T_aug T * list summary_request))
  (ZERO : forall t, head_summary P t 0 HeadStop)
  (GENERATED : generate_termination_plan_raw P = Some plan)
  : check_parser_termination P plan = true.
Proof.
  rewrite generate_termination_plan_raw_unfold in GENERATED. unfold B.dollar in GENERATED.
  obtain [KEYS VALID] with ZERO GENERATED by generate_lookaheads_sound.
  rewrite check_parser_termination_unfold, VALID. cbn [andb].
  rewrite L.forallb_forall. intros row ROW. rewrite L.forallb_forall. intros [t entry] CELL.
  assert (MEMBER : L.In t (generation_lookaheads P)).
  { eapply generation_lookaheads_cell; [exact ROW | exact CELL]. }
  rewrite <- KEYS, L.in_map_iff in MEMBER. destruct MEMBER as ([t' requests] & SAME & MEMBER).
  cbn [fst] in SAME. subst t'. rewrite L.existsb_exists. exists (t, requests). split; [exact MEMBER | ].
  cbn [fst]. now rewrite eqb_eq.
Qed.

Theorem generate_termination_plan_complete (plan : list (T_aug T * list summary_request))
  (CHECK : check_parser_termination P plan = true)
  : exists plan', generate_termination_plan P = Some plan'.
Proof.
  obtain TERMINATES with CHECK by check_parser_termination_sound.
  obtain (plan' & GENERATED) with TERMINATES by generate_termination_plan_raw_complete.
  assert (ZERO : forall t, head_summary P t 0 HeadStop).
  { eapply check_parser_termination_zero. exact CHECK. }
  assert (CHECKED : check_parser_termination P plan' = true).
  { eapply generate_termination_plan_raw_checks; [exact ZERO | exact GENERATED]. }
  exists plan'. unfold generate_termination_plan. rewrite generate_termination_plan_checked_unfold, GENERATED.
  generalize (eq_refl (check_parser_termination P plan')). generalize (check_parser_termination P plan') at 2 3.
  intros checked EQ. destruct checked; [reflexivity | ]. congruence.
Qed.

Theorem termination_condition_has_plan
  (TERMINATES : termination_condition P)
  (ZERO : forall t, head_summary P t 0 HeadStop)
  : exists plan, check_parser_termination P plan = true.
Proof.
  obtain (plan & GENERATED) with TERMINATES by generate_termination_plan_raw_complete.
  exists plan. eapply generate_termination_plan_raw_checks; [exact ZERO | exact GENERATED].
Qed.

Theorem generate_termination_plan_complete_iff
  : (exists plan, generate_termination_plan P = Some plan) <-> exists plan, check_parser_termination P plan = true.
Proof.
  split.
  - intros (plan & GENERATED). exists plan. eapply generate_termination_plan_checks. exact GENERATED.
  - intros (plan & CHECK). eapply generate_termination_plan_complete. exact CHECK.
Qed.

End PLAN_GENERATION.

#[local] Open Scope type_scope.

Section SUMMARY_ORIGIN.
Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable t : T_aug T.

Variant summary_origin : head_result N -> Prop :=
  | summary_origin_stop
    : summary_origin HeadStop
  | summary_origin_pop (n : nat) (A : N_aug N) (q : nat) (X : N_aug N + T_aug T) (omega : list (N_aug N + T_aug T))
    (ACTION : action_at P q t = Some (Reduce A (X :: omega)))
    : summary_origin (HeadPop n A).

Lemma summaries_origin
  : (forall q, forall result, head_summary P t q result -> summary_origin result) /\ (forall q, forall q', forall result, chain_summary P t q q' result -> summary_origin result).
Proof.
  apply summary_ind.
  - intros q STOP. econs.
  - intros q A X omega ACTION. econs. exact ACTION.
  - intros q A result ACTION CHAIN IH. exact IH.
  - intros q q' HEAD IH. exact IH.
  - intros q q' n A HEAD IH. inv IH. econs. exact ACTION.
  - intros q q' A result HEAD IH CHAIN IH'. exact IH'.
Qed.

Lemma head_pop_origin (q : nat) (n : nat) (A : N_aug N)
  (SUMMARY : head_summary P t q (HeadPop n A))
  : exists q', exists X, exists omega, action_at P q' t = Some (Reduce A (X :: omega)).
Proof.
  assert (ORIGIN : summary_origin (HeadPop n A)).
  { pose proof summaries_origin as [HEAD CHAIN]. eapply HEAD. exact SUMMARY. }
  inv ORIGIN. rename q0 into q'. now exists q', X, omega.
Qed.

Definition unit_summary (q : nat) : N_aug N -> N_aug N -> Prop :=
  fun A => fun A' => head_summary P t (goto_at P q A) (HeadPop 0 A').

End SUMMARY_ORIGIN.

Section GENERATED_UNITS.
Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (P : Parser N T) (BUILD : build G = inr P) (UNIQUE : conflict_free G (LALR1.construct G)).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).
#[local] Opaque LR0.item_discovery.

Variant nonterminal_context (A : N_aug N) : Prop :=
  | nonterminal_context_intro (alpha : list Sigma) (z : list (T_aug T))
    (SOURCE : A ≠ start_symbol')
    (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
    : nonterminal_context A.

Lemma unit_target (q : nat) (t : T_aug T) (A : N_aug N) (A' : N_aug N)
  (STEP : unit_summary P t q A A')
  : L.In A' (nonterminal_symbols (G_aug G)) /\ nonterminal_context A'.
Proof.
  obtain (q' & X & omega & ACTION) with STEP by head_pop_origin.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  obtain [[STATE REDUCE] LOOKAHEAD] with BUILD ACTION by build_reduce.
  obtain SOURCE with REDUCE by LR0.construct_reduce_nonstart.
  obtain [_ _ _ _ _ _ RULES] with GOOD by LR0.construct_isGood.
  obtain (A'' & SAME & RULE) with STATE REDUCE by RULES. injection SAME as <-.
  obtain [_ RULES'] with GOOD by G_aug_isCFG. obtain [DECLARED _] with RULE by RULES'.
  obtain (alpha & z & ALPHA & TERMINALS & PATH & CONTEXT) with BUILD ACTION by build_reduce_sound.
  split; [exact DECLARED | ]. eapply nonterminal_context_intro with (alpha := alpha) (z := t :: z); [exact SOURCE | exact CONTEXT].
Qed.

Lemma unit_source_nonzero (q : nat) (t : T_aug T) (A : N_aug N) (A' : N_aug N)
  (STEP : unit_summary P t q A A')
  : goto_at P q A ≠ 0.
Proof.
  intros ZERO. unfold unit_summary in STEP. rewrite ZERO in STEP.
  pose proof (built_zero_action G P BUILD t) as NONE.
  assert (STOP : head_summary P t 0 HeadStop).
  { eapply head_summary_stop. intros A'' omega ACTION. rewrite NONE in ACTION. discriminate. }
  pose proof (summary_deterministic P t) as [HEAD CHAIN].
  obtain SAME with STEP STOP by HEAD. discriminate.
Qed.

Lemma unit_path_tree (q : nat) (t : T_aug T) (A : N_aug N) (A' : N_aug N)
  (PATH : rtc (unit_summary P t q) A A')
  : forall stack, forall tau, grammar_stack G (goto_at P q A) ((q, tau) :: stack) -> tree_valid G tau -> tree_root tau = inl A -> exists tau', grammar_stack G (goto_at P q A') ((q, tau') :: stack) /\ tree_valid G tau' /\ tree_root tau' = inl A' /\ yield tau' = yield tau /\ rtc tree_child tau' tau.
Proof.
  induction PATH as [ | A' A'' PATH IH STEP]; intros stack tau STACK TREE ROOT.
  - exists tau. splits; try assumption.
    + reflexivity.
    + econs 1.
  - obtain (tau' & STACK' & TREE' & ROOT' & YIELD & CHILDREN) with STACK TREE ROOT by IH.
    obtain (tau'' & STACK'' & TREE'' & ROOT'' & YIELD' & GROWTH) with BUILD STEP STACK' by head_pop_tree.
    exists tau''. splits; try assumption.
    + now rewrite YIELD', YIELD.
    + destruct GROWTH as [tau''' FIRST REST]. eapply rtc_cons; [exact FIRST | ].
      eapply rtc_trans; [exact REST | exact CHILDREN].
Qed.

Lemma unit_cycle_impossible (q : nat) (t : T_aug T) (A : N_aug N) (A' : N_aug N)
  (STEP : unit_summary P t q A A')
  (PATH : rtc (unit_summary P t q) A' A)
  : False.
Proof.
  obtain NONZERO with STEP by unit_source_nonzero.
  obtain (stack & tau & STACK & TREE & ROOT) with BUILD NONZERO by built_goto_stack.
  obtain (tau' & STACK' & TREE' & ROOT' & YIELD & GROWTH) with BUILD STEP STACK by head_pop_tree.
  obtain (tau'' & STACK'' & TREE'' & ROOT'' & YIELD' & CHILDREN) with PATH STACK' TREE' ROOT' by unit_path_tree.
  assert (CONTEXT : nonterminal_context A).
  { obtain [_ CONTEXT] with STEP by unit_target. revert CONTEXT.
    induction PATH as [ | A'' A''' PATH IH STEP']; intros CONTEXT.
    - exact CONTEXT.
    - obtain [_ CONTEXT'] with STEP' by unit_target. exact CONTEXT'.
  }
  destruct CONTEXT as [alpha z SOURCE CONTEXT].
  assert (SAME : tau'' = tau).
  { eapply built_accessible_tree_unambiguous; [exact BUILD | exact UNIQUE | exact SOURCE | exact CONTEXT | exact TREE'' | exact TREE | exact ROOT'' | exact ROOT | ].
    now rewrite YIELD', YIELD.
  }
  assert (LOOP : positive_steps tree_child tau tau).
  { rewrite <- SAME at 1. clear STACK' TREE' ROOT' YIELD YIELD'. revert GROWTH.
    induction CHILDREN as [ | tau'''' tau''''' CHILDREN IH CHILD]; intros GROWTH.
    - exact GROWTH.
    - eapply IH. eapply positive_steps_cons; [exact CHILD | exact GROWTH].
  }
  eapply SN.positive_steps_irrefl; [ | exact LOOP].
  pose proof (valid_tree_child_sn G) as [TREES FORESTS]. eapply TREES. exact TREE.
Qed.

Lemma unit_summary_hasSN (q : nat) (t : T_aug T)
  : SN.hasSN (unit_summary P t q).
Proof.
  eapply PnV.Data.Graph.RelationDigraph.finite_acyclic_hasSN with (domain := nonterminal_symbols (G_aug G)).
  - intros A A' STEP. obtain [DECLARED CONTEXT] with STEP by unit_target. exact DECLARED.
  - intros A A' STEP PATH. eapply unit_cycle_impossible; [exact STEP | exact PATH].
Qed.

Lemma generated_chain_summaries (q : nat) (t : T_aug T) (A : N_aug N)
  : exists result, chain_summary P t q (goto_at P q A) result.
Proof.
  pose proof (unit_summary_hasSN q t A) as NORMAL.
  induction NORMAL as [A NEXT IH].
  pose proof (generated_head_summaries G P BUILD UNIQUE t (goto_at P q A)) as [result SUMMARY].
  destruct result as [ | [ | n] A'].
  - exists HeadStop. now eapply chain_summary_stop.
  - obtain (result & CHAIN) with SUMMARY by IH.
    exists result. eapply chain_summary_next; [exact SUMMARY | exact CHAIN].
  - exists (HeadPop n A'). now eapply chain_summary_pop.
Qed.

Corollary generated_termination_condition
  : termination_condition P.
Proof.
  intros t q A. eapply generated_chain_summaries.
Qed.

End GENERATED_UNITS.

Section CERTIFIED_GENERATOR.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Theorem build_conflict_free_has_certificate (P : Parser N T)
  (BUILD : build G = inr P)
  (UNIQUE : conflict_free G (LALR1.construct G))
  : exists plan, check_parser_termination P plan = true.
Proof.
  eapply termination_condition_has_plan.
  - eapply generated_termination_condition; [exact BUILD | exact UNIQUE].
  - intros t. eapply head_summary_stop. intros A omega ACTION.
    pose proof (built_zero_action G P BUILD t) as ZERO. rewrite ZERO in ACTION. discriminate.
Qed.

Theorem build_conflict_free_generates_certificate (P : Parser N T)
  (BUILD : build G = inr P)
  (UNIQUE : conflict_free G (LALR1.construct G))
  : exists plan, generate_termination_plan P = Some plan.
Proof.
  obtain (plan & CHECK) with BUILD UNIQUE by build_conflict_free_has_certificate.
  eapply generate_termination_plan_complete. exact CHECK.
Qed.

Theorem build_prepared_conflict_free
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (UNIQUE : conflict_free G (LALR1.construct G))
  : exists prepared, build_prepared G = inr prepared.
Proof.
  obtain (P & BUILD) with GOOD PRODUCTIVE UNIQUE by build_conflict_free.
  rewrite build_prepared_spec. exists P. split; [exact BUILD | ].
  eapply initial_termination_of_condition. eapply generated_termination_condition; [exact BUILD | exact UNIQUE].
Qed.

Theorem build_prepared_LALR1
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (LALR : isLALR1 G)
  : exists prepared, build_prepared G = inr prepared.
Proof.
  eapply build_prepared_conflict_free; [exact GOOD | exact PRODUCTIVE | ].
  rewrite <- grammar_LALR1_iff_conflict_free; [exact LALR | exact GOOD | exact PRODUCTIVE].
Qed.

Theorem build_LALR1_initial_sn (P : Parser N T)
  (BUILD : build G = inr P)
  (LALR : isLALR1 G)
  : forall x, SN.sn (SN.step_relation (run_step P)) (run_initial P x).
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  assert (UNIQUE : conflict_free G (LALR1.construct G)).
  { rewrite <- grammar_LALR1_iff_conflict_free; [exact LALR | exact GOOD | exact PRODUCTIVE]. }
  intros x. eapply run_step_hasSN.
  eapply generated_termination_condition; [exact BUILD | exact UNIQUE].
Qed.

Theorem build_prepared_LALR1_initial_sn
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (LALR : isLALR1 G)
  : exists prepared, build_prepared G = inr prepared /\ forall x, SN.sn (SN.step_relation (run_step prepared.(prepared_table))) (run_initial prepared.(prepared_table) x).
Proof.
  obtain (prepared & BUILT) with GOOD PRODUCTIVE LALR by build_prepared_LALR1.
  exists prepared. split; [exact BUILT | ].
  obtain BUILD with BUILT by build_prepared_table.
  eapply build_LALR1_initial_sn; [exact BUILD | exact LALR].
Qed.

Theorem lalr1_generator_correct
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (LALR : isLALR1 G)
  : exists prepared, build_prepared G = inr prepared /\ (forall x, forall tau, run prepared x = inr tau <-> parse_tree G x tau) /\ (forall x, (exists tau, run prepared x = inr tau) <-> x \in language G) /\ (forall x, (exists error, run prepared x = inl error) <-> ~ x \in language G).
Proof.
  assert (UNIQUE : conflict_free G (LALR1.construct G)).
  { rewrite <- grammar_LALR1_iff_conflict_free; [exact LALR | exact GOOD | exact PRODUCTIVE]. }
  obtain (prepared & BUILT) with GOOD PRODUCTIVE UNIQUE by build_prepared_conflict_free.
  exists prepared. splits; [exact BUILT | | | ].
  - intros x tau. eapply build_prepared_parse_tree_iff; [exact BUILT | exact UNIQUE].
  - intros x. eapply build_prepared_language_iff; [exact BUILT | exact UNIQUE].
  - intros x. eapply build_prepared_failure_iff; [exact BUILT | exact UNIQUE].
Qed.

End CERTIFIED_GENERATOR.

Section EXACT_CERTIFIED_GENERATOR.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Theorem build_prepared_totality_iff (P : Parser N T)
  (BUILD : build G = inr P)
  : (exists prepared, build_prepared G = inr prepared) <-> forall x, SN.sn (SN.step_relation (run_step P)) (run_initial P x).
Proof.
  change ((exists prepared, build_prepared G = inr prepared) <-> initial_termination P).
  rewrite <- prepare_initial_iff. unfold build_prepared. rewrite BUILD. simpl.
  destruct (prepare P) as [prepared | ]; simpl.
  - split; intros _; exists prepared; reflexivity.
  - split; intros (prepared & EQ); discriminate.
Qed.

Theorem build_prepared_divergence_iff (P : Parser N T)
  (BUILD : build G = inr P)
  : build_prepared G = inl UncertifiedTermination <-> exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x).
Proof.
  rewrite <- prepare_failure_iff. unfold build_prepared. rewrite BUILD. simpl.
  destruct (prepare P); simpl; split; congruence.
Qed.

Theorem build_prepared_not_sn_iff (P : Parser N T)
  (BUILD : build G = inr P)
  : build_prepared G = inl UncertifiedTermination <-> exists x, ~ SN.sn (SN.step_relation (run_step P)) (run_initial P x).
Proof.
  rewrite <- prepare_failure_not_sn_iff. unfold build_prepared. rewrite BUILD. simpl.
  destruct (prepare P); simpl; split; congruence.
Qed.

End EXACT_CERTIFIED_GENERATOR.

End AdvancedPGS.
