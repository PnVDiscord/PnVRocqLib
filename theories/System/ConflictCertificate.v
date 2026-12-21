Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Control.CFGrammar.
Require Import PnV.Data.HsOrd.
Require Import PnV.Data.Automata.
Require Import PnV.System.PGS.
Require Import PnV.System.AdvancedPGS.

Import FactsAboutCFG.

Module ConflictReplay.

Section MEMBERSHIP.

Context {A : Type} {A_hasEqDec : hasEqDec A}.

Definition memberb (x : A) : list A -> bool :=
  L.existsb (Prelude.eqb x).

Lemma memberb_spec (x : A) (xs : list A)
  : memberb x xs = true <-> L.In x xs.
Proof.
  unfold memberb. induction xs as [ | x' xs IH]; simpl.
  - split; [discriminate | contradiction].
  - rewrite Bool.orb_true_iff, Prelude.eqb_eq, IH. intuition congruence.
Qed.

Definition all_membersb (xs : list A) (ys : list A) : bool :=
  L.forallb (fun x => memberb x ys) xs.

Lemma all_membersb_spec (xs : list A) (ys : list A)
  : all_membersb xs ys = true <-> L.Forall (fun x => L.In x ys) xs.
Proof.
  unfold all_membersb. induction xs as [ | x xs IH]; simpl.
  - split; intros; econs.
  - rewrite Bool.andb_true_iff, memberb_spec, IH, L.Forall_cons_iff. tauto.
Qed.

End MEMBERSHIP.

Section REPLAY.

Context {N : Type} {T : Type}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
Import DoNotations.
#[local] Open Scope monad_scope.

Variant rightmost_view : Type :=
  | terminal_view (z : list (T_aug T))
  | context_view (alpha : list Sigma) (A : N_aug N) (z : list (T_aug T)).

Fixpoint rightmost (gamma : list Sigma) : rightmost_view :=
  match gamma with
  | [] => terminal_view []
  | X :: gamma' =>
      match rightmost gamma' with
      | context_view alpha A z => context_view (X :: alpha) A z
      | terminal_view z =>
          match X with
          | inl A => context_view [] A z
          | inr t => terminal_view (t :: z)
          end
      end
  end.

Lemma rightmost_spec (gamma : list Sigma)
  : match rightmost gamma with terminal_view z => gamma = map inr z | context_view alpha A z => gamma = alpha ++ inl A :: map inr z end.
Proof.
  induction gamma as [ | X gamma IH]; simpl; [reflexivity | ].
  destruct (rightmost gamma) as [z | alpha A z]; simpl in *.
  - destruct X; simpl; now rewrite IH.
  - now rewrite IH.
Qed.

Context (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition rm_step (rho : nat) (gamma : list Sigma) : option (list Sigma) :=
  match rightmost gamma with
  | terminal_view _ => None
  | context_view alpha A z => do
    '(A', omega) <- L.nth_error (production_rules (G_aug G)) rho;
    if Prelude.eqb A A' && all_membersb alpha (vocabulary (G_aug G)) && all_membersb z (terminal_symbols (G_aug G)) then ret (alpha ++ omega ++ map inr z) else None
  end.

Lemma rm_step_sound (rho : nat) (gamma : list Sigma) (gamma' : list Sigma)
  (STEP : rm_step rho gamma = Some gamma')
  : rm_derive G gamma gamma'.
Proof.
  pose proof (rightmost_spec gamma) as SHAPE.
  unfold rm_step in STEP. destruct (rightmost gamma) as [z | alpha A z]; [discriminate | ].
  destruct (L.nth_error (production_rules (G_aug G)) rho) as [[A' omega] | ] eqn: RULE; cbn [bind pure B.option_isMonad B.maybe] in STEP; [ | discriminate].
  destruct (Prelude.eqb A A' && all_membersb alpha (vocabulary (G_aug G)) && all_membersb z (terminal_symbols (G_aug G))) eqn: CHECK; [ | discriminate].
  inv STEP. rewrite !Bool.andb_true_iff, Prelude.eqb_eq, !all_membersb_spec in CHECK.
  destruct CHECK as [[SAME ALPHA] TERMINALS]. subst A'.
  obtain MEMBER with RULE by L.nth_error_In.
  obtain DERIVE with ALPHA TERMINALS MEMBER by rm_derive_intro.
  rewrite word_terminal_string in DERIVE. exact DERIVE.
Qed.

Fixpoint rm_replay_from (steps : list nat) (gamma : list Sigma) : option (list Sigma) :=
  match steps with
  | [] => Some gamma
  | rho :: steps' => do
    'gamma' <- rm_step rho gamma;
    rm_replay_from steps' gamma'
  end.

Lemma rm_replay_from_sound (steps : list nat) (gamma : list Sigma) (gamma' : list Sigma)
  (REPLAY : rm_replay_from steps gamma = Some gamma')
  : rtc (rm_derive G) gamma gamma'.
Proof.
  revert gamma REPLAY. induction steps as [ | rho steps IH]; intros gamma REPLAY; simpl in REPLAY.
  - inv REPLAY. econs.
  - destruct (rm_step rho gamma) as [gamma'' | ] eqn: STEP; [ | discriminate].
    eapply rtc_cons with (y := gamma'').
    + eapply rm_step_sound. exact STEP.
    + eapply IH. exact REPLAY.
Qed.

Definition rm_replay (steps : list nat) : option (list Sigma) :=
  rm_replay_from steps [inl start_symbol'].

Corollary rm_replay_sound (steps : list nat) (gamma : list Sigma)
  (REPLAY : rm_replay steps = Some gamma)
  : rtc (rm_derive G) [inl start_symbol'] gamma.
Proof.
  eapply rm_replay_from_sound. exact REPLAY.
Qed.

Lemma rightmost_context (alpha : list Sigma) (A : N_aug N) (z : list (T_aug T))
  : rightmost (alpha ++ inl A :: map inr z) = context_view alpha A z.
Proof.
  assert (TERMINALS : rightmost (map inr z) = terminal_view z).
  { induction z as [ | t z IH]; simpl; [reflexivity | now rewrite IH]. }
  induction alpha as [ | X alpha IH]; simpl; [now rewrite TERMINALS | now rewrite IH].
Qed.

Lemma rm_step_complete (gamma : list Sigma) (gamma' : list Sigma)
  (STEP : rm_derive G gamma gamma')
  : exists rho, rm_step rho gamma = Some gamma'.
Proof.
  destruct STEP as [alpha z A omega ALPHA TERMINALS RULE].
  obtain (rho & FOUND) with RULE by L.In_nth_error.
  exists rho. unfold rm_step. rewrite word_terminal_string. change (word A ++ map inr z) with (inl A :: map inr z). rewrite rightmost_context. cbn beta iota. rewrite* (L.nth_error (production_rules (G_aug G)) rho) by FOUND.
  cbn [bind pure B.option_isMonad B.maybe]. match goal with |- (if ?b then _ else _) = _ => destruct b eqn: CHECK end; [reflexivity | ].
  exfalso. rewrite <- Bool.not_true_iff_false in CHECK. apply CHECK.
  now rewrite !Bool.andb_true_iff, Prelude.eqb_eq, !all_membersb_spec.
Qed.

Theorem rm_replay_complete (gamma : list Sigma)
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] gamma)
  : exists steps, rm_replay steps = Some gamma.
Proof.
  unfold rm_replay. rewrite rtc_iff_rtcn in CONTEXT. destruct CONTEXT as (n & PATH).
  revert PATH. generalize [@inl (N_aug N) (T_aug T) start_symbol'].
  induction n as [ | n IH]; simpl; intros alpha PATH.
  - exists []. now subst alpha.
  - destruct PATH as (beta & STEP & REST).
    obtain (rho & FOUND) with STEP by rm_step_complete.
    obtain (steps & REPLAY) with REST by IH.
    exists (rho :: steps). simpl. now rewrite FOUND.
Qed.

End REPLAY.

End ConflictReplay.

Module NotLR1.

Section CERTIFICATE.

Context {N : Type} {T : Type}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Variant witness : Type :=
  | ShiftWitness (I : LR0Item.t)
  | ReduceWitness (A : N_aug N) (omega : list Sigma) (alpha : list Sigma) (z : list (T_aug T)) (steps : list nat).

#[projections(primitive)]
Record t : Type :=
  mk
  { prefix : list Sigma
  ; lookahead : T_aug T
  ; first : witness
  ; second : witness
  } as cert.

Context (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition check_witness (gamma : list Sigma) (t : T_aug T) (e : witness) : bool :=
  match e with
  | ShiftWitness I' => ConflictReplay.memberb I' (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G)) && Prelude.eqb (LR0Item.next G I') (Some (inr t))
  | ReduceWitness A omega alpha z steps =>
      ConflictReplay.memberb (A, omega) (production_rules (G_aug G)) && negb (Prelude.eqb A start_symbol') && ConflictReplay.all_membersb alpha (vocabulary (G_aug G)) && ConflictReplay.all_membersb (t :: z) (terminal_symbols (G_aug G)) && Prelude.eqb gamma (alpha ++ omega) && Prelude.eqb (ConflictReplay.rm_replay G steps) (Some (alpha ++ inl A :: inr t :: map inr z))
  end.

Definition different (e : witness) (e' : witness) : bool :=
  match e, e' with
  | ShiftWitness _, ShiftWitness _ => false
  | ReduceWitness A omega _ _ _, ReduceWitness A' omega' _ _ _ => negb (Prelude.eqb (A, omega) (A', omega'))
  | _, _ => true
  end.

Definition check (cert : t) : bool :=
  ConflictReplay.all_membersb cert.(prefix) (vocabulary (G_aug G)) && check_witness cert.(prefix) cert.(lookahead) cert.(first) && check_witness cert.(prefix) cert.(lookahead) cert.(second) && different cert.(first) cert.(second).

Lemma check_reduce_sound (gamma : list Sigma) (t : T_aug T) (A : N_aug N) (omega : list Sigma) (alpha : list Sigma) (z : list (T_aug T)) (steps : list nat)
  (CHECK : check_witness gamma t (ReduceWitness A omega alpha z steps) = true)
  : lr1_reduction G gamma t A omega.
Proof.
  cbv beta iota delta [check_witness] in CHECK. rewrite !Bool.andb_true_iff, ConflictReplay.memberb_spec, Bool.negb_true_iff, Prelude.eqb_neq, !ConflictReplay.all_membersb_spec, !Prelude.eqb_eq in CHECK.
  destruct CHECK as [[[[[RULE SOURCE] ALPHA] TERMINALS] PREFIX] REPLAY].
  eapply lr1_reduction_intro; eauto using ConflictReplay.rm_replay_sound.
Qed.

Lemma check_shift_sound (gamma : list Sigma) (t : T_aug T) (I : LR0Item.t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : check_witness gamma t (ShiftWitness I) = true)
  : LR0Item.valid_prefix G gamma I /\ LR0Item.next G I = Some (inr t).
Proof.
  cbv beta iota delta [check_witness] in CHECK. rewrite Bool.andb_true_iff, ConflictReplay.memberb_spec, Prelude.eqb_eq in CHECK.
  destruct CHECK as [IN NEXT]. split; [ | exact NEXT].
  eapply LR0Item.goto_word_valid_prefix; eassumption.
Qed.

Theorem check_not_actions_unique (cert : t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : check cert = true)
  : ~ lr1_actions_unique G.
Proof.
  destruct cert as [gamma t e e']. unfold check in CHECK.
  rewrite !Bool.andb_true_iff, ConflictReplay.all_membersb_spec in CHECK.
  destruct CHECK as [[[SYMBOLS FIRST] SECOND] DIFFERENT].
  intros [REDUCE_REDUCE SHIFT_REDUCE].
  destruct e as [I | A omega alpha z steps], e' as [I' | A' omega' alpha' z' steps']; simpl in DIFFERENT; try discriminate.
  - obtain [PREFIX NEXT] with GOOD PRODUCTIVE FIRST by check_shift_sound.
    obtain REDUCE with SECOND by check_reduce_sound.
    eapply SHIFT_REDUCE; eassumption.
  - obtain REDUCE with FIRST by check_reduce_sound.
    obtain [PREFIX NEXT] with GOOD PRODUCTIVE SECOND by check_shift_sound.
    eapply SHIFT_REDUCE; eassumption.
  - obtain REDUCE with FIRST by check_reduce_sound.
    obtain REDUCE' with SECOND by check_reduce_sound.
    obtain [SAME SAME'] with SYMBOLS REDUCE REDUCE' by REDUCE_REDUCE.
    rewrite Bool.negb_true_iff, Prelude.eqb_neq in DIFFERENT. apply DIFFERENT. now subst.
Qed.

Theorem check_sound (cert : t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : check cert = true)
  : ~ isLR1 G.
Proof.
  intros LR1. eapply check_not_actions_unique; [exact GOOD | exact PRODUCTIVE | exact CHECK | ].
  eapply isLR1_actions_unique; eassumption.
Qed.

Corollary LR1_rejects (cert : t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (LR1 : isLR1 G)
  : check cert = false.
Proof.
  destruct (check cert) eqn: CHECK; [ | reflexivity].
  exfalso. eapply check_sound; eassumption.
Qed.

End CERTIFICATE.

#[global] Arguments witness : clear implicits.
#[global] Arguments t : clear implicits.

End NotLR1.

Corollary not_LR1_check_sound {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T} (cert : NotLR1.t N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : NotLR1.check G cert = true)
  : ~ isLR1 G.
Proof.
  eapply NotLR1.check_sound; eassumption.
Qed.

Module TreeCheck.

Section CHECK.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Fixpoint tree_validb (tau : raw_parse_tree N T) : bool :=
  match tau with
  | PtLeaf t => ConflictReplay.memberb t (terminal_symbols (G_aug G))
  | PtNode A taus => ConflictReplay.memberb (A, forest_roots taus) (production_rules (G_aug G)) && L.forallb tree_validb taus
  end.

Lemma tree_validb_sound (tau : raw_parse_tree N T)
  (CHECK : tree_validb tau = true)
  : tree_valid G tau.
Proof.
  revert tau CHECK. fix IH 1. intros [t | A taus] CHECK; simpl in CHECK.
  - econs. now apply ConflictReplay.memberb_spec.
  - rewrite Bool.andb_true_iff in CHECK. destruct CHECK as [RULE CHILDREN].
    econs; [now apply ConflictReplay.memberb_spec | ].
    clear RULE. induction taus as [ | tau taus IH']; simpl in CHILDREN.
    + econs.
    + rewrite Bool.andb_true_iff in CHILDREN. destruct CHILDREN as [TREE FOREST].
      econs; [now apply IH | now apply IH'].
Qed.

Lemma tree_forest_validb_complete
  : (forall tau : raw_parse_tree N T, tree_valid G tau -> tree_validb tau = true) /\ (forall taus : raw_parse_forest N T, forest_valid G taus -> L.forallb tree_validb taus = true).
Proof.
  apply tree_forest_valid_ind.
  - intros t TERMINAL. change (ConflictReplay.memberb t (terminal_symbols (G_aug G)) = true).
    now rewrite ConflictReplay.memberb_spec.
  - intros A taus RULE CHILDREN IH. change (ConflictReplay.memberb (A, forest_roots taus) (production_rules (G_aug G)) && L.forallb tree_validb taus = true).
    rewrite Bool.andb_true_iff, ConflictReplay.memberb_spec. now split.
  - reflexivity.
  - intros tau taus TREE IH FOREST IH'. change (tree_validb tau && L.forallb tree_validb taus = true).
    now rewrite Bool.andb_true_iff.
Qed.

Corollary tree_validb_spec (tau : raw_parse_tree N T)
  : tree_validb tau = true <-> tree_valid G tau.
Proof.
  split; [apply tree_validb_sound | apply tree_forest_validb_complete].
Qed.

Definition parse_treeb (x : list T) (tau : raw_parse_tree N T) : bool :=
  tree_validb tau && Prelude.eqb (tree_root tau) (inl (of_N G.(CFG.start_symbol))) && Prelude.eqb (yield tau) (map of_T x).

Theorem parse_treeb_spec (x : list T) (tau : raw_parse_tree N T)
  : parse_treeb x tau = true <-> parse_tree G x tau.
Proof.
  unfold parse_treeb. rewrite !Bool.andb_true_iff, tree_validb_spec, !Prelude.eqb_eq.
  split.
  - intros [[VALID ROOT] YIELD]. econs; assumption.
  - intros [VALID ROOT YIELD]. tauto.
Qed.

End CHECK.

Section EQUALITY.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Fixpoint tree_eq_dec (tau : raw_parse_tree N T) (tau' : raw_parse_tree N T) : {tau = tau'} + {tau ≠ tau'}.
Proof.
  decide equality.
  - apply T_aug_hasEqDec. exact T_hasEqDec.
  - apply list_hasEqDec. exact tree_eq_dec.
  - apply N_aug_hasEqDec. exact N_hasEqDec.
Defined.

Definition tree_eqb (tau : raw_parse_tree N T) (tau' : raw_parse_tree N T) : bool :=
  if tree_eq_dec tau tau' then true else false.

Corollary tree_eqb_neq (tau : raw_parse_tree N T) (tau' : raw_parse_tree N T)
  : tree_eqb tau tau' = false <-> tau ≠ tau'.
Proof.
  unfold tree_eqb. destruct (tree_eq_dec tau tau'); split; congruence.
Qed.

End EQUALITY.

End TreeCheck.

Module Ambiguity.

Section CERTIFICATE.

Context {N : Type} {T : Type}.

#[projections(primitive)]
Record t : Type :=
  mk
  { input : list T
  ; first : raw_parse_tree N T
  ; second : raw_parse_tree N T
  } as cert.

Context (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition check (cert : t) : bool :=
  TreeCheck.parse_treeb G cert.(input) cert.(first) && TreeCheck.parse_treeb G cert.(input) cert.(second) && negb (TreeCheck.tree_eqb cert.(first) cert.(second)).

Theorem check_sound (cert : t)
  (CHECK : check cert = true)
  : exists x : list T, exists tau : raw_parse_tree N T, exists tau' : raw_parse_tree N T, parse_tree G x tau /\ parse_tree G x tau' /\ tau ≠ tau'.
Proof.
  unfold check in CHECK. rewrite !Bool.andb_true_iff, !TreeCheck.parse_treeb_spec, Bool.negb_true_iff, TreeCheck.tree_eqb_neq in CHECK.
  exists cert.(input), cert.(first), cert.(second). tauto.
Qed.

End CERTIFICATE.

#[global] Arguments t : clear implicits.

End Ambiguity.

Import AdvancedPGS.

Module NotLALR1.

Section CERTIFICATE.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

(** Item lists are compared extensionally, independent of order and duplicates. *)
Definition same_coreb (gamma : list Sigma) (gamma' : list Sigma) : bool :=
  let I := L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G) in
  let I' := L.fold_left (LR0Item.goto G) gamma' (LR0Item.initial G) in
  ConflictReplay.all_membersb I I' && ConflictReplay.all_membersb I' I.

Theorem same_coreb_spec (gamma : list Sigma) (gamma' : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : same_coreb gamma gamma' = true <-> same_core G gamma gamma'.
Proof.
  unfold same_coreb. rewrite Bool.andb_true_iff, !ConflictReplay.all_membersb_spec, !L.Forall_forall.
  split.
  - intros [FORWARD BACKWARD] I.
    rewrite <- !LR0Item.goto_word_valid_prefix_iff with (GOOD := GOOD) (PRODUCTIVE := PRODUCTIVE).
    split; eauto.
  - intros CORE. unfold same_core in CORE. split; intros I IN.
    + rewrite LR0Item.goto_word_valid_prefix_iff with (GOOD := GOOD) (PRODUCTIVE := PRODUCTIVE), <- CORE.
      rewrite <- LR0Item.goto_word_valid_prefix_iff with (GOOD := GOOD) (PRODUCTIVE := PRODUCTIVE). exact IN.
    + rewrite LR0Item.goto_word_valid_prefix_iff with (GOOD := GOOD) (PRODUCTIVE := PRODUCTIVE), CORE.
      rewrite <- LR0Item.goto_word_valid_prefix_iff with (GOOD := GOOD) (PRODUCTIVE := PRODUCTIVE). exact IN.
Qed.

Definition action_of (e : NotLR1.witness N T) : grammar_action N T :=
  match e with
  | NotLR1.ShiftWitness _ => GrammarShift
  | NotLR1.ReduceWitness A omega _ _ _ => GrammarReduce A omega
  end.

Definition check_witness (gamma : list Sigma) (t : T_aug T) (e : NotLR1.witness N T) : bool :=
  match e with
  | NotLR1.ShiftWitness _ => NotLR1.check_witness G gamma t e
  | NotLR1.ReduceWitness _ omega alpha _ _ => NotLR1.check_witness G (alpha ++ omega) t e && same_coreb gamma (alpha ++ omega)
  end.

Definition check (cert : NotLR1.t N T) : bool :=
  ConflictReplay.all_membersb cert.(NotLR1.prefix) (vocabulary (G_aug G)) && check_witness cert.(NotLR1.prefix) cert.(NotLR1.lookahead) cert.(NotLR1.first) && check_witness cert.(NotLR1.prefix) cert.(NotLR1.lookahead) cert.(NotLR1.second) && NotLR1.different cert.(NotLR1.first) cert.(NotLR1.second).

Lemma check_witness_sound (gamma : list Sigma) (t : T_aug T) (e : NotLR1.witness N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : check_witness gamma t e = true)
  : grammar_candidate G gamma t (action_of e).
Proof.
  destruct e as [I | A omega alpha z steps]; cbv beta iota delta [check_witness] in CHECK; cbv beta iota delta [action_of].
  - obtain [PREFIX NEXT] with GOOD PRODUCTIVE CHECK by NotLR1.check_shift_sound.
    eapply grammar_candidate_shift; eassumption.
  - rewrite Bool.andb_true_iff in CHECK. destruct CHECK as [REDUCE CORE].
    eapply lr1_reduction_same_core_candidate with (gamma' := alpha ++ omega).
    + now rewrite <- same_coreb_spec.
    + eapply NotLR1.check_reduce_sound. exact REDUCE.
Qed.

Lemma different_sound (e : NotLR1.witness N T) (e' : NotLR1.witness N T)
  (DIFFERENT : NotLR1.different e e' = true)
  : action_of e ≠ action_of e'.
Proof.
  destruct e as [I | A omega alpha z steps], e' as [I' | A' omega' alpha' z' steps']; cbv beta iota delta [NotLR1.different] in DIFFERENT; cbv beta iota delta [action_of]; try discriminate.
  rewrite Bool.negb_true_iff, Prelude.eqb_neq in DIFFERENT.
  intros SAME. injection SAME as SAME SAME'. subst A' omega'. contradiction.
Qed.

Theorem check_sound (cert : NotLR1.t N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : check cert = true)
  : ~ isLALR1 G.
Proof.
  unfold check in CHECK. rewrite !Bool.andb_true_iff, ConflictReplay.all_membersb_spec in CHECK.
  destruct CHECK as [[[SYMBOLS FIRST] SECOND] DIFFERENT].
  obtain CANDIDATE with GOOD PRODUCTIVE FIRST by check_witness_sound.
  obtain CANDIDATE' with GOOD PRODUCTIVE SECOND by check_witness_sound.
  intros LALR. apply different_sound in DIFFERENT. apply DIFFERENT.
  eapply LALR; eassumption.
Qed.

Lemma check_witness_complete (gamma : list Sigma) (t : T_aug T) (a : grammar_action N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CANDIDATE : grammar_candidate G gamma t a)
  : exists e, check_witness gamma t e = true /\ action_of e = a.
Proof.
  destruct CANDIDATE as [I PREFIX NEXT | A omega alpha z RULE SOURCE ALPHA TERMINALS CORE CONTEXT].
  - exists (NotLR1.ShiftWitness I). split; [ | reflexivity].
    unfold check_witness, NotLR1.check_witness.
    now rewrite Bool.andb_true_iff, ConflictReplay.memberb_spec, LR0Item.goto_word_valid_prefix_iff with (GOOD := GOOD) (PRODUCTIVE := PRODUCTIVE), Prelude.eqb_eq.
  - obtain (steps & REPLAY) with CONTEXT by ConflictReplay.rm_replay_complete.
    exists (NotLR1.ReduceWitness A omega alpha z steps). split; [ | reflexivity].
    unfold check_witness, NotLR1.check_witness.
    rewrite !Bool.andb_true_iff, ConflictReplay.memberb_spec, Bool.negb_true_iff, Prelude.eqb_neq, !ConflictReplay.all_membersb_spec, !Prelude.eqb_eq.
    rewrite same_coreb_spec by assumption. splits; assumption || reflexivity.
Qed.

Lemma different_complete (e : NotLR1.witness N T) (e' : NotLR1.witness N T)
  (DISTINCT : action_of e ≠ action_of e')
  : NotLR1.different e e' = true.
Proof.
  destruct e, e'; simpl in *; try reflexivity; [congruence | ].
  rewrite Bool.negb_true_iff, Prelude.eqb_neq. congruence.
Qed.

Lemma _finite_cases {B : Type} (xs : list B) (P : B -> Prop) (Q : Prop)
  (CASES : forall x, L.In x xs -> P x \/ Q)
  : (forall x, L.In x xs -> P x) \/ Q.
Proof.
  induction xs as [ | x xs IH].
  - left. contradiction.
  - assert (FIRST : L.In x (x :: xs)) by now left.
    obtain [PX | DONE] with FIRST by CASES; [ | now right].
    assert (REST : forall y, L.In y xs -> P y \/ Q).
    { intros y IN. apply CASES. now right. }
    obtain [ALL | DONE] with REST by IH; [ | now right].
    left. intros y [<- | IN]; auto.
Qed.

#[local] Abbreviation M := (LALR1.construct G).

#[local] Opaque LR0.item_discovery PGS.candidates.

Lemma _cell_cases (q : nat) (t : T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (STATE : L.In q M.(LALR1.lr0).(LR0.states))
  : (forall a, forall a', PGS.candidate G M q t a -> PGS.candidate G M q t a' -> a = a') \/ exists cert, check cert = true.
Proof.
  obtain (gamma & SYMBOLS & PATH) with GOOD STATE by LR0.construct_reachable.
  set (actions := PGS.candidates G M q t).
  assert (TEST : (forall a, L.In a actions -> forall a', L.In a' actions -> a = a') \/ exists cert, check cert = true).
  { apply _finite_cases. intros a IN. apply _finite_cases. intros a' IN'.
    destruct (PGS.action_hasEqDec N_hasEqDec T_hasEqDec a a') as [EQ | NE]; [now left | right].
    unfold actions in IN, IN'. rewrite PGS.candidates_spec in IN, IN'.
    obtain CANDIDATE with GOOD PRODUCTIVE PATH IN by candidate_grammar.
    obtain CANDIDATE' with GOOD PRODUCTIVE PATH IN' by candidate_grammar.
    obtain (e & CHECK & EQ) with GOOD PRODUCTIVE CANDIDATE by check_witness_complete.
    obtain (e' & CHECK' & EQ') with GOOD PRODUCTIVE CANDIDATE' by check_witness_complete.
    exists (NotLR1.mk gamma t e e').
    cbv beta iota delta [check]. rewrite !Bool.andb_true_iff, ConflictReplay.all_membersb_spec.
    splits; try assumption. apply different_complete. change (action_of e ≠ action_of e'). rewrite EQ, EQ'.
    obtain ACTION with IN by candidate_concrete. obtain ACTION' with IN' by candidate_concrete.
    intros SAME. apply NE. rewrite ACTION, ACTION'. now rewrite SAME.
  }
  destruct TEST as [ALL | DONE]; [left | now right].
  intros a a' IN IN'. apply ALL; unfold actions; now rewrite PGS.candidates_spec.
Qed.

Theorem check_complete
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (NOT : ~ isLALR1 G)
  : exists cert, check cert = true.
Proof.
  assert (CASES : (forall q, L.In q M.(LALR1.lr0).(LR0.states) -> forall t, L.In t (terminal_symbols (G_aug G)) -> forall a, forall a', PGS.candidate G M q t a -> PGS.candidate G M q t a' -> a = a') \/ exists cert, check cert = true).
  { apply _finite_cases. intros q STATE. apply _finite_cases. intros t _. now apply _cell_cases. }
  destruct CASES as [ALL | DONE]; [ | exact DONE]. exfalso. apply NOT.
  rewrite grammar_LALR1_iff_conflict_free with (N_hasEqDec := N_hasEqDec) (T_hasEqDec := T_hasEqDec) by assumption.
  intros q t a a' IN IN'. apply ALL with (q := q) (t := t); try assumption.
  - destruct IN as [TARGET | A omega REDUCE LOOKAHEAD].
    + eapply LR0.construct_transition_source. exact TARGET.
    + eapply LR0.construct_reduce_source. exact REDUCE.
  - destruct IN as [TARGET | A omega REDUCE LOOKAHEAD].
    + obtain SYMBOL with TARGET by LR0.construct_transition_symbol.
      rewrite in_vocabulary_iff with (G := G_aug G) in SYMBOL. exact SYMBOL.
    + change (L.In (inr t) (LALR1.construct_lookahead G (LR0.construct G) q (inl A, omega))) in LOOKAHEAD.
      obtain (t' & EQ & TERMINAL) with LOOKAHEAD by LALR1.construct_lookahead_valid.
      inv EQ. exact TERMINAL.
Qed.

End CERTIFICATE.

End NotLALR1.

Corollary not_LALR1_check_sound {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T} (cert : NotLR1.t N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : NotLALR1.check G cert = true)
  : ~ isLALR1 G.
Proof.
  eapply NotLALR1.check_sound; eassumption.
Qed.

Section EXPLANATIONS.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Corollary not_LALR1_check_complete
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (NOT : ~ isLALR1 G)
  : exists cert, NotLALR1.check G cert = true.
Proof.
  now apply NotLALR1.check_complete.
Qed.

Theorem ambiguity_not_LR1 (cert : Ambiguity.t N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : Ambiguity.check G cert = true)
  : ~ isLR1 G.
Proof.
  intros LR1. obtain (x & tau & tau' & TREE & TREE' & DISTINCT) with CHECK by Ambiguity.check_sound.
  apply DISTINCT. eapply exact_priority_unique with (N_hasEqDec := N_hasEqDec) (T_hasEqDec := T_hasEqDec).
  - exact GOOD.
  - exact TREE.
  - now apply LR1_parse_tree_exact_safe with (x := x).
  - exact TREE'.
  - now apply LR1_parse_tree_exact_safe with (x := x).
Qed.

Corollary ambiguity_not_LALR1 (cert : Ambiguity.t N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CHECK : Ambiguity.check G cert = true)
  : ~ isLALR1 G.
Proof.
  intros LALR. apply ambiguity_not_LR1 with (cert := cert); try assumption.
  now apply grammar_LALR1_isLR1 with (N_hasEqDec := N_hasEqDec) (T_hasEqDec := T_hasEqDec).
Qed.

End EXPLANATIONS.

Module Explanation.

Variant t (N : Type) (T : Type) : Type :=
  | Ambiguous (cert : Ambiguity.t N T)
  | NotLR (cert : NotLR1.t N T)
  | NotLALR (cert : NotLR1.t N T).

#[global] Arguments Ambiguous {N} {T}.
#[global] Arguments NotLR {N} {T}.
#[global] Arguments NotLALR {N} {T}.

Section SEARCH.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Definition check (result : t N T) : bool :=
  match result with
  | Ambiguous cert => Ambiguity.check G cert
  | NotLR cert => NotLR1.check G cert
  | NotLALR cert => NotLALR1.check G cert
  end.

(** Only the untrusted search is bounded. A frontier contains rightmost
    sentential forms and their logs in reverse chronological order. *)
Definition expand (entry : list Sigma * list nat) : list (list Sigma * list nat) :=
  let (gamma, steps) := entry in
  L.mapMaybe (fun rho => fmap (fun gamma' => (gamma', rho :: steps)) (ConflictReplay.rm_step G rho gamma)) (L.seq 0 (length (production_rules (G_aug G)))).

Fixpoint contexts (depth : nat) (frontier : list (list Sigma * list nat)) {struct depth} : list (list Sigma * list nat) :=
  match depth with
  | O => frontier
  | S depth' => frontier ++ contexts depth' (L.flat_map expand frontier)
  end.

Definition reductions (t' : T_aug T) (entry : list Sigma * list nat) : list (list Sigma * NotLR1.witness N T) :=
  let (gamma, steps) := entry in
  match ConflictReplay.rightmost gamma with
  | ConflictReplay.context_view alpha A (t'' :: z) =>
      if Prelude.eqb t' t'' then
        L.mapMaybe (fun '(B, omega) => if Prelude.eqb A B then Some (alpha ++ omega, NotLR1.ReduceWitness A omega alpha z (L.rev steps)) else None) (production_rules (G_aug G))
      else
        []
  | _ => []
  end.

(** Search the numbered LR(0) graph in layers. A state is enqueued
    once, with its shortest path stored backwards. Exact conflicts still
    use each handle's own prefix, even when the core has a shorter path. *)
Definition enqueue (entry : nat * list Sigma) (pending : list nat * list (nat * list Sigma)) : list nat * list (nat * list Sigma) :=
  let '(seen, next) := pending in
  if Nat.eqb (fst entry) 0 || L.existsb (Nat.eqb (fst entry)) seen then pending else (fst entry :: seen, entry :: next).

Definition breadth_first (step : nat -> Sigma -> nat) (target : nat) : nat -> list nat -> list (nat * list Sigma) -> option (list Sigma) :=
  fix go (depth : nat) (seen : list nat) (frontier : list (nat * list Sigma)) {struct depth} : option (list Sigma) :=
  match L.find (fun entry => Nat.eqb (fst entry) target) frontier with
  | Some (_, gamma) => Some (L.rev gamma)
  | None =>
    match depth, frontier with
    | S depth', _ :: _ =>
      let edges := L.flat_map (fun '(q, gamma) => map (fun X => (step q X, X :: gamma)) (vocabulary (G_aug G))) frontier in
      let '(seen', next) := L.fold_right enqueue (seen, []) edges in
      go depth' seen' next
    | _, _ => None
    end
  end.

Definition shortest_prefix (q : nat) : option (list Sigma) :=
  let M := LR0.construct G in
  let initial := M.(LR0.start_state) in
  breadth_first M.(LR0.transition) q (length M.(LR0.states)) [initial] [(initial, [])].

Definition at_core (gamma : option (list Sigma)) (cert : NotLR1.t N T) : t N T :=
  NotLALR (NotLR1.mk (maybe cert.(NotLR1.prefix) id gamma) cert.(NotLR1.lookahead) cert.(NotLR1.first) cert.(NotLR1.second)).

Definition conflicts (depth : nat) (q : nat) (t' : T_aug T) : list (NotLR1.t N T) :=
  let M := LR0.construct G in
  let at_state := fun entry => Nat.eqb (L.fold_left M.(LR0.transition) (fst entry) M.(LR0.start_state)) q in
  let pairs := L.filter at_state (L.flat_map (reductions t') (contexts depth [([inl start_symbol'], [])])) in
  let HACK go := L.flat_map go pairs in
  HACK $ fun '(gamma, e) =>
    let shifts := L.map NotLR1.ShiftWitness (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G)) in
    L.map (NotLR1.mk gamma t' e) (shifts ++ L.map snd pairs).

Definition forests (children : N -> list (raw_parse_tree N T)) : list (N + T) -> list (raw_parse_forest N T) :=
  fix go (omega : list (N + T)) {struct omega} : list (raw_parse_forest N T) :=
  match omega with
  | [] => [[]]
  | X :: omega' =>
      let rest := go omega' in
      let choices := match X with inl A => children A | inr t' => [PtLeaf (of_T t')] end in
      L.flat_map (fun tau => L.map (cons tau) rest) choices
  end.

Fixpoint trees (depth : nat) (A : N) {struct depth} : list (raw_parse_tree N T) :=
  match depth with
  | O => []
  | S depth' => L.flat_map (fun '(B, omega) => if Prelude.eqb A B then L.map (PtNode (of_N A)) (forests (trees depth') omega) else []) G.(CFG.production_rules)
  end.

Definition ambiguities (depth : nat) : list (t N T) :=
  let choices := trees depth G.(CFG.start_symbol) in
  let HACK go := L.flat_map go choices in
  HACK $ fun tau =>
    let x := L.mapMaybe (fun t' => match t' with of_T t'' => Some t'' | EOF => None end) (yield tau) in
    L.map (fun tau' => Ambiguous (Ambiguity.mk x tau tau')) (L.filter (fun tau' => Prelude.eqb (yield tau') (yield tau)) choices).

(** The certificates of the reported cell come first. An ambiguity of
    the grammar is searched only when none of them passes its check. *)
Definition generate (depth : nat) (q : nat) (t' : T_aug T) : option (t N T) :=
  let pairs := conflicts depth q t' in
  match L.find check (L.map NotLR pairs ++ L.map (at_core (shortest_prefix q)) pairs) with
  | Some result => Some result
  | None => L.find check (ambiguities depth)
  end.

Theorem generate_sound (depth : nat) (q : nat) (t' : T_aug T) (result : t N T)
  (FOUND : generate depth q t' = Some result)
  : check result = true.
Proof.
  unfold generate in FOUND. cbv zeta in FOUND.
  destruct (L.find check (L.map NotLR (conflicts depth q t') ++ L.map (at_core (shortest_prefix q)) (conflicts depth q t'))) as [result' | ] eqn: CELL.
  - inv FOUND. now apply L.find_some in CELL.
  - now apply L.find_some in FOUND.
Qed.

End SEARCH.

End Explanation.

Section BUILD.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
#[local] Existing Instance HsOrd_implies_EqDec | 0.

Definition explain (depth : nat) (error : PGS.BuildError N T) : option (Explanation.t N T) :=
  match error with
  | PGS.ShiftReduceConflict q t _ | PGS.ReduceReduceConflict q t _ => Explanation.generate G depth q t
  | _ => None
  end.

Definition build_explained (depth : nat) : PGS.BuildError N T * option (Explanation.t N T) + PGS.Parser N T :=
  either (fun error => inl (error, explain depth error)) inr (PGS.build G).

Corollary build_explained_erases (depth : nat)
  : either (fun e => inl (fst e)) inr (build_explained depth) = PGS.build G.
Proof.
  unfold build_explained. now destruct (PGS.build G).
Qed.

Theorem build_explained_certified (depth : nat) (error : PGS.BuildError N T) (cert : Explanation.t N T)
  (REPORT : build_explained depth = inl (error, Some cert))
  : Explanation.check G cert = true.
Proof.
  unfold build_explained in REPORT. destruct (PGS.build G) as [error' | P]; [ | discriminate].
  injection REPORT as EQ FOUND. subst error'. destruct error; try discriminate; eapply Explanation.generate_sound; eassumption.
Qed.

End BUILD.
