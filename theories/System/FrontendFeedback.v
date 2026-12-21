Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Control.Monad.
Require Export PnV.System.VerifiedFrontend.
Require Export PnV.System.PGSCheckpointExpected.

Import FactsAboutCFG.
Import ListNotations.
Import PGSCheckpoint.

Module FrontendStream.

Section SCAN.

Context {State : Type} (runtime : DFA.RuntimeTable) (consume : State -> nat * list ascii -> State).

Definition scan_one : list ascii -> option (nat * list ascii * list ascii) :=
  LGS.scan_from_using (fun q : BinNums.N => N.eqb q 0%N) (DFA.runtime_next N_of_ascii runtime) (DFA.runtime_tag runtime) (N.of_nat runtime.(DFA.runtime_start)).

Definition scan_step (s : list ascii * State) : list ascii * State + option State :=
  if L.null (fst s) then
    inr (Some (snd s))
  else
    match scan_one (fst s) with
    | Some (tag, c :: word, suffix) => inl (suffix, consume (snd s) (tag, c :: word))
    | _ => inr None
    end.

Lemma consume_strict (s : list ascii * State) (s' : list ascii * State)
  (STEP : scan_step s = inl s')
  : strict_suffix (fst s) (fst s').
Proof.
  unfold scan_step in STEP. destruct (L.null (fst s)); [discriminate | ].
  destruct (scan_one (fst s)) as [[[tag [ | c word]] suffix] | ] eqn: ONE; try discriminate.
  injection STEP as <-. simpl. eapply LGS.scan_from_using_strict_suffix. exact ONE.
Qed.

Definition scan_normal (s : list ascii * State) : SN.sn (SN.step_relation scan_step) s.
Proof.
  eapply SN.inverse_image_sn with (f := fst); [ | apply SN.strict_suffix_hasSN].
  intros s' s'' STEP. now apply consume_strict.
Defined.

(** The scanner calls its client after every nonempty match. A client
    which has already encountered a parse error can continue checking
    lexical validity to give lexical errors their usual precedence. *)
Definition stream (cs : list ascii) (s : State) : option State :=
  SN.run scan_step (cs, s) (SN.sn_intro_deferred 50 (fun _ => scan_normal (cs, s))).

Theorem stream_fold (cs : list ascii) (s : State)
  : stream cs s = option_map (fun lexemes => L.fold_left consume lexemes s) (LGS.scan_runtime N_of_ascii runtime cs).
Proof.
  pose proof (SN.strict_suffix_hasSN cs) as NORMAL. revert s.
  induction NORMAL as [cs MORE IH]. intros s. unfold stream. apply SN.run_complete.
  unfold LGS.scan_runtime. rewrite LGS.scan_all_using_unfold. fold (scan_one cs).
  destruct (L.null cs) eqn: EMPTY.
  - apply SN.evaluates_stop. unfold scan_step. simpl. now rewrite EMPTY.
  - destruct (scan_one cs) as [[[tag [ | c word]] suffix] | ] eqn: ONE.
    + apply SN.evaluates_stop. unfold scan_step. simpl. now rewrite EMPTY, ONE.
    + eapply SN.evaluates_next with (x' := (suffix, consume s (tag, c :: word))).
      * unfold scan_step. simpl. now rewrite EMPTY, ONE.
      * obtain LESS with ONE by LGS.scan_from_using_strict_suffix.
        pose proof (IH suffix LESS (consume s (tag, c :: word))) as REST.
        unfold stream in REST. rewrite SN.run_spec in REST.
        unfold LGS.scan_runtime in REST. destruct (LGS.scan_all_using _ _ _ _ suffix); exact REST.
    + apply SN.evaluates_stop. unfold scan_step. simpl. now rewrite EMPTY, ONE.
Qed.

End SCAN.

Section TOKEN.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T} (P : PGS.Parser N T).
#[local] Opaque PGS.action_at PGS.goto_at.

#[local] Abbreviation status := (PGS.ParseError N T + checkpoint N T)%type.

(** The left branch stores a permanent error. Even if a caller goes on
    lexing, every extension still fails at exactly this error. *)
Definition reached (x : list T) (s : status) : Prop :=
  match s with
  | inl error => forall y, SN.evaluates (PGS.run_step P) (PGS.run_initial P (x ++ y)) (inl error)
  | inr cp => checkpoint_reachable P x cp
  end.

#[projections(primitive)]
Record cursor : Type :=
  mk_cursor
  { prefix : list T
  ; position : status
  ; valid : reached prefix position
  } as cur.

Definition initial : cursor :=
  mk_cursor [] (inr (save (PGS.run_initial P []))) (checkpoint_initial P).

Definition token_step (state : PGS.RunState N T) : PGS.RunState N T + status :=
  match PGS.run_step P state with
  | inl state' => if shifted state state' then inr (inr (save state')) else inl state'
  | inr (inl error) => inr (inl error)
  | inr (inr _) => inr (inl (PGS.InvalidAcceptance state.(PGS.runner_state)))
  end.

Definition token_normal (state : PGS.RunState N T) (NORMAL : SN.sn (SN.step_relation (PGS.run_step P)) state) : SN.sn (SN.step_relation token_step) state.
Proof.
  eapply SN.inverse_image_sn with (f := id); [ | exact NORMAL].
  intros state' state'' STEP. unfold SN.step_relation, token_step in STEP.
  destruct (PGS.run_step P state') as [state''' | [error | tau]] eqn: ACTION; try discriminate.
  destruct (shifted state' state'''); [discriminate | ]. now injection STEP as <-.
Defined.

Lemma error_extends (state : PGS.RunState N T) (t : T) (y : list T) (error : PGS.ParseError N T)
  (INPUT : state.(PGS.runner_input) = [t])
  (FAILURE : PGS.run_step P state = inr (inl error))
  : PGS.run_step P (replace_input state (t :: y)) = inr (inl error).
Proof.
  destruct state as [q stack x]. simpl in INPUT. subst x.
  unfold PGS.run_step, PGS.run_step_using, replace_input, resume, save, PGS.input_lookahead, maybe, B.maybe in *. simpl in *.
  destruct (PGS.action_at P q (of_T t)) as [[q' | A omega] | ]; simpl in *; try discriminate; try assumption.
  destruct (PGS.pop_count (length omega) q stack []) as [[[q' taus] stack'] | ]; [ | exact FAILURE].
  unfold id in *. destruct (Nat.eqb (PGS.goto_at P q' A) 0); [exact FAILURE | discriminate].
Qed.

Lemma token_step_reached (x : list T) (cp : checkpoint N T) (t : T) (state : PGS.RunState N T) (s : status)
  (REACHABLE : checkpoint_reachable P x cp)
  (PENDING : rtc (reduction P) (resume cp [t]) state)
  (RUN : SN.evaluates token_step state s)
  : reached (x ++ [t]) s.
Proof.
  induction RUN as [state s STOP | state state' s STEP REST IH].
  - unfold token_step in STOP. destruct (PGS.run_step P state) as [state' | [error | tau]] eqn: ACTION.
    + destruct (shifted state state') eqn: SHIFT; [ | discriminate]. injection STOP as <-.
      eapply checkpoint_after_shift; [exact REACHABLE | exact PENDING | exact ACTION | exact SHIFT].
    + injection STOP as <-. intros y. rewrite <- L.app_assoc. simpl.
      eapply SN.evaluates_before_steps; [apply REACHABLE | ].
      eapply SN.evaluates_before_steps with (x' := replace_input state (t :: y)).
      * apply reductions_run. change (rtc (reduction P) (replace_input (resume cp [t]) (t :: y)) (replace_input state (t :: y))).
        eapply reductions_transport; [exact PENDING | reflexivity].
      * apply SN.evaluates_stop. apply error_extends; [ | exact ACTION].
        exact (reductions_input P (resume cp [t]) state PENDING).
    + obtain INPUT with PENDING by reductions_input.
      rewrite PGS.parsing_accept_spec in ACTION. destruct ACTION. discriminate.
  - unfold token_step in STEP. destruct (PGS.run_step P state) as [state'' | [error | tau]] eqn: ACTION; try discriminate.
    destruct (shifted state state'') eqn: SHIFT; [discriminate | ]. injection STEP as <-.
    apply IH. eapply rtc_step; [exact PENDING | ]. econs; [exact ACTION | ].
    eapply not_shifted_same_input; [exact ACTION | exact SHIFT].
Qed.

Context (NORMAL : PGS.initial_termination P).

Definition next (x : list T) (s : status) (VALID : reached x s) (t : T) : status.
Proof.
  destruct s as [error | cp]; [exact (inl error) | ].
  exact (SN.run token_step (trial cp (of_T t)) (SN.sn_intro_deferred 50 (fun _ => token_normal _ (trial_normal P NORMAL x cp VALID (of_T t))))).
Defined.

Lemma next_reached (x : list T) (s : status) (VALID : reached x s) (t : T)
  : reached (x ++ [t]) (next x s VALID t).
Proof.
  destruct s as [error | cp].
  - intros y. rewrite <- L.app_assoc. apply VALID.
  - eapply token_step_reached with (cp := cp) (state := trial cp (of_T t)); [exact VALID | econs | apply SN.run_sound].
Qed.

Definition push (cur : cursor) (t : T) : cursor :=
  mk_cursor (cur.(prefix) ++ [t]) (next cur.(prefix) cur.(position) cur.(valid) t) (next_reached cur.(prefix) cur.(position) cur.(valid) t).

Definition finish_at (x : list T) (s : status) (VALID : reached x s) : PGS.ParseError N T + raw_parse_tree N T.
Proof.
  destruct s as [error | cp]; [exact (inl error) | ].
  exact (SN.run (PGS.run_step P) (resume cp []) (SN.sn_intro_deferred 50 (fun _ => trial_normal P NORMAL x cp VALID EOF))).
Defined.

Definition finish (cur : cursor) : PGS.ParseError N T + raw_parse_tree N T :=
  finish_at cur.(prefix) cur.(position) cur.(valid).

Lemma finish_evaluates (cur : cursor)
  : SN.evaluates (PGS.run_step P) (PGS.run_initial P cur.(prefix)) (finish cur).
Proof.
  destruct cur as [x [error | cp] VALID]; cbn [prefix].
  - rewrite <- L.app_nil_r with (l := x) at 1. apply VALID.
  - rewrite <- L.app_nil_r with (l := x) at 1. eapply SN.evaluates_before_steps; [apply VALID | apply SN.run_sound].
Qed.

End TOKEN.

End FrontendStream.

Module StreamingFrontend (Input : FrontendInput) (Artifacts : FrontendArtifacts Input) (Kinds : FrontendTokenKinds Input).

Module Tokens := TokenFrontend Input Artifacts Kinds.
Import Input.
Import Tokens.Core.Generator.Equality.
Import FrontendStream.
Import DoNotations.
#[local] Open Scope monad_scope.

#[local] Abbreviation P := Artifacts.parser_data.
#[local] Abbreviation NORMAL := Artifacts.parser_terminates.
#[local] Abbreviation State := (list Tokens.token * cursor P)%type.
#[local] Abbreviation Classifier := (State -> Tokens.Core.Lexeme -> option (list Tokens.token)).
#[local] Opaque PGS.run PGS.run_step Tokens.Core.parser Tokens.parser Tokens.Core.Generator.convert_using TokenTree.decorate.

Definition advance (s : State) (x : list Tokens.token) : State :=
  (fst s ++ x, L.fold_left (push P NORMAL) (Tokens.terminals x) (snd s)).

Definition replay (x : list Tokens.token) : State :=
  (x, L.fold_left (push P NORMAL) (Tokens.terminals x) (initial P)).

Corollary replay_app (x : list Tokens.token) (y : list Tokens.token)
  : replay (x ++ y) = advance (replay x) y.
Proof.
  unfold replay, advance, Tokens.terminals. simpl. now rewrite L.map_app, L.fold_left_app.
Qed.

Lemma pushes_prefix (x : list T) (cur : cursor P)
  : prefix P (L.fold_left (push P NORMAL) x cur) = prefix P cur ++ x.
Proof.
  revert cur. induction x as [ | t x IH]; intros cur; [now rewrite L.app_nil_r | ].
  simpl. rewrite IH. simpl. now rewrite <- L.app_assoc.
Qed.

Lemma finish_replay (x : list Tokens.token)
  : finish P NORMAL (snd (replay x)) = Tokens.Core.parser (Tokens.terminals x).
Proof.
  symmetry. rewrite Tokens.Core.parser_equiv, PGS.run_spec.
  pose proof (finish_evaluates P NORMAL (snd (replay x))) as RUN.
  unfold replay in RUN. cbn [snd] in RUN. now rewrite pushes_prefix in RUN.
Qed.

Definition complete (s : State) : PGS.ParseError N T + Tokens.tree := do
  'tau <- finish P NORMAL (snd s);
  maybe (inl (PGS.InvalidAcceptance P.(PGS.start_state))) inr (TokenTree.decorate Tokens.terminal tau (fst s)).

Theorem complete_replay (x : list Tokens.token)
  : complete (replay x) = Tokens.parser x.
Proof.
  unfold complete. rewrite finish_replay, <- Tokens.parser_erases.
  destruct (Tokens.parser x) as [error | tau] eqn: RUN; [reflexivity | ].
  obtain SAME with RUN by Tokens.parser_tokens.
  change (maybe (inl (@PGS.InvalidAcceptance N T P.(PGS.start_state))) inr (TokenTree.decorate Tokens.terminal (Tokens.erase tau) x) = inr tau).
  unfold Tokens.erase. unfold Tokens.tokens in SAME. rewrite <- SAME. now rewrite TokenTree.decorate_erase.
Qed.

Definition consume (classify' : Classifier) (s : option State) (lexeme : Tokens.Core.Lexeme) : option State := do
  's' <- s;
  fmap (advance s') (classify' s' lexeme).

Definition result (s : option (option State)) : Tokens.Failure + Tokens.tree :=
  match s with
  | None => inl Tokens.Core.Generator.LexicalFailure
  | Some None => inl Tokens.Core.Generator.ClassificationFailure
  | Some (Some s') => either (fun error => inl (Tokens.Core.Generator.SyntaxFailure error)) inr (complete s')
  end.

Definition run_using (classify' : Classifier) (cs : list ascii) : Tokens.Failure + Tokens.tree :=
  result (stream Artifacts.lexer_runtime_data (consume classify') cs (Some (replay []))).

Definition stateless (_ : State) : Tokens.Core.Lexeme -> option (list Tokens.token) :=
  Tokens.classify_token.

Definition run_stream : list ascii -> Tokens.Failure + Tokens.tree :=
  run_using stateless.

Corollary consume_rejected (classify' : Classifier) (lexemes : list Tokens.Core.Lexeme)
  : L.fold_left (consume classify') lexemes None = None.
Proof.
  induction lexemes as [ | lexeme lexemes IH]; [reflexivity | exact IH].
Qed.

Lemma consume_stateless (lexemes : list Tokens.Core.Lexeme) (x : list Tokens.token)
  : L.fold_left (consume stateless) lexemes (Some (replay x)) = option_map (fun y => replay (x ++ y)) (Tokens.convert lexemes).
Proof.
  revert x. induction lexemes as [ | lexeme lexemes IH]; intros x.
  - change (Some (replay x) = Some (replay (x ++ []))). now rewrite L.app_nil_r.
  - unfold Tokens.convert. rewrite Tokens.Core.Generator.convert_using_cons.
    cbn [L.fold_left consume bind B.option_isMonad maybe B.maybe]. unfold stateless at 2. destruct (Tokens.classify_token lexeme) as [y | ].
    + simpl fmap. rewrite <- replay_app, IH. unfold Tokens.convert.
      destruct (Tokens.Core.Generator.convert_using Tokens.classify_token lexemes) as [z | ]; [ | reflexivity].
      simpl. now rewrite L.app_assoc.
    + apply consume_rejected.
Qed.

Theorem run_stream_equiv (cs : list ascii)
  : run_stream cs = Tokens.run cs.
Proof.
  unfold run_stream, run_using, Tokens.run, Tokens.tokenize, Tokens.lexer, Tokens.Core.lexer.
  rewrite stream_fold. destruct (LGS.scan_runtime N_of_ascii Artifacts.lexer_runtime_data cs) as [lexemes | ]; [ | reflexivity].
  cbn [option_map]. rewrite consume_stateless. destruct (Tokens.convert lexemes) as [x | ]; [ | reflexivity].
  cbn [option_map result]. now rewrite complete_replay.
Qed.

End StreamingFrontend.

Module PGSDefault.

Section ROWS.

Context {N : Type} {T : Type} {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T} (G : CFG.t N T) (P : PGS.Parser N T).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation M := (LALR1.construct G).
#[local] Opaque PGS.build LALR1.construct LR0.construct.

(** A missing entry is safe to ignore only after excluding a nonassociative
    tie. A grammar-wide test makes this check independent of the LR(0)
    automaton at run time. Failure of the test disables speculation. *)
Definition untied (t : T_aug T) : bool :=
  match (G_aug G).(CFG.terminal_priority) t with
  | Some (p, CFG.NonAssoc) => L.forallb (fun rho => negb (Prelude.eqb ((G_aug G).(CFG.production_priority) rho) (Some p))) (production_rules (G_aug G))
  | _ => true
  end.

Definition no_ties : bool :=
  L.forallb untied (terminal_symbols (G_aug G)).

Theorem no_blocked (q : nat) (t : T_aug T)
  (BUILD : PGS.build G = inr P)
  (SAFE : no_ties = true)
  : ~ PGS.blocked G t (PGS.candidates G M q t).
Proof.
  intros [p q' a NONASSOC SHIFT TIED OTHER TIE TOP].
  rewrite PGS.candidates_spec in SHIFT, TIED. obtain (_ & TERMINAL) with SHIFT by PGS.candidate_inside.
  unfold no_ties in SAFE. rewrite L.forallb_forall in SAFE. obtain CHECK with TERMINAL by SAFE.
  unfold untied in CHECK. rewrite NONASSOC, L.forallb_forall in CHECK.
  destruct a as [q'' | A omega].
  - inv SHIFT. inv TIED. contradiction.
  - inv TIED. obtain (GOOD & _ & _) with BUILD by PGS.build_inr.
    obtain STATE with REDUCE by LR0.construct_reduce_source.
    obtain [_ _ _ _ _ _ RULES] with GOOD by LR0.construct_isGood.
    obtain (A' & EQ & RULE) with STATE REDUCE by RULES. injection EQ as <-.
    obtain NE with RULE by CHECK. rewrite negb_true_iff, eqb_neq in NE.
    unfold PGS.rank in TIE. rewrite NONASSOC in TIE.
    destruct ((G_aug G).(CFG.production_priority) (A, omega)) as [p' | ] eqn: RANK; [ | discriminate].
    injection TIE as EQ. apply NE. f_equal. lia.
Qed.

Definition same_reduction (A : N_aug N) (omega : list Sigma) (cell : T_aug T * option (PGS.action N T)) : bool :=
  match snd cell with
  | None => true
  | Some a => Prelude.eqb a (PGS.Reduce A omega)
  end.

Definition default_row (row : list (T_aug T * option (PGS.action N T))) : option (T_aug T * N_aug N * list Sigma) :=
  match L.find (fun cell => match snd cell with Some _ => true | None => false end) row with
  | Some (t, Some (PGS.Reduce A omega)) =>
    match (G_aug G).(CFG.production_priority) (A, omega) with
    | None => if L.forallb (same_reduction A omega) row then Some (t, A, omega) else None
    | Some _ => None
    end
  | _ => None
  end.

Definition predict (q : nat) : option (T_aug T * N_aug N * list Sigma) :=
  if no_ties then maybe None default_row (L.nth_error P.(PGS.action_rows) q) else None.

Lemma predict_spec (q : nat) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (DEFAULT : predict q = Some (t, A, omega))
  : no_ties = true /\ (G_aug G).(CFG.production_priority) (A, omega) = None /\ forall t' : T_aug T, forall a : PGS.action N T, PGS.action_at P q t' = Some a -> a = PGS.Reduce A omega.
Proof.
  unfold predict in DEFAULT. destruct no_ties eqn: SAFE; [ | discriminate].
  split; [reflexivity | ]. unfold PGS.action_at, PGS.lookup_action.
  destruct (L.nth_error P.(PGS.action_rows) q) as [row | ]; [ | discriminate].
  cbn [maybe B.maybe] in DEFAULT |- *. unfold default_row in DEFAULT.
  destruct (L.find _ row) as [[t' [[q' | A' omega'] | ]] | ] eqn: FOUND; try discriminate.
  destruct ((G_aug G).(CFG.production_priority) (A', omega')) as [p | ] eqn: ABSENT; [discriminate | ].
  destruct (L.forallb _ row) eqn: UNIFORM; [ | discriminate]. injection DEFAULT as -> -> ->.
  clear FOUND. split; [exact ABSENT | ]. intros t' a ACTION. rewrite L.forallb_forall in UNIFORM.
  destruct (L.find _ row) as [[t'' action] | ] eqn: CELL; [ | discriminate].
  obtain (MEMBER & _) with CELL by L.find_some. obtain SAME with MEMBER by UNIFORM.
  cbn [maybe B.maybe snd] in ACTION. subst action.
  unfold same_reduction in SAME. simpl in SAME. now rewrite eqb_eq in SAME.
Qed.

Theorem predict_candidate (q : nat) (t : T_aug T) (A : N_aug N) (omega : list Sigma) (t' : T_aug T) (a : PGS.action N T)
  (BUILD : PGS.build G = inr P)
  (DEFAULT : predict q = Some (t, A, omega))
  (CANDIDATE : PGS.candidate G M q t' a)
  : a = PGS.Reduce A omega.
Proof.
  obtain (SAFE & ABSENT & UNIFORM) with DEFAULT by predict_spec.
  rewrite <- PGS.candidates_spec in CANDIDATE.
  destruct (PGS.action_at P q t') as [a' | ] eqn: ACTION.
  - obtain EQ with ACTION by UNIFORM. subst a'.
    rewrite PGS.build_action in ACTION by exact BUILD. destruct ACTION as [MEMBER WINS].
    destruct (Prelude.eqb a (PGS.Reduce A omega)) eqn: SAME; [now rewrite eqb_eq in SAME | ].
    rewrite eqb_neq in SAME. obtain [k k' RANK _ _] with CANDIDATE SAME by WINS.
    unfold PGS.rank in RANK. rewrite ABSENT in RANK. discriminate.
  - rewrite PGS.build_no_action in ACTION by exact BUILD. destruct ACTION as [EMPTY | BLOCKED].
    + rewrite EMPTY in CANDIDATE. contradiction.
    + contradiction (no_blocked q t' BUILD SAFE BLOCKED).
Qed.

End ROWS.

Section DEFAULT.

Import DoNotations.
#[local] Open Scope monad_scope.

Context {N : Type} {T : Type} {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T} (G : CFG.t N T) (P : PGS.Parser N T).
#[local] Opaque predict PGS.action_at PGS.goto_at.

(** This computation has no input argument. It completes the pop, goto
    and tree construction before a client supplies the next terminal. *)
Definition speculate (cp : checkpoint N T) : option (checkpoint N T) := do
  '(_, A, omega) <- predict G P cp.(checkpoint_state);
  '(q, taus, stack) <- PGS.pop_trees omega cp.(checkpoint_state) cp.(checkpoint_stack) [];
  let q' := PGS.goto_at P q A;
  if Nat.eqb q' 0 then None else ret (mk_checkpoint q' ((q, PtNode A taus) :: stack)).

Lemma speculate_correct (cp : checkpoint N T) (cp' : checkpoint N T) (x : list T) (a : PGS.action N T)
  (SPECULATE : speculate cp = Some cp')
  (ACTION : PGS.action_at P cp.(checkpoint_state) (PGS.input_lookahead x) = Some a)
  : PGS.run_step P (resume cp x) = inl (resume cp' x).
Proof.
  unfold speculate in SPECULATE.
  destruct (predict G P cp.(checkpoint_state)) as [[[t A] omega] | ] eqn: DEFAULT; [ | discriminate].
  obtain (_ & _ & UNIFORM) with DEFAULT by predict_spec. obtain EQ with ACTION by UNIFORM. subst a.
  unfold PGS.run_step, PGS.run_step_using, resume. cbn [PGS.runner_state PGS.runner_stack PGS.runner_input].
  rewrite ACTION. cbn [option_map PGS.encode_action]. unfold id.
  cbn [bind B.option_isMonad maybe B.maybe] in SPECULATE. unfold PGS.pop_trees in SPECULATE.
  destruct (PGS.pop_count _ _ _ _) as [[[q taus] stack] | ]; [ | discriminate].
  cbn [bind B.option_isMonad maybe B.maybe] in SPECULATE. destruct (Nat.eqb (PGS.goto_at P q A) 0); [discriminate | ]. now injection SPECULATE as <-.
Qed.

End DEFAULT.

Section PREVIEW.

Context {N : Type} {T : Type} {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T} (G : CFG.t N T) (P : PGS.Parser N T).
#[local] Opaque PGS.action_at predict speculate.

(** Preview follows a common witness column. Stopping when that column
    disappears keeps the whole chain within one fixed-lookahead SN
    certificate. The client still owns the original checkpoint. *)
Definition preview_step (state : PGS.RunState N T) : PGS.RunState N T + checkpoint N T :=
  match speculate G P (save state) with
  | None => inr (save state)
  | Some cp' =>
    match PGS.action_at P state.(PGS.runner_state) (PGS.input_lookahead state.(PGS.runner_input)) with
    | None => inr (save state)
    | Some _ => inl (resume cp' state.(PGS.runner_input))
    end
  end.

Lemma preview_step_reduces (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (NEXT : preview_step state = inl state')
  : reduction P state state'.
Proof.
  unfold preview_step in NEXT. destruct (speculate G P (save state)) as [cp' | ] eqn: SPECULATE; [ | discriminate].
  destruct (PGS.action_at P _ _) as [a | ] eqn: ACTION; [ | discriminate].
  injection NEXT as <-. econs; [ | reflexivity].
  obtain STEP with SPECULATE ACTION by speculate_correct.
  now rewrite resume_save in STEP.
Qed.

Definition preview_normal (state : PGS.RunState N T) (NORMAL : SN.sn (SN.step_relation (PGS.run_step P)) state) : SN.sn (SN.step_relation preview_step) state.
Proof.
  eapply SN.inverse_image_sn with (f := id); [ | exact NORMAL].
  intros state' state'' NEXT. obtain [STEP SAME] with NEXT by preview_step_reduces. exact STEP.
Defined.

Definition preview_for (NORMAL : PGS.initial_termination P) (x : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P x cp) (t : T_aug T) : checkpoint N T :=
  SN.run preview_step (trial cp t) (SN.sn_intro_deferred 50 (fun _ => preview_normal _ (trial_normal P NORMAL x cp REACHABLE t))).

(** A single column can disappear halfway through the chain. Seek a
    witness that reaches a row with no more default reductions. Search
    stops at the first such column, without running the remaining trials. *)
Definition seek (cp : checkpoint N T) (probe : T_aug T -> checkpoint N T) : list (T_aug T) -> checkpoint N T :=
  fix go (z : list (T_aug T)) {struct z} : checkpoint N T :=
  match z with
  | [] => cp
  | t :: z' =>
    match PGS.action_at P cp.(checkpoint_state) t with
    | None => go z'
    | Some _ =>
      let cp' := probe t in
      match speculate G P cp' with
      | None => cp'
      | Some _ => go z'
      end
    end
  end.

Lemma seek_spec (cp : checkpoint N T) (probe : T_aug T -> checkpoint N T) (z : list (T_aug T))
  : seek cp probe z = cp \/ exists t, seek cp probe z = probe t /\ speculate G P (probe t) = None.
Proof.
  induction z as [ | t z IH]; [now left | ].
  cbn [seek]. destruct (PGS.action_at _ _ _); [ | exact IH].
  destruct (speculate G P (probe t)) eqn: STOP; [exact IH | ]. right. exists t. now split.
Qed.

Definition preview (NORMAL : PGS.initial_termination P) (x : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P x cp) : checkpoint N T :=
  match speculate G P cp with
  | None => cp
  | Some _ => seek cp (preview_for NORMAL x cp REACHABLE) (terminal_symbols (G_aug G))
  end.

Corollary preview_spec (NORMAL : PGS.initial_termination P) (x : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P x cp)
  : preview NORMAL x cp REACHABLE = cp \/ exists t, preview NORMAL x cp REACHABLE = preview_for NORMAL x cp REACHABLE t /\ speculate G P (preview_for NORMAL x cp REACHABLE t) = None.
Proof.
  unfold preview. destruct (speculate G P cp); [apply seek_spec | now left].
Qed.

Lemma preview_path (state : PGS.RunState N T) (cp : checkpoint N T)
  (RUN : SN.evaluates preview_step state cp)
  : rtc (reduction P) state (resume cp state.(PGS.runner_input)).
Proof.
  induction RUN as [state cp STOP | state state' cp STEP REST IH].
  - unfold preview_step in STOP. destruct (speculate _ _ _) as [cp' | ].
    + destruct (PGS.action_at _ _ _); [discriminate | ]. injection STOP as <-. rewrite resume_save. econs.
    + injection STOP as <-. rewrite resume_save. econs.
  - obtain REDUCE with STEP by preview_step_reduces. obtain INPUT with REDUCE by reduction_input.
    rewrite INPUT in IH. eapply rtc_cons; [exact REDUCE | exact IH].
Qed.

Theorem preview_reductions (NORMAL : PGS.initial_termination P) (x : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P x cp)
  : exists y : list T, rtc (reduction P) (resume cp y) (resume (preview NORMAL x cp REACHABLE) y).
Proof.
  obtain [-> | (t & -> & STOP)] with NORMAL REACHABLE by preview_spec.
  - exists []. econs.
  - exists (lookahead_input t). eapply preview_path with (state := trial cp t). apply SN.run_sound.
Qed.

Theorem preview_yield (NORMAL : PGS.initial_termination P) (x : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P x cp)
  (BUILD : PGS.build G = inr P)
  : yield (PGS.stack_forest (preview NORMAL x cp REACHABLE).(checkpoint_stack)) = L.map of_T x.
Proof.
  obtain (y & STEPS) with NORMAL REACHABLE by preview_reductions.
  assert (RUN : rtc (SN.step_relation (PGS.run_step P)) (PGS.run_initial P (x ++ y)) (resume (preview NORMAL x cp REACHABLE) y)).
  { eapply rtc_trans; [apply REACHABLE | now apply reductions_run]. }
  obtain [_ YIELD] with BUILD RUN by PGS.grammar_run_steps.
  rewrite L.map_app in YIELD. now apply L.app_inv_tail with (l := L.map of_T y).
Qed.

Lemma success_action (cp : checkpoint N T) (x : list T) (tau : raw_parse_tree N T)
  (RUN : SN.evaluates (PGS.run_step P) (resume cp x) (inr tau))
  : exists a, PGS.action_at P cp.(checkpoint_state) (PGS.input_lookahead x) = Some a.
Proof.
  destruct (PGS.action_at _ _ _) as [a | ] eqn: ACTION; [now exists a | ].
  assert (FAIL : PGS.run_step P (resume cp x) = inr (inl (PGS.UnexpectedToken cp.(checkpoint_state) (PGS.input_lookahead x)))).
  { unfold PGS.run_step, PGS.run_step_using, resume. cbn [PGS.runner_state PGS.runner_input]. now rewrite ACTION. }
  inv RUN; congruence.
Qed.

Lemma preview_transports (state : PGS.RunState N T) (cp : checkpoint N T) (x : list T) (tau : raw_parse_tree N T)
  (PREVIEW : SN.evaluates preview_step state cp)
  (RUN : SN.evaluates (PGS.run_step P) (resume (save state) x) (inr tau))
  : rtc (reduction P) (resume (save state) x) (resume cp x).
Proof.
  induction PREVIEW as [state cp STOP | state state' cp STEP REST IH].
  - unfold preview_step in STOP. destruct (speculate _ _ _) as [cp' | ].
    + destruct (PGS.action_at _ _ _); [discriminate | ]. injection STOP as <-. econs.
    + injection STOP as <-. econs.
  - unfold preview_step in STEP. destruct (speculate _ _ _) as [cp' | ] eqn: SPECULATE; [ | discriminate].
    destruct (PGS.action_at _ _ _); [ | discriminate]. injection STEP as <-.
    obtain (a' & ACTION) with RUN by success_action. obtain NEXT with SPECULATE ACTION by speculate_correct.
    eapply rtc_cons with (y := resume cp' x).
    + econs; [exact NEXT | reflexivity].
    + apply IH. eapply SN.evaluates_after_steps; [ | exact RUN]. eapply rtc_step; [econs | exact NEXT].
Qed.

(** Every event in a speculative preview is also an event in the
    accepting run, even when the actual lookahead differs from the witness. *)
Theorem preview_success (NORMAL : PGS.initial_termination P) (x : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P x cp) (y : list T) (tau : raw_parse_tree N T)
  (RUN : SN.evaluates (PGS.run_step P) (PGS.run_initial P (x ++ y)) (inr tau))
  : rtc (reduction P) (resume cp y) (resume (preview NORMAL x cp REACHABLE) y).
Proof.
  obtain [-> | (t & -> & STOP)] with NORMAL REACHABLE by preview_spec; [econs | ].
  eapply preview_transports with (state := trial cp t) (tau := tau); [apply SN.run_sound | ].
  eapply SN.evaluates_after_steps; [apply REACHABLE | exact RUN].
Qed.

Lemma seek_complete (cp : checkpoint N T) (probe : T_aug T -> checkpoint N T) (z : list (T_aug T)) (t : T_aug T) (a : PGS.action N T)
  (IN : L.In t z)
  (ACTION : PGS.action_at P cp.(checkpoint_state) t = Some a)
  (STOP : speculate G P (probe t) = None)
  : speculate G P (seek cp probe z) = None.
Proof.
  induction z as [ | t' z IH]; [contradiction | ].
  cbn [seek]. destruct IN as [-> | IN].
  - now rewrite ACTION, STOP.
  - destruct (PGS.action_at P cp.(checkpoint_state) t'); [ | now apply IH].
    destruct (speculate G P (probe t')) eqn: FINISH; [now apply IH | exact FINISH].
Qed.

Lemma preview_final (state : PGS.RunState N T) (cp : checkpoint N T) (y : list T) (tau : raw_parse_tree N T)
  (LOOK : PGS.input_lookahead state.(PGS.runner_input) = PGS.input_lookahead y)
  (PREVIEW : SN.evaluates preview_step state cp)
  (RUN : SN.evaluates (PGS.run_step P) (resume (save state) y) (inr tau))
  : speculate G P cp = None.
Proof.
  induction PREVIEW as [state cp STOP | state state' cp STEP REST IH].
  - obtain (a & ACTION) with RUN by success_action.
    unfold preview_step in STOP. destruct (speculate G P (save state)) as [cp' | ] eqn: SPECULATE.
    + cbn [save checkpoint_state] in ACTION. rewrite LOOK, ACTION in STOP. discriminate.
    + now injection STOP as <-.
  - unfold preview_step in STEP. destruct (speculate _ _ _) as [cp' | ] eqn: SPECULATE; [ | discriminate].
    destruct (PGS.action_at _ _ _); [ | discriminate]. injection STEP as <-.
    obtain (a' & ACTION) with RUN by success_action. obtain NEXT with SPECULATE ACTION by speculate_correct.
    apply IH; [exact LOOK | ]. eapply SN.evaluates_after_steps; [ | exact RUN]. eapply rtc_step; [econs | exact NEXT].
Qed.

(** The next terminal of a successful parse is itself a witness. Thus a
    successful preview always exhausts the eligible default reductions. *)
Theorem preview_complete (NORMAL : PGS.initial_termination P) (x : list T) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P x cp) (y : list T) (tau : raw_parse_tree N T)
  (BUILD : PGS.build G = inr P)
  (RUN : SN.evaluates (PGS.run_step P) (PGS.run_initial P (x ++ y)) (inr tau))
  : speculate G P (preview NORMAL x cp REACHABLE) = None.
Proof.
  unfold preview. destruct (speculate G P cp) eqn: SPECULATE; [ | exact SPECULATE].
  pose proof (REACHABLE y) as STEPS. obtain REST with STEPS RUN by SN.evaluates_after_steps.
  obtain (a & ACTION) with REST by success_action.
  eapply seek_complete; [ | exact ACTION | ].
  - rewrite PGS.build_action in ACTION by exact BUILD. destruct ACTION as [IN _].
    rewrite PGS.candidates_spec in IN. obtain (_ & TERMINAL) with IN by PGS.candidate_inside. exact TERMINAL.
  - eapply preview_final with (state := trial cp (PGS.input_lookahead y)) (y := y) (tau := tau).
    + destruct y; reflexivity.
    + apply SN.run_sound.
    + exact REST.
Qed.

End PREVIEW.

Section EVENTS.

Context {N : Type} {T : Type}.

(** A leaf names a shift, and a node names the reduction which built it.
    Keeping the subtree itself records the arguments passed to a hook. *)
Fixpoint events (tau : raw_parse_tree N T) : list (raw_parse_tree N T) :=
  match tau with
  | PtLeaf _ => [tau]
  | PtNode _ taus => L.concat (L.map events taus) ++ [tau]
  end.

Definition forest_events (taus : raw_parse_forest N T) : list (raw_parse_tree N T) :=
  L.concat (L.map events taus).

Definition stack_events (state : PGS.RunState N T) : list (raw_parse_tree N T) :=
  forest_events (PGS.stack_forest state.(PGS.runner_stack)).

Lemma pop_forest (omega : list (N_aug N + T_aug T)) (q : nat) (stack : list (nat * raw_parse_tree N T)) (q' : nat) (taus : raw_parse_forest N T) (stack' : list (nat * raw_parse_tree N T))
  (POP : PGS.stack_pop omega q stack q' taus stack')
  : PGS.stack_forest stack = PGS.stack_forest stack' ++ taus.
Proof.
  induction POP as [q stack | X omega q q' tau stack q'' taus stack' POP IH].
  - now rewrite L.app_nil_r.
  - now rewrite PGS.stack_forest_cons, IH, L.app_assoc.
Qed.

Context {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T} (P : PGS.Parser N T).

Lemma single_event (state : PGS.RunState N T) (state' : PGS.RunState N T)
  (STEP : PGS.run_step P state = inl state')
  : exists tau, stack_events state' = stack_events state ++ [tau].
Proof.
  rewrite PGS.parsing_step_spec in STEP.
  destruct STEP as [q stack t x q' ACTION | q stack x A omega q' taus stack' q'' ACTION POP GOTO NONZERO].
  - exists (PtLeaf (of_T t)). unfold stack_events, forest_events. cbn [PGS.runner_stack].
    now rewrite PGS.stack_forest_cons, L.map_app, L.concat_app.
  - exists (PtNode A taus). unfold stack_events, forest_events. cbn [PGS.runner_stack].
    obtain FOREST with POP by pop_forest. rewrite PGS.stack_forest_cons, FOREST, !L.map_app, !L.concat_app.
    cbn [L.map L.concat events]. now rewrite L.app_nil_r, L.app_assoc.
Qed.

Lemma postorder_prefix (state : PGS.RunState N T) (tau : raw_parse_tree N T)
  (RUN : SN.evaluates (PGS.run_step P) state (inr tau))
  : exists taus, events tau = stack_events state ++ taus.
Proof.
  remember (inr tau) as result eqn: ACCEPT.
  induction RUN as [state result STOP | state state' result STEP REST IH].
  - subst result. rewrite PGS.parsing_accept_spec in STOP. destruct STOP.
    exists []. unfold stack_events, forest_events. simpl. now rewrite !L.app_nil_r.
  - obtain (tau' & EQ) with STEP by single_event. obtain (taus & EVENTS) with ACCEPT by IH.
    exists (tau' :: taus). now rewrite EVENTS, EQ, <- L.app_assoc.
Qed.

End EVENTS.

End PGSDefault.

Module Type FeedbackInput (Input : FrontendInput).

Import Input.

Parameter Ctx : Type.
Parameter ctx0 : Ctx.
Parameter classify_in : Ctx -> nat * list ascii -> option (list T).
Parameter on_shift : Ctx -> Token.t T -> Ctx.
Parameter on_reduce : Ctx -> N_aug N -> list (TokenTree.t N (Token.t T)) -> Ctx.

End FeedbackInput.

Module FeedbackFrontend (Input : FrontendInput) (Artifacts : FrontendArtifacts Input) (Hooks : FeedbackInput Input).

Import Input.
Import Hooks.

Module Kinds <: FrontendTokenKinds Input.

Definition t : Type :=
  T.

Definition of_terminal : T -> t :=
  id.

Definition to_terminal : t -> T :=
  id.

Corollary to_of_terminal (t' : T)
  : to_terminal (of_terminal t') = t'.
Proof.
  reflexivity.
Qed.

End Kinds.

Module Stream := StreamingFrontend Input Artifacts Kinds.
Import Stream.Tokens.Core.Generator.Equality.
Import FrontendStream.

#[local] Abbreviation P := Artifacts.parser_data.
#[local] Abbreviation NORMAL := Artifacts.parser_terminates.
#[local] Abbreviation State := (list (Token.t T) * cursor P)%type.

Definition tree : Type :=
  TokenTree.t N (Token.t T).

Definition Failure : Type :=
  Stream.Tokens.Failure.

Fixpoint visit (tau : tree) (ctx : Ctx) {struct tau} : Ctx :=
  match tau with
  | TokenTree.Leaf token => on_shift ctx token
  | TokenTree.Node A taus => on_reduce (L.fold_left (fun ctx' => fun tau' => visit tau' ctx') taus ctx) A taus
  end.

(** The stack is stored in reverse order. The synthetic root is only a
    delimiter for decoration and never generates a reduction event. *)
Definition forest (cp : checkpoint N T) : raw_parse_tree N T :=
  PtNode start_symbol' (L.rev (L.map snd cp.(checkpoint_stack))).

Definition payload_stack (x : list (Token.t T)) (cp : checkpoint N T) : option tree :=
  TokenTree.decorate Token.kind (forest cp) x.

Definition fold_stack (x : list (Token.t T)) (cp : checkpoint N T) : Ctx :=
  match payload_stack x cp with
  | Some (TokenTree.Node _ taus) => L.fold_left (fun ctx => fun tau => visit tau ctx) taus ctx0
  | _ => ctx0
  end.

Definition context_at (x : list (Token.t T)) (cur : cursor P) : Ctx.
Proof.
  destruct cur as [y [error | cp] VALID]; [exact ctx0 | ].
  exact (fold_stack x (PGSDefault.preview grammar P NORMAL y cp VALID)).
Defined.

Definition classify_token (ctx : Ctx) (lexeme : nat * list ascii) : option (list (Token.t T)) :=
  fmap (L.map (fun t => Token.mk t (string_of_list_ascii (snd lexeme)))) (classify_in ctx lexeme).

Definition classify_at (s : State) : nat * list ascii -> option (list (Token.t T)) :=
  classify_token (context_at (fst s) (snd s)).

Definition run_feedback : list ascii -> Failure + tree :=
  Stream.run_using classify_at.

Definition run_string (source : string) : Failure + tree :=
  run_feedback (list_ascii_of_string source).

Section SPECIFICATION.

#[local] Opaque Stream.Tokens.Core.parser Stream.Tokens.parser Stream.complete Stream.replay Stream.advance context_at.

(** Project the first k leaves, replay just these shifts and the required
    reductions, then fold the postorder events of the pending trees.
    The spelling and kind of the next token are deliberately unavailable.
    A skipped lexeme therefore observes the same context as its successor. *)
Definition fetch_context (tau : tree) (k : nat) : Ctx :=
  let x := L.firstn k (TokenTree.tokens tau) in context_at x (snd (Stream.replay x)).

Inductive classified (tau : tree) : list (Token.t T) -> list (nat * list ascii) -> Prop :=
  | classified_nil (x : list (Token.t T))
    (ALL : TokenTree.tokens tau = x)
    : classified tau x []
  | classified_cons (x : list (Token.t T)) (y : list (Token.t T)) (lexeme : nat * list ascii) (lexemes : list (nat * list ascii))
    (CLASSIFY : classify_token (fetch_context tau (length x)) lexeme = Some y)
    (REST : classified tau (x ++ y) lexemes)
    : classified tau x (lexeme :: lexemes).

Variant consistent (cs : list ascii) (tau : tree) : Prop :=
  | consistent_intro (lexemes : list (nat * list ascii))
    (LEXES : LGS.lexes rules cs lexemes)
    (CONTEXT : classified tau [] lexemes)
    (SELECTED : AdvancedPGS.selected_parse_tree grammar (L.map Token.kind (TokenTree.tokens tau)) (TokenTree.erase Token.kind tau)).

Corollary replay_payloads (x : list (Token.t T))
  : fst (Stream.replay x) = x.
Proof.
  reflexivity.
Qed.

Lemma classified_prefix (tau : tree) (x : list (Token.t T)) (lexemes : list (nat * list ascii))
  (CLASSIFIED : classified tau x lexemes)
  : exists y, TokenTree.tokens tau = x ++ y.
Proof.
  induction CLASSIFIED as [x ALL | x y lexeme lexemes CLASSIFY REST IH].
  - exists []. now rewrite L.app_nil_r.
  - destruct IH as (z & EQ). exists (y ++ z). now rewrite L.app_assoc.
Qed.

Lemma fetch_prefix (tau : tree) (x : list (Token.t T)) (y : list (Token.t T))
  (TOKENS : TokenTree.tokens tau = x ++ y)
  : classify_token (fetch_context tau (length x)) = classify_at (Stream.replay x).
Proof.
  unfold fetch_context, classify_at. rewrite TOKENS, L.firstn_app, L.firstn_all, Nat.sub_diag, replay_payloads.
  simpl. now rewrite L.app_nil_r.
Qed.

Lemma consumed_payloads (x : list (Token.t T)) (lexemes : list (nat * list ascii)) (s : State)
  (OK : L.fold_left (Stream.consume classify_at) lexemes (Some (Stream.replay x)) = Some s)
  : exists y, s = Stream.replay (x ++ y).
Proof.
  revert x OK. induction lexemes as [ | lexeme lexemes IH]; intros x OK.
  - exists []. rewrite L.app_nil_r. now injection OK.
  - cbn [L.fold_left Stream.consume bind B.option_isMonad maybe B.maybe] in OK.
    destruct (classify_at (Stream.replay x) lexeme) as [y | ] eqn: CLASSIFY.
    + simpl fmap in OK. rewrite <- Stream.replay_app in OK.
      obtain (z & EQ) with OK by IH. exists (y ++ z). now rewrite L.app_assoc.
    + simpl fmap in OK. rewrite Stream.consume_rejected in OK. discriminate.
Qed.

Lemma consumed_iff (tau : tree) (x : list (Token.t T)) (lexemes : list (nat * list ascii))
  : L.fold_left (Stream.consume classify_at) lexemes (Some (Stream.replay x)) = Some (Stream.replay (TokenTree.tokens tau)) <-> classified tau x lexemes.
Proof.
  split.
  - revert x. induction lexemes as [ | lexeme lexemes IH]; intros x OK.
    + cbn [L.fold_left] in OK. injection OK as EQ. apply classified_nil. symmetry. exact EQ.
    + obtain (y & EQ) with OK by consumed_payloads.
      assert (TOKENS : TokenTree.tokens tau = x ++ y).
      { now rewrite <- replay_payloads with (x := TokenTree.tokens tau), EQ, replay_payloads. }
      cbn [L.fold_left Stream.consume bind B.option_isMonad maybe B.maybe] in OK.
      rewrite <- fetch_prefix with (tau := tau) (y := y) in OK by exact TOKENS.
      destruct (classify_token _ lexeme) as [z | ] eqn: CLASSIFY.
      * simpl fmap in OK. rewrite <- Stream.replay_app in OK.
        eapply classified_cons; [exact CLASSIFY | now apply IH].
      * simpl fmap in OK. rewrite Stream.consume_rejected in OK. discriminate.
  - intros CLASSIFIED. induction CLASSIFIED as [x ALL | x y lexeme lexemes CLASSIFY REST IH].
    + now rewrite ALL.
    + obtain (z & TOKENS) with REST by classified_prefix. rewrite <- L.app_assoc in TOKENS.
      rewrite fetch_prefix with (y := y ++ z) in CLASSIFY by exact TOKENS.
      cbn [L.fold_left Stream.consume bind B.option_isMonad maybe B.maybe]. rewrite CLASSIFY. simpl fmap.
      now rewrite <- Stream.replay_app.
Qed.

Corollary replay_selected (x : list (Token.t T)) (tau : tree)
  : Stream.complete (Stream.replay x) = inr tau <-> AdvancedPGS.selected_parse_tree grammar (L.map Token.kind x) (TokenTree.erase Token.kind tau) /\ TokenTree.tokens tau = x.
Proof.
  rewrite Stream.complete_replay, Stream.Tokens.parser_correct, Stream.Tokens.Core.parser_selected_iff. reflexivity.
Qed.

(** Classification and parsing of a given lexeme list from the initial
    state, as performed after lexing. *)
Lemma result_fold_iff (lexemes : list (nat * list ascii)) (tau : tree)
  : Stream.result (Some (L.fold_left (Stream.consume classify_at) lexemes (Some (Stream.replay [])))) = inr tau <-> classified tau [] lexemes /\ AdvancedPGS.selected_parse_tree grammar (L.map Token.kind (TokenTree.tokens tau)) (TokenTree.erase Token.kind tau).
Proof.
  rewrite <- consumed_iff. split.
  - destruct (L.fold_left _ _ _) as [s | ] eqn: OK; [ | discriminate].
    obtain (x & EQ) with OK by consumed_payloads. cbn [L.app] in EQ. subst s.
    cbn [Stream.result]. destruct (Stream.complete (Stream.replay x)) as [error | tau'] eqn: PARSER; [discriminate | ].
    intros TREE. injection TREE as <-. rewrite replay_selected in PARSER.
    destruct PARSER as (SELECTED & <-). now split.
  - intros (EQ & SELECTED). transitivity (Stream.result (Some (Some (Stream.replay (TokenTree.tokens tau))))).
    + now f_equal; f_equal.
    + cbn [Stream.result].
      assert (RUN : Stream.complete (Stream.replay (TokenTree.tokens tau)) = inr tau) by now rewrite replay_selected.
      now rewrite RUN.
Qed.

Theorem run_feedback_correct (cs : list ascii) (tau : tree)
  : run_feedback cs = inr tau <-> consistent cs tau.
Proof.
  unfold run_feedback, Stream.run_using. rewrite stream_fold.
  fold (Stream.Tokens.Core.lexer cs).
  split.
  - destruct (Stream.Tokens.Core.lexer cs) as [lexemes | ] eqn: LEXER; [ | discriminate].
    cbn [option_map]. rewrite result_fold_iff. intros (CONTEXT & SELECTED).
    eapply consistent_intro with (lexemes := lexemes); [ | exact CONTEXT | exact SELECTED].
    now rewrite <- Stream.Tokens.Core.lexer_correct.
  - intros [lexemes LEXES CONTEXT SELECTED].
    rewrite <- Stream.Tokens.Core.lexer_correct in LEXES.
    rewrite LEXES. cbn [option_map]. rewrite result_fold_iff. now split.
Qed.

Theorem run_feedback_failure_iff (cs : list ascii)
  : (exists error, run_feedback cs = inl error) <-> ~ (exists tau, consistent cs tau).
Proof.
  split.
  - intros (error & FAILURE) (tau & TREE). rewrite <- run_feedback_correct in TREE. congruence.
  - intros NONE. destruct (run_feedback cs) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. now rewrite <- run_feedback_correct.
Qed.

Corollary consistent_unique (cs : list ascii) (tau : tree) (tau' : tree)
  (VALID : consistent cs tau)
  (VALID' : consistent cs tau')
  : tau = tau'.
Proof.
  rewrite <- run_feedback_correct in VALID, VALID'. congruence.
Qed.

(** A successful preview always has a payload for every leaf. The
    empty-context fallback of [fold_stack] cannot occur here. *)
Lemma preview_payloads (x : list (Token.t T)) (cp : checkpoint N T) (REACHABLE : checkpoint_reachable P (L.map Token.kind x) cp)
  : exists taus : list tree, payload_stack x (PGSDefault.preview grammar P NORMAL (L.map Token.kind x) cp REACHABLE) = Some (TokenTree.Node start_symbol' taus).
Proof.
  pose proof (PGSDefault.preview_yield grammar P NORMAL (L.map Token.kind x) cp REACHABLE Artifacts.parser_generated) as YIELD.
  rewrite L.map_map in YIELD.
  assert (DECORABLE : exists tau : tree, payload_stack x (PGSDefault.preview grammar P NORMAL (L.map Token.kind x) cp REACHABLE) = Some tau).
  { unfold payload_stack. apply TokenTree.decorate_complete. exact YIELD. }
  destruct DECORABLE as ([token | A taus] & OK); unfold payload_stack in OK.
  - obtain (EQ & _) with OK by TokenTree.decorate_sound. discriminate.
  - obtain (EQ & _) with OK by TokenTree.decorate_sound. injection EQ as -> _. now exists taus.
Qed.

(** Witness the fetch by an actual prefix of the accepting run. CHECKPOINT
    precedes the speculative chain. DEFAULTS performs no shifts. The roots
    of the pending forest form an LR(0) path, and EVENTS is a prefix of the
    postorder traversal of the selected tree. *)
Variant fetch_witness (tau : tree) (x : list (Token.t T)) (y : list (Token.t T)) (ctx : Ctx) : Prop :=
  | fetch_witness_intro (cp : checkpoint N T) (cp' : checkpoint N T) (taus : list tree) (taus' : raw_parse_forest N T)
    (CHECKPOINT : checkpoint_reachable P (L.map Token.kind x) cp)
    (PREVIEW : cp' = PGSDefault.preview grammar P NORMAL (L.map Token.kind x) cp CHECKPOINT)
    (DEFAULTS : rtc (reduction P) (resume cp (L.map Token.kind y)) (resume cp' (L.map Token.kind y)))
    (EXHAUSTED : PGSDefault.speculate grammar P cp' = None)
    (PATH : LR0.reaches (LR0.construct grammar) cp'.(checkpoint_state) (forest_roots (PGS.stack_forest cp'.(checkpoint_stack))) (LR0.construct grammar).(LR0.start_state))
    (ERASE : L.map (TokenTree.erase Token.kind) taus = PGS.stack_forest cp'.(checkpoint_stack))
    (PAYLOADS : TokenTree.tokens (TokenTree.Node start_symbol' taus) = x)
    (EVENTS : PGSDefault.events (TokenTree.erase Token.kind tau) = PGSDefault.forest_events (L.map (TokenTree.erase Token.kind) taus) ++ taus')
    (FOLD : ctx = L.fold_left (fun ctx' => fun tau' => visit tau' ctx') taus ctx0).

End SPECIFICATION.

Lemma context_witness (tau : tree) (x : list (Token.t T)) (y : list (Token.t T)) (cur : cursor P)
  (PREFIX : prefix P cur = L.map Token.kind x)
  (RUN : SN.evaluates (PGS.run_step P) (PGS.run_initial P (L.map Token.kind x ++ L.map Token.kind y)) (inr (TokenTree.erase Token.kind tau)))
  : fetch_witness tau x y (context_at x cur).
Proof.
  destruct cur as [z [error | cp] VALID]; cbn [prefix] in PREFIX; subst z.
  - pose proof (VALID (L.map Token.kind y)) as FAILURE.
    obtain EQ with RUN FAILURE by SN.evaluates_deterministic. discriminate.
  - set (cp' := PGSDefault.preview grammar P NORMAL (L.map Token.kind x) cp VALID).
    pose proof (PGSDefault.preview_success grammar P NORMAL _ cp VALID _ _ RUN) as DEFAULTS.
    assert (STEPS : rtc (SN.step_relation (PGS.run_step P)) (PGS.run_initial P (L.map Token.kind x ++ L.map Token.kind y)) (resume cp' (L.map Token.kind y))).
    { eapply rtc_trans; [apply VALID | now apply reductions_run]. }
    obtain REST with STEPS RUN by SN.evaluates_after_steps.
    obtain (taus' & EVENTS) with REST by PGSDefault.postorder_prefix.
    pose proof Artifacts.parser_generated as BUILD. obtain (GOOD & _ & _) with BUILD by PGS.build_inr.
    obtain [STACK _] with BUILD STEPS by PGS.grammar_run_steps.
    obtain (taus & OK) with VALID by preview_payloads.
    assert (DECORATE : TokenTree.decorate Token.kind (forest cp') x = Some (TokenTree.Node start_symbol' taus)) by exact OK.
    obtain (ERASE & PAYLOADS) with DECORATE by TokenTree.decorate_sound. injection ERASE as ERASE.
    eapply fetch_witness_intro with (cp := cp) (cp' := cp') (taus := taus) (taus' := taus') (CHECKPOINT := VALID); try assumption; [reflexivity | | | | ].
    + eapply PGSDefault.preview_complete; [exact BUILD | exact RUN].
    + eapply PGS.grammar_stack_path; [exact GOOD | exact STACK].
    + rewrite ERASE. exact EVENTS.
    + cbn [context_at fold_stack]. unfold fold_stack. now rewrite OK.
Qed.

Theorem fetch_context_postorder (tau : tree) (k : nat)
  (SELECTED : AdvancedPGS.selected_parse_tree grammar (L.map Token.kind (TokenTree.tokens tau)) (TokenTree.erase Token.kind tau))
  : fetch_witness tau (L.firstn k (TokenTree.tokens tau)) (L.skipn k (TokenTree.tokens tau)) (fetch_context tau k).
Proof.
  unfold fetch_context. apply context_witness.
  - unfold Stream.replay. cbn [snd]. rewrite Stream.pushes_prefix. reflexivity.
  - rewrite <- L.map_app, L.firstn_skipn.
    rewrite <- Stream.Tokens.Core.parser_selected_iff in SELECTED.
    rewrite Stream.Tokens.Core.parser_equiv, PGS.run_spec in SELECTED. exact SELECTED.
Qed.

Section STATELESS.

Context (STATELESS : forall ctx : Ctx, forall lexeme : nat * list ascii, classify_in ctx lexeme = Input.classify lexeme).

Lemma consume_stateless (s : option State) (lexeme : nat * list ascii)
  : Stream.consume classify_at s lexeme = Stream.consume Stream.stateless s lexeme.
Proof.
  destruct s as [s | ]; [ | reflexivity].
  unfold Stream.consume, classify_at, classify_token, Stream.stateless, Stream.Tokens.classify_token.
  cbn [bind B.option_isMonad maybe B.maybe]. rewrite STATELESS. destruct (Input.classify lexeme); reflexivity.
Qed.

Lemma fold_stateless (lexemes : list Stream.Tokens.Core.Lexeme) (s : option (list Stream.Tokens.token * cursor P))
  : L.fold_left (Stream.consume classify_at) lexemes s = L.fold_left (Stream.consume Stream.stateless) lexemes s.
Proof.
  revert s. induction lexemes as [ | lexeme lexemes IH]; intros s; [reflexivity | ].
  cbn [L.fold_left]. rewrite consume_stateless. apply IH.
Qed.

Theorem run_feedback_stateless (cs : list ascii)
  : run_feedback cs = Stream.Tokens.run cs.
Proof.
  rewrite <- Stream.run_stream_equiv. unfold run_feedback, Stream.run_stream, Stream.run_using.
  rewrite !stream_fold. destruct (LGS.scan_runtime _ _ _) as [lexemes | ]; [ | reflexivity].
  cbn [option_map]. now rewrite fold_stateless.
Qed.

End STATELESS.

End FeedbackFrontend.
