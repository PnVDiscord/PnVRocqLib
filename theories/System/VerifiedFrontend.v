Require Export Stdlib.Strings.Ascii.
Require Export Stdlib.Strings.String.
Require Export PnV.Prelude.Prelude.
Require Export PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Export PnV.Data.HsOrd.
Require Export PnV.Data.SymbolDictionary.
Require Export PnV.System.TokenTree.
Require Export PnV.Control.Regex.
Require Export PnV.Control.CFGrammar.
Require Export PnV.Control.Traverse.
Require Export PnV.Data.Automata.
Require Export PnV.System.LGS.
Require Export PnV.System.PGS.
Require Export PnV.System.AdvancedPGS.

Module Type LexerBackend.

Parameter Rule : Type.
Parameter Runtime : Type.
Parameter prepare : list Rule -> option Runtime.
Parameter scan : Runtime -> list ascii -> option (list (nat * list ascii)).
Parameter lexes : list Rule -> list ascii -> list (nat * list ascii) -> Prop.
Parameter scan_correct : forall rules : list Rule, forall r : Runtime, forall cs : list ascii, forall ts : list (nat * list ascii), prepare rules = Some r -> (scan r cs = Some ts <-> lexes rules cs ts).
Parameter scan_rejects : forall rules : list Rule, forall r : Runtime, forall cs : list ascii, prepare rules = Some r -> (scan r cs = None <-> (forall ts : list (nat * list ascii), ~ lexes rules cs ts)).
Parameter lexes_consumes : forall rules : list Rule, forall cs : list ascii, forall ts : list (nat * list ascii), lexes rules cs ts -> L.concat (L.map snd ts) = cs.
Parameter lexes_functional : forall rules : list Rule, forall cs : list ascii, forall ts : list (nat * list ascii), forall ts' : list (nat * list ascii), lexes rules cs ts -> lexes rules cs ts' -> ts = ts'.

End LexerBackend.

Module Type CompilableBackend.

Include LexerBackend.

Parameter Table : Type.
Parameter Compiled : Type.
Parameter reference : Table -> Runtime.
Parameter compile : Table -> Compiled.
Parameter run : Compiled -> list ascii -> option (list (nat * list ascii)).
Parameter run_spec : forall table : Table, forall data : Compiled, forall cs : list ascii, compile table = data -> run data cs = scan (reference table) cs.

End CompilableBackend.

(** A backend that already prepares an executable scanner needs no
    additional compilation step. *)
Module PreparedBackend (Backend : LexerBackend) <: CompilableBackend.

Include Backend.

Definition Table : Type :=
  Runtime.

Definition Compiled : Type :=
  Runtime.

Definition reference : Table -> Runtime :=
  id.

Definition compile : Table -> Compiled :=
  id.

Definition run : Compiled -> list ascii -> option (list (nat * list ascii)) :=
  scan.

Corollary run_spec (table : Table) (data : Compiled) (cs : list ascii)
  (COMPILED : compile table = data)
  : run data cs = scan (reference table) cs.
Proof.
  now subst data.
Qed.

End PreparedBackend.

Module PlainScanner <: LexerBackend.

#[local] Opaque LGS.prepare LGS.scan_all.

Definition Rule : Type :=
  regex ascii.

Definition Runtime : Type :=
  DFA.t nat ascii.

Definition prepare : list Rule -> option Runtime :=
  LGS.prepare_ascii.

Definition scan : Runtime -> list ascii -> option (list (nat * list ascii)) :=
  LGS.scan_all.

Definition lexes : list Rule -> list ascii -> list (nat * list ascii) -> Prop :=
  LGS.lexes.

Corollary scan_correct (rules : list Rule) (r : Runtime) (cs : list ascii) (ts : list (nat * list ascii))
  (PREPARED : prepare rules = Some r)
  : scan r cs = Some ts <-> lexes rules cs ts.
Proof.
  exact (@LGS.scan_all_correct ascii LGS.ascii_hasEqDec LGS.ascii_alphabet rules r LGS.ascii_alphabet_complete PREPARED cs ts).
Qed.

Corollary scan_rejects (rules : list Rule) (r : Runtime) (cs : list ascii)
  (PREPARED : prepare rules = Some r)
  : scan r cs = None <-> (forall ts, ~ lexes rules cs ts).
Proof.
  exact (@LGS.scan_all_rejects ascii LGS.ascii_hasEqDec LGS.ascii_alphabet rules r LGS.ascii_alphabet_complete PREPARED cs).
Qed.

Corollary lexes_consumes (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  exact (LGS.lexes_consumes rules cs ts LEXES).
Qed.

Corollary lexes_functional (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii)) (ts' : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  (LEXES' : lexes rules cs ts')
  : ts = ts'.
Proof.
  exact (LGS.lexes_functional rules cs ts ts' LEXES LEXES').
Qed.

Definition Table : Type :=
  DFA.Table ascii.

Definition Compiled : Type :=
  DFA.RuntimeTable.

Definition reference : Table -> Runtime :=
  DFA.table_to_dfa.

Definition compile : Table -> Compiled :=
  DFA.compile_runtime N_of_ascii.

End PlainScanner.

Module PlainBackend <: CompilableBackend.

Include PlainScanner.

Definition run : Compiled -> list ascii -> option (list (nat * list ascii)) :=
  LGS.scan_runtime N_of_ascii.

Corollary run_spec (table : Table) (data : Compiled) (cs : list ascii)
  (COMPILED : compile table = data)
  : run data cs = scan (reference table) cs.
Proof.
  exact (LGS.scan_runtime_spec N_of_ascii table data cs LGS.ascii_encode_injective COMPILED).
Qed.

End PlainBackend.

(** Input supplies the grammar and classification policy. The separate
    rule argument lets a client reuse both with a different lexer. *)
Module Type FrontendRules (Backend : LexerBackend).

Parameter rules : list Backend.Rule.

End FrontendRules.

Variant FrontendFailure (N : Type) (T : Type) : Type :=
  | LexicalFailure
  | ClassificationFailure
  | SyntaxFailure (error : PGS.ParseError N T).

#[global] Arguments LexicalFailure {N} {T}.
#[global] Arguments ClassificationFailure {N} {T}.
#[global] Arguments SyntaxFailure {N} {T} (error).

Module Type FrontendInput.

Parameter N : Type.
Parameter T : Type.

#[global] Declare Instance N_isPoset : isPoset N.
#[global] Declare Instance T_isPoset : isPoset T.
#[global] Declare Instance HsOrd_N : HsOrd N.
#[global] Declare Instance HsOrd_T : HsOrd T.

Parameter grammar : CFG.t N T.
Parameter rules : list (regex ascii).

(* [Some []] skips a lexeme; [None] rejects it.  Rule tags start at one. *)
Parameter classify : nat * list ascii -> option (list T).

End FrontendInput.

(** Artifact modules import these instances before defining their data and
    provenance proofs, keeping equality arguments consistent with the frontend. *)
Module FrontendEquality (Input : FrontendInput).

Import Input.

#[global]
Instance N_hasEqDec : hasEqDec N :=
  @HsOrd_implies_EqDec N N_isPoset HsOrd_N.

#[global]
Instance T_hasEqDec : hasEqDec T :=
  @HsOrd_implies_EqDec T T_isPoset HsOrd_T.

End FrontendEquality.

Module VerifiedFrontendOver (Backend : LexerBackend) (Input : FrontendInput) (Rules : FrontendRules Backend).

Import Input.
Import FactsAboutCFG.
Module Import Equality := FrontendEquality Input.
#[local] Open Scope type_scope.
#[local] Opaque LGS.prepare PGS.build LR0.item_discovery.

Definition Lexeme : Set :=
  nat * list ascii.

Definition convert_using {Payload : Type} : (Lexeme -> option (list Payload)) -> list Lexeme -> option (list Payload) :=
  traverse_concat.

Definition convert : list Lexeme -> option (list T) :=
  convert_using classify.

Corollary convert_using_spec {Payload : Type} (classify' : Lexeme -> option (list Payload)) (lexemes : list Lexeme)
  : convert_using classify' lexemes = option_map (@L.concat _) (traverse classify' lexemes).
Proof.
  eapply traverse_concat_option_spec.
Qed.

Lemma convert_using_cons {Payload : Type} (classify' : Lexeme -> option (list Payload)) (lexeme : Lexeme) (lexemes : list Lexeme)
  : convert_using classify' (lexeme :: lexemes) = liftM2 (@L.app Payload) (classify' lexeme) (convert_using classify' lexemes).
Proof.
  unfold convert_using. simpl. destruct (classify' lexeme) as [x | ]; simpl.
  - destruct (traverse_concat classify' lexemes) as [x' | ]; reflexivity.
  - reflexivity.
Qed.

(** Data may be evaluated once and reused.  The equalities connect the frozen
    data to the generators; termination remains the parser's SN certificate. *)
#[projections(primitive)]
Record PreparedFrontend : Type :=
  mk_frontend
  { lexer : Backend.Runtime
  ; parser : PGS.PreparedParser N T
  ; lexer_generated : Backend.prepare Rules.rules = Some lexer
  ; parser_generated : PGS.build grammar = inr parser.(PGS.prepared_table)
  } as prepared.

Variant GenerationError : Type :=
  | NullableLexer
  | ParserGenerationError (error : PGS.BuildError N T).

Definition assemble (lexer_result : option Backend.Runtime) (parser_result : PGS.BuildError N T + PGS.PreparedParser N T) (LEXER : Backend.prepare Rules.rules = lexer_result) (PARSER : PGS.build_prepared grammar = parser_result) : GenerationError + PreparedFrontend.
Proof.
  destruct lexer_result as [M | ].
  - destruct parser_result as [error | prepared].
    + exact (inl (ParserGenerationError error)).
    + right. refine (mk_frontend M prepared LEXER _).
      eapply PGS.build_prepared_table. exact PARSER.
  - exact (inl NullableLexer).
Defined.

Definition generate : GenerationError + PreparedFrontend :=
  assemble (Backend.prepare Rules.rules) (PGS.build_prepared grammar) eq_refl eq_refl.

Lemma assemble_complete (lexer_result : option Backend.Runtime) (parser_result : PGS.BuildError N T + PGS.PreparedParser N T) (LEXER : Backend.prepare Rules.rules = lexer_result) (PARSER : PGS.build_prepared grammar = parser_result) (M : Backend.Runtime) (parser' : PGS.PreparedParser N T)
  (LEXER' : lexer_result = Some M)
  (PARSER' : parser_result = inr parser')
  : exists prepared : PreparedFrontend, assemble lexer_result parser_result LEXER PARSER = inr prepared.
Proof.
  revert LEXER PARSER. rewrite LEXER', PARSER'.
  intros LEXER PARSER. eexists. reflexivity.
Qed.

Theorem generate_complete (prepared : PreparedFrontend)
  : exists prepared' : PreparedFrontend, generate = inr prepared'.
Proof.
  pose proof prepared.(lexer_generated) as LEXER.
  pose proof prepared.(parser_generated) as BUILD.
  pose proof prepared.(parser).(PGS.prepared_termination) as NORMAL.
  obtain (parser' & PARSER) with NORMAL by PGS.prepare_complete.
  assert (BUILT : PGS.build_prepared grammar = inr parser').
  { unfold N_hasEqDec, T_hasEqDec in PARSER.
    unfold PGS.build_prepared, PGS.prepare_built. rewrite BUILD. simpl. now rewrite PARSER.
  }
  unfold generate. eapply assemble_complete; [exact LEXER | exact BUILT].
Qed.

Definition Failure : Type :=
  FrontendFailure N T.

Definition run_using (scanner : list ascii -> option (list Lexeme)) (parse : list T -> PGS.ParseError N T + raw_parse_tree N T) (cs : list ascii) : Failure + raw_parse_tree N T :=
  match scanner cs with
  | None => inl LexicalFailure
  | Some lexemes =>
    match convert lexemes with
    | None => inl ClassificationFailure
    | Some x => either (fun error : PGS.ParseError N T => inl (SyntaxFailure error)) inr (parse x)
    end
  end.

Definition run (prepared : PreparedFrontend) : list ascii -> Failure + raw_parse_tree N T :=
  run_using (Backend.scan prepared.(lexer)) (PGS.run prepared.(parser)).

Definition run_string (prepared : PreparedFrontend) (source : string) : Failure + raw_parse_tree N T :=
  run prepared (list_ascii_of_string source).

Theorem run_certificates_equal (prepared : PreparedFrontend) (prepared' : PreparedFrontend) (cs : list ascii)
  : run prepared cs = run prepared' cs.
Proof.
  pose proof prepared.(lexer_generated) as LEXER.
  pose proof prepared'.(lexer_generated) as LEXER'.
  pose proof prepared.(parser_generated) as BUILD.
  pose proof prepared'.(parser_generated) as BUILD'.
  assert (SAME : prepared.(lexer) = prepared'.(lexer)) by congruence.
  assert (SAME' : prepared.(parser).(PGS.prepared_table) = prepared'.(parser).(PGS.prepared_table)) by congruence.
  unfold run, run_using. rewrite SAME.
  destruct (Backend.scan prepared'.(lexer) cs) as [lexemes | ]; [ | reflexivity].
  destruct (convert lexemes) as [x | ]; [ | reflexivity].
  rewrite PGS.run_certificates_equal with (prepared' := prepared'.(parser)) by exact SAME'.
  reflexivity.
Qed.

Theorem generated_run (prepared : PreparedFrontend)
  : exists prepared' : PreparedFrontend, generate = inr prepared' /\ forall cs : list ascii, run prepared cs = run prepared' cs.
Proof.
  pose proof (generate_complete prepared) as (prepared' & GENERATED).
  exists prepared'. split; [exact GENERATED | ].
  intros cs. eapply run_certificates_equal.
Qed.

(** This relation includes maximal munch, rule priority, and the input module's
    explicit classification policy.  Whitespace and comments remain available
    in [lexemes], even when classification omits them from the parser input. *)
Variant source_tokens (cs : list ascii) (x : list T) : Prop :=
  | source_tokens_intro (lexemes : list Lexeme)
    (LEXES : Backend.lexes Rules.rules cs lexemes)
    (CLASSIFIES : convert lexemes = Some x).

Variant source_parse_tree (cs : list ascii) (tau : raw_parse_tree N T) : Prop :=
  | source_parse_tree_intro (x : list T)
    (TOKENS : source_tokens cs x)
    (TREE : parse_tree grammar x tau).

Variant selected_source_parse_tree (cs : list ascii) (tau : raw_parse_tree N T) : Prop :=
  | selected_source_parse_tree_intro (x : list T)
    (TOKENS : source_tokens cs x)
    (TREE : AdvancedPGS.selected_parse_tree grammar x tau).

Corollary lex_correct (prepared : PreparedFrontend) (cs : list ascii) (lexemes : list Lexeme)
  : Backend.scan prepared.(lexer) cs = Some lexemes <-> Backend.lexes Rules.rules cs lexemes.
Proof.
  exact (Backend.scan_correct Rules.rules prepared.(lexer) cs lexemes prepared.(lexer_generated)).
Qed.

Corollary lex_rejects (prepared : PreparedFrontend) (cs : list ascii)
  : Backend.scan prepared.(lexer) cs = None <-> (forall lexemes : list Lexeme, ~ Backend.lexes Rules.rules cs lexemes).
Proof.
  exact (Backend.scan_rejects Rules.rules prepared.(lexer) cs prepared.(lexer_generated)).
Qed.

Lemma parse_selected_iff (prepared : PreparedFrontend) (x : list T) (tau : raw_parse_tree N T)
  : PGS.run prepared.(parser) x = inr tau <-> AdvancedPGS.selected_parse_tree grammar x tau.
Proof.
  pose proof prepared.(parser_generated) as BUILD.
  rewrite PGS.run_operational_spec. split.
  - intros RUN. eapply AdvancedPGS.parsing_selected with (state := PGS.run_initial prepared.(parser).(PGS.prepared_table) x); [exact BUILD | | exact RUN].
    eapply PGS.grammar_run_initial. exact BUILD.
  - intros SELECTED. eapply AdvancedPGS.selected_parsing with (x' := x); [exact BUILD | exact SELECTED | | reflexivity].
    eapply PGS.grammar_run_initial. exact BUILD.
Qed.

Lemma parse_sound (prepared : PreparedFrontend) (x : list T) (tau : raw_parse_tree N T)
  (RUN : PGS.run prepared.(parser) x = inr tau)
  : parse_tree grammar x tau.
Proof.
  pose proof prepared.(parser_generated) as BUILD.
  rewrite PGS.run_operational_spec in RUN.
  pose proof (PGS.grammar_run_initial grammar prepared.(parser).(PGS.prepared_table) BUILD x) as INITIAL.
  obtain (TREE & ROOT & YIELD) with BUILD INITIAL RUN by PGS.grammar_parsing_run.
  now econs.
Qed.

Lemma parse_complete (prepared : PreparedFrontend) (x : list T) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  (TREE : parse_tree grammar x tau)
  : PGS.run prepared.(parser) x = inr tau.
Proof.
  rewrite PGS.run_operational_spec.
  eapply PGS.build_parsing_complete; [exact prepared.(parser_generated) | exact UNIQUE | exact TREE].
Qed.

Theorem run_selected_iff (prepared : PreparedFrontend) (cs : list ascii) (tau : raw_parse_tree N T)
  : run prepared cs = inr tau <-> selected_source_parse_tree cs tau.
Proof.
  split.
  - unfold run, run_using. destruct (Backend.scan prepared.(lexer) cs) as [lexemes | ] eqn: LEXER; [ | discriminate].
    destruct (convert lexemes) as [x | ] eqn: CLASSIFIES; [ | discriminate].
    destruct (PGS.run prepared.(parser) x) as [error | tau'] eqn: PARSER; [discriminate | ].
    intros EQ. injection EQ as <-. econs.
    + econs; [ | exact CLASSIFIES]. now rewrite <- lex_correct with (prepared := prepared).
    + now rewrite <- parse_selected_iff with (prepared := prepared).
  - intros [x [lexemes LEXES CLASSIFIES] TREE].
    rewrite <- lex_correct with (prepared := prepared) in LEXES.
    rewrite <- parse_selected_iff with (prepared := prepared) in TREE.
    unfold run, run_using. now rewrite LEXES, CLASSIFIES, TREE.
Qed.

Theorem run_sound (prepared : PreparedFrontend) (cs : list ascii) (tau : raw_parse_tree N T)
  (RUN : run prepared cs = inr tau)
  : source_parse_tree cs tau.
Proof.
  rewrite run_selected_iff in RUN. destruct RUN as [x TOKENS TREE].
  econs; [exact TOKENS | ].
  eapply parse_sound with (prepared := prepared).
  now rewrite parse_selected_iff.
Qed.

Theorem run_complete (prepared : PreparedFrontend) (cs : list ascii) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  (TREE : source_parse_tree cs tau)
  : run prepared cs = inr tau.
Proof.
  destruct TREE as [x [lexemes LEXES CLASSIFIES] TREE].
  rewrite <- lex_correct with (prepared := prepared) in LEXES.
  assert (RUN : PGS.run prepared.(parser) x = inr tau).
  { eapply parse_complete; [exact UNIQUE | exact TREE]. }
  unfold run, run_using. now rewrite LEXES, CLASSIFIES, RUN.
Qed.

Theorem run_parse_tree_iff (prepared : PreparedFrontend) (cs : list ascii) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : run prepared cs = inr tau <-> source_parse_tree cs tau.
Proof.
  split.
  - eapply run_sound.
  - eapply run_complete. exact UNIQUE.
Qed.

Theorem run_failure_iff (prepared : PreparedFrontend) (cs : list ascii)
  : (exists error : Failure, run prepared cs = inl error) <-> ~ (exists tau : raw_parse_tree N T, selected_source_parse_tree cs tau).
Proof.
  split.
  - intros (error & FAILURE) (tau & TREE).
    rewrite <- run_selected_iff with (prepared := prepared) in TREE. congruence.
  - intros NONE. destruct (run prepared cs) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. now rewrite <- run_selected_iff with (prepared := prepared).
Qed.

Theorem run_grammar_failure_iff (prepared : PreparedFrontend) (cs : list ascii)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : (exists error : Failure, run prepared cs = inl error) <-> ~ (exists tau : raw_parse_tree N T, source_parse_tree cs tau).
Proof.
  split.
  - intros (error & FAILURE) (tau & TREE).
    rewrite <- run_parse_tree_iff with (prepared := prepared) in TREE by exact UNIQUE. congruence.
  - intros NONE. destruct (run prepared cs) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. eapply run_sound. exact RUN.
Qed.

Corollary parser_terminates (prepared : PreparedFrontend) (x : list T)
  : SN.sn (SN.step_relation (PGS.run_step prepared.(parser).(PGS.prepared_table))) (PGS.run_initial prepared.(parser).(PGS.prepared_table) x).
Proof.
  exact (prepared.(parser).(PGS.prepared_termination) x).
Qed.

End VerifiedFrontendOver.

Module VerifiedFrontend (Input : FrontendInput) := VerifiedFrontendOver PlainBackend Input Input.

(** Generation supplies these finite artifacts and proofs once.  A compiled
    module only interprets the stored tables when it processes source text. *)
Module Type FrontendArtifactsOver (Backend : CompilableBackend) (Input : FrontendInput) (Rules : FrontendRules Backend).

Import Input.
Import FactsAboutCFG.

Parameter lexer_data : Backend.Table.
Parameter lexer_runtime_data : Backend.Compiled.
Parameter lexer_runtime_generated : Backend.compile lexer_data = lexer_runtime_data.
Parameter parser_data : PGS.Parser N T.
Parameter parser_start : nat.
Parameter parser_starts : parser_data.(PGS.start_state) = parser_start.
Parameter runtime_data : PGS.RuntimeTable N T.
Parameter terminal_encoder_data : SymbolDictionary.Encoder (T_aug T).
Parameter terminal_encoder_generated : SymbolDictionary.compile_encoder (fst (fst runtime_data)) = terminal_encoder_data.
Parameter lexer_generated : Backend.prepare Rules.rules = Some (Backend.reference lexer_data).
Parameter parser_generated : PGS.build grammar = inr parser_data.
Parameter runtime_generated : PGS.compile_runtime parser_data = runtime_data.
Parameter parser_terminates : PGS.initial_termination parser_data.

End FrontendArtifactsOver.

Module Type FrontendArtifacts (Input : FrontendInput) := FrontendArtifactsOver PlainBackend Input Input.

Module Type CompiledInterface (Backend : CompilableBackend) (Input : FrontendInput) (Rules : FrontendRules Backend) (Artifacts : FrontendArtifactsOver Backend Input Rules).

Import Input.
Import FactsAboutCFG.
Module Generator := VerifiedFrontendOver Backend Input Rules.
Import Generator.Equality.
#[local] Opaque PGS.run PGS.run_using PGS.run_encoded LGS.scan_all Generator.convert.

Definition Lexeme : Set :=
  Generator.Lexeme.

Definition Failure : Type :=
  Generator.Failure.

Definition prepared_parser : PGS.PreparedParser N T :=
  PGS.mk_prepared_cached Artifacts.parser_data Artifacts.runtime_data Artifacts.runtime_generated Artifacts.parser_terminates.

Definition prepared_frontend : Generator.PreparedFrontend :=
  Generator.mk_frontend (Backend.reference Artifacts.lexer_data) prepared_parser Artifacts.lexer_generated Artifacts.parser_generated.

Definition lexer : list ascii -> option (list Lexeme) :=
  Backend.run Artifacts.lexer_runtime_data.

Definition tokenize (cs : list ascii) : Failure + list T :=
  match lexer cs with
  | None => inl LexicalFailure
  | Some lexemes => maybe (inl ClassificationFailure) inr (Generator.convert lexemes)
  end.

Corollary runtime_terminates
  : PGS.runtime_termination Artifacts.parser_start Artifacts.runtime_data.
Proof.
  eapply PGS.runtime_termination_of_initial with (P := Artifacts.parser_data); [exact Artifacts.parser_starts | exact Artifacts.runtime_generated | exact Artifacts.parser_terminates].
Qed.

Definition terminal_encode : T_aug T -> option BinNums.N :=
  SymbolDictionary.encode_indexed Artifacts.terminal_encoder_data.

Corollary terminal_encode_spec (t : T_aug T)
  : terminal_encode t = SymbolDictionary.encode (fst (fst Artifacts.runtime_data)) t.
Proof.
  unfold terminal_encode. rewrite <- Artifacts.terminal_encoder_generated, SymbolDictionary.encode_indexed_spec.
  apply SymbolDictionary.encode_eq_dec.
Qed.

Corollary encoded_runtime_terminates
  : PGS.runtime_termination_using terminal_encode Artifacts.parser_start Artifacts.runtime_data.
Proof.
  eapply PGS.runtime_termination_using_of_runtime; [exact terminal_encode_spec | exact runtime_terminates].
Qed.

Definition parser : list T -> PGS.ParseError N T + raw_parse_tree N T :=
  PGS.run_encoded terminal_encode Artifacts.parser_start Artifacts.runtime_data encoded_runtime_terminates.

Definition run : list ascii -> Failure + raw_parse_tree N T :=
  Generator.run_using lexer parser.

Definition run_string (source : string) : Failure + raw_parse_tree N T :=
  run (list_ascii_of_string source).

Lemma run_stages (cs : list ascii)
  : run cs = match tokenize cs with inl error => inl error | inr x => either (fun error : PGS.ParseError N T => inl (SyntaxFailure error)) inr (parser x) end.
Proof.
  unfold run, Generator.run_using, tokenize.
  destruct (lexer cs) as [lexemes | ]; [ | reflexivity].
  destruct (Generator.convert lexemes); reflexivity.
Qed.

Definition source_tokens : list ascii -> list T -> Prop :=
  Generator.source_tokens.

Definition source_parse_tree : list ascii -> raw_parse_tree N T -> Prop :=
  Generator.source_parse_tree.

Definition selected_source_parse_tree : list ascii -> raw_parse_tree N T -> Prop :=
  Generator.selected_source_parse_tree.

Corollary lexer_equiv (cs : list ascii)
  : lexer cs = Backend.scan (Backend.reference Artifacts.lexer_data) cs.
Proof.
  exact (Backend.run_spec Artifacts.lexer_data Artifacts.lexer_runtime_data cs Artifacts.lexer_runtime_generated).
Qed.

Lemma parser_equiv (x : list T)
  : parser x = PGS.run prepared_parser x.
Proof.
  unfold parser. rewrite PGS.run_encoded_equiv with (NORMAL' := runtime_terminates) by exact terminal_encode_spec.
  eapply PGS.run_using_equiv; [exact Artifacts.parser_starts | reflexivity].
Qed.

Lemma run_equiv (cs : list ascii)
  : run cs = Generator.run prepared_frontend cs.
Proof.
  unfold run, Generator.run, Generator.run_using. rewrite lexer_equiv.
  change (Generator.run_using (Backend.scan (Backend.reference Artifacts.lexer_data)) parser cs = Generator.run_using (Backend.scan (Backend.reference Artifacts.lexer_data)) (PGS.run prepared_parser) cs).
  unfold Generator.run_using.
  destruct (Backend.scan (Backend.reference Artifacts.lexer_data) cs) as [lexemes | ]; [ | reflexivity].
  destruct (Generator.convert lexemes) as [x | ]; [ | reflexivity].
  now rewrite parser_equiv.
Qed.

Corollary lexer_correct (cs : list ascii) (lexemes : list Lexeme)
  : lexer cs = Some lexemes <-> Backend.lexes Rules.rules cs lexemes.
Proof.
  rewrite lexer_equiv. exact (Generator.lex_correct prepared_frontend cs lexemes).
Qed.

Corollary lexer_rejects (cs : list ascii)
  : lexer cs = None <-> (forall lexemes : list Lexeme, ~ Backend.lexes Rules.rules cs lexemes).
Proof.
  rewrite lexer_equiv. exact (Generator.lex_rejects prepared_frontend cs).
Qed.

Theorem tokenize_correct (cs : list ascii) (x : list T)
  : tokenize cs = inr x <-> source_tokens cs x.
Proof.
  split.
  - unfold tokenize. destruct (lexer cs) as [lexemes | ] eqn: LEXER; [ | discriminate].
    destruct (Generator.convert lexemes) as [x' | ] eqn: CLASSIFIES; [ | discriminate].
    intros EQ. injection EQ as <-. econs; [ | exact CLASSIFIES].
    now rewrite <- lexer_correct.
  - intros [lexemes LEXES CLASSIFIES].
    rewrite <- lexer_correct in LEXES.
    unfold tokenize. now rewrite LEXES, CLASSIFIES.
Qed.

Theorem tokenize_failure_iff (cs : list ascii)
  : (exists error : Failure, tokenize cs = inl error) <-> ~ (exists x : list T, source_tokens cs x).
Proof.
  split.
  - intros (error & FAILURE) (x & TOKENS).
    rewrite <- tokenize_correct in TOKENS. congruence.
  - intros NONE. destruct (tokenize cs) as [error | x] eqn: TOKENS.
    + now exists error.
    + contradiction NONE. exists x. now rewrite <- tokenize_correct.
Qed.

Corollary parser_selected_iff (x : list T) (tau : raw_parse_tree N T)
  : parser x = inr tau <-> AdvancedPGS.selected_parse_tree grammar x tau.
Proof.
  rewrite parser_equiv. exact (Generator.parse_selected_iff prepared_frontend x tau).
Qed.

Corollary parser_sound (x : list T) (tau : raw_parse_tree N T)
  (RUN : parser x = inr tau)
  : parse_tree grammar x tau.
Proof.
  rewrite parser_equiv in RUN. eapply Generator.parse_sound with (prepared := prepared_frontend); exact RUN.
Qed.

Corollary parser_complete (x : list T) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  (TREE : parse_tree grammar x tau)
  : parser x = inr tau.
Proof.
  rewrite parser_equiv. eapply Generator.parse_complete with (prepared := prepared_frontend); [exact UNIQUE | exact TREE].
Qed.

Theorem parser_failure_iff (x : list T)
  : (exists error : PGS.ParseError N T, parser x = inl error) <-> ~ (exists tau : raw_parse_tree N T, AdvancedPGS.selected_parse_tree grammar x tau).
Proof.
  split.
  - intros (error & FAILURE) (tau & TREE).
    rewrite <- parser_selected_iff in TREE. congruence.
  - intros NONE. destruct (parser x) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. now rewrite <- parser_selected_iff.
Qed.

Theorem parser_parse_tree_iff (x : list T) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : parser x = inr tau <-> parse_tree grammar x tau.
Proof.
  split.
  - eapply parser_sound.
  - eapply parser_complete. exact UNIQUE.
Qed.

Theorem parser_grammar_failure_iff (x : list T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : (exists error : PGS.ParseError N T, parser x = inl error) <-> ~ (exists tau : raw_parse_tree N T, parse_tree grammar x tau).
Proof.
  split.
  - intros (error & FAILURE) (tau & TREE).
    rewrite <- parser_parse_tree_iff in TREE by exact UNIQUE. congruence.
  - intros NONE. destruct (parser x) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. eapply parser_sound. exact RUN.
Qed.

Corollary run_selected_iff (cs : list ascii) (tau : raw_parse_tree N T)
  : run cs = inr tau <-> selected_source_parse_tree cs tau.
Proof.
  rewrite run_equiv. exact (Generator.run_selected_iff prepared_frontend cs tau).
Qed.

Corollary run_sound (cs : list ascii) (tau : raw_parse_tree N T)
  (RUN : run cs = inr tau)
  : source_parse_tree cs tau.
Proof.
  rewrite run_equiv in RUN. eapply Generator.run_sound with (prepared := prepared_frontend); exact RUN.
Qed.

Corollary run_complete (cs : list ascii) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  (TREE : source_parse_tree cs tau)
  : run cs = inr tau.
Proof.
  rewrite run_equiv. eapply Generator.run_complete with (prepared := prepared_frontend); [exact UNIQUE | exact TREE].
Qed.

Corollary run_parse_tree_iff (cs : list ascii) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : run cs = inr tau <-> source_parse_tree cs tau.
Proof.
  rewrite run_equiv. eapply Generator.run_parse_tree_iff with (prepared := prepared_frontend). exact UNIQUE.
Qed.

Corollary run_failure_iff (cs : list ascii)
  : (exists error : Failure, run cs = inl error) <-> ~ (exists tau : raw_parse_tree N T, selected_source_parse_tree cs tau).
Proof.
  rewrite run_equiv. exact (Generator.run_failure_iff prepared_frontend cs).
Qed.

Corollary run_grammar_failure_iff (cs : list ascii)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : (exists error : Failure, run cs = inl error) <-> ~ (exists tau : raw_parse_tree N T, source_parse_tree cs tau).
Proof.
  rewrite run_equiv. eapply Generator.run_grammar_failure_iff with (prepared := prepared_frontend). exact UNIQUE.
Qed.

Corollary parser_terminates (x : list T)
  : SN.sn (SN.step_relation (PGS.run_step Artifacts.parser_data)) (PGS.run_initial Artifacts.parser_data x).
Proof.
  exact (Artifacts.parser_terminates x).
Qed.

Theorem generated_run
  : exists prepared : Generator.PreparedFrontend, Generator.generate = inr prepared /\ forall cs : list ascii, run cs = Generator.run prepared cs.
Proof.
  pose proof (Generator.generated_run prepared_frontend) as (prepared & GENERATED & RUN).
  exists prepared. split; [exact GENERATED | ]. intros cs. rewrite run_equiv. eapply RUN.
Qed.

End CompiledInterface.

Module CompiledFrontendOver (Backend : CompilableBackend) (Input : FrontendInput) (Rules : FrontendRules Backend) (Artifacts : FrontendArtifactsOver Backend Input Rules).

Include CompiledInterface Backend Input Rules Artifacts.

End CompiledFrontendOver.

Module CompiledFrontend (Input : FrontendInput) (Artifacts : FrontendArtifacts Input) := CompiledFrontendOver PlainBackend Input Input Artifacts.

Module Type FrontendTokenKinds (Input : FrontendInput).

Parameter t : Type.
Parameter of_terminal : Input.T -> t.
Parameter to_terminal : t -> Input.T.
Parameter to_of_terminal : forall t : Input.T, to_terminal (of_terminal t) = t.

End FrontendTokenKinds.

(** The scanner and parser still run once.  Decoration merely replaces each
    terminal leaf with its classified kind and the exact source spelling. *)
Module Type TokensInterface (Backend : CompilableBackend) (Input : FrontendInput) (Rules : FrontendRules Backend) (Artifacts : FrontendArtifactsOver Backend Input Rules) (Kinds : FrontendTokenKinds Input).

Import Input.
Import FactsAboutCFG.
Module Core := CompiledFrontendOver Backend Input Rules Artifacts.
Import Core.Generator.Equality.
Import DoNotations.
#[local] Open Scope type_scope.
#[local] Open Scope monad_scope.

Definition token : Type :=
  Token.t Kinds.t.

Definition tree : Type :=
  TokenTree.t N token.

Definition Failure : Type :=
  Core.Failure.

Definition terminal (token' : token) : T :=
  Kinds.to_terminal token'.(Token.kind).

Definition terminals : list token -> list T :=
  L.map terminal.

Definition tokens : tree -> list token :=
  TokenTree.tokens.

Definition erase : tree -> raw_parse_tree N T :=
  TokenTree.erase terminal.

Definition lexer : list ascii -> option (list Core.Lexeme) :=
  Core.lexer.

Definition classify_token (lexeme : Core.Lexeme) : option (list token) :=
  option_map (L.map (fun t : T => Token.mk (Kinds.of_terminal t) (string_of_list_ascii (snd lexeme)))) (classify lexeme).

Definition convert : list Core.Lexeme -> option (list token) :=
  Core.Generator.convert_using classify_token.

Lemma classify_token_terminals (lexeme : Core.Lexeme)
  : option_map terminals (classify_token lexeme) = classify lexeme.
Proof.
  unfold classify_token. destruct (classify lexeme) as [x | ]; [ | reflexivity].
  simpl. unfold terminals. rewrite L.map_map. f_equal.
  induction x as [ | t x IH]; simpl; [reflexivity | ].
  f_equal; [exact (Kinds.to_of_terminal t) | exact IH].
Qed.

Lemma convert_terminals (lexemes : list Core.Lexeme)
  : option_map terminals (convert lexemes) = Core.Generator.convert lexemes.
Proof.
  unfold convert, Core.Generator.convert.
  induction lexemes as [ | lexeme lexemes IH]; [reflexivity | ].
  rewrite !Core.Generator.convert_using_cons.
  pose proof (classify_token_terminals lexeme) as CLASSIFIES.
  destruct (classify_token lexeme) as [x | ] eqn: CLASSIFIES'; simpl in CLASSIFIES.
  - rewrite <- CLASSIFIES. destruct (Core.Generator.convert_using classify_token lexemes) as [x' | ]; simpl in IH.
    + rewrite <- IH. simpl. unfold terminals. now rewrite L.map_app.
    + now rewrite <- IH.
  - rewrite <- CLASSIFIES. reflexivity.
Qed.

Definition tokenize (cs : list ascii) : Failure + list token :=
  match lexer cs with
  | None => inl LexicalFailure
  | Some lexemes => maybe (inl ClassificationFailure) inr (convert lexemes)
  end.

Lemma tokenize_terminals (cs : list ascii)
  : fmap terminals (tokenize cs) = Core.tokenize cs.
Proof.
  unfold tokenize, Core.tokenize, lexer.
  destruct (Core.lexer cs) as [lexemes | ]; [ | reflexivity].
  pose proof (convert_terminals lexemes) as CONVERT.
  destruct (convert lexemes) as [x | ]; simpl in CONVERT; now rewrite <- CONVERT.
Qed.

Variant source_tokens (cs : list ascii) (x : list token) : Prop :=
  | source_tokens_intro (lexemes : list Core.Lexeme)
    (LEXES : Backend.lexes Rules.rules cs lexemes)
    (CLASSIFIES : convert lexemes = Some x).

Theorem tokenize_correct (cs : list ascii) (x : list token)
  : tokenize cs = inr x <-> source_tokens cs x.
Proof.
  split.
  - unfold tokenize. destruct (lexer cs) as [lexemes | ] eqn: LEXER; [ | discriminate].
    destruct (convert lexemes) as [x' | ] eqn: CLASSIFIES; [ | discriminate].
    intros EQ. injection EQ as <-. econs; [ | exact CLASSIFIES].
    now rewrite <- Core.lexer_correct.
  - intros [lexemes LEXES CLASSIFIES].
    rewrite <- Core.lexer_correct in LEXES.
    unfold tokenize, lexer. now rewrite LEXES, CLASSIFIES.
Qed.

Theorem tokenize_failure_iff (cs : list ascii)
  : (exists error : Failure, tokenize cs = inl error) <-> ~ (exists x : list token, source_tokens cs x).
Proof.
  split.
  - intros (error & FAILURE) (x & TOKENS).
    rewrite <- tokenize_correct in TOKENS. congruence.
  - intros NONE. destruct (tokenize cs) as [error | x] eqn: TOKENS.
    + now exists error.
    + contradiction NONE. exists x. now rewrite <- tokenize_correct.
Qed.

Corollary source_tokens_terminals (cs : list ascii) (x : list token)
  (TOKENS : source_tokens cs x)
  : Core.source_tokens cs (terminals x).
Proof.
  rewrite <- tokenize_correct in TOKENS. rewrite <- Core.tokenize_correct.
  rewrite <- tokenize_terminals. now rewrite TOKENS.
Qed.

Lemma parser_yield (x : list token) (tau : raw_parse_tree N T)
  (RUN : Core.parser (terminals x) = inr tau)
  : yield tau = L.map (fun token' : token => of_T (terminal token')) x.
Proof.
  obtain TREE with RUN by Core.parser_sound. destruct TREE as [VALID ROOT YIELD].
  unfold terminals in YIELD. now rewrite L.map_map in YIELD.
Qed.

Definition parser_result (x : list token) (result : PGS.ParseError N T + raw_parse_tree N T)
  (YIELD : forall tau : raw_parse_tree N T, result = inr tau -> yield tau = L.map (fun token' : token => of_T (terminal token')) x)
  : PGS.ParseError N T + tree.
Proof.
  destruct result as [error | tau].
  - exact (inl error).
  - exact (inr (TokenTree.decorate_total terminal tau x (YIELD tau eq_refl))).
Defined.

Definition parser (x : list token) : PGS.ParseError N T + tree :=
  parser_result x (Core.parser (terminals x)) (parser_yield x).

Lemma parser_result_erases (x : list token) (result : PGS.ParseError N T + raw_parse_tree N T)
  (YIELD : forall tau : raw_parse_tree N T, result = inr tau -> yield tau = L.map (fun token' : token => of_T (terminal token')) x)
  : fmap erase (parser_result x result YIELD) = result.
Proof.
  destruct result as [error | tau]; [reflexivity | ].
  simpl. unfold erase.
  pose proof (TokenTree.decorate_total_spec terminal tau x (YIELD tau eq_refl)) as (ERASE & TOKENS).
  now rewrite ERASE.
Qed.

Corollary parser_erases (x : list token)
  : fmap erase (parser x) = Core.parser (terminals x).
Proof.
  now setoid_rewrite parser_result_erases.
Qed.

Lemma parser_result_tokens (x : list token) (result : PGS.ParseError N T + raw_parse_tree N T) (tau : tree)
  (YIELD : forall tau : raw_parse_tree N T, result = inr tau -> yield tau = L.map (fun token' : token => of_T (terminal token')) x)
  (PARSE : parser_result x result YIELD = inr tau)
  : tokens tau = x.
Proof.
  destruct result as [error | tau']; [discriminate | ].
  injection PARSE as <-. unfold tokens.
  eapply TokenTree.decorate_total_spec.
Qed.

Corollary parser_tokens (x : list token) (tau : tree)
  (RUN : parser x = inr tau)
  : tokens tau = x.
Proof.
  eapply parser_result_tokens. exact RUN.
Qed.

Corollary parser_sound (x : list token) (tau : tree)
  (RUN : parser x = inr tau)
  : parse_tree grammar (terminals x) (erase tau).
Proof.
  eapply Core.parser_sound. rewrite <- parser_erases. now rewrite RUN.
Qed.

Theorem parser_complete (x : list token) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  (TREE : parse_tree grammar (terminals x) tau)
  : exists tau' : tree, parser x = inr tau' /\ erase tau' = tau /\ tokens tau' = x.
Proof.
  obtain RUN with UNIQUE TREE by Core.parser_complete.
  pose proof (parser_erases x) as ERASE.
  destruct (parser x) as [error | tau'] eqn: PARSE.
  - simpl in ERASE. congruence.
  - exists tau'. splits; [reflexivity | | ].
    + simpl in ERASE. congruence.
    + eapply parser_tokens. exact PARSE.
Qed.

Theorem parser_failure_iff (x : list token)
  : (exists error : PGS.ParseError N T, parser x = inl error) <-> ~ (exists tau : raw_parse_tree N T, AdvancedPGS.selected_parse_tree grammar (terminals x) tau).
Proof.
  rewrite <- Core.parser_failure_iff. pose proof (parser_erases x) as ERASE.
  destruct (parser x) as [error | tau] eqn: RUN; simpl in ERASE.
  - split; intros FAILURE; exists error.
    + symmetry. exact ERASE.
    + reflexivity.
  - split; intros (error & FAILURE).
    + discriminate.
    + rewrite FAILURE in ERASE. discriminate.
Qed.

Corollary parser_grammar_failure_iff (x : list token)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : (exists error : PGS.ParseError N T, parser x = inl error) <-> ~ (exists tau : raw_parse_tree N T, parse_tree grammar (terminals x) tau).
Proof.
  rewrite parser_failure_iff, <- Core.parser_failure_iff. exact (Core.parser_grammar_failure_iff (terminals x) UNIQUE).
Qed.

Definition run (cs : list ascii) : Failure + tree := do
  'x <- tokenize cs;
  either (fun error : PGS.ParseError N T => inl (SyntaxFailure error)) inr (parser x).

Definition run_string (source : string) : Failure + tree :=
  run (list_ascii_of_string source).

Theorem run_erases (cs : list ascii)
  : fmap erase (run cs) = Core.run cs.
Proof.
  rewrite Core.run_stages, <- tokenize_terminals. unfold run.
  destruct (tokenize cs) as [error | x]; [reflexivity | ].
  simpl. rewrite <- parser_erases.
  destruct (parser x); reflexivity.
Qed.

Theorem run_tokens (cs : list ascii) (tau : tree)
  (RUN : run cs = inr tau)
  : tokenize cs = inr (tokens tau).
Proof.
  unfold run in RUN. destruct (tokenize cs) as [error | x] eqn: TOKENS; simpl in RUN; [discriminate | ].
  destruct (parser x) as [error | tau'] eqn: PARSE; [discriminate | ].
  injection RUN as <-. obtain SAME with PARSE by parser_tokens. now rewrite SAME.
Qed.

Corollary run_sound (cs : list ascii) (tau : tree)
  (RUN : run cs = inr tau)
  : Core.source_parse_tree cs (erase tau).
Proof.
  eapply Core.run_sound. rewrite <- run_erases. now rewrite RUN.
Qed.

Corollary run_source_tokens (cs : list ascii) (tau : tree)
  (RUN : run cs = inr tau)
  : source_tokens cs (tokens tau).
Proof.
  rewrite <- tokenize_correct. eapply run_tokens. exact RUN.
Qed.

Theorem run_complete (cs : list ascii) (tau : raw_parse_tree N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  (TREE : Core.source_parse_tree cs tau)
  : exists tau' : tree, run cs = inr tau' /\ erase tau' = tau /\ tokenize cs = inr (tokens tau').
Proof.
  obtain RUN with UNIQUE TREE by Core.run_complete.
  pose proof (run_erases cs) as ERASE.
  destruct (run cs) as [error | tau'] eqn: PARSE.
  - simpl in ERASE. congruence.
  - exists tau'. splits; [reflexivity | | ].
    + simpl in ERASE. congruence.
    + eapply run_tokens. exact PARSE.
Qed.

Theorem run_failure_iff (cs : list ascii)
  : (exists error : Failure, run cs = inl error) <-> ~ (exists tau : raw_parse_tree N T, Core.selected_source_parse_tree cs tau).
Proof.
  rewrite <- Core.run_failure_iff. pose proof (run_erases cs) as ERASE.
  destruct (run cs) as [error | tau] eqn: RUN; simpl in ERASE.
  - split; intros FAILURE; exists error.
    + symmetry. exact ERASE.
    + reflexivity.
  - split; intros (error & FAILURE).
    + discriminate.
    + rewrite FAILURE in ERASE. discriminate.
Qed.

Corollary run_grammar_failure_iff (cs : list ascii)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : (exists error : Failure, run cs = inl error) <-> ~ (exists tau : raw_parse_tree N T, Core.source_parse_tree cs tau).
Proof.
  rewrite run_failure_iff, <- Core.run_failure_iff. exact (Core.run_grammar_failure_iff cs UNIQUE).
Qed.

Lemma classify_token_spelling (lexeme : Core.Lexeme) (x : list token) (token' : token)
  (CLASSIFIES : classify_token lexeme = Some x)
  (IN : L.In token' x)
  : token'.(Token.lexeme) = string_of_list_ascii (snd lexeme).
Proof.
  unfold classify_token in CLASSIFIES. destruct (classify lexeme) as [x' | ]; [ | discriminate].
  injection CLASSIFIES as <-. rewrite L.in_map_iff in IN.
  destruct IN as (t & <- & IN). reflexivity.
Qed.

Theorem parser_correct (x : list token) (tau : tree)
  : parser x = inr tau <-> (Core.parser (terminals x) = inr (erase tau) /\ tokens tau = x).
Proof.
  split.
  - intros RUN. split.
    + rewrite <- parser_erases. now rewrite RUN.
    + eapply parser_tokens. exact RUN.
  - intros (RUN & TOKENS). pose proof (parser_erases x) as ERASE.
    destruct (parser x) as [error | tau'] eqn: PARSE.
    + rewrite RUN in ERASE. discriminate.
    + rewrite RUN in ERASE. injection ERASE as ERASE.
      obtain TOKENS' with PARSE by parser_tokens.
      assert (SAME : tau' = tau).
      { eapply TokenTree.erase_tokens_injective with (key := terminal); [exact ERASE | ].
        change (tokens tau' = tokens tau). now rewrite TOKENS, TOKENS'.
      }
      now rewrite SAME.
Qed.

Corollary parser_selected_iff (x : list token) (tau : tree)
  : parser x = inr tau <-> (AdvancedPGS.selected_parse_tree grammar (terminals x) (erase tau) /\ tokens tau = x).
Proof.
  rewrite parser_correct, Core.parser_selected_iff. reflexivity.
Qed.

Corollary parser_parse_tree_iff (x : list token) (tau : tree)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : parser x = inr tau <-> (parse_tree grammar (terminals x) (erase tau) /\ tokens tau = x).
Proof.
  rewrite parser_correct, Core.parser_parse_tree_iff by exact UNIQUE. reflexivity.
Qed.

Theorem run_correct (cs : list ascii) (tau : tree)
  : run cs = inr tau <-> (Core.run cs = inr (erase tau) /\ tokenize cs = inr (tokens tau)).
Proof.
  split.
  - intros RUN. split.
    + rewrite <- run_erases. now rewrite RUN.
    + eapply run_tokens. exact RUN.
  - intros (RUN & TOKENS). pose proof (run_erases cs) as ERASE.
    destruct (run cs) as [error | tau'] eqn: PARSE.
    + rewrite RUN in ERASE. discriminate.
    + rewrite RUN in ERASE. injection ERASE as ERASE.
      obtain TOKENS' with PARSE by run_tokens.
      assert (SAME : tau' = tau).
      { eapply TokenTree.erase_tokens_injective with (key := terminal); [exact ERASE | ].
        change (tokens tau' = tokens tau). congruence.
      }
      now rewrite SAME.
Qed.

Corollary run_selected_iff (cs : list ascii) (tau : tree)
  : run cs = inr tau <-> (Core.selected_source_parse_tree cs (erase tau) /\ source_tokens cs (tokens tau)).
Proof.
  rewrite run_correct, Core.run_selected_iff, tokenize_correct. reflexivity.
Qed.

Corollary run_parse_tree_iff (cs : list ascii) (tau : tree)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  : run cs = inr tau <-> (Core.source_parse_tree cs (erase tau) /\ source_tokens cs (tokens tau)).
Proof.
  rewrite run_correct, Core.run_parse_tree_iff, tokenize_correct by exact UNIQUE. reflexivity.
Qed.

Corollary parser_terminates (x : list token)
  : SN.sn (SN.step_relation (PGS.run_step Artifacts.parser_data)) (PGS.run_initial Artifacts.parser_data (terminals x)).
Proof.
  exact (Artifacts.parser_terminates (terminals x)).
Qed.

End TokensInterface.

Module TokenFrontendOver (Backend : CompilableBackend) (Input : FrontendInput) (Rules : FrontendRules Backend) (Artifacts : FrontendArtifactsOver Backend Input Rules) (Kinds : FrontendTokenKinds Input).

Include TokensInterface Backend Input Rules Artifacts Kinds.

End TokenFrontendOver.

Module TokenFrontend (Input : FrontendInput) (Artifacts : FrontendArtifacts Input) (Kinds : FrontendTokenKinds Input) := TokenFrontendOver PlainBackend Input Input Artifacts Kinds.

Module IdentityKinds (Input : FrontendInput) <: FrontendTokenKinds Input.

Definition t : Type :=
  Input.T.

Definition of_terminal : Input.T -> t :=
  id.

Definition to_terminal : t -> Input.T :=
  id.

Corollary to_of_terminal (t' : Input.T)
  : to_terminal (of_terminal t') = t'.
Proof.
  reflexivity.
Qed.

End IdentityKinds.
