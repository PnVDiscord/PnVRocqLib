Require Import PnV.Prelude.PnVTacs.
Require Import PnV.System.LinearScan.
Require Export PnV.System.VerifiedFrontend.

Import FactsAboutCFG.
Import ListNotations.

Module Type LexerBackend.

Parameter Rule : Type.
Parameter Runtime : Type.
Parameter prepare : list Rule -> option Runtime.
Parameter scan : Runtime -> list ascii -> option (list (nat * list ascii)).
Parameter lexes : list Rule -> list ascii -> list (nat * list ascii) -> Prop.
Parameter scan_correct : forall rules : list Rule, forall r : Runtime, forall cs : list ascii, forall ts : list (nat * list ascii), prepare rules = Some r -> (scan r cs = Some ts <-> lexes rules cs ts).
Parameter scan_rejects : forall rules : list Rule, forall r : Runtime, forall cs : list ascii, prepare rules = Some r -> (scan r cs = None <-> forall ts : list (nat * list ascii), ~ lexes rules cs ts).
Parameter lexes_consumes : forall rules : list Rule, forall cs : list ascii, forall ts : list (nat * list ascii), lexes rules cs ts -> L.concat (L.map snd ts) = cs.
Parameter lexes_functional : forall rules : list Rule, forall cs : list ascii, forall ts : list (nat * list ascii), forall ts' : list (nat * list ascii), lexes rules cs ts -> lexes rules cs ts' -> ts = ts'.

End LexerBackend.

(** These properties of the lexical specifications do not require
    successful preparation, even if one rule accepts the empty word. *)
Module PlainBackend <: LexerBackend.

#[local] Opaque LGS.build_data LGS.prepare DFA.compile_runtime.

Definition Rule : Type :=
  regex ascii.

Definition Runtime : Type :=
  DFA.RuntimeTable.

Definition prepare (rules : list Rule) : option Runtime :=
  fmap (fun _ => DFA.compile_runtime N_of_ascii (LGS.build_data LGS.ascii_alphabet rules)) (LGS.prepare_ascii rules).

Definition scan : Runtime -> list ascii -> option (list (nat * list ascii)) :=
  LGS.scan_runtime N_of_ascii.

Definition lexes : list Rule -> list ascii -> list (nat * list ascii) -> Prop :=
  LGS.lexes.

Lemma prepare_spec (rules : list Rule) (runtime : Runtime)
  (PREPARED : prepare rules = Some runtime)
  : LGS.prepare_ascii rules = Some (LGS.build LGS.ascii_alphabet rules) /\ DFA.compile_runtime N_of_ascii (LGS.build_data LGS.ascii_alphabet rules) = runtime.
Proof.
  unfold prepare in PREPARED. destruct (LGS.prepare_ascii rules) as [M | ] eqn: PREP; [ | discriminate].
  unfold LGS.prepare_ascii in PREP. rewrite LGS.prepare_Some in PREP.
  destruct PREP as (-> & _). now injection PREPARED as <-.
Qed.

Theorem scan_correct (rules : list Rule) (runtime : Runtime) (cs : list ascii) (ts : list (nat * list ascii))
  (PREPARED : prepare rules = Some runtime)
  : scan runtime cs = Some ts <-> lexes rules cs ts.
Proof.
  obtain (PREP & GENERATED) with PREPARED by prepare_spec.
  unfold scan. rewrite LGS.scan_runtime_spec with (GENERATED := GENERATED) by apply LGS.ascii_encode_injective.
  exact (@LGS.scan_all_correct ascii LGS.ascii_hasEqDec LGS.ascii_alphabet rules _ LGS.ascii_alphabet_complete PREP cs ts).
Qed.

Corollary scan_rejects (rules : list Rule) (runtime : Runtime) (cs : list ascii)
  (PREPARED : prepare rules = Some runtime)
  : scan runtime cs = None <-> forall ts, ~ lexes rules cs ts.
Proof.
  obtain (PREP & GENERATED) with PREPARED by prepare_spec.
  unfold scan. rewrite LGS.scan_runtime_spec with (GENERATED := GENERATED) by apply LGS.ascii_encode_injective.
  exact (@LGS.scan_all_rejects ascii LGS.ascii_hasEqDec LGS.ascii_alphabet rules _ LGS.ascii_alphabet_complete PREP cs).
Qed.

Lemma maximal_unique (rules : list Rule) (cs : list ascii) (tag : nat) (word : list ascii) (suffix : list ascii) (tag' : nat) (word' : list ascii) (suffix' : list ascii)
  (TOKEN : LGS.maximal_munch rules cs tag word suffix)
  (TOKEN' : LGS.maximal_munch rules cs tag' word' suffix')
  : tag = tag' /\ word = word' /\ suffix = suffix'.
Proof.
  destruct TOKEN as [i e -> EQ NE RULE MATCH FIRST LONGEST].
  destruct TOKEN' as [i' e' -> EQ' NE' RULE' MATCH' FIRST' LONGEST'].
  obtain IN with RULE by L.nth_error_In. obtain IN' with RULE' by L.nth_error_In.
  obtain LE with EQ' IN' MATCH' by LONGEST. obtain LE' with EQ IN MATCH by LONGEST'.
  assert (SPLIT : word ++ suffix = word' ++ suffix') by congruence.
  assert (LEN : length word = length word') by lia.
  obtain (-> & ->) with SPLIT LEN by L.app_eq_length_inv.
  destruct (Nat.lt_trichotomy i i') as [LT | [-> | GT]].
  - contradiction (FIRST' i LT e RULE MATCH).
  - now splits.
  - contradiction (FIRST i' GT e' RULE' MATCH').
Qed.

Corollary lexes_consumes (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  induction LEXES as [ | cs tag word suffix ts [i e TAG EQ NE RULE MATCH FIRST LONGEST] REST IH]; [reflexivity | ].
  simpl. now rewrite IH.
Qed.

(** No maximal munch starts at the end of the input. The trailing and
    modal backends apply this to the plain match inside their tokens. *)
Lemma maximal_nil (rules : list Rule) (tag : nat) (word : list ascii) (suffix : list ascii)
  (TOKEN : LGS.maximal_munch rules [] tag word suffix)
  : False.
Proof.
  destruct TOKEN as [i e TAG EQ NE RULE MATCH FIRST LONGEST]. symmetry in EQ.
  obtain (EMPTY & _) with EQ by L.app_eq_nil. contradiction.
Qed.

Lemma lexes_functional (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii)) (ts' : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  (LEXES' : lexes rules cs ts')
  : ts = ts'.
Proof.
  revert ts' LEXES'. induction LEXES as [ | cs tag word suffix ts TOKEN REST IH]; intros ts' LEXES'; inv LEXES'; try reflexivity.
  - contradiction (maximal_nil _ _ _ _ TOKEN).
  - contradiction (maximal_nil _ _ _ _ TOKEN).
  - obtain (-> & -> & ->) with TOKEN TOKEN0 by maximal_unique. f_equal. now apply IH.
Qed.

End PlainBackend.

Module TrailingBackend <: LexerBackend.

Definition Rule : Type :=
  LGS2.Rule ascii.

Definition Runtime : Type :=
  LGS2.RuntimeTable.

Definition prepare : list Rule -> option Runtime :=
  LGS2.prepare_ascii.

Definition scan : Runtime -> list ascii -> option (list (nat * list ascii)) :=
  LGS2.scan_ascii.

Definition lexes : list Rule -> list ascii -> list (nat * list ascii) -> Prop :=
  LGS2.lexes.

Corollary scan_correct (rules : list Rule) (runtime : Runtime) (cs : list ascii) (ts : list (nat * list ascii))
  (PREPARED : prepare rules = Some runtime)
  : scan runtime cs = Some ts <-> lexes rules cs ts.
Proof.
  exact (LGS2.prepare_ascii_correct rules runtime cs ts PREPARED).
Qed.

Corollary scan_rejects (rules : list Rule) (runtime : Runtime) (cs : list ascii)
  (PREPARED : prepare rules = Some runtime)
  : scan runtime cs = None <-> forall ts, ~ lexes rules cs ts.
Proof.
  exact (LGS2.prepare_ascii_rejects rules runtime cs PREPARED).
Qed.

Lemma maximal_unique (rules : list Rule) (cs : list ascii) (tag : nat) (word : list ascii) (suffix : list ascii) (tag' : nat) (word' : list ascii) (suffix' : list ascii)
  (TOKEN : LGS2.maximal_munch rules cs tag word suffix)
  (TOKEN' : LGS2.maximal_munch rules cs tag' word' suffix')
  : tag = tag' /\ word = word' /\ suffix = suffix'.
Proof.
  destruct TOKEN as [i r full ctx tail -> RULE FULL BOUNDARY -> NE].
  destruct TOKEN' as [i' r' full' ctx' tail' -> RULE' FULL' BOUNDARY' -> NE'].
  obtain (EQ & -> & ->) with FULL FULL' by PlainBackend.maximal_unique.
  injection EQ as ->. rewrite RULE' in RULE. injection RULE as <-.
  obtain (-> & ->) with BOUNDARY BOUNDARY' by LGS2.longest_split_unique. now splits.
Qed.

Lemma token_split (rules : list Rule) (cs : list ascii) (tag : nat) (word : list ascii) (suffix : list ascii)
  (TOKEN : LGS2.maximal_munch rules cs tag word suffix)
  : cs = word ++ suffix /\ word ≠ [].
Proof.
  destruct TOKEN as [i r full ctx tail TAG RULE FULL BOUNDARY -> NE].
  destruct FULL as [j e TAG' EQ _ _ _ _ _]. destruct BOUNDARY as [SPLIT _ _ _].
  split; [now rewrite EQ, SPLIT, L.app_assoc | exact NE].
Qed.

Lemma lexes_consumes (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  induction LEXES as [ | cs tag word suffix ts TOKEN REST IH]; [reflexivity | ].
  obtain (-> & _) with TOKEN by token_split. simpl. now rewrite IH.
Qed.

Corollary _no_empty (rules : list Rule) (tag : nat) (word : list ascii) (suffix : list ascii)
  (TOKEN : LGS2.maximal_munch rules [] tag word suffix)
  : False.
Proof.
  destruct TOKEN as [i r full ctx tail _ _ FULL _ _ _]. exact (PlainBackend.maximal_nil _ _ _ _ FULL).
Qed.

Lemma lexes_functional (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii)) (ts' : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  (LEXES' : lexes rules cs ts')
  : ts = ts'.
Proof.
  revert ts' LEXES'. induction LEXES as [ | cs tag word suffix ts TOKEN REST IH]; intros ts' LEXES'; inv LEXES'; try reflexivity.
  - contradiction (_no_empty _ _ _ _ TOKEN).
  - contradiction (_no_empty _ _ _ _ TOKEN).
  - obtain (-> & -> & ->) with TOKEN TOKEN0 by maximal_unique. f_equal. now apply IH.
Qed.

End TrailingBackend.

Module RepsBackend <: LexerBackend.

#[local] Opaque LGS.build_data LGS.prepare DFA.compile_runtime LGS.scan_runtime LinearScan.scan_runtime_reps.

Definition Rule : Type :=
  PlainBackend.Rule.

Definition Runtime : Type :=
  PlainBackend.Runtime.

Definition prepare : list Rule -> option Runtime :=
  PlainBackend.prepare.

Definition scan : Runtime -> list ascii -> option (list (nat * list ascii)) :=
  LinearScan.scan_runtime_reps N_of_ascii.

Definition lexes : list Rule -> list ascii -> list (nat * list ascii) -> Prop :=
  PlainBackend.lexes.

Corollary scan_correct (rules : list Rule) (runtime : Runtime) (cs : list ascii) (ts : list (nat * list ascii))
  (PREPARED : prepare rules = Some runtime)
  : scan runtime cs = Some ts <-> lexes rules cs ts.
Proof.
  unfold scan. rewrite LinearScan.scan_runtime_reps_equiv. exact (PlainBackend.scan_correct rules runtime cs ts PREPARED).
Qed.

Corollary scan_rejects (rules : list Rule) (runtime : Runtime) (cs : list ascii)
  (PREPARED : prepare rules = Some runtime)
  : scan runtime cs = None <-> forall ts, ~ lexes rules cs ts.
Proof.
  unfold scan. rewrite LinearScan.scan_runtime_reps_equiv. exact (PlainBackend.scan_rejects rules runtime cs PREPARED).
Qed.

Corollary lexes_consumes (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  exact (PlainBackend.lexes_consumes rules cs ts LEXES).
Qed.

Corollary lexes_functional (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii)) (ts' : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  (LEXES' : lexes rules cs ts')
  : ts = ts'.
Proof.
  exact (PlainBackend.lexes_functional rules cs ts ts' LEXES LEXES').
Qed.

End RepsBackend.

(** Input supplies the grammar and classification policy. The separate
    rule argument lets a client reuse both with a different lexer. *)
Module Type FrontendRules (Backend : LexerBackend).

Parameter rules : list Backend.Rule.

End FrontendRules.

Module VerifiedFrontendOver (Backend : LexerBackend) (Input : FrontendInput) (Rules : FrontendRules Backend).

Module Original := VerifiedFrontend Input.
Import Input.
Import Original.Equality.
#[local] Open Scope type_scope.
#[local] Opaque PGS.run PGS.build Original.convert.

#[projections(primitive)]
Record PreparedFrontend : Type :=
  mk_frontend
  { lexer : Backend.Runtime
  ; parser : PGS.PreparedParser N T
  ; lexer_generated : Backend.prepare Rules.rules = Some lexer
  ; parser_generated : PGS.build grammar = inr parser.(PGS.prepared_table)
  } as prepared.

Definition run (prepared : PreparedFrontend) : list ascii -> Original.Failure + raw_parse_tree N T :=
  Original.run_using (Backend.scan prepared.(lexer)) (PGS.run prepared.(parser)).

Variant selected_source_parse_tree (cs : list ascii) (tau : raw_parse_tree N T) : Prop :=
  | selected_source_parse_tree_intro (lexemes : list Original.Lexeme) (x : list T)
    (LEXES : Backend.lexes Rules.rules cs lexemes)
    (CLASSIFIES : Original.convert lexemes = Some x)
    (TREE : AdvancedPGS.selected_parse_tree grammar x tau).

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

Theorem run_selected_iff (prepared : PreparedFrontend) (cs : list ascii) (tau : raw_parse_tree N T)
  : run prepared cs = inr tau <-> selected_source_parse_tree cs tau.
Proof.
  unfold run, Original.run_using. split.
  - destruct (Backend.scan prepared.(lexer) cs) as [lexemes | ] eqn: LEXER; [ | discriminate].
    destruct (Original.convert lexemes) as [x | ] eqn: CLASSIFIES; [ | discriminate].
    destruct (PGS.run prepared.(parser) x) as [error | tau'] eqn: PARSER; [discriminate | ].
    intros EQ. injection EQ as <-. econs; [ | exact CLASSIFIES | ].
    + now rewrite <- Backend.scan_correct with (r := prepared.(lexer)) by exact prepared.(lexer_generated).
    + now rewrite <- parse_selected_iff with (prepared := prepared).
  - intros [lexemes x LEXES CLASSIFIES TREE].
    rewrite <- Backend.scan_correct with (r := prepared.(lexer)) in LEXES by exact prepared.(lexer_generated).
    rewrite <- parse_selected_iff with (prepared := prepared) in TREE.
    now rewrite LEXES, CLASSIFIES, TREE.
Qed.

Theorem run_failure_iff (prepared : PreparedFrontend) (cs : list ascii)
  : (exists error : Original.Failure, run prepared cs = inl error) <-> ~ (exists tau : raw_parse_tree N T, selected_source_parse_tree cs tau).
Proof.
  split.
  - intros (error & FAILURE) (tau & TREE).
    rewrite <- run_selected_iff with (prepared := prepared) in TREE. congruence.
  - intros NONE. destruct (run prepared cs) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. now rewrite <- run_selected_iff with (prepared := prepared).
Qed.

End VerifiedFrontendOver.

Module Type FrontendArtifactsOver (Backend : LexerBackend) (Input : FrontendInput) (Rules : FrontendRules Backend).

Import Input.

Parameter lexer_data : Backend.Runtime.
Parameter parser : PGS.PreparedParser N T.
Parameter lexer_generated : Backend.prepare Rules.rules = Some lexer_data.
Parameter parser_generated : PGS.build grammar = inr parser.(PGS.prepared_table).

End FrontendArtifactsOver.

Module CompiledFrontendOver (Backend : LexerBackend) (Input : FrontendInput) (Rules : FrontendRules Backend) (Artifacts : FrontendArtifactsOver Backend Input Rules).

Module Generator := VerifiedFrontendOver Backend Input Rules.
Import Input.

Definition prepared : Generator.PreparedFrontend :=
  Generator.mk_frontend Artifacts.lexer_data Artifacts.parser Artifacts.lexer_generated Artifacts.parser_generated.

Definition run : list ascii -> Generator.Original.Failure + raw_parse_tree N T :=
  Generator.run prepared.

Definition run_string (source : string) : Generator.Original.Failure + raw_parse_tree N T :=
  run (list_ascii_of_string source).

Corollary run_selected_iff (cs : list ascii) (tau : raw_parse_tree N T)
  : run cs = inr tau <-> Generator.selected_source_parse_tree cs tau.
Proof.
  exact (Generator.run_selected_iff prepared cs tau).
Qed.

Corollary run_failure_iff (cs : list ascii)
  : (exists error, run cs = inl error) <-> ~ (exists tau, Generator.selected_source_parse_tree cs tau).
Proof.
  exact (Generator.run_failure_iff prepared cs).
Qed.

End CompiledFrontendOver.
