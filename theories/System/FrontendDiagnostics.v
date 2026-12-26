Require Import Stdlib.NArith.BinNat.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.System.Scan.
Require Import PnV.System.AdvancedPGS.
Require Import PnV.System.VerifiedFrontend.
Require Import PnV.System.PGSCheckpointExpected.
Require Import PnV.System.PGSCheckpointViability.
Require Import PnV.System.PGSCheckpointLanguage.
Require Import PnV.System.PGSCheckpointDiagnostics.

Module CompiledDiagnostics (Input : FrontendInput) (Artifacts : FrontendArtifacts Input) (Core : CompiledInterface PlainBackend Input Input Artifacts).

Module Source.

Import Input.
Import FactsAboutCFG.
Import PGSCheckpoint.
Import PGSCheckpointDiagnostics.
Import Core.Generator.Equality.
#[local] Infix "\in" := E.In.

#[projections(primitive)]
Record position : Type :=
  mkPosition
  { number : nat
  ; offset : nat
  } as p.

Definition initial : position :=
  mkPosition 0 0.

(** Unary addition recurses on its first argument. The lexeme length
    comes first, so each step shares the previous offset. *)
Definition advance (p : position) (lexeme : Core.Generator.Lexeme) : position :=
  mkPosition (S p.(number)) (length (snd lexeme) + p.(offset)).

Definition line_column (cs : list ascii) (offset : nat) : nat * nat :=
  let step := fun '(line, column) => fun c => if Ascii.eqb c (ascii_of_nat 10) then (S line, 1) else (line, S column) in
  L.fold_left step (L.firstn offset cs) (1, 1).

(** A line feed starts a new line. Count columns in bytes, with
    one-based coordinates and offsets clamped to the source length. *)
Fixpoint width (reversed : list ascii) {struct reversed} : nat :=
  match reversed with
  | [] => 0
  | c :: rest => if Ascii.eqb c (ascii_of_nat 10) then 0 else S (width rest)
  end.

Theorem line_column_spec (cs : list ascii) (offset : nat)
  : let before := L.firstn offset cs in line_column cs offset = (S (length (L.filter (fun c => Ascii.eqb c (ascii_of_nat 10)) before)), S (width (L.rev before))).
Proof.
  unfold line_column. generalize (L.firstn offset cs). intros before.
  induction before as [ | c before IH] using L.rev_ind; [reflexivity | ].
  rewrite L.fold_left_app, IH, L.filter_app, L.length_app, L.rev_app_distr.
  cbn [L.fold_left L.rev L.app L.filter width]. destruct (Ascii.eqb c (ascii_of_nat 10)); simpl; f_equal; lia.
Qed.

Variant LocatedFailure : Type :=
  | LexicalFailureAt (offset : nat)
  | ClassificationFailureAt (p : position) (lexeme : Core.Generator.Lexeme)
  | SyntaxFailureAt (p : position) (info : SyntaxErrorInfo N T).

Definition erase_location (result : LocatedFailure + raw_parse_tree N T) : Core.Generator.Failure + raw_parse_tree N T :=
  match result with
  | inl (LexicalFailureAt _) => inl LexicalFailure
  | inl (ClassificationFailureAt _ _) => inl ClassificationFailure
  | inl (SyntaxFailureAt _ info) => inl (SyntaxFailure info.(details).(failure_error))
  | inr tau => inr tau
  end.

(** One origin per emitted token, including repeated origins. Skipped
    lexemes still advance both the byte offset and the lexeme number. *)
Fixpoint located_convert (p : position) (lexemes : list Core.Generator.Lexeme) {struct lexemes} : (position * Core.Generator.Lexeme) + list (T * position) :=
  match lexemes with
  | [] => inr []
  | lexeme :: rest =>
    match classify lexeme with
    | None => inl (p, lexeme)
    | Some x => fmap (L.app (L.map (fun t => (t, p)) x)) (located_convert (advance p lexeme) rest)
    end
  end.

Lemma located_convert_erases (p : position) (lexemes : list Core.Generator.Lexeme)
  : either (fun _ => None) (fun ts => Some (L.map fst ts)) (located_convert p lexemes) = Core.Generator.convert lexemes.
Proof.
  unfold Core.Generator.convert. revert p. induction lexemes as [ | lexeme rest IH]; intros p; [reflexivity | ].
  rewrite Core.Generator.convert_using_cons. cbn [located_convert]. rewrite <- IH with (p := advance p lexeme).
  destruct (classify lexeme) as [x | ]; [ | reflexivity].
  destruct (located_convert (advance p lexeme) rest) as [error | ts]; [reflexivity | ].
  change (Some (L.map fst (L.map (fun t => (t, p)) x ++ ts)) = Some (x ++ L.map fst ts)).
  rewrite L.map_app, L.map_map. f_equal. f_equal. apply L.map_id.
Qed.

Theorem classification_failure_spec (p : position) (lexemes : list Core.Generator.Lexeme) (p' : position) (lexeme : Core.Generator.Lexeme)
  (ERROR : located_convert p lexemes = inl (p', lexeme))
  : exists before, exists after, lexemes = before ++ lexeme :: after /\ p' = L.fold_left advance before p /\ classify lexeme = None /\ L.Forall (fun entry => (classify entry ≠ None)%type) before.
Proof.
  revert p ERROR. induction lexemes as [ | entry rest IH]; intros p ERROR; [discriminate | ].
  cbn [located_convert] in ERROR. destruct (classify entry) as [x | ] eqn: TOKEN.
  - destruct (located_convert (advance p entry) rest) as [[p'' entry'] | ts] eqn: MORE; [ | discriminate].
    inv ERROR. obtain (before & after & -> & -> & BAD & OK) with MORE by IH.
    exists (entry :: before), after. splits; try reflexivity; [exact BAD | ]. econs; [congruence | exact OK].
  - inv ERROR. exists [], rest. splits; try reflexivity; [exact TOKEN | econs].
Qed.

Lemma classification_failure_first (p : position) (before : list Core.Generator.Lexeme) (lexeme : Core.Generator.Lexeme) (after : list Core.Generator.Lexeme)
  (BAD : classify lexeme = None)
  (OK : L.Forall (fun entry => (classify entry ≠ None)%type) before)
  : located_convert p (before ++ lexeme :: after) = inl (L.fold_left advance before p, lexeme).
Proof.
  revert p. induction OK as [ | entry before GOOD OK IH]; intros p.
  - simpl. now rewrite BAD.
  - cbn [L.app located_convert L.fold_left]. destruct (classify entry); [now rewrite IH | contradiction].
Qed.

Definition origin (cs : list ascii) (lexemes : list Core.Generator.Lexeme) (ts : list (T * position)) (index : nat) : position :=
  maybe (mkPosition (length lexemes) (length cs)) snd (L.nth_error ts index).

Lemma advance_prefix (p : position) (before : list Core.Generator.Lexeme)
  : L.fold_left advance before p = mkPosition (p.(number) + length before) (p.(offset) + length (L.concat (L.map snd before))).
Proof.
  revert p. induction before as [ | lexeme before IH]; intros p.
  - simpl. now rewrite !Nat.add_0_r.
  - simpl. rewrite IH, L.length_app. simpl. f_equal; lia.
Qed.

(** A successful token may be any member of the list emitted by its
    lexeme. Earlier lexemes may themselves emit zero or many tokens. *)
Lemma located_convert_origin (p : position) (lexemes : list Core.Generator.Lexeme) (ts : list (T * position)) (i : nat) (t : T) (p' : position)
  (CONVERT : located_convert p lexemes = inr ts)
  (AT : L.nth_error ts i = Some (t, p'))
  : exists before, exists lexeme, exists after, exists x, exists y, exists j, lexemes = before ++ lexeme :: after /\ Core.Generator.convert before = Some x /\ classify lexeme = Some y /\ i = length x + j /\ L.nth_error y j = Some t /\ p' = L.fold_left advance before p.
Proof.
  revert p ts i CONVERT AT. induction lexemes as [ | entry rest IH]; intros p ts i CONVERT AT.
  - injection CONVERT as <-. destruct i; discriminate.
  - cbn [located_convert] in CONVERT. destruct (classify entry) as [x | ] eqn: ENTRY; [ | discriminate].
    destruct (located_convert (advance p entry) rest) as [error | ts'] eqn: MORE; [discriminate | ].
    injection CONVERT as <-. destruct (Nat.lt_ge_cases i (length x)) as [HEAD | TAIL].
    + rewrite L.nth_error_app1, L.nth_error_map in AT by now rewrite L.length_map.
      destruct (L.nth_error x i) as [t' | ] eqn: TOKEN; [ | discriminate]. injection AT as -> ->.
      exists [], entry, rest, [], x, i. now splits.
    + rewrite L.nth_error_app2, L.length_map in AT by now rewrite L.length_map.
      obtain (before & lexeme & after & y & z & j & -> & PREFIX & CLASSIFY & INDEX & TOKEN & POS) with MORE AT by IH.
      exists (entry :: before), lexeme, after, (x ++ y), z, j. splits; try assumption; try reflexivity.
      * unfold Core.Generator.convert in PREFIX |- *. rewrite Core.Generator.convert_using_cons, ENTRY, PREFIX. reflexivity.
      * rewrite L.length_app. lia.
Qed.

Variant token_position (cs : list ascii) (lexemes : list Core.Generator.Lexeme) (x : list T) (i : nat) (p : position) : Prop :=
  | token_position_here (before : list Core.Generator.Lexeme) (lexeme : Core.Generator.Lexeme) (after : list Core.Generator.Lexeme) (y : list T) (z : list T) (j : nat) (t : T)
    (LEXEMES : lexemes = before ++ lexeme :: after)
    (PREFIX : Core.Generator.convert before = Some y)
    (CLASSIFY : classify lexeme = Some z)
    (INDEX : i = length y + j)
    (EMITTED : L.nth_error z j = Some t)
    (TOKEN : L.nth_error x i = Some t)
    (NUMBER : p.(number) = length before)
    (OFFSET : p.(offset) = length (L.concat (L.map snd before)))
    (SOURCE : cs = L.concat (L.map snd before) ++ snd lexeme ++ L.concat (L.map snd after))
  | token_position_eof
    (INDEX : i = length x)
    (NUMBER : p.(number) = length lexemes)
    (OFFSET : p.(offset) = length cs).

Lemma origin_spec (cs : list ascii) (lexemes : list Core.Generator.Lexeme) (ts : list (T * position)) (i : nat)
  (SOURCE : L.concat (L.map snd lexemes) = cs)
  (CONVERT : located_convert initial lexemes = inr ts)
  (BOUND : i <= length ts)
  : token_position cs lexemes (L.map fst ts) i (origin cs lexemes ts i).
Proof.
  unfold origin. destruct (L.nth_error ts i) as [[t p] | ] eqn: AT.
  - obtain (before & lexeme & after & x & y & j & LEXEMES & PREFIX & CLASSIFY & INDEX & EMITTED & POS) with CONVERT AT by located_convert_origin.
    rewrite advance_prefix in POS. subst p. rewrite LEXEMES, L.map_app, L.concat_app in SOURCE.
    eapply token_position_here; [exact LEXEMES | exact PREFIX | exact CLASSIFY | exact INDEX | exact EMITTED | | reflexivity | reflexivity | exact (eq_sym SOURCE)].
    now rewrite L.nth_error_map, AT.
  - rewrite L.nth_error_None in AT. econs 2; [ | reflexivity | reflexivity].
    rewrite L.length_map. lia.
Qed.

Definition report (parser : PGS.PreparedParser N T) (cs : list ascii) (lexemes : list Core.Generator.Lexeme) : LocatedFailure + raw_parse_tree N T :=
  match located_convert initial lexemes with
  | inl (p, lexeme) => inl (ClassificationFailureAt p lexeme)
  | inr ts => either (fun info => inl (SyntaxFailureAt (origin cs lexemes ts info.(details).(token_index)) info)) inr (run_with_expected grammar parser (L.map fst ts))
  end.

Definition finish (parser : PGS.PreparedParser N T) (cs : list ascii) (result : list Core.Generator.Lexeme * list ascii) : LocatedFailure + raw_parse_tree N T :=
  let (lexemes, rest) := result in
  if L.null rest then report parser cs lexemes else inl (LexicalFailureAt (length cs - length rest)).

Definition run_located (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) : LocatedFailure + raw_parse_tree N T :=
  finish prepared.(Core.Generator.parser) cs (LGS.scan_until prepared.(Core.Generator.lexer) cs).

Lemma report_erases (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) (lexemes : list Core.Generator.Lexeme)
  : erase_location (report prepared.(Core.Generator.parser) cs lexemes) = match Core.Generator.convert lexemes with None => inl ClassificationFailure | Some x => either (fun error => inl (SyntaxFailure error)) inr (PGS.run prepared.(Core.Generator.parser) x) end.
Proof.
  unfold report. rewrite <- located_convert_erases with (p := initial).
  destruct (located_convert initial lexemes) as [[p lexeme] | ts]; [reflexivity | ].
  cbn [either B.either].
  unfold N_hasEqDec, T_hasEqDec.
  rewrite <- run_with_expected_erases with (G := grammar).
  now destruct (run_with_expected grammar prepared.(Core.Generator.parser) (L.map fst ts)).
Qed.

Theorem run_located_erases (prepared : Core.Generator.PreparedFrontend) (cs : list ascii)
  : erase_location (run_located prepared cs) = Core.Generator.run prepared cs.
Proof.
  unfold run_located, finish, Core.Generator.run, Core.Generator.run_using, PlainBackend.scan, PlainScanner.scan. rewrite LGS.scan_all_until.
  destruct (LGS.scan_until prepared.(Core.Generator.lexer) cs) as [lexemes [ | c rest]]; [apply report_erases | reflexivity].
Qed.

#[local] Opaque LGS.build LGS.build_data LGS.prepare.

Theorem lexical_failure_at_iff (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) (offset : nat)
  : run_located prepared cs = inl (LexicalFailureAt offset) <-> (exists lexemes, exists rest, LGS.lexes_until rules cs lexemes rest /\ LGS.stuck rules rest /\ offset = length cs - length rest).
Proof.
  pose proof (@LGS.scan_until_correct ascii LGS.ascii_hasEqDec LGS.ascii_alphabet rules prepared.(Core.Generator.lexer) LGS.ascii_alphabet_complete prepared.(Core.Generator.lexer_generated)) as CORRECT.
  unfold run_located, finish. split.
  - destruct (LGS.scan_until prepared.(Core.Generator.lexer) cs) as [lexemes [ | c rest]] eqn: SCAN.
    + cbn [L.null]. unfold report. destruct (located_convert initial lexemes) as [[p lexeme] | ts]; [discriminate | ].
      destruct (run_with_expected grammar prepared.(Core.Generator.parser) (L.map fst ts)); discriminate.
    + intros EQ. injection EQ as <-. exists lexemes, (c :: rest).
      rewrite CORRECT in SCAN.
      destruct SCAN as (PREFIX & [EMPTY | BAD]); [discriminate | now splits].
  - intros (lexemes & rest & PREFIX & BAD & ->).
    assert (SCAN : LGS.scan_until prepared.(Core.Generator.lexer) cs = (lexemes, rest)).
    { rewrite CORRECT. now split; [ | right]. }
    rewrite SCAN. destruct BAD as [NONEMPTY _]. destruct rest; [contradiction | reflexivity].
Qed.

Theorem classification_failure_at_iff (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) (p : position) (lexeme : Core.Generator.Lexeme)
  : run_located prepared cs = inl (ClassificationFailureAt p lexeme) <-> (exists before, exists after, LGS.lexes rules cs (before ++ lexeme :: after) /\ p = mkPosition (length before) (length (L.concat (L.map snd before))) /\ classify lexeme = None /\ L.Forall (fun entry => (classify entry ≠ None)%type) before).
Proof.
  unfold run_located, finish. split.
  - destruct (LGS.scan_until prepared.(Core.Generator.lexer) cs) as [lexemes [ | c rest]] eqn: SCAN; [ | discriminate].
    cbn [L.null]. unfold report. destruct (located_convert initial lexemes) as [[p' lexeme'] | ts] eqn: FAIL.
    + intros ERROR. inv ERROR. obtain (before & after & EQ & POS & BAD & OK) with FAIL by classification_failure_spec.
      exists before, after. rewrite advance_prefix in POS. splits; try assumption.
      rewrite <- EQ, <- Core.Generator.lex_correct with (prepared := prepared). now rewrite LGS.scan_all_scan_until.
    + destruct (run_with_expected grammar prepared.(Core.Generator.parser) (L.map fst ts)); discriminate.
  - intros (before & after & TOKENS & -> & BAD & OK).
    rewrite <- Core.Generator.lex_correct with (prepared := prepared), LGS.scan_all_scan_until in TOKENS.
    rewrite TOKENS. cbn [L.null]. unfold report.
    rewrite classification_failure_first, advance_prefix by assumption. reflexivity.
Qed.

(** This origin theorem does not need a conflict-free grammar. It
    identifies the offending lexeme or the exact end of the source. *)
Theorem syntax_error_position (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) (p : position) (info : SyntaxErrorInfo N T)
  (FAIL : run_located prepared cs = inl (SyntaxFailureAt p info))
  : exists lexemes, exists x, LGS.lexes rules cs lexemes /\ Core.Generator.convert lexemes = Some x /\ run_with_expected grammar prepared.(Core.Generator.parser) x = inl info /\ token_position cs lexemes x info.(details).(token_index) p.
Proof.
  unfold run_located, finish in FAIL.
  destruct (LGS.scan_until prepared.(Core.Generator.lexer) cs) as [lexemes [ | c rest]] eqn: SCAN; [ | discriminate].
  cbn [L.null] in FAIL. unfold report in FAIL.
  destruct (located_convert initial lexemes) as [[p' lexeme] | ts] eqn: CONVERT; [discriminate | ].
  destruct (run_with_expected grammar prepared.(Core.Generator.parser) (L.map fst ts)) as [info' | tau] eqn: SYNTAX; [ | discriminate].
  inv FAIL. rewrite <- LGS.scan_all_scan_until in SCAN.
  exists lexemes, (L.map fst ts). splits; [ | | exact SYNTAX | ].
  - now rewrite <- Core.Generator.lex_correct with (prepared := prepared).
  - rewrite <- located_convert_erases with (p := initial). now rewrite CONVERT.
  - apply origin_spec; [ | exact CONVERT | ].
    + eapply Scan.scan_all_consumes. exact SCAN.
    + obtain LOCATED with SYNTAX by run_with_expected_located.
      unfold PGSCheckpoint.run_located in LOCATED.
      obtain [x y DECOMPOSE _ COUNT _ _ _] with LOCATED by run_located_table_failure.
      pose proof (f_equal (@length T) DECOMPOSE) as SIZE. rewrite L.length_app, L.length_map in SIZE. lia.
Qed.

Lemma syntax_error_tokens (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) (p : position) (info : SyntaxErrorInfo N T)
  (FAIL : run_located prepared cs = inl (SyntaxFailureAt p info))
  : exists x, Core.Generator.source_tokens cs x /\ run_with_expected grammar prepared.(Core.Generator.parser) x = inl info.
Proof.
  obtain (lexemes & x & LEXES & CONVERT & SYNTAX & _) with FAIL by syntax_error_position.
  exists x. split; [ | exact SYNTAX].
  eapply Core.Generator.source_tokens_intro; [exact LEXES | exact CONVERT].
Qed.

(** Even with conflicts, the consumed tokens form a prefix of a sentence.
    Each reported terminal extends this prefix to another such prefix.
    A reported EOF makes the prefix itself a sentence. *)
Theorem syntax_error_sound (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) (p : position) (info : SyntaxErrorInfo N T)
  (FAIL : run_located prepared cs = inl (SyntaxFailureAt p info))
  : exists x, Core.Generator.source_tokens cs x /\ PGSCheckpointViability.language_prefix grammar (L.firstn info.(details).(token_index) x) /\ (forall t, L.In (of_T t) info.(expected_tokens) -> PGSCheckpointViability.language_prefix grammar (L.firstn info.(details).(token_index) x ++ [t])) /\ (L.In EOF info.(expected_tokens) -> L.firstn info.(details).(token_index) x \in language grammar).
Proof.
  obtain (x & TOKENS & SYNTAX) with FAIL by syntax_error_tokens.
  pose proof prepared.(Core.Generator.parser_generated) as BUILD.
  obtain LOCATED with SYNTAX by run_with_expected_located.
  obtain VIABLE with BUILD LOCATED by PGSCheckpointLanguage.syntax_error_viable.
  obtain [TERMINAL FINAL] with BUILD SYNTAX by expected_report_sound.
  exists x. splits; [exact TOKENS | exact VIABLE | exact TERMINAL | exact FINAL].
Qed.

(** Every terminal starting a continuation in the priority language
    is reported. EOF is reported exactly when the consumed prefix
    belongs to that language. *)
Theorem syntax_error_priority (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) (p : position) (info : SyntaxErrorInfo N T)
  (FAIL : run_located prepared cs = inl (SyntaxFailureAt p info))
  : exists x, Core.Generator.source_tokens cs x /\ (forall t, forall y, (L.firstn info.(details).(token_index) x ++ t :: y) \in AdvancedPGS.priority_language grammar -> L.In (of_T t) info.(expected_tokens)) /\ (L.In EOF info.(expected_tokens) <-> L.firstn info.(details).(token_index) x \in AdvancedPGS.priority_language grammar).
Proof.
  obtain (x & TOKENS & SYNTAX) with FAIL by syntax_error_tokens.
  pose proof prepared.(Core.Generator.parser_generated) as BUILD.
  obtain [TERMINAL FINAL] with BUILD SYNTAX by expected_report_priority.
  exists x. splits; [exact TOKENS | exact TERMINAL | exact FINAL].
Qed.

Theorem syntax_error_prefix (prepared : Core.Generator.PreparedFrontend) (cs : list ascii) (p : position) (info : SyntaxErrorInfo N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  (FAIL : run_located prepared cs = inl (SyntaxFailureAt p info))
  : exists x, Core.Generator.source_tokens cs x /\ PGSCheckpointViability.language_prefix grammar (L.firstn info.(details).(token_index) x) /\ match L.nth_error x info.(details).(token_index) with Some t => ~ PGSCheckpointViability.language_prefix grammar (L.firstn (S info.(details).(token_index)) x) | None => info.(details).(token_index) = length x /\ ~ x \in language grammar end /\ (forall t, L.In (of_T t) info.(expected_tokens) <-> PGSCheckpointViability.language_prefix grammar (L.firstn info.(details).(token_index) x ++ [t])) /\ (L.In EOF info.(expected_tokens) <-> L.firstn info.(details).(token_index) x \in language grammar).
Proof.
  obtain (x & TOKENS & SYNTAX) with FAIL by syntax_error_tokens.
  pose proof prepared.(Core.Generator.parser_generated) as BUILD.
  obtain LOCATED with SYNTAX by run_with_expected_located.
  obtain [VIABLE NEXT] with BUILD UNIQUE LOCATED by PGSCheckpointLanguage.syntax_error_earliest.
  obtain [TERMINAL FINAL] with BUILD UNIQUE SYNTAX by expected_report_exact.
  exists x. splits; [exact TOKENS | exact VIABLE | exact NEXT | exact TERMINAL | exact FINAL].
Qed.

End Source.

Import Source.
Import Input.
Import FactsAboutCFG.
#[local] Infix "\in" := E.In.

Definition run_located (cs : list ascii) : LocatedFailure + raw_parse_tree N T :=
  finish Core.prepared_parser cs (LGS.scan_until_runtime N_of_ascii Artifacts.lexer_runtime_data cs).

Corollary run_located_spec (cs : list ascii)
  : run_located cs = Source.run_located Core.prepared_frontend cs.
Proof.
  unfold run_located. rewrite LGS.scan_until_runtime_spec with (GENERATED := Artifacts.lexer_runtime_generated) by exact LGS.ascii_encode_injective. reflexivity.
Qed.

Corollary run_located_erases (cs : list ascii)
  : erase_location (run_located cs) = Core.run cs.
Proof.
  rewrite run_located_spec, Source.run_located_erases. symmetry. apply Core.run_equiv.
Qed.

Corollary classification_failure_at_iff (cs : list ascii) (p : position) (lexeme : Core.Generator.Lexeme)
  : run_located cs = inl (ClassificationFailureAt p lexeme) <-> (exists before, exists after, LGS.lexes rules cs (before ++ lexeme :: after) /\ p = mkPosition (length before) (length (L.concat (L.map snd before))) /\ classify lexeme = None /\ L.Forall (fun entry => (classify entry ≠ None)%type) before).
Proof.
  rewrite run_located_spec. apply Source.classification_failure_at_iff.
Qed.

Corollary syntax_error_position (cs : list ascii) (p : position) (info : PGSCheckpointDiagnostics.SyntaxErrorInfo N T)
  (FAIL : run_located cs = inl (SyntaxFailureAt p info))
  : exists lexemes, exists x, LGS.lexes rules cs lexemes /\ Core.Generator.convert lexemes = Some x /\ PGSCheckpointDiagnostics.run_with_expected grammar Core.prepared_parser x = inl info /\ token_position cs lexemes x info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) p.
Proof.
  rewrite run_located_spec in FAIL. exact (Source.syntax_error_position Core.prepared_frontend cs p info FAIL).
Qed.

Corollary syntax_error_sound (cs : list ascii) (p : position) (info : PGSCheckpointDiagnostics.SyntaxErrorInfo N T)
  (FAIL : run_located cs = inl (SyntaxFailureAt p info))
  : exists x, Core.Generator.source_tokens cs x /\ PGSCheckpointViability.language_prefix grammar (L.firstn info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) x) /\ (forall t, L.In (of_T t) info.(PGSCheckpointDiagnostics.expected_tokens) -> PGSCheckpointViability.language_prefix grammar (L.firstn info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) x ++ [t])) /\ (L.In EOF info.(PGSCheckpointDiagnostics.expected_tokens) -> L.firstn info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) x \in language grammar).
Proof.
  rewrite run_located_spec in FAIL. exact (Source.syntax_error_sound Core.prepared_frontend cs p info FAIL).
Qed.

Corollary syntax_error_priority (cs : list ascii) (p : position) (info : PGSCheckpointDiagnostics.SyntaxErrorInfo N T)
  (FAIL : run_located cs = inl (SyntaxFailureAt p info))
  : exists x, Core.Generator.source_tokens cs x /\ (forall t, forall y, (L.firstn info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) x ++ t :: y) \in AdvancedPGS.priority_language grammar -> L.In (of_T t) info.(PGSCheckpointDiagnostics.expected_tokens)) /\ (L.In EOF info.(PGSCheckpointDiagnostics.expected_tokens) <-> L.firstn info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) x \in AdvancedPGS.priority_language grammar).
Proof.
  rewrite run_located_spec in FAIL. exact (Source.syntax_error_priority Core.prepared_frontend cs p info FAIL).
Qed.

Corollary syntax_error_prefix (cs : list ascii) (p : position) (info : PGSCheckpointDiagnostics.SyntaxErrorInfo N T)
  (UNIQUE : PGS.conflict_free grammar (LALR1.construct grammar))
  (FAIL : run_located cs = inl (SyntaxFailureAt p info))
  : exists x, Core.Generator.source_tokens cs x /\ PGSCheckpointViability.language_prefix grammar (L.firstn info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) x) /\ match L.nth_error x info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) with Some t => ~ PGSCheckpointViability.language_prefix grammar (L.firstn (S info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index)) x) | None => info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) = length x /\ ~ x \in language grammar end /\ (forall t, L.In (of_T t) info.(PGSCheckpointDiagnostics.expected_tokens) <-> PGSCheckpointViability.language_prefix grammar (L.firstn info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) x ++ [t])) /\ (L.In EOF info.(PGSCheckpointDiagnostics.expected_tokens) <-> L.firstn info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index) x \in language grammar).
Proof.
  rewrite run_located_spec in FAIL. exact (Source.syntax_error_prefix Core.prepared_frontend cs p info UNIQUE FAIL).
Qed.

End CompiledDiagnostics.
