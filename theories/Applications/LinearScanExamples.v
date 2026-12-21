Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Regex.
Require Import PnV.Data.Automata.
Require Import PnV.System.LGS.
Require Import PnV.System.LinearScan.
Require Import PnV.System.FrontendBackend.
Require Import PnV.Applications.C99.

Module LinearScanExamples.

Import LinearScan.

(** The two rules are a and a*b. A run of a's has one token per
    character, yet each original scan reads to the end of the input. *)
Definition rules : list (regex bool) :=
  [Re.Char true; Re.Append (Re.Star (Re.Char true)) (Re.Char false)].

Definition table : DFA.Table bool :=
  Eval vm_compute in LGS.build_data [true; false] rules.

Definition M_ab : DFA.t nat bool :=
  DFA.table_to_dfa table.

Definition encode (c : bool) : N :=
  if c then 1%N else 0%N.

Definition runtime : DFA.RuntimeTable :=
  DFA.compile_runtime encode table.

Example generated
  : LGS.build_data [true; false] rules = table.
Proof.
  vm_compute. reflexivity.
Qed.

Example naive_quadratic
  : scan_all_cost M_ab (L.repeat true 20) = 210.
Proof.
  vm_compute. reflexivity.
Qed.

Example linear_cost
  : scan_all_reps_cost M_ab (L.repeat true 20) = 57 /\ scan_runtime_reps_cost encode runtime (L.repeat true 20) = 57.
Proof.
  vm_compute. split; reflexivity.
Qed.

Example repeated_short_tokens
  : scan_runtime_reps encode runtime (L.repeat true 20) = Some (L.repeat (1, [true]) 20).
Proof.
  vm_compute. reflexivity.
Qed.

Example longest_and_rollback
  : scan_runtime_reps encode runtime [true; true; false; true; true] = Some [(2, [true; true; false]); (1, [true]); (1, [true])].
Proof.
  vm_compute. reflexivity.
Qed.

Example rejects_empty_token
  : scan_all_reps (LGS.build [true; false] [Re.Empty]) [true] = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example rejects_unmatched_suffix
  : scan_all_reps (LGS.build [true; false] [Re.Char true]) [true; false] = None.
Proof.
  vm_compute. reflexivity.
Qed.

End LinearScanExamples.

Module C99Rules <: FrontendRules PlainBackend.

Definition rules : list PlainBackend.Rule :=
  C99Input.rules.

End C99Rules.

Module C99ArtifactsOver <: FrontendArtifactsOver PlainBackend C99Input C99Rules.

#[local] Opaque LGS.prepare_ascii DFA.compile_runtime LGS.build_data PGS.build.

Definition lexer_data : PlainBackend.Runtime :=
  C99Generated.lexer_runtime_data.

Definition parser : PGS.PreparedParser C99Input.N C99Input.T :=
  C99.prepared_parser.

Corollary lexer_generated
  : PlainBackend.prepare C99Rules.rules = Some lexer_data.
Proof.
  unfold PlainBackend.prepare, C99Rules.rules. rewrite C99Generated.lexer_generated.
  exact (f_equal Some C99Generated.lexer_runtime_generated).
Qed.

Corollary parser_generated
  : PGS.build C99Input.grammar = inr parser.(PGS.prepared_table).
Proof.
  exact C99Generated.parser_generated.
Qed.

End C99ArtifactsOver.

Module C99Over.

Import FactsAboutCFG.

Module Frontend := CompiledFrontendOver PlainBackend C99Input C99Rules C99ArtifactsOver.

(** Translate the three error constructors between generative functor
    applications. The tree and the PGS error are shared directly. *)
Definition error (e : Frontend.Generator.Original.Failure) : C99.Failure :=
  match e with
  | Frontend.Generator.Original.LexicalFailure => C99.Generator.LexicalFailure
  | Frontend.Generator.Original.ClassificationFailure => C99.Generator.ClassificationFailure
  | Frontend.Generator.Original.SyntaxFailure e' => C99.Generator.SyntaxFailure e'
  end.

Definition run (cs : list ascii) : C99.Failure + raw_parse_tree C99Input.N C99Input.T :=
  either (fun e => inl (error e)) inr (Frontend.run cs).

Corollary error_compat (result : PGS.ParseError C99Input.N C99Input.T + raw_parse_tree C99Input.N C99Input.T)
  : either (fun e => inl (C99.Generator.SyntaxFailure e)) inr result = either (fun e => inl (error e)) inr (either (fun e => inl (Frontend.Generator.Original.SyntaxFailure e)) inr result).
Proof.
  destruct result; reflexivity.
Qed.

End C99Over.

Module C99Reps.

Import FactsAboutCFG.

(** RepsBackend shares the ordinary rule and table types. Reuse both
    generated C99 tables and their provenance without regenerating them. *)
Module Frontend := CompiledFrontendOver RepsBackend C99Input C99Rules C99ArtifactsOver.

#[local] Opaque LGS.scan_runtime LGS.scan_all LinearScan.scan_runtime_reps.
#[local] Opaque PGS.run PGS.build C99.parser C99.Generator.convert C99Generated.lexer_runtime_data.

Definition lexer : list ascii -> option (list C99.Lexeme) :=
  RepsBackend.scan C99ArtifactsOver.lexer_data.

Definition cost : list ascii -> nat :=
  LinearScan.scan_runtime_reps_cost N_of_ascii C99Generated.lexer_runtime_data.

Definition run : list ascii -> C99.Failure + raw_parse_tree C99Input.N C99Input.T :=
  C99.Generator.run_using lexer C99.parser.

Corollary lexer_compat (cs : list ascii)
  : lexer cs = C99.lexer cs.
Proof.
  exact (LinearScan.scan_runtime_reps_equiv N_of_ascii C99Generated.lexer_runtime_data cs).
Qed.

Corollary lexer_equiv (cs : list ascii)
  : lexer cs = LGS.scan_all C99Generated.lexer cs.
Proof.
  rewrite lexer_compat. exact (C99.lexer_equiv cs).
Qed.

Corollary lexer_correct (cs : list ascii) (lexemes : list C99.Lexeme)
  : lexer cs = Some lexemes <-> LGS.lexes C99Input.rules cs lexemes.
Proof.
  rewrite lexer_compat. exact (C99.lexer_correct cs lexemes).
Qed.

Theorem cost_bound (cs : list ascii)
  : cost cs <= (length C99Generated.lexer_data.(DFA.table_states) + 1) * length cs.
Proof.
  unfold cost. eapply LinearScan.scan_runtime_reps_cost_bound; [apply LGS.ascii_encode_injective | exact C99Generated.lexer_runtime_generated | ].
  rewrite <- C99Generated.lexer_data_generated. apply LGS.build_isPartialDFA. apply LGS.ascii_alphabet_complete.
Qed.

Corollary run_equiv (cs : list ascii)
  : run cs = C99.run cs.
Proof.
  unfold run, C99.run, C99.Generator.run_using. now rewrite lexer_compat.
Qed.

Corollary parser_accepts (result : PGS.ParseError C99Input.N C99Input.T + raw_parse_tree C99Input.N C99Input.T) (tau : raw_parse_tree C99Input.N C99Input.T)
  : either (fun error => inl (Frontend.Generator.Original.SyntaxFailure error)) inr result = inr tau <-> either (fun error => inl (C99.Generator.SyntaxFailure error)) inr result = inr tau.
Proof.
  destruct result; simpl; intuition congruence.
Qed.

(** The compiled backend uses the prepared parser directly. Compare
    accepted trees across the two functor instances. *)
Theorem backend_compat (cs : list ascii) (tau : raw_parse_tree C99Input.N C99Input.T)
  : Frontend.run cs = inr tau <-> C99.run cs = inr tau.
Proof.
  unfold Frontend.run, Frontend.Generator.run, Frontend.Generator.Original.run_using, C99.run, C99.Generator.run_using.
  change (Frontend.Generator.Original.convert) with C99.Generator.convert.
  change (RepsBackend.scan (Frontend.Generator.lexer Frontend.prepared)) with lexer.
  rewrite lexer_compat. destruct (C99.lexer cs) as [lexemes | ]; [ | intuition discriminate].
  destruct (C99.Generator.convert lexemes) as [x | ]; [ | intuition discriminate].
  rewrite C99.parser_equiv. exact (parser_accepts (PGS.run C99.prepared_parser x) tau).
Qed.

Example hello_world_accepted
  : exists tau, Frontend.run hello_world_characters = inr tau /\ C99.source_parse_tree hello_world_characters tau.
Proof.
  destruct hello_world_parsed as (tau & RUN & TREE). exists tau. split; [now rewrite backend_compat | exact TREE].
Qed.

End C99Reps.

#[local] Opaque LGS.scan_runtime PGS.run C99.parser C99Input.classify PGS.build LGS.build_data.

Corollary plain_backend_compat (cs : list ascii)
  : C99.run cs = C99Over.run cs.
Proof.
  unfold C99.run, C99.Generator.run_using, C99Over.run, C99Over.Frontend.run, C99Over.Frontend.Generator.run, C99Over.Frontend.Generator.Original.run_using.
  change (C99Over.Frontend.Generator.Original.convert) with C99.Generator.convert.
  change (PlainBackend.scan (C99Over.Frontend.Generator.lexer C99Over.Frontend.prepared)) with C99.lexer.
  destruct (C99.lexer cs) as [lexemes | ]; [ | reflexivity].
  destruct (C99.Generator.convert lexemes) as [x | ]; [ | reflexivity].
  rewrite C99.parser_equiv. apply C99Over.error_compat.
Qed.
