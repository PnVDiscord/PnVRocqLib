Require Import Stdlib.ZArith.ZArith.
Require Import PnV.System.FrontendSemantics.
Require Import PnV.System.FrontendFeedback.
Require Import PnV.System.PGSCheckpointDiagnostics.

Import FactsAboutCFG.
Import ListNotations.

Module CalculatorInput <: FrontendInput.

Definition N : Type :=
  nat.

Definition T : Type :=
  nat.

#[global]
Instance N_isPoset : isPoset N :=
  nat_isPoset.

#[global]
Instance T_isPoset : isPoset T :=
  nat_isPoset.

#[global]
Instance HsOrd_N : HsOrd N :=
  HsOrd_nat.

#[global]
Instance HsOrd_T : HsOrd T :=
  HsOrd_nat.

(** Terminal zero is a decimal literal. Terminals 1 through 6 are
    plus, minus, times, divide and the two parentheses. *)
Definition priority (t : T) : option (nat * CFG.assoc) :=
  match t with
  | 1 | 2 => Some (0, CFG.LeftAssoc)
  | 3 | 4 => Some (1, CFG.LeftAssoc)
  | _ => None
  end.

Definition rule_priority (rho : N * list (N + T)) : option nat :=
  match snd rho with
  | [inl _; inr t; inl _] => fmap fst (priority t)
  | _ => None
  end.

Definition binary (t : T) : N * list (N + T) :=
  (0, [inl 0; inr t; inl 0]).

Definition grammar : CFG.t N T :=
  CFG.mk N T [0] [0; 1; 2; 3; 4; 5; 6] [(0, [inr 0]); binary 1; binary 2; binary 3; binary 4; (0, [inr 5; inl 0; inr 6])] 0 priority rule_priority.

Definition one_or_more (codes : list nat) : regex ascii :=
  let e := L.fold_right Re.Union Re.Null (L.map (fun n => Re.Char (ascii_of_nat n)) codes) in Re.Append e (Re.Star e).

Definition rules : list (regex ascii) :=
  [one_or_more (L.seq 48 10); Re.Char "+"%char; Re.Char "-"%char; Re.Char "*"%char; Re.Char "/"%char; Re.Char "("%char; Re.Char ")"%char; one_or_more [9; 10; 13; 32]].

Definition classify (lexeme : nat * list ascii) : option (list T) :=
  match fst lexeme with
  | 8 => Some []
  | S t => if Nat.ltb t 7 then Some [t] else None
  | 0 => None
  end.

End CalculatorInput.

Module CalculatorKinds := IdentityKinds CalculatorInput.

Module CalculatorGenerated <: FrontendArtifacts CalculatorInput.

Import CalculatorInput.
Module Import Equality := FrontendEquality CalculatorInput.

Definition lexer_data : DFA.Table ascii :=
  LGS.build_data LGS.ascii_alphabet rules.

Definition lexer_runtime_data : DFA.RuntimeTable :=
  Eval vm_compute in DFA.compile_runtime N_of_ascii lexer_data.

Corollary lexer_runtime_generated
  : DFA.compile_runtime N_of_ascii lexer_data = lexer_runtime_data.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary lexer_generated
  : LGS.prepare_ascii rules = Some (DFA.table_to_dfa lexer_data).
Proof.
  unfold LGS.prepare_ascii. eapply LGS.prepare_from_runtime with (encode := N_of_ascii) (runtime := lexer_runtime_data).
  - reflexivity.
  - exact lexer_runtime_generated.
  - vm_compute. reflexivity.
Qed.

Definition parser_data : PGS.Parser N T :=
  Eval vm_compute in either (fun _ => PGS.mk 0 [] []) id (PGS.build grammar).

Corollary parser_generated
  : PGS.build grammar = inr parser_data.
Proof.
  vm_compute. reflexivity.
Qed.

Definition parser_start : nat :=
  parser_data.(PGS.start_state).

Corollary parser_starts
  : parser_data.(PGS.start_state) = parser_start.
Proof.
  reflexivity.
Qed.

Definition runtime_data : PGS.RuntimeTable N T :=
  Eval vm_compute in PGS.compile_runtime parser_data.

Corollary runtime_generated
  : PGS.compile_runtime parser_data = runtime_data.
Proof.
  vm_compute. reflexivity.
Qed.

Definition terminal_encoder_data : SymbolDictionary.Encoder (T_aug T) :=
  Eval vm_compute in SymbolDictionary.compile_encoder (fst (fst runtime_data)).

Corollary terminal_encoder_generated
  : SymbolDictionary.compile_encoder (fst (fst runtime_data)) = terminal_encoder_data.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary parser_terminates
  : PGS.initial_termination parser_data.
Proof.
  apply PGS.generate_initial_certificate_checked. vm_compute. reflexivity.
Qed.

End CalculatorGenerated.

Module CalculatorActions <: FrontendSemantics CalculatorInput CalculatorKinds.

Import CalculatorInput.

Definition sem (_ : N_aug N) : Type :=
  Z.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation ssem := (@symbol_sem N T (Token.t CalculatorKinds.t) sem).

Definition decimal (s : string) : Z :=
  L.fold_left (fun z => fun c => (10 * z + Z.of_nat (nat_of_ascii c - 48))%Z) (list_ascii_of_string s) 0%Z.

(** Integer division truncates towards zero and gives zero on a zero divisor. *)
Definition action (A : N_aug N) (omega : list Sigma) : hlist ssem omega -> option (sem A) :=
  match omega as omega' return hlist ssem omega' -> option (sem A) with
  | [inr _] => fun args => Some (decimal (fst args).(Token.lexeme))
  | [inl _; inr (of_T t); inl _] => fun args => fmap (fun op => op (fst args) (fst (snd (snd args)))) (L.nth_error [Z.add; Z.sub; Z.mul; Z.quot] (t - 1))
  | [inr _; inl _; inr _] => fun args => Some (fst (snd args))
  | _ => fun _ => None
  end.

Lemma action_total (A : N_aug N) (omega : list Sigma) (args : hlist ssem omega)
  (RULE : L.In (A, omega) (production_rules (G_aug grammar)))
  (SOURCE : A ≠ start_symbol')
  : action A omega args ≠ None.
Proof.
  repeat destruct RULE as [EQ | RULE]; try contradiction.
  all: injection EQ as <- <-; try contradiction; discriminate.
Qed.

End CalculatorActions.

Module CalculatorTokens := TokenFrontend CalculatorInput CalculatorGenerated CalculatorKinds.
Module Calculator := CompiledSemantics CalculatorInput CalculatorGenerated CalculatorKinds CalculatorTokens CalculatorActions.

Example calculator_rejects_unknown_character
  : Calculator.run_string "2?3" = inl (Calculator.FrontendFailure LexicalFailure).
Proof.
  vm_compute. reflexivity.
Qed.

Example calculator_rejects_incomplete_expression
  : exists q, Calculator.run_string "2+" = inl (Calculator.FrontendFailure (SyntaxFailure (PGS.UnexpectedToken q EOF))).
Proof.
  eexists. vm_compute. reflexivity.
Qed.

Example calculator_no_selected_tree
  : ~ (exists tau, CalculatorTokens.Core.selected_source_parse_tree (list_ascii_of_string "2+") tau).
Proof.
  rewrite <- Calculator.run_ast_total_failure_iff.
  destruct calculator_rejects_incomplete_expression as (q & FAIL).
  exists (SyntaxFailure (PGS.UnexpectedToken q EOF)).
  now rewrite Calculator.run_ast_total_failure, <- Calculator.run_ast_frontend_failure.
Qed.

Example calculator_priority
  : Calculator.run_string "1+2*3" = inr 7%Z.
Proof.
  vm_compute. reflexivity.
Qed.

Example calculator_left
  : Calculator.run_string "1-2-3" = inr (-4)%Z.
Proof.
  vm_compute. reflexivity.
Qed.

Example calculator_grouping
  : Calculator.run_ast_total (list_ascii_of_string " (12 + 4) / 2 ") = inr 8%Z.
Proof.
  vm_compute. reflexivity.
Qed.

Module CalculatorStream := StreamingFrontend CalculatorInput CalculatorGenerated CalculatorKinds CalculatorTokens.

Example stream_spellings
  : fmap (fun tau => L.map Token.lexeme (TokenTree.tokens tau)) (CalculatorStream.run_stream (list_ascii_of_string " 12+003 ")) = inr ["12"%string; "+"%string; "003"%string].
Proof.
  vm_compute. reflexivity.
Qed.

(** A lexical error outranks the earlier parser error on the closing
    parenthesis, as in the original batch pipeline. *)
Example stream_error_precedence
  : CalculatorStream.run_stream (list_ascii_of_string "1+)?") = inl LexicalFailure.
Proof.
  vm_compute. reflexivity.
Qed.

Module Nonassociative.

(** Terminal zero is a number and terminal one a nonassociative comparison
    operator whose rank equals that of the comparison production. *)
Definition grammar : CFG.t nat nat :=
  CFG.mk nat nat [0] [0; 1] [(0, [inr 0]); CalculatorInput.binary 1] 0 (fun t => if Nat.eqb t 1 then Some (0, CFG.NonAssoc) else None) CalculatorInput.rule_priority.

Example tie_disables_defaults
  : PGSDefault.no_ties grammar = false.
Proof.
  vm_compute. reflexivity.
Qed.

(** The second comparison is a blocked cell. The preceding complete
    comparison may end here, but another comparison cannot follow it. *)
Example blocked_expected_eof
  : match PGS.build_prepared grammar with inl _ => None | inr prepared => either (fun info => Some (info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index), info.(PGSCheckpointDiagnostics.expected_tokens))) (fun _ => None) (PGSCheckpointDiagnostics.run_with_expected grammar prepared [0; 1; 0; 1; 0]) end = Some (3, [EOF]).
Proof.
  vm_compute. reflexivity.
Qed.

End Nonassociative.
