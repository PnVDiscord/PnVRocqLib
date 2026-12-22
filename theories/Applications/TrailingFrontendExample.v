Require Import PnV.System.FrontendBackend.
Require Import PnV.Applications.C99.

Import FactsAboutCFG.
Import ListNotations.

Module RangeInput <: FrontendInput.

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

Definition grammar : CFG.t N T :=
  CFG.mk N T [0] [0; 1; 2] [(0, [inr 0; inr 2; inr 0]); (0, [inr 1]); (0, [inr 0])] 0 (fun _ => None) (fun _ => None).

Definition integer : regex ascii :=
  Re.Append C99Lexical.decimal_digit (Re.Star C99Lexical.decimal_digit).

Definition dot : regex ascii :=
  Re.Char "."%char.

Definition real : regex ascii :=
  Re.Append integer (Re.Append dot (Re.Star C99Lexical.decimal_digit)).

Definition range : regex ascii :=
  Re.Append dot dot.

Definition rules : list (regex ascii) :=
  [integer; real; range; integer].

Definition classify (lexeme : nat * list ascii) : option (list T) :=
  match fst lexeme with
  | 1 | 4 => Some [0]
  | 2 => Some [1]
  | 3 => Some [2]
  | _ => None
  end.

End RangeInput.

Module RangeRules <: FrontendRules TrailingBackend.

Import RangeInput.

Definition rules : list TrailingBackend.Rule :=
  [LGS2.trailing integer range; LGS2.plain real; LGS2.plain range; LGS2.plain integer].

End RangeRules.

Module RangeGenerated <: FrontendArtifactsOver TrailingBackend RangeInput RangeRules.

Import RangeInput.
Module Import Equality := FrontendEquality RangeInput.

Definition lexer_data : TrailingBackend.Runtime :=
  Eval vm_compute in maybe (LGS2.compile_runtime N_of_ascii (LGS2.build_data LGS.ascii_alphabet [])) id (TrailingBackend.prepare RangeRules.rules).

Corollary lexer_generated
  : TrailingBackend.prepare RangeRules.rules = Some lexer_data.
Proof.
  vm_compute. reflexivity.
Qed.

Definition parser_data : PGS.Parser N T :=
  Eval vm_compute in either (fun _ => PGS.mk 0 [] []) id (PGS.build grammar).

Corollary parser_terminates
  : PGS.initial_termination parser_data.
Proof.
  apply PGS.generate_initial_certificate_checked. vm_compute. reflexivity.
Qed.

Definition lexer_runtime_data : TrailingBackend.Compiled :=
  lexer_data.

Corollary lexer_runtime_generated
  : TrailingBackend.compile lexer_data = lexer_runtime_data.
Proof.
  reflexivity.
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

Corollary parser_generated
  : PGS.build grammar = inr parser_data.
Proof.
  vm_compute. reflexivity.
Qed.

End RangeGenerated.

Module RangeFrontend := CompiledFrontendOver TrailingBackend RangeInput RangeRules RangeGenerated.

Definition recognized_as (source : string) : option (list (T_aug RangeInput.T)) :=
  match RangeFrontend.run_string source with
  | inl _ => None
  | inr tau => Some (yield tau)
  end.

(** Dropping the right context lets the real-number rule consume
    the first dot. The second one then starts no lexeme. *)
Example ordinary_lexer_misses_range
  : LGS.scan_all (LGS.build LGS.ascii_alphabet RangeInput.rules) (list_ascii_of_string "1..2") = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example range_boundaries
  : TrailingBackend.scan RangeGenerated.lexer_data (list_ascii_of_string "1..2") = Some [(1, ["1"%char]); (3, ["."%char; "."%char]); (4, ["2"%char])].
Proof.
  vm_compute. reflexivity.
Qed.

Example integer_range
  : recognized_as "1..2" = Some [of_T 0; of_T 2; of_T 0].
Proof.
  vm_compute. reflexivity.
Qed.

Example fractional_part
  : recognized_as "1.5" = Some [of_T 1].
Proof.
  vm_compute. reflexivity.
Qed.

Example empty_fractional_part
  : recognized_as "1." = Some [of_T 1].
Proof.
  vm_compute. reflexivity.
Qed.

Example missing_endpoint
  : recognized_as "1.." = None.
Proof.
  vm_compute. reflexivity.
Qed.
