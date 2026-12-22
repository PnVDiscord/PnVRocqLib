Require Import PnV.System.VerifiedFrontend.
Require Import PnV.System.FrontendDiagnostics.
Require Import PnV.System.PGSCheckpointExpected.
Require Import PnV.System.PGSCheckpointDiagnostics.
Require Import PnV.Applications.C99.

Module C99Diagnostics := CompiledDiagnostics C99Input C99Generated C99.

Module C99Locations.

Import FactsAboutCFG.
Import C99Diagnostics.Source.

Definition missing : list ascii :=
  list_ascii_of_string "int main(void) { return 0 }"%string.

Definition error_summary (cs : list ascii) : option (nat * nat * nat * (nat * nat) * list (T_aug nat)) :=
  match C99Diagnostics.run_located cs with
  | inl (SyntaxFailureAt p info) => Some (p.(number), info.(PGSCheckpointDiagnostics.details).(PGSCheckpoint.token_index), p.(offset), line_column cs p.(offset), info.(PGSCheckpointDiagnostics.expected_tokens))
  | _ => None
  end.

(** The unexpected right brace has byte offset 26. The final terminal
    in the expected set (86) is a semicolon. *)
Example missing_semicolon
  : error_summary missing = Some (13, 8, 26, (1, 27), L.map of_T (L.seq 4 21 ++ [63; 65; 67; 70; 71; 72; 73; 74; 77; 78; 79; 80; 81; 82; 83; 85; 86])).
Proof.
  vm_compute. reflexivity.
Qed.

Definition error_position (cs : list ascii) : option (nat * nat * nat * (nat * nat)) :=
  fmap fst (error_summary cs).

(** Both a comment and whitespace are skipped. The offending brace is
    the first token on the third line, preceded by two spaces. *)
Example multiline_missing_semicolon
  : error_position (list_ascii_of_string "int main(void) {"%string ++ [ascii_of_nat 10] ++ list_ascii_of_string "  /*a*/ return 0"%string ++ [ascii_of_nat 10] ++ list_ascii_of_string "  }"%string) = Some (15, 8, 36, (3, 3)).
Proof.
  vm_compute. reflexivity.
Qed.

Example eof_after_newline
  : error_position (list_ascii_of_string "int "%string ++ [ascii_of_nat 10]) = Some (2, 1, 5, (2, 1)).
Proof.
  vm_compute. reflexivity.
Qed.

Example invalid_byte
  : C99Diagnostics.run_located (list_ascii_of_string "int @"%string) = inl (LexicalFailureAt 4).
Proof.
  vm_compute. reflexivity.
Qed.

Example unclassified
  : C99Diagnostics.run_located (list_ascii_of_string "int #"%string) = inl (ClassificationFailureAt (mkPosition 2 4) (92, [ascii_of_nat 35])).
Proof.
  vm_compute. reflexivity.
Qed.

End C99Locations.
