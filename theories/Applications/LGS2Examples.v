Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Regex.
Require Import PnV.Data.Automata.
Require Import PnV.System.LGS.

Module LGS2Examples.

(** The two letters are [false] and [true]. Every prepared table is generated
    once; the checks below only execute its frozen runtime. *)
Definition alphabet : list bool :=
  [false; true].

Definition encode (c : bool) : BinNums.N :=
  if c then 1%N else 0%N.

Definition e : regex bool :=
  Re.Append (Re.Char false) (Re.Star (Re.Char false)).

Definition e' : regex bool :=
  Re.Append (Re.Char true) (Re.Star (Re.Char true)).

Module BothVariable.

Definition rules : list (LGS2.Rule bool) :=
  [LGS2.trailing e e; LGS2.plain (Re.Char false)].

Definition runtime : option LGS2.RuntimeTable :=
  Eval vm_compute in LGS2.prepare_runtime alphabet encode rules.

(* Four letters admit three boundaries. The longest body has three letters. *)
Example longest_body
  : maybe None (fun runtime' => LGS2.scan_one_runtime encode runtime' [false; false; false; false]) runtime = Some (1, [false; false; false], [false]).
Proof.
  vm_compute. reflexivity.
Qed.

Example context_is_next_input
  : maybe None (fun runtime' => LGS2.scan_runtime encode runtime' [false; false; false; false]) runtime = Some [(1, [false; false; false]); (2, [false])].
Proof.
  vm_compute. reflexivity.
Qed.

Example lexical_failure_after_prefix
  : maybe None (fun runtime' => LGS2.scan_runtime encode runtime' [false; false; true]) runtime = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example empty_input
  : maybe None (fun runtime' => LGS2.scan_runtime encode runtime' []) runtime = Some [].
Proof.
  vm_compute. reflexivity.
Qed.

End BothVariable.

Module ReverseContext.

(* The context [true+ false] is variable and is not its own reverse. *)
Definition rules : list (LGS2.Rule bool) :=
  [LGS2.trailing e (Re.Append e' (Re.Char false)); LGS2.plain e'; LGS2.plain (Re.Char false)].

Definition runtime : option LGS2.RuntimeTable :=
  Eval vm_compute in LGS2.prepare_runtime alphabet encode rules.

Example nonsymmetric_context
  : maybe None (fun runtime' => LGS2.scan_one_runtime encode runtime' [false; false; true; true; false]) runtime = Some (1, [false; false], [true; true; false]).
Proof.
  vm_compute. reflexivity.
Qed.

Example retained_context_tokens
  : maybe None (fun runtime' => LGS2.scan_runtime encode runtime' [false; false; true; true; false]) runtime = Some [(1, [false; false]); (2, [true; true]); (3, [false])].
Proof.
  vm_compute. reflexivity.
Qed.

Example missing_context
  : maybe None (fun runtime' => LGS2.scan_one_runtime encode runtime' [false; false; true; true]) runtime = Some (3, [false], [false; true; true]).
Proof.
  vm_compute. reflexivity.
Qed.

End ReverseContext.

Module TotalLength.

Definition rules : list (LGS2.Rule bool) :=
  [LGS2.plain (fromString [false; false]); LGS2.trailing (Re.Char false) (fromString [false; false])].

Definition runtime : option LGS2.RuntimeTable :=
  Eval vm_compute in LGS2.prepare_runtime alphabet encode rules.

(* The second rule wins with a shorter body because its whole match is longer. *)
Example context_counts_toward_longest_match
  : maybe None (fun runtime' => LGS2.scan_one_runtime encode runtime' [false; false; false]) runtime = Some (2, [false], [false; false]).
Proof.
  vm_compute. reflexivity.
Qed.

End TotalLength.

Module Priority.

Definition rules : list (LGS2.Rule bool) :=
  [LGS2.trailing (Re.Char false) (Re.Char false); LGS2.plain (fromString [false; false]); LGS2.plain (Re.Char false)].

Definition runtime : option LGS2.RuntimeTable :=
  Eval vm_compute in LGS2.prepare_runtime alphabet encode rules.

(* Declaration order resolves equal whole lengths before comparing boundaries. *)
Example first_rule_wins
  : maybe None (fun runtime' => LGS2.scan_runtime encode runtime' [false; false]) runtime = Some [(1, [false]); (3, [false])].
Proof.
  vm_compute. reflexivity.
Qed.

End Priority.

Module Nullable.

Definition rules : list (LGS2.Rule bool) :=
  [LGS2.trailing e (Re.Star (Re.Char false))].

Definition runtime : option LGS2.RuntimeTable :=
  Eval vm_compute in LGS2.prepare_runtime alphabet encode rules.

Example nullable_context_allowed
  : maybe None (fun runtime' => LGS2.scan_runtime encode runtime' [false; false; false]) runtime = Some [(1, [false; false; false])].
Proof.
  vm_compute. reflexivity.
Qed.

(* Nonempty right context does not make an empty body safe to consume. *)
Example empty_body_rejected
  : LGS2.prepare_runtime alphabet encode [LGS2.trailing Re.Empty (Re.Char false)] = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example nullable_body_rejected
  : LGS2.prepare_runtime alphabet encode [LGS2.trailing (Re.Star (Re.Char false)) (Re.Char true)] = None.
Proof.
  vm_compute. reflexivity.
Qed.

End Nullable.

Module Plain.

Definition rules : list (regex bool) :=
  [e; e'].

Definition runtime : option LGS2.RuntimeTable :=
  Eval vm_compute in LGS2.prepare_runtime alphabet encode (L.map LGS2.plain rules).

Definition runtime' : DFA.RuntimeTable :=
  Eval vm_compute in DFA.compile_runtime encode (LGS.build_data alphabet rules).

Example ordinary_tokens
  : maybe None (fun runtime'' => LGS2.scan_runtime encode runtime'' [false; false; true; true; false]) runtime = Some [(1, [false; false]); (2, [true; true]); (1, [false])].
Proof.
  vm_compute. reflexivity.
Qed.

Example ordinary_lexer_agrees
  : maybe None (fun runtime'' => LGS2.scan_runtime encode runtime'' [false; false; true; true; false]) runtime = LGS.scan_runtime encode runtime' [false; false; true; true; false].
Proof.
  vm_compute. reflexivity.
Qed.

End Plain.

End LGS2Examples.
