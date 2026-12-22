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

Module C99Reps.

Import FactsAboutCFG.

Module Frontend := CompiledFrontendOver RepsBackend C99Input C99Input C99Generated.

#[local] Opaque LGS.scan_runtime LGS.scan_all LinearScan.scan_runtime_reps.
#[local] Opaque PGS.run PGS.build Frontend.parser C99.parser C99.Generator.convert C99Generated.lexer_runtime_data.

Definition cost : list ascii -> nat :=
  LinearScan.scan_runtime_reps_cost N_of_ascii C99Generated.lexer_runtime_data.

Corollary lexer_equiv (cs : list ascii)
  : Frontend.lexer cs = C99.lexer cs.
Proof.
  exact (LinearScan.scan_runtime_reps_equiv N_of_ascii C99Generated.lexer_runtime_data cs).
Qed.

Theorem cost_bound (cs : list ascii)
  : cost cs <= (length C99Generated.lexer_data.(DFA.table_states) + 1) * length cs.
Proof.
  unfold cost. eapply LinearScan.scan_runtime_reps_cost_bound; [apply LGS.ascii_encode_injective | exact C99Generated.lexer_runtime_generated | ].
  rewrite <- C99Generated.lexer_data_generated. apply LGS.build_isPartialDFA. apply LGS.ascii_alphabet_complete.
Qed.

Corollary parser_equiv (x : list C99Input.T)
  : Frontend.parser x = C99.parser x.
Proof.
  rewrite Frontend.parser_equiv, C99.parser_equiv. reflexivity.
Qed.

Corollary run_equiv (cs : list ascii)
  : Frontend.run cs = C99.run cs.
Proof.
  unfold Frontend.run, C99.run.
  unfold Frontend.Generator.run_using, C99.Generator.run_using. rewrite lexer_equiv.
  change (Frontend.Generator.convert) with C99.Generator.convert.
  destruct (C99.lexer cs) as [lexemes | ]; [ | reflexivity].
  destruct (C99.Generator.convert lexemes) as [x | ]; [ | reflexivity].
  now rewrite parser_equiv.
Qed.

Example hello_world_accepted
  : exists tau, Frontend.run hello_world_characters = inr tau /\ C99.source_parse_tree hello_world_characters tau.
Proof.
  rewrite run_equiv. exact hello_world_parsed.
Qed.

End C99Reps.
