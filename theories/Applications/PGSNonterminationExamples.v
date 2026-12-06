Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.CFGrammar.
Require Import PnV.Data.Automata.
Require Import PnV.System.PGS.

Module PGSNonterminationExamples.

Import FactsAboutCFG.
Import PGS.

(** In state 1, the empty reduction on lookahead [t] pushes state 1.
    The initial state and the action in state 0 determine its reachability. *)
Definition epsilon_table (t : T_aug nat) (q : nat) (initial_row : list (T_aug nat * option (action nat nat))) : Parser nat nat :=
  mk q [initial_row; [(t, Some (Reduce (of_N 0) []))]] [[]; [(of_N 0, 1)]].

Definition eof_loop : Parser nat nat :=
  epsilon_table EOF 1 [].

Definition shifted_loop : Parser nat nat :=
  epsilon_table (of_T 1) 0 [(of_T 0, Some (Shift 1))].

Definition unreachable_loop : Parser nat nat :=
  epsilon_table EOF 0 [].

Definition shifting_table : Parser nat nat :=
  mk 1 [[]; [(of_T 0, Some (Shift 1))]] [].

(** A unit reduction in state 1 pops it, looks up the goto at state 0,
    and pushes state 1 again. *)
Definition unit_table : Parser nat nat :=
  mk 0 [[(of_T 0, Some (Shift 1))]; [(EOF, Some (Reduce (of_N 0) [inr (of_T 0)]))]] [[(of_N 0, 1)]; []].

Definition ready_certificate (t : T_aug nat) (stem : list nat) (loop : list nat) : Negative.certificate nat nat :=
  Negative.mk (PdsReady PdsFrozen t, 1) (PushdownCertificate.mk stem loop).

(** In the original pushdown rule list, the first stem chooses EOF and freezes.
    The second chooses and shifts terminal 0, then chooses terminal 1 and freezes. *)
Example initial_eof_pump
  : Negative.check eof_loop (ready_certificate EOF [1; 3] [5]) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example pump_after_shift
  : Negative.check shifted_loop (ready_certificate (of_T 1) [3; 8; 1; 9] [14]) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Corollary shifted_input_diverges
  : SN.forever (SN.step_relation (run_step shifted_loop)) (run_initial shifted_loop [0; 1]).
Proof.
  exact (Negative.check_sound shifted_loop (ready_certificate (of_T 1) [3; 8; 1; 9] [14]) pump_after_shift).
Qed.

Example empty_pump_rejected
  : Negative.check eof_loop (ready_certificate EOF [1; 3] []) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example unknown_rule_rejected
  : Negative.check eof_loop (ready_certificate EOF [1; 3] [8]) = false.
Proof.
  vm_compute. reflexivity.
Qed.

(** This rule really pumps in the prefix phase. A parser certificate
    requires the loop to start after the lookahead has been frozen. *)
Example unfrozen_pump_rejected
  : Negative.check eof_loop (Negative.mk (PdsReady PdsPrefix EOF, 1) (PushdownCertificate.mk [1] [4])) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example unreachable_pump_rejected
  : Negative.check unreachable_loop (ready_certificate EOF [0; 2] [5]) = false.
Proof.
  vm_compute. reflexivity.
Qed.

(** On the stack [1; 0] the pop and goto return to the same ready head.
    Replaying the loop from [1] alone exposes its dependence on the suffix. *)
Example suffix_dependent_loop_rejected
  : Negative.check unit_table (ready_certificate EOF [2; 6; 1; 7] [10; 16]) = false.
Proof.
  vm_compute. reflexivity.
Qed.

(** Starting the pump after the pop uses state 0 as its head. *)
Definition unit_certificate : Negative.certificate nat nat :=
  Negative.mk (PdsPop PdsFrozen EOF (of_N 0) [], 0) (PushdownCertificate.mk [2; 6; 1; 7; 10] [16; 10]).

Example unit_reduction_witness
  : Negative.check unit_table unit_certificate = true /\ Negative.input unit_table unit_certificate = [0].
Proof.
  vm_compute. now split.
Qed.

Definition checked_diagnosis (P : Parser nat nat) : option (list nat * bool) :=
  match diagnose_termination P with
  | inl _ => None
  | inr (@exist _ _ cert _) => Some (Negative.input P cert, Negative.check P cert)
  end.

Example diagnose_initial_pump
  : checked_diagnosis eof_loop = Some ([], true).
Proof.
  vm_compute. reflexivity.
Qed.

Example diagnose_shifted_pump
  : checked_diagnosis shifted_loop = Some ([0; 1], true).
Proof.
  vm_compute. reflexivity.
Qed.

Example diagnose_unreachable_pump
  : checked_diagnosis unreachable_loop = None.
Proof.
  vm_compute. reflexivity.
Qed.

(** Arbitrarily many shifts consume arbitrarily long inputs. Every finite
    input terminates once the next token has no shift action. *)
Example diagnose_shifts
  : checked_diagnosis shifting_table = None.
Proof.
  vm_compute. reflexivity.
Qed.

(** In S -> A b, A -> A | a, the unit reduction beats the shift on b.
    After consuming a, it repeats with b still pending. *)
Definition unit_grammar : CFG.t nat nat :=
  let terminal_priority := fun t => if Nat.eqb t 1 then Some (0, CFG.LeftAssoc) else None in
  let production_priority := fun rho : nat * list (nat + nat) => if Prelude.eqb rho (1, [inl 1]) then Some 1 else None in
  CFG.mk nat nat [0; 1] [0; 1] [(0, [inl 1; inr 1]); (1, [inl 1]); (1, [inr 0])] 0 terminal_priority production_priority.

Example diagnose_unit_grammar
  : exists cert, exists P, build_prepared_diagnostic unit_grammar = inr (inl cert) /\ build unit_grammar = inr P /\ Negative.check P cert = true /\ Negative.input P cert = [0; 1].
Proof.
  eexists. eexists. splits; vm_compute; reflexivity.
Qed.

Corollary unit_grammar_diverges
  : exists P, build unit_grammar = inr P /\ SN.forever (SN.step_relation (run_step P)) (run_initial P [0; 1]).
Proof.
  destruct diagnose_unit_grammar as (cert & P & _ & BUILD & CHECK & INPUT).
  exists P. split; [exact BUILD | ]. rewrite <- INPUT. exact (Negative.check_sound P cert CHECK).
Qed.

Corollary unit_grammar_uncertified
  : build_prepared unit_grammar = inl UncertifiedTermination.
Proof.
  destruct diagnose_unit_grammar as (cert & P & REPORT & _).
  rewrite <- build_prepared_diagnostic_erases, REPORT. reflexivity.
Qed.

End PGSNonterminationExamples.
