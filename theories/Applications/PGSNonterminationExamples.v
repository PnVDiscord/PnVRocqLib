Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.CFGrammar.
Require Import PnV.Data.BinaryTrie.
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

Definition compressed_diagnosis (P : Parser nat nat) : option (list nat * bool) :=
  match diagnose_termination_compressed P with
  | inl _ => None
  | inr (@exist _ _ cert _) => Some (SharedWord.contents (Negative.Compressed.input P cert), Negative.Compressed.check P cert)
  end.

Example compressed_eof_pump
  : compressed_diagnosis eof_loop = Some ([], true).
Proof.
  vm_compute. reflexivity.
Qed.

Example compressed_shifted_pump
  : compressed_diagnosis shifted_loop = Some ([0; 1], true).
Proof.
  vm_compute. reflexivity.
Qed.

Example compressed_unreachable_pump
  : compressed_diagnosis unreachable_loop = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example compressed_shift_terminates
  : compressed_diagnosis shifting_table = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example compressed_unit_grammar
  : exists cert, exists P, build_prepared_diagnostic_compressed unit_grammar = inr (inl cert) /\ build unit_grammar = inr P /\ Negative.Compressed.check P cert = true /\ SharedWord.contents (Negative.Compressed.input P cert) = [0; 1].
Proof.
  eexists. eexists. splits; vm_compute; reflexivity.
Qed.

Module Doubling.

Import PushdownCertificate.

(** Each occurrence of symbol [S j] pushes two copies of [j]. The bottom
    symbol is exposed only after both copies have been removed. *)
Definition rules (n : nat) : list (Pushdown.rule nat nat) :=
  let pushes := L.map (fun j => Pushdown.Push 0 (S j) 0 j j) (L.seq 0 n) in
  Pushdown.Pop 0 0 0 :: pushes ++ [Pushdown.Push 0 (S n) 0 n (S (S n)); Pushdown.Replace 0 (S (S n)) 0 (S (S n))].

Definition node (j : nat) : Compressed.node :=
  let previous := N.of_nat j in Compressed.Push (N.succ previous) previous previous.

Definition certificate (n : nat) : Compressed.t :=
  let i := N.of_nat n in
  Compressed.mk (Compressed.Pop 0%N :: L.map node (L.seq 0 n)) [Compressed.PushSecond (N.succ i) i] [Compressed.ReplaceHead (N.succ (N.succ i))].

Definition checked (n : nat) : bool :=
  Compressed.check (rules n) (0, S n) (0, S (S n)) (certificate n).

Definition stem_length (cert : Compressed.t) : N :=
  let one := fun _ : N => 1%N in
  let table := Compressed.fold_nodes one N.add 0%N cert.(Compressed.pops) 0%N BinaryTrie.NMap.empty in
  Compressed.fold_path one N.add 0%N table cert.(Compressed.stem).

Lemma stem_length_spec (cert : Compressed.t)
  : N.of_nat (length (PushdownCertificate.stem (Compressed.expand cert))) = stem_length cert.
Proof.
  set (R := fun xs : list nat => fun n : N => N.of_nat (length xs) = n).
  assert (JOIN : forall x, forall x', forall n, forall n', R x n -> R x' n' -> R (x ++ x') (n + n')%N).
  { unfold R. intros x x' n n' <- <-. now rewrite L.length_app, Nat2N.inj_add. }
  unfold stem_length, Compressed.expand. cbn [PushdownCertificate.stem].
  eapply Compressed.fold_path_fusion with (R := R); [reflexivity | exact JOIN | reflexivity | ].
  eapply Compressed.fold_nodes_fusion; [reflexivity | exact JOIN | ]. apply Compressed.related_empty. reflexivity.
Qed.

Example trillion_step_stem
  : checked 40 = true /\ length (certificate 40).(Compressed.pops) = 41 /\ N.of_nat (length (PushdownCertificate.stem (Compressed.expand (certificate 40)))) = 2199023255552%N.
Proof.
  rewrite stem_length_spec. vm_compute. now splits.
Qed.

Definition issued_lengths (n : nat) : option (nat * nat * nat * N) :=
  fmap (fun cert => (length cert.(Compressed.pops), length cert.(Compressed.stem), length cert.(Compressed.loop), stem_length cert)) (PushdownCertificateGen.issue (rules n) (0, S n) (0, S (S n))).

Example issue_trillion_step_stem
  : issued_lengths 40 = Some (41, 1, 1, 2199023255552%N).
Proof.
  vm_compute. reflexivity.
Qed.

(** All trillion steps are silent. Restoring the final lookahead needs only the
    compressed node table and the singleton output. *)
Example silent_stem_input
  : SharedWord.contents (PushdownWord.project (fun _ => @None nat) (certificate 40) [0]) = [0].
Proof.
  vm_compute. reflexivity.
Qed.

Example shared_witness_replays
  : PushdownCertificate.check (rules 6) (0, 7) (0, 8) (Compressed.expand (certificate 6)) = true.
Proof.
  apply Compressed.check_expand. vm_compute. reflexivity.
Qed.

Definition with_pops (nodes : list Compressed.node) : Compressed.t :=
  Compressed.mk nodes (certificate 1).(Compressed.stem) (certificate 1).(Compressed.loop).

Example forward_reference_rejected
  : Compressed.check (rules 1) (0, 2) (0, 3) (with_pops [Compressed.Push 1 1 1; Compressed.Pop 0]) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example wrong_pop_signature_rejected
  : Compressed.check (rules 1) (0, 2) (0, 3) (Compressed.mk (certificate 1).(Compressed.pops) [Compressed.PushSecond 2 0] (certificate 1).(Compressed.loop)) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example unknown_index_rejected
  : Compressed.check (rules 1) (0, 2) (0, 3) (with_pops [Compressed.Pop 1000000000000]) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example empty_loop_rejected
  : Compressed.check (rules 1) (0, 2) (0, 3) (Compressed.mk (certificate 1).(Compressed.pops) (certificate 1).(Compressed.stem) []) = false.
Proof.
  vm_compute. reflexivity.
Qed.

Example loop_starts_at_its_own_head
  : Compressed.check (rules 1) (0, 2) (0, 3) (Compressed.mk (certificate 1).(Compressed.pops) (certificate 1).(Compressed.stem) (certificate 1).(Compressed.stem)) = false.
Proof.
  vm_compute. reflexivity.
Qed.

End Doubling.

Module SharedWordAccess.

Import SharedWord.

Variant letter : Type :=
  | a
  | b.

Definition doubled : SharedWord.t letter :=
  let copies := L.map (fun j => let r := Reference (N.of_nat j) in [r; r]) (L.seq 0 40) in
  SharedWord.mk ([Literal a] :: copies) [Reference 40; Literal b].

Example doubling_boundaries
  : size doubled = 124 /\ expanded_length doubled = 1099511627777%N /\ L.map (SharedWord.nth doubled) [0%N; (2 ^ 40 - 1)%N; (2 ^ 40)%N; (2 ^ 40 + 1)%N] = [Some a; Some a; Some b; None].
Proof.
  vm_compute. now splits.
Qed.

Definition agrees_with_contents (word : SharedWord.t letter) : Prop :=
  let xs := contents word in
  let positions := L.seq 0 (S (length xs)) in
  (expanded_length word, L.map (fun i => SharedWord.nth word (N.of_nat i)) positions) = (N.of_nat (length xs), L.map (L.nth_error xs) positions).

Example self_reference
  : agrees_with_contents (SharedWord.mk [[Reference 0; Literal a]; [Literal b; Reference 0]] [Reference 1]).
Proof.
  vm_compute. reflexivity.
Qed.

Example forward_reference
  : agrees_with_contents (SharedWord.mk [[Reference 1; Literal a]; [Literal b]] [Reference 0; Reference 1]).
Proof.
  vm_compute. reflexivity.
Qed.

Example missing_root_reference
  : agrees_with_contents (SharedWord.mk [[Literal a]] [Reference 1; Reference 0; Literal b]).
Proof.
  vm_compute. reflexivity.
Qed.

End SharedWordAccess.

End PGSNonterminationExamples.
