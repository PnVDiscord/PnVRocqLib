Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Data.HsOrd.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.PGS.
Require Import PnV.System.AdvancedPGS.

Module PGSPriorityExamples.

Import FactsAboutCFG.
Import AdvancedPGS.

#[local] Existing Instance HsOrd_implies_EqDec | 0.

(** In the grammar [A -> atom | A + A | A * A], tokens 0, 1 and 2 stand for
    [atom], [+] and [*]. Multiplication binds more tightly than addition. *)
Definition terminal_priority (assoc : CFG.assoc) (t : nat) : option (nat * CFG.assoc) :=
  match t with
  | 1 => Some (0, assoc)
  | 2 => Some (1, CFG.LeftAssoc)
  | _ => None
  end.

Definition production_priority (rho : nat * list (nat + nat)) : option nat :=
  match snd rho with
  | [inl _; inr 1; inl _] => Some 0
  | [inl _; inr 2; inl _] => Some 1
  | _ => None
  end.

Definition grammar (assoc : CFG.assoc) : CFG.t nat nat :=
  CFG.mk nat nat [0] [0; 1; 2] [(0, [inr 0]); (0, [inl 0; inr 1; inl 0]); (0, [inl 0; inr 2; inl 0])] 0 (terminal_priority assoc) production_priority.

Definition atom : raw_parse_tree nat nat :=
  PtNode (of_N 0) [PtLeaf (of_T 0)].

Definition binary (t : nat) (tau : raw_parse_tree nat nat) (tau' : raw_parse_tree nat nat) : raw_parse_tree nat nat :=
  PtNode (of_N 0) [tau; PtLeaf (of_T t); tau'].

Definition parse (assoc : CFG.assoc) (x : list nat) : option (PGS.ParseError nat nat + raw_parse_tree nat nat) :=
  either (fun _ => None) (fun prepared => Some (PGS.run prepared x)) (PGS.build_prepared (grammar assoc)).

Example left_associative
  : parse CFG.LeftAssoc [0; 1; 0; 1; 0] = Some (inr (binary 1 (binary 1 atom atom) atom)).
Proof.
  vm_compute. reflexivity.
Qed.

Example right_associative
  : parse CFG.RightAssoc [0; 1; 0; 1; 0] = Some (inr (binary 1 atom (binary 1 atom atom))).
Proof.
  vm_compute. reflexivity.
Qed.

Example nonassociative
  : exists q : nat, parse CFG.NonAssoc [0; 1; 0; 1; 0] = Some (inl (PGS.UnexpectedToken q (of_T 1))).
Proof.
  eexists. vm_compute. reflexivity.
Qed.

Example mixed_priority
  : parse CFG.LeftAssoc [0; 1; 0; 2; 0] = Some (inr (binary 1 atom (binary 2 atom atom))).
Proof.
  vm_compute. reflexivity.
Qed.

(** The other grouping is also a parse of the very same input and grammar. *)
Example mixed_priority_alternative
  : parse_tree (grammar CFG.LeftAssoc) [0; 1; 0; 2; 0] (binary 2 (binary 1 atom atom) atom).
Proof.
  econs; [ | reflexivity | reflexivity].
  unfold binary, atom. repeat first [eapply tree_valid_node | eapply tree_valid_leaf | eapply forest_valid_cons | eapply forest_valid_nil]; simpl; tauto.
Qed.

(** In the alternative tree the left child reduces at [A + A] with [*]
    still unread. The item [A -> A . * A] permits a competing shift. *)
Lemma shift_before_multiplication
  : grammar_candidate (grammar CFG.LeftAssoc) [inl (of_N 0); inr (of_T 1); inl (of_N 0)] (of_T 2) GrammarShift.
Proof.
  eapply grammar_candidate_shift with (I := (3, 1)); [ | reflexivity].
  eapply LR0Item.valid_prefix_intro with (A := of_N 0) (alpha := [inl (of_N 0); inr (of_T 1)]) (beta := [inl (of_N 0)]) (omega := [inr (of_T 2); inl (of_N 0)]) (z := [EOF]); try reflexivity.
  - repeat econs; simpl; tauto.
  - repeat econs; simpl; tauto.
  - eapply rtc_step with (y := [inl (of_N 0); inr EOF]).
    + econs 2; [econs 1 | ].
      eapply rm_derive_intro with (alpha := []) (z := []) (omega := [inl (of_N 0); inr EOF]); try econs; simpl; tauto.
    + eapply rm_derive_intro with (alpha := []) (z := [EOF]) (omega := [inl (of_N 0); inr (of_T 1); inl (of_N 0)]); repeat econs; simpl; tauto.
Qed.

Example premature_addition
  : priority_violation (grammar CFG.LeftAssoc) [inl (of_N 0); inr (of_T 1); inl (of_N 0)] (of_T 2) (GrammarReduce (of_N 0) [inl (of_N 0); inr (of_T 1); inl (of_N 0)]).
Proof.
  eapply priority_violation_intro with (a' := GrammarShift); [exact shift_before_multiplication | discriminate | ].
  intros [p p' REDUCE SHIFT GREATER]. change (Some 1 = Some p) in REDUCE. change (Some 2 = Some p') in SHIFT.
  injection REDUCE as <-. injection SHIFT as <-. lia.
Qed.

Example mixed_priority_offending_subtree
  : tree_priority_violation (grammar CFG.LeftAssoc) [] EOF (binary 2 (binary 1 atom atom) atom).
Proof.
  apply tree_violation_children. apply forest_violation_head. apply tree_violation_reduce. exact premature_addition.
Qed.

Example mixed_priority_no_offending_subtree
  : ~ tree_priority_violation (grammar CFG.LeftAssoc) [] EOF (binary 1 atom (binary 2 atom atom)).
Proof.
  pose proof mixed_priority as RUN. unfold parse in RUN.
  destruct (PGS.build_prepared (grammar CFG.LeftAssoc)) as [error | prepared] eqn: BUILT; [discriminate | ].
  injection RUN as RUN. rewrite build_prepared_priority_iff with (BUILT := BUILT) in RUN.
  exact (proj2 RUN).
Qed.

End PGSPriorityExamples.
