Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Regex.
Require Import PnV.Data.Automata.
Require Import PnV.System.LGS.
Require Import PnV.Applications.C99.

Module RegexExamples.

Example union_order_and_duplicates
  : reduce_regex (Re.Union (Re.Char true) (Re.Union (Re.Char false) (Re.Char true))) = Re.Union (Re.Char true) (Re.Char false).
Proof.
  vm_compute. reflexivity.
Qed.

Example nullable_union_empty
  : reduce_regex (Re.Union Re.Empty (Re.Star (Re.Char true))) = Re.Star (Re.Char true).
Proof.
  vm_compute. reflexivity.
Qed.

Example empty_append
  : reduce_regex (Re.Append (Re.Char true) (Re.Union Re.Null Re.Null)) = Re.Null.
Proof.
  vm_compute. reflexivity.
Qed.

Example append_right_associated
  : reduce_regex (Re.Append (Re.Append (Re.Char true) (Re.Char false)) (Re.Char true)) = Re.Append (Re.Char true) (Re.Append (Re.Char false) (Re.Char true)).
Proof.
  vm_compute. reflexivity.
Qed.

Example nested_star
  : reduce_regex (Re.Star (Re.Star (Re.Union (Re.Char true) (Re.Union Re.Empty (Re.Union (Re.Char false) Re.Empty))))) = Re.Star (Re.Union (Re.Char true) (Re.Char false)).
Proof.
  vm_compute. reflexivity.
Qed.

Example identifier_smaller
  : regex_size (reduce_regex C99Lexical.identifier) < regex_size C99Lexical.identifier.
Proof.
  vm_compute. lia.
Qed.

Example while_smaller
  : regex_size (reduce_regex (C99Lexical.word "while"%string)) < regex_size (C99Lexical.word "while"%string).
Proof.
  vm_compute. lia.
Qed.

Definition alphabet : list bool :=
  [true; false].

Corollary alphabet_complete (c : bool)
  : L.In c alphabet.
Proof.
  destruct c; simpl; auto.
Qed.

(** The letter [true] is a and [false] is b. State 2 rejects permanently. *)
Definition ab_dfa : DFA.TaggedDFA nat bool :=
  {|
    DFA.state_hasEqDec := nat_hasEqDec;
    DFA.states := [0; 1];
    DFA.start_state := 0;
    DFA.transition := fun q : nat => fun c : bool =>
      match q with
      | 0 => if c then 1 else 2
      | 1 => if c then 2 else 0
      | _ => 2
      end;
    DFA.tagged_finals := [(0, 1)];
  |}.

Lemma ab_dfa_partial
  : DFA.isPartialDFA ab_dfa 2.
Proof.
  econs; simpl.
  - intros [EQ | [EQ | []]]; discriminate.
  - now left.
  - intros q c [<- | [<- | []]]; destruct c; simpl; auto.
  - reflexivity.
  - intros q tag [EQ | []]. inv EQ. now left.
  - intros q tag tag' [EQ | []] [EQ' | []]. congruence.
Qed.

Definition even_dfa : DFA.TaggedDFA bool bool :=
  {|
    DFA.state_hasEqDec := bool_hasEqDec;
    DFA.states := [false; true];
    DFA.start_state := false;
    DFA.transition := fun q : bool => fun c : bool => if c then negb q else q;
    DFA.tagged_finals := [(false, 1)];
  |}.

Lemma even_dfa_total
  : DFA.isTotalDFA even_dfa.
Proof.
  econs; simpl.
  - now left.
  - intros q c IN. destruct q; destruct c; simpl; auto.
  - intros q tag [EQ | []]. inv EQ. now left.
  - intros q tag tag' [EQ | []] [EQ' | []]. congruence.
Qed.

Definition ab_regex : regex bool :=
  DFA.to_regex ab_dfa alphabet 1.

Definition even_regex : regex bool :=
  DFA.to_regex even_dfa alphabet 1.

Corollary ab_regex_spec (cs : list bool)
  : Re.in_regex eq cs ab_regex <-> DFA.accepts ab_dfa cs 1.
Proof.
  exact (DFA.to_regex_partial ab_dfa alphabet 2 cs 1 ab_dfa_partial alphabet_complete).
Qed.

Corollary even_regex_spec (cs : list bool)
  : Re.in_regex eq cs even_regex <-> DFA.accepts even_dfa cs 1.
Proof.
  exact (DFA.to_regex_total even_dfa alphabet cs 1 even_dfa_total alphabet_complete).
Qed.

Definition sample_words : list (list bool) :=
  [ []
  ; [true]
  ; [false]
  ; [true; false]
  ; [true; true]
  ; [true; false; true; false]
  ; [false; true; false; true]
  ; [true; false; true]
  ].

Definition observed_outputs {Q : Type} (M : DFA.TaggedDFA Q bool) : list (option nat) :=
  L.map (fun cs => DFA.output M (DFA.run M cs M.(DFA.start_state))) sample_words.

Example ab_sample_outputs
  : observed_outputs ab_dfa = [Some 1; None; None; Some 1; None; Some 1; None; None].
Proof.
  vm_compute. reflexivity.
Qed.

Example even_sample_outputs
  : observed_outputs even_dfa = [Some 1; None; Some 1; None; Some 1; Some 1; Some 1; Some 1].
Proof.
  vm_compute. reflexivity.
Qed.

Example ab_dfa_regex_dfa
  : observed_outputs (LGS.build alphabet [ab_regex]) = observed_outputs ab_dfa.
Proof.
  vm_compute. reflexivity.
Qed.

Example even_dfa_regex_dfa
  : observed_outputs (LGS.build alphabet [even_regex]) = observed_outputs even_dfa.
Proof.
  vm_compute. reflexivity.
Qed.

Example kleene_path_endpoints_outside_internal_states
  : DFA.kleene_path ab_dfa alphabet [] 0 1 = Re.Char true.
Proof.
  vm_compute. reflexivity.
Qed.

Example kleene_path_repeated_internal_state
  : DFA.kleene_path ab_dfa alphabet [0; 0] 1 1 = Re.Union Re.Empty (Re.Append (Re.Char false) (Re.Char true)).
Proof.
  vm_compute. reflexivity.
Qed.

(** Extraction also describes paths when endpoints are absent from [states]. *)
Definition external_finals_dfa : DFA.TaggedDFA nat bool :=
  {|
    DFA.state_hasEqDec := nat_hasEqDec;
    DFA.states := [];
    DFA.start_state := 0;
    DFA.transition := fun q : nat => fun c : bool => if c then 1 else 2;
    DFA.tagged_finals := [(1, 1); (0, 1); (2, 2)];
  |}.

Example to_regex_external_finals_and_tags
  : L.map (DFA.to_regex external_finals_dfa alphabet) [1; 2; 3] = [Re.Union (Re.Char true) Re.Empty; Re.Char false; Re.Null].
Proof.
  vm_compute. reflexivity.
Qed.

End RegexExamples.
