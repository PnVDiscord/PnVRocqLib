Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.HsOrd.
Require Import PnV.Control.CFGrammar.
Require Import PnV.Data.Automata.
Require Import PnV.System.PGS.

#[local] Infix "\in" := E.In : type_scope.

Module PGSCheckpointViability.

Import FactsAboutCFG.

Section TERMINAL_COMPLETION.

Context {N : Type} {T : Type} (G : CFG.t N T).

Variant language_prefix (x : list T) : Prop :=
  | language_prefix_intro (z : list T)
    (LANGUAGE : x ++ z \in language G).

(** An augmented derivation of a terminal word has exactly one trailing EOF.
    A prefix consisting of original terminals cannot already contain it. *)
Lemma terminal_completion_source (x : list T) (z : list (T_aug T))
  (DERIVES : rtc (derive G) [inl start_symbol'] (map inr (map of_T x ++ z)))
  : exists y, z = map of_T y ++ [EOF].
Proof.
  obtain [INITIAL | (beta & SHAPE & START & END)] with DERIVES by derives_augmented_source.
  - destruct (map of_T x ++ z); discriminate INITIAL.
  - destruct z as [ | t z _] using L.rev_ind.
    + rewrite L.app_nil_r in SHAPE.
      assert (OCCURS : L.In (@inr (N_aug N) (T_aug T) EOF) (map inr (map of_T x))).
      { rewrite SHAPE, L.in_app_iff. right. now left. }
      rewrite L.in_map_iff in OCCURS. destruct OCCURS as (t & EQ & IN).
      injection EQ as EQ. subst t. rewrite L.in_map_iff in IN.
      destruct IN as (t' & EQ & IN). discriminate EQ.
    + rewrite L.app_assoc, L.map_app in SHAPE. cbn [L.map] in SHAPE.
      obtain [PREFIX LAST] with SHAPE by L.app_inj_tail. injection LAST as ->.
      assert (FRESH : ~ L.In EOF z).
      { intros IN. apply END. rewrite <- PREFIX. apply L.in_map.
        rewrite L.in_app_iff. now right.
      }
      obtain (y & SAME) with FRESH by fresh_terminal_word_source.
      exists y. now rewrite SAME.
Qed.

Lemma terminal_completion_language (x : list T) (z : list (T_aug T))
  (GOOD : isCFG G)
  (TERMINALS : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (map of_T x ++ z))
  (DERIVES : rtc (derive G) [inl start_symbol'] (map inr (map of_T x ++ z)))
  : exists y, x ++ y \in language G.
Proof.
  obtain (y & SAME) with DERIVES by terminal_completion_source.
  subst z. exists y.
  assert (DECLARED : L.Forall (fun t => L.In t (terminal_symbols G)) (x ++ y)).
  { apply source_terminals. rewrite L.map_app.
    rewrite L.app_assoc, L.Forall_app in TERMINALS. exact (proj1 TERMINALS).
  }
  split; [exact DECLARED | ].
  apply augmented_implies_language. rewrite word_sentence_with_EOF, word_terminal_string.
  rewrite L.map_app with (f := of_T), <- L.app_assoc.
  exact DERIVES.
Qed.

End TERMINAL_COMPLETION.

Section GRAMMAR_STACK.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).

(** Viability does not require conflict freedom. Conflict freedom is needed
    separately for the completeness direction of checkpoint expectations. *)
Theorem grammar_stack_language_prefix (q : nat) (stack : Stack) (x : list T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (STACK : PGS.grammar_stack G q stack)
  (YIELD : yield (PGS.stack_forest stack) = map of_T x)
  : language_prefix G x.
Proof.
  obtain PATH with GOOD STACK by PGS.grammar_stack_path.
  obtain VALID with STACK by PGS.grammar_stack_forest.
  obtain SYMBOLS with VALID by forest_valid_roots.
  obtain (z & Z & DERIVES) with GOOD PRODUCTIVE SYMBOLS PATH by LR0.construct_realization.
  obtain FOREST with GOOD VALID by forest_valid_derives. rewrite YIELD in FOREST.
  assert (TAIL : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (map inr z)).
  { rewrite <- word_terminal_string with (G := G). now apply terminal_string_in_vocabulary. }
  obtain [_ FINISH] with TAIL FOREST by derives_closure.
  obtain DERIVES' with DERIVES by rm_derives_implies_derives.
  assert (FULL : rtc (derive G) [inl start_symbol'] (map inr (map of_T x ++ z))).
  { rewrite L.map_app. eapply rtc_trans; [exact DERIVES' | exact FINISH]. }
  assert (TERMINALS : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (map of_T x ++ z)).
  { rewrite L.Forall_app. split; [ | exact Z].
    obtain DECLARED with VALID by forest_valid_yield. now rewrite YIELD in DECLARED.
  }
  obtain (z' & LANGUAGE) with GOOD TERMINALS FULL by terminal_completion_language.
  now exists z'.
Qed.

Corollary built_grammar_stack_language_prefix (P : PGS.Parser N T) (q : nat) (stack : Stack) (x : list T)
  (BUILD : PGS.build G = inr P)
  (STACK : PGS.grammar_stack G q stack)
  (YIELD : yield (PGS.stack_forest stack) = map of_T x)
  : language_prefix G x.
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by PGS.build_inr.
  eapply grammar_stack_language_prefix; [exact GOOD | exact PRODUCTIVE | exact STACK | exact YIELD].
Qed.

End GRAMMAR_STACK.

End PGSCheckpointViability.
