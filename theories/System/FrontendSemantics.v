Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Control.Monad.
Require Export PnV.System.VerifiedFrontend.

Import FactsAboutCFG.
Import ListNotations.

(** The list of symbols fixes both the length of the tuple and the
    value type at every position, including the empty production. *)
Section ARGUMENTS.

Context {Sigma : Type} (value : Sigma -> Type).

Fixpoint hlist (omega : list Sigma) : Type :=
  match omega with
  | [] => unit
  | X :: omega' => (value X * hlist omega')%type
  end.

End ARGUMENTS.

Definition symbol_sem {N : Type} {T : Type} (Payload : Type) (sem : N_aug N -> Type) (X : N_aug N + T_aug T) : Type :=
  match X with
  | inl A => sem A
  | inr _ => Payload
  end.

Module Type FrontendSemantics (Input : FrontendInput) (Kinds : FrontendTokenKinds Input).

Import Input.

Parameter sem : N_aug N -> Type.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation ssem := (@symbol_sem N T (Token.t Kinds.t) sem).

Parameter action : forall A : N_aug N, forall omega : list Sigma, hlist ssem omega -> option (sem A).
Parameter action_total : forall A : N_aug N, forall omega : list Sigma, forall args : hlist ssem omega, L.In (A, omega) (production_rules (G_aug grammar)) -> A ≠ start_symbol' -> action A omega args ≠ None.

End FrontendSemantics.

Module CompiledSemantics (Input : FrontendInput) (Artifacts : FrontendArtifacts Input) (Kinds : FrontendTokenKinds Input) (Tokens : TokensInterface PlainBackend Input Input Artifacts Kinds) (Actions : FrontendSemantics Input Kinds).

Import Input.
Import Actions.
Import Tokens.
Import Tokens.Core.Generator.Equality.
Import DoNotations.

#[local] Open Scope monad_scope.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation start := (of_N grammar.(CFG.start_symbol)).

Definition ssem : Sigma -> Type :=
  symbol_sem token sem.

Definition root (tau : tree) : Sigma :=
  match tau with
  | TokenTree.Leaf t => inr (of_T (terminal t))
  | TokenTree.Node A _ => inl A
  end.

Corollary root_erase (tau : tree)
  : tree_root (erase tau) = root tau.
Proof.
  destruct tau; reflexivity.
Qed.

Corollary roots_erase (taus : list tree)
  : forest_roots (L.map erase taus) = L.map root taus.
Proof.
  unfold forest_roots. rewrite L.map_map. apply L.map_ext. apply root_erase.
Qed.

Section CHILDREN.

Context (eval : forall tau : tree, option (ssem (root tau))).

Fixpoint _eval_forest (taus : list tree) : option (hlist ssem (L.map root taus)) :=
  match taus with
  | [] => Some tt
  | tau :: taus' => liftM2 pair (eval tau) (_eval_forest taus')
  end.

End CHILDREN.

Definition eval_node (A : N_aug N) (omega : list Sigma) (args : option (hlist ssem omega)) : option (sem A) := do
  'vs <- args;
  action A omega vs.

Fixpoint eval_tree (tau : tree) : option (ssem (root tau)) :=
  match tau with
  | TokenTree.Leaf t => Some t
  | TokenTree.Node A taus => eval_node A (L.map root taus) (_eval_forest eval_tree taus)
  end.

Definition eval_forest : forall taus : list tree, option (hlist ssem (L.map root taus)) :=
  _eval_forest eval_tree.

Lemma _valid_node (A : N_aug N) (taus : list tree)
  (VALID : tree_valid grammar (erase (TokenTree.Node A taus)))
  : L.In (A, L.map root taus) (production_rules (G_aug grammar)) /\ forest_valid grammar (L.map erase taus).
Proof.
  rewrite <- roots_erase. change (tree_valid grammar (PtNode A (L.map erase taus))) in VALID.
  inv VALID. now split.
Qed.

Lemma eval_tree_valid (tau : tree)
  (VALID : tree_valid grammar (erase tau))
  (SOURCE : root tau ≠ inl start_symbol')
  : exists v, eval_tree tau = Some v.
Proof.
  revert tau VALID SOURCE. fix IH 1. intros [t | A taus] VALID SOURCE.
  - exists t. reflexivity.
  - obtain (RULE & CHILDREN) with VALID by _valid_node.
    obtain (FRESH & _) with RULE by production_fresh.
    assert (ARGS : exists vs, eval_forest taus = Some vs).
    { clear RULE VALID SOURCE. induction taus as [ | tau taus IH'].
      - exists tt. reflexivity.
      - simpl in CHILDREN, FRESH. inv CHILDREN.
        assert (SRC : root tau ≠ inl start_symbol').
        { intros EQ. apply FRESH. now left. }
        assert (TAIL : ~ L.In (inl start_symbol') (L.map root taus)).
        { intros IN. apply FRESH. now right. }
        obtain (v & HEAD) with TREE SRC by IH.
        obtain (vs & REST) with FOREST TAIL by IH'.
        exists (v, vs). unfold eval_forest in *. cbn [_eval_forest]. now rewrite HEAD, REST.
    }
    destruct ARGS as (vs & ARGS).
    simpl in SOURCE. assert (NE : A ≠ start_symbol') by congruence.
    assert (TOTAL : action A (L.map root taus) vs ≠ None) by now apply action_total.
    cbn [eval_tree]. unfold eval_forest in ARGS. rewrite ARGS.
    unfold eval_node. simpl. destruct (action A (L.map root taus) vs); [ | contradiction]. eexists. reflexivity.
Qed.

Corollary eval_tree_total (x : list T) (tau : tree)
  (TREE : parse_tree grammar x (erase tau))
  : exists v, eval_tree tau = Some v.
Proof.
  destruct TREE as [VALID ROOT YIELD]. apply eval_tree_valid; [exact VALID | ].
  rewrite <- root_erase, ROOT. discriminate.
Qed.

(** Check the root before applying the outermost action. Using the
    expected symbol at that call avoids transporting a computed value
    along a proof of equality. *)
Definition result : Type :=
  sem start.

Definition eval_root (tau : tree) : option result :=
  match tau with
  | TokenTree.Leaf _ => None
  | TokenTree.Node A taus => if B.decide (A = start) then eval_node start (L.map root taus) (eval_forest taus) else None
  end.

Lemma eval_root_total (x : list T) (tau : tree)
  (TREE : parse_tree grammar x (erase tau))
  : exists v, eval_root tau = Some v.
Proof.
  obtain (v & VALUE) with TREE by eval_tree_total. destruct TREE as [VALID ROOT YIELD].
  rewrite root_erase in ROOT. destruct tau as [t | A taus]; [discriminate | ].
  injection ROOT as ->. exists v. unfold eval_root.
  destruct (B.decide (start = start)); [exact VALUE | contradiction].
Qed.

Variant Failure : Type :=
  | FrontendFailure (error : Tokens.Failure)
  | SemanticFailure.

Definition run_ast (cs : list ascii) : Failure + result :=
  match Tokens.run cs with
  | inl error => inl (FrontendFailure error)
  | inr tau => maybe (inl SemanticFailure) inr (eval_root tau)
  end.

Definition run_string (source : string) : Failure + result :=
  run_ast (list_ascii_of_string source).

Theorem run_ast_correct (cs : list ascii) (v : result)
  : run_ast cs = inr v <-> (exists tau : tree, Tokens.run cs = inr tau /\ eval_root tau = Some v).
Proof.
  split.
  - unfold run_ast. destruct (Tokens.run cs) as [error | tau]; [discriminate | ].
    destruct (eval_root tau) as [v' | ] eqn: VALUE; [ | discriminate].
    intros EQ. injection EQ as <-. now exists tau.
  - intros (tau & RUN & VALUE). unfold run_ast. now rewrite RUN, VALUE.
Qed.

Theorem run_ast_selected (cs : list ascii) (v : result)
  : run_ast cs = inr v <-> (exists tau : tree, Core.selected_source_parse_tree cs (erase tau) /\ source_tokens cs (tokens tau) /\ eval_root tau = Some v).
Proof.
  rewrite run_ast_correct. split; intros (tau & REST); exists tau.
  - rewrite Tokens.run_selected_iff in REST. tauto.
  - rewrite Tokens.run_selected_iff. tauto.
Qed.

Theorem run_ast_no_semantic_failure (cs : list ascii)
  : run_ast cs ≠ inl SemanticFailure.
Proof.
  unfold run_ast. destruct (Tokens.run cs) as [error | tau] eqn: RUN; [discriminate | ].
  obtain [x TOKENS TREE] with RUN by Tokens.run_sound.
  obtain (v & VALUE) with TREE by eval_root_total. rewrite VALUE. discriminate.
Qed.

Corollary run_ast_frontend_failure (cs : list ascii) (error : Tokens.Failure)
  : run_ast cs = inl (FrontendFailure error) <-> Tokens.run cs = inl error.
Proof.
  unfold run_ast. destruct (Tokens.run cs) as [error' | tau].
  - split; congruence.
  - destruct (eval_root tau); split; discriminate.
Qed.

Theorem run_ast_failure_iff (cs : list ascii)
  : (exists error, run_ast cs = inl error) <-> ~ (exists tau, Core.selected_source_parse_tree cs tau).
Proof.
  rewrite <- Tokens.run_failure_iff. split.
  - intros ([error | ] & FAIL).
    + exists error. now rewrite <- run_ast_frontend_failure.
    + contradiction (run_ast_no_semantic_failure cs FAIL).
  - intros (error & FAIL). exists (FrontendFailure error). now rewrite run_ast_frontend_failure.
Qed.

Definition run_ast_certified (cs : list ascii)
  : { r : Tokens.Failure + result | run_ast cs = either (fun error => inl (FrontendFailure error)) inr r }.
Proof.
  destruct (run_ast cs) as [[error | ] | v] eqn: RUN.
  - exists (inl error). reflexivity.
  - exfalso. exact (run_ast_no_semantic_failure cs RUN).
  - exists (inr v). reflexivity.
Defined.

Definition run_ast_total (cs : list ascii) : Tokens.Failure + result :=
  proj1_sig (run_ast_certified cs).

Corollary run_ast_total_spec (cs : list ascii)
  : run_ast cs = either (fun error => inl (FrontendFailure error)) inr (run_ast_total cs).
Proof.
  exact (proj2_sig (run_ast_certified cs)).
Qed.

Corollary run_ast_total_correct (cs : list ascii) (v : result)
  : run_ast_total cs = inr v <-> (exists tau : tree, Core.selected_source_parse_tree cs (erase tau) /\ source_tokens cs (tokens tau) /\ eval_root tau = Some v).
Proof.
  rewrite <- run_ast_selected, run_ast_total_spec. destruct (run_ast_total cs); simpl; split; congruence.
Qed.

Corollary run_ast_total_failure (cs : list ascii) (error : Tokens.Failure)
  : run_ast_total cs = inl error <-> Tokens.run cs = inl error.
Proof.
  rewrite <- run_ast_frontend_failure, run_ast_total_spec. destruct (run_ast_total cs); simpl; split; congruence.
Qed.

Theorem run_ast_total_failure_iff (cs : list ascii)
  : (exists error, run_ast_total cs = inl error) <-> ~ (exists tau, Core.selected_source_parse_tree cs tau).
Proof.
  rewrite <- Tokens.run_failure_iff. split; intros (error & FAIL); exists error.
  - now rewrite <- run_ast_total_failure.
  - now rewrite run_ast_total_failure.
Qed.

End CompiledSemantics.
