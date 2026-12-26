Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Control.CFGrammar.

Module Token.

(** A classified terminal together with the spelling of its source lexeme. *)
#[universes(template), projections(primitive)]
Record t (Kind : Type) : Type :=
  mk
  { kind : Kind
  ; lexeme : string
  } as token.

#[global] Arguments mk {Kind} _ _.
#[global] Arguments kind {Kind} _.
#[global] Arguments lexeme {Kind} _.

End Token.

Module TokenTree.

Import FactsAboutCFG.
Import DoNotations.

#[local] Open Scope monad_scope.

#[universes(template)]
Inductive t (N : Type) (Payload : Type) : Type :=
  | Leaf (token : Payload)
  | Node (A : N_aug N) (taus : list (t N Payload)).

#[global] Arguments Leaf {N} {Payload} token.
#[global] Arguments Node {N} {Payload} A taus.

Section TREE.

Context {N : Type} {T : Type} {Payload : Type}.

Fixpoint tokens_into (tau : t N Payload) (suffix : list Payload) : list Payload :=
  match tau with
  | Leaf token => token :: suffix
  | Node A taus => L.fold_right tokens_into suffix taus
  end.

Definition tokens (tau : t N Payload) : list Payload :=
  tokens_into tau [].

Lemma tokens_into_app (tau : t N Payload) (suffix : list Payload) (suffix' : list Payload)
  : tokens_into tau (suffix ++ suffix') = tokens_into tau suffix ++ suffix'.
Proof.
  revert tau suffix suffix'. fix IH 1. intros [token | A taus] suffix suffix'; [reflexivity | ].
  simpl. induction taus as [ | tau taus IH']; [reflexivity | ].
  simpl. rewrite IH', IH. reflexivity.
Qed.

Corollary tokens_into_spec (tau : t N Payload) (suffix : list Payload)
  : tokens_into tau suffix = tokens tau ++ suffix.
Proof.
  unfold tokens. rewrite <- tokens_into_app. reflexivity.
Qed.

Lemma tokens_node (A : N_aug N) (taus : list (t N Payload))
  : tokens (Node A taus) = L.flat_map tokens taus.
Proof.
  unfold tokens at 1. simpl. induction taus as [ | tau taus IH]; [reflexivity | ].
  simpl. now rewrite tokens_into_spec, IH.
Qed.

Fixpoint erase (key : Payload -> T) (tau : t N Payload) : raw_parse_tree N T :=
  match tau with
  | Leaf token => PtLeaf (of_T (key token))
  | Node A taus => PtNode A (L.map (erase key) taus)
  end.

Lemma erase_yield (key : Payload -> T) (tau : t N Payload)
  : yield (erase key tau) = L.map (fun token : Payload => of_T (key token)) (tokens tau).
Proof.
  revert tau. fix IH 1. intros [token | A taus]; [reflexivity | ].
  rewrite tokens_node.
  change (yield (L.map (erase key) taus) = L.map (fun token : Payload => of_T (key token)) (L.flat_map tokens taus)).
  induction taus as [ | tau taus IH']; [reflexivity | ].
  change (yield (erase key tau) ++ yield (L.map (erase key) taus) = L.map (fun token : Payload => of_T (key token)) (tokens tau ++ L.flat_map tokens taus)).
  now rewrite L.map_app, IH, IH'.
Qed.

Context {T_hasEqDec : hasEqDec T}.

Definition attach_children (attach_child : raw_parse_tree N T -> list Payload -> option (t N Payload * list Payload)) (taus : raw_parse_forest N T) : list Payload -> option (list (t N Payload) * list Payload) :=
  let HACK go := L.fold_right go (fun input : list Payload => Some ([], input)) taus in
  HACK $ fun tau : raw_parse_tree N T => fun rest : list Payload -> option (list (t N Payload) * list Payload) => fun input : list Payload => do
    '(tau', input') <- attach_child tau input;
    option_map (fun result : list (t N Payload) * list Payload => (tau' :: fst result, snd result)) (rest input').

Fixpoint attach (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload) {struct tau} : option (t N Payload * list Payload) :=
  match tau with
  | PtLeaf EOF => None
  | PtLeaf (of_T t) =>
    match input with
    | [] => None
    | token :: input' => if Prelude.eqb (key token) t then Some (Leaf token, input') else None
    end
  | PtNode A taus => option_map (fun result : list (t N Payload) * list Payload => (Node A (fst result), snd result)) (attach_children (attach key) taus input)
  end.

Definition decorate (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload) : option (t N Payload) :=
  match attach key tau input with
  | Some (tau', []) => Some tau'
  | _ => None
  end.

Lemma attach_erase (key : Payload -> T) (tau : t N Payload) (input : list Payload)
  : attach key (erase key tau) (tokens tau ++ input) = Some (tau, input).
Proof.
  revert tau input. fix IH 1. intros [token | A taus] input.
  - assert (KEY : Prelude.eqb (key token) (key token) = true) by now rewrite Prelude.eqb_eq.
    simpl. now rewrite KEY.
  - assert (CHILDREN : forall taus : list (t N Payload), forall input : list Payload, attach_children (attach key) (L.map (erase key) taus) (L.flat_map tokens taus ++ input) = Some (taus, input)).
    { intros taus'. induction taus' as [ | tau taus' IH']; intros input'.
      - reflexivity.
      - simpl. rewrite <- L.app_assoc, IH. simpl. rewrite IH'. reflexivity.
    }
    rewrite tokens_node. simpl. now rewrite CHILDREN.
Qed.

Lemma decorate_erase (key : Payload -> T) (tau : t N Payload)
  : decorate key (erase key tau) (tokens tau) = Some tau.
Proof.
  pose proof (attach_erase key tau []) as ATTACHED.
  rewrite L.app_nil_r in ATTACHED. unfold decorate. now rewrite ATTACHED.
Qed.

Lemma erase_tokens_injective (key : Payload -> T) (tau : t N Payload) (tau' : t N Payload)
  (ERASE : erase key tau = erase key tau')
  (TOKENS : tokens tau = tokens tau')
  : tau = tau'.
Proof.
  pose proof (decorate_erase key tau) as DECORATED.
  rewrite ERASE, TOKENS, decorate_erase in DECORATED. now inv DECORATED.
Qed.

Lemma attach_sound (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload) (tau' : t N Payload) (input' : list Payload)
  (ATTACHED : attach key tau input = Some (tau', input'))
  : erase key tau' = tau /\ input = tokens tau' ++ input'.
Proof.
  revert tau input tau' input' ATTACHED. fix IH 1.
  intros tau input tau' input' ATTACHED. destruct tau as [t | A taus].
  - destruct t as [ | t]; [discriminate | ].
    destruct input as [ | token input]; [discriminate | ].
    simpl in ATTACHED. destruct (Prelude.eqb (key token) t) eqn: KEY; [ | discriminate].
    rewrite Prelude.eqb_eq in KEY. inv ATTACHED. now split.
  - assert (CHILDREN : forall taus : raw_parse_forest N T, forall input : list Payload, forall taus' : list (t N Payload), forall input' : list Payload, attach_children (attach key) taus input = Some (taus', input') -> L.map (erase key) taus' = taus /\ input = L.flat_map tokens taus' ++ input').
    { intros taus'. induction taus' as [ | tau taus' IH']; intros input'' taus'' input''' ATTACHED'.
      - simpl in ATTACHED'. inv ATTACHED'. now split.
      - simpl in ATTACHED'. destruct (attach key tau input'') as [[tau'' input''''] | ] eqn: FIRST; [ | discriminate].
        simpl in ATTACHED'. destruct (attach_children (attach key) taus' input'''') as [[taus''' input'''''] | ] eqn: REST; [ | discriminate].
        inv ATTACHED'. obtain [ERASE TOKENS] with FIRST by IH.
        obtain [ERASE' TOKENS'] with REST by IH'.
        simpl. rewrite ERASE, ERASE', TOKENS, TOKENS', L.app_assoc. now split.
    }
    simpl in ATTACHED. destruct (attach_children (attach key) taus input) as [[taus' input''] | ] eqn: CHILDREN'; [ | discriminate].
    inv ATTACHED. obtain [ERASE TOKENS] with CHILDREN' by CHILDREN.
    rewrite tokens_node. simpl. now rewrite ERASE.
Qed.

Lemma attach_complete (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload) (z : list (T_aug T))
  (YIELD : yield tau ++ z = L.map (fun token : Payload => of_T (key token)) input)
  : exists tau' : t N Payload, exists input' : list Payload, attach key tau input = Some (tau', input') /\ L.map (fun token : Payload => of_T (key token)) input' = z.
Proof.
  revert tau input z YIELD. fix IH 1.
  intros tau input z YIELD. destruct tau as [t | A taus].
  - destruct input as [ | token input]; [discriminate | ].
    simpl in YIELD. injection YIELD as KEY SUFFIX. subst t.
    assert (KEY : Prelude.eqb (key token) (key token) = true) by now rewrite Prelude.eqb_eq.
    simpl. rewrite KEY. exists (Leaf token), input. now split.
  - assert (CHILDREN : forall taus : raw_parse_forest N T, forall input : list Payload, forall z : list (T_aug T), yield taus ++ z = L.map (fun token : Payload => of_T (key token)) input -> exists taus' : list (t N Payload), exists input' : list Payload, attach_children (attach key) taus input = Some (taus', input') /\ L.map (fun token : Payload => of_T (key token)) input' = z).
    { intros taus'. induction taus' as [ | tau taus' IH']; intros input' z' YIELD'.
      - exists [], input'. simpl in *. now split.
      - change ((yield tau ++ yield taus') ++ z' = L.map (fun token : Payload => of_T (key token)) input') in YIELD'.
        rewrite <- L.app_assoc in YIELD'.
        obtain (tau' & input'' & ATTACHED & SUFFIX) with YIELD' by IH.
        symmetry in SUFFIX. obtain (taus'' & input''' & ATTACHED' & SUFFIX') with SUFFIX by IH'.
        exists (tau' :: taus''), input'''. simpl. rewrite ATTACHED. simpl. rewrite ATTACHED'. now split.
    }
    change (yield taus ++ z = L.map (fun token : Payload => of_T (key token)) input) in YIELD.
    obtain (taus' & input' & ATTACHED & SUFFIX) with YIELD by CHILDREN.
    exists (Node A taus'), input'. simpl. rewrite ATTACHED. now split.
Qed.

Lemma decorate_sound (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload) (tau' : t N Payload)
  (DECORATED : decorate key tau input = Some tau')
  : erase key tau' = tau /\ tokens tau' = input.
Proof.
  unfold decorate in DECORATED. destruct (attach key tau input) as [[tau'' input'] | ] eqn: ATTACHED; [ | discriminate].
  destruct input'; [ | discriminate]. inv DECORATED.
  obtain [ERASE TOKENS] with ATTACHED by attach_sound.
  rewrite L.app_nil_r in TOKENS. now split.
Qed.

Lemma decorate_iff (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload) (tau' : t N Payload)
  : decorate key tau input = Some tau' <-> (erase key tau' = tau /\ tokens tau' = input).
Proof.
  split.
  - intros DECORATED. now eapply decorate_sound.
  - intros [ERASE TOKENS]. rewrite <- ERASE, <- TOKENS. eapply decorate_erase.
Qed.

Lemma decorate_complete (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload)
  (YIELD : yield tau = L.map (fun token : Payload => of_T (key token)) input)
  : exists tau' : t N Payload, decorate key tau input = Some tau'.
Proof.
  assert (YIELD' : yield tau ++ [] = L.map (fun token : Payload => of_T (key token)) input) by now rewrite L.app_nil_r.
  obtain (tau' & input' & ATTACHED & SUFFIX) with YIELD' by attach_complete.
  destruct input'; [ | discriminate]. exists tau'. unfold decorate. now rewrite ATTACHED.
Qed.

Lemma decorate_exists_iff (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload)
  : (exists tau' : t N Payload, decorate key tau input = Some tau') <-> yield tau = L.map (fun token : Payload => of_T (key token)) input.
Proof.
  split.
  - intros [tau' DECORATED]. obtain [ERASE TOKENS] with DECORATED by decorate_sound.
    rewrite <- ERASE, erase_yield, TOKENS. reflexivity.
  - intros YIELD. now eapply decorate_complete.
Qed.

Definition decorate_certified (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload)
  (YIELD : yield tau = L.map (fun token : Payload => of_T (key token)) input)
  : { tau' : t N Payload | erase key tau' = tau /\ tokens tau' = input }.
Proof.
  destruct (decorate key tau input) as [tau' | ] eqn: DECORATED.
  - exists tau'. now eapply decorate_sound.
  - exfalso. obtain [tau' DECORATED'] with YIELD by decorate_complete. congruence.
Defined.

Definition decorate_total (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload) (YIELD : yield tau = L.map (fun token : Payload => of_T (key token)) input) : t N Payload :=
  proj1_sig (decorate_certified key tau input YIELD).

Corollary decorate_total_spec (key : Payload -> T) (tau : raw_parse_tree N T) (input : list Payload)
  (YIELD : yield tau = L.map (fun token : Payload => of_T (key token)) input)
  : erase key (decorate_total key tau input YIELD) = tau /\ tokens (decorate_total key tau input YIELD) = input.
Proof.
  exact (proj2_sig (decorate_certified key tau input YIELD)).
Qed.

End TREE.

End TokenTree.
