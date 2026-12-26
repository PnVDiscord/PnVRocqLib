Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.Data.BinaryTrie.
Require Import PnV.Data.SymbolDictionary.
Require Import PnV.Control.CFGrammar.
Require Import PnV.Data.Automata.
Require Import Stdlib.NArith.NArith.

#[local] Infix "\in" := E.In : type_scope.

Module PushdownWord.

Import BinaryTrie.
Import PushdownCertificate.Compressed.
Import SharedWord.

Section WORD.

Context {T : Type} (label : N -> option T).

Definition prefix (i : N) (xs : list (symbol T)) : list (symbol T) :=
  maybe xs (fun t => Literal t :: xs) (label i).

Definition body (d : node) : list (symbol T) :=
  match d with
  | Pop i => prefix i []
  | Replace i j => prefix i [Reference j]
  | Push i j j' => prefix i [Reference j; Reference j']
  end.

Definition edge (e : hop) : list (symbol T) :=
  match e with
  | ReplaceHead i | PushFirst i => prefix i []
  | PushSecond i j => prefix i [Reference j]
  end.

Definition project (cert : PushdownCertificate.Compressed.t) (suffix : list T) : SharedWord.t T :=
  SharedWord.mk (L.map body cert.(pops)) (L.flat_map edge cert.(stem) ++ L.map Literal suffix).

Corollary prefix_length (i : N) (xs : list (symbol T))
  : length (prefix i xs) <= S (length xs).
Proof.
  unfold prefix. destruct (label i); simpl; lia.
Qed.

Lemma project_size (cert : PushdownCertificate.Compressed.t) (suffix : list T)
  : SharedWord.size (project cert suffix) <= 4 * length cert.(pops) + 2 * length cert.(stem) + length suffix.
Proof.
  unfold SharedWord.size, project. cbn [root productions]. rewrite L.length_app, L.length_map.
  assert (POPS : forall ds, L.fold_right (fun rhs : list (symbol T) => Nat.add (S (length rhs))) 0 (L.map body ds) <= 4 * length ds).
  { induction ds as [ | d ds IH]; [reflexivity | ].
    assert (SIZE : length (body d) <= 3).
    { destruct d; (eapply Nat.le_trans; [apply prefix_length | simpl; lia]). }
    cbn [L.fold_right L.map length]. lia.
  }
  assert (STEM : forall path, length (L.flat_map edge path) <= 2 * length path).
  { induction path as [ | e path IH]; [reflexivity | ].
    assert (SIZE : length (edge e) <= 2).
    { destruct e; (eapply Nat.le_trans; [apply prefix_length | simpl; lia]). }
    cbn [L.flat_map length]. rewrite L.length_app. lia.
  }
  pose proof (POPS cert.(pops)) as POPS'. pose proof (STEM cert.(stem)) as STEM'. lia.
Qed.

Definition leaf (i : N) : option (tree T) :=
  fmap Leaf (label i).

Corollary sequence_prefix (table : NMap.t (option (tree T))) (i : N) (xs : list (symbol T))
  : sequence table (prefix i xs) = cat (leaf i) (sequence table xs).
Proof.
  unfold prefix, leaf. now destruct (label i).
Qed.

Corollary sequence_one_ref (table : NMap.t (option (tree T))) (j : N)
  : sequence table [Reference j] = value None table j.
Proof.
  change (cat (value None table j) None = value None table j). now destruct (value None table j).
Qed.

Lemma sequence_body (table : NMap.t (option (tree T))) (d : node)
  : sequence table (body d) = node_value leaf cat None table d.
Proof.
  destruct d as [i | i j | i j j']; cbn [body node_value]; rewrite sequence_prefix.
  - now destruct (leaf i).
  - now rewrite sequence_one_ref.
  - change (cat (leaf i) (cat (value None table j) (sequence table [Reference j'])) = cat (leaf i) (cat (value None table j) (value None table j'))). now rewrite sequence_one_ref.
Qed.

Lemma evaluate_bodies (nodes : list node) (next : N) (table : NMap.t (option (tree T)))
  : evaluate (L.map body nodes) next table = fold_nodes leaf cat None nodes next table.
Proof.
  revert next table. induction nodes as [ | d nodes IH]; intros next table; [reflexivity | ].
  cbn [L.map evaluate fold_nodes]. now rewrite sequence_body, IH.
Qed.

Lemma sequence_edge (table : NMap.t (option (tree T))) (e : hop)
  : sequence table (edge e) = hop_value leaf cat None table e.
Proof.
  destruct e as [i | i | i j]; cbn [edge hop_value]; rewrite sequence_prefix.
  - now destruct (leaf i).
  - now destruct (leaf i).
  - now rewrite sequence_one_ref.
Qed.

Lemma path_contents (table : NMap.t (option (tree T))) (path : list hop)
  : materialize (sequence table (L.flat_map edge path)) = materialize (fold_path leaf cat None table path).
Proof.
  induction path as [ | e path IH]; [reflexivity | ].
  change (materialize (sequence table (edge e ++ L.flat_map edge path)) = materialize (cat (hop_value leaf cat None table e) (fold_path leaf cat None table path))).
  now rewrite sequence_app, materialize_cat, sequence_edge, IH.
Qed.

Lemma literal_contents (table : NMap.t (option (tree T))) (xs : list T)
  : materialize (sequence table (L.map Literal xs)) = xs.
Proof.
  induction xs as [ | x xs IH]; [reflexivity | ].
  change (materialize (cat (Some (Leaf x)) (sequence table (L.map Literal xs))) = x :: xs).
  now rewrite materialize_cat, IH.
Qed.

Lemma contents_project (cert : PushdownCertificate.Compressed.t) (suffix : list T) (f : nat -> option T)
  (LABEL : forall i, label i = f (N.to_nat i))
  : contents (project cert suffix) = L.mapMaybe f (PushdownCertificate.Compressed.expand cert).(PushdownCertificate.stem) ++ suffix.
Proof.
  unfold contents, project. cbn [productions root]. rewrite evaluate_bodies, sequence_app, path_contents, literal_contents.
  f_equal. unfold PushdownCertificate.Compressed.expand. cbn [PushdownCertificate.stem].
  set (R := fun xs : option (tree T) => fun is : list nat => materialize xs = L.mapMaybe f is).
  assert (ATOM : forall i, R (leaf i) (ordinal i)).
  { intros i. unfold R, leaf, ordinal. rewrite LABEL. simpl. now destruct (f (N.to_nat i)). }
  assert (JOIN : forall x, forall x', forall y, forall y', R x y -> R x' y' -> R (cat x x') (y ++ y')).
  { unfold R. intros x x' y y' EQ EQ'. now rewrite materialize_cat, L.mapMaybe_app, EQ, EQ'. }
  eapply fold_path_fusion with (R := R); [exact ATOM | exact JOIN | reflexivity | ].
  eapply fold_nodes_fusion; [exact ATOM | exact JOIN | ]. now apply related_empty.
Qed.

End WORD.

End PushdownWord.

Module PGS.

Import FactsAboutCFG.
Import DoNotations.

#[local] Open Scope monad_scope.

#[universes(template)]
Variant action {N : Type} {T : Type} : Type :=
  | Shift (q : nat)
  | Reduce (A : N_aug N) (rhs : list (N_aug N + T_aug T)).

#[global] Arguments action : clear implicits.

#[universes(template)]
Variant BuildError {N : Type} {T : Type} : Type :=
  | NotCFG
  | UnproductiveNonterminal (A : N_aug N)
  | UncertifiedTermination
  | ShiftReduceConflict (q : nat) (t : T_aug T) (actions : list (action N T))
  | ReduceReduceConflict (q : nat) (t : T_aug T) (actions : list (action N T)).

#[global] Arguments BuildError : clear implicits.

#[global]
Instance action_hasEqDec {N : Type} {T : Type}
  (N_hasEqDec : hasEqDec N)
  (T_hasEqDec : hasEqDec T)
  : hasEqDec (action N T).
Proof.
  pose proof nat_hasEqDec as STATE_hasEqDec.
  pose proof (N_aug_hasEqDec N_hasEqDec) as LHS_hasEqDec.
  pose proof (list_hasEqDec (sum_hasEqDec (N_aug_hasEqDec N_hasEqDec) (T_aug_hasEqDec T_hasEqDec))) as RHS_hasEqDec.
  red in STATE_hasEqDec, LHS_hasEqDec, RHS_hasEqDec |- *. decide equality.
Defined.

(* The rows are indexed by states. A missing action is an error entry, and shifting [EOF] accepts the input. *)
#[universes(template), projections(primitive)]
Record Parser {N : Type} {T : Type} : Type :=
  mk
  { start_state : nat
  ; action_rows : list (list (T_aug T * option (action N T)))
  ; goto_rows : list (list (N_aug N * nat))
  } as P.

#[global] Arguments Parser : clear implicits.
#[global] Arguments mk {N} {T}.

Definition lookup_action {N : Type} {T : Type} {T_hasEqDec : hasEqDec T} (rows : list (list (T_aug T * option (action N T)))) (q : nat) (t : T_aug T) : option (action N T) :=
  maybe None (fun row => maybe None snd (L.find (fun cell => Prelude.eqb (fst cell) t) row)) (L.nth_error rows q).

Definition lookup_goto {N : Type} {N_hasEqDec : hasEqDec N} (rows : list (list (N_aug N * nat))) (q : nat) (A : N_aug N) : nat :=
  maybe 0 (fun row => maybe 0 snd (L.find (fun cell => Prelude.eqb (fst cell) A) row)) (L.nth_error rows q).

Definition action_at {N : Type} {T : Type} {T_hasEqDec : hasEqDec T} (P : Parser N T) : nat -> T_aug T -> option (action N T) :=
  lookup_action P.(action_rows).

Definition goto_at {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} (P : Parser N T) : nat -> N_aug N -> nat :=
  lookup_goto P.(goto_rows).

Section GRAMMAR_CHECK.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition check_CFG : bool :=
  let HACK go := go (nonterminal_symbols G) (vocabulary G) in
  HACK $ fun Ns => fun Xs => L.existsb (Prelude.eqb G.(CFG.start_symbol)) Ns && L.forallb (fun rho => L.existsb (Prelude.eqb (fst rho)) Ns && L.forallb (fun X => L.existsb (Prelude.eqb X) Xs) (snd rho)) (production_rules G).

Theorem check_CFG_spec
  : check_CFG = true <-> isCFG G.
Proof.
  unfold check_CFG. cbv beta zeta delta [B.dollar].
  rewrite andb_true_iff, L.existsb_exists, L.forallb_forall. split.
  - intros ((A & START & EQ) & RULES). rewrite eqb_eq in EQ. subst A.
    econs; [exact START | ].
    intros A omega PRODUCTION. obtain OK with PRODUCTION by RULES.
    rewrite andb_true_iff, L.existsb_exists, L.forallb_forall in OK. destruct OK as ((B & DECLARED & EQ) & SYMBOLS).
    rewrite eqb_eq in EQ. simpl in EQ. subst B.
    split; [exact DECLARED | ]. rewrite L.Forall_forall.
    intros X IN. obtain FOUND with IN by SYMBOLS.
    rewrite L.existsb_exists in FOUND. destruct FOUND as (Y & VOCABULARY & EQ).
    rewrite eqb_eq in EQ. now subst Y.
  - intros [START RULES]. split.
    + exists G.(CFG.start_symbol). split; [exact START | ].
      now rewrite eqb_eq.
    + intros [A omega] PRODUCTION. obtain [DECLARED SYMBOLS] with PRODUCTION by RULES.
      rewrite L.Forall_forall in SYMBOLS. rewrite andb_true_iff, L.existsb_exists, L.forallb_forall. split.
      * exists A. split; [exact DECLARED | ].
        now rewrite eqb_eq.
      * intros X IN. rewrite L.existsb_exists. exists X.
        split; [now eapply SYMBOLS | ]. now rewrite eqb_eq.
Qed.

End GRAMMAR_CHECK.

Section PRODUCTIVITY_CHECK.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Definition find_unproductive : option (N_aug N) :=
  let HACK go := go (generating_nonterminals G) in
  HACK $ fun generating => L.find (fun A => negb (FS.mem A generating)) (LALR1.nonterminals G).

Theorem find_unproductive_None
  (H_G : isCFG G)
  : find_unproductive = None <-> isAllProductive G.
Proof.
  obtain [_ GENERATING] with H_G by generating_by_bounded_iteration.
  obtain [PRODUCTIVE _] with H_G by generating_iff_productive.
  unfold find_unproductive. cbv beta zeta delta [B.dollar]. split.
  - intros NONE A DECLARED.
    assert (LISTED : L.In A (LALR1.nonterminals G)).
    { unfold LALR1.nonterminals. now rewrite L.nodup_In. }
    obtain MEMBER with NONE LISTED by L.find_none.
    rewrite negb_false_iff, FS.mem_eq_spec, GENERATING in MEMBER.
    now rewrite <- PRODUCTIVE by exact DECLARED.
  - intros ALL. destruct (L.find _ _) as [A | ] eqn: FIND; [ | reflexivity].
    obtain [DECLARED MISSING] with FIND by L.find_some.
    unfold LALR1.nonterminals in DECLARED. rewrite L.nodup_In in DECLARED.
    rewrite negb_true_iff, FS.mem_eq_spec, GENERATING in MISSING.
    contradiction MISSING. rewrite PRODUCTIVE by exact DECLARED.
    eapply ALL. exact DECLARED.
Qed.

Theorem find_unproductive_Some (A : N_aug N)
  (H_G : isCFG G)
  (FOUND : find_unproductive = Some A)
  : L.In A (nonterminal_symbols (G_aug G)) /\ ~ isProductive G [inl A].
Proof.
  obtain [_ GENERATING] with H_G by generating_by_bounded_iteration.
  obtain [PRODUCTIVE _] with H_G by generating_iff_productive.
  unfold find_unproductive in FOUND. cbv beta zeta delta [B.dollar] in FOUND.
  obtain [DECLARED MISSING] with FOUND by L.find_some.
  unfold LALR1.nonterminals in DECLARED. rewrite L.nodup_In in DECLARED.
  rewrite negb_true_iff, FS.mem_eq_spec, GENERATING in MISSING.
  split; [exact DECLARED | ]. intros PROD.
  contradiction MISSING. now rewrite PRODUCTIVE by exact DECLARED.
Qed.

End PRODUCTIVITY_CHECK.

Section ACTION_TABLE.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

(* A reduction ranks at [2 * p + 1] for the level [p] of its rule. A shift ranks just below, at, or just above the rules of its token's level, as the token associates to the left, not at all, or to the right. *)
Definition rank (t : T_aug T) (a : action N T) : option nat :=
  match a with
  | Shift _ =>
    match (G_aug G).(CFG.terminal_priority) t with
    | Some (p, CFG.LeftAssoc) => Some (2 * p)
    | Some (p, CFG.NonAssoc) => Some (2 * p + 1)
    | Some (p, CFG.RightAssoc) => Some (2 * p + 2)
    | None => None
    end
  | Reduce A rhs => option_map (fun p => 2 * p + 1) ((G_aug G).(CFG.production_priority) (A, rhs))
  end.

Definition outranksb (t : T_aug T) (a : action N T) (b : action N T) : bool :=
  match rank t a, rank t b with
  | Some k, Some k' => Nat.ltb k' k
  | _, _ => false
  end.

Variant outranks (t : T_aug T) (a : action N T) (b : action N T) : Prop :=
  | outranks_intro (k : nat) (k' : nat)
    (RANK : rank t a = Some k)
    (RANK' : rank t b = Some k')
    (LT : k' < k)
    : outranks t a b.

Lemma outranksb_spec (t : T_aug T) (a : action N T) (b : action N T)
  : outranksb t a b = true <-> outranks t a b.
Proof.
  unfold outranksb. split.
  - destruct (rank t a) as [k | ] eqn: RANK, (rank t b) as [k' | ] eqn: RANK'; try discriminate.
    intros LT. rewrite Nat.ltb_lt in LT.
    eapply outranks_intro; [exact RANK | exact RANK' | exact LT].
  - intros [k k' RANK RANK' LT]. rewrite RANK, RANK'.
    now rewrite Nat.ltb_lt.
Qed.

Lemma outranks_asymmetric (t : T_aug T) (a : action N T) (b : action N T)
  (OUTRANKS : outranks t a b)
  (OUTRANKS' : outranks t b a)
  : False.
Proof.
  destruct OUTRANKS as [k k' RANK RANK' LT], OUTRANKS' as [l l' RANK'' RANK''' LT'].
  rewrite RANK in RANK'''. rewrite RANK' in RANK''.
  inv RANK''. inv RANK'''. lia.
Qed.

Lemma outranks_tie (t : T_aug T) (a : action N T) (b : action N T)
  (TIE : rank t a = rank t b)
  (OUTRANKS : outranks t a b)
  : False.
Proof.
  destruct OUTRANKS as [k k' RANK RANK' LT].
  rewrite RANK, RANK' in TIE. inv TIE. lia.
Qed.

(* The chosen action outranks every other candidate; a single candidate needs no priority. *)
Definition resolve (t : T_aug T) (actions : list (action N T)) : option (action N T) :=
  match actions with
  | [] => None
  | [a] => Some a
  | _ => L.find (fun a => L.forallb (fun b => Prelude.eqb a b || outranksb t a b) actions) actions
  end.

Lemma resolve_unfold (t : T_aug T) (actions : list (action N T))
  : resolve t actions = L.find (fun a => L.forallb (fun b => Prelude.eqb a b || outranksb t a b) actions) actions.
Proof.
  destruct actions as [ | a [ | b actions ]]; [reflexivity | | reflexivity].
  assert (EQ : Prelude.eqb a a = true) by now rewrite eqb_eq.
  simpl. rewrite EQ. reflexivity.
Qed.

Variant wins (t : T_aug T) (actions : list (action N T)) (a : action N T) : Prop :=
  | wins_intro
    (MEMBER : L.In a actions)
    (DOMINANT : forall b, L.In b actions -> b ≠ a -> outranks t a b)
    : wins t actions a.

Lemma dominant_test (t : T_aug T) (actions : list (action N T)) (a : action N T)
  : L.forallb (fun b => Prelude.eqb a b || outranksb t a b) actions = true <-> (forall b, L.In b actions -> b ≠ a -> outranks t a b).
Proof.
  rewrite L.forallb_forall. split.
  - intros TEST b IN NE. obtain OK with IN by TEST.
    rewrite orb_true_iff, eqb_eq, outranksb_spec in OK.
    destruct OK as [EQ | OUTRANKS]; [congruence | exact OUTRANKS].
  - intros DOMINANT b IN. rewrite orb_true_iff, eqb_eq, outranksb_spec.
    destruct (Prelude.eqb a b) eqn: EQ.
    + left. now rewrite eqb_eq in EQ.
    + right. rewrite eqb_neq in EQ.
      eapply DOMINANT; [exact IN | congruence].
Qed.

Theorem resolve_spec (t : T_aug T) (actions : list (action N T)) (a : action N T)
  : resolve t actions = Some a <-> wins t actions a.
Proof.
  rewrite resolve_unfold. split.
  - intros FIND. obtain [MEMBER TEST] with FIND by L.find_some.
    rewrite dominant_test in TEST. now econs.
  - intros [MEMBER DOMINANT]. destruct (L.find _ actions) as [b | ] eqn: FIND.
    + obtain [MEMBER' TEST] with FIND by L.find_some. rewrite dominant_test in TEST.
      destruct (Prelude.eqb b a) eqn: EQ.
      * rewrite eqb_eq in EQ. now subst b.
      * rewrite eqb_neq in EQ. exfalso.
        eapply outranks_asymmetric with (a := a) (b := b).
        { eapply DOMINANT; [exact MEMBER' | exact EQ]. }
        { eapply TEST; [exact MEMBER | congruence]. }
    + obtain FAIL with FIND MEMBER by L.find_none.
      assert (PASS : L.forallb (fun b => Prelude.eqb a b || outranksb t a b) actions = true) by now rewrite dominant_test.
      congruence.
Qed.

(* A nonassociative token blocks its shift together with the reductions of its level: the entry becomes an error. *)
Variant blocked (t : T_aug T) (actions : list (action N T)) : Prop :=
  | blocked_intro (p : nat) (q : nat) (b : action N T)
    (NONASSOC : (G_aug G).(CFG.terminal_priority) t = Some (p, CFG.NonAssoc))
    (SHIFT : L.In (Shift q) actions)
    (TIED : L.In b actions)
    (OTHER : b ≠ Shift q)
    (TIE : rank t b = rank t (Shift q))
    (TOP : forall b', L.In b' actions -> rank t b' = rank t (Shift q) \/ outranks t (Shift q) b')
    : blocked t actions.

Definition blockedb (t : T_aug T) (actions : list (action N T)) : bool :=
  match (G_aug G).(CFG.terminal_priority) t with
  | Some (_, CFG.NonAssoc) =>
    let HACK go := L.existsb go actions in
    HACK $ fun s =>
    match s with
    | Shift _ => L.existsb (fun b => negb (Prelude.eqb b s) && Prelude.eqb (rank t b) (rank t s)) actions && L.forallb (fun b => Prelude.eqb (rank t b) (rank t s) || outranksb t s b) actions
    | Reduce _ _ => false
    end
  | _ => false
  end.

Lemma blockedb_spec (t : T_aug T) (actions : list (action N T))
  : blockedb t actions = true <-> blocked t actions.
Proof.
  unfold blockedb. split.
  - destruct ((G_aug G).(CFG.terminal_priority) t) as [[p [ | | ]] | ] eqn: NONASSOC; try discriminate.
    cbv beta iota zeta delta [B.dollar]. rewrite L.existsb_exists.
    intros ([q | A rhs] & SHIFT & OK); cbv beta iota in OK; [ | discriminate].
    rewrite andb_true_iff, L.existsb_exists, L.forallb_forall in OK.
    destruct OK as ((b & TIED & TIE) & TOP).
    rewrite andb_true_iff, negb_true_iff, eqb_neq, eqb_eq in TIE. destruct TIE as [OTHER TIE].
    eapply blocked_intro with (p := p) (q := q) (b := b); try assumption.
    intros b' IN. obtain OK with IN by TOP.
    rewrite orb_true_iff, eqb_eq, outranksb_spec in OK. exact OK.
  - intros [p q b NONASSOC SHIFT TIED OTHER TIE TOP]. rewrite NONASSOC.
    cbv beta iota zeta delta [B.dollar]. rewrite L.existsb_exists.
    exists (Shift q). split; [exact SHIFT | ].
    rewrite andb_true_iff, L.existsb_exists, L.forallb_forall. split.
    + exists b. split; [exact TIED | ].
      rewrite andb_true_iff, negb_true_iff, eqb_neq, eqb_eq. now split.
    + intros b' IN. rewrite orb_true_iff, eqb_eq, outranksb_spec.
      now eapply TOP.
Qed.

Lemma blocked_no_winner (t : T_aug T) (actions : list (action N T)) (a : action N T)
  (BLOCKED : blocked t actions)
  (WINS : wins t actions a)
  : False.
Proof.
  destruct BLOCKED as [p q b NONASSOC SHIFT TIED OTHER TIE TOP], WINS as [MEMBER DOMINANT].
  assert (AGAINST : a ≠ Shift q -> False).
  { intros NE. assert (OUTRANKS : outranks t a (Shift q)).
    { eapply DOMINANT; [exact SHIFT | congruence]. }
    obtain [TIE' | BELOW] with MEMBER by TOP.
    - eapply outranks_tie; [exact TIE' | exact OUTRANKS].
    - eapply outranks_asymmetric; [exact OUTRANKS | exact BELOW].
  }
  destruct a as [q' | A rhs].
  - destruct (Nat.eq_dec q' q) as [-> | NE].
    + obtain OUTRANKS with TIED OTHER by DOMINANT.
      eapply outranks_tie with (a := Shift q) (b := b); [ | exact OUTRANKS].
      now rewrite TIE.
    + eapply AGAINST. congruence.
  - eapply AGAINST. discriminate.
Qed.

Context (M : LALR1.LALR1Automaton G nat).

Definition reduction_candidates (q : nat) : list (action N T * list Sigma) :=
  let HACK go := L.mapMaybe go (M.(LALR1.lr0).(LR0.reduce) q) in
  HACK $ fun '(lhs, omega) =>
  match lhs with
  | inl A => Some (Reduce A omega, M.(LALR1.lookahead) q (lhs, omega))
  | inr _ => None
  end.

Definition candidates (q : nat) : T_aug T -> list (action N T) :=
  let HACK go := go (M.(LALR1.lr0).(LR0.transition) q) (reduction_candidates q) in
  HACK $ fun transition => fun reductions => fun t =>
  let target := transition (inr t) in
  (if Nat.eqb target 0 then [] else [Shift target]) ++ L.mapMaybe (fun '(a, lookahead) => if L.existsb (Prelude.eqb (inr t)) lookahead then Some a else None) reductions.

Lemma candidates_unfold (q : nat) (t : T_aug T)
  : candidates q t = (if Nat.eqb (M.(LALR1.lr0).(LR0.transition) q (inr t)) 0 then [] else [Shift (M.(LALR1.lr0).(LR0.transition) q (inr t))]) ++ L.mapMaybe (fun '(lhs, omega) => match lhs with inl A => if L.existsb (Prelude.eqb (inr t)) (M.(LALR1.lookahead) q (lhs, omega)) then Some (Reduce A omega) else None | inr _ => None end) (M.(LALR1.lr0).(LR0.reduce) q).
Proof.
  unfold candidates, reduction_candidates. cbv beta zeta delta [B.dollar].
  f_equal. induction (M.(LALR1.lr0).(LR0.reduce) q) as [ | [[A | t'] omega] reductions IH]; simpl; [reflexivity | | exact IH].
  destruct (L.existsb _ _); simpl; now rewrite IH.
Qed.

Variant candidate (q : nat) (t : T_aug T) : action N T -> Prop :=
  | candidate_shift
    (TARGET : M.(LALR1.lr0).(LR0.transition) q (inr t) ≠ 0)
    : candidate q t (Shift (M.(LALR1.lr0).(LR0.transition) q (inr t)))
  | candidate_reduce (A : N_aug N) (rhs : list Sigma)
    (REDUCE : L.In (inl A, rhs) (M.(LALR1.lr0).(LR0.reduce) q))
    (LOOKAHEAD : L.In (inr t) (M.(LALR1.lookahead) q (inl A, rhs)))
    : candidate q t (Reduce A rhs).

Definition conflict_free : Prop :=
  forall q, forall t, forall a, forall a', candidate q t a -> candidate q t a' -> a = a'.

Lemma candidates_spec (q : nat) (t : T_aug T) (a : action N T)
  : L.In a (candidates q t) <-> candidate q t a.
Proof.
  rewrite candidates_unfold.
  rewrite L.in_app_iff, L.in_mapMaybe_iff. split.
  - intros [SHIFT | ([[A | t'] rhs] & REDUCE & OBS)].
    + destruct (Nat.eqb_spec (M.(LALR1.lr0).(LR0.transition) q (inr t)) 0) as [ZERO | TARGET]; [contradiction | ].
      destruct SHIFT as [<- | []]. now econs.
    + simpl in OBS. destruct (L.existsb _ _) eqn: LOOKAHEAD; [ | discriminate].
      inv OBS. rewrite L.existsb_exists in LOOKAHEAD. destruct LOOKAHEAD as (X & IN & EQ).
      rewrite eqb_eq in EQ. subst X. now econs.
    + discriminate.
  - intros [TARGET | A rhs REDUCE LOOKAHEAD].
    + left. destruct (Nat.eqb_spec (M.(LALR1.lr0).(LR0.transition) q (inr t)) 0) as [ZERO | _]; [contradiction | ].
      now left.
    + right. exists (inl A, rhs). split; [exact REDUCE | ].
      assert (FOUND : L.existsb (Prelude.eqb (inr t)) (M.(LALR1.lookahead) q (inl A, rhs)) = true).
      { rewrite L.existsb_exists. exists (inr t).
        split; [exact LOOKAHEAD | ]. now rewrite eqb_eq.
      }
      simpl. now rewrite FOUND.
Qed.

Lemma candidates_nonempty (q : nat) (t : T_aug T)
  (NONEMPTY : candidates q t ≠ [])
  : exists a, candidate q t a.
Proof.
  destruct (candidates q t) as [ | a actions] eqn: CANDIDATES; [contradiction | ].
  exists a. rewrite <- candidates_spec, CANDIDATES.
  now left.
Qed.

Variant unresolved (q : nat) (t : T_aug T) : Prop :=
  | unresolved_intro
    (NONEMPTY : candidates q t ≠ [])
    (NO_WINNER : forall a, ~ wins t (candidates q t) a)
    (NOT_BLOCKED : ~ blocked t (candidates q t))
    : unresolved q t.

Definition conflict (q : nat) (t : T_aug T) (actions : list (action N T)) : BuildError N T :=
  if Nat.eqb (M.(LALR1.lr0).(LR0.transition) q (inr t)) 0 then ReduceReduceConflict q t actions else ShiftReduceConflict q t actions.

Definition entry (q : nat) : T_aug T -> BuildError N T + (T_aug T * option (action N T)) :=
  let HACK go := go (candidates q) in
  HACK $ fun choices => fun t =>
  let actions := choices t in
  if L.null actions then
    inr (t, None)
  else
    match resolve t actions with
    | Some a => inr (t, Some a)
    | None => if blockedb t actions then inr (t, None) else inl (conflict q t actions)
    end.

Definition table_bound : nat :=
  S (L.list_max M.(LALR1.lr0).(LR0.states)).

(* Row [q] lists the entries of state [q] for every terminal; the first unresolved conflict stops the construction. *)
Definition action_table : BuildError N T + list (list (T_aug T * option (action N T))) :=
  let HACK go := go (LALR1.terminals G) in
  HACK $ fun ts => traverse (fun q => traverse (entry q) ts) (L.seq 0 table_bound).

Definition goto_table : list (list (N_aug N * nat)) :=
  let HACK go := go (LALR1.nonterminals G) in
  HACK $ fun As =>
  let HACK go := L.map go (L.seq 0 table_bound) in
  HACK $ fun q =>
  let HACK go := go (M.(LALR1.lr0).(LR0.transition) q) in
  HACK $ fun transition => L.map (fun A => (A, transition (inl A))) As.

Lemma entry_inr (q : nat) (t : T_aug T) (cell : T_aug T * option (action N T))
  (ENTRY : entry q t = inr cell)
  : cell = (t, resolve t (candidates q t)) /\ (resolve t (candidates q t) = None -> candidates q t = [] \/ blocked t (candidates q t)).
Proof.
  unfold entry in ENTRY. cbv beta zeta delta [B.dollar] in ENTRY.
  destruct (candidates q t) as [ | a actions] eqn: CANDIDATES.
  - inv ENTRY. split; [reflexivity | now left].
  - destruct (resolve t (a :: actions)) as [b | ] eqn: RESOLVE; cbv beta iota in ENTRY.
    + inv ENTRY. split; [reflexivity | discriminate].
    + destruct (blockedb t (a :: actions)) eqn: BLOCKED; cbv beta iota in ENTRY; [ | discriminate].
      inv ENTRY. split; [reflexivity | ].
      intros _. right. now rewrite <- blockedb_spec.
Qed.

Lemma entry_inl (q : nat) (t : T_aug T) (e : BuildError N T)
  (ENTRY : entry q t = inl e)
  : candidates q t ≠ [] /\ resolve t (candidates q t) = None /\ blockedb t (candidates q t) = false /\ e = conflict q t (candidates q t).
Proof.
  unfold entry in ENTRY. cbv beta zeta delta [B.dollar] in ENTRY.
  destruct (candidates q t) as [ | a actions] eqn: CANDIDATES; [discriminate | ].
  destruct (resolve t (a :: actions)) as [b | ] eqn: RESOLVE; cbv beta iota in ENTRY; [discriminate | ].
  destruct (blockedb t (a :: actions)) eqn: BLOCKED; cbv beta iota in ENTRY; [discriminate | ].
  inv ENTRY. splits; [discriminate | reflexivity | reflexivity | reflexivity].
Qed.

Lemma table_bound_spec (q : nat)
  (STATE : L.In q M.(LALR1.lr0).(LR0.states))
  : q < table_bound.
Proof.
  unfold table_bound. assert (LE : L.list_max M.(LALR1.lr0).(LR0.states) <= L.list_max M.(LALR1.lr0).(LR0.states)) by reflexivity.
  rewrite L.list_max_le, L.Forall_forall in LE. obtain LE_q with STATE by LE. lia.
Qed.

Lemma action_table_rows (rows : list (list (T_aug T * option (action N T))))
  (TABLE : action_table = inr rows)
  : rows = L.map (fun q => L.map (fun t => (t, resolve t (candidates q t))) (LALR1.terminals G)) (L.seq 0 table_bound).
Proof.
  unfold action_table in TABLE. cbv beta zeta delta [B.dollar] in TABLE.
  assert (ENTRIES : forall q, forall t, L.In q (L.seq 0 table_bound) -> L.In t (LALR1.terminals G) -> entry q t = inr (t, resolve t (candidates q t))).
  { intros q t H_q H_t. obtain (row & ROW) with TABLE H_q by traverse_inr_inv.
    obtain (cell & CELL) with ROW H_t by traverse_inr_inv.
    obtain [EQ _] with CELL by entry_inr. now rewrite <- EQ.
  }
  assert (TRAVERSE : traverse (fun q => traverse (entry q) (LALR1.terminals G)) (L.seq 0 table_bound) = inr (L.map (fun q => L.map (fun t => (t, resolve t (candidates q t))) (LALR1.terminals G)) (L.seq 0 table_bound))).
  { eapply traverse_inr. intros q H_q.
    eapply traverse_inr. intros t H_t.
    eapply ENTRIES; [exact H_q | exact H_t].
  }
  congruence.
Qed.

Theorem action_table_lookup (rows : list (list (T_aug T * option (action N T)))) (q : nat) (t : T_aug T)
  (TABLE : action_table = inr rows)
  (INSIDE : candidates q t ≠ [] -> q < table_bound /\ L.In t (terminal_symbols (G_aug G)))
  : lookup_action rows q t = resolve t (candidates q t).
Proof.
  obtain -> with TABLE by action_table_rows.
  unfold lookup_action. rewrite L.nth_error_map, L.nth_error_seq.
  destruct (Nat.ltb_spec q table_bound) as [BOUND | OUTSIDE]; cbn [option_map maybe B.maybe Nat.add].
  - destruct (L.in_dec (T_aug_hasEqDec T_hasEqDec) t (LALR1.terminals G)) as [TERMINAL | ABSENT].
    + now rewrite find_key_map by exact TERMINAL.
    + rewrite find_key_map_absent by exact ABSENT. simpl.
      destruct (candidates q t) as [ | a actions] eqn: CANDIDATES; [reflexivity | ].
      assert (NONEMPTY : a :: actions ≠ []) by discriminate.
      obtain [_ TERMINAL] with NONEMPTY by INSIDE.
      contradiction ABSENT. unfold LALR1.terminals. now rewrite L.nodup_In.
  - destruct (candidates q t) as [ | a actions] eqn: CANDIDATES; [reflexivity | ].
    assert (NONEMPTY : a :: actions ≠ []) by discriminate.
    obtain [BOUND _] with NONEMPTY by INSIDE.
    lia.
Qed.

Theorem action_table_settled (rows : list (list (T_aug T * option (action N T)))) (q : nat) (t : T_aug T)
  (TABLE : action_table = inr rows)
  (INSIDE : candidates q t ≠ [] -> q < table_bound /\ L.In t (terminal_symbols (G_aug G)))
  (NONE : resolve t (candidates q t) = None)
  : candidates q t = [] \/ blocked t (candidates q t).
Proof.
  destruct (candidates q t) as [ | a actions] eqn: CANDIDATES; [now left | right].
  assert (NONEMPTY : a :: actions ≠ []) by discriminate.
  obtain [BOUND TERMINAL] with NONEMPTY by INSIDE.
  unfold action_table in TABLE. cbv beta zeta delta [B.dollar] in TABLE.
  assert (H_q : L.In q (L.seq 0 table_bound)).
  { rewrite L.in_seq. lia. }
  assert (H_t : L.In t (LALR1.terminals G)).
  { unfold LALR1.terminals. now rewrite L.nodup_In. }
  obtain (row & ROW) with TABLE H_q by traverse_inr_inv.
  obtain (cell & CELL) with ROW H_t by traverse_inr_inv.
  obtain [_ SETTLED] with CELL by entry_inr. rewrite CANDIDATES in SETTLED.
  obtain [EMPTY | BLOCKED] with NONE by SETTLED; [discriminate | exact BLOCKED].
Qed.

Theorem action_table_inl (e : BuildError N T)
  (TABLE : action_table = inl e)
  : exists q, exists t, q < table_bound /\ L.In t (terminal_symbols (G_aug G)) /\ unresolved q t /\ e = conflict q t (candidates q t).
Proof.
  unfold action_table in TABLE. cbv beta zeta delta [B.dollar] in TABLE.
  obtain (q & H_q & ROW) with TABLE by traverse_inl.
  obtain (t & H_t & CELL) with ROW by traverse_inl.
  obtain (NONEMPTY & RESOLVE & BLOCKED & ->) with CELL by entry_inl.
  exists q, t. splits.
  - rewrite L.in_seq in H_q. lia.
  - unfold LALR1.terminals in H_t. now rewrite L.nodup_In in H_t.
  - econs; [exact NONEMPTY | | ].
    + intros a WINS. rewrite <- resolve_spec in WINS. congruence.
    + intros BLOCKED'. rewrite <- blockedb_spec in BLOCKED'. congruence.
  - reflexivity.
Qed.

Theorem action_table_complete
  (SETTLED : forall q, forall t, q < table_bound -> L.In t (terminal_symbols (G_aug G)) -> candidates q t ≠ [] -> (exists a, wins t (candidates q t) a) \/ blocked t (candidates q t))
  : exists rows, action_table = inr rows.
Proof.
  destruct action_table as [e | rows] eqn: TABLE; [ | now exists rows].
  obtain (q & t & BOUND & TERMINAL & [NONEMPTY NO_WINNER NOT_BLOCKED] & _) with TABLE by action_table_inl.
  obtain [(a & WINS) | BLOCKED] with BOUND TERMINAL NONEMPTY by SETTLED.
  - exfalso. eapply NO_WINNER. exact WINS.
  - contradiction.
Qed.

Theorem goto_table_lookup (q : nat) (A : N_aug N)
  (INSIDE : M.(LALR1.lr0).(LR0.transition) q (inl A) ≠ 0 -> q < table_bound /\ L.In A (nonterminal_symbols (G_aug G)))
  : lookup_goto goto_table q A = M.(LALR1.lr0).(LR0.transition) q (inl A).
Proof.
  unfold goto_table, lookup_goto. cbv beta zeta delta [B.dollar].
  rewrite L.nth_error_map, L.nth_error_seq.
  destruct (Nat.ltb_spec q table_bound) as [BOUND | OUTSIDE]; cbn [option_map maybe B.maybe Nat.add].
  - destruct (L.in_dec (N_aug_hasEqDec N_hasEqDec) A (LALR1.nonterminals G)) as [DECLARED | ABSENT].
    + now rewrite find_key_map by exact DECLARED.
    + rewrite find_key_map_absent by exact ABSENT. simpl.
      destruct (Nat.eq_dec (M.(LALR1.lr0).(LR0.transition) q (inl A)) 0) as [ZERO | TARGET]; [now rewrite ZERO | ].
      obtain [_ DECLARED] with TARGET by INSIDE.
      contradiction ABSENT. unfold LALR1.nonterminals. now rewrite L.nodup_In.
  - destruct (Nat.eq_dec (M.(LALR1.lr0).(LR0.transition) q (inl A)) 0) as [ZERO | TARGET]; [now rewrite ZERO | ].
    obtain [BOUND _] with TARGET by INSIDE.
    lia.
Qed.

End ACTION_TABLE.

Section CANDIDATE_BOUNDS.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation M := (LALR1.construct G).
#[local] Opaque LR0.item_discovery.

Lemma candidate_inside (q : nat) (t : T_aug T) (a : action N T)
  (CANDIDATE : candidate G M q t a)
  : L.In q M.(LALR1.lr0).(LR0.states) /\ L.In t (terminal_symbols (G_aug G)).
Proof.
  destruct CANDIDATE as [TARGET | A rhs REDUCE LOOKAHEAD].
  - split.
    + eapply LR0.construct_transition_source. exact TARGET.
    + obtain SYMBOL with TARGET by LR0.construct_transition_symbol.
      rewrite in_vocabulary_iff with (G := G_aug G) in SYMBOL. exact SYMBOL.
  - split.
    + eapply LR0.construct_reduce_source. exact REDUCE.
    + change (L.In (inr t) (LALR1.construct_lookahead G (LR0.construct G) q (inl A, rhs))) in LOOKAHEAD.
      obtain (t' & EQ & TERMINAL) with LOOKAHEAD by LALR1.construct_lookahead_valid.
      inv EQ. exact TERMINAL.
Qed.

End CANDIDATE_BOUNDS.

Section GENERIC_CONSTRUCTION.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Definition check_grammar : option (BuildError N T) :=
  if check_CFG G then fmap UnproductiveNonterminal (find_unproductive G) else Some NotCFG.

Definition build_tables (M : LALR1.LALR1Automaton G nat) : BuildError N T + Parser N T :=
  fmap (fun rows => mk M.(LALR1.lr0).(LR0.start_state) rows (goto_table G M)) (action_table G M).

(** Delay generation until the grammar has passed both checks. *)
Definition build_using (generate : unit -> LALR1.LALR1Automaton G nat) : BuildError N T + Parser N T :=
  match check_grammar with
  | Some error => inl error
  | None => build_tables (generate tt)
  end.

Context (M : LALR1.LALR1Automaton G nat).

Definition build_with : BuildError N T + Parser N T :=
  build_using (fun _ => M).

Lemma build_with_inr (P : Parser N T)
  (BUILD : build_with = inr P)
  : isCFG G /\ isAllProductive G /\ exists rows, P = mk M.(LALR1.lr0).(LR0.start_state) rows (goto_table G M) /\ action_table G M = inr rows.
Proof.
  unfold build_with, build_using, check_grammar, build_tables in BUILD. destruct (check_CFG G) eqn: CHECK; [ | discriminate].
  rewrite check_CFG_spec in CHECK.
  destruct (find_unproductive G) as [A | ] eqn: UNPRODUCTIVE; [discriminate | ].
  rewrite find_unproductive_None in UNPRODUCTIVE by exact CHECK.
  destruct (action_table G M) as [e | rows] eqn: TABLE; [discriminate | ].
  inv BUILD. splits; [exact CHECK | exact UNPRODUCTIVE | ].
  now exists rows.
Qed.

Theorem build_with_lookup (P : Parser N T) (q : nat) (t : T_aug T)
  (BUILD : build_with = inr P)
  (INSIDE : isCFG G -> isAllProductive G -> candidates G M q t ≠ [] -> q < table_bound G M /\ L.In t (terminal_symbols (G_aug G)))
  : action_at P q t = resolve G t (candidates G M q t).
Proof.
  obtain (GOOD & PRODUCTIVE & rows & -> & TABLE) with BUILD by build_with_inr.
  change (lookup_action rows q t = resolve G t (candidates G M q t)).
  eapply action_table_lookup; [exact TABLE | now apply INSIDE].
Qed.

Theorem build_with_goto (P : Parser N T) (q : nat) (A : N_aug N)
  (BUILD : build_with = inr P)
  (INSIDE : isCFG G -> isAllProductive G -> M.(LALR1.lr0).(LR0.transition) q (inl A) ≠ 0 -> q < table_bound G M /\ L.In A (nonterminal_symbols (G_aug G)))
  : goto_at P q A = M.(LALR1.lr0).(LR0.transition) q (inl A).
Proof.
  obtain (GOOD & PRODUCTIVE & rows & -> & TABLE) with BUILD by build_with_inr.
  change (lookup_goto (goto_table G M) q A = M.(LALR1.lr0).(LR0.transition) q (inl A)).
  eapply goto_table_lookup. now apply INSIDE.
Qed.

Theorem build_with_resolved
  (GRAMMAR : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SETTLED : forall q, forall t, candidates G M q t ≠ [] -> (exists a, wins G t (candidates G M q t) a) \/ blocked G t (candidates G M q t))
  : exists P, build_with = inr P.
Proof.
  assert (CHECK : check_CFG G = true) by now rewrite check_CFG_spec.
  assert (FIND : find_unproductive G = None) by now rewrite find_unproductive_None.
  assert (COMPLETE : exists rows, action_table G M = inr rows).
  { eapply action_table_complete. intros q t _ _ NONEMPTY.
    now eapply SETTLED.
  }
  destruct COMPLETE as (rows & TABLE).
  unfold build_with, build_using, check_grammar, build_tables. rewrite CHECK, FIND.
  rewrite TABLE. now exists (mk M.(LALR1.lr0).(LR0.start_state) rows (goto_table G M)).
Qed.

Theorem build_with_conflict_free
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (UNIQUE : conflict_free G M)
  : exists P, build_with = inr P.
Proof.
  eapply build_with_resolved; [exact GOOD | exact PRODUCTIVE | ].
  intros q t NONEMPTY. obtain (a & CANDIDATE) with NONEMPTY by candidates_nonempty.
  left. exists a. econs.
  - rewrite candidates_spec. exact CANDIDATE.
  - intros a' MEMBER DIFFERENT. rewrite candidates_spec in MEMBER.
    obtain EQ with MEMBER CANDIDATE by UNIQUE. contradiction.
Qed.

End GENERIC_CONSTRUCTION.

Section CONSTRUCTION.

#[local] Opaque LR0.item_discovery.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

#[local] Abbreviation M := (LALR1.construct G).

Definition build : BuildError N T + Parser N T :=
  build_using G (fun _ => M).

Theorem build_conflict_grammar (q : nat) (t : T_aug T) (actions : list (action N T))
  (REPORT : build = inl (ShiftReduceConflict q t actions) \/ build = inl (ReduceReduceConflict q t actions))
  : isCFG G /\ isAllProductive G.
Proof.
  unfold build, build_using, check_grammar in REPORT.
  destruct (check_CFG G) eqn: CHECK; [ | now destruct REPORT].
  rewrite check_CFG_spec in CHECK.
  destruct (find_unproductive G) as [A | ] eqn: PRODUCTIVE; [now destruct REPORT | ].
  now rewrite find_unproductive_None in PRODUCTIVE by exact CHECK.
Qed.

Corollary candidates_inside (q : nat) (t : T_aug T)
  (NONEMPTY : candidates G M q t ≠ [])
  : q < table_bound G M /\ L.In t (terminal_symbols (G_aug G)).
Proof.
  obtain (a & CANDIDATE) with NONEMPTY by candidates_nonempty.
  obtain [STATE TERMINAL] with CANDIDATE by candidate_inside.
  split; [now eapply table_bound_spec | exact TERMINAL].
Qed.

Lemma goto_inside (q : nat) (A : N_aug N)
  (TARGET : M.(LALR1.lr0).(LR0.transition) q (inl A) ≠ 0)
  : q < table_bound G M /\ L.In A (nonterminal_symbols (G_aug G)).
Proof.
  split.
  - eapply table_bound_spec. eapply LR0.construct_transition_source. exact TARGET.
  - obtain SYMBOL with TARGET by LR0.construct_transition_symbol.
    rewrite in_vocabulary_iff with (G := G_aug G) in SYMBOL. exact SYMBOL.
Qed.

Corollary build_inr (P : Parser N T)
  (BUILD : build = inr P)
  : isCFG G /\ isAllProductive G /\ exists rows, P = mk M.(LALR1.lr0).(LR0.start_state) rows (goto_table G M) /\ action_table G M = inr rows.
Proof.
  exact (build_with_inr G M P BUILD).
Qed.

Corollary build_start (P : Parser N T)
  (BUILD : build = inr P)
  : P.(start_state) = M.(LALR1.lr0).(LR0.start_state).
Proof.
  obtain (_ & _ & rows & -> & _) with BUILD by build_inr.
  reflexivity.
Qed.

Theorem build_lookup (P : Parser N T) (q : nat) (t : T_aug T)
  (BUILD : build = inr P)
  : action_at P q t = resolve G t (candidates G M q t).
Proof.
  eapply build_with_lookup with (M := M); [exact BUILD | ].
  intros _ _. apply candidates_inside.
Qed.

Corollary build_action (P : Parser N T) (q : nat) (t : T_aug T) (a : action N T)
  (BUILD : build = inr P)
  : action_at P q t = Some a <-> wins G t (candidates G M q t) a.
Proof.
  rewrite build_lookup by exact BUILD.
  now rewrite <- resolve_spec.
Qed.

Theorem build_no_action (P : Parser N T) (q : nat) (t : T_aug T)
  (BUILD : build = inr P)
  : action_at P q t = None <-> (candidates G M q t = [] \/ blocked G t (candidates G M q t)).
Proof.
  rewrite build_lookup by exact BUILD. split.
  - intros NONE. obtain (_ & _ & rows & -> & TABLE) with BUILD by build_inr.
    eapply action_table_settled; [exact TABLE | | exact NONE].
    intros NONEMPTY. now eapply candidates_inside.
  - intros [EMPTY | BLOCKED].
    + now rewrite EMPTY.
    + destruct (resolve G t (candidates G M q t)) as [a | ] eqn: RESOLVE; [ | reflexivity].
      rewrite resolve_spec in RESOLVE. exfalso.
      eapply blocked_no_winner; [exact BLOCKED | exact RESOLVE].
Qed.

Theorem build_goto (P : Parser N T) (q : nat) (A : N_aug N)
  (BUILD : build = inr P)
  : goto_at P q A = M.(LALR1.lr0).(LR0.transition) q (inl A).
Proof.
  eapply build_with_goto; [exact BUILD | ].
  intros _ _. apply goto_inside.
Qed.

Theorem build_shift (P : Parser N T) (q : nat) (t : T_aug T) (q' : nat)
  (BUILD : build = inr P)
  (ACTION : action_at P q t = Some (Shift q'))
  : q' = M.(LALR1.lr0).(LR0.transition) q (inr t) /\ L.In q M.(LALR1.lr0).(LR0.states) /\ L.In q' M.(LALR1.lr0).(LR0.states).
Proof.
  obtain (GRAMMAR & _) with BUILD by build_inr.
  rewrite build_action in ACTION by exact BUILD. destruct ACTION as [MEMBER _].
  rewrite candidates_spec in MEMBER. inv MEMBER.
  obtain [_ _ _ _ CLOSED _ _] with GRAMMAR by LR0.construct_isGood.
  assert (STATE : L.In q M.(LALR1.lr0).(LR0.states)).
  { eapply LR0.construct_transition_source. exact TARGET. }
  splits; [reflexivity | exact STATE | ].
  pose proof (CLOSED q (inr t) STATE) as [NEXT | FAILURE]; [exact NEXT | ].
  exfalso. eapply TARGET. exact FAILURE.
Qed.

Theorem build_reduce (P : Parser N T) (q : nat) (t : T_aug T) (A : N_aug N) (rhs : list (N_aug N + T_aug T))
  (BUILD : build = inr P)
  (ACTION : action_at P q t = Some (Reduce A rhs))
  : LALR1.can_reduce G M q t A rhs.
Proof.
  rewrite build_action in ACTION by exact BUILD. destruct ACTION as [MEMBER _].
  rewrite candidates_spec in MEMBER. inv MEMBER.
  econs; [ | exact LOOKAHEAD].
  econs; [ | exact REDUCE].
  eapply LR0.construct_reduce_source. exact REDUCE.
Qed.

Theorem build_reduce_sound (P : Parser N T) (q : nat) (t : T_aug T) (A : N_aug N) (rhs : list (N_aug N + T_aug T))
  (BUILD : build = inr P)
  (ACTION : action_at P q t = Some (Reduce A rhs))
  : exists alpha, exists z, L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z) /\ LR0.reaches (LR0.construct G) q (alpha ++ rhs) (LR0.construct G).(LR0.start_state) /\ rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z).
Proof.
  obtain (GRAMMAR & PRODUCTIVE & _) with BUILD by build_inr.
  obtain REDUCE with BUILD ACTION by build_reduce.
  eapply LALR1.construct_can_reduce_sound; [exact GRAMMAR | exact PRODUCTIVE | exact REDUCE].
Qed.

Theorem build_NotCFG
  : build = inl NotCFG <-> ~ isCFG G.
Proof.
  unfold build, build_using, check_grammar, build_tables. destruct (check_CFG G) eqn: CHECK; split.
  - intros BUILD. exfalso.
    destruct (find_unproductive G) as [A | ]; [discriminate | ].
    destruct (action_table G M) as [e | rows] eqn: TABLE; [ | discriminate].
    inv BUILD. obtain (q & t & _ & _ & _ & EQ) with TABLE by action_table_inl.
    unfold conflict in EQ. destruct (Nat.eqb _ 0); discriminate.
  - intros INVALID. contradiction INVALID.
    rewrite <- check_CFG_spec. exact CHECK.
  - intros _ VALID. assert (VALID' : check_CFG G = true) by now rewrite check_CFG_spec.
    congruence.
  - intros _. reflexivity.
Qed.

Theorem build_UnproductiveNonterminal (A : N_aug N)
  (BUILD : build = inl (UnproductiveNonterminal A))
  : isCFG G /\ L.In A (nonterminal_symbols (G_aug G)) /\ ~ isProductive G [inl A].
Proof.
  unfold build, build_using, check_grammar, build_tables in BUILD. destruct (check_CFG G) eqn: CHECK; [ | discriminate].
  rewrite check_CFG_spec in CHECK.
  destruct (find_unproductive G) as [B | ] eqn: UNPRODUCTIVE.
  - inv BUILD. split; [exact CHECK | ].
    now eapply find_unproductive_Some.
  - exfalso.
    destruct (action_table G M) as [e | rows] eqn: TABLE; [ | discriminate].
    inv BUILD. obtain (q & t & _ & _ & _ & EQ) with TABLE by action_table_inl.
    unfold conflict in EQ. destruct (Nat.eqb _ 0); discriminate.
Qed.

Theorem build_unproductive
  (GRAMMAR : isCFG G)
  (UNPRODUCTIVE : ~ isAllProductive G)
  : exists A, build = inl (UnproductiveNonterminal A).
Proof.
  assert (CHECK : check_CFG G = true) by now rewrite check_CFG_spec.
  unfold build, build_using, check_grammar. rewrite CHECK.
  destruct (find_unproductive G) as [A | ] eqn: FIND; [now exists A | ].
  rewrite find_unproductive_None in FIND by exact GRAMMAR.
  contradiction.
Qed.

Theorem build_conflict (e : BuildError N T)
  (BUILD : build = inl e)
  (GRAMMAR : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : exists q, exists t, L.In q M.(LALR1.lr0).(LR0.states) /\ L.In t (terminal_symbols (G_aug G)) /\ unresolved G M q t /\ e = conflict G M q t (candidates G M q t).
Proof.
  assert (CHECK : check_CFG G = true) by now rewrite check_CFG_spec.
  assert (FIND : find_unproductive G = None) by now rewrite find_unproductive_None.
  unfold build, build_using, check_grammar, build_tables in BUILD. rewrite CHECK, FIND in BUILD.
  destruct (action_table G M) as [e' | rows] eqn: TABLE; [ | discriminate].
  inv BUILD. obtain (q & t & _ & TERMINAL & UNRESOLVED & ->) with TABLE by action_table_inl.
  pose proof UNRESOLVED as [NONEMPTY _ _].
  obtain (a & CANDIDATE) with NONEMPTY by candidates_nonempty.
  obtain [STATE _] with CANDIDATE by candidate_inside.
  now exists q, t.
Qed.

Corollary build_resolved
  (GRAMMAR : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SETTLED : forall q, forall t, candidates G M q t ≠ [] -> (exists a, wins G t (candidates G M q t) a) \/ blocked G t (candidates G M q t))
  : exists P, build = inr P.
Proof.
  exact (build_with_resolved G M GRAMMAR PRODUCTIVE SETTLED).
Qed.

Lemma build_candidate_unique (P : Parser N T) (q : nat) (t : T_aug T) (a : action N T)
  (BUILD : build = inr P)
  (CANDIDATE : candidate G M q t a)
  (UNIQUE : forall a', candidate G M q t a' -> a' = a)
  : action_at P q t = Some a.
Proof.
  rewrite build_action by exact BUILD. econs.
  - rewrite candidates_spec. exact CANDIDATE.
  - intros a' MEMBER DIFFERENT. rewrite candidates_spec in MEMBER.
    obtain SAME with MEMBER by UNIQUE. contradiction.
Qed.

Lemma build_reduce_complete (P : Parser N T) (q : nat) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T)) (alpha : list (N_aug N + T_aug T)) (z : list (T_aug T))
  (BUILD : build = inr P)
  (PRODUCTION : L.In (A, omega) (production_rules (G_aug G)))
  (SOURCE : A ≠ start_symbol')
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (TERMINALS : L.Forall (fun t' => L.In t' (terminal_symbols (G_aug G))) (t :: z))
  (PATH : LR0.reaches (LR0.construct G) q (alpha ++ omega) (LR0.construct G).(LR0.start_state))
  (DERIVES : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z))
  (DOMINANT : forall a, candidate G M q t a -> a ≠ Reduce A omega -> outranks G t (Reduce A omega) a)
  : action_at P q t = Some (Reduce A omega).
Proof.
  obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
  assert (REDUCE : LALR1.can_reduce G M q t A omega).
  { rewrite LALR1.construct_can_reduce_grammar_iff by assumption.
    exists alpha, z. now splits.
  }
  destruct REDUCE as [[STATE RULE] LOOKAHEAD].
  rewrite build_action by exact BUILD. econs.
  - rewrite candidates_spec. now econs.
  - intros a MEMBER DIFFERENT. rewrite candidates_spec in MEMBER.
    eapply DOMINANT; [exact MEMBER | exact DIFFERENT].
Qed.

End CONSTRUCTION.

Section TERMINATION.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

(* [n] counts frames still to pop in a production, not evaluation fuel. *)
Definition pop_goto (n : nat) (A : N_aug N) (stack : list nat) : option (list nat) :=
  match L.skipn n stack with
  | [] => None
  | q :: rest => Some (goto_at P q A :: q :: rest)
  end.

Definition reduction_next (t : T_aug T) (stack : list nat) : option (list nat) :=
  match stack with
  | [] => None
  | q :: rest =>
    match action_at P q t with
    | Some (Reduce A rhs) => pop_goto (length rhs) A stack
    | _ => None
    end
  end.

Variant reduction_step (t : T_aug T) (stack : list nat) (stack' : list nat) : Prop :=
  | reduction_step_intro
    (NEXT : reduction_next t stack = Some stack').

Variant head_result : Type :=
  | HeadStop
  | HeadPop (n : nat) (A : N_aug N).

Definition head_result_eq_dec : hasEqDec head_result.
Proof.
  pose proof nat_hasEqDec as COUNT.
  pose proof (N_aug_hasEqDec N_hasEqDec) as NONTERMINAL.
  red in COUNT, NONTERMINAL |- *. decide equality.
Defined.

Section LOOKAHEAD_TERMINATION.

Variable t : T_aug T.

(** A head summary stops at a shift/error or the first removal of its frame.
    A chain summary also removes the frame immediately below that head.
    The latter keeps its base state while unit reductions replace its child.
    These finite derivations can share subproofs; they contain no parse trees,
    input positions, runtime stacks, numerical ranks, or step budgets. *)
Inductive head_summary : nat -> head_result -> Prop :=
  | head_summary_stop (q : nat)
    (STOP : forall A, forall rhs, action_at P q t ≠ Some (Reduce A rhs))
    : head_summary q HeadStop
  | head_summary_pop (q : nat) (A : N_aug N) (X : N_aug N + T_aug T) (rhs : list (N_aug N + T_aug T))
    (ACTION : action_at P q t = Some (Reduce A (X :: rhs)))
    : head_summary q (HeadPop (length rhs) A)
  | head_summary_push (q : nat) (A : N_aug N) (result : head_result)
    (ACTION : action_at P q t = Some (Reduce A []))
    (CHAIN : chain_summary q (goto_at P q A) result)
    : head_summary q result
with chain_summary : nat -> nat -> head_result -> Prop :=
  | chain_summary_stop (q : nat) (q' : nat)
    (HEAD : head_summary q' HeadStop)
    : chain_summary q q' HeadStop
  | chain_summary_pop (q : nat) (q' : nat) (n : nat) (A : N_aug N)
    (HEAD : head_summary q' (HeadPop (S n) A))
    : chain_summary q q' (HeadPop n A)
  | chain_summary_next (q : nat) (q' : nat) (A : N_aug N) (result : head_result)
    (HEAD : head_summary q' (HeadPop 0 A))
    (CHAIN : chain_summary q (goto_at P q A) result)
    : chain_summary q q' result.

Scheme head_summary_ind' := Induction for head_summary Sort Prop
with chain_summary_ind' := Induction for chain_summary Sort Prop.

Combined Scheme summary_ind from head_summary_ind', chain_summary_ind'.

Lemma summary_deterministic
  : (forall q, forall result, head_summary q result -> forall result', head_summary q result' -> result = result') /\ (forall q, forall q', forall result, chain_summary q q' result -> forall result', chain_summary q q' result' -> result = result').
Proof.
  apply summary_ind.
  - intros q STOP result' OTHER. inv OTHER.
    + reflexivity.
    + exfalso. eapply STOP. exact ACTION.
    + exfalso. eapply STOP. exact ACTION.
  - intros q A X rhs ACTION result' OTHER. inv OTHER.
    + exfalso. eapply STOP. exact ACTION.
    + rewrite ACTION in ACTION0. now inv ACTION0.
    + rewrite ACTION in ACTION0. discriminate.
  - intros q A result ACTION CHAIN IH result' OTHER. inv OTHER.
    + exfalso. eapply STOP. exact ACTION.
    + rewrite ACTION in ACTION0. discriminate.
    + rewrite ACTION in ACTION0. inv ACTION0. now eapply IH.
  - intros q q' HEAD IH result' OTHER. inv OTHER.
    + reflexivity.
    + obtain EQ with HEAD0 by IH. discriminate.
    + obtain EQ with HEAD0 by IH. discriminate.
  - intros q q' n A HEAD IH result' OTHER. inv OTHER.
    + obtain EQ with HEAD0 by IH. discriminate.
    + obtain EQ with HEAD0 by IH. now inv EQ.
    + obtain EQ with HEAD0 by IH. discriminate.
  - intros q q' A result HEAD IH_HEAD CHAIN IH_CHAIN result' OTHER. inv OTHER.
    + obtain EQ with HEAD0 by IH_HEAD. discriminate.
    + obtain EQ with HEAD0 by IH_HEAD. discriminate.
    + obtain EQ with HEAD0 by IH_HEAD. inv EQ. now eapply IH_CHAIN.
Qed.

Definition summary_continuation (result : head_result) (stack : list nat) : Prop :=
  match result with
  | HeadStop => True
  | HeadPop n A => forall stack', pop_goto n A stack = Some stack' -> SN.sn (reduction_step t) stack'
  end.

Lemma summary_sn
  : (forall q, forall result, head_summary q result -> forall stack, summary_continuation result stack -> SN.sn (reduction_step t) (q :: stack)) /\ (forall q, forall q', forall result, chain_summary q q' result -> forall stack, summary_continuation result stack -> SN.sn (reduction_step t) (q' :: q :: stack)).
Proof.
  apply summary_ind.
  - intros q STOP stack CONT. econs. intros stack' [NEXT].
    simpl in NEXT. destruct (action_at P q t) as [[q' | A rhs] | ] eqn: ACTION; try discriminate.
    exfalso. eapply STOP. reflexivity.
  - intros q A X rhs ACTION stack CONT. econs. intros stack' [NEXT].
    simpl in NEXT. rewrite ACTION in NEXT. simpl in NEXT.
    eapply CONT. exact NEXT.
  - intros q A result ACTION CHAIN IH stack CONT. econs. intros stack' [NEXT].
    simpl in NEXT. rewrite ACTION in NEXT. simpl in NEXT.
    inv NEXT. eapply IH. exact CONT.
  - intros q q' HEAD IH stack CONT. eapply IH. exact I.
  - intros q q' n A HEAD IH stack CONT. eapply IH.
    exact CONT.
  - intros q q' A result HEAD IH_HEAD CHAIN IH_CHAIN stack CONT. eapply IH_HEAD.
    intros stack' NEXT. simpl in NEXT. inv NEXT.
    eapply IH_CHAIN. exact CONT.
Defined.

Corollary head_summary_sn (q : nat) (result : head_result) (stack : list nat)
  (SUMMARY : head_summary q result)
  (CONT : summary_continuation result stack)
  : SN.sn (reduction_step t) (q :: stack).
Proof.
  pose proof summary_sn as [HEAD CHAIN].
  eapply HEAD; [exact SUMMARY | exact CONT].
Defined.

Corollary chain_summary_sn (q : nat) (q' : nat) (result : head_result) (stack : list nat)
  (SUMMARY : chain_summary q q' result)
  (CONT : summary_continuation result stack)
  : SN.sn (reduction_step t) (q' :: q :: stack).
Proof.
  pose proof summary_sn as [HEAD CHAIN].
  eapply CHAIN; [exact SUMMARY | exact CONT].
Defined.

(** Only GOTO children need a chain certificate. Arbitrary heads are obtained
    directly from their ACTION entry; there is no all-pairs state condition. *)
Definition lookahead_terminates : Prop :=
  forall q, forall A, exists result, chain_summary q (goto_at P q A) result.

Lemma terminating_head (q : nat)
  (TERMINATES : lookahead_terminates)
  : exists result, head_summary q result.
Proof.
  destruct (action_at P q t) as [[q' | A [ | X rhs]] | ] eqn: ACTION.
  - exists HeadStop. econs. intros A rhs EQ. congruence.
  - pose proof (TERMINATES q A) as (result & CHAIN).
    exists result. eapply head_summary_push; [exact ACTION | exact CHAIN].
  - exists (HeadPop (length rhs) A). eapply head_summary_pop. exact ACTION.
  - exists HeadStop. econs. intros A rhs EQ. congruence.
Defined.

Lemma terminating_chain (q : nat) (q' : nat)
  (TERMINATES : lookahead_terminates)
  : exists result, chain_summary q q' result.
Proof.
  pose proof (terminating_head q' TERMINATES) as (result & HEAD).
  destruct result as [ | [ | n] A].
  - exists HeadStop. now eapply chain_summary_stop.
  - pose proof (TERMINATES q A) as (result & CHAIN).
    exists result. eapply chain_summary_next; [exact HEAD | exact CHAIN].
  - exists (HeadPop n A). now eapply chain_summary_pop.
Defined.

Lemma terminating_stack (stack : list nat)
  (TERMINATES : lookahead_terminates)
  : SN.sn (reduction_step t) stack.
Proof.
  assert (GO : forall rest, SN.sn strict_suffix rest -> forall q, SN.sn (reduction_step t) (q :: rest)).
  { fix IH 2. intros rest [NEXT] q. destruct rest as [ | q' rest].
    - pose proof (terminating_head q TERMINATES) as (result & SUMMARY).
      eapply head_summary_sn; [exact SUMMARY | ].
      destruct result as [ | n A]; [exact I | ].
      intros stack' POP. unfold pop_goto in POP. rewrite L.skipn_nil in POP. discriminate.
    - pose proof (terminating_chain q' q TERMINATES) as (result & SUMMARY).
      eapply chain_summary_sn; [exact SUMMARY | ].
      destruct result as [ | n A]; [exact I | ].
      intros stack' POP. unfold pop_goto in POP.
      destruct (L.skipn n rest) as [ | q'' suffix] eqn: SUFFIX; [discriminate | ].
      inv POP. eapply IH. eapply NEXT.
      eapply strict_suffix_intro with (prefix := q' :: L.firstn n rest); [discriminate | ].
      simpl. rewrite <- SUFFIX. now rewrite L.firstn_skipn.
  }
  destruct stack as [ | q rest].
  - econs. intros stack' [NEXT]. discriminate.
  - eapply GO. eapply SN.strict_suffix_hasSN.
Defined.

(** A certificate lists only the needed heads and GOTO chains, with dependencies
    first. The maps share previously checked summaries. A missing dependency
    rejects this certificate; it is not itself a proof of nontermination.
    Certificate generation is separate from this checker and the future runner. *)
Variant summary_request : Type :=
  | CheckHead (q : nat)
  | CheckChain (q : nat) (q' : nat).

#[projections(primitive)]
Record summary_cache : Type :=
  mk_summary_cache
  { cached_heads : fpmap BinNums.N head_result
  ; cached_chains : fpmap (BinNums.N * BinNums.N) head_result
  } as cache.

Definition empty_summary_cache : summary_cache :=
  mk_summary_cache FPM.empty FPM.empty.

(* State numbers stay natural at the interface; balanced-tree keys are binary. *)
Definition lookup_head (cache : summary_cache) (q : nat) : option head_result :=
  FPM.lookup (N.of_nat q) cache.(cached_heads).

Definition lookup_chain (cache : summary_cache) (q : nat) (q' : nat) : option head_result :=
  FPM.lookup (N.of_nat q, N.of_nat q') cache.(cached_chains).

Definition insert_head (cache : summary_cache) (q : nat) (result : head_result) : summary_cache :=
  mk_summary_cache (FPM.insert (N.of_nat q) result cache.(cached_heads)) cache.(cached_chains).

Definition insert_chain (cache : summary_cache) (q : nat) (q' : nat) (result : head_result) : summary_cache :=
  mk_summary_cache cache.(cached_heads) (FPM.insert (N.of_nat q, N.of_nat q') result cache.(cached_chains)).

Corollary lookup_head_empty (q : nat)
  : lookup_head empty_summary_cache q = None.
Proof.
  eapply FPM.lookup_empty.
Qed.

Corollary lookup_chain_empty (q : nat) (q' : nat)
  : lookup_chain empty_summary_cache q q' = None.
Proof.
  eapply FPM.lookup_empty.
Qed.

Corollary lookup_head_insert_eq (cache : summary_cache) (q : nat) (result : head_result)
  : lookup_head (insert_head cache q result) q = Some result.
Proof.
  eapply FPM.lookup_insert_eq.
Qed.

Lemma lookup_head_insert_ne (cache : summary_cache) (q : nat) (result : head_result) (q' : nat)
  (DIFFERENT : q' ≠ q)
  : lookup_head (insert_head cache q result) q' = lookup_head cache q'.
Proof.
  eapply FPM.lookup_insert_ne_eq. intros EQ. contradiction DIFFERENT.
  now eapply Nat2N.inj.
Qed.

Corollary lookup_chain_insert_eq (cache : summary_cache) (q : nat) (q' : nat) (result : head_result)
  : lookup_chain (insert_chain cache q q' result) q q' = Some result.
Proof.
  eapply FPM.lookup_insert_eq.
Qed.

Lemma lookup_chain_insert_ne (cache : summary_cache) (q : nat) (q' : nat) (result : head_result) (q'' : nat) (q''' : nat)
  (DIFFERENT : (q'', q''') ≠ (q, q'))
  : lookup_chain (insert_chain cache q q' result) q'' q''' = lookup_chain cache q'' q'''.
Proof.
  eapply FPM.lookup_insert_ne_eq. intros EQ. injection EQ as EQ EQ'.
  contradiction DIFFERENT. f_equal.
  - now eapply Nat2N.inj.
  - now eapply Nat2N.inj.
Qed.

Definition infer_head (cache : summary_cache) (q : nat) : option head_result :=
  match action_at P q t with
  | Some (Reduce A []) => lookup_chain cache q (goto_at P q A)
  | Some (Reduce A (_ :: rhs)) => Some (HeadPop (length rhs) A)
  | _ => Some HeadStop
  end.

Definition infer_chain (cache : summary_cache) (q : nat) (q' : nat) : option head_result :=
  match lookup_head cache q' with
  | Some HeadStop => Some HeadStop
  | Some (HeadPop 0 A) => lookup_chain cache q (goto_at P q A)
  | Some (HeadPop (S n) A) => Some (HeadPop n A)
  | None => None
  end.

Definition check_summary (cache : summary_cache) (request : summary_request) : option summary_cache :=
  match request with
  | CheckHead q => fmap (insert_head cache q) (infer_head cache q)
  | CheckChain q q' => fmap (insert_chain cache q q') (infer_chain cache q q')
  end.

Fixpoint check_summaries (requests : list summary_request) (cache : summary_cache) : option summary_cache :=
  match requests with
  | [] => Some cache
  | request :: requests' => maybe None (check_summaries requests') (check_summary cache request)
  end.

Variant summary_cache_valid (cache : summary_cache) : Prop :=
  | summary_cache_valid_intro
    (HEADS : forall q, forall result, lookup_head cache q = Some result -> head_summary q result)
    (CHAINS : forall q, forall q', forall result, lookup_chain cache q q' = Some result -> chain_summary q q' result).

Lemma empty_summary_cache_valid
  : summary_cache_valid empty_summary_cache.
Proof.
  econs.
  - intros q result LOOKUP. rewrite lookup_head_empty in LOOKUP. discriminate.
  - intros q q' result LOOKUP. rewrite lookup_chain_empty in LOOKUP. discriminate.
Defined.

Lemma infer_head_sound (cache : summary_cache) (q : nat) (result : head_result)
  (VALID : summary_cache_valid cache)
  (FOUND : infer_head cache q = Some result)
  : head_summary q result.
Proof.
  destruct VALID as [HEADS CHAINS]. unfold infer_head in FOUND.
  destruct (action_at P q t) as [[q' | A [ | X rhs]] | ] eqn: ACTION.
  - inv FOUND. eapply head_summary_stop. intros A rhs EQ. congruence.
  - eapply head_summary_push; [exact ACTION | ]. eapply CHAINS. exact FOUND.
  - inv FOUND. eapply head_summary_pop. exact ACTION.
  - inv FOUND. eapply head_summary_stop. intros A rhs EQ. congruence.
Defined.

Lemma infer_chain_sound (cache : summary_cache) (q : nat) (q' : nat) (result : head_result)
  (VALID : summary_cache_valid cache)
  (FOUND : infer_chain cache q q' = Some result)
  : chain_summary q q' result.
Proof.
  destruct VALID as [HEADS CHAINS]. unfold infer_chain in FOUND.
  destruct (lookup_head cache q') as [[ | [ | n] A] | ] eqn: HEAD; [ | | | discriminate].
  - inv FOUND. eapply chain_summary_stop. eapply HEADS. exact HEAD.
  - eapply chain_summary_next.
    + eapply HEADS. exact HEAD.
    + eapply CHAINS. exact FOUND.
  - inv FOUND. eapply chain_summary_pop. eapply HEADS. exact HEAD.
Defined.

(** Compare stored data before returning a proof: opaque map laws are used only
    in impossible branches, so the resulting SN witnesses remain executable. *)
Lemma summary_cache_insert_head (cache : summary_cache) (q : nat) (result : head_result)
  (VALID : summary_cache_valid cache)
  (SUMMARY : head_summary q result)
  : summary_cache_valid (insert_head cache q result).
Proof.
  destruct VALID as [HEADS CHAINS]. econs.
  - intros q' result' LOOKUP. destruct (Nat.eq_dec q' q) as [-> | NE].
    + destruct (head_result_eq_dec result result') as [-> | NE].
      * exact SUMMARY.
      * exfalso. rewrite lookup_head_insert_eq in LOOKUP. inv LOOKUP. contradiction.
    + rewrite lookup_head_insert_ne in LOOKUP by exact NE. eapply HEADS. exact LOOKUP.
  - exact CHAINS.
Defined.

Lemma summary_cache_insert_chain (cache : summary_cache) (q : nat) (q' : nat) (result : head_result)
  (VALID : summary_cache_valid cache)
  (SUMMARY : chain_summary q q' result)
  : summary_cache_valid (insert_chain cache q q' result).
Proof.
  destruct VALID as [HEADS CHAINS]. econs.
  - exact HEADS.
  - intros q'' q''' result' LOOKUP.
    destruct (Nat.eq_dec q'' q) as [-> | NE].
    + destruct (Nat.eq_dec q''' q') as [-> | NE].
      * destruct (head_result_eq_dec result result') as [-> | NE].
        { exact SUMMARY. }
        { exfalso. rewrite lookup_chain_insert_eq in LOOKUP. inv LOOKUP. contradiction. }
      * rewrite lookup_chain_insert_ne in LOOKUP by congruence. eapply CHAINS. exact LOOKUP.
    + rewrite lookup_chain_insert_ne in LOOKUP by congruence. eapply CHAINS. exact LOOKUP.
Defined.

Lemma check_summary_sound (cache : summary_cache) (request : summary_request) (cache' : summary_cache)
  (VALID : summary_cache_valid cache)
  (CHECK : check_summary cache request = Some cache')
  : summary_cache_valid cache'.
Proof.
  destruct request as [q | q q']; simpl in CHECK.
  - destruct (infer_head cache q) as [result | ] eqn: INFER; [ | discriminate].
    inv CHECK. eapply summary_cache_insert_head; [exact VALID | ].
    eapply infer_head_sound; [exact VALID | exact INFER].
  - destruct (infer_chain cache q q') as [result | ] eqn: INFER; [ | discriminate].
    inv CHECK. eapply summary_cache_insert_chain; [exact VALID | ].
    eapply infer_chain_sound; [exact VALID | exact INFER].
Defined.

Lemma check_summaries_sound (requests : list summary_request) (cache : summary_cache) (cache' : summary_cache)
  (VALID : summary_cache_valid cache)
  (CHECK : check_summaries requests cache = Some cache')
  : summary_cache_valid cache'.
Proof.
  revert cache cache' VALID CHECK. induction requests as [ | request requests IH]; intros cache cache' VALID CHECK; simpl in CHECK.
  - inv CHECK. exact VALID.
  - destruct (check_summary cache request) as [cache'' | ] eqn: ONE; [ | discriminate].
    eapply IH; [ | exact CHECK].
    eapply check_summary_sound; [exact VALID | exact ONE].
Defined.

Corollary checked_head_summary (requests : list summary_request) (cache : summary_cache) (q : nat) (result : head_result)
  (CHECK : check_summaries requests empty_summary_cache = Some cache)
  (FOUND : lookup_head cache q = Some result)
  : head_summary q result.
Proof.
  pose proof empty_summary_cache_valid as EMPTY.
  obtain [HEADS CHAINS] with EMPTY CHECK by check_summaries_sound.
  eapply HEADS. exact FOUND.
Defined.

Corollary checked_chain_summary (requests : list summary_request) (cache : summary_cache) (q : nat) (q' : nat) (result : head_result)
  (CHECK : check_summaries requests empty_summary_cache = Some cache)
  (FOUND : lookup_chain cache q q' = Some result)
  : chain_summary q q' result.
Proof.
  pose proof empty_summary_cache_valid as EMPTY.
  obtain [HEADS CHAINS] with EMPTY CHECK by check_summaries_sound.
  eapply CHAINS. exact FOUND.
Defined.

(** Prepare physical nonzero GOTO cells once, including shadowed or duplicate
    cells. Binary source keys are shared by all cells of their row. *)
Definition prepared_goto_keys : list (BinNums.N * BinNums.N) :=
  let HACK go := L.concat (L.map go (L.combine (L.seq 0 (length P.(goto_rows))) P.(goto_rows))) in
  HACK $ fun entry =>
    let q := N.of_nat (fst entry) in
    L.mapMaybe (fun cell => if Nat.eqb (snd cell) 0 then None else Some (q, N.of_nat (snd cell))) (snd entry).

Lemma prepared_goto_keys_spec (cache : summary_cache)
  : L.forallb (fun key => B.isSome (FPM.lookup key cache.(cached_chains))) prepared_goto_keys = L.forallb (fun entry => L.forallb (fun cell => Nat.eqb (snd cell) 0 || B.isSome (lookup_chain cache (fst entry) (snd cell))) (snd entry)) (L.combine (L.seq 0 (length P.(goto_rows))) P.(goto_rows)).
Proof.
  unfold prepared_goto_keys, lookup_chain, B.dollar.
  generalize (L.combine (L.seq 0 (length P.(goto_rows))) P.(goto_rows)) as rows.
  intros rows. induction rows as [ | [q row] rows IH]; cbn [L.map L.concat L.forallb fst snd]; [reflexivity | ].
  rewrite L.forallb_app, IH. f_equal.
  induction row as [ | [A q'] row IH']; cbn [L.mapMaybe L.fold_right L.forallb fst snd]; [reflexivity | ].
  destruct (Nat.eqb q' 0); cbn [L.forallb orb andb maybe B.maybe]; rewrite IH'; reflexivity.
Defined.

Definition summary_cache_covers_with (keys : list (BinNums.N * BinNums.N)) (cache : summary_cache) : bool :=
  match lookup_head cache 0 with
  | Some HeadStop => L.forallb (fun key => B.isSome (FPM.lookup key cache.(cached_chains))) keys
  | _ => false
  end.

Definition summary_cache_covers : summary_cache -> bool :=
  summary_cache_covers_with prepared_goto_keys.

Lemma summary_cache_covers_unfold (cache : summary_cache)
  : summary_cache_covers cache = match lookup_head cache 0 with Some HeadStop => L.forallb (fun entry => L.forallb (fun cell => Nat.eqb (snd cell) 0 || B.isSome (lookup_chain cache (fst entry) (snd cell))) (snd entry)) (L.combine (L.seq 0 (length P.(goto_rows))) P.(goto_rows)) | _ => false end.
Proof.
  unfold summary_cache_covers, summary_cache_covers_with.
  destruct (lookup_head cache 0) as [[ | n A] | ]; try reflexivity.
  eapply prepared_goto_keys_spec.
Defined.

Lemma summary_cache_covers_sound (cache : summary_cache)
  (VALID : summary_cache_valid cache)
  (COVERS : summary_cache_covers cache = true)
  : lookahead_terminates.
Proof.
  destruct VALID as [HEADS CHAINS]. rewrite summary_cache_covers_unfold in COVERS.
  destruct (lookup_head cache 0) as [[ | n A] | ] eqn: ZERO; try discriminate.
  assert (STOP : head_summary 0 HeadStop) by now eapply HEADS.
  assert (STOP_CHAIN : forall q, chain_summary q 0 HeadStop).
  { intros q. now eapply chain_summary_stop. }
  intros q A. unfold goto_at, lookup_goto.
  destruct (L.nth_error P.(goto_rows) q) as [row | ] eqn: ROW; simpl.
  - destruct (L.find (fun cell => Prelude.eqb (fst cell) A) row) as [[A' q'] | ] eqn: CELL; simpl.
    + destruct (Nat.eq_dec q' 0) as [-> | NONZERO].
      * exists HeadStop. eapply STOP_CHAIN.
      * destruct (lookup_chain cache q q') as [result | ] eqn: LOOKUP.
        { exists result. eapply CHAINS. exact LOOKUP. }
        { exfalso. rewrite L.forallb_forall in COVERS.
          assert (INDEXED : L.In (q, row) (L.combine (L.seq 0 (length P.(goto_rows))) P.(goto_rows))) by now rewrite in_combine_seq.
          obtain COVERED with INDEXED by COVERS. simpl in COVERED. rewrite L.forallb_forall in COVERED.
          obtain [MEMBER _] with CELL by L.find_some.
          obtain TARGET with MEMBER by COVERED.
          change (Nat.eqb q' 0 || B.isSome (lookup_chain cache q q') = true) in TARGET.
          rewrite LOOKUP, orb_false_r, Nat.eqb_eq in TARGET. contradiction.
        }
    + exists HeadStop. eapply STOP_CHAIN.
  - exists HeadStop. eapply STOP_CHAIN.
Defined.

Definition check_termination_with (keys : list (BinNums.N * BinNums.N)) (requests : list summary_request) : bool :=
  maybe false (summary_cache_covers_with keys) (check_summaries requests empty_summary_cache).

Definition check_termination : list summary_request -> bool :=
  check_termination_with prepared_goto_keys.

Corollary check_termination_unfold (requests : list summary_request)
  : check_termination requests = maybe false summary_cache_covers (check_summaries requests empty_summary_cache).
Proof.
  reflexivity.
Defined.

Theorem check_termination_sound (requests : list summary_request)
  (CHECK : check_termination requests = true)
  : lookahead_terminates.
Proof.
  rewrite check_termination_unfold in CHECK.
  destruct (check_summaries requests empty_summary_cache) as [cache | ] eqn: SUMMARIES; [ | discriminate].
  eapply summary_cache_covers_sound; [ | exact CHECK].
  eapply check_summaries_sound; [eapply empty_summary_cache_valid | exact SUMMARIES].
Defined.

End LOOKAHEAD_TERMINATION.

Definition termination_condition : Prop :=
  forall t, lookahead_terminates t.

Definition generation_lookaheads : list (T_aug T) :=
  dedup (L.concat (L.rev (dedup (L.map (L.map fst) P.(action_rows))))).

Lemma generation_lookaheads_member (t : T_aug T)
  : L.In t generation_lookaheads <-> L.In t (L.concat (L.map (L.map fst) P.(action_rows))).
Proof.
  unfold generation_lookaheads. rewrite in_dedup_iff, !L.in_concat. split.
  - intros (x & MEMBER & TOKEN). exists x. split; [ | exact TOKEN].
    rewrite <- L.in_rev, in_dedup_iff in MEMBER. exact MEMBER.
  - intros (x & MEMBER & TOKEN). exists x. split; [ | exact TOKEN].
    rewrite <- L.in_rev, in_dedup_iff. exact MEMBER.
Qed.

Lemma generation_lookaheads_forallb (f : T_aug T -> bool)
  : L.forallb f generation_lookaheads = L.forallb (fun row => L.forallb (fun cell => f (fst cell)) row) P.(action_rows).
Proof.
  unfold generation_lookaheads. eapply eq_true_iff_eq. rewrite !L.forallb_forall. split.
  - intros ALL row ROW. rewrite L.forallb_forall. intros cell CELL.
    eapply ALL. rewrite in_dedup_iff, L.in_concat.
    exists (L.map fst row). split.
    + rewrite <- L.in_rev, in_dedup_iff. now eapply L.in_map.
    + now eapply L.in_map.
  - intros ALL t MEMBER. rewrite in_dedup_iff, L.in_concat in MEMBER.
    destruct MEMBER as (x & ROW & MEMBER). rewrite <- L.in_rev, in_dedup_iff, L.in_map_iff in ROW.
    destruct ROW as (row & <- & ROW). rewrite L.in_map_iff in MEMBER.
    destruct MEMBER as (cell & <- & CELL).
    obtain ROW_ALL with ROW by ALL. rewrite L.forallb_forall in ROW_ALL.
    now eapply ROW_ALL.
Defined.

Definition check_parser_termination_with (keys : list (BinNums.N * BinNums.N)) (x : list (T_aug T)) (plan : list (T_aug T * list summary_request)) : bool :=
  L.forallb (fun entry => check_termination_with (fst entry) keys (snd entry)) plan && L.forallb (fun t => L.existsb (fun entry => Prelude.eqb (fst entry) t) plan) x.

Definition check_parser_termination : list (T_aug T * list summary_request) -> bool :=
  check_parser_termination_with prepared_goto_keys generation_lookaheads.

Lemma check_parser_termination_unfold (plan : list (T_aug T * list summary_request))
  : check_parser_termination plan = L.forallb (fun entry => check_termination (fst entry) (snd entry)) plan && L.forallb (fun row => L.forallb (fun cell => L.existsb (fun entry => Prelude.eqb (fst entry) (fst cell)) plan) row) P.(action_rows).
Proof.
  unfold check_parser_termination, check_parser_termination_with.
  rewrite generation_lookaheads_forallb. reflexivity.
Defined.

Theorem check_parser_termination_sound (plan : list (T_aug T * list summary_request))
  (CHECK : check_parser_termination plan = true)
  : termination_condition.
Proof.
  intros t. destruct (L.find (fun entry => Prelude.eqb (fst entry) t) plan) as [[t' requests] | ] eqn: FIND.
  - destruct (T_aug_hasEqDec T_hasEqDec t' t) as [-> | NE].
    + eapply check_termination_sound with (requests := requests).
      rewrite check_parser_termination_unfold, andb_true_iff in CHECK.
      destruct CHECK as [VALID COVERS]. rewrite L.forallb_forall in VALID.
      obtain [MEMBER _] with FIND by L.find_some. obtain CERTIFICATE with MEMBER by VALID.
      exact CERTIFICATE.
    + exfalso. obtain [_ EQ] with FIND by L.find_some.
      simpl in EQ. rewrite eqb_eq in EQ. contradiction.
  - intros q A. exists HeadStop. eapply chain_summary_stop. eapply head_summary_stop.
    intros A' omega REDUCE.
    assert (ABSENT : forall q', action_at P q' t = None).
    { intros q'. unfold action_at, lookup_action.
      destruct (L.nth_error P.(action_rows) q') as [row | ] eqn: ROW; simpl; [ | reflexivity].
      destruct (L.find (fun cell => Prelude.eqb (fst cell) t) row) as [[t' action] | ] eqn: CELL; simpl; [ | reflexivity].
      exfalso. obtain [MEMBER EQ] with CELL by L.find_some.
      simpl in EQ. rewrite eqb_eq in EQ. subst t'.
      rewrite check_parser_termination_unfold, andb_true_iff in CHECK.
      destruct CHECK as [VALID COVERS]. rewrite L.forallb_forall in COVERS.
      assert (ROW_IN : L.In row P.(action_rows)).
      { eapply L.nth_error_In. exact ROW. }
      obtain ROW_COVER with ROW_IN by COVERS. rewrite L.forallb_forall in ROW_COVER.
      obtain KEY_COVER with MEMBER by ROW_COVER. simpl in KEY_COVER.
      rewrite L.existsb_exists in KEY_COVER. destruct KEY_COVER as (entry & ENTRY & EQ).
      obtain NONE with FIND ENTRY by L.find_none. congruence.
    }
    rewrite ABSENT in REDUCE. discriminate.
Defined.

Definition input_lookahead (input : list T) : T_aug T :=
  maybe EOF of_T (L.hd_error input).

(** This is the control projection of the runner. Shifting EOF is a
    terminal outcome, so only shifts of actual input tokens take a step. *)
Inductive control_step : list T * list nat -> list T * list nat -> Prop :=
  | control_step_shift (c : T) (input : list T) (q : nat) (stack : list nat) (q' : nat)
    (ACTION : action_at P q (of_T c) = Some (Shift q'))
    : control_step (c :: input, q :: stack) (input, q' :: q :: stack)
  | control_step_reduce (input : list T) (stack : list nat) (stack' : list nat)
    (REDUCE : reduction_step (input_lookahead input) stack stack')
    : control_step (input, stack) (input, stack').

Theorem control_hasSN
  (TERMINATES : termination_condition)
  : SN.hasSN control_step.
Proof.
  eapply SN.subrelation_hasSN with (R' := SN.lexicographic strict_suffix (fun input => reduction_step (input_lookahead input))).
  - intros state state' STEP. destruct STEP.
    + eapply SN.lexicographic_first. simpl.
      eapply strict_suffix_intro with (prefix := [c]); [discriminate | reflexivity].
    + eapply SN.lexicographic_second; [reflexivity | exact REDUCE].
  - eapply SN.lexicographic_hasSN.
    + intros input stack. eapply terminating_stack. eapply TERMINATES.
    + eapply SN.strict_suffix_hasSN.
Defined.

Corollary control_refinement_hasSN {State : Type} (step : State -> State -> Prop) (erase : State -> list T * list nat)
  (TERMINATES : termination_condition)
  (SIMULATE : forall state, forall state', step state state' -> control_step (erase state) (erase state'))
  : SN.hasSN step.
Proof.
  eapply SN.inverse_image_hasSN with (f := erase); [exact SIMULATE | ].
  eapply control_hasSN. exact TERMINATES.
Defined.

End TERMINATION.

#[global] Arguments head_result : clear implicits.
#[global] Arguments summary_cache : clear implicits.

Section CERTIFICATE_GENERATION.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition summary_request_key (request : summary_request) : BinNums.N + BinNums.N * BinNums.N :=
  match request with
  | CheckHead q => inl (N.of_nat q)
  | CheckChain q q' => inr (N.of_nat q, N.of_nat q')
  end.

Definition summary_request_of_key (key : BinNums.N + BinNums.N * BinNums.N) : summary_request :=
  match key with
  | inl q => CheckHead (N.to_nat q)
  | inr (q, q') => CheckChain (N.to_nat q) (N.to_nat q')
  end.

Corollary summary_request_of_key_key (request : summary_request)
  : summary_request_of_key (summary_request_key request) = request.
Proof.
  destruct request; simpl; now rewrite !Nat2N.id.
Qed.

Definition summary_request_lookup (cache : summary_cache N) (request : summary_request) : option (head_result N) :=
  match request with
  | CheckHead q => lookup_head cache q
  | CheckChain q q' => lookup_chain cache q q'
  end.

Definition summary_request_store (cache : summary_cache N) (request : summary_request) (result : head_result N) : summary_cache N :=
  match request with
  | CheckHead q => insert_head cache q result
  | CheckChain q q' => insert_chain cache q q' result
  end.

Definition summary_dependency (t : T_aug T) (cache : summary_cache N) (request : summary_request) : summary_request + head_result N :=
  let HACK go := go (fun q => fun A => let request' := CheckChain q (goto_at P q A) in maybe (inl request') (@inr summary_request (head_result N)) (summary_request_lookup cache request')) in
  HACK $ fun chain =>
    match request with
    | CheckHead q =>
      match action_at P q t with
      | Some (Reduce A []) => chain q A
      | Some (Reduce A (_ :: omega)) => inr (HeadPop (length omega) A)
      | _ => inr HeadStop
      end
    | CheckChain q q' =>
      match lookup_head cache q' with
      | None => inl (CheckHead q')
      | Some HeadStop => inr HeadStop
      | Some (HeadPop 0 A) => chain q A
      | Some (HeadPop (S n) A) => inr (HeadPop n A)
      end
    end.

#[projections(primitive)]
Record generation_state : Type :=
  mk_generation_state
  { generation_cache : summary_cache N
  ; generation_seen : fset (BinNums.N + BinNums.N * BinNums.N)
  ; generation_tasks : list summary_request
  ; generation_log : list summary_request
  } as state.

Definition generation_step (t : T_aug T) (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (state : generation_state) : generation_state + option (list summary_request) :=
  match state.(generation_tasks) with
  | [] => inr (Some (L.rev_append state.(generation_log) []))
  | request :: tasks =>
    match summary_request_lookup state.(generation_cache) request with
    | Some _ => inl (mk_generation_state state.(generation_cache) state.(generation_seen) tasks state.(generation_log))
    | None =>
      let key := summary_request_key request in
      if FS.mem key state.(generation_seen) then
        match summary_dependency t state.(generation_cache) request with
        | inr result => inl (mk_generation_state (summary_request_store state.(generation_cache) request result) state.(generation_seen) tasks (request :: state.(generation_log)))
        | inl request' =>
          let key' := summary_request_key request' in
          if FS.mem key' allowed && negb (FS.mem key' state.(generation_seen)) then
            inl (mk_generation_state state.(generation_cache) (FS.add key' state.(generation_seen)) (request' :: request :: tasks) state.(generation_log))
          else
            inr None
        end
      else if FS.mem key allowed then
        inl (mk_generation_state state.(generation_cache) (FS.add key state.(generation_seen)) (request :: tasks) state.(generation_log))
      else
        inr None
    end
  end.

Definition generation_projection (state : generation_state) : ((BinNums.N + BinNums.N * BinNums.N) -> Prop) * list summary_request :=
  (fun key => L.In key (FSet.data state.(generation_seen)), state.(generation_tasks)).

Lemma generation_fresh (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (seen : fset (BinNums.N + BinNums.N * BinNums.N)) (key : BinNums.N + BinNums.N * BinNums.N)
  (ALLOWED : FS.mem key allowed = true)
  (FRESH : FS.mem key seen = false)
  : SN.finite_growth (FSet.data allowed) (fun key' => L.In key' (FSet.data seen)) (fun key' => L.In key' (FSet.data (FS.add key seen))).
Proof.
  rewrite FS.mem_eq_spec in ALLOWED, FRESH.
  eapply SN.finite_growth_intro with (x := key); [exact ALLOWED | exact FRESH | | ].
  - rewrite FS.in_add_eq_iff. now left.
  - intros key' MEMBER. rewrite FS.in_add_eq_iff. now right.
Defined.

Lemma generation_step_progress (t : T_aug T) (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (state : generation_state) (state' : generation_state)
  (STEP : generation_step t allowed state = inl state')
  : SN.lexicographic (SN.finite_growth (FSet.data allowed)) (fun _ => @strict_suffix summary_request) (generation_projection state) (generation_projection state').
Proof.
  destruct state as [cache seen tasks log]. destruct tasks as [ | request tasks]; [discriminate | ].
  unfold generation_step in STEP. cbn [generation_cache generation_seen generation_tasks generation_log] in STEP.
  destruct (summary_request_lookup cache request) as [result | ] eqn: LOOKUP.
  - inv STEP. eapply SN.lexicographic_second; [reflexivity | ].
    eapply strict_suffix_intro with (prefix := [request]); [discriminate | reflexivity].
  - destruct (FS.mem (summary_request_key request) seen) eqn: SEEN.
    + destruct (summary_dependency t cache request) as [request' | result] eqn: DEPENDENCY.
      * destruct (FS.mem (summary_request_key request') allowed && negb (FS.mem (summary_request_key request') seen)) eqn: FRESH; [ | discriminate].
        inv STEP. eapply SN.lexicographic_first. eapply generation_fresh.
        { rewrite andb_true_iff in FRESH. exact (proj1 FRESH). }
        { rewrite andb_true_iff in FRESH. rewrite <- negb_true_iff. exact (proj2 FRESH). }
      * inv STEP. eapply SN.lexicographic_second; [reflexivity | ].
        eapply strict_suffix_intro with (prefix := [request]); [discriminate | reflexivity].
    + destruct (FS.mem (summary_request_key request) allowed) eqn: ALLOWED; [ | discriminate].
      inv STEP. eapply SN.lexicographic_first. eapply generation_fresh; [exact ALLOWED | exact SEEN].
Defined.

Lemma generation_step_hasSN (t : T_aug T) (allowed : fset (BinNums.N + BinNums.N * BinNums.N))
  : SN.hasSN (SN.step_relation (generation_step t allowed)).
Proof.
  eapply SN.inverse_image_hasSN with (f := generation_projection).
  - eapply generation_step_progress.
  - eapply SN.lexicographic_hasSN.
    + intros p. eapply SN.strict_suffix_hasSN.
    + eapply @SN.finite_growth_hasSN with (A_hasEqDec := sum_hasEqDec N.eq_dec (pair_hasEqdec N.eq_dec N.eq_dec)).
Defined.

Definition generation_goto_requests : list summary_request :=
  let HACK go := L.concat (L.mapi_from go 0 P.(goto_rows)) in
  HACK $ fun q => L.map (fun cell => CheckChain q (snd cell)).

Definition generation_allowed (requests : list summary_request) : fset (BinNums.N + BinNums.N * BinNums.N) :=
  let HACK go := go (FSet.data (FS.fromList (0 :: L.seq 0 (length P.(action_rows)) ++ L.seq 0 (length P.(goto_rows)) ++ L.concat (L.map (L.map snd) P.(goto_rows))))) in
  HACK $ fun qs => FS.fromList (L.map (fun q => summary_request_key (CheckHead q)) qs ++ L.map (fun q => summary_request_key (CheckChain q 0)) qs ++ L.map summary_request_key requests).

Definition generation_roots (requests : list summary_request) : list summary_request :=
  let HACK go := CheckHead 0 :: L.map summary_request_of_key (FSet.data (FS.fromList (L.mapMaybe go requests))) in
  HACK $ fun request =>
    match request with
    | CheckChain q 0 => None
    | _ => Some (summary_request_key request)
    end.

Definition generation_initial (roots : list summary_request) : generation_state :=
  mk_generation_state empty_summary_cache FS.empty roots [].

(** Delays proof normalization; the final accessibility witness has no execution cutoff.
    [generate_lookahead_pirrel] permits any other witness, including the direct one. *)
Definition generate_lookahead (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (roots : list summary_request) (t : T_aug T) : option (T_aug T * list summary_request) :=
  let state := generation_initial roots in
  fmap (fun requests => (t, requests)) (SN.run (generation_step t allowed) state (SN.sn_intro_generator 20 (generation_step_hasSN t allowed) state)).

Lemma generate_lookahead_pirrel (allowed : fset (BinNums.N + BinNums.N * BinNums.N)) (roots : list summary_request) (t : T_aug T) (NORMAL : SN.sn (SN.step_relation (generation_step t allowed)) (generation_initial roots))
  : generate_lookahead allowed roots t = fmap (fun requests => (t, requests)) (SN.run (generation_step t allowed) (generation_initial roots) NORMAL).
Proof.
  unfold generate_lookahead. f_equal. eapply SN.run_pirrel.
Defined.

Definition generate_termination_plan_raw_with : list (T_aug T) -> option (list (T_aug T * list summary_request)) :=
  let HACK go := go generation_goto_requests in
  HACK $ fun requests =>
    let allowed := generation_allowed requests in
    let roots := generation_roots requests in
    traverse (generate_lookahead allowed roots).

Definition generate_termination_plan_raw : option (list (T_aug T * list summary_request)) :=
  generate_termination_plan_raw_with (generation_lookaheads P).

Corollary generate_termination_plan_raw_unfold
  : generate_termination_plan_raw = let HACK go := go generation_goto_requests in HACK $ fun requests => let allowed := generation_allowed requests in let roots := generation_roots requests in traverse (generate_lookahead allowed roots) (generation_lookaheads P).
Proof.
  reflexivity.
Defined.

(** Both preparations are shared by generation and all lookahead checks. Their
    let bindings retain the canonical checker's predicate definitionally. *)
Definition generate_termination_plan_checked : option { plan : list (T_aug T * list summary_request) | check_parser_termination P plan = true } := do
  let keys := prepared_goto_keys P;
  let x := generation_lookaheads P;
  'plan <- generate_termination_plan_raw_with x;
  match check_parser_termination_with P keys x plan as checked return check_parser_termination_with P keys x plan = checked -> option { plan' : list (T_aug T * list summary_request) | check_parser_termination P plan' = true } with
  | true => fun CHECK => ret (@exist _ _ plan CHECK)
  | false => fun _ => None
  end eq_refl.

Corollary generate_termination_plan_checked_unfold
  : generate_termination_plan_checked = match generate_termination_plan_raw with None => None | Some plan => match check_parser_termination P plan as checked return check_parser_termination P plan = checked -> option { plan' : list (T_aug T * list summary_request) | check_parser_termination P plan' = true } with true => fun CHECK => Some (@exist _ _ plan CHECK) | false => fun _ => None end eq_refl end.
Proof.
  reflexivity.
Defined.

Definition generate_termination_plan : option (list (T_aug T * list summary_request)) :=
  fmap (fun checked => proj1_sig checked) generate_termination_plan_checked.

Theorem generate_termination_plan_checks (plan : list (T_aug T * list summary_request))
  (GENERATED : generate_termination_plan = Some plan)
  : check_parser_termination P plan = true.
Proof.
  unfold generate_termination_plan in GENERATED.
  destruct generate_termination_plan_checked as [[plan' CHECK] | ]; [ | discriminate].
  inv GENERATED. exact CHECK.
Defined.

Corollary generate_termination_plan_sound (plan : list (T_aug T * list summary_request))
  (GENERATED : generate_termination_plan = Some plan)
  : termination_condition P.
Proof.
  eapply check_parser_termination_sound. eapply generate_termination_plan_checks. exact GENERATED.
Defined.

End CERTIFICATE_GENERATION.

#[global] Arguments generation_state : clear implicits.

(** Runtime reductions need only their arity; shift targets stay binary
    throughout execution. *)
Definition ActionCode (Q : Type) (A : Type) : Type :=
  (Q + A * nat)%type.

Definition encode_action {Q : Type} {A : Type} {N : Type} {T : Type} (SHIFT : nat -> Q) (LHS : N_aug N -> A) (entry : action N T) : ActionCode Q A :=
  match entry with
  | Shift q => inl (SHIFT q)
  | Reduce A omega => inr (LHS A, length omega)
  end.

(** Symbols occur once in dictionaries; the state and symbol indexes contain
    only binary keys, binary targets, and reduction arities. Missing actions and
    zero gotos are omitted while first-entry lookup semantics is retained. *)
Definition RuntimeTable (N : Type) (T : Type) : Type :=
  ((SymbolDictionary.t (T_aug T) * SymbolDictionary.t (N_aug N)) * (BinaryTrie.NMap.t (BinaryTrie.NMap.t (ActionCode BinNums.N BinNums.N)) * BinaryTrie.NMap.t (BinaryTrie.NMap.t BinNums.N)))%type.

Definition runtime_terminals {N : Type} {T : Type} {T_hasEqDec : hasEqDec T} (P : Parser N T) : SymbolDictionary.t (T_aug T) :=
  generation_lookaheads P.

Definition runtime_nonterminals {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} (P : Parser N T) : SymbolDictionary.t (N_aug N) :=
  let HACK go := SymbolDictionary.of_rows (L.map (L.map fst) P.(goto_rows) ++ L.map (L.mapMaybe go) P.(action_rows)) in
  HACK $ fun cell : T_aug T * option (action N T) =>
  match snd cell with
  | Some (Reduce A _) => Some A
  | _ => None
  end.

Definition symbol_key {A : Type} {A_hasEqDec : hasEqDec A} (dictionary : SymbolDictionary.t A) (x : A) : BinNums.N :=
  maybe 0%N id (SymbolDictionary.encode dictionary x).

Definition runtime_action {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} (dictionary : SymbolDictionary.t (N_aug N)) : action N T -> ActionCode BinNums.N BinNums.N :=
  encode_action N.of_nat (symbol_key dictionary).

Definition index_action_rows {N : Type} {T : Type} (P : Parser N T) : BinaryTrie.NMap.t (list (T_aug T * option (action N T))) :=
  BinaryTrie.NMap.indexed P.(action_rows).

Definition index_goto_rows {N : Type} {T : Type} (P : Parser N T) : BinaryTrie.NMap.t (list (N_aug N * BinNums.N)) :=
  BinaryTrie.NMap.indexed (L.map (L.map (fun (cell : N_aug N * nat) => (fst cell, N.of_nat (snd cell)))) P.(goto_rows)).

Definition compile_runtime_using {N : Type} {T : Type} (P : Parser N T) (terminals : SymbolDictionary.t (T_aug T)) (nonterminals : SymbolDictionary.t (N_aug N)) (ENCODE : T_aug T -> option BinNums.N) (ENCODE' : N_aug N -> option BinNums.N) : RuntimeTable N T :=
  let action := encode_action N.of_nat (fun A : N_aug N => maybe 0%N id (ENCODE' A)) in
  ((terminals, nonterminals), (BinaryTrie.NMap.indexed (L.map (fun row : list (T_aug T * option (PGS.action N T)) => SymbolDictionary.index_optional_using ENCODE (L.map (fun cell : T_aug T * option (PGS.action N T) => (fst cell, option_map action (snd cell))) row)) P.(action_rows)), BinaryTrie.NMap.indexed (L.map (fun row : list (N_aug N * nat) => SymbolDictionary.index_optional_using ENCODE' (L.map (fun cell : N_aug N * nat => (fst cell, if Nat.eqb (snd cell) 0 then None else Some (N.of_nat (snd cell)))) row)) P.(goto_rows)))).

Definition compile_runtime {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T} (P : Parser N T) : RuntimeTable N T :=
  let terminals := runtime_terminals P in
  let nonterminals := runtime_nonterminals P in
  compile_runtime_using P terminals nonterminals (SymbolDictionary.encode terminals) (SymbolDictionary.encode nonterminals).

Lemma compile_runtime_using_ext {N : Type} {T : Type} (P : Parser N T) (terminals : SymbolDictionary.t (T_aug T)) (nonterminals : SymbolDictionary.t (N_aug N)) (ENCODE : T_aug T -> option BinNums.N) (ENCODE' : T_aug T -> option BinNums.N) (ENCODE'' : N_aug N -> option BinNums.N) (ENCODE''' : N_aug N -> option BinNums.N)
  (TERMINALS : forall t : T_aug T, ENCODE t = ENCODE' t)
  (NONTERMINALS : forall A : N_aug N, ENCODE'' A = ENCODE''' A)
  : compile_runtime_using P terminals nonterminals ENCODE ENCODE'' = compile_runtime_using P terminals nonterminals ENCODE' ENCODE'''.
Proof.
  unfold compile_runtime_using. f_equal. f_equal.
  - f_equal. eapply L.map_ext. intros row.
    rewrite SymbolDictionary.index_optional_using_ext with (encode' := ENCODE') by exact TERMINALS.
    f_equal. eapply L.map_ext. intros [t entry]. simpl.
    destruct entry as [[q | A omega] | ]; simpl; [reflexivity | | reflexivity].
    now rewrite NONTERMINALS.
  - f_equal. eapply L.map_ext. intros row.
    eapply SymbolDictionary.index_optional_using_ext. exact NONTERMINALS.
Qed.

Definition compile_runtime_ordered {N : Type} {T : Type} {N_isPoset : isPoset N} {T_isPoset : isPoset T} {N_HsOrd : HsOrd N} {T_HsOrd : HsOrd T} (P : Parser N T) : RuntimeTable N T :=
  let terminals := runtime_terminals P in
  let nonterminals := runtime_nonterminals P in
  let ENCODE := SymbolDictionary.encode_indexed (SymbolDictionary.compile_encoder terminals) in
  let ENCODE' := SymbolDictionary.encode_indexed (SymbolDictionary.compile_encoder nonterminals) in
  compile_runtime_using P terminals nonterminals ENCODE ENCODE'.

Lemma compile_runtime_ordered_spec {N : Type} {T : Type} {N_isPoset : isPoset N} {T_isPoset : isPoset T} {N_HsOrd : HsOrd N} {T_HsOrd : HsOrd T} (P : Parser N T)
  : compile_runtime_ordered P = compile_runtime P.
Proof.
  unfold compile_runtime_ordered, compile_runtime.
  eapply compile_runtime_using_ext; intros; rewrite SymbolDictionary.encode_indexed_spec; apply SymbolDictionary.encode_eq_dec.
Qed.

Definition indexed_action_lookup {A : Type} {T : Type} {T_hasEqDec : hasEqDec T} (rows : BinaryTrie.NMap.t (list (T_aug T * option A))) (t : T_aug T) (q : BinNums.N) : option A :=
  maybe None (fun (row : list (T_aug T * option A)) => maybe None snd (L.find (fun (cell : T_aug T * option A) => Prelude.eqb (fst cell) t) row)) (BinaryTrie.NMap.lookup q rows).

Definition indexed_goto_lookup {N : Type} {N_hasEqDec : hasEqDec N} (rows : BinaryTrie.NMap.t (list (N_aug N * BinNums.N))) (q : BinNums.N) (A : N_aug N) : BinNums.N :=
  maybe 0%N (fun (row : list (N_aug N * BinNums.N)) => maybe 0%N snd (L.find (fun (cell : N_aug N * BinNums.N) => Prelude.eqb (fst cell) A) row)) (BinaryTrie.NMap.lookup q rows).

(** Keep binary keys throughout generation and derive trivial chains from their
    checked heads. The independent checker validates the smaller certificate. *)
Module Compact.

Section INDEXED_TABLE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition indexed_action : T_aug T -> BinNums.N -> option (PGS.action N T) :=
  indexed_action_lookup (index_action_rows P).

Definition indexed_goto : BinNums.N -> N_aug N -> BinNums.N :=
  indexed_goto_lookup (index_goto_rows P).

End INDEXED_TABLE.

Section INDEXED_GETTERS.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Lemma indexed_action_spec (t : T_aug T) (q : BinNums.N)
  : indexed_action P t q = action_at P (N.to_nat q) t.
Proof.
  unfold indexed_action, indexed_action_lookup, index_action_rows, action_at, lookup_action.
  rewrite <- N2Nat.id with (a := q) at 1. now rewrite BinaryTrie.NMap.lookup_indexed.
Qed.

Lemma indexed_goto_spec (q : BinNums.N) (A : N_aug N)
  : indexed_goto P q A = N.of_nat (goto_at P (N.to_nat q) A).
Proof.
  unfold indexed_goto, indexed_goto_lookup, index_goto_rows, goto_at, lookup_goto.
  rewrite <- N2Nat.id with (a := q) at 1. rewrite BinaryTrie.NMap.lookup_indexed, L.nth_error_map.
  destruct (L.nth_error P.(goto_rows) (N.to_nat q)) as [row | ]; simpl; [ | reflexivity].
  induction row as [ | [A' q'] row IH]; simpl; [reflexivity | ].
  destruct (Prelude.eqb A' A); simpl; [reflexivity | exact IH].
Qed.

End INDEXED_GETTERS.

Section COMPACT_SUMMARY.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation key := (BinNums.N + BinNums.N * BinNums.N)%type.

Definition compact_lookup (cache : summary_cache N) (request : key) : option (head_result N) :=
  match request with
  | inl q => FPM.lookup q cache.(cached_heads)
  | inr (q, q') =>
    match FPM.lookup q' cache.(cached_heads) with
    | Some HeadStop => Some HeadStop
    | Some (HeadPop (S n) A) => Some (HeadPop n A)
    | _ => FPM.lookup (q, q') cache.(cached_chains)
    end
  end.

Definition key_store (cache : summary_cache N) (request : key) (result : head_result N) : summary_cache N :=
  match request with
  | inl q => mk_summary_cache (FPM.insert q result cache.(cached_heads)) cache.(cached_chains)
  | inr qs => mk_summary_cache cache.(cached_heads) (FPM.insert qs result cache.(cached_chains))
  end.

Definition key_dependency (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (cache : summary_cache N) (request : key) : key + head_result N :=
  let HACK go := go (fun q => fun A => let request' := inr (q, goto q A) in maybe (inl request') (@inr key (head_result N)) (compact_lookup cache request')) in
  HACK $ fun chain =>
    match request with
    | inl q =>
      match action q with
      | Some (Reduce A []) => chain q A
      | Some (Reduce A (_ :: omega)) => inr (HeadPop (length omega) A)
      | _ => inr HeadStop
      end
    | inr (q, q') =>
      match FPM.lookup q' cache.(cached_heads) with
      | None => inl (inl q')
      | Some HeadStop => inr HeadStop
      | Some (HeadPop 0 A) => chain q A
      | Some (HeadPop (S n) A) => inr (HeadPop n A)
      end
    end.

#[projections(primitive)]
Record key_state : Type :=
  mk_key_state
  { key_cache : summary_cache N
  ; key_seen : fset key
  ; key_tasks : list key
  ; key_log : list key
  } as state.

Definition key_step (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (allowed : fset key) (state : key_state) : key_state + option (list key) :=
  match state.(key_tasks) with
  | [] => inr (Some (L.rev_append state.(key_log) []))
  | request :: tasks =>
    match compact_lookup state.(key_cache) request with
    | Some _ => inl (mk_key_state state.(key_cache) state.(key_seen) tasks state.(key_log))
    | None =>
      if FS.mem request state.(key_seen) then
        match key_dependency action goto state.(key_cache) request with
        | inr result => inl (mk_key_state (key_store state.(key_cache) request result) state.(key_seen) tasks (request :: state.(key_log)))
        | inl request' =>
          if FS.mem request' allowed && negb (FS.mem request' state.(key_seen)) then
            inl (mk_key_state state.(key_cache) (FS.add request' state.(key_seen)) (request' :: request :: tasks) state.(key_log))
          else
            inr None
        end
      else if FS.mem request allowed then
        inl (mk_key_state state.(key_cache) (FS.add request state.(key_seen)) (request :: tasks) state.(key_log))
      else
        inr None
    end
  end.

Definition key_projection (state : key_state) : (key -> Prop) * list key :=
  (fun request => L.In request (FSet.data state.(key_seen)), state.(key_tasks)).

Lemma key_step_progress (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (allowed : fset key) (state : key_state) (state' : key_state)
  (STEP : key_step action goto allowed state = inl state')
  : SN.lexicographic (SN.finite_growth (FSet.data allowed)) (fun _ => @strict_suffix key) (key_projection state) (key_projection state').
Proof.
  destruct state as [cache seen tasks log]. destruct tasks as [ | request tasks]; [discriminate | ].
  unfold key_step in STEP. cbn [key_cache key_seen key_tasks key_log] in STEP.
  destruct (compact_lookup cache request) as [result | ] eqn: LOOKUP.
  - inv STEP. eapply SN.lexicographic_second; [reflexivity | ].
    eapply strict_suffix_intro with (prefix := [request]); [discriminate | reflexivity].
  - destruct (FS.mem request seen) eqn: SEEN.
    + destruct (key_dependency action goto cache request) as [request' | result] eqn: DEPENDENCY.
      * destruct (FS.mem request' allowed && negb (FS.mem request' seen)) eqn: FRESH; [ | discriminate].
        inv STEP. eapply SN.lexicographic_first. eapply generation_fresh.
        { rewrite andb_true_iff in FRESH. exact (proj1 FRESH). }
        { rewrite andb_true_iff in FRESH. rewrite <- negb_true_iff. exact (proj2 FRESH). }
      * inv STEP. eapply SN.lexicographic_second; [reflexivity | ].
        eapply strict_suffix_intro with (prefix := [request]); [discriminate | reflexivity].
    + destruct (FS.mem request allowed) eqn: ALLOWED; [ | discriminate].
      inv STEP. eapply SN.lexicographic_first. eapply generation_fresh; [exact ALLOWED | exact SEEN].
Defined.

Lemma key_step_hasSN (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (allowed : fset key)
  : SN.hasSN (SN.step_relation (key_step action goto allowed)).
Proof.
  eapply SN.inverse_image_hasSN with (f := key_projection).
  - eapply key_step_progress.
  - eapply SN.lexicographic_hasSN.
    + intros p. eapply SN.strict_suffix_hasSN.
    + eapply @SN.finite_growth_hasSN with (A_hasEqDec := sum_hasEqDec N.eq_dec (pair_hasEqdec N.eq_dec N.eq_dec)).
Defined.

Definition key_initial (roots : list key) : key_state :=
  mk_key_state empty_summary_cache FS.empty roots [].

Definition key_lookahead (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (allowed : fset key) (roots : list key) (t : T_aug T) : option (T_aug T * list key) :=
  let state := key_initial roots in
  fmap (fun requests => (t, requests)) (SN.run (key_step action goto allowed) state (SN.sn_intro_generator 20 (key_step_hasSN action goto allowed) state)).

Definition compact_termination_plan_raw_with (action : T_aug T -> BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) : list (T_aug T) -> option (list (T_aug T * list key)) :=
  let HACK go := go (generation_goto_requests P) in
  HACK $ fun requests =>
    let allowed := generation_allowed P requests in
    let roots := L.map summary_request_key (generation_roots requests) in
    traverse (fun t => key_lookahead (action t) goto allowed roots t).

Definition compact_termination_plan_raw : option (list (T_aug T * list key)) :=
  compact_termination_plan_raw_with (fun t => fun q => action_at P (N.to_nat q) t) (fun q => fun A => N.of_nat (goto_at P (N.to_nat q) A)) (generation_lookaheads P).

End COMPACT_SUMMARY.

#[global] Arguments key_state : clear implicits.

Section COMPACT_CHECK.

Context {N : Type} {T : Type}.

#[local] Abbreviation key := (BinNums.N + BinNums.N * BinNums.N)%type.

Definition compact_infer (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (cache : summary_cache N) (request : key) : option (head_result N) :=
  match request with
  | inl q =>
    match action q with
    | Some (Reduce A []) => compact_lookup cache (inr (q, goto q A))
    | Some (Reduce A (_ :: omega)) => Some (HeadPop (length omega) A)
    | _ => Some HeadStop
    end
  | inr (q, q') =>
    match FPM.lookup q' cache.(cached_heads) with
    | Some HeadStop => Some HeadStop
    | Some (HeadPop 0 A) => compact_lookup cache (inr (q, goto q A))
    | Some (HeadPop (S n) A) => Some (HeadPop n A)
    | None => None
    end
  end.

Definition compact_check (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (cache : summary_cache N) (request : key) : option (summary_cache N) :=
  fmap (key_store cache request) (compact_infer action goto cache request).

Fixpoint compact_checks (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (requests : list key) (cache : summary_cache N) : option (summary_cache N) :=
  match requests with
  | [] => Some cache
  | request :: requests' => maybe None (compact_checks action goto requests') (compact_check action goto cache request)
  end.

Definition compact_covers (keys : list (BinNums.N * BinNums.N)) (cache : summary_cache N) : bool :=
  match lookup_head cache 0 with
  | Some HeadStop => L.forallb (fun key => B.isSome (compact_lookup cache (inr key))) keys
  | _ => false
  end.

Definition compact_check_termination (action : BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (keys : list (BinNums.N * BinNums.N)) (requests : list key) : bool :=
  maybe false (compact_covers keys) (compact_checks action goto requests empty_summary_cache).

Definition compact_check_parser {T_hasEqDec : hasEqDec T} (action : T_aug T -> BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (keys : list (BinNums.N * BinNums.N)) (x : list (T_aug T)) (plan : list (T_aug T * list key)) : bool :=
  L.forallb (fun entry => compact_check_termination (action (fst entry)) goto keys (snd entry)) plan && L.forallb (fun t => L.existsb (fun entry => Prelude.eqb (fst entry) t) plan) x.

End COMPACT_CHECK.

Section COMPACT_SOUNDNESS.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Variable t : T_aug T.
Variable action : BinNums.N -> option (PGS.action N T).
Variable goto : BinNums.N -> N_aug N -> BinNums.N.
Hypothesis ACTION : forall q, action q = action_at P (N.to_nat q) t.
Hypothesis GOTO : forall q, forall A, goto q A = N.of_nat (goto_at P (N.to_nat q) A).

Lemma compact_lookup_chain_sound (cache : summary_cache N) (q : nat) (q' : nat) (result : head_result N)
  (VALID : summary_cache_valid P t cache)
  (FOUND : compact_lookup cache (inr (N.of_nat q, N.of_nat q')) = Some result)
  : chain_summary P t q q' result.
Proof.
  destruct VALID as [HEADS CHAINS]. unfold compact_lookup in FOUND.
  destruct (FPM.lookup (N.of_nat q') cache.(cached_heads)) as [[ | [ | n] A] | ] eqn: HEAD.
  - destruct (head_result_eq_dec HeadStop result) as [<- | NE].
    + eapply chain_summary_stop. eapply HEADS. exact HEAD.
    + exfalso. inv FOUND. contradiction.
  - eapply CHAINS. exact FOUND.
  - destruct (head_result_eq_dec (HeadPop n A) result) as [<- | NE].
    + eapply chain_summary_pop. eapply HEADS. exact HEAD.
    + exfalso. inv FOUND. contradiction.
  - eapply CHAINS. exact FOUND.
Defined.

Lemma compact_infer_sound (cache : summary_cache N) (request : BinNums.N + BinNums.N * BinNums.N) (result : head_result N)
  (VALID : summary_cache_valid P t cache)
  (FOUND : compact_infer action goto cache request = Some result)
  : match request with inl q => head_summary P t (N.to_nat q) result | inr (q, q') => chain_summary P t (N.to_nat q) (N.to_nat q') result end.
Proof.
  destruct request as [q | [q q']]; cbn [compact_infer] in FOUND |- *.
  - rewrite ACTION in FOUND.
    destruct (action_at P (N.to_nat q) t) as [[q' | A [ | X omega]] | ] eqn: ACTUAL.
    + destruct (head_result_eq_dec HeadStop result) as [<- | NE].
      * eapply head_summary_stop. intros A omega EQ. congruence.
      * exfalso. inv FOUND. contradiction.
    + eapply head_summary_push; [exact ACTUAL | ].
      eapply compact_lookup_chain_sound; [exact VALID | ].
      rewrite N2Nat.id. rewrite <- GOTO. exact FOUND.
    + destruct (head_result_eq_dec (HeadPop (length omega) A) result) as [<- | NE].
      * eapply head_summary_pop. exact ACTUAL.
      * exfalso. inv FOUND. contradiction.
    + destruct (head_result_eq_dec HeadStop result) as [<- | NE].
      * eapply head_summary_stop. intros A omega EQ. congruence.
      * exfalso. inv FOUND. contradiction.
  - destruct VALID as [HEADS CHAINS].
    destruct (FPM.lookup q' cache.(cached_heads)) as [[ | [ | n] A] | ] eqn: HEAD.
    + destruct (head_result_eq_dec HeadStop result) as [<- | NE].
      * eapply chain_summary_stop. eapply HEADS.
        unfold lookup_head. rewrite N2Nat.id. exact HEAD.
      * exfalso. inv FOUND. contradiction.
    + eapply chain_summary_next.
      * eapply HEADS. unfold lookup_head. rewrite N2Nat.id. exact HEAD.
      * eapply compact_lookup_chain_sound.
        { econs; [exact HEADS | exact CHAINS]. }
        rewrite N2Nat.id. rewrite <- GOTO. exact FOUND.
    + destruct (head_result_eq_dec (HeadPop n A) result) as [<- | NE].
      * eapply chain_summary_pop. eapply HEADS.
        unfold lookup_head. rewrite N2Nat.id. exact HEAD.
      * exfalso. inv FOUND. contradiction.
    + discriminate.
Defined.

Lemma compact_store_valid (cache : summary_cache N) (request : BinNums.N + BinNums.N * BinNums.N) (result : head_result N)
  (VALID : summary_cache_valid P t cache)
  (SUMMARY : match request with inl q => head_summary P t (N.to_nat q) result | inr (q, q') => chain_summary P t (N.to_nat q) (N.to_nat q') result end)
  : summary_cache_valid P t (key_store cache request result).
Proof.
  destruct VALID as [HEADS CHAINS]. destruct request as [q | [q q']]; econs.
  - intros q' result' LOOKUP. destruct (Nat.eq_dec q' (N.to_nat q)) as [-> | NE].
    + destruct (head_result_eq_dec result result') as [-> | NE].
      * exact SUMMARY.
      * exfalso. unfold lookup_head, key_store in LOOKUP. cbn [cached_heads cached_chains] in LOOKUP.
        rewrite N2Nat.id, FPM.lookup_insert_eq in LOOKUP. inv LOOKUP. contradiction.
    + eapply HEADS. unfold lookup_head, key_store in LOOKUP. cbn [cached_heads cached_chains] in LOOKUP.
      rewrite FPM.lookup_insert_ne_eq in LOOKUP; [exact LOOKUP | ].
      intros EQ. contradiction NE. rewrite <- EQ. now rewrite Nat2N.id.
  - exact CHAINS.
  - exact HEADS.
  - intros q'' q''' result' LOOKUP.
    destruct (Nat.eq_dec q'' (N.to_nat q)) as [-> | NE].
    + destruct (Nat.eq_dec q''' (N.to_nat q')) as [-> | NE].
      * destruct (head_result_eq_dec result result') as [-> | NE].
        { exact SUMMARY. }
        { exfalso. unfold lookup_chain, key_store in LOOKUP. cbn [cached_heads cached_chains] in LOOKUP.
          rewrite !N2Nat.id, FPM.lookup_insert_eq in LOOKUP. inv LOOKUP. contradiction.
        }
      * eapply CHAINS. unfold lookup_chain, key_store in LOOKUP. cbn [cached_heads cached_chains] in LOOKUP.
        rewrite FPM.lookup_insert_ne_eq in LOOKUP; [exact LOOKUP | ].
        intros EQ. injection EQ as EQ EQ'. contradiction NE.
        rewrite <- EQ'. now rewrite Nat2N.id.
    + eapply CHAINS. unfold lookup_chain, key_store in LOOKUP. cbn [cached_heads cached_chains] in LOOKUP.
      rewrite FPM.lookup_insert_ne_eq in LOOKUP; [exact LOOKUP | ].
      intros EQ. injection EQ as EQ EQ'. contradiction NE.
      rewrite <- EQ. now rewrite Nat2N.id.
Defined.

Lemma compact_check_sound (cache : summary_cache N) (request : BinNums.N + BinNums.N * BinNums.N) (cache' : summary_cache N)
  (VALID : summary_cache_valid P t cache)
  (CHECK : compact_check action goto cache request = Some cache')
  : summary_cache_valid P t cache'.
Proof.
  unfold compact_check in CHECK.
  destruct (compact_infer action goto cache request) as [result | ] eqn: INFER; [ | discriminate].
  inv CHECK. eapply compact_store_valid; [exact VALID | ].
  eapply compact_infer_sound; [exact VALID | exact INFER].
Defined.

Lemma compact_checks_sound (requests : list (BinNums.N + BinNums.N * BinNums.N)) (cache : summary_cache N) (cache' : summary_cache N)
  (VALID : summary_cache_valid P t cache)
  (CHECK : compact_checks action goto requests cache = Some cache')
  : summary_cache_valid P t cache'.
Proof.
  revert cache cache' VALID CHECK. induction requests as [ | request requests IH]; intros cache cache' VALID CHECK; simpl in CHECK.
  - inv CHECK. exact VALID.
  - destruct (compact_check action goto cache request) as [cache'' | ] eqn: ONE; [ | discriminate].
    eapply IH; [ | exact CHECK].
    eapply compact_check_sound; [exact VALID | exact ONE].
Defined.

Lemma compact_goto_key_member (q : nat) (row : list (N_aug N * nat)) (A : N_aug N) (q' : nat)
  (ROW : L.nth_error P.(goto_rows) q = Some row)
  (MEMBER : L.In (A, q') row)
  (NONZERO : q' ≠ 0)
  : L.In (N.of_nat q, N.of_nat q') (prepared_goto_keys P).
Proof.
  unfold prepared_goto_keys, B.dollar. rewrite L.in_concat.
  eexists. split.
  - eapply L.in_map. rewrite in_combine_seq. exact ROW.
  - rewrite L.in_mapMaybe_iff. exists (A, q'). split; [exact MEMBER | ].
    simpl. destruct (Nat.eqb q' 0) eqn: EQ; [ | reflexivity].
    rewrite Nat.eqb_eq in EQ. contradiction.
Qed.

Lemma compact_covers_sound (cache : summary_cache N)
  (VALID : summary_cache_valid P t cache)
  (COVERS : compact_covers (prepared_goto_keys P) cache = true)
  : lookahead_terminates P t.
Proof.
  unfold compact_covers in COVERS.
  destruct (lookup_head cache 0) as [[ | n A] | ] eqn: ZERO; try discriminate.
  assert (STOP : head_summary P t 0 HeadStop).
  { destruct VALID as [HEADS CHAINS]. eapply HEADS. exact ZERO. }
  intros q A. unfold goto_at, lookup_goto.
  destruct (L.nth_error P.(goto_rows) q) as [row | ] eqn: ROW; simpl.
  - destruct (L.find (fun cell => Prelude.eqb (fst cell) A) row) as [[A' q'] | ] eqn: CELL; simpl.
    + destruct (Nat.eq_dec q' 0) as [-> | NONZERO].
      * exists HeadStop. eapply chain_summary_stop. exact STOP.
      * destruct (compact_lookup cache (inr (N.of_nat q, N.of_nat q'))) as [result | ] eqn: LOOKUP.
        { exists result. eapply compact_lookup_chain_sound; [exact VALID | exact LOOKUP]. }
        { exfalso. rewrite L.forallb_forall in COVERS.
          obtain [MEMBER _] with CELL by L.find_some.
          obtain KEY with ROW MEMBER NONZERO by compact_goto_key_member.
          obtain COVERED with KEY by COVERS. rewrite LOOKUP in COVERED. discriminate.
        }
    + exists HeadStop. eapply chain_summary_stop. exact STOP.
  - exists HeadStop. eapply chain_summary_stop. exact STOP.
Defined.

Theorem compact_check_termination_sound (requests : list (BinNums.N + BinNums.N * BinNums.N))
  (CHECK : compact_check_termination action goto (prepared_goto_keys P) requests = true)
  : lookahead_terminates P t.
Proof.
  unfold compact_check_termination in CHECK.
  destruct (compact_checks action goto requests empty_summary_cache) as [cache | ] eqn: SUMMARIES; [ | discriminate].
  eapply compact_covers_sound; [ | exact CHECK].
  eapply compact_checks_sound; [eapply empty_summary_cache_valid | exact SUMMARIES].
Defined.

End COMPACT_SOUNDNESS.

Section COMPACT_PARSER_SOUNDNESS.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Variable action : T_aug T -> BinNums.N -> option (PGS.action N T).
Variable goto : BinNums.N -> N_aug N -> BinNums.N.
Hypothesis ACTION : forall t, forall q, action t q = action_at P (N.to_nat q) t.
Hypothesis GOTO : forall q, forall A, goto q A = N.of_nat (goto_at P (N.to_nat q) A).

Theorem compact_check_parser_sound (plan : list (T_aug T * list (BinNums.N + BinNums.N * BinNums.N)))
  (CHECK : compact_check_parser action goto (prepared_goto_keys P) (generation_lookaheads P) plan = true)
  : termination_condition P.
Proof.
  intros t. destruct (L.find (fun entry => Prelude.eqb (fst entry) t) plan) as [[t' requests] | ] eqn: FIND.
  - destruct (T_aug_hasEqDec T_hasEqDec t' t) as [-> | NE].
    + eapply compact_check_termination_sound with (requests := requests); [eapply ACTION | eapply GOTO | ].
      unfold compact_check_parser in CHECK. rewrite andb_true_iff in CHECK.
      destruct CHECK as [VALID COVERS]. rewrite L.forallb_forall in VALID.
      obtain [MEMBER _] with FIND by L.find_some. obtain CERTIFICATE with MEMBER by VALID.
      exact CERTIFICATE.
    + exfalso. obtain [_ EQ] with FIND by L.find_some.
      simpl in EQ. rewrite eqb_eq in EQ. contradiction.
  - intros q A. exists HeadStop. eapply chain_summary_stop. eapply head_summary_stop.
    intros A' omega REDUCE.
    assert (ABSENT : forall q', action_at P q' t = None).
    { intros q'. unfold action_at, lookup_action.
      destruct (L.nth_error P.(action_rows) q') as [row | ] eqn: ROW; simpl; [ | reflexivity].
      destruct (L.find (fun cell => Prelude.eqb (fst cell) t) row) as [[t' a] | ] eqn: CELL; simpl; [ | reflexivity].
      exfalso. obtain [MEMBER EQ] with CELL by L.find_some.
      simpl in EQ. rewrite eqb_eq in EQ. subst t'.
      unfold compact_check_parser in CHECK. rewrite andb_true_iff in CHECK.
      destruct CHECK as [VALID COVERS]. rewrite generation_lookaheads_forallb, L.forallb_forall in COVERS.
      assert (ROW_IN : L.In row P.(action_rows)).
      { eapply L.nth_error_In. exact ROW. }
      obtain ROW_COVER with ROW_IN by COVERS. rewrite L.forallb_forall in ROW_COVER.
      obtain KEY_COVER with MEMBER by ROW_COVER. simpl in KEY_COVER.
      rewrite L.existsb_exists in KEY_COVER. destruct KEY_COVER as (entry & ENTRY & EQ).
      obtain NONE with FIND ENTRY by L.find_none. congruence.
    }
    rewrite ABSENT in REDUCE. discriminate.
Defined.

End COMPACT_PARSER_SOUNDNESS.

Section CHECKED_GENERATION.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition check : list (T_aug T * list (BinNums.N + BinNums.N * BinNums.N)) -> bool :=
  let action := indexed_action P in
  let goto := indexed_goto P in
  let keys := prepared_goto_keys P in
  let x := generation_lookaheads P in
  compact_check_parser action goto keys x.

Theorem check_sound (plan : list (T_aug T * list (BinNums.N + BinNums.N * BinNums.N)))
  (CHECK : check plan = true)
  : termination_condition P.
Proof.
  eapply compact_check_parser_sound; [eapply indexed_action_spec | eapply indexed_goto_spec | exact CHECK].
Defined.

Definition generate_checked : option { plan : list (T_aug T * list (BinNums.N + BinNums.N * BinNums.N)) | check plan = true } := do
  let action := indexed_action P;
  let goto := indexed_goto P;
  let keys := prepared_goto_keys P;
  let x := generation_lookaheads P;
  'plan <- compact_termination_plan_raw_with P action goto x;
  match compact_check_parser action goto keys x plan as checked return compact_check_parser action goto keys x plan = checked -> option { plan' : list (T_aug T * list (BinNums.N + BinNums.N * BinNums.N)) | check plan' = true } with
  | true => fun CHECK => ret (@exist _ _ plan CHECK)
  | false => fun _ => None
  end eq_refl.

End CHECKED_GENERATION.

End Compact.

Section RUNNER.

Context {N : Type} {T : Type}.

Variant ParseError : Type :=
  | UnexpectedToken (q : nat) (t : T_aug T)
  | StackUnderflow (q : nat) (A : N_aug N)
  | InvalidGoto (q : nat) (A : N_aug N)
  | InvalidAcceptance (q : nat).

#[projections(primitive)]
Record RunState' (Q : Type) : Type :=
  mk_run_state
  { runner_state : Q
  ; runner_stack : list (Q * raw_parse_tree N T)
  ; runner_input : list T
  } as state.

#[local] Arguments mk_run_state {Q} _ _ _.
#[local] Arguments runner_state {Q} _.
#[local] Arguments runner_stack {Q} _.
#[local] Arguments runner_input {Q} _.

Definition RunState : Type :=
  RunState' nat.

Section POP_COUNT.

Context {Q : Type}.

(** Each stack entry stores the state before its tree was pushed. Children
    are accumulated in grammar order while the stack is popped once. *)
Fixpoint pop_count (arity : nat) (q : Q) (stack : list (Q * raw_parse_tree N T)) (taus : list (raw_parse_tree N T)) : option (Q * list (raw_parse_tree N T) * list (Q * raw_parse_tree N T)) :=
  match arity with
  | O => Some (q, taus, stack)
  | S arity' =>
    match stack with
    | [] => None
    | (q', tau) :: stack' => pop_count arity' q' stack' (tau :: taus)
    end
  end.

End POP_COUNT.

Definition pop_trees (omega : list (N_aug N + T_aug T)) : nat -> list (nat * raw_parse_tree N T) -> list (raw_parse_tree N T) -> option (nat * list (raw_parse_tree N T) * list (nat * raw_parse_tree N T)) :=
  pop_count (length omega).

Definition erase_run_state (state : RunState) : list T * list nat :=
  (state.(runner_input), state.(runner_state) :: map fst state.(runner_stack)).

Lemma pop_trees_states (omega : list (N_aug N + T_aug T)) (q : nat) (stack : list (nat * raw_parse_tree N T)) (taus : list (raw_parse_tree N T)) (q' : nat) (taus' : list (raw_parse_tree N T)) (stack' : list (nat * raw_parse_tree N T))
  (POP : pop_trees omega q stack taus = Some (q', taus', stack'))
  : L.skipn (length omega) (q :: map fst stack) = q' :: map fst stack'.
Proof.
  revert q stack taus POP. induction omega as [ | X omega IH]; intros q stack taus POP; simpl in *.
  - now inv POP.
  - destruct stack as [ | [q'' tau] stack]; [discriminate | ].
    eapply IH. exact POP.
Defined.

Definition run_step_using {Q : Type} {Q' : Type} {A : Type} (SHIFT : Q' -> Q) (STATE : Q -> nat) (ZERO : Q -> bool) (LHS : A -> N_aug N) (ACTION : Q -> T_aug T -> option (ActionCode Q' A)) (GOTO : Q -> A -> Q) (state : RunState' Q) : RunState' Q + (ParseError + raw_parse_tree N T) :=
  match ACTION state.(runner_state) (input_lookahead state.(runner_input)) with
  | None => inr (inl (UnexpectedToken (STATE state.(runner_state)) (input_lookahead state.(runner_input))))
  | Some (inl q') =>
    match state.(runner_input) with
    | [] =>
      match state.(runner_stack) with
      | [(_, tau)] => inr (inr tau)
      | _ => inr (inl (InvalidAcceptance (STATE state.(runner_state))))
      end
    | t :: x => inl (mk_run_state (SHIFT q') ((state.(runner_state), PtLeaf (of_T t)) :: state.(runner_stack)) x)
    end
  | Some (inr (A, arity)) =>
    match pop_count arity state.(runner_state) state.(runner_stack) [] with
    | None => inr (inl (StackUnderflow (STATE state.(runner_state)) (LHS A)))
    | Some (q', taus, stack') =>
      let q'' := GOTO q' A in
      if ZERO q'' then inr (inl (InvalidGoto (STATE q') (LHS A))) else inl (mk_run_state q'' ((q', PtNode (LHS A) taus) :: stack') state.(runner_input))
    end
  end.

Context (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition run_step : RunState -> RunState + (ParseError + raw_parse_tree N T) :=
  run_step_using id id (fun (q : nat) => Nat.eqb q 0) id (fun (q : nat) => fun (t : T_aug T) => option_map (encode_action id id) (action_at P q t)) (goto_at P).

Lemma run_step_control (state : RunState) (state' : RunState)
  (STEP : run_step state = inl state')
  : control_step P (erase_run_state state) (erase_run_state state').
Proof.
  destruct state as [q stack x]. unfold run_step, run_step_using, id in STEP. simpl in STEP.
  destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ] eqn: ACTION; simpl in *; [ | | discriminate].
  - destruct x as [ | t x].
    + destruct stack as [ | [q'' tau] stack]; [discriminate | ].
      destruct stack; discriminate.
    + inv STEP. eapply control_step_shift. exact ACTION.
  - fold (pop_trees omega q stack []) in *. destruct (pop_trees omega q stack []) as [[[q' taus] stack'] | ] eqn: POP; [ | discriminate].
    destruct (Nat.eqb (goto_at P q' A) 0); [discriminate | ].
    inv STEP. eapply control_step_reduce. econs. simpl. rewrite ACTION.
    unfold pop_goto. rewrite pop_trees_states with (taus := []) (q' := q') (taus' := taus) (stack' := stack') by exact POP.
    reflexivity.
Defined.

Lemma run_step_hasSN
  (TERMINATES : termination_condition P)
  : SN.hasSN (SN.step_relation run_step).
Proof.
  eapply control_refinement_hasSN with (P := P) (erase := erase_run_state); [exact TERMINATES | ].
  intros state state' STEP. eapply run_step_control. exact STEP.
Defined.

Definition run_initial : list T -> RunState :=
  mk_run_state P.(start_state) [].

Definition initial_termination : Prop :=
  forall x, SN.sn (SN.step_relation run_step) (run_initial x).

Corollary initial_termination_of_condition
  (TERMINATES : termination_condition P)
  : initial_termination.
Proof.
  intros x. eapply run_step_hasSN. exact TERMINATES.
Defined.

(** Constructor expansion postpones normalization of the accessibility proof.
    Its fallback is [run_step_hasSN], so there is no step limit. *)
Definition run_with_termination (TERMINATES : termination_condition P) (x : list T) : ParseError + raw_parse_tree N T :=
  SN.run run_step (run_initial x) (SN.sn_intro_generator 50 (run_step_hasSN TERMINATES) (run_initial x)).

Corollary run_with_termination_normal (TERMINATES : termination_condition P) (x : list T) (NORMAL : SN.sn (SN.step_relation run_step) (run_initial x))
  : run_with_termination TERMINATES x = SN.run run_step (run_initial x) NORMAL.
Proof.
  eapply SN.run_pirrel.
Qed.

Corollary run_with_termination_spec (TERMINATES : termination_condition P) (x : list T) (result : ParseError + raw_parse_tree N T)
  : run_with_termination TERMINATES x = result <-> SN.evaluates run_step (run_initial x) result.
Proof.
  now setoid_rewrite SN.run_spec.
Qed.

Corollary run_with_termination_pirrel (TERMINATES : termination_condition P) (TERMINATES' : termination_condition P) (x : list T)
  : run_with_termination TERMINATES x = run_with_termination TERMINATES' x.
Proof.
  eapply SN.run_pirrel.
Qed.

End RUNNER.

#[global] Arguments ParseError : clear implicits.
#[global] Arguments RunState' : clear implicits.
#[global] Arguments RunState : clear implicits.

#[global] Arguments mk_run_state {N} {T} {Q} _ _ _.
#[global] Arguments runner_state {N} {T} {Q} _.
#[global] Arguments runner_stack {N} {T} {Q} _.
#[global] Arguments runner_input {N} {T} {Q} _.

Section EXACT_CONTROL.

Context {N : Type} {T : Type}.

Definition erase_run_result : ParseError N T + raw_parse_tree N T -> ParseError N T + unit :=
  fmap (fun _ => tt).

Definition erase_run_observation : RunState N T + (ParseError N T + raw_parse_tree N T) -> (list T * list nat) + (ParseError N T + unit) :=
  either (fun state => inl (erase_run_state state)) (fun result => inr (erase_run_result result)).

Lemma pop_trees_erased (omega : list (N_aug N + T_aug T)) (q : nat) (stack : list (nat * raw_parse_tree N T)) (taus : list (raw_parse_tree N T))
  : maybe [] (fun '(q', _, stack') => q' :: map fst stack') (pop_trees omega q stack taus) = L.skipn (length omega) (q :: map fst stack).
Proof.
  revert q stack taus. induction omega as [ | X omega IH]; intros q stack taus; simpl.
  - reflexivity.
  - destruct stack as [ | [q' tau] stack]; simpl.
    + now rewrite L.skipn_nil.
    + eapply IH.
Defined.

Context (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

(** The current state is the first stack entry. An empty state stack cannot
    arise by erasing a RunState and is assigned a terminal outcome. *)
Definition erased_step (state : list T * list nat) : (list T * list nat) + (ParseError N T + unit) :=
  let '(x, stack) := state in
  match stack with
  | [] => inr (inl (InvalidAcceptance 0))
  | q :: rest =>
    match action_at P q (input_lookahead x) with
    | None => inr (inl (UnexpectedToken q (input_lookahead x)))
    | Some (Shift q') =>
      match x with
      | [] =>
        match rest with
        | [_] => inr (inr tt)
        | _ => inr (inl (InvalidAcceptance q))
        end
      | t :: x' => inl (x', q' :: q :: rest)
      end
    | Some (Reduce A omega) =>
      match L.skipn (length omega) stack with
      | [] => inr (inl (StackUnderflow q A))
      | q' :: rest' =>
        let q'' := goto_at P q' A in
        if Nat.eqb q'' 0 then inr (inl (InvalidGoto q' A)) else inl (x, q'' :: q' :: rest')
      end
    end
  end.

Lemma run_step_erased (state : RunState N T)
  : erased_step (erase_run_state state) = erase_run_observation (run_step P state).
Proof.
  destruct state as [q stack x]. unfold erased_step, erase_run_state, run_step, run_step_using, id. simpl.
  destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ] eqn: ACTION; simpl in *.
  - destruct x as [ | t x]; simpl.
    + destruct stack as [ | [q'' tau] stack]; [reflexivity | ].
      destruct stack; reflexivity.
    + reflexivity.
  - rewrite <- pop_trees_erased with (q := q) (stack := stack) (taus := []).
    fold (pop_trees omega q stack []) in *. destruct (pop_trees omega q stack []) as [[[q' taus] stack'] | ]; simpl.
    + destruct (Nat.eqb (goto_at P q' A) 0); reflexivity.
    + reflexivity.
  - reflexivity.
Defined.

Definition erased_initial (x : list T) : list T * list nat :=
  (x, [P.(start_state)]).

Corollary erase_run_initial (x : list T)
  : erase_run_state (run_initial P x) = erased_initial x.
Proof.
  reflexivity.
Qed.

Corollary erase_run_state_nonempty (state : RunState N T)
  : snd (erase_run_state state) ≠ [].
Proof.
  discriminate.
Qed.

Lemma erased_step_nonempty (state : list T * list nat) (state' : list T * list nat)
  (STEP : erased_step state = inl state')
  : snd state' ≠ [].
Proof.
  destruct state as [x [ | q stack]]; [discriminate | ].
  unfold erased_step in STEP.
  destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ]; [ | | discriminate].
  - destruct x as [ | t x].
    + destruct stack as [ | q'' stack]; [discriminate | ].
      destruct stack; discriminate.
    + injection STEP as <-. discriminate.
  - destruct (L.skipn (length omega) (q :: stack)) as [ | q' stack']; [discriminate | ].
    destruct (Nat.eqb (goto_at P q' A) 0); [discriminate | ].
    injection STEP as <-. discriminate.
Qed.

Corollary run_step_erased_next (state : RunState N T) (state' : RunState N T)
  (STEP : run_step P state = inl state')
  : erased_step (erase_run_state state) = inl (erase_run_state state').
Proof.
  rewrite run_step_erased, STEP. reflexivity.
Defined.

Lemma erased_step_lift (state : RunState N T) (state' : list T * list nat)
  (STEP : erased_step (erase_run_state state) = inl state')
  : exists state'', run_step P state = inl state'' /\ erase_run_state state'' = state'.
Proof.
  rewrite run_step_erased in STEP.
  destruct (run_step P state) as [state'' | [error | tau]]; simpl in STEP; try discriminate.
  injection STEP as <-. exists state''. split; reflexivity.
Defined.

Lemma erased_step_next_iff (state : RunState N T) (state' : list T * list nat)
  : erased_step (erase_run_state state) = inl state' <-> (exists state'', run_step P state = inl state'' /\ erase_run_state state'' = state').
Proof.
  split.
  - eapply erased_step_lift.
  - intros (state'' & STEP & <-). now eapply run_step_erased_next.
Qed.

Lemma erased_step_failure_iff (state : RunState N T) (error : ParseError N T)
  : erased_step (erase_run_state state) = inr (inl error) <-> run_step P state = inr (inl error).
Proof.
  rewrite run_step_erased. destruct (run_step P state) as [state' | [error' | tau]]; simpl; split; intros EQ; try discriminate.
  - now injection EQ as ->.
  - now injection EQ as ->.
Qed.

Lemma erased_step_accept_iff (state : RunState N T)
  : erased_step (erase_run_state state) = inr (inr tt) <-> (exists tau, run_step P state = inr (inr tau)).
Proof.
  rewrite run_step_erased. destruct (run_step P state) as [state' | [error | tau]]; simpl; split.
  - discriminate.
  - intros (tau & EQ). discriminate.
  - discriminate.
  - intros (tau & EQ). discriminate.
  - intros _. now exists tau.
  - intros _. reflexivity.
Qed.

Lemma erased_step_sn (state : RunState N T)
  (NORMAL : SN.sn (SN.step_relation erased_step) (erase_run_state state))
  : SN.sn (SN.step_relation (run_step P)) state.
Proof.
  eapply SN.inverse_image_sn with (R' := SN.step_relation erased_step) (f := erase_run_state).
  - intros state' state'' STEP. now eapply run_step_erased_next.
  - exact NORMAL.
Defined.

Lemma run_step_erased_sn (state : RunState N T)
  (NORMAL : SN.sn (SN.step_relation (run_step P)) state)
  : SN.sn (SN.step_relation erased_step) (erase_run_state state).
Proof.
  induction NORMAL as [state NEXT IH]. econs. intros state' STEP.
  obtain (state'' & STEP' & <-) with STEP by erased_step_lift.
  eapply IH. exact STEP'.
Defined.

Corollary erased_step_sn_iff (state : RunState N T)
  : SN.sn (SN.step_relation erased_step) (erase_run_state state) <-> SN.sn (SN.step_relation (run_step P)) state.
Proof.
  split; [eapply erased_step_sn | eapply run_step_erased_sn].
Qed.

End EXACT_CONTROL.

Section PARSER_PUSHDOWN.

Context {N : Type} {T : Type}.

Variant parser_phase : Type :=
  | PdsPrefix
  | PdsFrozen.

Variant parser_control : Type :=
  | PdsChoose
  | PdsReady (phase : parser_phase) (t : T_aug T)
  | PdsPop (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list unit).

Definition parser_pop_shape : list (N_aug N + T_aug T) -> list unit :=
  map (fun _ => tt).

Context (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[global]
Instance parser_phase_hasEqDec : hasEqDec parser_phase.
Proof.
  red. decide equality.
Defined.

#[global]
Instance parser_control_hasEqDec : hasEqDec parser_control.
Proof.
  pose proof parser_phase_hasEqDec as PHASE.
  pose proof (T_aug_hasEqDec T_hasEqDec) as TOKEN.
  pose proof (N_aug_hasEqDec N_hasEqDec) as NONTERMINAL.
  pose proof (list_hasEqDec unit_hasEqDec) as SYMBOLS.
  red in PHASE, TOKEN, NONTERMINAL, SYMBOLS |- *. decide equality.
Defined.

Definition parser_tokens : list (T_aug T) :=
  dedup (EOF :: generation_lookaheads P).

Definition parser_states : list nat :=
  let HACK go := dedup (P.(start_state) :: L.seq 0 (length P.(action_rows)) ++ L.seq 0 (length P.(goto_rows)) ++ L.concat (L.map (L.mapMaybe go) P.(action_rows)) ++ L.concat (L.map (L.map snd) P.(goto_rows))) in
  HACK $ fun cell : T_aug T * option (action N T) =>
  match snd cell with
  | Some (Shift q) => Some q
  | _ => None
  end.

Definition parser_reductions : list (T_aug T * (N_aug N * list (N_aug N + T_aug T))) :=
  let HACK go := dedup (L.concat (L.map (L.mapMaybe go) P.(action_rows))) in
  HACK $ fun cell =>
    match snd cell with
    | Some (Reduce A omega) => Some (fst cell, (A, omega))
    | _ => None
    end.

Definition parser_nonterminals : list (N_aug N) :=
  L.concat (L.map (L.map fst) P.(goto_rows)).

Definition parser_freeze_rules (phase : parser_phase) (t : T_aug T) (q : nat) : list (Pushdown.rule parser_control nat) :=
  match phase with
  | PdsPrefix => [Pushdown.Replace (PdsReady PdsPrefix t) q (PdsReady PdsFrozen t) q]
  | PdsFrozen => []
  end.

Definition parser_action_rules (phase : parser_phase) (t : T_aug T) (q : nat) : list (Pushdown.rule parser_control nat) :=
  match action_at P q t with
  | Some (Shift q') =>
    match phase, t with
    | PdsPrefix, of_T _ => [Pushdown.Push (PdsReady PdsPrefix t) q PdsChoose q' q]
    | _, _ => []
    end
  | Some (Reduce A []) =>
    let q' := goto_at P q A in
    if Nat.eqb q' 0 then [] else [Pushdown.Push (PdsReady phase t) q (PdsReady phase t) q' q]
  | Some (Reduce A (_ :: omega)) => [Pushdown.Pop (PdsReady phase t) q (PdsPop phase t A (parser_pop_shape omega))]
  | None => []
  end.

Definition parser_ready_rules (ts : list (T_aug T)) (phase : parser_phase) (t : T_aug T) (q : nat) : list (Pushdown.rule parser_control nat) :=
  parser_freeze_rules phase t q ++ parser_action_rules phase t q.

Fixpoint parser_pop_rules (qs : list nat) (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T)) : list (Pushdown.rule parser_control nat) :=
  match omega with
  | [] =>
    let HACK go := L.mapMaybe go qs in
    HACK $ fun q =>
      let q' := goto_at P q A in
      if Nat.eqb q' 0 then None else Some (Pushdown.Push (PdsPop phase t A []) q (PdsReady phase t) q' q)
  | _ :: omega' => L.map (fun q => Pushdown.Pop (PdsPop phase t A (parser_pop_shape omega)) q (PdsPop phase t A (parser_pop_shape omega'))) qs ++ parser_pop_rules qs phase t A omega'
  end.

Definition parser_pushdown : list (Pushdown.rule parser_control nat) :=
  let HACK go := go parser_states parser_tokens parser_reductions in
  HACK $ fun qs => fun ts => fun reductions =>
    L.flat_map (fun q => L.map (fun t => Pushdown.Replace PdsChoose q (PdsReady PdsPrefix t) q) ts) qs ++ L.flat_map (fun phase => L.flat_map (fun t => L.flat_map (parser_ready_rules ts phase t) qs) ts) [PdsPrefix; PdsFrozen] ++ L.flat_map (fun phase => L.flat_map (fun '(t, (A, omega)) => parser_pop_rules qs phase t A omega) reductions) [PdsPrefix; PdsFrozen].

Inductive parser_microstep : option T -> (parser_control * list nat) -> (parser_control * list nat) -> Prop :=
  | parser_choose (t : T_aug T) (q : nat) (stack : list nat)
    (TOKEN : L.In t parser_tokens)
    : parser_microstep None (PdsChoose, q :: stack) (PdsReady PdsPrefix t, q :: stack)
  | parser_freeze (t : T_aug T) (q : nat) (stack : list nat)
    : parser_microstep None (PdsReady PdsPrefix t, q :: stack) (PdsReady PdsFrozen t, q :: stack)
  | parser_shift (t : T) (q : nat) (q' : nat) (stack : list nat)
    (ACTION : action_at P q (of_T t) = Some (Shift q'))
    : parser_microstep (Some t) (PdsReady PdsPrefix (of_T t), q :: stack) (PdsChoose, q' :: q :: stack)
  | parser_empty_reduce (phase : parser_phase) (t : T_aug T) (q : nat) (A : N_aug N) (stack : list nat)
    (ACTION : action_at P q t = Some (Reduce A []))
    (NONZERO : goto_at P q A ≠ 0)
    : parser_microstep None (PdsReady phase t, q :: stack) (PdsReady phase t, goto_at P q A :: q :: stack)
  | parser_begin_reduce (phase : parser_phase) (t : T_aug T) (q : nat) (A : N_aug N) (X : N_aug N + T_aug T) (omega : list (N_aug N + T_aug T)) (stack : list nat)
    (ACTION : action_at P q t = Some (Reduce A (X :: omega)))
    : parser_microstep None (PdsReady phase t, q :: stack) (PdsPop phase t A (parser_pop_shape omega), stack)
  | parser_pop (phase : parser_phase) (t : T_aug T) (q : nat) (A : N_aug N) (X : unit) (omega : list unit) (stack : list nat)
    : parser_microstep None (PdsPop phase t A (X :: omega), q :: stack) (PdsPop phase t A omega, stack)
  | parser_finish_reduce (phase : parser_phase) (t : T_aug T) (q : nat) (A : N_aug N) (stack : list nat)
    (NONZERO : goto_at P q A ≠ 0)
    : parser_microstep None (PdsPop phase t A [], q :: stack) (PdsReady phase t, goto_at P q A :: q :: stack).

Variant parser_rule_valid (rho : Pushdown.rule parser_control nat) : Prop :=
  | parser_rule_valid_intro
    (SIMULATE : forall stack, match rho with Pushdown.Pop control q control' => exists label, parser_microstep label (control, q :: stack) (control', stack) | Pushdown.Replace control q control' q' => exists label, parser_microstep label (control, q :: stack) (control', q' :: stack) | Pushdown.Push control q control' q' q'' => exists label, parser_microstep label (control, q :: stack) (control', q' :: q'' :: stack) end).

Lemma parser_action_cell (q : nat) (t : T_aug T) (a : action N T)
  (ACTION : action_at P q t = Some a)
  : exists row, L.nth_error P.(action_rows) q = Some row /\ L.In (t, Some a) row.
Proof.
  unfold action_at, lookup_action in ACTION.
  destruct (L.nth_error P.(action_rows) q) as [row | ] eqn: ROW; [ | discriminate].
  simpl in ACTION. destruct (L.find (fun cell => Prelude.eqb (fst cell) t) row) as [[t' a'] | ] eqn: FIND; [ | discriminate].
  simpl in ACTION. subst a'.
  obtain [MEMBER SAME] with FIND by L.find_some. simpl in SAME. rewrite eqb_eq in SAME. subst t'.
  exists row. split; [reflexivity | exact MEMBER].
Qed.

Lemma parser_tokens_action (q : nat) (t : T_aug T) (a : action N T)
  (ACTION : action_at P q t = Some a)
  : L.In t parser_tokens.
Proof.
  obtain (row & ROW & MEMBER) with ACTION by parser_action_cell.
  unfold parser_tokens. rewrite in_dedup_iff. right.
  rewrite generation_lookaheads_member, L.in_concat. exists (L.map fst row). split.
  - eapply L.in_map. eapply L.nth_error_In. exact ROW.
  - change (L.In (fst (t, Some a)) (L.map fst row)). now eapply L.in_map.
Qed.

Corollary parser_tokens_EOF
  : L.In EOF parser_tokens.
Proof.
  unfold parser_tokens. rewrite in_dedup_iff. now left.
Qed.

Lemma parser_reductions_action (q : nat) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T))
  (ACTION : action_at P q t = Some (Reduce A omega))
  : L.In (t, (A, omega)) parser_reductions.
Proof.
  obtain (row & ROW & MEMBER) with ACTION by parser_action_cell.
  unfold parser_reductions, B.dollar. rewrite in_dedup_iff, L.in_concat.
  eexists. split.
  - eapply L.in_map. eapply L.nth_error_In. exact ROW.
  - rewrite L.in_mapMaybe_iff. exists (t, Some (Reduce A omega)). split; [exact MEMBER | reflexivity].
Qed.

Corollary parser_states_start
  : L.In P.(start_state) parser_states.
Proof.
  unfold parser_states, B.dollar. rewrite in_dedup_iff. now left.
Qed.

Lemma parser_states_action (q : nat) (t : T_aug T) (a : action N T)
  (ACTION : action_at P q t = Some a)
  : L.In q parser_states.
Proof.
  obtain (row & ROW & MEMBER) with ACTION by parser_action_cell.
  unfold parser_states, B.dollar. rewrite in_dedup_iff. right. rewrite L.in_app_iff. left.
  rewrite L.in_seq. split; [lia | ]. setoid_rewrite <- L.nth_error_Some. rewrite ROW. discriminate.
Qed.

Lemma parser_states_shift (q : nat) (t : T_aug T) (q' : nat)
  (ACTION : action_at P q t = Some (Shift q'))
  : L.In q' parser_states.
Proof.
  obtain (row & ROW & MEMBER) with ACTION by parser_action_cell.
  unfold parser_states, B.dollar. rewrite in_dedup_iff. right. rewrite !L.in_app_iff. right. right. left.
  rewrite L.in_concat. eexists. split.
  - eapply L.in_map. eapply L.nth_error_In. exact ROW.
  - rewrite L.in_mapMaybe_iff. exists (t, Some (Shift q')). split; [exact MEMBER | reflexivity].
Qed.

Lemma parser_states_goto (q : nat) (A : N_aug N)
  (NONZERO : goto_at P q A ≠ 0)
  : L.In (goto_at P q A) parser_states.
Proof.
  unfold goto_at, lookup_goto in *.
  destruct (L.nth_error P.(goto_rows) q) as [row | ] eqn: ROW; [ | contradiction].
  simpl in *. destruct (L.find (fun cell => Prelude.eqb (fst cell) A) row) as [[A' q'] | ] eqn: FIND; [ | contradiction].
  simpl in *. obtain [MEMBER _] with FIND by L.find_some.
  unfold parser_states, B.dollar. rewrite in_dedup_iff. right. rewrite !L.in_app_iff. right. right. right.
  rewrite L.in_concat. exists (L.map snd row). split.
  - eapply L.in_map. eapply L.nth_error_In. exact ROW.
  - change (L.In (snd (A', q')) (L.map snd row)). now eapply L.in_map.
Qed.

Lemma parser_nonterminals_goto (q : nat) (A : N_aug N)
  (NONZERO : goto_at P q A ≠ 0)
  : L.In A parser_nonterminals.
Proof.
  unfold goto_at, lookup_goto in NONZERO.
  destruct (L.nth_error P.(goto_rows) q) as [row | ] eqn: ROW; [ | contradiction].
  simpl in NONZERO. destruct (L.find (fun cell => Prelude.eqb (fst cell) A) row) as [[A' q'] | ] eqn: FIND; [ | contradiction].
  obtain (IN & SAME) with FIND by L.find_some. simpl in SAME. rewrite eqb_eq in SAME. subst A'.
  unfold parser_nonterminals. rewrite L.in_concat. exists (L.map fst row). split.
  - apply L.in_map. now apply L.nth_error_In with (n := q).
  - rewrite L.in_map_iff. now exists (A, q').
Qed.

Lemma parser_ready_rules_valid (ts : list (T_aug T)) (phase : parser_phase) (t : T_aug T) (q : nat) (rho : Pushdown.rule parser_control nat)
  (TOKENS : forall t', L.In t' ts -> L.In t' parser_tokens)
  (RULE : L.In rho (parser_ready_rules ts phase t q))
  : parser_rule_valid rho.
Proof.
  unfold parser_ready_rules, parser_freeze_rules, parser_action_rules in RULE. rewrite L.in_app_iff in RULE. destruct RULE as [RULE | RULE].
  - destruct phase; simpl in RULE; [ | contradiction]. destruct RULE as [<- | []].
    econs. intros stack. exists None. eapply parser_freeze.
  - destruct (action_at P q t) as [[q' | A omega] | ] eqn: ACTION; [ | | contradiction].
    + destruct phase; [ | contradiction]. destruct t as [ | t]; [contradiction | ].
      destruct RULE as [<- | []].
      econs. intros stack. exists (Some t). eapply parser_shift. exact ACTION.
    + destruct omega as [ | X omega].
      * destruct (Nat.eqb (goto_at P q A) 0) eqn: NONZERO; [contradiction | ].
        destruct RULE as [<- | []]. econs. intros stack. exists None.
        eapply parser_empty_reduce; [exact ACTION | ]. now rewrite <- Nat.eqb_neq.
      * destruct RULE as [<- | []]. econs. intros stack. exists None. eapply parser_begin_reduce. exact ACTION.
Qed.

Lemma parser_pop_rules_valid (qs : list nat) (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T)) (rho : Pushdown.rule parser_control nat)
  (RULE : L.In rho (parser_pop_rules qs phase t A omega))
  : parser_rule_valid rho.
Proof.
  induction omega as [ | X omega IH]; simpl in RULE.
  - unfold B.dollar in RULE. rewrite L.in_mapMaybe_iff in RULE. destruct RULE as (q & MEMBER & RULE).
    destruct (Nat.eqb (goto_at P q A) 0) eqn: NONZERO; [discriminate | ].
    injection RULE as <-. econs. intros stack. exists None. eapply parser_finish_reduce. now rewrite <- Nat.eqb_neq.
  - rewrite L.in_app_iff in RULE. destruct RULE as [RULE | RULE].
    + rewrite L.in_map_iff in RULE. destruct RULE as (q & <- & MEMBER).
      econs. intros stack. exists None. eapply parser_pop.
    + now eapply IH.
Qed.

Lemma parser_pushdown_valid (rho : Pushdown.rule parser_control nat)
  (RULE : L.In rho parser_pushdown)
  : parser_rule_valid rho.
Proof.
  unfold parser_pushdown, B.dollar in RULE. rewrite !L.in_app_iff in RULE.
  destruct RULE as [RULE | [RULE | RULE]].
  - rewrite L.in_flat_map in RULE. destruct RULE as (q & STATE & RULE).
    rewrite L.in_map_iff in RULE. destruct RULE as (t & <- & TOKEN).
    econs. intros stack. exists None. now eapply parser_choose.
  - rewrite L.in_flat_map in RULE. destruct RULE as (phase & PHASE & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as (t & TOKEN & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as (q & STATE & RULE).
    eapply parser_ready_rules_valid; [ | exact RULE]. intros t' TOKEN'. exact TOKEN'.
  - rewrite L.in_flat_map in RULE. destruct RULE as (phase & PHASE & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as ([t [A omega]] & REDUCTION & RULE).
    eapply parser_pop_rules_valid. exact RULE.
Qed.

Lemma parser_pushdown_step_sound (state : parser_control * list nat) (state' : parser_control * list nat)
  (STEP : Pushdown.step parser_pushdown state state')
  : exists label, parser_microstep label state state'.
Proof.
  destruct STEP; obtain [SIMULATE] with RULE by parser_pushdown_valid; eapply SIMULATE.
Qed.

Lemma parser_ready_rule (phase : parser_phase) (t : T_aug T) (q : nat) (rho : Pushdown.rule parser_control nat)
  (TOKEN : L.In t parser_tokens)
  (STATE : L.In q parser_states)
  (RULE : L.In rho (parser_ready_rules parser_tokens phase t q))
  : L.In rho parser_pushdown.
Proof.
  unfold parser_pushdown, B.dollar. rewrite !L.in_app_iff. right. left.
  rewrite L.in_flat_map. exists phase. split.
  - destruct phase; simpl; auto.
  - rewrite L.in_flat_map. exists t. split; [exact TOKEN | ].
    rewrite L.in_flat_map. now exists q.
Qed.

Lemma parser_pop_rule (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T)) (rho : Pushdown.rule parser_control nat)
  (REDUCTION : L.In (t, (A, omega)) parser_reductions)
  (RULE : L.In rho (parser_pop_rules parser_states phase t A omega))
  : L.In rho parser_pushdown.
Proof.
  unfold parser_pushdown, B.dollar. rewrite !L.in_app_iff. right. right.
  rewrite L.in_flat_map. exists phase. split.
  - destruct phase; simpl; auto.
  - rewrite L.in_flat_map. now exists (t, (A, omega)).
Qed.

Lemma parser_choose_at (t : T_aug T) (q : nat) (stack : list nat)
  (TOKEN : L.In t parser_tokens)
  (STATE : L.In q parser_states)
  : Pushdown.step parser_pushdown (PdsChoose, q :: stack) (PdsReady PdsPrefix t, q :: stack).
Proof.
  eapply Pushdown.step_replace. unfold parser_pushdown, B.dollar. rewrite L.in_app_iff. left.
  rewrite L.in_flat_map. exists q. split; [exact STATE | ].
  rewrite L.in_map_iff. exists t. split; [reflexivity | exact TOKEN].
Defined.

Corollary parser_choose_step (t : T_aug T)
  (TOKEN : L.In t parser_tokens)
  : Pushdown.step parser_pushdown (PdsChoose, [P.(start_state)]) (PdsReady PdsPrefix t, [P.(start_state)]).
Proof.
  eapply parser_choose_at; [exact TOKEN | eapply parser_states_start].
Defined.

Lemma parser_freeze_step (t : T_aug T) (q : nat) (stack : list nat)
  (TOKEN : L.In t parser_tokens)
  (STATE : L.In q parser_states)
  : Pushdown.step parser_pushdown (PdsReady PdsPrefix t, q :: stack) (PdsReady PdsFrozen t, q :: stack).
Proof.
  eapply Pushdown.step_replace. eapply parser_ready_rule with (phase := PdsPrefix); [exact TOKEN | exact STATE | ].
  unfold parser_ready_rules, parser_freeze_rules, parser_action_rules. rewrite L.in_app_iff. left. now left.
Defined.

Lemma parser_shift_path (t : T) (t' : T_aug T) (q : nat) (q' : nat) (stack : list nat)
  (ACTION : action_at P q (of_T t) = Some (Shift q'))
  (TOKEN : L.In t' parser_tokens)
  : rtc (Pushdown.step parser_pushdown) (PdsReady PdsPrefix (of_T t), q :: stack) (PdsReady PdsPrefix t', q' :: q :: stack).
Proof.
  eapply rtc_cons with (y := (PdsChoose, q' :: q :: stack)).
  - eapply Pushdown.step_push. eapply parser_ready_rule with (phase := PdsPrefix).
    + eapply parser_tokens_action. exact ACTION.
    + eapply parser_states_action. exact ACTION.
    + unfold parser_ready_rules, parser_freeze_rules, parser_action_rules. rewrite ACTION. simpl. now right; left.
  - eapply rtc_step; [econs 1 | ]. eapply parser_choose_at; [exact TOKEN | ].
    eapply parser_states_shift. exact ACTION.
Defined.

Lemma parser_pop_path (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T)) (stack : list nat) (q : nat) (stack' : list nat)
  (INCLUDE : forall rho, L.In rho (parser_pop_rules parser_states phase t A omega) -> L.In rho parser_pushdown)
  (STATES : L.Forall (fun q' => L.In q' parser_states) stack)
  (SKIP : L.skipn (length omega) stack = q :: stack')
  (NONZERO : goto_at P q A ≠ 0)
  : positive_steps (Pushdown.step parser_pushdown) (PdsPop phase t A (parser_pop_shape omega), stack) (PdsReady phase t, goto_at P q A :: q :: stack').
Proof.
  revert stack q stack' INCLUDE STATES SKIP NONZERO.
  induction omega as [ | X omega IH]; intros stack q stack' INCLUDE STATES SKIP NONZERO.
  - simpl in SKIP. subst stack.
    eapply positive_steps_once. eapply Pushdown.step_push. eapply INCLUDE.
    simpl. unfold B.dollar. rewrite L.in_mapMaybe_iff. exists q. split; [exact (L.Forall_inv STATES) | ].
    assert (NONZERO' : Nat.eqb (goto_at P q A) 0 = false) by now rewrite Nat.eqb_neq.
    now rewrite NONZERO'.
  - destruct stack as [ | q' stack].
    + rewrite L.skipn_nil in SKIP. discriminate.
    + simpl in SKIP.
      eapply positive_steps_cons.
      * eapply Pushdown.step_pop. eapply INCLUDE. simpl. rewrite L.in_app_iff. left.
        rewrite L.in_map_iff. exists q'. split; [reflexivity | exact (L.Forall_inv STATES)].
      * eapply IH; [ | exact (L.Forall_inv_tail STATES) | exact SKIP | exact NONZERO].
        intros rho RULE. eapply INCLUDE. simpl. rewrite L.in_app_iff. now right.
Defined.

Lemma parser_reduce_path (phase : parser_phase) (t : T_aug T) (q : nat) (A : N_aug N) (omega : list (N_aug N + T_aug T)) (stack : list nat) (q' : nat) (stack' : list nat)
  (ACTION : action_at P q t = Some (Reduce A omega))
  (STATES : L.Forall (fun q'' => L.In q'' parser_states) (q :: stack))
  (SKIP : L.skipn (length omega) (q :: stack) = q' :: stack')
  (NONZERO : goto_at P q' A ≠ 0)
  : positive_steps (Pushdown.step parser_pushdown) (PdsReady phase t, q :: stack) (PdsReady phase t, goto_at P q' A :: q' :: stack').
Proof.
  obtain TOKEN with ACTION by parser_tokens_action.
  obtain REDUCTION with ACTION by parser_reductions_action.
  destruct omega as [ | X omega].
  - simpl in SKIP. injection SKIP as <- <-.
    eapply positive_steps_once. eapply Pushdown.step_push. eapply parser_ready_rule with (phase := phase); [exact TOKEN | exact (L.Forall_inv STATES) | ].
    unfold parser_ready_rules, parser_freeze_rules, parser_action_rules. rewrite L.in_app_iff. right. rewrite ACTION.
    assert (NONZERO' : Nat.eqb (goto_at P q A) 0 = false) by now rewrite Nat.eqb_neq.
    rewrite NONZERO'. now left.
  - eapply positive_steps_cons.
    + eapply Pushdown.step_pop. eapply parser_ready_rule with (phase := phase); [exact TOKEN | exact (L.Forall_inv STATES) | ].
      unfold parser_ready_rules, parser_freeze_rules, parser_action_rules. rewrite L.in_app_iff. right. rewrite ACTION. now left.
    + eapply parser_pop_path; [ | exact (L.Forall_inv_tail STATES) | exact SKIP | exact NONZERO].
      intros rho RULE. eapply parser_pop_rule with (phase := phase); [exact REDUCTION | ].
      simpl. rewrite L.in_app_iff. now right.
Defined.

Variant parser_pop_only : (parser_control * list nat) -> (parser_control * list nat) -> Prop :=
  | parser_pop_only_intro (phase : parser_phase) (t : T_aug T) (q : nat) (A : N_aug N) (X : unit) (omega : list unit) (stack : list nat)
    : parser_pop_only (PdsPop phase t A (X :: omega), q :: stack) (PdsPop phase t A omega, stack).

Definition parser_pending_word (state : parser_control * list nat) : list unit :=
  match fst state with
  | PdsPop _ _ _ omega => omega
  | _ => []
  end.

Lemma parser_pop_only_hasSN
  : SN.hasSN parser_pop_only.
Proof.
  eapply SN.inverse_image_hasSN with (R' := strict_suffix) (f := parser_pending_word).
  - intros state state' STEP. destruct STEP. simpl.
    eapply strict_suffix_intro with (prefix := [X]); [discriminate | reflexivity].
  - eapply SN.strict_suffix_hasSN.
Defined.

Definition parser_control_frozen (control : parser_control) : bool :=
  match control with
  | PdsReady PdsFrozen _ => true
  | PdsPop PdsFrozen _ _ _ => true
  | _ => false
  end.

Lemma parser_microstep_frozen (label : option T) (state : parser_control * list nat) (state' : parser_control * list nat)
  (STEP : parser_microstep label state state')
  (FROZEN : parser_control_frozen (fst state) = true)
  : label = None /\ parser_control_frozen (fst state') = true.
Proof.
  destruct STEP; simpl in FROZEN; try discriminate; destruct phase; simpl in *; try discriminate; split; reflexivity.
Qed.

End PARSER_PUSHDOWN.

#[global] Arguments parser_control : clear implicits.

Section PARSER_POSITIVE.

Context {N : Type} {T : Type}.
Context (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Lemma parser_pushdown_frozen (state : parser_control N T * list nat) (state' : parser_control N T * list nat)
  (STEP : Pushdown.step (parser_pushdown P) state state')
  (FROZEN : parser_control_frozen (fst state) = true)
  : parser_control_frozen (fst state') = true.
Proof.
  obtain (label & MICRO) with STEP by parser_pushdown_step_sound.
  obtain [_ FROZEN'] with MICRO FROZEN by parser_microstep_frozen. exact FROZEN'.
Qed.

Lemma parser_pushdown_frozen_steps (state : parser_control N T * list nat) (state' : parser_control N T * list nat)
  (STEPS : rtc (Pushdown.step (parser_pushdown P)) state state')
  (FROZEN : parser_control_frozen (fst state) = true)
  : parser_control_frozen (fst state') = true.
Proof.
  induction STEPS as [ | state' state'' STEPS IH STEP]; [exact FROZEN | ].
  eapply parser_pushdown_frozen; [exact STEP | exact IH].
Qed.

Lemma parser_head_frozen (head : parser_control N T * nat) (head' : parser_control N T * nat)
  (FROZEN : parser_control_frozen (fst head) = true)
  (STEP : Pushdown.head_step (parser_pushdown P) head head')
  : parser_control_frozen (fst head') = true.
Proof.
  destruct head as [control q]. destruct head' as [control' q'].
  obtain (stack & PATH) with STEP by Pushdown.head_step_path.
  pose proof (PATH []) as [state FIRST REST].
  change (parser_control_frozen (fst (control', q' :: stack ++ [])) = true).
  eapply parser_pushdown_frozen_steps; [exact REST | ].
  eapply parser_pushdown_frozen; [exact FIRST | exact FROZEN].
Qed.

End PARSER_POSITIVE.

Module Exact.

Module Code.

Section CODE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Definition symbols : list Sigma :=
  let HACK go := dedup (map inr (parser_tokens P) ++ L.concat (map (map (fun cell => inl (fst cell))) P.(goto_rows)) ++ L.concat (map (L.flat_map go) P.(action_rows))) in
  HACK $ fun cell : T_aug T * option (action N T) =>
  match snd cell with
  | Some (Reduce A omega) => inl A :: omega
  | _ => []
  end.

Definition encode_symbol : Sigma -> BinNums.N :=
  let HACK go := go (StateNumbering.encode symbols) in
  HACK $ fun encode => fun X => N.of_nat (encode X).

Definition decode_symbol : BinNums.N -> Sigma :=
  let HACK go := go (FPM.indexed_from 1 (StateNumbering.elements symbols)) in
  HACK $ fun table => fun q => maybe (inl start_symbol') id (FPM.lookup q table).

Lemma decode_encode_symbol (X : Sigma)
  (MEMBER : L.In X symbols)
  : decode_symbol (encode_symbol X) = X.
Proof.
  obtain DECODE with MEMBER by StateNumbering.decode_encode.
  unfold encode_symbol, decode_symbol, B.dollar.
  destruct (StateNumbering.encode symbols X) as [ | i] eqn: ENCODE; [discriminate | ].
  replace (N.of_nat (S i)) with (1 + N.of_nat i)%N by lia.
  rewrite FPM.lookup_indexed_from. change (L.nth_error (StateNumbering.elements symbols) i = Some X) in DECODE.
  now rewrite DECODE.
Qed.

Definition control_code : Type :=
  (unit + ((unit + unit) * BinNums.N + (unit + unit) * BinNums.N * BinNums.N * list unit))%type.

Definition phase_code (phase : parser_phase) : unit + unit :=
  match phase with PdsPrefix => inl tt | PdsFrozen => inr tt end.

Definition decode_phase (phase : unit + unit) : parser_phase :=
  match phase with inl _ => PdsPrefix | inr _ => PdsFrozen end.

Definition encode_control : parser_control N T -> control_code :=
  let HACK go := go encode_symbol in
  HACK $ fun encode => fun control =>
    match control with
    | PdsChoose => inl tt
    | PdsReady phase t => inr (inl (phase_code phase, encode (inr t)))
    | PdsPop phase t A omega => inr (inr (phase_code phase, encode (inr t), encode (inl A), omega))
    end.

Definition decode_control : control_code -> parser_control N T :=
  let HACK go := go decode_symbol in
  HACK $ fun decode => fun control =>
    match control with
    | inl _ => PdsChoose
    | inr (inl (phase, t)) => PdsReady (decode_phase phase) (either (fun _ => EOF) id (decode t))
    | inr (inr (phase, t, A, omega)) => PdsPop (decode_phase phase) (either (fun _ => EOF) id (decode t)) (either id (fun _ => start_symbol') (decode A)) omega
    end.

Definition control_symbols (control : parser_control N T) : list Sigma :=
  match control with
  | PdsChoose => []
  | PdsReady _ t => [inr t]
  | PdsPop _ t A _ => [inr t; inl A]
  end.

Lemma decode_encode_control (control : parser_control N T)
  (INSIDE : forall X, L.In X (control_symbols control) -> L.In X symbols)
  : decode_control (encode_control control) = control.
Proof.
  destruct control as [ | phase t | phase t A omega]; [reflexivity | | ].
  - unfold encode_control, decode_control, B.dollar.
    rewrite decode_encode_symbol by now eapply INSIDE; left.
    destruct phase; reflexivity.
  - unfold encode_control, decode_control, B.dollar.
    rewrite decode_encode_symbol by now eapply INSIDE; left.
    rewrite decode_encode_symbol by now eapply INSIDE; right; left.
    destruct phase; reflexivity.
Qed.

Corollary token_inside (t : T_aug T)
  (TOKEN : L.In t (parser_tokens P))
  : L.In (inr t) symbols.
Proof.
  unfold symbols, B.dollar. rewrite in_dedup_iff, L.in_app_iff. left. now eapply L.in_map.
Qed.

Lemma reduction_inside (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (REDUCTION : L.In (t, (A, omega)) (parser_reductions P))
  : L.In (inr t) symbols /\ L.In (inl A) symbols /\ (forall X, L.In X omega -> L.In X symbols).
Proof.
  unfold parser_reductions, B.dollar in REDUCTION. rewrite in_dedup_iff, L.in_concat in REDUCTION.
  destruct REDUCTION as (values & ROW & MEMBER). rewrite L.in_map_iff in ROW.
  destruct ROW as (row & <- & ROW). rewrite L.in_mapMaybe_iff in MEMBER.
  destruct MEMBER as ([t' a] & CELL & EQ). simpl in EQ.
  destruct a as [[q | A' omega'] | ]; try discriminate. injection EQ as <- <- <-.
  assert (TOKEN : L.In t' (parser_tokens P)).
  { unfold parser_tokens. rewrite in_dedup_iff. right.
    rewrite generation_lookaheads_member, L.in_concat. exists (map fst row). split.
    - now eapply L.in_map.
    - change (L.In (fst (t', Some (Reduce A' omega'))) (map fst row)). now eapply L.in_map.
  }
  assert (WORDS : forall X, L.In X (inl A' :: omega') -> L.In X symbols).
  { intros X MEMBER. unfold symbols, B.dollar. rewrite in_dedup_iff, !L.in_app_iff. right. right.
    rewrite L.in_concat. eexists. split.
    - eapply L.in_map. exact ROW.
    - rewrite L.in_flat_map. exists (t', Some (Reduce A' omega')). now split.
  }
  splits.
  - now eapply token_inside.
  - eapply WORDS. now left.
  - intros X MEMBER. eapply WORDS. now right.
Qed.

Lemma ready_inside (ts : list (T_aug T)) (phase : parser_phase) (t : T_aug T) (q : nat) (rho : Pushdown.rule (parser_control N T) nat)
  (TOKENS : forall t', L.In t' ts -> L.In t' (parser_tokens P))
  (TOKEN : L.In t (parser_tokens P))
  (RULE : L.In rho (parser_ready_rules P ts phase t q))
  : forall control, L.In control (PushdownNumbering.rule_states rho) -> forall X, L.In X (control_symbols control) -> L.In X symbols.
Proof.
  obtain TOKEN' with TOKEN by token_inside.
  unfold parser_ready_rules, parser_freeze_rules, parser_action_rules in RULE. rewrite L.in_app_iff in RULE. destruct RULE as [RULE | RULE].
  - destruct phase; [ | contradiction]. destruct RULE as [<- | []].
    intros control [<- | [<- | []]] X [<- | []]; exact TOKEN'.
  - destruct (action_at P q t) as [[q' | A omega] | ] eqn: ACTION; [ | | contradiction].
    + destruct phase; [ | contradiction]. destruct t as [ | t]; [contradiction | ].
      destruct RULE as [<- | []].
      intros control [<- | [<- | []]] X MEMBER.
      * destruct MEMBER as [<- | []]. exact TOKEN'.
      * contradiction.
    + obtain REDUCTION with ACTION by parser_reductions_action.
      obtain (TOKEN'' & NONTERMINAL & WORDS) with REDUCTION by reduction_inside.
      destruct omega as [ | Y omega].
      * destruct (Nat.eqb (goto_at P q A) 0); [contradiction | ]. destruct RULE as [<- | []].
        intros control [<- | [<- | []]] X [<- | []]; exact TOKEN'.
      * destruct RULE as [<- | []]. intros control [<- | [<- | []]] X MEMBER.
        { destruct MEMBER as [<- | []]. exact TOKEN'. }
        destruct MEMBER as [<- | [<- | MEMBER]]; [exact TOKEN' | exact NONTERMINAL | ].
        eapply WORDS. now right.
Qed.

Lemma pop_inside (qs : list nat) (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list Sigma) (rho : Pushdown.rule (parser_control N T) nat)
  (TOKEN : L.In (inr t) symbols)
  (NONTERMINAL : L.In (inl A) symbols)
  (WORDS : forall X, L.In X omega -> L.In X symbols)
  (RULE : L.In rho (parser_pop_rules P qs phase t A omega))
  : forall control, L.In control (PushdownNumbering.rule_states rho) -> forall X, L.In X (control_symbols control) -> L.In X symbols.
Proof.
  induction omega as [ | Y omega IH]; simpl in RULE.
  - unfold B.dollar in RULE. rewrite L.in_mapMaybe_iff in RULE.
    destruct RULE as (q & STATE & EQ). destruct (Nat.eqb (goto_at P q A) 0); [discriminate | ].
    injection EQ as <-. intros control [<- | [<- | []]] X MEMBER.
    + destruct MEMBER as [<- | [<- | []]]; assumption.
    + destruct MEMBER as [<- | []]. exact TOKEN.
  - rewrite L.in_app_iff in RULE. destruct RULE as [RULE | RULE].
    + rewrite L.in_map_iff in RULE. destruct RULE as (q & <- & STATE).
      intros control [<- | [<- | []]] X MEMBER.
      * destruct MEMBER as [<- | [<- | MEMBER]]; [exact TOKEN | exact NONTERMINAL | ]. now eapply WORDS.
      * destruct MEMBER as [<- | [<- | MEMBER]]; [exact TOKEN | exact NONTERMINAL | ]. eapply WORDS. now right.
    + eapply IH; [ | exact RULE]. intros X MEMBER. eapply WORDS. now right.
Qed.

Lemma rule_roundtrip (rho : Pushdown.rule (parser_control N T) nat)
  (RULE : L.In rho (parser_pushdown P))
  : PushdownNumbering.map_rule decode_control N.to_nat (PushdownNumbering.map_rule encode_control N.of_nat rho) = rho.
Proof.
  eapply PushdownNumbering.map_rule_roundtrip; [ | intros X MEMBER; eapply Nat2N.id].
  intros control MEMBER. eapply decode_encode_control. revert control MEMBER.
  unfold parser_pushdown, B.dollar in RULE. rewrite !L.in_app_iff in RULE.
  destruct RULE as [RULE | [RULE | RULE]].
  - rewrite L.in_flat_map in RULE. destruct RULE as (q & STATE & RULE).
    rewrite L.in_map_iff in RULE. destruct RULE as (t & <- & TOKEN).
    intros control [<- | [<- | []]] X MEMBER; [contradiction | ].
    destruct MEMBER as [<- | []]. now eapply token_inside.
  - rewrite L.in_flat_map in RULE. destruct RULE as (phase & PHASE & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as (t & TOKEN & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as (q & STATE & RULE).
    eapply ready_inside; [ | exact TOKEN | exact RULE]. intros t' TOKEN'. exact TOKEN'.
  - rewrite L.in_flat_map in RULE. destruct RULE as (phase & PHASE & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as ([t [A omega]] & REDUCTION & RULE).
    obtain (TOKEN & NONTERMINAL & WORDS) with REDUCTION by reduction_inside.
    eapply pop_inside; [exact TOKEN | exact NONTERMINAL | exact WORDS | exact RULE].
Qed.

End CODE.

End Code.

Module Rules.

#[local] Open Scope type_scope.

Section GENERATION.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Context {Q : Type} {Q_isPoset : isPoset Q} {Q_HsOrd : HsOrd Q}.
Variable encode : parser_control N T -> Q.
Variable decode : Q -> parser_control N T.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Definition state_values : list nat :=
  let HACK go := P.(start_state) :: L.seq 0 (length P.(action_rows)) ++ L.seq 0 (length P.(goto_rows)) ++ L.concat (map (L.mapMaybe go) P.(action_rows)) ++ L.concat (map (map snd) P.(goto_rows)) in
  HACK $ fun cell : T_aug T * option (action N T) =>
  match snd cell with
  | Some (Shift q) => Some q
  | _ => None
  end.

Definition states : list BinNums.N :=
  FSet.data (FS.fromList (map N.of_nat state_values)).

Definition reductions : list (T_aug T * (N_aug N * list Sigma)) :=
  let HACK go := L.concat (map (L.mapMaybe go) P.(action_rows)) in
  HACK $ fun cell =>
    match snd cell with
    | Some (Reduce A omega) => Some (fst cell, (A, omega))
    | _ => None
    end.

Fixpoint suffixes (omega : list Sigma) : list (list Sigma) :=
  match omega with
  | [] => [[]]
  | X :: omega' => omega :: suffixes omega'
  end.

Definition pop_controls : list Q :=
  FSet.data (FS.fromList (L.flat_map (fun phase => L.flat_map (fun '(t, (A, omega)) => map (fun omega' => encode (PdsPop phase t A (parser_pop_shape omega'))) (suffixes omega)) reductions) [PdsPrefix; PdsFrozen])).

Definition goto_keys : list Q :=
  FSet.data (FS.fromList (map (fun '(_, (A, _)) => encode (PdsPop PdsPrefix EOF A [])) reductions)).

Definition goto_pairs (goto : BinNums.N -> N_aug N -> BinNums.N) (qs : list BinNums.N) (A : N_aug N) : list (BinNums.N * BinNums.N) :=
  L.mapMaybe (fun q => let q' := goto q A in if N.eqb q' 0 then None else Some (q, q')) qs.

Definition goto_table (goto : BinNums.N -> N_aug N -> BinNums.N) (qs : list BinNums.N) : fpmap Q (list (BinNums.N * BinNums.N)) :=
  let HACK go := FPM.tabulate go goto_keys in
  HACK $ fun control =>
    match decode control with
    | PdsPop _ _ A _ => goto_pairs goto qs A
    | _ => []
    end.

Definition freeze_rules (phase : parser_phase) (source : Q) (frozen : Q) (q : BinNums.N) : list (Pushdown.rule Q BinNums.N) :=
  match phase with
  | PdsPrefix => [Pushdown.Replace source q frozen q]
  | PdsFrozen => []
  end.

Definition action_rules (action : T_aug T -> BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (phase : parser_phase) (t : T_aug T) (source : Q) (choose : Q) (q : BinNums.N) : list (Pushdown.rule Q BinNums.N) :=
  match action t q with
  | Some (Shift q') =>
    match phase, t with
    | PdsPrefix, of_T _ => [Pushdown.Push source q choose (N.of_nat q') q]
    | _, _ => []
    end
  | Some (Reduce A []) =>
    let q' := goto q A in
    if N.eqb q' 0 then [] else [Pushdown.Push source q source q' q]
  | Some (Reduce A (_ :: omega)) => [Pushdown.Pop source q (encode (PdsPop phase t A (parser_pop_shape omega)))]
  | None => []
  end.

Definition ready_rules (action : T_aug T -> BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (targets : list Q) (phase : parser_phase) (t : T_aug T) : BinNums.N -> list (Pushdown.rule Q BinNums.N) :=
  let HACK go := go (encode (PdsReady phase t)) (encode (PdsReady PdsFrozen t)) (encode PdsChoose) in
  HACK $ fun source => fun frozen => fun choose => fun q => freeze_rules phase source frozen q ++ action_rules action goto phase t source choose q.

Definition pop_rules (qs : list BinNums.N) (gotos : fpmap Q (list (BinNums.N * BinNums.N))) (control : Q) : list (Pushdown.rule Q BinNums.N) :=
  match decode control with
  | PdsPop phase t A [] =>
    let target := encode (PdsReady phase t) in
    map (fun '(q, q') => Pushdown.Push control q target q' q) (maybe [] id (FPM.lookup (encode (PdsPop PdsPrefix EOF A [])) gotos))
  | PdsPop phase t A (_ :: omega) =>
    let target := encode (PdsPop phase t A omega) in
    map (fun q => Pushdown.Pop control q target) qs
  | _ => []
  end.

Definition nonpop (rho : Pushdown.rule Q BinNums.N) : bool :=
  match rho with
  | Pushdown.Pop _ _ _ => false
  | _ => true
  end.

Definition finish_controls : list Q :=
  FSet.data (FS.fromList (L.flat_map (fun phase => map (fun '(t, (A, _)) => encode (PdsPop phase t A [])) reductions) [PdsPrefix; PdsFrozen])).

Definition head_rules : list (Pushdown.rule Q BinNums.N) :=
  let HACK go := go states (parser_tokens P) (Compact.indexed_action P) (Compact.indexed_goto P) in
  HACK $ fun qs => fun ts => fun action => fun goto =>
    let targets := map (fun t => encode (PdsReady PdsPrefix t)) ts in
    let choose := encode PdsChoose in
    L.flat_map (fun q => map (fun target => Pushdown.Replace choose q target q) targets) qs ++ L.flat_map (fun phase => L.flat_map (fun t => L.flat_map (fun q => filter nonpop (ready_rules action goto targets phase t q)) qs) ts) [PdsPrefix; PdsFrozen] ++ L.flat_map (pop_rules qs (goto_table goto qs)) finish_controls.

Lemma states_spec (q : nat)
  : L.In (N.of_nat q) states <-> L.In q (parser_states P).
Proof.
  unfold states, parser_states, B.dollar. rewrite FS.in_fromList_eq_iff, in_dedup_iff.
  change (L.In (N.of_nat q) (map N.of_nat state_values) <-> L.In q state_values).
  rewrite L.in_map_iff. split.
  - intros (q' & EQ & MEMBER). rewrite Nat2N.inj_iff in EQ. now subst q'.
  - intros MEMBER. exists q. now split.
Qed.

Corollary states_decode_spec (q : BinNums.N)
  : L.In q states <-> L.In (N.to_nat q) (parser_states P).
Proof.
  rewrite <- states_spec, N2Nat.id. reflexivity.
Qed.

Corollary reductions_spec (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  : L.In (t, (A, omega)) reductions <-> L.In (t, (A, omega)) (parser_reductions P).
Proof.
  unfold reductions, parser_reductions, B.dollar. now rewrite in_dedup_iff.
Qed.

Lemma ready_rules_spec (ts : list (T_aug T)) (phase : parser_phase) (t : T_aug T) (q : nat)
  : ready_rules (Compact.indexed_action P) (Compact.indexed_goto P) (map (fun t' => encode (PdsReady PdsPrefix t')) ts) phase t (N.of_nat q) = map (PushdownNumbering.map_rule encode N.of_nat) (parser_ready_rules P ts phase t q).
Proof.
  unfold ready_rules, freeze_rules, action_rules, parser_ready_rules, parser_freeze_rules, parser_action_rules, B.dollar.
  rewrite Compact.indexed_action_spec, Nat2N.id.
  destruct (action_at P q t) as [[q' | A omega] | ] eqn: ACTION.
  - destruct phase, t; simpl; rewrite ?L.map_map; reflexivity.
  - destruct omega as [ | X omega].
    + rewrite Compact.indexed_goto_spec, Nat2N.id.
      destruct (goto_at P q A) as [ | q']; destruct phase; reflexivity.
    + destruct phase; reflexivity.
  - destruct phase; reflexivity.
Qed.

Lemma suffixes_spec (omega : list Sigma) (omega' : list Sigma)
  : L.In omega' (suffixes omega) <-> (exists alpha, omega = alpha ++ omega').
Proof.
  revert omega'. induction omega as [ | X omega IH]; intros omega'; simpl.
  - split.
    + intros [<- | []]. exists []. reflexivity.
    + intros (alpha & DECOMP). symmetry in DECOMP.
      obtain [_ EQ] with DECOMP by L.app_eq_nil. subst omega'. now left.
  - rewrite IH. split.
    + intros [<- | (alpha & DECOMP)].
      * exists []. reflexivity.
      * exists (X :: alpha). simpl. now rewrite DECOMP.
    + intros ([ | Y alpha] & DECOMP); simpl in DECOMP.
      * now left.
      * injection DECOMP as <- DECOMP. right. now exists alpha.
Qed.

Lemma suffixes_trans (omega : list Sigma) (omega' : list Sigma) (omega'' : list Sigma)
  (SUFFIX : L.In omega' (suffixes omega))
  (SUFFIX' : L.In omega'' (suffixes omega'))
  : L.In omega'' (suffixes omega).
Proof.
  rewrite suffixes_spec in *. destruct SUFFIX as (alpha & ->). destruct SUFFIX' as (alpha' & ->).
  exists (alpha ++ alpha'). now rewrite L.app_assoc.
Qed.

Lemma suffixes_tail (omega : list Sigma) (X : Sigma) (omega' : list Sigma)
  (SUFFIX : L.In (X :: omega') (suffixes omega))
  : L.In omega' (suffixes omega).
Proof.
  eapply suffixes_trans; [exact SUFFIX | ]. simpl. right.
  rewrite suffixes_spec. exists []. reflexivity.
Qed.

Hypothesis DECODE_FINISH : forall phase, forall t, forall A, forall omega, L.In (t, (A, omega)) reductions -> decode (encode (PdsPop phase t A [])) = PdsPop phase t A [].
Hypothesis DECODE_GOTO : forall t, forall A, forall omega, L.In (t, (A, omega)) reductions -> decode (encode (PdsPop PdsPrefix EOF A [])) = PdsPop PdsPrefix EOF A [].

Lemma goto_table_spec (goto : BinNums.N -> N_aug N -> BinNums.N) (qs : list BinNums.N) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (REDUCTION : L.In (t, (A, omega)) reductions)
  : FPM.lookup (encode (PdsPop PdsPrefix EOF A [])) (goto_table goto qs) = Some (goto_pairs goto qs A).
Proof.
  assert (KEY : L.In (encode (PdsPop PdsPrefix EOF A [])) goto_keys).
  { unfold goto_keys. rewrite FS.in_fromList_eq_iff, L.in_map_iff.
    exists (t, (A, omega)). now split.
  }
  unfold goto_table, B.dollar. rewrite FPM.lookup_tabulate.
  destruct (L.in_dec (HsOrd_implies_EqDec Q_HsOrd) (encode (PdsPop PdsPrefix EOF A [])) goto_keys) as [MEMBER | ABSENT]; [ | contradiction].
  rewrite DECODE_GOTO with (t := t) (omega := omega) by exact REDUCTION. reflexivity.
Qed.

Lemma finish_rules_spec (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list Sigma) (rho : Pushdown.rule Q BinNums.N)
  (REDUCTION : L.In (t, (A, omega)) reductions)
  : L.In rho (pop_rules states (goto_table (Compact.indexed_goto P) states) (encode (PdsPop phase t A []))) <-> L.In rho (map (PushdownNumbering.map_rule encode N.of_nat) (parser_pop_rules P (parser_states P) phase t A [])).
Proof.
  unfold pop_rules. rewrite DECODE_FINISH with (omega := omega) by exact REDUCTION.
  rewrite goto_table_spec with (t := t) (omega := omega) by exact REDUCTION.
  unfold B.dollar. cbn [maybe B.maybe id parser_pop_rules]. unfold goto_pairs, B.dollar. split.
  - rewrite L.in_map_iff. intros ([q q'] & <- & MEMBER).
    change (L.In (q, q') (L.mapMaybe (fun q => if N.eqb (Compact.indexed_goto P q A) 0 then None else Some (q, Compact.indexed_goto P q A)) states)) in MEMBER.
    rewrite L.in_mapMaybe_iff in MEMBER. destruct MEMBER as (q'' & STATE & VALUE).
    destruct (N.eqb (Compact.indexed_goto P q'' A) 0) eqn: NONZERO; [discriminate | ].
    injection VALUE as <- <-. rewrite Compact.indexed_goto_spec in *.
    rewrite N.eqb_neq in NONZERO. change (N.of_nat (goto_at P (N.to_nat q'') A) ≠ N.of_nat 0) in NONZERO.
    rewrite Nat2N.inj_iff in NONZERO.
    rewrite L.in_map_iff. exists (Pushdown.Push (PdsPop phase t A []) (N.to_nat q'') (PdsReady phase t) (goto_at P (N.to_nat q'') A) (N.to_nat q'')). split.
    + simpl. now rewrite N2Nat.id.
    + rewrite L.in_mapMaybe_iff. exists (N.to_nat q''). split.
      * now rewrite <- states_decode_spec.
      * assert (NONZERO' : Nat.eqb (goto_at P (N.to_nat q'') A) 0 = false) by now rewrite Nat.eqb_neq.
        now rewrite NONZERO'.
  - rewrite L.in_map_iff. intros (rho' & <- & MEMBER).
    rewrite L.in_mapMaybe_iff in MEMBER. destruct MEMBER as (q & STATE & VALUE).
    destruct (Nat.eqb (goto_at P q A) 0) eqn: NONZERO; [discriminate | ].
    injection VALUE as <-. simpl.
    rewrite L.in_map_iff. exists (N.of_nat q, N.of_nat (goto_at P q A)). split; [reflexivity | ].
    change (L.In (N.of_nat q, N.of_nat (goto_at P q A)) (L.mapMaybe (fun q => if N.eqb (Compact.indexed_goto P q A) 0 then None else Some (q, Compact.indexed_goto P q A)) states)).
    rewrite L.in_mapMaybe_iff. exists (N.of_nat q). split; [now rewrite states_spec | ].
    rewrite Compact.indexed_goto_spec, Nat2N.id.
    assert (NONZERO' : N.eqb (N.of_nat (goto_at P q A)) 0 = false).
    { rewrite N.eqb_neq. change (N.of_nat (goto_at P q A) ≠ N.of_nat 0).
      rewrite Nat2N.inj_iff. now rewrite <- Nat.eqb_neq.
    }
    now rewrite NONZERO'.
Qed.

Lemma nonpop_pop_rules (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  : filter nonpop (map (PushdownNumbering.map_rule encode N.of_nat) (parser_pop_rules P (parser_states P) phase t A omega)) = map (PushdownNumbering.map_rule encode N.of_nat) (parser_pop_rules P (parser_states P) phase t A []).
Proof.
  induction omega as [ | X omega IH].
  - simpl. unfold B.dollar. induction (parser_states P) as [ | q qs IH]; simpl; [reflexivity | ].
    destruct (Nat.eqb (goto_at P q A) 0); simpl; exact IH || now rewrite IH.
  - simpl. rewrite L.map_app, L.filter_app, IH. rewrite L.map_map.
    assert (EMPTY : filter nonpop (map (fun q => PushdownNumbering.map_rule encode N.of_nat (Pushdown.Pop (PdsPop phase t A (parser_pop_shape (X :: omega))) q (PdsPop phase t A (parser_pop_shape omega)))) (parser_states P)) = []).
    { clear IH. induction (parser_states P) as [ | q qs IH']; simpl; [reflexivity | exact IH']. }
    change (filter nonpop (map (fun q => PushdownNumbering.map_rule encode N.of_nat (Pushdown.Pop (PdsPop phase t A (parser_pop_shape (X :: omega))) q (PdsPop phase t A (parser_pop_shape omega)))) (parser_states P)) ++ map (PushdownNumbering.map_rule encode N.of_nat) (parser_pop_rules P (parser_states P) phase t A []) = map (PushdownNumbering.map_rule encode N.of_nat) (parser_pop_rules P (parser_states P) phase t A [])).
    now rewrite EMPTY.
Qed.

Lemma ready_rules_members (ts : list (T_aug T)) (phase : parser_phase) (t : T_aug T) (rho : Pushdown.rule Q BinNums.N)
  : L.In rho (L.flat_map (fun q => filter nonpop (ready_rules (Compact.indexed_action P) (Compact.indexed_goto P) (map (fun t' => encode (PdsReady PdsPrefix t')) ts) phase t q)) states) <-> L.In rho (L.flat_map (fun q => filter nonpop (map (PushdownNumbering.map_rule encode N.of_nat) (parser_ready_rules P ts phase t q))) (parser_states P)).
Proof.
  rewrite !L.in_flat_map. split.
  - intros (q & STATE & RULE). exists (N.to_nat q). split.
    + now rewrite <- states_decode_spec.
    + rewrite <- ready_rules_spec, N2Nat.id. exact RULE.
  - intros (q & STATE & RULE). exists (N.of_nat q). split.
    + now rewrite states_spec.
    + now rewrite ready_rules_spec.
Qed.

Lemma finish_rules_members (rho : Pushdown.rule Q BinNums.N)
  : L.In rho (L.flat_map (pop_rules states (goto_table (Compact.indexed_goto P) states)) finish_controls) <-> L.In rho (L.flat_map (fun phase => L.flat_map (fun '(t, (A, omega)) => map (PushdownNumbering.map_rule encode N.of_nat) (parser_pop_rules P (parser_states P) phase t A [])) (parser_reductions P)) [PdsPrefix; PdsFrozen]).
Proof.
  rewrite !L.in_flat_map. split.
  - intros (control & CONTROL & RULE).
    unfold finish_controls in CONTROL. rewrite FS.in_fromList_eq_iff, L.in_flat_map in CONTROL.
    destruct CONTROL as (phase & PHASE & CONTROL). rewrite L.in_map_iff in CONTROL.
    destruct CONTROL as ([t [A omega]] & <- & REDUCTION).
    exists phase. split; [exact PHASE | ]. rewrite L.in_flat_map.
    exists (t, (A, omega)). split; [now rewrite <- reductions_spec | ].
    now rewrite <- finish_rules_spec with (omega := omega) by exact REDUCTION.
  - intros (phase & PHASE & RULE). rewrite L.in_flat_map in RULE.
    destruct RULE as ([t [A omega]] & REDUCTION & RULE). rewrite <- reductions_spec in REDUCTION.
    exists (encode (PdsPop phase t A [])). split.
    + unfold finish_controls. rewrite FS.in_fromList_eq_iff, L.in_flat_map.
      exists phase. split; [exact PHASE | ]. rewrite L.in_map_iff.
      exists (t, (A, omega)). now split.
    + now rewrite finish_rules_spec with (omega := omega) by exact REDUCTION.
Qed.

Corollary choose_rules_nonpop (ts : list (T_aug T)) (q : nat)
  : filter nonpop (map (PushdownNumbering.map_rule encode N.of_nat) (map (fun t => Pushdown.Replace PdsChoose q (PdsReady PdsPrefix t) q) ts)) = map (fun target => Pushdown.Replace (encode PdsChoose) (N.of_nat q) target (N.of_nat q)) (map (fun t => encode (PdsReady PdsPrefix t)) ts).
Proof.
  induction ts as [ | t ts IH]; simpl; [reflexivity | ]. now rewrite IH.
Qed.

Lemma choose_rules_members (ts : list (T_aug T)) (rho : Pushdown.rule Q BinNums.N)
  : L.In rho (L.flat_map (fun q => map (fun target => Pushdown.Replace (encode PdsChoose) q target q) (map (fun t => encode (PdsReady PdsPrefix t)) ts)) states) <-> L.In rho (L.flat_map (fun q => map (fun target => Pushdown.Replace (encode PdsChoose) (N.of_nat q) target (N.of_nat q)) (map (fun t => encode (PdsReady PdsPrefix t)) ts)) (parser_states P)).
Proof.
  rewrite !L.in_flat_map. split.
  - intros (q & STATE & MEMBER). exists (N.to_nat q). split.
    + now rewrite <- states_decode_spec.
    + now rewrite N2Nat.id.
  - intros (q & STATE & MEMBER). exists (N.of_nat q). split; [now rewrite states_spec | exact MEMBER].
Qed.

Theorem head_rules_spec (rho : Pushdown.rule Q BinNums.N)
  : L.In rho head_rules <-> (L.In rho (map (PushdownNumbering.map_rule encode N.of_nat) (parser_pushdown P)) /\ nonpop rho = true).
Proof.
  rewrite <- L.filter_In. unfold head_rules, parser_pushdown, B.dollar.
  rewrite !L.map_app, !L.filter_app.
  assert (CHOOSE_LIST : filter nonpop (map (PushdownNumbering.map_rule encode N.of_nat) (L.flat_map (fun q => map (fun t => Pushdown.Replace PdsChoose q (PdsReady PdsPrefix t) q) (parser_tokens P)) (parser_states P))) = L.flat_map (fun q => map (fun target => Pushdown.Replace (encode PdsChoose) (N.of_nat q) target (N.of_nat q)) (map (fun t => encode (PdsReady PdsPrefix t)) (parser_tokens P))) (parser_states P)).
  { rewrite map_flat_map, filter_flat_map. eapply L.flat_map_ext. intros q. eapply choose_rules_nonpop. }
  assert (READY_LIST : filter nonpop (map (PushdownNumbering.map_rule encode N.of_nat) (L.flat_map (fun phase => L.flat_map (fun t => L.flat_map (parser_ready_rules P (parser_tokens P) phase t) (parser_states P)) (parser_tokens P)) [PdsPrefix; PdsFrozen])) = L.flat_map (fun phase => L.flat_map (fun t => L.flat_map (fun q => filter nonpop (map (PushdownNumbering.map_rule encode N.of_nat) (parser_ready_rules P (parser_tokens P) phase t q))) (parser_states P)) (parser_tokens P)) [PdsPrefix; PdsFrozen]).
  { rewrite map_flat_map, filter_flat_map. eapply L.flat_map_ext. intros phase.
    rewrite map_flat_map, filter_flat_map. eapply L.flat_map_ext. intros t.
    now rewrite map_flat_map, filter_flat_map.
  }
  assert (POP_LIST : filter nonpop (map (PushdownNumbering.map_rule encode N.of_nat) (L.flat_map (fun phase => L.flat_map (fun '(t, (A, omega)) => parser_pop_rules P (parser_states P) phase t A omega) (parser_reductions P)) [PdsPrefix; PdsFrozen])) = L.flat_map (fun phase => L.flat_map (fun '(t, (A, omega)) => map (PushdownNumbering.map_rule encode N.of_nat) (parser_pop_rules P (parser_states P) phase t A [])) (parser_reductions P)) [PdsPrefix; PdsFrozen]).
  { rewrite map_flat_map, filter_flat_map. eapply L.flat_map_ext. intros phase.
    rewrite map_flat_map, filter_flat_map. eapply L.flat_map_ext. intros [t [A omega]].
    eapply nonpop_pop_rules.
  }
  rewrite CHOOSE_LIST, READY_LIST, POP_LIST.
  rewrite !L.in_app_iff. rewrite choose_rules_members, finish_rules_members.
  assert (READY : L.In rho (L.flat_map (fun phase => L.flat_map (fun t => L.flat_map (fun q => filter nonpop (ready_rules (Compact.indexed_action P) (Compact.indexed_goto P) (map (fun t' => encode (PdsReady PdsPrefix t')) (parser_tokens P)) phase t q)) states) (parser_tokens P)) [PdsPrefix; PdsFrozen]) <-> L.In rho (L.flat_map (fun phase => L.flat_map (fun t => L.flat_map (fun q => filter nonpop (map (PushdownNumbering.map_rule encode N.of_nat) (parser_ready_rules P (parser_tokens P) phase t q))) (parser_states P)) (parser_tokens P)) [PdsPrefix; PdsFrozen])).
  { rewrite !L.in_flat_map. split.
    - intros (phase & PHASE & RULE). exists phase. split; [exact PHASE | ].
      rewrite L.in_flat_map in RULE |- *. destruct RULE as (t & TOKEN & RULE).
      exists t. split; [exact TOKEN | ]. now rewrite <- ready_rules_members.
    - intros (phase & PHASE & RULE). exists phase. split; [exact PHASE | ].
      rewrite L.in_flat_map in RULE |- *. destruct RULE as (t & TOKEN & RULE).
      exists t. split; [exact TOKEN | ]. now rewrite ready_rules_members.
  }
  now rewrite READY.
Qed.

End GENERATION.

End Rules.

Module Controls.

Section QUERY.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation code := Code.control_code.

Definition ready_controls : list code :=
  let HACK go := go (Code.encode_control P) in
  HACK $ fun encode => L.flat_map (fun phase => map (fun t => encode (PdsReady phase t)) (parser_tokens P)) [PdsPrefix; PdsFrozen].

Definition controls : fset code :=
  FS.fromList (Code.encode_control P PdsChoose :: ready_controls ++ Rules.pop_controls P (Code.encode_control P)).

Lemma suffixes_include (omega : list (N_aug N + T_aug T)) (omega' : list (N_aug N + T_aug T))
  (SUFFIX : L.In omega' (Rules.suffixes omega))
  : incl omega' omega.
Proof.
  induction omega as [ | X omega IH]; simpl in SUFFIX.
  - destruct SUFFIX as [<- | []]. intros Y [].
  - destruct SUFFIX as [<- | SUFFIX].
    + intros Y MEMBER. exact MEMBER.
    + intros Y MEMBER. right. eapply IH; [exact SUFFIX | exact MEMBER].
Qed.

Lemma pop_control_roundtrip (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T)) (omega' : list (N_aug N + T_aug T))
  (REDUCTION : L.In (t, (A, omega)) (Rules.reductions P))
  (SUFFIX : L.In omega' (Rules.suffixes omega))
  : Code.decode_control P (Code.encode_control P (PdsPop phase t A (parser_pop_shape omega'))) = PdsPop phase t A (parser_pop_shape omega').
Proof.
  assert (REDUCTION' : L.In (t, (A, omega)) (parser_reductions P)).
  { unfold parser_reductions, Rules.reductions, B.dollar in *. now rewrite in_dedup_iff. }
  obtain (TOKEN & NONTERMINAL & WORDS) with REDUCTION' by Code.reduction_inside.
  eapply Code.decode_encode_control. intros X [<- | [<- | []]]; [exact TOKEN | exact NONTERMINAL].
Qed.

Corollary ready_control_roundtrip (phase : parser_phase) (t : T_aug T)
  (TOKEN : L.In t (parser_tokens P))
  : Code.decode_control P (Code.encode_control P (PdsReady phase t)) = PdsReady phase t.
Proof.
  eapply Code.decode_encode_control. intros X [<- | []]. now eapply Code.token_inside.
Qed.

Lemma controls_roundtrip (control : code)
  (MEMBER : L.In control (FSet.data controls))
  : Code.encode_control P (Code.decode_control P control) = control.
Proof.
  unfold controls in MEMBER. rewrite FS.in_fromList_eq_iff in MEMBER.
  destruct MEMBER as [<- | MEMBER]; [reflexivity | ]. rewrite L.in_app_iff in MEMBER. destruct MEMBER as [MEMBER | MEMBER].
  - unfold ready_controls, B.dollar in MEMBER. rewrite L.in_flat_map in MEMBER.
    destruct MEMBER as (phase & PHASE & MEMBER). rewrite L.in_map_iff in MEMBER.
    destruct MEMBER as (t & <- & TOKEN). now rewrite ready_control_roundtrip.
  - unfold Rules.pop_controls in MEMBER. rewrite FS.in_fromList_eq_iff, L.in_flat_map in MEMBER.
    destruct MEMBER as (phase & PHASE & MEMBER). rewrite L.in_flat_map in MEMBER.
    destruct MEMBER as ([t [A omega]] & REDUCTION & MEMBER). rewrite L.in_map_iff in MEMBER.
    destruct MEMBER as (omega' & <- & SUFFIX). now rewrite pop_control_roundtrip with (omega := omega).
Qed.

Definition pop_once (qs : list nat) (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list unit) : list (Pushdown.rule (parser_control N T) nat) :=
  match omega with
  | [] =>
    L.mapMaybe (fun q => let q' := goto_at P q A in if Nat.eqb q' 0 then None else Some (Pushdown.Push (PdsPop phase t A []) q (PdsReady phase t) q' q)) qs
  | _ :: omega' => map (fun q => Pushdown.Pop (PdsPop phase t A omega) q (PdsPop phase t A omega')) qs
  end.

Corollary pop_rules_decompose (qs : list nat) (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T))
  : parser_pop_rules P qs phase t A omega = L.flat_map (fun omega' => pop_once qs phase t A (parser_pop_shape omega')) (Rules.suffixes omega).
Proof.
  induction omega as [ | X omega IH]; simpl; [now rewrite L.app_nil_r | now rewrite IH].
Qed.

Variant declared : parser_control N T -> Prop :=
  | declared_choose : declared PdsChoose
  | declared_ready (phase : parser_phase) (t : T_aug T)
    (TOKEN : L.In t (parser_tokens P))
    : declared (PdsReady phase t)
  | declared_pop (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T)) (omega' : list (N_aug N + T_aug T))
    (REDUCTION : L.In (t, (A, omega)) (Rules.reductions P))
    (SUFFIX : L.In omega' (Rules.suffixes omega))
    : declared (PdsPop phase t A (parser_pop_shape omega')).

Lemma declared_roundtrip (control : parser_control N T)
  (DECLARED : declared control)
  : Code.decode_control P (Code.encode_control P control) = control.
Proof.
  destruct DECLARED.
  - reflexivity.
  - now eapply ready_control_roundtrip.
  - eapply pop_control_roundtrip; [exact REDUCTION | exact SUFFIX].
Qed.

Lemma controls_encode (control : parser_control N T)
  (DECLARED : declared control)
  : L.In (Code.encode_control P control) (FSet.data controls).
Proof.
  unfold controls. rewrite FS.in_fromList_eq_iff. destruct DECLARED.
  - now left.
  - right. rewrite L.in_app_iff. left. unfold ready_controls, B.dollar. rewrite L.in_flat_map.
    exists phase. split; [destruct phase; simpl; auto | ]. rewrite L.in_map_iff. exists t. now split.
  - right. rewrite L.in_app_iff. right. unfold Rules.pop_controls.
    rewrite FS.in_fromList_eq_iff, L.in_flat_map. exists phase. split; [destruct phase; simpl; auto | ].
    rewrite L.in_flat_map. exists (t, (A, omega)). split; [exact REDUCTION | ]. rewrite L.in_map_iff. exists omega'. now split.
Qed.

Lemma controls_decode (control : code)
  (MEMBER : L.In control (FSet.data controls))
  : declared (Code.decode_control P control).
Proof.
  unfold controls in MEMBER. rewrite FS.in_fromList_eq_iff in MEMBER.
  destruct MEMBER as [<- | MEMBER]; [eapply declared_choose | ].
  rewrite L.in_app_iff in MEMBER. destruct MEMBER as [MEMBER | MEMBER].
  - unfold ready_controls, B.dollar in MEMBER. rewrite L.in_flat_map in MEMBER.
    destruct MEMBER as (phase & PHASE & MEMBER). rewrite L.in_map_iff in MEMBER.
    destruct MEMBER as (t & <- & TOKEN). rewrite ready_control_roundtrip by exact TOKEN. now eapply declared_ready.
  - unfold Rules.pop_controls in MEMBER. rewrite FS.in_fromList_eq_iff, L.in_flat_map in MEMBER.
    destruct MEMBER as (phase & PHASE & MEMBER). rewrite L.in_flat_map in MEMBER.
    destruct MEMBER as ([t [A omega]] & REDUCTION & MEMBER). rewrite L.in_map_iff in MEMBER.
    destruct MEMBER as (omega' & <- & SUFFIX).
    rewrite pop_control_roundtrip with (omega := omega) by assumption. eapply declared_pop; [exact REDUCTION | exact SUFFIX].
Qed.

Definition original_query (control : parser_control N T) (q : nat) : list (Pushdown.rule (parser_control N T) nat) :=
  match control with
  | PdsChoose => map (fun t => Pushdown.Replace PdsChoose q (PdsReady PdsPrefix t) q) (parser_tokens P)
  | PdsReady phase t => parser_ready_rules P (parser_tokens P) phase t q
  | PdsPop phase t A omega => pop_once [q] phase t A omega
  end.

Lemma original_query_source (control : parser_control N T) (q : nat) (rho : Pushdown.rule (parser_control N T) nat)
  (RULE : L.In rho (original_query control q))
  : Pushdown.rule_source rho = (control, q).
Proof.
  destruct control as [ | phase t | phase t A omega].
  - unfold original_query in RULE. rewrite L.in_map_iff in RULE. destruct RULE as (t & <- & TOKEN). reflexivity.
  - unfold original_query, parser_ready_rules, parser_freeze_rules, parser_action_rules in RULE. rewrite L.in_app_iff in RULE. destruct RULE as [RULE | RULE].
    + destruct phase; [ | contradiction]. destruct RULE as [<- | []]. reflexivity.
    + destruct (action_at P q t) as [[q' | A omega] | ]; [ | | contradiction].
      * destruct phase, t; try contradiction. destruct RULE as [<- | []]. reflexivity.
      * destruct omega as [ | X omega].
        { destruct (Nat.eqb (goto_at P q A) 0); [contradiction | ]. destruct RULE as [<- | []]. reflexivity. }
        destruct RULE as [<- | []]. reflexivity.
  - unfold original_query, pop_once in RULE. destruct omega as [ | X omega]; simpl in RULE.
    + destruct (Nat.eqb (goto_at P q A) 0); [contradiction | ]. destruct RULE as [<- | []]. reflexivity.
    + destruct RULE as [<- | []]. reflexivity.
Qed.

Lemma original_query_sound (control : parser_control N T) (q : nat) (rho : Pushdown.rule (parser_control N T) nat)
  (DECLARED : declared control)
  (STATE : L.In q (parser_states P))
  (RULE : L.In rho (original_query control q))
  : L.In rho (parser_pushdown P).
Proof.
  destruct DECLARED.
  - unfold original_query in RULE. unfold parser_pushdown, B.dollar. rewrite L.in_app_iff. left.
    rewrite L.in_flat_map. exists q. now split.
  - eapply parser_ready_rule; [exact TOKEN | exact STATE | exact RULE].
  - eapply parser_pop_rule with (phase := phase) (t := t) (A := A) (omega := omega).
    + now rewrite <- Rules.reductions_spec.
    + rewrite pop_rules_decompose, L.in_flat_map. exists omega'. split; [exact SUFFIX | ].
      unfold original_query, pop_once in RULE. unfold pop_once. destruct omega' as [ | X omega']; simpl in RULE |- *.
      * destruct (Nat.eqb (goto_at P q A) 0) eqn: NONZERO; [contradiction | ]. destruct RULE as [<- | []].
        rewrite L.in_mapMaybe_iff. exists q. split; [exact STATE | ]. now rewrite NONZERO.
      * destruct RULE as [<- | []]. rewrite L.in_map_iff. exists q. now split.
Qed.

Lemma original_rule_query (rho : Pushdown.rule (parser_control N T) nat)
  (RULE : L.In rho (parser_pushdown P))
  : exists control, exists q, declared control /\ L.In q (parser_states P) /\ L.In rho (original_query control q).
Proof.
  unfold parser_pushdown, B.dollar in RULE. rewrite !L.in_app_iff in RULE.
  destruct RULE as [RULE | [RULE | RULE]].
  - rewrite L.in_flat_map in RULE. destruct RULE as (q & STATE & RULE).
    rewrite L.in_map_iff in RULE. destruct RULE as (t & <- & TOKEN).
    exists PdsChoose, q. splits; [eapply declared_choose | exact STATE | ].
    unfold original_query. rewrite L.in_map_iff. exists t. now split.
  - rewrite L.in_flat_map in RULE. destruct RULE as (phase & PHASE & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as (t & TOKEN & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as (q & STATE & RULE).
    exists (PdsReady phase t), q. splits; [now eapply declared_ready | exact STATE | exact RULE].
  - rewrite L.in_flat_map in RULE. destruct RULE as (phase & PHASE & RULE).
    rewrite L.in_flat_map in RULE. destruct RULE as ([t [A omega]] & REDUCTION & RULE).
    rewrite <- Rules.reductions_spec in REDUCTION.
    rewrite pop_rules_decompose, L.in_flat_map in RULE. destruct RULE as (omega' & SUFFIX & RULE).
    assert (DECLARED : declared (PdsPop phase t A (parser_pop_shape omega'))).
    { eapply declared_pop; [exact REDUCTION | exact SUFFIX]. }
    unfold pop_once in RULE. destruct omega' as [ | X omega']; simpl in RULE.
    + rewrite L.in_mapMaybe_iff in RULE. destruct RULE as (q & STATE & EQ).
      destruct (Nat.eqb (goto_at P q A) 0) eqn: NONZERO; [discriminate | ]. injection EQ as <-.
      exists (PdsPop phase t A []), q. splits; [exact DECLARED | exact STATE | ].
      unfold original_query, pop_once. simpl. rewrite NONZERO. now left.
    + rewrite L.in_map_iff in RULE. destruct RULE as (q & <- & STATE).
      exists (PdsPop phase t A (parser_pop_shape (X :: omega'))), q. splits; [exact DECLARED | exact STATE | ]. now left.
Qed.

Lemma reduction_token (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T))
  (REDUCTION : L.In (t, (A, omega)) (Rules.reductions P))
  : L.In t (parser_tokens P).
Proof.
  unfold Rules.reductions, B.dollar in REDUCTION. rewrite L.in_concat in REDUCTION.
  destruct REDUCTION as (values & ROW & MEMBER). rewrite L.in_map_iff in ROW.
  destruct ROW as (row & <- & ROW). rewrite L.in_mapMaybe_iff in MEMBER.
  destruct MEMBER as ([t' a] & CELL & EQ). simpl in EQ.
  destruct a as [[q | A' omega'] | ]; try discriminate. injection EQ as <- <- <-.
  unfold parser_tokens. rewrite in_dedup_iff. right.
  rewrite generation_lookaheads_member, L.in_concat. exists (map fst row). split.
  - now eapply L.in_map.
  - change (L.In (fst (t', Some (Reduce A' omega'))) (map fst row)). now eapply L.in_map.
Qed.

Lemma original_query_bounds (control : parser_control N T) (q : nat) (rho : Pushdown.rule (parser_control N T) nat)
  (DECLARED : declared control)
  (STATE : L.In q (parser_states P))
  (RULE : L.In rho (original_query control q))
  : declared (Pushdown.rule_target rho) /\ (forall q', L.In q' (PushdownNumbering.rule_symbols rho) -> L.In q' (parser_states P)).
Proof.
  destruct DECLARED.
  - unfold original_query in RULE. rewrite L.in_map_iff in RULE. destruct RULE as (t & <- & TOKEN).
    split; [now eapply declared_ready | ]. intros q' [<- | [<- | []]]; exact STATE.
  - unfold original_query, parser_ready_rules, parser_freeze_rules, parser_action_rules in RULE. rewrite L.in_app_iff in RULE. destruct RULE as [RULE | RULE].
    + destruct phase; [ | contradiction]. destruct RULE as [<- | []].
      split; [now eapply declared_ready | ]. intros q' [<- | [<- | []]]; exact STATE.
    + destruct (action_at P q t) as [[q' | A omega] | ] eqn: ACTION; [ | | contradiction].
      * destruct phase; [ | contradiction]. destruct t as [ | t]; [contradiction | ].
        destruct RULE as [<- | []].
        split; [eapply declared_choose | ]. intros q'' [<- | [<- | [<- | []]]]; try exact STATE.
        eapply parser_states_shift. exact ACTION.
      * obtain REDUCTION with ACTION by parser_reductions_action. rewrite <- Rules.reductions_spec in REDUCTION.
        destruct omega as [ | X omega].
        { destruct (Nat.eqb (goto_at P q A) 0) eqn: NONZERO; [contradiction | ]. destruct RULE as [<- | []].
          split; [now eapply declared_ready | ]. intros q' [<- | [<- | [<- | []]]]; try exact STATE.
          eapply parser_states_goto. now rewrite <- Nat.eqb_neq.
        }
        destruct RULE as [<- | []]. split.
        { eapply declared_pop with (omega := X :: omega); [exact REDUCTION | ].
          eapply Rules.suffixes_tail. simpl. now left.
        }
        intros q' [<- | []]. exact STATE.
  - unfold original_query, pop_once in RULE. destruct omega' as [ | X omega']; simpl in RULE.
    + destruct (Nat.eqb (goto_at P q A) 0) eqn: NONZERO; [contradiction | ]. destruct RULE as [<- | []].
      split.
      * eapply declared_ready. eapply reduction_token. exact REDUCTION.
      * intros q' [<- | [<- | [<- | []]]]; try exact STATE. eapply parser_states_goto. now rewrite <- Nat.eqb_neq.
    + destruct RULE as [<- | []]. split.
      * eapply declared_pop; [exact REDUCTION | ]. eapply Rules.suffixes_tail. exact SUFFIX.
      * intros q' [<- | []]. exact STATE.
Qed.

Lemma original_rule_bounds (rho : Pushdown.rule (parser_control N T) nat)
  (RULE : L.In rho (parser_pushdown P))
  : (forall control, L.In control (PushdownNumbering.rule_states rho) -> declared control) /\ (forall q, L.In q (PushdownNumbering.rule_symbols rho) -> L.In q (parser_states P)).
Proof.
  obtain (control & q & DECLARED & STATE & RULE') with RULE by original_rule_query.
  obtain (TARGET & SYMBOLS) with DECLARED STATE RULE' by original_query_bounds.
  obtain SOURCE with RULE' by original_query_source. split; [ | exact SYMBOLS].
  destruct rho; simpl in SOURCE, TARGET |- *; injection SOURCE as -> ->; intros control' [<- | [<- | []]]; assumption.
Qed.

End QUERY.

End Controls.

Module Rows.

Section CACHE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation code := Code.control_code.

Definition row {Q : Type} (encode : parser_control N T -> Q) (decode : Q -> parser_control N T) (action : T_aug T -> BinNums.N -> option (PGS.action N T)) (goto : BinNums.N -> N_aug N -> BinNums.N) (targets : list Q) (control : Q) : BinNums.N -> list (Pushdown.rule Q BinNums.N) :=
  match decode control with
  | PdsChoose => fun q => map (fun target => Pushdown.Replace control q target q) targets
  | PdsReady phase t => Rules.ready_rules encode action goto targets phase t
  | PdsPop phase t A [] =>
    let control' := encode (PdsReady phase t) in
    fun q => let q' := goto q A in if N.eqb q' 0 then [] else [Pushdown.Push control q control' q' q]
  | PdsPop phase t A (_ :: omega) =>
    let control' := encode (PdsPop phase t A omega) in
    fun q => [Pushdown.Pop control q control']
  end.

Lemma row_encode {Q : Type} (encode : parser_control N T -> Q) (decode : Q -> parser_control N T) (control : parser_control N T) (q : nat)
  (ROUNDTRIP : decode (encode control) = control)
  : row encode decode (Compact.indexed_action P) (Compact.indexed_goto P) (map (fun t => encode (PdsReady PdsPrefix t)) (parser_tokens P)) (encode control) (N.of_nat q) = map (PushdownNumbering.map_rule encode N.of_nat) (Controls.original_query P control q).
Proof.
  unfold row. rewrite ROUNDTRIP. destruct control as [ | phase t | phase t A omega].
  - unfold Controls.original_query. now rewrite !L.map_map.
  - eapply Rules.ready_rules_spec.
  - destruct omega as [ | X omega]; [ | reflexivity].
    rewrite Compact.indexed_goto_spec, Nat2N.id.
    unfold Controls.original_query, Controls.pop_once. simpl. destruct (goto_at P q A) as [ | q']; reflexivity.
Qed.

End CACHE.

End Rows.

Module Query.

Section QUERY.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Context {Q : Type} {Q_isPoset : isPoset Q} {Q_HsOrd : HsOrd Q}.
Variable encode : parser_control N T -> Q.
Variable decode : Q -> parser_control N T.
Variable allowed : fset Q.
Variable qs : fset BinNums.N.
Hypothesis ENCODE : forall control, Controls.declared P control -> L.In (encode control) (FSet.data allowed).
Hypothesis DECODE : forall control, L.In control (FSet.data allowed) -> Controls.declared P (decode control) /\ encode (decode control) = control.
Hypothesis ROUNDTRIP : forall control, Controls.declared P control -> decode (encode control) = control.
Hypothesis STATES : forall q, L.In q (FSet.data qs) <-> L.In (N.to_nat q) (parser_states P).

Definition query : Q * BinNums.N -> list (Pushdown.rule Q BinNums.N) :=
  let HACK go := go (FPM.tabulate (Rows.row encode decode (Compact.indexed_action P) (Compact.indexed_goto P) (map (fun t => encode (PdsReady PdsPrefix t)) (parser_tokens P))) (FSet.data allowed)) in
  HACK $ fun rows => fun '(control, q) => if FS.mem q qs then maybe [] (fun go => go q) (FPM.lookup control rows) else [].

Lemma query_encode (control : parser_control N T) (q : nat)
  (DECLARED : Controls.declared P control)
  (STATE : L.In q (parser_states P))
  : query (encode control, N.of_nat q) = map (PushdownNumbering.map_rule encode N.of_nat) (Controls.original_query P control q).
Proof.
  assert (STATE' : FS.mem (N.of_nat q) qs = true).
  { rewrite FS.mem_eq_spec, STATES, Nat2N.id. exact STATE. }
  unfold query, B.dollar. rewrite STATE', FPM.lookup_tabulate.
  destruct (L.in_dec _ (encode control) (FSet.data allowed)) as [MEMBER | ABSENT].
  - cbn [maybe]. eapply Rows.row_encode. now eapply ROUNDTRIP.
  - exfalso. eapply ABSENT. now eapply ENCODE.
Qed.

Lemma query_sound (head : Q * BinNums.N) (rho : Pushdown.rule Q BinNums.N)
  (RULE : L.In rho (query head))
  : L.In rho (map (PushdownNumbering.map_rule encode N.of_nat) (parser_pushdown P)) /\ Pushdown.rule_source rho = head.
Proof.
  destruct head as [control q].
  destruct (FS.mem q qs) eqn: STATE.
  - destruct (L.in_dec (HsOrd_implies_EqDec Q_HsOrd) control (FSet.data allowed)) as [CONTROL | ABSENT].
    + obtain [DECLARED SAME] with CONTROL by DECODE.
      rewrite FS.mem_eq_spec, STATES in STATE.
      assert (QUERY : query (control, q) = map (PushdownNumbering.map_rule encode N.of_nat) (Controls.original_query P (decode control) (N.to_nat q))).
      { rewrite <- SAME at 1. rewrite <- N2Nat.id with (a := q) at 1. now eapply query_encode. }
      rewrite QUERY, L.in_map_iff in RULE. destruct RULE as (rho' & <- & RULE). split.
      * eapply L.in_map. eapply Controls.original_query_sound; [exact DECLARED | exact STATE | exact RULE].
      * obtain SOURCE with RULE by Controls.original_query_source.
        destruct rho'; simpl in SOURCE |- *; injection SOURCE as -> ->; rewrite SAME; now rewrite N2Nat.id.
    + unfold query, B.dollar in RULE. rewrite STATE, FPM.lookup_tabulate in RULE.
      destruct (L.in_dec _ control (FSet.data allowed)); contradiction.
  - unfold query, B.dollar in RULE. rewrite STATE in RULE. contradiction.
Qed.

Lemma query_complete (rho : Pushdown.rule (parser_control N T) nat)
  (RULE : L.In rho (parser_pushdown P))
  : L.In (PushdownNumbering.map_rule encode N.of_nat rho) (query (encode (fst (Pushdown.rule_source rho)), N.of_nat (snd (Pushdown.rule_source rho)))).
Proof.
  obtain (control & q & DECLARED & STATE & RULE') with RULE by Controls.original_rule_query.
  obtain SOURCE with RULE' by Controls.original_query_source. rewrite SOURCE. cbn [fst snd].
  rewrite query_encode by assumption. now eapply L.in_map.
Qed.

Lemma query_spec (head : Q * BinNums.N) (rho : Pushdown.rule Q BinNums.N)
  : L.In rho (query head) <-> (L.In rho (map (PushdownNumbering.map_rule encode N.of_nat) (parser_pushdown P)) /\ Pushdown.rule_source rho = head).
Proof.
  split; [eapply query_sound | ]. intros [RULE <-]. rewrite L.in_map_iff in RULE.
  destruct RULE as (rho' & <- & RULE). obtain MEMBER with RULE by query_complete.
  destruct rho'; exact MEMBER.
Qed.

End QUERY.

End Query.

Module Numbering.

#[local] Open Scope type_scope.

Section CODE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation code := Code.control_code.

Definition items : list code :=
  FSet.data (Controls.controls P) ++ Rules.goto_keys P (Code.encode_control P).

Definition number : code -> BinNums.N :=
  BinaryNumbering.encode items.

Definition unnumber : BinNums.N -> code :=
  BinaryNumbering.decode items (Code.encode_control P PdsChoose).

Definition actual_codes : list BinNums.N :=
  FSet.data (FS.fromList (map number (FSet.data (Controls.controls P)))).

Definition encode_with (number' : code -> BinNums.N) : parser_control N T -> BinNums.N :=
  let HACK go := go (Code.encode_control P) in
  HACK $ fun encode => fun control => number' (encode control).

Definition decode_with (unnumber' : BinNums.N -> code) : BinNums.N -> parser_control N T :=
  let HACK go := go (Code.decode_control P) in
  HACK $ fun decode => fun control => decode (unnumber' control).

Definition encode : parser_control N T -> BinNums.N :=
  encode_with number.

Definition decode : BinNums.N -> parser_control N T :=
  decode_with unnumber.

Definition head_rules : list (Pushdown.rule BinNums.N BinNums.N) :=
  Rules.head_rules P encode decode.

Corollary items_controls (control : code)
  (MEMBER : L.In control (FSet.data (Controls.controls P)))
  : L.In control items.
Proof.
  unfold items. rewrite L.in_app_iff. now left.
Qed.

Lemma items_goto (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T))
  (REDUCTION : L.In (t, (A, omega)) (Rules.reductions P))
  : L.In (Code.encode_control P (PdsPop PdsPrefix EOF A [])) items.
Proof.
  unfold items. rewrite L.in_app_iff. right. unfold Rules.goto_keys.
  rewrite FS.in_fromList_eq_iff, L.in_map_iff. exists (t, (A, omega)). now split.
Qed.

Corollary unnumber_number (control : code)
  (MEMBER : L.In control items)
  : unnumber (number control) = control.
Proof.
  eapply BinaryNumbering.decode_encode. exact MEMBER.
Qed.

Lemma decode_encode (control : parser_control N T)
  (DECLARED : Controls.declared P control)
  : decode (encode control) = control.
Proof.
  unfold decode, encode, decode_with, encode_with, B.dollar.
  rewrite unnumber_number.
  - now eapply Controls.declared_roundtrip.
  - eapply items_controls. now eapply Controls.controls_encode.
Qed.

Lemma actual_codes_spec (q : BinNums.N)
  : L.In q actual_codes <-> (exists control, Controls.declared P control /\ encode control = q).
Proof.
  unfold actual_codes. rewrite FS.in_fromList_eq_iff, L.in_map_iff. split.
  - intros (control & <- & MEMBER). exists (Code.decode_control P control). split.
    + now eapply Controls.controls_decode.
    + unfold encode, encode_with, B.dollar. now rewrite Controls.controls_roundtrip.
  - intros (control & DECLARED & <-). exists (Code.encode_control P control). split.
    + reflexivity.
    + now eapply Controls.controls_encode.
Qed.

Lemma actual_codes_decode (q : BinNums.N)
  (MEMBER : L.In q actual_codes)
  : Controls.declared P (decode q) /\ encode (decode q) = q.
Proof.
  rewrite actual_codes_spec in MEMBER. destruct MEMBER as (control & DECLARED & <-).
  rewrite decode_encode by exact DECLARED. now split.
Qed.

Lemma decode_encode_goto (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T))
  (REDUCTION : L.In (t, (A, omega)) (Rules.reductions P))
  : decode (encode (PdsPop PdsPrefix EOF A [])) = PdsPop PdsPrefix EOF A [].
Proof.
  unfold decode, encode, decode_with, encode_with, B.dollar.
  assert (MEMBER : L.In (Code.encode_control P (PdsPop PdsPrefix EOF A [])) items).
  { eapply items_goto. exact REDUCTION. }
  rewrite unnumber_number by exact MEMBER.
  rewrite Rules.reductions_spec in REDUCTION.
  obtain (TOKEN & NONTERMINAL & WORDS) with REDUCTION by Code.reduction_inside.
  eapply Code.decode_encode_control. intros X [<- | [<- | []]]; [ | exact NONTERMINAL].
  eapply Code.token_inside. unfold parser_tokens. rewrite in_dedup_iff. now left.
Qed.

Lemma rule_roundtrip (rho : Pushdown.rule (parser_control N T) nat)
  (RULE : L.In rho (parser_pushdown P))
  : PushdownNumbering.map_rule decode N.to_nat (PushdownNumbering.map_rule encode N.of_nat rho) = rho.
Proof.
  obtain [CONTROLS STATES] with RULE by Controls.original_rule_bounds.
  eapply PushdownNumbering.map_rule_roundtrip.
  - intros control MEMBER. eapply decode_encode. now eapply CONTROLS.
  - intros q MEMBER. eapply Nat2N.id.
Qed.

Theorem head_rules_spec (rho : Pushdown.rule BinNums.N BinNums.N)
  : L.In rho head_rules <-> (L.In rho (map (PushdownNumbering.map_rule encode N.of_nat) (parser_pushdown P)) /\ Rules.nonpop rho = true).
Proof.
  eapply Rules.head_rules_spec.
  - intros phase t A omega REDUCTION. eapply decode_encode.
    eapply Controls.declared_pop with (omega := omega) (omega' := []); [exact REDUCTION | ].
    rewrite Rules.suffixes_spec. exists omega. now rewrite L.app_nil_r.
  - intros t A omega REDUCTION. eapply decode_encode_goto. exact REDUCTION.
Qed.

End CODE.

End Numbering.

Module Oracle.

#[local] Open Scope type_scope.

Section ORACLE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition allowed : fset BinNums.N :=
  FS.fromList (Numbering.actual_codes P).

Definition states : fset BinNums.N :=
  FS.fromList (Rules.states P).

Definition query : BinNums.N * BinNums.N -> list (Pushdown.rule BinNums.N BinNums.N) :=
  Query.query P (Numbering.encode P) (Numbering.decode P) allowed states.

Definition oracle : BinNums.N * BinNums.N -> list (DemandPop.instruction BinNums.N BinNums.N) :=
  let HACK go := go query in
  HACK $ fun query' => fun head => map DemandPop.instruction_of_rule (query' head).

Definition target : BinNums.N -> bool :=
  let HACK go := go allowed in
  HACK $ fun allowed' => fun control => FS.mem control allowed'.

Definition symbol : BinNums.N -> bool :=
  let HACK go := go states in
  HACK $ fun states' => fun q => FS.mem q states'.

Definition inside : BinNums.N * BinNums.N -> bool :=
  let HACK go := go target symbol in
  HACK $ fun target' => fun symbol' => fun head => target' (fst head) && symbol' (snd head).

Definition semantic_rules : list (Pushdown.rule BinNums.N BinNums.N) :=
  map (PushdownNumbering.map_rule (Numbering.encode P) N.of_nat) (parser_pushdown P).

Lemma query_spec (head : BinNums.N * BinNums.N) (rho : Pushdown.rule BinNums.N BinNums.N)
  : L.In rho (query head) <-> (L.In rho semantic_rules /\ Pushdown.rule_source rho = head).
Proof.
  eapply Query.query_spec.
  - intros control DECLARED. unfold allowed. rewrite FS.in_fromList_eq_iff, Numbering.actual_codes_spec.
    exists control. now split.
  - intros control MEMBER. unfold allowed in MEMBER. rewrite FS.in_fromList_eq_iff in MEMBER.
    now eapply Numbering.actual_codes_decode.
  - eapply Numbering.decode_encode.
  - intros q. unfold states. rewrite FS.in_fromList_eq_iff. now rewrite <- Rules.states_decode_spec.
Qed.

Corollary oracle_spec (head : BinNums.N * BinNums.N) (rho : DemandPop.instruction BinNums.N BinNums.N)
  : L.In rho (oracle head) <-> L.In (DemandCorrespondence.rule_of_instruction head rho) semantic_rules.
Proof.
  eapply DemandCorrespondence.query_instructions. now setoid_rewrite <- query_spec.
Qed.

Lemma rule_bounds (rho : Pushdown.rule BinNums.N BinNums.N)
  (RULE : L.In rho semantic_rules)
  : (forall control, L.In control (PushdownNumbering.rule_states rho) -> target control = true) /\ (forall q, L.In q (PushdownNumbering.rule_symbols rho) -> symbol q = true).
Proof.
  unfold semantic_rules in RULE. rewrite L.in_map_iff in RULE. destruct RULE as (rho' & <- & RULE).
  obtain [CONTROLS STATES] with RULE by Controls.original_rule_bounds. split.
  - intros control MEMBER.
    assert (EQ : PushdownNumbering.rule_states (PushdownNumbering.map_rule (Numbering.encode P) N.of_nat rho') = map (Numbering.encode P) (PushdownNumbering.rule_states rho')) by now destruct rho'.
    rewrite EQ, L.in_map_iff in MEMBER. destruct MEMBER as (control' & <- & MEMBER).
    unfold target, allowed, B.dollar. rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff, Numbering.actual_codes_spec.
    exists control'. split; [now eapply CONTROLS | reflexivity].
  - intros q MEMBER.
    assert (EQ : PushdownNumbering.rule_symbols (PushdownNumbering.map_rule (Numbering.encode P) N.of_nat rho') = map N.of_nat (PushdownNumbering.rule_symbols rho')) by now destruct rho'.
    rewrite EQ, L.in_map_iff in MEMBER. destruct MEMBER as (q' & <- & MEMBER).
    unfold symbol, states, B.dollar. rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff, Rules.states_spec. now eapply STATES.
Qed.

Corollary inside_pair (control : BinNums.N) (q : BinNums.N)
  : inside (control, q) = true <-> (target control = true /\ symbol q = true).
Proof.
  unfold inside, B.dollar. now rewrite <- andb_true_iff.
Qed.

Lemma oracle_bounded (head : BinNums.N * BinNums.N) (rho : DemandPop.instruction BinNums.N BinNums.N)
  (INSIDE : inside head = true)
  (RULE : L.In rho (oracle head))
  : DemandFacts.bounded_instruction inside target rho.
Proof.
  rewrite oracle_spec in RULE. obtain [CONTROLS STATES] with RULE by rule_bounds.
  destruct head as [control q], rho as [control' | [control' q'] | [control' q'] q'']; simpl in CONTROLS, STATES.
  - eapply DemandFacts.bounded_return. eapply CONTROLS. now right; left.
  - eapply DemandFacts.bounded_tail. rewrite inside_pair. split.
    + eapply CONTROLS. now right; left.
    + eapply STATES. now right; left.
  - eapply DemandFacts.bounded_call.
    + rewrite inside_pair. split.
      * eapply CONTROLS. now right; left.
      * eapply STATES. now right; left.
    + intros control'' TARGET. rewrite inside_pair. split; [exact TARGET | ].
      eapply STATES. now right; right; left.
Qed.

Corollary answers_spec (head : BinNums.N * BinNums.N) (control : BinNums.N)
  : DemandFacts.answers oracle head control <-> Pushdown.pops semantic_rules (fst head) (snd head) control.
Proof.
  eapply DemandCorrespondence.answers_iff. now setoid_rewrite <- oracle_spec.
Qed.

End ORACLE.

End Oracle.

Module Runtime.

#[local] Abbreviation Head := (BinNums.N * BinNums.N)%type.

#[projections(primitive)]
Record prepared : Type :=
  mk_prepared
  { states : fset BinNums.N
  ; controls : fset BinNums.N
  ; oracle : Head -> list (DemandPop.instruction BinNums.N BinNums.N)
  ; rules : list (Pushdown.rule BinNums.N BinNums.N)
  ; initial : Head
  ; frozen : Head -> bool
  } as data.

Definition normal (qs : fset BinNums.N) (allowed : fset BinNums.N) (query : Head -> list (DemandPop.instruction BinNums.N BinNums.N)) : unit -> SN.hasSN (SN.step_relation (BinaryDemand.step query (fun head => FS.mem (fst head) allowed && FS.mem (snd head) qs) (fun control => FS.mem control allowed))).
Proof.
  intros []. eapply BinaryDemand.step_hasSN with (controls := FSet.data allowed) (symbols := FSet.data qs) (targets := FSet.data allowed).
  - intros control q MEMBER. now rewrite andb_true_iff, !FS.mem_eq_spec in MEMBER.
  - intros control MEMBER. now rewrite FS.mem_eq_spec in MEMBER.
Defined.

Definition check (data : prepared) : option Head :=
  BinaryPushdown.head_bad data.(rules) data.(oracle) (fun head => FS.mem (fst head) data.(controls) && FS.mem (snd head) data.(states)) (fun control => FS.mem control data.(controls)) (normal data.(states) data.(controls) data.(oracle)) data.(initial) data.(frozen).

Section COMPILE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition assemble (qs : fset BinNums.N) (rows : fpmap BinNums.N (BinNums.N -> list (Pushdown.rule BinNums.N BinNums.N))) (rhos : list (Pushdown.rule BinNums.N BinNums.N)) (allowed : fset BinNums.N) (start : Head) (frozen_controls : fset BinNums.N) : prepared :=
  mk_prepared qs allowed (fun head => if FS.mem (snd head) qs then maybe [] (fun go => map DemandPop.instruction_of_rule (go (snd head))) (FPM.lookup (fst head) rows) else []) rhos start (fun head => FS.mem (fst head) frozen_controls).

Definition prepare (qs : fset BinNums.N) (encode : parser_control N T -> BinNums.N) (decode : BinNums.N -> parser_control N T) (codes : list BinNums.N) : prepared :=
  assemble qs (FPM.tabulate (Rows.row encode decode (Compact.indexed_action P) (Compact.indexed_goto P) (map (fun t => encode (PdsReady PdsPrefix t)) (parser_tokens P))) codes) (Rules.head_rules P encode decode) (FS.fromList codes) (encode PdsChoose, N.of_nat P.(start_state)) (FS.fromList (filter (fun control => parser_control_frozen (decode control)) codes)).

Definition number_setup (controls : list Code.control_code) (qs : fset BinNums.N) (encode : parser_control N T -> Code.control_code) (decode : Code.control_code -> parser_control N T) (number : Code.control_code -> BinNums.N) (unnumber : BinNums.N -> Code.control_code) : prepared :=
  prepare qs (fun control => number (encode control)) (fun control => decode (unnumber control)) (map number controls).

Definition setup_controls (controls : list Code.control_code) (qs : fset BinNums.N) (encode : parser_control N T -> Code.control_code) (decode : Code.control_code -> parser_control N T) : prepared :=
  let HACK go := go (controls ++ Rules.goto_keys P encode) in
  HACK $ fun items => number_setup controls qs encode decode (BinaryNumbering.encode items) (BinaryNumbering.decode items (encode PdsChoose)).

Definition compile : prepared :=
  setup_controls (FSet.data (Controls.controls P)) (FS.fromList (Rules.states P)) (Code.encode_control P) (Code.decode_control P).

End COMPILE.

End Runtime.

Module Facts.

#[local] Open Scope type_scope.

Section FROZEN.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition frozen (control : BinNums.N) : bool :=
  parser_control_frozen (Numbering.decode P control).

Definition semantic_rules : list (Pushdown.rule BinNums.N BinNums.N) :=
  filter (fun rho => frozen (fst (Pushdown.rule_source rho))) (Oracle.semantic_rules P).

Definition head_rules : list (Pushdown.rule BinNums.N BinNums.N) :=
  filter (fun rho => frozen (fst (Pushdown.rule_source rho))) (Numbering.head_rules P).

Lemma step_frozen (state : BinNums.N * list BinNums.N) (state' : BinNums.N * list BinNums.N)
  (STEP : Pushdown.step (Oracle.semantic_rules P) state state')
  (FROZEN : frozen (fst state) = true)
  : frozen (fst state') = true.
Proof.
  assert (STEP' : Pushdown.step (parser_pushdown P) (Numbering.decode P (fst state), map N.to_nat (snd state)) (Numbering.decode P (fst state'), map N.to_nat (snd state'))).
  { eapply PushdownNumbering.map_step_decode; [ | exact STEP].
    eapply Numbering.rule_roundtrip.
  }
  unfold frozen. eapply parser_pushdown_frozen with (state' := (Numbering.decode P (fst state'), map N.to_nat (snd state'))); [exact STEP' | exact FROZEN].
Qed.

Lemma rule_frozen (rho : Pushdown.rule BinNums.N BinNums.N)
  (RULE : L.In rho (Oracle.semantic_rules P))
  (FROZEN : frozen (fst (Pushdown.rule_source rho)) = true)
  : frozen (Pushdown.rule_target rho) = true.
Proof.
  destruct rho as [q X q' | q X q' Y | q X q' Y Y'].
  - eapply step_frozen with (state := (q, [X])) (state' := (q', [])); [ | exact FROZEN].
    now eapply Pushdown.step_pop.
  - eapply step_frozen with (state := (q, [X])) (state' := (q', [Y])); [ | exact FROZEN].
    now eapply Pushdown.step_replace.
  - eapply step_frozen with (state := (q, [X])) (state' := (q', [Y; Y'])); [ | exact FROZEN].
    now eapply Pushdown.step_push.
Qed.

Lemma pops_frozen (q : BinNums.N) (X : BinNums.N) (q' : BinNums.N)
  (POP : Pushdown.pops (Oracle.semantic_rules P) q X q')
  (FROZEN : frozen q = true)
  : frozen q' = true.
Proof.
  induction POP.
  - eapply rule_frozen with (rho := Pushdown.Pop q X q'); [exact RULE | exact FROZEN].
  - eapply IHPOP. eapply rule_frozen with (rho := Pushdown.Replace q X q' Y); [exact RULE | exact FROZEN].
  - eapply IHPOP2. eapply IHPOP1. eapply rule_frozen with (rho := Pushdown.Push q X q' Y Y'); [exact RULE | exact FROZEN].
Qed.

Lemma head_step_frozen (head : BinNums.N * BinNums.N) (head' : BinNums.N * BinNums.N)
  (STEP : Pushdown.head_step (Oracle.semantic_rules P) head head')
  (FROZEN : frozen (fst head) = true)
  : frozen (fst head') = true.
Proof.
  destruct STEP; simpl in *.
  - eapply rule_frozen with (rho := Pushdown.Replace q X q' Y); [exact RULE | exact FROZEN].
  - eapply rule_frozen with (rho := Pushdown.Push q X q' Y Y'); [exact RULE | exact FROZEN].
  - eapply pops_frozen; [exact POP | ]. eapply rule_frozen with (rho := Pushdown.Push q X q' Y Y'); [exact RULE | exact FROZEN].
Qed.

Lemma pops_restrict (q : BinNums.N) (X : BinNums.N) (q' : BinNums.N)
  (POP : Pushdown.pops (Oracle.semantic_rules P) q X q')
  (FROZEN : frozen q = true)
  : Pushdown.pops semantic_rules q X q'.
Proof.
  induction POP.
  - eapply Pushdown.pops_pop. unfold semantic_rules. rewrite L.filter_In. split; [exact RULE | exact FROZEN].
  - eapply Pushdown.pops_replace.
    + unfold semantic_rules. rewrite L.filter_In. split; [exact RULE | exact FROZEN].
    + eapply IHPOP. eapply rule_frozen with (rho := Pushdown.Replace q X q' Y); [exact RULE | exact FROZEN].
  - eapply Pushdown.pops_push.
    + unfold semantic_rules. rewrite L.filter_In. split; [exact RULE | exact FROZEN].
    + eapply IHPOP1. eapply rule_frozen with (rho := Pushdown.Push q X q' Y Y'); [exact RULE | exact FROZEN].
    + eapply IHPOP2. eapply pops_frozen; [exact POP1 | ]. eapply rule_frozen with (rho := Pushdown.Push q X q' Y Y'); [exact RULE | exact FROZEN].
Qed.

Lemma pops_iff (q : BinNums.N) (X : BinNums.N) (q' : BinNums.N)
  (FROZEN : frozen q = true)
  : Pushdown.pops semantic_rules q X q' <-> Pushdown.pops (Oracle.semantic_rules P) q X q'.
Proof.
  split.
  - intros POP. eapply PushdownNumbering.pops_incl; [ | exact POP].
    intros rho RULE. unfold semantic_rules in RULE. now rewrite L.filter_In in RULE.
  - intros POP. eapply pops_restrict; [exact POP | exact FROZEN].
Qed.

Lemma head_step_iff (head : BinNums.N * BinNums.N) (head' : BinNums.N * BinNums.N)
  : Pushdown.head_step semantic_rules head head' <-> (Pushdown.head_step (Oracle.semantic_rules P) head head' /\ frozen (fst head) = true).
Proof.
  split.
  - intros STEP. split.
    + eapply PushdownNumbering.head_step_incl; [ | exact STEP].
      intros rho RULE. unfold semantic_rules in RULE. now rewrite L.filter_In in RULE.
    + destruct STEP; unfold semantic_rules in RULE; rewrite L.filter_In in RULE; exact (proj2 RULE).
  - intros [STEP FROZEN]. destruct STEP; simpl in FROZEN.
    + eapply Pushdown.head_replace. unfold semantic_rules. rewrite L.filter_In. split; [exact RULE | exact FROZEN].
    + eapply Pushdown.head_push_first with (Y' := Y'). unfold semantic_rules. rewrite L.filter_In. split; [exact RULE | exact FROZEN].
    + eapply Pushdown.head_push_second with (q' := q') (Y := Y).
      * unfold semantic_rules. rewrite L.filter_In. split; [exact RULE | exact FROZEN].
      * eapply pops_restrict; [exact POP | ]. eapply rule_frozen with (rho := Pushdown.Push q X q' Y Y'); [exact RULE | exact FROZEN].
Qed.

Lemma head_rules_spec (rho : Pushdown.rule BinNums.N BinNums.N)
  : L.In rho head_rules <-> (L.In rho semantic_rules /\ Rules.nonpop rho = true).
Proof.
  unfold head_rules, semantic_rules. rewrite !L.filter_In, Numbering.head_rules_spec.
  unfold Oracle.semantic_rules. tauto.
Qed.

Lemma push_target_frozen (q : BinNums.N) (X : BinNums.N) (q' : BinNums.N) (Y : BinNums.N) (Y' : BinNums.N)
  (RULE : L.In (Pushdown.Push q X q' Y Y') head_rules)
  : frozen q' = true.
Proof.
  rewrite head_rules_spec in RULE. destruct RULE as [RULE _].
  unfold semantic_rules in RULE. rewrite L.filter_In in RULE. destruct RULE as [RULE FROZEN].
  eapply rule_frozen with (rho := Pushdown.Push q X q' Y Y'); [exact RULE | exact FROZEN].
Qed.

Definition encode_head (head : parser_control N T * nat) : BinNums.N * BinNums.N :=
  (Numbering.encode P (fst head), N.of_nat (snd head)).

Definition decode_head (head : BinNums.N * BinNums.N) : parser_control N T * nat :=
  (Numbering.decode P (fst head), N.to_nat (snd head)).

Corollary frozen_encode (control : parser_control N T)
  (DECLARED : Controls.declared P control)
  : frozen (Numbering.encode P control) = parser_control_frozen control.
Proof.
  unfold frozen. now rewrite Numbering.decode_encode.
Qed.

Lemma head_roundtrip (head : parser_control N T * nat)
  (DECLARED : Controls.declared P (fst head))
  : decode_head (encode_head head) = head.
Proof.
  destruct head as [control q]. unfold decode_head, encode_head. simpl in *.
  rewrite Numbering.decode_encode by exact DECLARED. now rewrite Nat2N.id.
Qed.

Lemma original_rule_declared (rho : Pushdown.rule (parser_control N T) nat)
  (RULE : L.In rho (parser_pushdown P))
  : Controls.declared P (fst (Pushdown.rule_source rho)) /\ Controls.declared P (Pushdown.rule_target rho).
Proof.
  obtain [CONTROLS STATES] with RULE by Controls.original_rule_bounds. split.
  - eapply CONTROLS. destruct rho; simpl; now left.
  - eapply CONTROLS. destruct rho; simpl; right; now left.
Qed.

Lemma original_pops_declared (control : parser_control N T) (q : nat) (control' : parser_control N T)
  (POP : Pushdown.pops (parser_pushdown P) control q control')
  : Controls.declared P control /\ Controls.declared P control'.
Proof.
  induction POP.
  - eapply original_rule_declared with (rho := Pushdown.Pop q X q'). exact RULE.
  - obtain [SOURCE TARGET] with RULE by original_rule_declared. split; [exact SOURCE | exact (proj2 IHPOP)].
  - obtain [SOURCE TARGET] with RULE by original_rule_declared. split; [exact SOURCE | exact (proj2 IHPOP2)].
Qed.

Lemma original_head_step_declared (head : parser_control N T * nat) (head' : parser_control N T * nat)
  (STEP : Pushdown.head_step (parser_pushdown P) head head')
  : Controls.declared P (fst head) /\ Controls.declared P (fst head').
Proof.
  destruct STEP.
  - eapply original_rule_declared with (rho := Pushdown.Replace q X q' Y). exact RULE.
  - eapply original_rule_declared with (rho := Pushdown.Push q X q' Y Y'). exact RULE.
  - obtain [SOURCE TARGET] with RULE by original_rule_declared.
    obtain [SOURCE' TARGET'] with POP by original_pops_declared. split; [exact SOURCE | exact TARGET'].
Qed.

Lemma original_head_reachable_declared (head : parser_control N T * nat)
  (REACHED : rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head)
  : Controls.declared P (fst head).
Proof.
  induction REACHED.
  - eapply Controls.declared_choose.
  - obtain [SOURCE TARGET] with STEP by original_head_step_declared. exact TARGET.
Qed.

Corollary initial_roundtrip
  : decode_head (encode_head (PdsChoose, P.(start_state))) = (PdsChoose, P.(start_state)).
Proof.
  eapply head_roundtrip. eapply Controls.declared_choose.
Qed.

Corollary head_step_encode (head : parser_control N T * nat) (head' : parser_control N T * nat)
  (STEP : Pushdown.head_step (parser_pushdown P) head head')
  : Pushdown.head_step (Oracle.semantic_rules P) (encode_head head) (encode_head head').
Proof.
  eapply PushdownNumbering.map_head_step. exact STEP.
Defined.

Lemma head_step_decode (head : BinNums.N * BinNums.N) (head' : BinNums.N * BinNums.N)
  (STEP : Pushdown.head_step (Oracle.semantic_rules P) head head')
  : Pushdown.head_step (parser_pushdown P) (decode_head head) (decode_head head').
Proof.
  eapply PushdownNumbering.map_head_step_decode; [ | exact STEP].
  eapply Numbering.rule_roundtrip.
Qed.

End FROZEN.

End Facts.

Module RuntimeSpec.

Section COMPILE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Corollary compile_states
  : (Runtime.compile P).(Runtime.states) = Oracle.states P.
Proof.
  reflexivity.
Qed.

Lemma compile_controls_data
  : FSet.data (Runtime.compile P).(Runtime.controls) = FSet.data (Oracle.allowed P).
Proof.
  change (FSet.data (FS.fromList (map (Numbering.number P) (FSet.data (Controls.controls P)))) = FSet.data (Oracle.allowed P)).
  rewrite <- FS.data_eq_iff, FS.eq_spec. intros control. rewrite !FS.In_eq_iff.
  unfold Oracle.allowed, Numbering.actual_codes. rewrite !FS.in_fromList_eq_iff. reflexivity.
Qed.

Lemma compile_controls_mem (control : BinNums.N)
  : FS.mem control (Runtime.compile P).(Runtime.controls) = FS.mem control (Oracle.allowed P).
Proof.
  destruct (FS.mem control (Runtime.compile P).(Runtime.controls)) eqn: MEMBER.
  - symmetry. rewrite FS.mem_eq_spec. rewrite FS.mem_eq_spec in MEMBER. now rewrite <- compile_controls_data.
  - symmetry. rewrite FS.mem_eq_spec. rewrite FS.mem_eq_spec in MEMBER. now rewrite <- compile_controls_data.
Qed.

Corollary compile_target (control : BinNums.N)
  : FS.mem control (Runtime.compile P).(Runtime.controls) = Oracle.target P control.
Proof.
  eapply compile_controls_mem.
Qed.

Corollary compile_symbol (q : BinNums.N)
  : FS.mem q (Runtime.compile P).(Runtime.states) = Oracle.symbol P q.
Proof.
  reflexivity.
Qed.

Corollary compile_inside (head : BinNums.N * BinNums.N)
  : FS.mem (fst head) (Runtime.compile P).(Runtime.controls) && FS.mem (snd head) (Runtime.compile P).(Runtime.states) = Oracle.inside P head.
Proof.
  rewrite compile_target, compile_symbol. reflexivity.
Qed.

Corollary compile_rules
  : (Runtime.compile P).(Runtime.rules) = Numbering.head_rules P.
Proof.
  reflexivity.
Qed.

Corollary compile_initial
  : (Runtime.compile P).(Runtime.initial) = (Numbering.encode P PdsChoose, N.of_nat P.(start_state)).
Proof.
  reflexivity.
Qed.

Lemma compile_oracle (head : BinNums.N * BinNums.N)
  : (Runtime.compile P).(Runtime.oracle) head = Oracle.oracle P head.
Proof.
  destruct head as [control q].
  change ((if FS.mem q (Oracle.states P) then maybe [] (fun go => map DemandPop.instruction_of_rule (go q)) (FPM.lookup control (FPM.tabulate (Rows.row (Numbering.encode P) (Numbering.decode P) (Compact.indexed_action P) (Compact.indexed_goto P) (map (fun t => Numbering.encode P (PdsReady PdsPrefix t)) (parser_tokens P))) (map (Numbering.number P) (FSet.data (Controls.controls P))))) else []) = Oracle.oracle P (control, q)).
  unfold Oracle.oracle, Oracle.query, Query.query, B.dollar.
  destruct (FS.mem q (Oracle.states P)); [ | reflexivity].
  rewrite !FPM.lookup_tabulate.
  destruct (L.in_dec _ control (map (Numbering.number P) (FSet.data (Controls.controls P)))) as [MEMBER | ABSENT].
  - destruct (L.in_dec _ control (FSet.data (Oracle.allowed P))) as [MEMBER' | ABSENT']; [reflexivity | ].
    exfalso. eapply ABSENT'. unfold Oracle.allowed, Numbering.actual_codes. now rewrite !FS.in_fromList_eq_iff.
  - destruct (L.in_dec _ control (FSet.data (Oracle.allowed P))) as [MEMBER | ABSENT']; [ | reflexivity].
    exfalso. eapply ABSENT. unfold Oracle.allowed, Numbering.actual_codes in MEMBER. now rewrite !FS.in_fromList_eq_iff in MEMBER.
Qed.

Lemma compile_frozen_spec (head : BinNums.N * BinNums.N)
  : (Runtime.compile P).(Runtime.frozen) head = true <-> (Oracle.target P (fst head) = true /\ parser_control_frozen (Numbering.decode P (fst head)) = true).
Proof.
  change (FS.mem (fst head) (FS.fromList (filter (fun control => parser_control_frozen (Numbering.decode P control)) (map (Numbering.number P) (FSet.data (Controls.controls P))))) = true <-> (Oracle.target P (fst head) = true /\ parser_control_frozen (Numbering.decode P (fst head)) = true)).
  unfold Oracle.target, Oracle.allowed, Numbering.actual_codes, B.dollar.
  rewrite !FS.mem_eq_spec, !FS.in_fromList_eq_iff, L.filter_In. reflexivity.
Qed.

Lemma compile_frozen (head : BinNums.N * BinNums.N)
  (TARGET : Oracle.target P (fst head) = true)
  : (Runtime.compile P).(Runtime.frozen) head = parser_control_frozen (Numbering.decode P (fst head)).
Proof.
  destruct (parser_control_frozen (Numbering.decode P (fst head))) eqn: FROZEN.
  - rewrite compile_frozen_spec. now split.
  - destruct ((Runtime.compile P).(Runtime.frozen) head) eqn: FROZEN'; [ | reflexivity].
    rewrite compile_frozen_spec in FROZEN'. destruct FROZEN' as [_ FROZEN']. congruence.
Qed.

End COMPILE.

End RuntimeSpec.

Module Fallback.

Section CHECK.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable data : Runtime.prepared.
Hypothesis RULES : data.(Runtime.rules) = Numbering.head_rules P.
Hypothesis ORACLE : forall head, data.(Runtime.oracle) head = Oracle.oracle P head.
Hypothesis INSIDE : forall head, FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states) = Oracle.inside P head.
Hypothesis TARGET : forall control, FS.mem control data.(Runtime.controls) = Oracle.target P control.
Hypothesis INITIAL : data.(Runtime.initial) = (Numbering.encode P PdsChoose, N.of_nat P.(start_state)).
Hypothesis FROZEN : forall head, data.(Runtime.frozen) head = true <-> (Oracle.target P (fst head) = true /\ parser_control_frozen (Numbering.decode P (fst head)) = true).

Corollary head_rules_spec (rho : Pushdown.rule BinNums.N BinNums.N)
  : L.In rho data.(Runtime.rules) <-> (L.In rho (Oracle.semantic_rules P) /\ match rho with Pushdown.Pop _ _ _ => False | _ => True end).
Proof.
  rewrite RULES, Numbering.head_rules_spec. unfold Oracle.semantic_rules. destruct rho; simpl; intuition congruence.
Qed.

Corollary oracle_spec (head : BinNums.N * BinNums.N) (rho : DemandPop.instruction BinNums.N BinNums.N)
  : L.In rho (data.(Runtime.oracle) head) <-> L.In (DemandCorrespondence.rule_of_instruction head rho) (Oracle.semantic_rules P).
Proof.
  rewrite ORACLE. now rewrite <- Oracle.oracle_spec.
Qed.

Lemma oracle_bounded (head : BinNums.N * BinNums.N)
  (MEMBER : FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states) = true)
  : forall rho, L.In rho (data.(Runtime.oracle) head) -> DemandFacts.bounded_instruction (fun head => FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states)) (fun control => FS.mem control data.(Runtime.controls)) rho.
Proof.
  intros rho RULE. rewrite INSIDE in MEMBER. rewrite ORACLE in RULE.
  obtain BOUND with MEMBER RULE by Oracle.oracle_bounded.
  destruct BOUND.
  - econs. now rewrite TARGET.
  - econs. now rewrite INSIDE.
  - econs.
    + now rewrite INSIDE.
    + intros control MEMBER'. rewrite INSIDE. eapply RESIDUAL. now rewrite <- TARGET.
Qed.

Lemma roots_inside (head : BinNums.N * BinNums.N)
  (ROOT : L.In head (DemandPushdown.roots data.(Runtime.rules)))
  : FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states) = true.
Proof.
  rewrite INSIDE. unfold DemandPushdown.roots, B.dollar in ROOT.
  rewrite FS.in_fromList_eq_iff, L.in_mapMaybe_iff in ROOT. destruct ROOT as (rho & RULE & EQ).
  destruct rho; try discriminate. injection EQ as <-.
  rewrite head_rules_spec in RULE. destruct RULE as [RULE _].
  obtain [CONTROLS STATES] with RULE by Oracle.rule_bounds.
  rewrite Oracle.inside_pair. split.
  - eapply CONTROLS. now right; left.
  - eapply STATES. now right; left.
Qed.

Lemma pops_target (q : BinNums.N) (X : BinNums.N) (q' : BinNums.N)
  (POP : Pushdown.pops (Oracle.semantic_rules P) q X q')
  : Oracle.target P q' = true.
Proof.
  obtain MEMBER with POP by Pushdown.pops_target. rewrite L.in_map_iff in MEMBER.
  destruct MEMBER as (rho & <- & RULE). obtain [CONTROLS STATES] with RULE by Oracle.rule_bounds.
  eapply CONTROLS. destruct rho; simpl; now right; left.
Qed.

Lemma head_step_target (head : BinNums.N * BinNums.N) (head' : BinNums.N * BinNums.N)
  (STEP : Pushdown.head_step (Oracle.semantic_rules P) head head')
  : Oracle.target P (fst head') = true.
Proof.
  destruct STEP; simpl.
  - obtain [CONTROLS STATES] with RULE by Oracle.rule_bounds. eapply CONTROLS. now right; left.
  - obtain [CONTROLS STATES] with RULE by Oracle.rule_bounds. eapply CONTROLS. now right; left.
  - eapply pops_target. exact POP.
Qed.

Lemma frozen_closed (head : BinNums.N * BinNums.N) (head' : BinNums.N * BinNums.N)
  (FROZEN' : data.(Runtime.frozen) head = true)
  (STEP : Pushdown.head_step (Oracle.semantic_rules P) head head')
  : data.(Runtime.frozen) head' = true.
Proof.
  rewrite FROZEN in FROZEN' |- *. destruct FROZEN' as [MEMBER FROZEN']. split.
  - eapply head_step_target. exact STEP.
  - eapply parser_head_frozen with (head := Facts.decode_head P head) (head' := Facts.decode_head P head'); [exact FROZEN' | ].
    eapply Facts.head_step_decode. exact STEP.
Qed.

Lemma target_encode (control : parser_control N T)
  (DECLARED : Controls.declared P control)
  : Oracle.target P (Numbering.encode P control) = true.
Proof.
  unfold Oracle.target, Oracle.allowed, B.dollar.
  rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff, Numbering.actual_codes_spec.
  exists control. now split.
Qed.

Lemma frozen_encode (head : parser_control N T * nat)
  (DECLARED : Controls.declared P (fst head))
  (FROZEN' : parser_control_frozen (fst head) = true)
  : data.(Runtime.frozen) (Facts.encode_head P head) = true.
Proof.
  rewrite FROZEN. unfold Facts.encode_head. simpl. split.
  - eapply target_encode. exact DECLARED.
  - rewrite Numbering.decode_encode by exact DECLARED. exact FROZEN'.
Qed.

Definition check : option (parser_control N T * nat) :=
  option_map (Facts.decode_head P) (Runtime.check data).

#[local] Opaque Oracle.semantic_rules Numbering.head_rules Oracle.oracle Numbering.encode Numbering.decode parser_pushdown BinaryPushdown.head_bad.

Lemma check_some (head : parser_control N T * nat)
  (FOUND : check = Some head)
  : parser_control_frozen (fst head) = true /\ rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head /\ positive_steps (Pushdown.head_step (parser_pushdown P)) head head.
Proof.
  unfold check in FOUND. destruct (Runtime.check data) as [head' | ] eqn: CHECK; [ | discriminate].
  injection FOUND as <-.
  assert (SPEC : data.(Runtime.frozen) head' = true /\ rtc (Pushdown.head_step (Oracle.semantic_rules P)) data.(Runtime.initial) head' /\ positive_steps (Pushdown.head_step (Oracle.semantic_rules P)) head' head').
  { eapply @BinaryPushdown.head_bad_some.
    - exact head_rules_spec.
    - exact oracle_spec.
    - exact oracle_bounded.
    - exact roots_inside.
    - exact CHECK.
  }
  destruct SPEC as (FROZEN' & REACHED & LOOP). splits.
  - rewrite FROZEN in FROZEN'. exact (proj2 FROZEN').
  - rewrite INITIAL in REACHED.
    pose proof (Facts.initial_roundtrip P) as EQ.
    rewrite <- EQ. eapply rtc_map with (f := Facts.decode_head P); [ | exact REACHED]. eapply Facts.head_step_decode.
  - eapply positive_steps_map with (f := Facts.decode_head P); [ | exact LOOP]. eapply Facts.head_step_decode.
Qed.

Lemma check_none_head_sn (head : parser_control N T * nat)
  (NONE : check = None)
  (DECLARED : Controls.declared P (fst head))
  (REACHED : rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head)
  (FROZEN' : parser_control_frozen (fst head) = true)
  : SN.sn (Pushdown.head_step (parser_pushdown P)) head.
Proof.
  eapply SN.inverse_image_sn with (R' := Pushdown.head_step (Oracle.semantic_rules P)) (f := Facts.encode_head P).
  - eapply Facts.head_step_encode.
  - eapply @BinaryPushdown.head_bad_none_reachable_sn with (head_rules := data.(Runtime.rules)) (oracle := data.(Runtime.oracle)) (inside := fun head => FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states)) (target := fun control => FS.mem control data.(Runtime.controls)) (NORMAL := Runtime.normal data.(Runtime.states) data.(Runtime.controls) data.(Runtime.oracle)) (initial := data.(Runtime.initial)) (frozen := data.(Runtime.frozen)).
    + exact head_rules_spec.
    + exact oracle_spec.
    + exact oracle_bounded.
    + exact roots_inside.
    + eapply frozen_closed.
    + change (Runtime.check data = None). unfold check in NONE. destruct (Runtime.check data); [discriminate | reflexivity].
    + rewrite INITIAL. change (rtc (Pushdown.head_step (Oracle.semantic_rules P)) (Facts.encode_head P (PdsChoose, P.(start_state))) (Facts.encode_head P head)).
      eapply rtc_map with (f := Facts.encode_head P); [ | exact REACHED]. eapply Facts.head_step_encode.
    + eapply frozen_encode; [exact DECLARED | exact FROZEN'].
Defined.

End CHECK.

Section COMPILED.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition compiled_check : option (parser_control N T * nat) :=
  check P (Runtime.compile P).

#[local] Opaque Runtime.compile check.

Lemma compiled_check_some (head : parser_control N T * nat)
  (FOUND : compiled_check = Some head)
  : parser_control_frozen (fst head) = true /\ rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head /\ positive_steps (Pushdown.head_step (parser_pushdown P)) head head.
Proof.
  eapply check_some.
  - eapply RuntimeSpec.compile_rules.
  - eapply RuntimeSpec.compile_oracle.
  - eapply RuntimeSpec.compile_inside.
  - eapply RuntimeSpec.compile_target.
  - eapply RuntimeSpec.compile_initial.
  - now setoid_rewrite <- RuntimeSpec.compile_frozen_spec.
  - exact FOUND.
Qed.

Lemma compiled_check_none_head_sn (head : parser_control N T * nat)
  (NONE : compiled_check = None)
  (REACHED : rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head)
  (FROZEN : parser_control_frozen (fst head) = true)
  : SN.sn (Pushdown.head_step (parser_pushdown P)) head.
Proof.
  eapply check_none_head_sn.
  - eapply RuntimeSpec.compile_rules.
  - eapply RuntimeSpec.compile_oracle.
  - eapply RuntimeSpec.compile_inside.
  - eapply RuntimeSpec.compile_target.
  - eapply RuntimeSpec.compile_initial.
  - eapply RuntimeSpec.compile_frozen_spec.
  - exact NONE.
  - eapply Facts.original_head_reachable_declared. exact REACHED.
  - exact REACHED.
  - exact FROZEN.
Defined.

End COMPILED.

End Fallback.

Module Frozen.

Definition head_rules (data : Runtime.prepared) : list (Pushdown.rule BinNums.N BinNums.N) :=
  filter (fun rho => data.(Runtime.frozen) (Pushdown.rule_source rho)) data.(Runtime.rules).

Definition oracle (data : Runtime.prepared) : BinNums.N * BinNums.N -> list (DemandPop.instruction BinNums.N BinNums.N) :=
  let HACK go := go data.(Runtime.oracle) data.(Runtime.frozen) in
  HACK $ fun query => fun frozen => fun head => if frozen head then query head else [].

Definition check (data : Runtime.prepared) : option (BinNums.N * BinNums.N) :=
  let HACK go := go (oracle data) in
  HACK $ fun query => BinaryPushdown.head_cycle (head_rules data) query (fun head => FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states)) (fun control => FS.mem control data.(Runtime.controls)) (Runtime.normal data.(Runtime.states) data.(Runtime.controls) query).

Section CORRECTNESS.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable data : Runtime.prepared.
Hypothesis RULES : data.(Runtime.rules) = Numbering.head_rules P.
Hypothesis ORACLE : forall head, data.(Runtime.oracle) head = Oracle.oracle P head.
Hypothesis INSIDE : forall head, FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states) = Oracle.inside P head.
Hypothesis TARGET : forall control, FS.mem control data.(Runtime.controls) = Oracle.target P control.
Hypothesis FROZEN : forall head, data.(Runtime.frozen) head = true <-> (Oracle.target P (fst head) = true /\ parser_control_frozen (Numbering.decode P (fst head)) = true).

Definition semantic_rules : list (Pushdown.rule BinNums.N BinNums.N) :=
  filter (fun rho => data.(Runtime.frozen) (Pushdown.rule_source rho)) (Oracle.semantic_rules P).

Lemma semantic_rules_spec (rho : Pushdown.rule BinNums.N BinNums.N)
  : L.In rho semantic_rules <-> L.In rho (Facts.semantic_rules P).
Proof.
  unfold semantic_rules, Facts.semantic_rules. rewrite !L.filter_In, FROZEN.
  unfold Facts.frozen. split.
  - intros [RULE [MEMBER FROZEN']]. now split.
  - intros [RULE FROZEN']. split; [exact RULE | ]. split; [ | exact FROZEN'].
    obtain [CONTROLS STATES] with RULE by Oracle.rule_bounds.
    eapply CONTROLS. destruct rho; simpl; now left.
Qed.

Lemma head_rules_spec (rho : Pushdown.rule BinNums.N BinNums.N)
  : L.In rho (head_rules data) <-> (L.In rho semantic_rules /\ match rho with Pushdown.Pop _ _ _ => False | _ => True end).
Proof.
  unfold head_rules, semantic_rules. rewrite !L.filter_In, RULES, Numbering.head_rules_spec.
  unfold Oracle.semantic_rules. destruct rho; simpl; intuition congruence.
Qed.

Lemma oracle_spec (head : BinNums.N * BinNums.N) (rho : DemandPop.instruction BinNums.N BinNums.N)
  : L.In rho (oracle data head) <-> L.In (DemandCorrespondence.rule_of_instruction head rho) semantic_rules.
Proof.
  unfold oracle, B.dollar, semantic_rules. rewrite L.filter_In.
  assert (SOURCE : Pushdown.rule_source (DemandCorrespondence.rule_of_instruction head rho) = head) by now destruct head, rho as [q | [q X] | [q X] Y].
  rewrite SOURCE. destruct (data.(Runtime.frozen) head); simpl.
  - rewrite ORACLE, Oracle.oracle_spec. tauto.
  - intuition discriminate.
Qed.

Lemma oracle_bounded (head : BinNums.N * BinNums.N)
  (MEMBER : FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states) = true)
  : forall rho, L.In rho (oracle data head) -> DemandFacts.bounded_instruction (fun head => FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states)) (fun control => FS.mem control data.(Runtime.controls)) rho.
Proof.
  intros rho RULE. unfold oracle, B.dollar in RULE. destruct (data.(Runtime.frozen) head); [ | contradiction].
  rewrite INSIDE in MEMBER. rewrite ORACLE in RULE.
  obtain BOUND with MEMBER RULE by Oracle.oracle_bounded. destruct BOUND.
  - econs. now rewrite TARGET.
  - econs. now rewrite INSIDE.
  - econs.
    + now rewrite INSIDE.
    + intros control MEMBER'. rewrite INSIDE. eapply RESIDUAL. now rewrite <- TARGET.
Qed.

Lemma roots_inside (head : BinNums.N * BinNums.N)
  (ROOT : L.In head (DemandPushdown.roots (head_rules data)))
  : FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states) = true.
Proof.
  rewrite INSIDE. unfold DemandPushdown.roots, B.dollar in ROOT.
  rewrite FS.in_fromList_eq_iff, L.in_mapMaybe_iff in ROOT. destruct ROOT as (rho & RULE & EQ).
  destruct rho; try discriminate. injection EQ as <-.
  rewrite head_rules_spec in RULE. destruct RULE as [RULE _].
  unfold semantic_rules in RULE. rewrite L.filter_In in RULE. destruct RULE as [RULE _].
  obtain [CONTROLS STATES] with RULE by Oracle.rule_bounds.
  rewrite Oracle.inside_pair. split.
  - eapply CONTROLS. now right; left.
  - eapply STATES. now right; left.
Qed.

Lemma restricted_head_step (head : BinNums.N * BinNums.N) (head' : BinNums.N * BinNums.N)
  : Pushdown.head_step semantic_rules head head' <-> (Pushdown.head_step (Oracle.semantic_rules P) head head' /\ Facts.frozen P (fst head) = true).
Proof.
  rewrite <- Facts.head_step_iff. split.
  - intros STEP. eapply PushdownNumbering.head_step_incl; [ | exact STEP].
    intros rho RULE. now rewrite <- semantic_rules_spec.
  - intros STEP. eapply PushdownNumbering.head_step_incl; [ | exact STEP].
    intros rho RULE. now rewrite semantic_rules_spec.
Qed.

Lemma check_none_binary_sn
  (NONE : check data = None)
  : SN.hasSN (Pushdown.head_step semantic_rules).
Proof.
  eapply @BinaryPushdown.head_cycle_none_hasSN with (head_rules := head_rules data) (oracle := oracle data) (inside := fun head => FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states)) (target := fun control => FS.mem control data.(Runtime.controls)) (NORMAL := Runtime.normal data.(Runtime.states) data.(Runtime.controls) (oracle data)).
  - exact head_rules_spec.
  - exact oracle_spec.
  - exact oracle_bounded.
  - exact roots_inside.
  - exact NONE.
Defined.

Fixpoint original_head_sn (head : parser_control N T * nat) (NORMAL : SN.sn (Pushdown.head_step semantic_rules) (Facts.encode_head P head)) (FROZEN' : parser_control_frozen (fst head) = true) {struct NORMAL} : SN.sn (Pushdown.head_step (parser_pushdown P)) head.
Proof.
  destruct NORMAL as [NEXT]. econs. intros head' STEP.
  eapply original_head_sn.
  - eapply NEXT. rewrite restricted_head_step. split.
    + eapply Facts.head_step_encode. exact STEP.
    + unfold Facts.encode_head. simpl.
      rewrite Facts.frozen_encode; [exact FROZEN' | ].
      obtain [DECLARED DECLARED'] with STEP by Facts.original_head_step_declared. exact DECLARED.
  - eapply parser_head_frozen; [exact FROZEN' | exact STEP].
Defined.

Corollary check_none_head_sn (head : parser_control N T * nat)
  (NONE : check data = None)
  (FROZEN' : parser_control_frozen (fst head) = true)
  : SN.sn (Pushdown.head_step (parser_pushdown P)) head.
Proof.
  eapply original_head_sn; [ | exact FROZEN']. eapply check_none_binary_sn. exact NONE.
Defined.

End CORRECTNESS.

Corollary compile_check_none_head_sn {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T} (head : parser_control N T * nat)
  (NONE : check (Runtime.compile P) = None)
  (FROZEN : parser_control_frozen (fst head) = true)
  : SN.sn (Pushdown.head_step (parser_pushdown P)) head.
Proof.
  eapply check_none_head_sn; try exact NONE; try exact FROZEN.
  - eapply RuntimeSpec.compile_rules.
  - eapply RuntimeSpec.compile_oracle.
  - eapply RuntimeSpec.compile_inside.
  - eapply RuntimeSpec.compile_target.
  - eapply RuntimeSpec.compile_frozen_spec.
Defined.

End Frozen.

Module Check.

Section CHECK.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.
Variable data : Runtime.prepared.

Definition check : option (parser_control N T * nat) := do
  '_ <- Frozen.check data;
  Fallback.check P data.

Hypothesis RULES : data.(Runtime.rules) = Numbering.head_rules P.
Hypothesis ORACLE : forall head, data.(Runtime.oracle) head = Oracle.oracle P head.
Hypothesis INSIDE : forall head, FS.mem (fst head) data.(Runtime.controls) && FS.mem (snd head) data.(Runtime.states) = Oracle.inside P head.
Hypothesis TARGET : forall control, FS.mem control data.(Runtime.controls) = Oracle.target P control.
Hypothesis INITIAL : data.(Runtime.initial) = (Numbering.encode P PdsChoose, N.of_nat P.(start_state)).
Hypothesis FROZEN : forall head, data.(Runtime.frozen) head = true <-> (Oracle.target P (fst head) = true /\ parser_control_frozen (Numbering.decode P (fst head)) = true).

Lemma check_some (head : parser_control N T * nat)
  (FOUND : check = Some head)
  : parser_control_frozen (fst head) = true /\ rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head /\ positive_steps (Pushdown.head_step (parser_pushdown P)) head head.
Proof.
  unfold check in FOUND. destruct (Frozen.check data) as [head' | ]; [ | discriminate].
  eapply Fallback.check_some; eassumption.
Qed.

Lemma check_none_head_sn (head : parser_control N T * nat)
  (NONE : check = None)
  (REACHED : rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head)
  (FROZEN' : parser_control_frozen (fst head) = true)
  : SN.sn (Pushdown.head_step (parser_pushdown P)) head.
Proof.
  unfold check in NONE. destruct (Frozen.check data) as [head' | ] eqn: FROZEN_CHECK.
  - eapply Fallback.check_none_head_sn; try eassumption.
    eapply Facts.original_head_reachable_declared. exact REACHED.
  - eapply Frozen.check_none_head_sn; eassumption.
Defined.

End CHECK.

Section COMPILED.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition compiled_check : option (parser_control N T * nat) :=
  check P (Runtime.compile P).

#[local] Opaque Runtime.compile check.

Lemma compiled_check_some (head : parser_control N T * nat)
  (FOUND : compiled_check = Some head)
  : parser_control_frozen (fst head) = true /\ rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head /\ positive_steps (Pushdown.head_step (parser_pushdown P)) head head.
Proof.
  eapply check_some.
  - eapply RuntimeSpec.compile_rules.
  - eapply RuntimeSpec.compile_oracle.
  - eapply RuntimeSpec.compile_inside.
  - eapply RuntimeSpec.compile_target.
  - eapply RuntimeSpec.compile_initial.
  - now setoid_rewrite <- RuntimeSpec.compile_frozen_spec.
  - exact FOUND.
Qed.

Lemma compiled_check_none_head_sn (head : parser_control N T * nat)
  (NONE : compiled_check = None)
  (REACHED : rtc (Pushdown.head_step (parser_pushdown P)) (PdsChoose, P.(start_state)) head)
  (FROZEN : parser_control_frozen (fst head) = true)
  : SN.sn (Pushdown.head_step (parser_pushdown P)) head.
Proof.
  eapply check_none_head_sn.
  - eapply RuntimeSpec.compile_rules.
  - eapply RuntimeSpec.compile_oracle.
  - eapply RuntimeSpec.compile_inside.
  - eapply RuntimeSpec.compile_target.
  - eapply RuntimeSpec.compile_initial.
  - eapply RuntimeSpec.compile_frozen_spec.
  - exact NONE.
  - exact REACHED.
  - exact FROZEN.
Defined.

End COMPILED.

End Check.

End Exact.

Section PARSER_POSITIVE.

Context {N : Type} {T : Type}.
Context (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition parser_head_check : option (parser_control N T * nat) :=
  Exact.Check.compiled_check P.

Lemma parser_frozen_reachable_sn (control : parser_control N T) (stack : list nat)
  (CHECK : parser_head_check = None)
  (REACH : rtc (Pushdown.step (parser_pushdown P)) (PdsChoose, [P.(start_state)]) (control, stack))
  (FROZEN : parser_control_frozen control = true)
  : SN.sn (Pushdown.step (parser_pushdown P)) (control, stack).
Proof.
  eapply Pushdown.reachable_heads_sn. intros control' q stack' PATH.
  eapply Exact.Check.compiled_check_none_head_sn.
  - exact CHECK.
  - rewrite Pushdown.head_reachable_iff. exists stack'.
    eapply rtc_trans; [exact REACH | exact PATH].
  - change (parser_control_frozen (fst (control', q :: stack')) = true).
    eapply parser_pushdown_frozen_steps; [exact PATH | exact FROZEN].
Defined.

Lemma parser_unknown_input_sn (x : list T) (stack : list nat)
  (UNKNOWN : ~ L.In (input_lookahead x) (parser_tokens P))
  : SN.sn (SN.step_relation (erased_step P)) (x, stack).
Proof.
  econs. intros state STEP. destruct stack as [ | q stack]; [discriminate | ].
  unfold SN.step_relation, erased_step in STEP.
  destruct (action_at P q (input_lookahead x)) as [a | ] eqn: ACTION; [ | discriminate].
  contradiction UNKNOWN. eapply parser_tokens_action. exact ACTION.
Defined.

Lemma parser_erased_states (state : list T * list nat) (state' : list T * list nat)
  (STEP : erased_step P state = inl state')
  (STATES : L.Forall (fun q => L.In q (parser_states P)) (snd state))
  : L.Forall (fun q => L.In q (parser_states P)) (snd state').
Proof.
  destruct state as [x [ | q stack]]; [discriminate | ]. simpl in STATES.
  unfold erased_step in STEP.
  destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ] eqn: ACTION; simpl in *; [ | | discriminate].
  - destruct x as [ | t x].
    + destruct stack as [ | q'' stack]; [discriminate | ]. destruct stack; discriminate.
    + injection STEP as <-. simpl. econs; [ | exact STATES]. eapply parser_states_shift. exact ACTION.
  - assert (STATES' : L.Forall (fun q' => L.In q' (parser_states P)) (L.skipn (length omega) (q :: stack))).
    { rewrite <- L.firstn_skipn with (n := length omega) in STATES.
      rewrite L.Forall_app in STATES. exact (proj2 STATES).
    }
    destruct (L.skipn (length omega) (q :: stack)) as [ | q' stack']; [discriminate | ].
    destruct (Nat.eqb (goto_at P q' A) 0) eqn: NONZERO; [discriminate | ].
    injection STEP as <-. simpl. econs; [ | exact STATES'].
    eapply parser_states_goto. now rewrite <- Nat.eqb_neq.
Qed.

Lemma parser_ready_sn (x : list T)
  (CHECK : parser_head_check = None)
  (TAIL : forall t, forall x', x = t :: x' -> forall stack, L.In (input_lookahead x') (parser_tokens P) -> L.Forall (fun q => L.In q (parser_states P)) stack -> rtc (Pushdown.step (parser_pushdown P)) (PdsChoose, [P.(start_state)]) (PdsReady PdsPrefix (input_lookahead x'), stack) -> SN.sn (SN.step_relation (erased_step P)) (x', stack))
  : forall stack, L.In (input_lookahead x) (parser_tokens P) -> L.Forall (fun q => L.In q (parser_states P)) stack -> rtc (Pushdown.step (parser_pushdown P)) (PdsChoose, [P.(start_state)]) (PdsReady PdsPrefix (input_lookahead x), stack) -> SN.sn (SN.step_relation (erased_step P)) (x, stack).
Proof.
  intros stack TOKEN STATES REACH.
  destruct stack as [ | q stack].
  - econs. intros state STEP. discriminate.
  - assert (FROZEN : rtc (Pushdown.step (parser_pushdown P)) (PdsChoose, [P.(start_state)]) (PdsReady PdsFrozen (input_lookahead x), q :: stack)).
    { eapply rtc_step; [exact REACH | ].
      eapply parser_freeze_step; [exact TOKEN | ]. now inv STATES.
    }
    assert (IS_FROZEN : @parser_control_frozen N T (PdsReady PdsFrozen (input_lookahead x)) = true) by reflexivity.
    obtain NORMAL with CHECK FROZEN IS_FROZEN by parser_frozen_reachable_sn.
    obtain NORMAL' with NORMAL by SN.positive_steps_sn. clear NORMAL FROZEN IS_FROZEN.
    remember (PdsReady PdsFrozen (input_lookahead x), q :: stack) as state eqn: STATE.
    revert q stack STATES REACH STATE.
    induction NORMAL' as [state NEXT IH]. intros q stack STATES REACH STATE. subst state.
    econs. intros [x' stack'] STEP. unfold SN.step_relation, erased_step in STEP.
    destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ] eqn: ACTION; simpl in *; [ | | discriminate].
    + destruct x as [ | t x].
      * destruct stack as [ | q'' stack]; [discriminate | ]. destruct stack; discriminate.
      * injection STEP as <- <-.
        destruct (L.in_dec (T_aug_hasEqDec T_hasEqDec) (input_lookahead x) (parser_tokens P)) as [TOKEN' | UNKNOWN].
        { eapply TAIL; [reflexivity | exact TOKEN' | | ].
          - simpl in ACTION. econs; [ | exact STATES]. eapply parser_states_shift. exact ACTION.
          - eapply rtc_trans; [exact REACH | ]. eapply parser_shift_path; [exact ACTION | exact TOKEN'].
        }
        { eapply parser_unknown_input_sn. exact UNKNOWN. }
    + destruct (L.skipn (length omega) (q :: stack)) as [ | q' stack''] eqn: SKIP; [discriminate | ].
      destruct (Nat.eqb (goto_at P q' A) 0) eqn: NONZERO; [discriminate | ].
      injection STEP as <- <-.
      assert (NONZERO' : goto_at P q' A ≠ 0) by now rewrite <- Nat.eqb_neq.
      assert (PATH : positive_steps (Pushdown.step (parser_pushdown P)) (PdsReady PdsFrozen (input_lookahead x), q :: stack) (PdsReady PdsFrozen (input_lookahead x), goto_at P q' A :: q' :: stack'')).
      { eapply parser_reduce_path; [exact ACTION | exact STATES | exact SKIP | exact NONZERO']. }
      eapply IH; [exact PATH | | | reflexivity].
      * eapply parser_erased_states with (state := (x, q :: stack)) (state' := (x, goto_at P q' A :: q' :: stack'')); [ | exact STATES]. unfold erased_step. rewrite ACTION, SKIP, NONZERO. reflexivity.
      * assert (PATH' : positive_steps (Pushdown.step (parser_pushdown P)) (PdsReady PdsPrefix (input_lookahead x), q :: stack) (PdsReady PdsPrefix (input_lookahead x), goto_at P q' A :: q' :: stack'')).
        { eapply parser_reduce_path; [exact ACTION | exact STATES | exact SKIP | exact NONZERO']. }
        destruct PATH' as [state FIRST REST]. eapply rtc_trans; [exact REACH | ].
        eapply rtc_cons; [exact FIRST | exact REST].
Defined.

Lemma parser_erased_initial_sn (x : list T)
  (CHECK : parser_head_check = None)
  : SN.sn (SN.step_relation (erased_step P)) (erased_initial P x).
Proof.
  assert (READY : forall x, forall stack, L.In (input_lookahead x) (parser_tokens P) -> L.Forall (fun q => L.In q (parser_states P)) stack -> rtc (Pushdown.step (parser_pushdown P)) (PdsChoose, [P.(start_state)]) (PdsReady PdsPrefix (input_lookahead x), stack) -> SN.sn (SN.step_relation (erased_step P)) (x, stack)).
  { intros x'. induction x' as [ | t x' IH].
    - eapply parser_ready_sn; [exact CHECK | ]. intros t x'' EQ. discriminate.
    - eapply parser_ready_sn; [exact CHECK | ]. intros t' x'' EQ. injection EQ as <- <-. exact IH.
  }
  destruct (L.in_dec (T_aug_hasEqDec T_hasEqDec) (input_lookahead x) (parser_tokens P)) as [TOKEN | UNKNOWN].
  - eapply READY; [exact TOKEN | | ].
    + econs; [eapply parser_states_start | econs].
    + econs 2; [econs 1 | ]. eapply parser_choose_step. exact TOKEN.
  - eapply parser_unknown_input_sn. exact UNKNOWN.
Defined.

Theorem parser_head_check_sound
  (CHECK : parser_head_check = None)
  : initial_termination P.
Proof.
  intros x. eapply erased_step_sn. eapply parser_erased_initial_sn. exact CHECK.
Defined.

End PARSER_POSITIVE.

Section NEGATIVE.

Context {N : Type} {T : Type}.
Context (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Variant micro_progress (state : parser_control N T * list nat) (state' : parser_control N T * list nat) : Prop :=
  | micro_progress_intro (label : option T)
    (STEP : parser_microstep P label state state').

Definition erased_progress :=
  SN.step_relation (erased_step P).

Inductive micro_diverges : parser_control N T * list nat -> Prop :=
  | micro_diverges_choose (stack : list nat) (x : list T)
    (INFINITE : SN.forever erased_progress (x, stack))
    : micro_diverges (PdsChoose, stack)
  | micro_diverges_ready (phase : parser_phase) (t : T_aug T) (stack : list nat) (x : list T)
    (LOOKAHEAD : input_lookahead x = t)
    (INFINITE : SN.forever erased_progress (x, stack))
    : micro_diverges (PdsReady phase t, stack)
  | micro_diverges_pop (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list unit) (stack : list nat) (q : nat) (stack' : list nat) (x : list T)
    (POPPED : L.skipn (length omega) stack = q :: stack')
    (NONZERO : goto_at P q A ≠ 0)
    (LOOKAHEAD : input_lookahead x = t)
    (INFINITE : SN.forever erased_progress (x, goto_at P q A :: q :: stack'))
    : micro_diverges (PdsPop phase t A omega, stack).

Inductive micro_diverges_on (x : list T) : parser_control N T * list nat -> Prop :=
  | diverges_on_choose (stack : list nat)
    (INFINITE : SN.forever erased_progress (x, stack))
    : micro_diverges_on x (PdsChoose, stack)
  | diverges_on_ready (phase : parser_phase) (t : T_aug T) (stack : list nat)
    (LOOKAHEAD : input_lookahead x = t)
    (INFINITE : SN.forever erased_progress (x, stack))
    : micro_diverges_on x (PdsReady phase t, stack)
  | diverges_on_pop (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list unit) (stack : list nat) (q : nat) (stack' : list nat)
    (POPPED : L.skipn (length omega) stack = q :: stack')
    (NONZERO : goto_at P q A ≠ 0)
    (LOOKAHEAD : input_lookahead x = t)
    (INFINITE : SN.forever erased_progress (x, goto_at P q A :: q :: stack'))
    : micro_diverges_on x (PdsPop phase t A omega, stack).

Lemma micro_diverges_on_iff (state : parser_control N T * list nat)
  : micro_diverges state <-> (exists x, micro_diverges_on x state).
Proof.
  split.
  - intros INFINITE. destruct INFINITE; exists x; econs; eassumption.
  - intros (x & INFINITE). destruct INFINITE; econs; eassumption.
Qed.

Lemma micro_diverges_on_step (x : list T) (state : parser_control N T * list nat) (state' : parser_control N T * list nat) (label : option T)
  (STEP : parser_microstep P label state state')
  (INFINITE : micro_diverges_on x state')
  : micro_diverges_on (maybe x (fun t => t :: x) label) state.
Proof.
  destruct STEP; inv INFINITE; simpl maybe.
  - eapply diverges_on_choose. exact INFINITE0.
  - eapply diverges_on_ready; [reflexivity | exact INFINITE0].
  - eapply diverges_on_ready.
    + reflexivity.
    + eapply SN.forever_intro; [ | exact INFINITE0].
      unfold erased_progress, SN.step_relation, erased_step. simpl.
      cbn [input_lookahead L.hd_error maybe B.maybe]. rewrite ACTION. reflexivity.
  - eapply diverges_on_ready; [reflexivity | ].
    eapply SN.forever_intro; [ | exact INFINITE0].
    unfold erased_progress, SN.step_relation, erased_step. rewrite ACTION. simpl.
    destruct (Nat.eqb (goto_at P q A) 0) eqn: ZERO; [ | reflexivity].
    rewrite Nat.eqb_eq in ZERO. contradiction.
  - eapply diverges_on_ready; [reflexivity | ].
    eapply SN.forever_intro; [ | exact INFINITE0].
    unfold erased_progress, SN.step_relation, erased_step. rewrite ACTION. simpl.
    unfold parser_pop_shape in POPPED. rewrite L.length_map in POPPED.
    rename q0 into q'. rewrite POPPED. destruct (Nat.eqb (goto_at P q' A) 0) eqn: ZERO; [ | reflexivity].
    rewrite Nat.eqb_eq in ZERO. contradiction.
  - eapply diverges_on_pop; [ | exact NONZERO | reflexivity | exact INFINITE0].
    simpl. exact POPPED.
  - eapply diverges_on_pop; [reflexivity | exact NONZERO | reflexivity | exact INFINITE0].
Qed.

Lemma micro_diverges_step (state : parser_control N T * list nat) (state' : parser_control N T * list nat) (label : option T)
  (STEP : parser_microstep P label state state')
  (INFINITE : micro_diverges state')
  : micro_diverges state.
Proof.
  rewrite micro_diverges_on_iff in INFINITE |- *. destruct INFINITE as (x & REST).
  eexists. eapply micro_diverges_on_step; [exact STEP | exact REST].
Qed.

Lemma micro_pop_forever (phase : parser_phase) (t : T_aug T) (A : N_aug N) (omega : list unit) (stack : list nat)
  (INFINITE : SN.forever micro_progress (PdsPop phase t A omega, stack))
  : exists q, exists stack', L.skipn (length omega) stack = q :: stack' /\ goto_at P q A ≠ 0 /\ SN.forever micro_progress (PdsReady phase t, goto_at P q A :: q :: stack').
Proof.
  revert stack INFINITE. induction omega as [ | X omega IH]; intros stack INFINITE.
  - obtain (state' & [label STEP] & REST) with INFINITE by SN.forever_inv. inv STEP.
    rename stack0 into stack'. exists q, stack'. simpl. now splits.
  - obtain (state' & [label STEP] & REST) with INFINITE by SN.forever_inv. inv STEP.
    obtain (q' & stack' & POPPED & NONZERO & INFINITE') with REST by IH.
    exists q', stack'. simpl. now splits.
Qed.

Lemma micro_ready_frozen_forever (t : T_aug T) (x : list T)
  (LOOKAHEAD : input_lookahead x = t)
  : forall stack, SN.forever micro_progress (PdsReady PdsFrozen t, stack) -> SN.forever erased_progress (x, stack).
Proof.
  subst t. intros stack INFINITE.
  eapply SN.forever_of_serial with (invariant := fun state => SN.forever micro_progress (PdsReady PdsFrozen (input_lookahead (fst state)), snd state)).
  - intros [x' stack'] INFINITE'.
    obtain (state' & [label STEP] & REST) with INFINITE' by SN.forever_inv. simpl in STEP. inv STEP.
    + eexists. split.
      * unfold erased_progress, SN.step_relation, erased_step. rewrite ACTION. simpl.
        destruct (Nat.eqb (goto_at P q A) 0) eqn: ZERO; [ | reflexivity].
        rewrite Nat.eqb_eq in ZERO. contradiction.
      * exact REST.
    + obtain (q' & stack'' & POPPED & NONZERO & INFINITE'') with REST by micro_pop_forever.
      unfold parser_pop_shape in POPPED. rewrite L.length_map in POPPED.
      eexists. split.
      * unfold erased_progress, SN.step_relation, erased_step. rewrite ACTION. simpl.
        rewrite POPPED. destruct (Nat.eqb (goto_at P q' A) 0) eqn: ZERO; [ | reflexivity].
        rewrite Nat.eqb_eq in ZERO. contradiction.
      * exact INFINITE''.
  - exact INFINITE.
Qed.

Definition lookahead_word (t : T_aug T) : list T :=
  match t with
  | EOF => []
  | of_T t => [t]
  end.

Corollary lookahead_word_spec (t : T_aug T)
  : input_lookahead (lookahead_word t) = t.
Proof.
  destruct t; reflexivity.
Qed.

Definition frozen_word (control : parser_control N T) : list T :=
  match control with
  | PdsChoose => []
  | PdsReady _ t | PdsPop _ t _ _ => lookahead_word t
  end.

Lemma micro_frozen_diverges_on (state : parser_control N T * list nat)
  (FROZEN : parser_control_frozen (fst state) = true)
  (INFINITE : SN.forever micro_progress state)
  : micro_diverges_on (frozen_word (fst state)) state.
Proof.
  destruct state as [control stack]. destruct control as [ | phase t | phase t A omega]; simpl in FROZEN; [discriminate | | ].
  - destruct phase; [discriminate | ].
    eapply diverges_on_ready.
    + eapply lookahead_word_spec.
    + eapply micro_ready_frozen_forever; [eapply lookahead_word_spec | exact INFINITE].
  - destruct phase; [discriminate | ].
    obtain (q & stack' & POPPED & NONZERO & INFINITE') with INFINITE by micro_pop_forever.
    eapply diverges_on_pop with (q := q) (stack' := stack').
    + exact POPPED.
    + exact NONZERO.
    + eapply lookahead_word_spec.
    + eapply micro_ready_frozen_forever; [eapply lookahead_word_spec | exact INFINITE'].
Qed.

Lemma micro_frozen_diverges (state : parser_control N T * list nat)
  (FROZEN : parser_control_frozen (fst state) = true)
  (INFINITE : SN.forever micro_progress state)
  : micro_diverges state.
Proof.
  rewrite micro_diverges_on_iff. eexists. eapply micro_frozen_diverges_on; assumption.
Qed.

Lemma parser_pushdown_forever_micro (state : parser_control N T * list nat)
  (INFINITE : SN.forever (Pushdown.step (parser_pushdown P)) state)
  : SN.forever micro_progress state.
Proof.
  eapply SN.forever_of_serial with (invariant := SN.forever (Pushdown.step (parser_pushdown P))).
  - intros state' INFINITE'. obtain (state'' & STEP & REST) with INFINITE' by SN.forever_inv.
    exists state''. split; [ | exact REST].
    obtain (label & STEP') with STEP by parser_pushdown_step_sound.
    eapply micro_progress_intro. exact STEP'.
  - exact INFINITE.
Qed.

Lemma micro_diverges_steps (state : parser_control N T * list nat) (state' : parser_control N T * list nat)
  (PATH : rtc (Pushdown.step (parser_pushdown P)) state state')
  (INFINITE : micro_diverges state')
  : micro_diverges state.
Proof.
  revert INFINITE. induction PATH as [ | state' state'' PATH IH STEP]; intros INFINITE.
  - exact INFINITE.
  - eapply IH. obtain (label & STEP') with STEP by parser_pushdown_step_sound.
    eapply micro_diverges_step; [exact STEP' | exact INFINITE].
Qed.

Theorem parser_reachable_frozen_forever (state : parser_control N T * list nat)
  (REACH : rtc (Pushdown.step (parser_pushdown P)) (PdsChoose, [P.(start_state)]) state)
  (FROZEN : parser_control_frozen (fst state) = true)
  (INFINITE : SN.forever (Pushdown.step (parser_pushdown P)) state)
  : exists x, SN.forever (SN.step_relation (erased_step P)) (erased_initial P x).
Proof.
  assert (INFINITE' : micro_diverges state).
  { eapply micro_frozen_diverges; [exact FROZEN | ].
    eapply parser_pushdown_forever_micro. exact INFINITE.
  }
  obtain INITIAL with REACH INFINITE' by micro_diverges_steps. inv INITIAL.
  exists x. exact INFINITE0.
Qed.

Theorem parser_reachable_frozen_cycle (control : parser_control N T) (q : nat) (stack : list nat)
  (REACH : rtc (Pushdown.step (parser_pushdown P)) (PdsChoose, [P.(start_state)]) (control, q :: stack))
  (FROZEN : parser_control_frozen control = true)
  (CYCLE : positive_steps (Pushdown.head_step (parser_pushdown P)) (control, q) (control, q))
  : exists x, SN.forever (SN.step_relation (erased_step P)) (erased_initial P x).
Proof.
  eapply parser_reachable_frozen_forever; [exact REACH | exact FROZEN | ].
  eapply Pushdown.head_cycle_forever with (head := (control, q)). exact CYCLE.
Qed.

Lemma erased_forever_run (state : RunState N T)
  (INFINITE : SN.forever (SN.step_relation (erased_step P)) (erase_run_state state))
  : SN.forever (SN.step_relation (run_step P)) state.
Proof.
  eapply SN.forever_of_serial with (invariant := fun state' => SN.forever (SN.step_relation (erased_step P)) (erase_run_state state')).
  - intros state' INFINITE'. obtain (state'' & STEP & REST) with INFINITE' by SN.forever_inv.
    obtain (state''' & STEP' & SAME) with STEP by erased_step_lift.
    exists state'''. split; [exact STEP' | ]. now rewrite SAME.
  - exact INFINITE.
Qed.

Corollary parser_reachable_frozen_cycle_run (control : parser_control N T) (q : nat) (stack : list nat)
  (REACH : rtc (Pushdown.step (parser_pushdown P)) (PdsChoose, [P.(start_state)]) (control, q :: stack))
  (FROZEN : parser_control_frozen control = true)
  (CYCLE : positive_steps (Pushdown.head_step (parser_pushdown P)) (control, q) (control, q))
  : exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x).
Proof.
  obtain (x & INFINITE) with REACH FROZEN CYCLE by parser_reachable_frozen_cycle.
  exists x. eapply erased_forever_run. exact INFINITE.
Qed.

End NEGATIVE.

Module Negative.

#[projections(primitive)]
Record certificate (N : Type) (T : Type) : Type :=
  mk
  { head : parser_control N T * nat
  ; paths : PushdownCertificate.t
  } as cert.

#[global] Arguments mk {N} {T}.
#[global] Arguments head {N} {T}.
#[global] Arguments paths {N} {T}.

Section CERTIFICATE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition check (cert : certificate N T) : bool :=
  parser_control_frozen (fst cert.(head)) && PushdownCertificate.check (parser_pushdown P) (PdsChoose, P.(start_state)) cert.(head) cert.(paths).

(** Only a shift back to the token-selection control consumes a terminal. *)
Definition shift_label (control : parser_control N T) (control' : parser_control N T) : option T :=
  match control', control with
  | PdsChoose, PdsReady PdsPrefix (of_T t) => Some t
  | _, _ => None
  end.

Definition stem_tokens : list nat -> list T :=
  let rules := parser_pushdown P in
  L.mapMaybe $ fun i => do
    'rho <- L.nth_error rules i;
    shift_label (fst (Pushdown.rule_source rho)) (Pushdown.rule_target rho).

Definition input (cert : certificate N T) : list T :=
  stem_tokens cert.(paths).(PushdownCertificate.stem) ++ frozen_word (fst cert.(head)).

Corollary microstep_label (state : parser_control N T * list nat) (state' : parser_control N T * list nat) (label : option T)
  (STEP : parser_microstep P label state state')
  : shift_label (fst state) (fst state') = label.
Proof.
  destruct STEP; reflexivity.
Qed.

(** A frozen control stays frozen, keeps its lookahead, and consumes no terminal. *)
Lemma frozen_transition (i : nat) (state : parser_control N T * list nat) (state' : parser_control N T * list nat)
  (RUN : PushdownCertificate.transition (parser_pushdown P) i state = Some state')
  (FROZEN : parser_control_frozen (fst state) = true)
  : parser_control_frozen (fst state') = true /\ frozen_word (fst state') = frozen_word (fst state) /\ stem_tokens [i] = [].
Proof.
  obtain (rho & RULE & SOURCE & TARGET) with RUN by PushdownCertificate.transition_controls.
  obtain STEP with RUN by PushdownCertificate.transition_sound.
  obtain (label & MICRO) with STEP by parser_pushdown_step_sound.
  obtain [NONE FROZEN'] with MICRO FROZEN by parser_microstep_frozen.
  obtain LABEL with MICRO by microstep_label.
  splits.
  - exact FROZEN'.
  - destruct MICRO; simpl in FROZEN |- *; try discriminate; reflexivity.
  - unfold stem_tokens, B.dollar. simpl L.mapMaybe. rewrite RULE. simpl B.maybe. rewrite SOURCE, TARGET, LABEL, NONE. reflexivity.
Qed.

Lemma stem_diverges (trace : list nat) (state : parser_control N T * list nat) (state' : parser_control N T * list nat) (x : list T)
  (RUN : PushdownCertificate.replay (parser_pushdown P) trace state = Some state')
  (INFINITE : micro_diverges_on P x state')
  : micro_diverges_on P (stem_tokens trace ++ x) state.
Proof.
  revert state RUN. induction trace as [ | i trace IH]; intros state RUN.
  - injection RUN as ->. exact INFINITE.
  - simpl in RUN. destruct (PushdownCertificate.transition (parser_pushdown P) i state) as [state'' | ] eqn: NEXT; [ | discriminate].
    obtain (rho & RULE & SOURCE & TARGET) with NEXT by PushdownCertificate.transition_controls.
    obtain STEP with NEXT by PushdownCertificate.transition_sound.
    obtain (label & MICRO) with STEP by parser_pushdown_step_sound.
    obtain LABEL with MICRO by microstep_label.
    unfold stem_tokens, B.dollar at 1. simpl L.mapMaybe. rewrite RULE. simpl B.maybe. rewrite SOURCE, TARGET, LABEL.
    obtain REST with RUN by IH.
    obtain BACK with MICRO REST by micro_diverges_on_step. destruct label; exact BACK.
Qed.

Theorem check_sound (cert : certificate N T)
  (CHECK : check cert = true)
  : SN.forever (SN.step_relation (run_step P)) (run_initial P (input cert)).
Proof.
  unfold check in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as [FROZEN PATHS].
  obtain (stack & STEM & LOOP) with PATHS by PushdownCertificate.check_replay.
  obtain INFINITE with LOOP by parser_pushdown_forever_micro.
  assert (DIVERGES : micro_diverges_on P (frozen_word (fst cert.(head))) (fst cert.(head), snd cert.(head) :: stack)).
  { exact (micro_frozen_diverges_on P (fst cert.(head), snd cert.(head) :: stack) FROZEN INFINITE). }
  obtain INITIAL with STEM DIVERGES by stem_diverges. eapply erased_forever_run. inv INITIAL. exact INFINITE0.
Qed.

Definition of_head (h : parser_control N T * nat) (FOUND : parser_head_check P = Some h) : {cert : certificate N T | check cert = true}.
Proof.
  pose proof (Exact.Check.compiled_check_some P h FOUND) as FACTS.
  destruct (PushdownCertificate.generate (parser_pushdown P) (PdsChoose, P.(start_state)) h (proj1 (proj2 FACTS)) (proj2 (proj2 FACTS))) as [traces CHECK].
  exists (mk h traces). unfold check. simpl. rewrite CHECK, andb_true_r. exact (proj1 FACTS).
Defined.

Corollary of_head_preserves_head (h : parser_control N T * nat) (FOUND : parser_head_check P = Some h)
  : (proj1_sig (of_head h FOUND)).(head) = h.
Proof.
  unfold of_head. destruct PushdownCertificate.generate. reflexivity.
Qed.

End CERTIFICATE.

Module Compressed.

#[projections(primitive)]
Record certificate (N : Type) (T : Type) : Type :=
  mk
  { head : parser_control N T * nat
  ; paths : PushdownCertificate.Compressed.t
  } as cert.

#[global] Arguments mk {N} {T}.
#[global] Arguments head {N} {T}.
#[global] Arguments paths {N} {T}.

Section CERTIFICATE.

Context {N : Type} {T : Type} (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition check (cert : certificate N T) : bool :=
  parser_control_frozen (fst cert.(head)) && PushdownCertificate.Compressed.check (parser_pushdown P) (PdsChoose, P.(start_state)) cert.(head) cert.(paths).

Definition expand (cert : certificate N T) : Negative.certificate N T :=
  Negative.mk cert.(head) (PushdownCertificate.Compressed.expand cert.(paths)).

Lemma check_expand (cert : certificate N T)
  (CHECK : check cert = true)
  : Negative.check P (expand cert) = true.
Proof.
  unfold check in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as [FROZEN PATHS].
  unfold Negative.check, expand. cbn [Negative.head Negative.paths]. rewrite FROZEN.
  now apply PushdownCertificate.Compressed.check_expand.
Qed.

Definition rule_label (index : BinaryTrie.NMap.t (Pushdown.rule (parser_control N T) nat)) (i : BinNums.N) : option T := do
  'rho <- BinaryTrie.NMap.lookup i index;
  Negative.shift_label (fst (Pushdown.rule_source rho)) (Pushdown.rule_target rho).

Definition input (cert : certificate N T) : SharedWord.t T :=
  let index := BinaryTrie.NMap.indexed (parser_pushdown P) in
  PushdownWord.project (rule_label index) cert.(paths) (frozen_word (fst cert.(head))).

Lemma input_contents (cert : certificate N T)
  : SharedWord.contents (input cert) = Negative.input P (expand cert).
Proof.
  unfold input, Negative.input, expand, Negative.stem_tokens. cbn [Negative.head Negative.paths].
  apply PushdownWord.contents_project. intros i. unfold rule_label.
  rewrite <- N2Nat.id with (a := i) at 1. now rewrite BinaryTrie.NMap.lookup_indexed.
Qed.

Lemma input_size (cert : certificate N T)
  : SharedWord.size (input cert) <= 4 * length cert.(paths).(PushdownCertificate.Compressed.pops) + 2 * length cert.(paths).(PushdownCertificate.Compressed.stem) + 1.
Proof.
  unfold input. eapply Nat.le_trans; [apply PushdownWord.project_size | ].
  assert (BOUND : length (frozen_word (fst cert.(head))) <= 1).
  { destruct (fst cert.(head)) as [ | phase t | phase t A omega]; try destruct t; simpl; lia. }
  lia.
Qed.

Theorem check_sound (cert : certificate N T)
  (CHECK : check cert = true)
  : SN.forever (SN.step_relation (run_step P)) (run_initial P (SharedWord.contents (input cert))).
Proof.
  rewrite input_contents. apply Negative.check_sound. now apply check_expand.
Qed.

Definition of_head (h : parser_control N T * nat) (FOUND : parser_head_check P = Some h) : {cert : certificate N T | check cert = true}.
Proof.
  obtain FACTS with FOUND by Exact.Check.compiled_check_some.
  set (traces := PushdownCertificateGen.generate (parser_pushdown P) (PdsChoose, P.(start_state)) h (proj1 (proj2 FACTS)) (proj2 (proj2 FACTS))).
  exists (mk h (proj1_sig traces)).
  pose proof (proj2_sig traces) as CHECK. unfold check. cbn [head paths]. rewrite CHECK, andb_true_r. exact (proj1 FACTS).
Defined.

Corollary of_head_preserves_head (h : parser_control N T * nat) (FOUND : parser_head_check P = Some h)
  : (proj1_sig (of_head h FOUND)).(head) = h.
Proof.
  reflexivity.
Qed.

Corollary of_head_bound (h : parser_control N T * nat) (FOUND : parser_head_check P = Some h)
  : PushdownCertificateGen.records (proj1_sig (of_head h FOUND)).(paths) <= PushdownCertificateGen.record_bound (parser_pushdown P) (PdsChoose, P.(start_state)) h.
Proof.
  unfold of_head. apply PushdownCertificateGen.generate_bound.
Qed.

End CERTIFICATE.

End Compressed.

End Negative.

Section OPERATIONAL_SEMANTICS.

Context {N : Type} {T : Type}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).

Inductive stack_pop : list Sigma -> nat -> Stack -> nat -> list (raw_parse_tree N T) -> Stack -> Prop :=
  | stack_pop_empty (q : nat) (stack : Stack)
    : stack_pop [] q stack q [] stack
  | stack_pop_cons (X : Sigma) (omega : list Sigma) (q : nat) (q' : nat) (tau : raw_parse_tree N T) (stack : Stack) (q'' : nat) (taus : list (raw_parse_tree N T)) (stack' : Stack)
    (POP : stack_pop omega q' stack q'' taus stack')
    : stack_pop (X :: omega) q ((q', tau) :: stack) q'' (taus ++ [tau]) stack'.

Lemma stack_pop_sound (omega : list Sigma) (q : nat) (stack : Stack) (q' : nat) (taus : list (raw_parse_tree N T)) (stack' : Stack)
  (POP : stack_pop omega q stack q' taus stack')
  : forall taus', pop_trees omega q stack taus' = Some (q', taus ++ taus', stack').
Proof.
  unfold pop_trees. induction POP; intros taus'; simpl.
  - reflexivity.
  - rewrite IHPOP. now rewrite <- L.app_assoc.
Qed.

Lemma stack_pop_complete (omega : list Sigma) (q : nat) (stack : Stack) (taus : list (raw_parse_tree N T)) (q' : nat) (taus' : list (raw_parse_tree N T)) (stack' : Stack)
  (POP : pop_trees omega q stack taus = Some (q', taus', stack'))
  : exists taus'', stack_pop omega q stack q' taus'' stack' /\ taus' = taus'' ++ taus.
Proof.
  revert q stack taus POP. induction omega as [ | X omega IH]; intros q stack taus POP; simpl in POP.
  - inv POP. exists []. split; [econs | reflexivity].
  - destruct stack as [ | [q'' tau] stack]; [discriminate | ].
    obtain (taus'' & REST & EQ) with POP by IH.
    exists (taus'' ++ [tau]). split; [now econs | ].
    rewrite <- L.app_assoc. exact EQ.
Qed.

Lemma stack_pop_spec (omega : list Sigma) (q : nat) (stack : Stack) (q' : nat) (taus : list (raw_parse_tree N T)) (stack' : Stack)
  : pop_trees omega q stack [] = Some (q', taus, stack') <-> stack_pop omega q stack q' taus stack'.
Proof.
  split.
  - intros POP. obtain (taus' & REST & EQ) with POP by stack_pop_complete.
    rewrite L.app_nil_r in EQ. now subst taus'.
  - intros POP. pose proof (stack_pop_sound omega q stack q' taus stack' POP []) as EQ.
    now rewrite L.app_nil_r in EQ.
Qed.

Lemma pop_trees_underflow (omega : list Sigma) (q : nat) (stack : Stack) (taus : list (raw_parse_tree N T))
  : pop_trees omega q stack taus = None <-> length stack < length omega.
Proof.
  unfold pop_trees. revert q stack taus. induction omega as [ | X omega IH]; intros q stack taus; simpl.
  - split; [discriminate | lia].
  - destruct stack as [ | [q' tau] stack]; simpl.
    + split; [lia | reflexivity].
    + rewrite IH. lia.
Qed.

Context (P : Parser N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Inductive parsing_step : RunState N T -> RunState N T -> Prop :=
  | parsing_shift (q : nat) (stack : Stack) (t : T) (x : list T) (q' : nat)
    (ACTION : action_at P q (of_T t) = Some (Shift q'))
    : parsing_step (mk_run_state q stack (t :: x)) (mk_run_state q' ((q, PtLeaf (of_T t)) :: stack) x)
  | parsing_reduce (q : nat) (stack : Stack) (x : list T) (A : N_aug N) (omega : list Sigma) (q' : nat) (taus : list (raw_parse_tree N T)) (stack' : Stack) (q'' : nat)
    (ACTION : action_at P q (input_lookahead x) = Some (Reduce A omega))
    (POP : stack_pop omega q stack q' taus stack')
    (GOTO : goto_at P q' A = q'')
    (NONZERO : q'' ≠ 0)
    : parsing_step (mk_run_state q stack x) (mk_run_state q'' ((q', PtNode A taus) :: stack') x).

Variant parsing_accept : RunState N T -> raw_parse_tree N T -> Prop :=
  | parsing_accept_intro (q : nat) (q' : nat) (q'' : nat) (tau : raw_parse_tree N T)
    (ACTION : action_at P q EOF = Some (Shift q'))
    : parsing_accept (mk_run_state q [(q'', tau)] []) tau.

Variant parsing_failure : RunState N T -> ParseError N T -> Prop :=
  | parsing_unexpected_token (q : nat) (stack : Stack) (x : list T)
    (ACTION : action_at P q (input_lookahead x) = None)
    : parsing_failure (mk_run_state q stack x) (UnexpectedToken q (input_lookahead x))
  | parsing_stack_underflow (q : nat) (stack : Stack) (x : list T) (A : N_aug N) (omega : list Sigma)
    (ACTION : action_at P q (input_lookahead x) = Some (Reduce A omega))
    (UNDERFLOW : length stack < length omega)
    : parsing_failure (mk_run_state q stack x) (StackUnderflow q A)
  | parsing_invalid_goto (q : nat) (stack : Stack) (x : list T) (A : N_aug N) (omega : list Sigma) (q' : nat) (taus : list (raw_parse_tree N T)) (stack' : Stack)
    (ACTION : action_at P q (input_lookahead x) = Some (Reduce A omega))
    (POP : stack_pop omega q stack q' taus stack')
    (GOTO : goto_at P q' A = 0)
    : parsing_failure (mk_run_state q stack x) (InvalidGoto q' A)
  | parsing_invalid_acceptance (q : nat) (stack : Stack) (q' : nat)
    (ACTION : action_at P q EOF = Some (Shift q'))
    (SHAPE : length stack ≠ 1)
    : parsing_failure (mk_run_state q stack []) (InvalidAcceptance q).

Lemma parsing_step_spec (state : RunState N T) (state' : RunState N T)
  : run_step P state = inl state' <-> parsing_step state state'.
Proof.
  split.
  - destruct state as [q stack x]. unfold run_step, run_step_using, id. simpl.
    destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ] eqn: ACTION; simpl in *; [ | | discriminate].
    + destruct x as [ | t x].
      * destruct stack as [ | [q'' tau] stack]; [discriminate | ].
        destruct stack; discriminate.
      * intros EQ. inv EQ. now eapply parsing_shift.
    + fold (pop_trees omega q stack []) in *. destruct (pop_trees omega q stack []) as [[[q' taus] stack'] | ] eqn: POP; [ | discriminate].
      destruct (Nat.eqb (goto_at P q' A) 0) eqn: GOTO; [discriminate | ].
      intros EQ. inv EQ. rewrite Nat.eqb_neq in GOTO.
      eapply parsing_reduce; [exact ACTION | | reflexivity | exact GOTO].
      rewrite <- stack_pop_spec. exact POP.
  - intros STEP. destruct STEP; unfold run_step, run_step_using, id; simpl.
    + cbn [input_lookahead L.hd_error maybe B.maybe]. now rewrite ACTION.
    + rewrite ACTION. simpl. fold (pop_trees omega q stack []). rewrite <- stack_pop_spec in POP. rewrite POP, GOTO.
      assert (NONZERO' : Nat.eqb q'' 0 = false) by now rewrite Nat.eqb_neq.
      now rewrite NONZERO'.
Qed.

Lemma parsing_accept_spec (state : RunState N T) (tau : raw_parse_tree N T)
  : run_step P state = inr (inr tau) <-> parsing_accept state tau.
Proof.
  split.
  - destruct state as [q stack x]. unfold run_step, run_step_using, id. simpl.
    destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ] eqn: ACTION; simpl in *; [ | | discriminate].
    + destruct x as [ | t x]; [ | discriminate].
      destruct stack as [ | [q'' tau'] stack]; [discriminate | ].
      destruct stack as [ | [q''' tau''] stack]; [ | discriminate].
      intros EQ. inv EQ. eapply parsing_accept_intro. exact ACTION.
    + fold (pop_trees omega q stack []) in *. destruct (pop_trees omega q stack []) as [[[q' taus] stack'] | ]; [ | discriminate].
      destruct (Nat.eqb (goto_at P q' A) 0); discriminate.
  - intros ACCEPT. destruct ACCEPT. unfold run_step, run_step_using, id. simpl.
    cbn [input_lookahead L.hd_error maybe B.maybe]. now rewrite ACTION.
Qed.

Lemma parsing_failure_spec (state : RunState N T) (error : ParseError N T)
  : run_step P state = inr (inl error) <-> parsing_failure state error.
Proof.
  split.
  - destruct state as [q stack x]. unfold run_step, run_step_using, id. simpl.
    destruct (action_at P q (input_lookahead x)) as [[q' | A omega] | ] eqn: ACTION; simpl in *.
    + destruct x as [ | t x]; [ | discriminate].
      destruct stack as [ | [q'' tau] stack].
      * intros EQ. inv EQ. eapply parsing_invalid_acceptance; [exact ACTION | ]. simpl. lia.
      * destruct stack as [ | [q''' tau'] stack]; [discriminate | ].
        intros EQ. inv EQ. eapply parsing_invalid_acceptance; [exact ACTION | ]. simpl. lia.
    + fold (pop_trees omega q stack []) in *. destruct (pop_trees omega q stack []) as [[[q' taus] stack'] | ] eqn: POP.
      * destruct (Nat.eqb (goto_at P q' A) 0) eqn: GOTO; [ | discriminate].
        intros EQ. inv EQ. rewrite Nat.eqb_eq in GOTO.
        eapply parsing_invalid_goto; [exact ACTION | | exact GOTO].
        rewrite <- stack_pop_spec. exact POP.
      * intros EQ. inv EQ. eapply parsing_stack_underflow; [exact ACTION | ].
        now rewrite <- pop_trees_underflow with (q := q) (taus := []).
    + intros EQ. inv EQ. now eapply parsing_unexpected_token.
  - intros FAILURE. destruct FAILURE; unfold run_step, run_step_using, id; simpl.
    + now rewrite ACTION.
    + rewrite ACTION. simpl. fold (pop_trees omega q stack []). rewrite <- pop_trees_underflow with (q := q) (taus := []) in UNDERFLOW.
      now rewrite UNDERFLOW.
    + rewrite ACTION. simpl. fold (pop_trees omega q stack []). rewrite <- stack_pop_spec in POP. now rewrite POP, GOTO.
    + cbn [input_lookahead L.hd_error maybe B.maybe]. rewrite ACTION. destruct stack as [ | [q'' tau] stack]; [reflexivity | ].
      destruct stack as [ | [q''' tau'] stack]; [ | reflexivity].
      contradiction SHAPE. reflexivity.
Qed.

Inductive parsing_run : RunState N T -> (ParseError N T + raw_parse_tree N T) -> Prop :=
  | parsing_run_accept (state : RunState N T) (tau : raw_parse_tree N T)
    (ACCEPT : parsing_accept state tau)
    : parsing_run state (inr tau)
  | parsing_run_failure (state : RunState N T) (error : ParseError N T)
    (FAILURE : parsing_failure state error)
    : parsing_run state (inl error)
  | parsing_run_next (state : RunState N T) (state' : RunState N T) (result : ParseError N T + raw_parse_tree N T)
    (STEP : parsing_step state state')
    (REST : parsing_run state' result)
    : parsing_run state result.

Lemma parsing_run_prefix (state : RunState N T) (state' : RunState N T) (result : ParseError N T + raw_parse_tree N T)
  (STEPS : rtc (parsing_step) state state')
  (RUN : parsing_run state' result)
  : parsing_run state result.
Proof.
  revert RUN. induction STEPS as [ | state' state'' STEPS IH STEP]; intros RUN.
  - exact RUN.
  - eapply IH. eapply parsing_run_next; [exact STEP | exact RUN].
Qed.

Theorem parsing_run_spec (state : RunState N T) (result : ParseError N T + raw_parse_tree N T)
  : SN.evaluates (run_step P) state result <-> parsing_run state result.
Proof.
  split.
  - intros EVALUATES. induction EVALUATES as [state [error | tau] STOP | state state' result STEP REST IH].
    + eapply parsing_run_failure. now rewrite <- parsing_failure_spec.
    + eapply parsing_run_accept. now rewrite <- parsing_accept_spec.
    + eapply parsing_run_next; [ | exact IH]. now rewrite <- parsing_step_spec.
  - intros RUN. induction RUN as [state tau ACCEPT | state error FAILURE | state state' result STEP REST IH].
    + eapply SN.evaluates_stop. now rewrite parsing_accept_spec.
    + eapply SN.evaluates_stop. now rewrite parsing_failure_spec.
    + eapply SN.evaluates_next; [ | exact IH]. now rewrite parsing_step_spec.
Qed.

Corollary run_with_termination_operational (TERMINATES : termination_condition P) (x : list T) (result : ParseError N T + raw_parse_tree N T)
  : run_with_termination P TERMINATES x = result <-> parsing_run (run_initial P x) result.
Proof.
  rewrite run_with_termination_spec. now rewrite <- parsing_run_spec.
Qed.

Lemma parsing_run_deterministic (state : RunState N T) (result : ParseError N T + raw_parse_tree N T) (result' : ParseError N T + raw_parse_tree N T)
  (RUN : parsing_run state result)
  (RUN' : parsing_run state result')
  : result = result'.
Proof.
  rewrite <- parsing_run_spec in RUN, RUN'.
  eapply SN.evaluates_deterministic; [exact RUN | exact RUN'].
Qed.

Lemma parsing_run_total (TERMINATES : termination_condition P) (state : RunState N T)
  : exists result, parsing_run state result.
Proof.
  exists (SN.run (run_step P) state (run_step_hasSN P TERMINATES state)).
  rewrite <- parsing_run_spec. eapply SN.run_sound.
Qed.

Theorem parsing_run_failure_iff_no_accept (TERMINATES : termination_condition P) (state : RunState N T)
  : (exists error, parsing_run state (inl error)) <-> ~ (exists tau, parsing_run state (inr tau)).
Proof.
  split.
  - intros (error & FAILURE) (tau & ACCEPT).
    obtain EQ with FAILURE ACCEPT by parsing_run_deterministic. discriminate.
  - intros NONE. pose proof (parsing_run_total TERMINATES state) as [[error | tau] RUN].
    + now exists error.
    + contradiction NONE. now exists tau.
Qed.

End OPERATIONAL_SEMANTICS.

Section RUNTIME.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition runtime_decode (dictionary : SymbolDictionary.t (N_aug N)) (key : BinNums.N) : N_aug N :=
  maybe start_symbol' id (SymbolDictionary.decode dictionary key).

Definition binary_action_using (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) (q : BinNums.N) (t : T_aug T) : option (ActionCode BinNums.N BinNums.N) :=
  maybe None (fun (key : BinNums.N) => maybe None (BinaryTrie.NMap.lookup key) (BinaryTrie.NMap.lookup q (fst (snd runtime)))) (ENCODE t).

Definition binary_goto_at (runtime : RuntimeTable N T) (q : BinNums.N) (key : BinNums.N) : BinNums.N :=
  maybe 0%N id (maybe None (BinaryTrie.NMap.lookup key) (BinaryTrie.NMap.lookup q (snd (snd runtime)))).

Definition runtime_action_using (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) (q : nat) : T_aug T -> option (ActionCode BinNums.N BinNums.N) :=
  binary_action_using ENCODE runtime (N.of_nat q).

Definition runtime_action_at (runtime : RuntimeTable N T) : nat -> T_aug T -> option (ActionCode BinNums.N BinNums.N) :=
  runtime_action_using (SymbolDictionary.encode (fst (fst runtime))) runtime.

Definition runtime_goto_at (runtime : RuntimeTable N T) (q : nat) (key : BinNums.N) : nat :=
  N.to_nat (binary_goto_at runtime (N.of_nat q) key).

Definition runtime_step_using (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) : RunState N T -> RunState N T + (ParseError N T + raw_parse_tree N T) :=
  run_step_using N.to_nat id (fun (q : nat) => Nat.eqb q 0) (runtime_decode (snd (fst runtime))) (runtime_action_using ENCODE runtime) (runtime_goto_at runtime).

Definition runtime_step (runtime : RuntimeTable N T) : RunState N T -> RunState N T + (ParseError N T + raw_parse_tree N T) :=
  runtime_step_using (SymbolDictionary.encode (fst (fst runtime))) runtime.

Lemma runtime_terminals_contains (P : Parser N T) (row : list (T_aug T * option (action N T))) (t : T_aug T) (entry : option (action N T))
  (ROW : L.In row P.(action_rows))
  (CELL : L.In (t, entry) row)
  : L.In t (runtime_terminals P).
Proof.
  unfold runtime_terminals. rewrite generation_lookaheads_member. rewrite L.in_concat.
  exists (L.map fst row). split; [now eapply L.in_map | ].
  change (L.In (fst (t, entry)) (L.map fst row)). now eapply L.in_map.
Qed.

Lemma runtime_nonterminals_goto (P : Parser N T) (row : list (N_aug N * nat)) (A : N_aug N) (q : nat)
  (ROW : L.In row P.(goto_rows))
  (CELL : L.In (A, q) row)
  : L.In A (runtime_nonterminals P).
Proof.
  unfold runtime_nonterminals, B.dollar. rewrite SymbolDictionary.of_rows_spec, L.concat_app, L.in_app_iff. left. rewrite L.in_concat.
  exists (L.map fst row). split; [now eapply L.in_map | ].
  change (L.In (fst (A, q)) (L.map fst row)). now eapply L.in_map.
Qed.

Lemma runtime_nonterminals_reduce (P : Parser N T) (row : list (T_aug T * option (action N T))) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T))
  (ROW : L.In row P.(action_rows))
  (CELL : L.In (t, Some (Reduce A omega)) row)
  : L.In A (runtime_nonterminals P).
Proof.
  unfold runtime_nonterminals, B.dollar. rewrite SymbolDictionary.of_rows_spec, L.concat_app, L.in_app_iff. right. rewrite L.in_concat.
  exists (L.mapMaybe (fun (cell : T_aug T * option (action N T)) => match snd cell with Some (Reduce A _) => Some A | _ => None end) row).
  split; [now eapply L.in_map | ]. rewrite L.in_mapMaybe_iff.
  exists (t, Some (Reduce A omega)). now split.
Qed.

Lemma runtime_action_at_spec (P : Parser N T) (q : nat) (t : T_aug T)
  : runtime_action_at (compile_runtime P) q t = option_map (runtime_action (runtime_nonterminals P)) (action_at P q t).
Proof.
  unfold runtime_action_at, runtime_action_using, binary_action_using, compile_runtime, compile_runtime_using. simpl fst. simpl snd.
  rewrite BinaryTrie.NMap.lookup_indexed, L.nth_error_map.
  unfold action_at, lookup_action. destruct (L.nth_error P.(action_rows) q) as [row | ] eqn: ROW; simpl.
  - change (maybe None (fun (key : BinNums.N) => BinaryTrie.NMap.lookup key (SymbolDictionary.index_optional (runtime_terminals P) (map (fun (cell : T_aug T * option (action N T)) => (fst cell, option_map (runtime_action (runtime_nonterminals P)) (snd cell))) row))) (SymbolDictionary.encode (runtime_terminals P) t) = option_map (runtime_action (runtime_nonterminals P)) (maybe None snd (L.find (fun (cell : T_aug T * option (action N T)) => Prelude.eqb (fst cell) t) row))).
    rewrite SymbolDictionary.lookup_index_optional.
    + clear ROW. induction row as [ | [t' entry] row IH]; simpl; [reflexivity | ].
      destruct (Prelude.eqb t' t); simpl; [reflexivity | exact IH].
    + intros t' entry CELL. rewrite L.in_map_iff in CELL. destruct CELL as ([t'' entry'] & EQ & CELL). simpl in EQ. inv EQ.
      eapply runtime_terminals_contains; [ | exact CELL]. eapply L.nth_error_In. exact ROW.
  - destruct (SymbolDictionary.encode (runtime_terminals P) t); reflexivity.
Qed.

Lemma runtime_goto_at_spec (P : Parser N T) (q : nat) (A : N_aug N)
  (IN : L.In A (runtime_nonterminals P))
  : runtime_goto_at (compile_runtime P) q (symbol_key (runtime_nonterminals P) A) = goto_at P q A.
Proof.
  unfold runtime_goto_at, binary_goto_at, compile_runtime, compile_runtime_using. simpl fst. simpl snd.
  rewrite BinaryTrie.NMap.lookup_indexed, L.nth_error_map.
  unfold goto_at, lookup_goto. destruct (L.nth_error P.(goto_rows) q) as [row | ] eqn: ROW; simpl; [ | reflexivity].
  change (N.to_nat (maybe 0%N id (BinaryTrie.NMap.lookup (symbol_key (runtime_nonterminals P) A) (SymbolDictionary.index_optional (runtime_nonterminals P) (map (fun (cell : N_aug N * nat) => (fst cell, if Nat.eqb (snd cell) 0 then None else Some (N.of_nat (snd cell)))) row)))) = maybe 0 snd (L.find (fun (cell : N_aug N * nat) => Prelude.eqb (fst cell) A) row)).
  obtain (key & ENCODE) with IN by SymbolDictionary.encode_complete.
  assert (LOOKUP : BinaryTrie.NMap.lookup key (SymbolDictionary.index_optional (runtime_nonterminals P) (L.map (fun (cell : N_aug N * nat) => (fst cell, if Nat.eqb (snd cell) 0 then None else Some (N.of_nat (snd cell)))) row)) = maybe None snd (L.find (fun (cell : N_aug N * option BinNums.N) => Prelude.eqb (fst cell) A) (L.map (fun (cell : N_aug N * nat) => (fst cell, if Nat.eqb (snd cell) 0 then None else Some (N.of_nat (snd cell)))) row))).
  { rewrite <- SymbolDictionary.lookup_index_optional with (dictionary := runtime_nonterminals P).
    - now rewrite ENCODE.
    - intros A' q' CELL. rewrite L.in_map_iff in CELL. destruct CELL as ([A'' q''] & EQ & CELL). simpl in EQ. inv EQ.
      eapply runtime_nonterminals_goto; [ | exact CELL]. eapply L.nth_error_In. exact ROW.
  }
  unfold symbol_key, id. rewrite ENCODE. simpl. rewrite LOOKUP.
  clear ROW LOOKUP. induction row as [ | [A' q'] row IH]; simpl; [reflexivity | ].
  destruct (Prelude.eqb A' A); simpl; [ | exact IH].
  destruct (Nat.eqb q' 0) eqn: ZERO; simpl.
  - rewrite Nat.eqb_eq in ZERO. now subst q'.
  - now rewrite Nat2N.id.
Qed.

Lemma runtime_decode_key (dictionary : SymbolDictionary.t (N_aug N)) (A : N_aug N)
  (IN : L.In A dictionary)
  : runtime_decode dictionary (symbol_key dictionary A) = A.
Proof.
  obtain (key & ENCODE) with IN by SymbolDictionary.encode_complete.
  unfold runtime_decode, symbol_key, id. rewrite ENCODE. simpl.
  rewrite SymbolDictionary.encode_sound with (x := A) by exact ENCODE. reflexivity.
Qed.

Lemma runtime_action_lhs (P : Parser N T) (q : nat) (t : T_aug T) (A : N_aug N) (omega : list (N_aug N + T_aug T))
  (ACTION : action_at P q t = Some (Reduce A omega))
  : L.In A (runtime_nonterminals P).
Proof.
  unfold action_at, lookup_action in ACTION.
  destruct (L.nth_error P.(action_rows) q) as [row | ] eqn: ROW; [ | discriminate]. simpl in ACTION.
  destruct (L.find (fun (cell : T_aug T * option (action N T)) => Prelude.eqb (fst cell) t) row) as [[t' entry] | ] eqn: CELL; [ | discriminate].
  simpl in ACTION. subst entry. obtain [MEMBER MATCH] with CELL by L.find_some.
  eapply runtime_nonterminals_reduce; [ | exact MEMBER]. eapply L.nth_error_In. exact ROW.
Qed.

Lemma runtime_step_spec (P : Parser N T) (state : RunState N T)
  : runtime_step (compile_runtime P) state = run_step P state.
Proof.
  unfold runtime_step, runtime_step_using, run_step, run_step_using, id. fold (runtime_action_at (compile_runtime P) state.(runner_state) (input_lookahead state.(runner_input))). rewrite runtime_action_at_spec.
  destruct (action_at P state.(runner_state) (input_lookahead state.(runner_input))) as [[q' | A omega] | ] eqn: ACTION; simpl; [now rewrite Nat2N.id | | reflexivity].
  obtain IN with ACTION by runtime_action_lhs.
  rewrite runtime_decode_key by exact IN.
  destruct (pop_count (length omega) state.(runner_state) state.(runner_stack) []) as [[[q' taus] stack'] | ]; [ | reflexivity].
  now rewrite runtime_goto_at_spec by exact IN.
Qed.

Definition binary_step_using (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) : RunState' N T BinNums.N -> RunState' N T BinNums.N + (ParseError N T + raw_parse_tree N T) :=
  run_step_using id N.to_nat (fun (q : BinNums.N) => N.eqb q 0) (runtime_decode (snd (fst runtime))) (binary_action_using ENCODE runtime) (binary_goto_at runtime).

Definition decode_stack : list (BinNums.N * raw_parse_tree N T) -> list (nat * raw_parse_tree N T) :=
  map (fun (entry : BinNums.N * raw_parse_tree N T) => (N.to_nat (fst entry), snd entry)).

Definition decode_state (state : RunState' N T BinNums.N) : RunState N T :=
  mk_run_state (N.to_nat state.(runner_state)) (decode_stack state.(runner_stack)) state.(runner_input).

Lemma pop_count_decode (arity : nat) (q : BinNums.N) (stack : list (BinNums.N * raw_parse_tree N T)) (taus : list (raw_parse_tree N T))
  : pop_count arity (N.to_nat q) (decode_stack stack) taus = option_map (fun (result : BinNums.N * list (raw_parse_tree N T) * list (BinNums.N * raw_parse_tree N T)) => (N.to_nat (fst (fst result)), snd (fst result), decode_stack (snd result))) (pop_count arity q stack taus).
Proof.
  revert q stack taus. induction arity as [ | arity IH]; intros q stack taus; simpl.
  - reflexivity.
  - destruct stack as [ | [q' tau] stack]; simpl; [reflexivity | ]. eapply IH.
Defined.

(** These simulations transport accessibility after the deferred constructors
    are exhausted, so their equality witnesses must remain computational. *)

Corollary binary_action_using_spec (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) (q : BinNums.N) (t : T_aug T)
  : runtime_action_using ENCODE runtime (N.to_nat q) t = binary_action_using ENCODE runtime q t.
Proof.
  destruct (N.eq_dec (N.of_nat (N.to_nat q)) q) as [EQ | NE].
  - unfold runtime_action_using, binary_action_using. now rewrite EQ.
  - contradiction NE. eapply N2Nat.id.
Defined.

Corollary binary_goto_at_spec (runtime : RuntimeTable N T) (q : BinNums.N) (key : BinNums.N)
  : runtime_goto_at runtime (N.to_nat q) key = N.to_nat (binary_goto_at runtime q key).
Proof.
  destruct (N.eq_dec (N.of_nat (N.to_nat q)) q) as [EQ | NE].
  - unfold runtime_goto_at, binary_goto_at. now rewrite EQ.
  - contradiction NE. eapply N2Nat.id.
Defined.

Lemma binary_step_using_spec (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) (state : RunState' N T BinNums.N)
  : either (fun (state' : RunState' N T BinNums.N) => inl (decode_state state')) inr (binary_step_using ENCODE runtime state) = runtime_step_using ENCODE runtime (decode_state state).
Proof.
  destruct state as [q stack x]. unfold binary_step_using, runtime_step_using, run_step_using, decode_state. simpl.
  rewrite binary_action_using_spec.
  destruct (binary_action_using ENCODE runtime q (input_lookahead x)) as [[q' | [A arity]] | ]; simpl; [ | | reflexivity].
  - destruct x as [ | t x]; simpl; [ | reflexivity].
    destruct stack as [ | [q'' tau] stack]; simpl; [reflexivity | ].
    destruct stack as [ | [q''' tau'] stack]; reflexivity.
  - rewrite pop_count_decode.
    destruct (pop_count arity q stack []) as [[[q' taus] stack'] | ]; simpl; [ | reflexivity].
    rewrite binary_goto_at_spec.
    destruct (binary_goto_at runtime q' A) as [ | q'']; simpl; [reflexivity | ].
    destruct (Nat.eqb (Pos.to_nat q'') 0) eqn: ZERO; [ | reflexivity].
    rewrite Nat.eqb_eq in ZERO. change (N.to_nat (N.pos q'') = N.to_nat 0%N) in ZERO.
    obtain CONTRADICTION with ZERO by N2Nat.inj. discriminate.
Defined.

Lemma binary_state_normal (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) (state : RunState' N T BinNums.N)
  (NORMAL : SN.sn (SN.step_relation (runtime_step_using ENCODE runtime)) (decode_state state))
  : SN.sn (SN.step_relation (binary_step_using ENCODE runtime)) state.
Proof.
  eapply SN.inverse_image_sn with (f := decode_state); [ | exact NORMAL].
  intros state' state'' STEP. unfold SN.step_relation in *.
  rewrite <- binary_step_using_spec, STEP. reflexivity.
Defined.

Lemma binary_evaluates_spec (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) (state : RunState' N T BinNums.N) (result : ParseError N T + raw_parse_tree N T)
  (EVALUATES : SN.evaluates (binary_step_using ENCODE runtime) state result)
  : SN.evaluates (runtime_step_using ENCODE runtime) (decode_state state) result.
Proof.
  induction EVALUATES as [state result STOP | state state' result NEXT REST IH].
  - eapply SN.evaluates_stop. rewrite <- binary_step_using_spec, STOP. reflexivity.
  - eapply SN.evaluates_next; [ | exact IH]. rewrite <- binary_step_using_spec, NEXT. reflexivity.
Qed.

Definition runtime_termination_using (ENCODE : T_aug T -> option BinNums.N) (start : nat) (runtime : RuntimeTable N T) : Prop :=
  forall x : list T, SN.sn (SN.step_relation (runtime_step_using ENCODE runtime)) (mk_run_state start [] x).

Definition runtime_termination (start : nat) (runtime : RuntimeTable N T) : Prop :=
  runtime_termination_using (SymbolDictionary.encode (fst (fst runtime))) start runtime.

Lemma binary_initial_normal (ENCODE : T_aug T -> option BinNums.N) (start : nat) (runtime : RuntimeTable N T) (x : list T)
  (NORMAL : runtime_termination_using ENCODE start runtime)
  : SN.sn (SN.step_relation (binary_step_using ENCODE runtime)) (mk_run_state (N.of_nat start) [] x).
Proof.
  destruct (Nat.eq_dec (N.to_nat (N.of_nat start)) start) as [START | NE].
  - eapply binary_state_normal. unfold decode_state. simpl. rewrite START. exact (NORMAL x).
  - contradiction NE. eapply Nat2N.id.
Defined.

Definition run_encoded (ENCODE : T_aug T -> option BinNums.N) (start : nat) (runtime : RuntimeTable N T) (NORMAL : runtime_termination_using ENCODE start runtime) (x : list T) : ParseError N T + raw_parse_tree N T :=
  SN.run (binary_step_using ENCODE runtime) (mk_run_state (N.of_nat start) [] x) (SN.sn_intro_deferred 50 (fun (_ : unit) => binary_initial_normal ENCODE start runtime x NORMAL)).

Lemma run_encoded_spec (ENCODE : T_aug T -> option BinNums.N) (start : nat) (runtime : RuntimeTable N T) (x : list T) (result : ParseError N T + raw_parse_tree N T)
  (NORMAL : runtime_termination_using ENCODE start runtime)
  : run_encoded ENCODE start runtime NORMAL x = result <-> SN.evaluates (runtime_step_using ENCODE runtime) (mk_run_state start [] x) result.
Proof.
  assert (EVALUATES : SN.evaluates (runtime_step_using ENCODE runtime) (mk_run_state start [] x) (run_encoded ENCODE start runtime NORMAL x)).
  { pose proof (SN.run_sound (binary_step_using ENCODE runtime) (mk_run_state (N.of_nat start) [] x) (SN.sn_intro_deferred 50 (fun (_ : unit) => binary_initial_normal ENCODE start runtime x NORMAL))) as RUN.
    obtain EVALUATES with RUN by binary_evaluates_spec.
    change (SN.evaluates (runtime_step_using ENCODE runtime) (mk_run_state (N.to_nat (N.of_nat start)) [] x) (run_encoded ENCODE start runtime NORMAL x)) in EVALUATES.
    rewrite Nat2N.id in EVALUATES. exact EVALUATES.
  }
  split.
  - intros <-. exact EVALUATES.
  - intros EVALUATES'. eapply SN.evaluates_deterministic; [exact EVALUATES | exact EVALUATES'].
Qed.

Definition run_using (start : nat) (runtime : RuntimeTable N T) : runtime_termination start runtime -> list T -> ParseError N T + raw_parse_tree N T :=
  run_encoded (SymbolDictionary.encode (fst (fst runtime))) start runtime.

Corollary runtime_step_using_spec (ENCODE : T_aug T -> option BinNums.N) (runtime : RuntimeTable N T) (state : RunState N T)
  (ENCODED : forall t : T_aug T, ENCODE t = SymbolDictionary.encode (fst (fst runtime)) t)
  : runtime_step_using ENCODE runtime state = runtime_step runtime state.
Proof.
  unfold runtime_step, runtime_step_using, run_step_using, runtime_action_using, binary_action_using. now rewrite ENCODED.
Qed.

Lemma runtime_termination_using_of_runtime (ENCODE : T_aug T -> option BinNums.N) (start : nat) (runtime : RuntimeTable N T)
  (ENCODED : forall t : T_aug T, ENCODE t = SymbolDictionary.encode (fst (fst runtime)) t)
  (NORMAL : runtime_termination start runtime)
  : runtime_termination_using ENCODE start runtime.
Proof.
  intros x. eapply SN.subrelation_sn with (R' := SN.step_relation (runtime_step runtime)).
  - intros state state' STEP. unfold SN.step_relation in *. now rewrite runtime_step_using_spec in STEP by exact ENCODED.
  - exact (NORMAL x).
Qed.

Lemma run_encoded_equiv (ENCODE : T_aug T -> option BinNums.N) (start : nat) (runtime : RuntimeTable N T) (x : list T)
  (ENCODED : forall t : T_aug T, ENCODE t = SymbolDictionary.encode (fst (fst runtime)) t)
  (NORMAL : runtime_termination_using ENCODE start runtime)
  (NORMAL' : runtime_termination start runtime)
  : run_encoded ENCODE start runtime NORMAL x = run_using start runtime NORMAL' x.
Proof.
  assert (EVALUATES : SN.evaluates (runtime_step_using ENCODE runtime) (mk_run_state start [] x) (run_encoded ENCODE start runtime NORMAL x)).
  { rewrite <- run_encoded_spec. reflexivity. }
  symmetry. unfold run_using. rewrite run_encoded_spec.
  induction EVALUATES as [state result STOP | state state' result NEXT REST IH].
  - eapply SN.evaluates_stop. now rewrite runtime_step_using_spec in STOP by exact ENCODED.
  - eapply SN.evaluates_next; [ | exact IH]. now rewrite runtime_step_using_spec in NEXT by exact ENCODED.
Qed.

End RUNTIME.

Section PREPARATION.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[projections(primitive)]
Record PreparedParser : Type :=
  mkPreparedParser
  { prepared_table : Parser N T
  ; prepared_runtime : RuntimeTable N T
  ; prepared_runtime_generated : compile_runtime prepared_table = prepared_runtime
  ; prepared_termination : initial_termination prepared_table
  } as prepared.

Definition mk_prepared_cached (P : Parser N T) (runtime : RuntimeTable N T) : compile_runtime P = runtime -> initial_termination P -> PreparedParser :=
  mkPreparedParser P runtime.

Definition mk_prepared (P : Parser N T) : initial_termination P -> PreparedParser :=
  mk_prepared_cached P (compile_runtime P) eq_refl.

Definition prepared_step (prepared : PreparedParser) : RunState N T -> RunState N T + (ParseError N T + raw_parse_tree N T) :=
  runtime_step prepared.(prepared_runtime).

Corollary prepared_step_spec (prepared : PreparedParser) (state : RunState N T)
  : prepared_step prepared state = run_step prepared.(prepared_table) state.
Proof.
  unfold prepared_step. rewrite <- prepared_runtime_generated. eapply runtime_step_spec.
Qed.

Lemma prepared_step_normal (prepared : PreparedParser) (x : list T)
  : SN.sn (SN.step_relation (prepared_step prepared)) (run_initial prepared.(prepared_table) x).
Proof.
  eapply SN.subrelation_sn with (R' := SN.step_relation (run_step prepared.(prepared_table))).
  - intros state state' STEP. unfold SN.step_relation in *. now rewrite prepared_step_spec in STEP.
  - exact (prepared.(prepared_termination) x).
Qed.

Corollary runtime_termination_of_initial (P : Parser N T) (start : nat) (runtime : RuntimeTable N T)
  (START : P.(start_state) = start)
  (GENERATED : compile_runtime P = runtime)
  (NORMAL : initial_termination P)
  : runtime_termination start runtime.
Proof.
  intros x. rewrite <- START. exact (prepared_step_normal (mk_prepared_cached P runtime GENERATED NORMAL) x).
Qed.

Lemma prepared_evaluates_spec (prepared : PreparedParser) (state : RunState N T) (result : ParseError N T + raw_parse_tree N T)
  : SN.evaluates (prepared_step prepared) state result <-> SN.evaluates (run_step prepared.(prepared_table)) state result.
Proof.
  split; intros EVALUATES; induction EVALUATES as [state result STOP | state state' result NEXT REST IH].
  - eapply SN.evaluates_stop. now rewrite prepared_step_spec in STOP.
  - eapply SN.evaluates_next; [ | exact IH]. now rewrite prepared_step_spec in NEXT.
  - eapply SN.evaluates_stop. now rewrite prepared_step_spec.
  - eapply SN.evaluates_next; [ | exact IH]. now rewrite prepared_step_spec.
Qed.

Lemma parser_head_check_diverges (P : Parser N T) (head : parser_control N T * nat)
  (FAILED : parser_head_check P = Some head)
  : exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x).
Proof.
  unfold parser_head_check in FAILED.
  obtain (FROZEN & REACHED & LOOP) with FAILED by Exact.Check.compiled_check_some.
  destruct head as [control q]. rewrite Pushdown.head_reachable_iff in REACHED.
  destruct REACHED as (stack & REACHED).
  eapply parser_reachable_frozen_cycle_run; [exact REACHED | exact FROZEN | exact LOOP].
Qed.

(** The cheap negative branch keeps just the final, reachable head. Only the
    diagnostic interface reconstructs the two paths. *)
Definition certify_exact_head (P : Parser N T) : initial_termination P + { h : parser_control N T * nat | parser_head_check P = Some h }.
Proof.
  destruct (parser_head_check P) as [h | ] eqn: FOUND.
  - right. now exists h.
  - left. eapply parser_head_check_sound. exact FOUND.
Defined.

Definition certify_exact_termination (P : Parser N T) : {initial_termination P} + {exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x)}.
Proof.
  destruct (certify_exact_head P) as [NORMAL | [h FOUND]].
  - now left.
  - right. eapply parser_head_check_diverges. exact FOUND.
Defined.

Definition classify_termination (P : Parser N T) : initial_termination P + { h : parser_control N T * nat | parser_head_check P = Some h } :=
  match Compact.generate_checked P with
  | Some (@exist _ _ plan CHECK) => inl (initial_termination_of_condition P (Compact.check_sound P plan CHECK))
  | None => certify_exact_head P
  end.

Definition generate_initial_certificate (P : Parser N T) : option (initial_termination P) :=
  either Some (fun _ => None) (classify_termination P).

Definition diagnose_termination (P : Parser N T) : initial_termination P + { cert : Negative.certificate N T | Negative.check P cert = true } :=
  match classify_termination P with
  | inl NORMAL => inl NORMAL
  | inr (@exist _ _ h FOUND) => inr (Negative.of_head P h FOUND)
  end.

Theorem negative_certificate_iff (P : Parser N T)
  : (exists cert, Negative.check P cert = true) <-> (exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x)).
Proof.
  split.
  - intros (cert & CHECK). exists (Negative.input P cert). now apply Negative.check_sound.
  - intros (x & INFINITE). destruct (diagnose_termination P) as [NORMAL | [cert CHECK]]; [ | now exists cert].
    exfalso. eapply SN.sn_not_forever; [apply NORMAL | exact INFINITE].
Qed.

Definition diagnose_termination_compressed (P : Parser N T) : initial_termination P + { cert : Negative.Compressed.certificate N T | Negative.Compressed.check P cert = true } :=
  match classify_termination P with
  | inl NORMAL => inl NORMAL
  | inr (@exist _ _ h FOUND) => inr (Negative.Compressed.of_head P h FOUND)
  end.

Theorem compressed_negative_certificate_iff (P : Parser N T)
  : (exists cert, Negative.Compressed.check P cert = true) <-> (exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x)).
Proof.
  split.
  - intros (cert & CHECK). exists (SharedWord.contents (Negative.Compressed.input P cert)). now apply Negative.Compressed.check_sound.
  - intros (x & INFINITE). destruct (diagnose_termination_compressed P) as [NORMAL | [cert CHECK]]; [ | now exists cert].
    exfalso. eapply SN.sn_not_forever; [apply NORMAL | exact INFINITE].
Qed.

Theorem bounded_negative_certificate_iff (P : Parser N T)
  : (exists cert, Negative.Compressed.check P cert = true /\ PushdownCertificateGen.records cert.(Negative.Compressed.paths) <= PushdownCertificateGen.record_bound (parser_pushdown P) (PdsChoose, P.(start_state)) cert.(Negative.Compressed.head)) <-> (exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x)).
Proof.
  split.
  - intros (cert & CHECK & _). exists (SharedWord.contents (Negative.Compressed.input P cert)). now apply Negative.Compressed.check_sound.
  - intros (x & INFINITE). destruct (classify_termination P) as [NORMAL | [h FOUND]].
    + exfalso. eapply SN.sn_not_forever; [apply NORMAL | exact INFINITE].
    + exists (proj1_sig (Negative.Compressed.of_head P h FOUND)). split.
      * exact (proj2_sig (Negative.Compressed.of_head P h FOUND)).
      * rewrite Negative.Compressed.of_head_preserves_head. exact (Negative.Compressed.of_head_bound P h FOUND).
Qed.

Lemma generate_initial_certificate_failure (P : Parser N T)
  (FAILED : generate_initial_certificate P = None)
  : exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x).
Proof.
  unfold generate_initial_certificate in FAILED.
  destruct (classify_termination P) as [NORMAL | [h FOUND]]; [discriminate | ].
  eapply parser_head_check_diverges. exact FOUND.
Qed.

Theorem generate_initial_certificate_iff (P : Parser N T)
  : (exists NORMAL, generate_initial_certificate P = Some NORMAL) <-> initial_termination P.
Proof.
  split.
  - intros (NORMAL & GENERATED). exact NORMAL.
  - intros NORMAL. destruct (generate_initial_certificate P) as [NORMAL' | ] eqn: GENERATED; [now exists NORMAL' | ].
    obtain (x & INFINITE) with GENERATED by generate_initial_certificate_failure.
    exfalso. eapply SN.sn_not_forever; [eapply NORMAL | exact INFINITE].
Qed.

Lemma generate_initial_certificate_checked (P : Parser N T)
  (CERTIFIED : maybe false (fun _ : initial_termination P => true) (generate_initial_certificate P) = true)
  : initial_termination P.
Proof.
  destruct (generate_initial_certificate P) as [NORMAL | ]; [exact NORMAL | discriminate].
Qed.

Theorem generate_initial_certificate_failure_iff (P : Parser N T)
  : generate_initial_certificate P = None <-> (exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x)).
Proof.
  split; [eapply generate_initial_certificate_failure | ].
  intros (x & INFINITE). destruct (generate_initial_certificate P) as [NORMAL | ] eqn: GENERATED; [ | reflexivity].
  exfalso. eapply SN.sn_not_forever; [eapply NORMAL | exact INFINITE].
Qed.

Definition prepare (P : Parser N T) : option PreparedParser :=
  fmap (mk_prepared P) (generate_initial_certificate P).

Lemma prepare_table (P : Parser N T) (prepared : PreparedParser)
  (PREPARED : prepare P = Some prepared)
  : prepared.(prepared_table) = P.
Proof.
  unfold prepare in PREPARED. destruct (generate_initial_certificate P) as [NORMAL | ]; [ | discriminate].
  now inv PREPARED.
Qed.

Lemma prepare_complete (P : Parser N T)
  (NORMAL : initial_termination P)
  : exists prepared, prepare P = Some prepared.
Proof.
  rewrite <- generate_initial_certificate_iff in NORMAL. destruct NORMAL as (NORMAL & GENERATED).
  exists (mk_prepared P NORMAL). unfold prepare. now rewrite GENERATED.
Qed.

Theorem prepare_initial_iff (P : Parser N T)
  : (exists prepared, prepare P = Some prepared) <-> initial_termination P.
Proof.
  split; [ | eapply prepare_complete].
  intros (prepared & PREPARED). obtain TABLE with PREPARED by prepare_table.
  rewrite <- TABLE. exact prepared.(prepared_termination).
Qed.

Theorem prepare_failure_iff (P : Parser N T)
  : prepare P = None <-> (exists x, SN.forever (SN.step_relation (run_step P)) (run_initial P x)).
Proof.
  rewrite <- generate_initial_certificate_failure_iff. unfold prepare.
  destruct (generate_initial_certificate P); simpl; split; congruence.
Qed.

Theorem prepare_failure_not_sn_iff (P : Parser N T)
  : prepare P = None <-> (exists x, ~ SN.sn (SN.step_relation (run_step P)) (run_initial P x)).
Proof.
  split.
  - rewrite prepare_failure_iff. intros (x & INFINITE). exists x. intros NORMAL.
    eapply SN.sn_not_forever; [exact NORMAL | exact INFINITE].
  - intros (x & NOT_NORMAL). destruct (prepare P) as [prepared | ] eqn: PREPARED; [ | reflexivity].
    obtain TABLE with PREPARED by prepare_table.
    exfalso. eapply NOT_NORMAL. rewrite <- TABLE. exact (prepared.(prepared_termination) x).
Qed.

Lemma prepare_summary_complete (P : Parser N T) (plan : list (T_aug T * list summary_request))
  (GENERATED : generate_termination_plan P = Some plan)
  : exists prepared, prepare P = Some prepared.
Proof.
  eapply prepare_complete. eapply initial_termination_of_condition.
  eapply generate_termination_plan_sound. exact GENERATED.
Qed.

Definition run (prepared : PreparedParser) : list T -> ParseError N T + raw_parse_tree N T :=
  run_using prepared.(prepared_table).(start_state) prepared.(prepared_runtime) (prepared_step_normal prepared).

Corollary run_spec (prepared : PreparedParser) (x : list T) (result : ParseError N T + raw_parse_tree N T)
  : run prepared x = result <-> SN.evaluates (run_step prepared.(prepared_table)) (run_initial prepared.(prepared_table) x) result.
Proof.
  unfold run, run_using. rewrite run_encoded_spec. now rewrite <- prepared_evaluates_spec.
Qed.

Corollary run_normal (prepared : PreparedParser) (x : list T)
  (NORMAL : SN.sn (SN.step_relation (run_step prepared.(prepared_table))) (run_initial prepared.(prepared_table) x))
  : run prepared x = SN.run (run_step prepared.(prepared_table)) (run_initial prepared.(prepared_table) x) NORMAL.
Proof.
  rewrite run_spec. eapply SN.run_sound.
Qed.

Corollary run_certificates_equal (prepared : PreparedParser) (prepared' : PreparedParser) (x : list T)
  (TABLE : prepared.(prepared_table) = prepared'.(prepared_table))
  : run prepared x = run prepared' x.
Proof.
  rewrite run_spec, TABLE. rewrite <- run_spec. reflexivity.
Qed.

Corollary run_using_equiv (prepared : PreparedParser) (start : nat) (runtime : RuntimeTable N T) (x : list T)
  (START : prepared.(prepared_table).(start_state) = start)
  (RUNTIME : prepared.(prepared_runtime) = runtime)
  (NORMAL : runtime_termination start runtime)
  : run_using start runtime NORMAL x = run prepared x.
Proof.
  revert NORMAL. rewrite <- START, <- RUNTIME. intros NORMAL. unfold run, run_using, run_encoded. eapply SN.run_pirrel.
Qed.

End PREPARATION.

#[global] Arguments PreparedParser N T {N_hasEqDec} {T_hasEqDec}.

Section PREPARED_OPERATIONAL_SEMANTICS.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Corollary run_operational_spec (prepared : PreparedParser N T) (x : list T) (result : ParseError N T + raw_parse_tree N T)
  : run prepared x = result <-> parsing_run prepared.(prepared_table) (run_initial prepared.(prepared_table) x) result.
Proof.
  rewrite run_spec. now rewrite <- parsing_run_spec.
Qed.

Theorem run_failure_iff_no_accept (prepared : PreparedParser N T) (x : list T)
  : (exists error, run prepared x = inl error) <-> ~ (exists tau, parsing_run prepared.(prepared_table) (run_initial prepared.(prepared_table) x) (inr tau)).
Proof.
  split.
  - intros (error & FAILURE) (tau & ACCEPT). rewrite <- run_operational_spec in ACCEPT. congruence.
  - intros NONE. destruct (run prepared x) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. exists tau. now rewrite <- run_operational_spec.
Qed.

End PREPARED_OPERATIONAL_SEMANTICS.

Section PREPARE_BUILT.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Definition prepare_built (result : BuildError N T + Parser N T) : BuildError N T + PreparedParser N T := do
  'P <- result;
  maybe (inl UncertifiedTermination) inr (prepare P).

Lemma prepare_built_table (result : BuildError N T + Parser N T) (prepared : PreparedParser N T)
  (BUILT : prepare_built result = inr prepared)
  : result = inr prepared.(prepared_table).
Proof.
  unfold prepare_built in BUILT. destruct result as [error | P]; simpl in BUILT; [discriminate | ].
  destruct (prepare P) as [prepared' | ] eqn: PREPARED; [ | discriminate].
  inv BUILT. now rewrite prepare_table with (P := P) by exact PREPARED.
Qed.

End PREPARE_BUILT.

Section PREPARED_CONSTRUCTION.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Definition build_prepared : BuildError N T + PreparedParser N T :=
  prepare_built (build G).

(** A grammar error, a looping table with its counterexample, or a prepared parser. *)
Definition build_prepared_diagnostic : BuildError N T + (Negative.certificate N T + PreparedParser N T) := do
  'P <- build G;
  match diagnose_termination P with
  | inl NORMAL => ret (inr (mk_prepared P NORMAL))
  | inr (@exist _ _ cert _) => ret (inl cert)
  end.

Theorem build_prepared_diagnostic_counterexample (cert : Negative.certificate N T)
  (REPORT : build_prepared_diagnostic = inr (inl cert))
  : exists P, build G = inr P /\ Negative.check P cert = true /\ SN.forever (SN.step_relation (run_step P)) (run_initial P (Negative.input P cert)).
Proof.
  unfold build_prepared_diagnostic in REPORT. destruct (build G) as [error | P] eqn: BUILD; [discriminate | ].
  simpl in REPORT. destruct (diagnose_termination P) as [NORMAL | [cert' CHECK]]; [discriminate | ].
  injection REPORT as ->. exists P. splits; [reflexivity | exact CHECK | now apply Negative.check_sound].
Qed.

Theorem build_prepared_diagnostic_erases
  : either inl (either (fun _ => inl UncertifiedTermination) inr) build_prepared_diagnostic = build_prepared.
Proof.
  unfold build_prepared_diagnostic, build_prepared, prepare_built. destruct (build G) as [error | P]; [reflexivity | ].
  simpl. unfold diagnose_termination, prepare, generate_initial_certificate.
  destruct (classify_termination P) as [NORMAL | [h FOUND]]; [reflexivity | ].
  destruct (Negative.of_head P h FOUND). reflexivity.
Qed.

Definition build_prepared_diagnostic_compressed : BuildError N T + (Negative.Compressed.certificate N T + PreparedParser N T) := do
  'P <- build G;
  match diagnose_termination_compressed P with
  | inl NORMAL => ret (inr (mk_prepared P NORMAL))
  | inr (@exist _ _ cert _) => ret (inl cert)
  end.

Theorem build_prepared_diagnostic_compressed_counterexample (cert : Negative.Compressed.certificate N T)
  (REPORT : build_prepared_diagnostic_compressed = inr (inl cert))
  : exists P, build G = inr P /\ Negative.Compressed.check P cert = true /\ SN.forever (SN.step_relation (run_step P)) (run_initial P (SharedWord.contents (Negative.Compressed.input P cert))).
Proof.
  unfold build_prepared_diagnostic_compressed in REPORT. destruct (build G) as [error | P] eqn: BUILD; [discriminate | ].
  simpl in REPORT. destruct (diagnose_termination_compressed P) as [NORMAL | [cert' CHECK]]; [discriminate | ].
  injection REPORT as ->. exists P. splits; [reflexivity | exact CHECK | now apply Negative.Compressed.check_sound].
Qed.

Theorem build_prepared_diagnostic_compressed_erases
  : either inl (either (fun _ => inl UncertifiedTermination) inr) build_prepared_diagnostic_compressed = build_prepared.
Proof.
  unfold build_prepared_diagnostic_compressed, build_prepared, prepare_built. destruct (build G) as [error | P]; [reflexivity | ].
  simpl. unfold diagnose_termination_compressed, prepare, generate_initial_certificate.
  destruct (classify_termination P) as [NORMAL | [h FOUND]]; [reflexivity | ].
  destruct (Negative.Compressed.of_head P h FOUND). reflexivity.
Qed.

Corollary build_prepared_table (prepared : PreparedParser N T)
  (BUILT : build_prepared = inr prepared)
  : build G = inr prepared.(prepared_table).
Proof.
  exact (prepare_built_table (build G) prepared BUILT).
Qed.

Corollary build_prepared_grammar (prepared : PreparedParser N T)
  (BUILT : build_prepared = inr prepared)
  : isCFG G /\ isAllProductive G.
Proof.
  obtain BUILD with BUILT by build_prepared_table.
  obtain (GRAMMAR & PRODUCTIVE & _) with BUILD by build_inr.
  now split.
Qed.

End PREPARED_CONSTRUCTION.

Section GRAMMAR_CORRECTNESS.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

Definition stack_forest (stack : Stack) : raw_parse_forest N T :=
  L.rev (map snd stack).

Corollary stack_forest_cons (q : nat) (tau : raw_parse_tree N T) (stack : Stack)
  : stack_forest ((q, tau) :: stack) = stack_forest stack ++ [tau].
Proof.
  reflexivity.
Qed.

Inductive grammar_stack : nat -> Stack -> Prop :=
  | grammar_stack_start
    : grammar_stack M.(LR0.start_state) []
  | grammar_stack_push (q : nat) (q' : nat) (tau : raw_parse_tree N T) (stack : Stack)
    (STACK : grammar_stack q stack)
    (TREE : tree_valid G tau)
    (EDGE : M.(LR0.transition) q (tree_root tau) = q')
    (STATE : L.In q' M.(LR0.states))
    : grammar_stack q' ((q, tau) :: stack).

Lemma grammar_stack_state (q : nat) (stack : Stack)
  (GRAMMAR : isCFG G)
  (STACK : grammar_stack q stack)
  : L.In q M.(LR0.states).
Proof.
  destruct STACK; [ | exact STATE].
  obtain [_ _ START _ _ _ _] with GRAMMAR by LR0.construct_isGood.
  exact START.
Qed.

Lemma grammar_stack_forest (q : nat) (stack : Stack)
  (STACK : grammar_stack q stack)
  : forest_valid G (stack_forest stack).
Proof.
  induction STACK.
  - econs.
  - rewrite stack_forest_cons, forest_valid_app. split; [exact IHSTACK | ].
    econs; [exact TREE | econs].
Qed.

Lemma grammar_stack_path (q : nat) (stack : Stack)
  (GRAMMAR : isCFG G)
  (STACK : grammar_stack q stack)
  : LR0.reaches M q (forest_roots (stack_forest stack)) M.(LR0.start_state).
Proof.
  induction STACK.
  - econs. obtain [_ _ START _ _ _ _] with GRAMMAR by LR0.construct_isGood. exact START.
  - rewrite stack_forest_cons, forest_roots_app, LR0.reaches_app.
    exists q. split; [exact IHSTACK | ].
    econs 2.
    + eapply grammar_stack_state; [exact GRAMMAR | exact STACK].
    + rewrite EDGE. now econs 1.
Qed.

Lemma grammar_stack_pop (omega : list Sigma) (q : nat) (stack : Stack) (q' : nat) (taus : raw_parse_forest N T) (stack' : Stack)
  (POP : stack_pop omega q stack q' taus stack')
  (STACK : grammar_stack q stack)
  : grammar_stack q' stack' /\ forest_valid G taus /\ length taus = length omega /\ stack_forest stack = stack_forest stack' ++ taus.
Proof.
  induction POP; intros; simpl.
  - splits; [exact STACK | econs | reflexivity | now rewrite L.app_nil_r].
  - inv STACK. obtain (REST & TREES & LENGTH & FOREST) with STACK0 by IHPOP.
    splits; [exact REST | | | ].
    + rewrite forest_valid_app. split; [exact TREES | ]. econs; [exact TREE | econs].
    + rewrite L.length_app. simpl. lia.
    + rewrite stack_forest_cons, FOREST, L.app_assoc. reflexivity.
Qed.

Context (P : Parser N T) (BUILD : build G = inr P).

Lemma grammar_reduction_children (q : nat) (stack : Stack) (t : T_aug T) (A : N_aug N) (omega : list Sigma) (q' : nat) (taus : raw_parse_forest N T) (stack' : Stack)
  (STACK : grammar_stack q stack)
  (ACTION : action_at P q t = Some (Reduce A omega))
  (POP : stack_pop omega q stack q' taus stack')
  : forest_roots taus = omega /\ tree_valid G (PtNode A taus).
Proof.
  obtain (GRAMMAR & PRODUCTIVE & _) with BUILD by build_inr.
  obtain [[STATE REDUCE] _] with BUILD ACTION by build_reduce.
  obtain PATH with GRAMMAR STACK by grammar_stack_path.
  obtain SYMBOLS with PATH by LR0.construct_reaches_symbols.
  obtain (alpha & z & EQ & _ & _ & _) with GRAMMAR PRODUCTIVE SYMBOLS PATH REDUCE by LR0.construct_reduction_sound.
  obtain (REST & TREES & LENGTH & FOREST) with POP STACK by grammar_stack_pop.
  rewrite FOREST, forest_roots_app in EQ.
  assert (LENGTH' : length (forest_roots (stack_forest stack')) = length alpha).
  { pose proof (f_equal (@length Sigma) EQ) as TOTAL.
    rewrite !L.length_app in TOTAL. unfold forest_roots in TOTAL |- *. repeat rewrite L.length_map in TOTAL. rewrite L.length_map. lia.
  }
  obtain [_ ROOTS] with EQ LENGTH' by L.app_eq_length_inv.
  split; [exact ROOTS | ].
  obtain [_ _ _ _ _ _ RULES] with GRAMMAR by LR0.construct_isGood.
  obtain (A' & SAME & RULE) with STATE REDUCE by RULES.
  injection SAME as <-. econs; [now rewrite ROOTS | exact TREES].
Qed.

Variant grammar_run_state (x : list T) (state : RunState N T) : Prop :=
  | grammar_run_state_intro
    (STACK : grammar_stack state.(runner_state) state.(runner_stack))
    (YIELD : yield (stack_forest state.(runner_stack)) ++ map of_T state.(runner_input) = map of_T x)
    : grammar_run_state x state.

Lemma grammar_run_initial (x : list T)
  : grammar_run_state x (run_initial P x).
Proof.
  econs; [ | reflexivity]. simpl. obtain START with BUILD by build_start. rewrite START. econs.
Qed.

Lemma grammar_parsing_step (x : list T) (state : RunState N T) (state' : RunState N T)
  (VALID : grammar_run_state x state)
  (STEP : parsing_step P state state')
  : grammar_run_state x state'.
Proof.
  destruct VALID as [STACK YIELD].
  obtain (GRAMMAR & _) with BUILD by build_inr.
  obtain [_ FRESH _ _ CLOSED _ _] with GRAMMAR by LR0.construct_isGood.
  destruct STEP as [q stack t x' q' ACTION | q stack x' A omega q' taus stack' q'' ACTION POP GOTO NONZERO]; simpl in STACK, YIELD |- *.
  - obtain (EDGE & SOURCE & TARGET) with BUILD ACTION by build_shift.
    change (q' = M.(LR0.transition) q (inr (of_T t))) in EDGE.
    assert (NONZERO : M.(LR0.transition) q (inr (of_T t)) ≠ 0).
    { rewrite <- EDGE. intros EQ. eapply FRESH. rewrite EQ in TARGET. exact TARGET. }
    assert (TERMINAL : L.In (inr (of_T t)) (vocabulary (G_aug G))).
    { eapply LR0.construct_transition_symbol. exact NONZERO. }
    rewrite in_vocabulary_iff with (G := G_aug G) in TERMINAL. simpl in TERMINAL.
    econs.
    + eapply grammar_stack_push; [exact STACK | | | exact TARGET].
      * econs. exact TERMINAL.
      * symmetry. exact EDGE.
    + cbn [runner_stack runner_input]. rewrite stack_forest_cons. unfold raw_parse_forest. rewrite yield_forest_app with (taus := stack_forest stack) (taus' := [PtLeaf (of_T t)]). change ((yield (stack_forest stack) ++ [of_T t]) ++ map of_T x' = map of_T x).
      rewrite <- L.app_assoc. exact YIELD.
  - obtain (ROOTS & TREE) with STACK ACTION POP by grammar_reduction_children.
    obtain (REST & TREES & LENGTH & FOREST) with POP STACK by grammar_stack_pop.
    pose proof (build_goto G P q' A BUILD) as EDGE. rewrite EDGE in GOTO.
    change (M.(LR0.transition) q' (inl A) = q'') in GOTO.
    obtain SOURCE with GRAMMAR REST by grammar_stack_state.
    pose proof (CLOSED q' (inl A) SOURCE) as [TARGET | ZERO].
    + econs.
      * eapply grammar_stack_push; [exact REST | exact TREE | exact GOTO | ].
        now rewrite <- GOTO.
      * cbn [runner_stack runner_input]. rewrite stack_forest_cons. unfold raw_parse_forest. rewrite yield_forest_app with (taus := stack_forest stack') (taus' := [PtNode A taus]). change ((yield (stack_forest stack') ++ (yield taus ++ [])) ++ map of_T x' = map of_T x).
        rewrite L.app_nil_r. rewrite FOREST in YIELD. unfold raw_parse_forest in YIELD. rewrite yield_forest_app in YIELD. exact YIELD.
    + contradiction NONZERO. congruence.
Qed.

Lemma grammar_run_steps (x : list T) (state : RunState N T)
  (STEPS : rtc (SN.step_relation (run_step P)) (run_initial P x) state)
  : grammar_run_state x state.
Proof.
  induction STEPS as [ | state state' STEPS IH STEP].
  - apply grammar_run_initial.
  - unfold SN.step_relation in STEP. rewrite parsing_step_spec in STEP.
    eapply grammar_parsing_step; [exact IH | exact STEP].
Qed.

Lemma grammar_parsing_accept (x : list T) (state : RunState N T) (tau : raw_parse_tree N T)
  (VALID : grammar_run_state x state)
  (ACCEPT : parsing_accept P state tau)
  : tree_valid G tau /\ tree_root tau = inl (of_N G.(CFG.start_symbol)) /\ yield tau = map of_T x.
Proof.
  destruct VALID as [STACK YIELD]. destruct ACCEPT. simpl in STACK, YIELD.
  obtain (GRAMMAR & PRODUCTIVE & _) with BUILD by build_inr.
  obtain PATH with GRAMMAR STACK by grammar_stack_path.
  change (LR0.reaches M q [tree_root tau] M.(LR0.start_state)) in PATH.
  obtain (EDGE & SOURCE & TARGET) with BUILD ACTION by build_shift.
  obtain [_ FRESH _ _ _ _ _] with GRAMMAR by LR0.construct_isGood.
  change (q' = M.(LR0.transition) q (inr EOF)) in EDGE.
  assert (NONZERO : M.(LR0.transition) q (inr EOF) ≠ 0).
  { rewrite <- EDGE. intros EQ. eapply FRESH. rewrite EQ in TARGET. exact TARGET. }
  obtain ROOT with GRAMMAR PRODUCTIVE PATH NONZERO by LR0.construct_accept_symbol.
  inv STACK. splits; [exact TREE | exact ROOT | ].
  change ((yield tau ++ []) ++ [] = map of_T x) in YIELD.
  now rewrite !L.app_nil_r in YIELD.
Qed.

Lemma grammar_parsing_run (x : list T) (state : RunState N T) (tau : raw_parse_tree N T)
  (VALID : grammar_run_state x state)
  (RUN : parsing_run P state (inr tau))
  : tree_valid G tau /\ tree_root tau = inl (of_N G.(CFG.start_symbol)) /\ yield tau = map of_T x.
Proof.
  remember (inr tau) as result eqn: RESULT. revert tau VALID RESULT.
  induction RUN; intros tau' VALID RESULT.
  - injection RESULT as <-. eapply grammar_parsing_accept; [exact VALID | exact ACCEPT].
  - discriminate.
  - eapply IHRUN; [ | exact RESULT]. eapply grammar_parsing_step; [exact VALID | exact STEP].
Qed.

Lemma grammar_reduction_fits (q : nat) (stack : Stack) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (STACK : grammar_stack q stack)
  (ACTION : action_at P q t = Some (Reduce A omega))
  : length omega <= length stack.
Proof.
  obtain (GRAMMAR & PRODUCTIVE & _) with BUILD by build_inr.
  obtain [[STATE REDUCE] _] with BUILD ACTION by build_reduce.
  obtain PATH with GRAMMAR STACK by grammar_stack_path.
  obtain SYMBOLS with PATH by LR0.construct_reaches_symbols.
  obtain (alpha & z & EQ & _ & _ & _) with GRAMMAR PRODUCTIVE SYMBOLS PATH REDUCE by LR0.construct_reduction_sound.
  pose proof (f_equal (@length Sigma) EQ) as LENGTH.
  unfold forest_roots, stack_forest in LENGTH.
  rewrite !L.length_map, L.length_rev, L.length_map, L.length_app in LENGTH. lia.
Qed.

Lemma grammar_acceptance_has_one_frame (q : nat) (stack : Stack) (q' : nat)
  (STACK : grammar_stack q stack)
  (ACTION : action_at P q EOF = Some (Shift q'))
  : length stack = 1.
Proof.
  obtain (GRAMMAR & PRODUCTIVE & _) with BUILD by build_inr.
  obtain PATH with GRAMMAR STACK by grammar_stack_path.
  obtain (EDGE & SOURCE & TARGET) with BUILD ACTION by build_shift.
  obtain [_ FRESH _ _ _ _ _] with GRAMMAR by LR0.construct_isGood.
  change (q' = M.(LR0.transition) q (inr EOF)) in EDGE.
  change (L.In q' M.(LR0.states)) in TARGET.
  assert (NONZERO : M.(LR0.transition) q (inr EOF) ≠ 0).
  { rewrite <- EDGE. intros ZERO. eapply FRESH. rewrite <- ZERO. exact TARGET. }
  obtain EQ with GRAMMAR PRODUCTIVE PATH NONZERO by LR0.construct_accept_context.
  pose proof (f_equal (@length Sigma) EQ) as LENGTH.
  unfold forest_roots, stack_forest in LENGTH.
  rewrite !L.length_map, L.length_rev, L.length_map in LENGTH. exact LENGTH.
Qed.

Lemma grammar_reduction_goto (q : nat) (stack : Stack) (t : T_aug T) (A : N_aug N) (omega : list Sigma) (q' : nat) (taus : raw_parse_forest N T) (stack' : Stack)
  (STACK : grammar_stack q stack)
  (ACTION : action_at P q t = Some (Reduce A omega))
  (POP : stack_pop omega q stack q' taus stack')
  : goto_at P q' A ≠ 0.
Proof.
  obtain (GRAMMAR & PRODUCTIVE & _) with BUILD by build_inr.
  obtain [[STATE REDUCE] _] with BUILD ACTION by build_reduce.
  obtain PATH with GRAMMAR STACK by grammar_stack_path.
  obtain (ROOTS & TREE) with STACK ACTION POP by grammar_reduction_children.
  obtain (REST & TREES & LENGTH & FOREST) with POP STACK by grammar_stack_pop.
  rewrite FOREST, forest_roots_app, ROOTS, LR0.reaches_app in PATH.
  destruct PATH as (q'' & PREFIX & SUFFIX).
  obtain PREFIX' with GRAMMAR REST by grammar_stack_path.
  obtain EQ with PREFIX PREFIX' by LR0.reaches_deterministic. subst q''.
  obtain (TARGET & NONZERO & PATH') with GRAMMAR PRODUCTIVE PREFIX' SUFFIX REDUCE by LALR1.construct_reduction_goto.
  pose proof (build_goto G P q' A BUILD) as EDGE. rewrite EDGE. exact NONZERO.
Qed.

Lemma grammar_parsing_failure (state : RunState N T) (error : ParseError N T)
  (STACK : grammar_stack state.(runner_state) state.(runner_stack))
  (FAILURE : parsing_failure P state error)
  : error = UnexpectedToken state.(runner_state) (input_lookahead state.(runner_input)).
Proof.
  destruct FAILURE; simpl in STACK |- *.
  - reflexivity.
  - exfalso. obtain FIT with STACK ACTION by grammar_reduction_fits. lia.
  - exfalso. obtain NONZERO with STACK ACTION POP by grammar_reduction_goto. exact (NONZERO GOTO).
  - exfalso. obtain SHAPE' with STACK ACTION by grammar_acceptance_has_one_frame. exact (SHAPE SHAPE').
Qed.

Lemma grammar_parsing_run_error (x : list T) (state : RunState N T) (error : ParseError N T)
  (VALID : grammar_run_state x state)
  (RUN : parsing_run P state (inl error))
  : exists q, exists t, error = UnexpectedToken q t.
Proof.
  remember (inl error) as result eqn: RESULT. revert error VALID RESULT.
  induction RUN; intros error' VALID RESULT.
  - discriminate.
  - injection RESULT as <-. destruct VALID as [STACK YIELD].
    obtain ERROR with STACK FAILURE by grammar_parsing_failure.
    now exists state.(runner_state), (input_lookahead state.(runner_input)).
  - eapply IHRUN; [ | exact RESULT]. eapply grammar_parsing_step; [exact VALID | exact STEP].
Qed.

Theorem build_run_failure (TERMINATES : termination_condition P) (x : list T) (error : ParseError N T)
  (RUN : run_with_termination P TERMINATES x = inl error)
  : exists q, exists t, error = UnexpectedToken q t.
Proof.
  rewrite run_with_termination_operational in RUN.
  pose proof (grammar_run_initial x) as INITIAL.
  eapply grammar_parsing_run_error; [exact INITIAL | exact RUN].
Qed.

Theorem build_run_sound (TERMINATES : termination_condition P) (x : list T) (tau : raw_parse_tree N T)
  (RUN : run_with_termination P TERMINATES x = inr tau)
  : parse_tree G x tau.
Proof.
  rewrite run_with_termination_operational in RUN.
  pose proof (grammar_run_initial x) as INITIAL.
  obtain (TREE & ROOT & YIELD) with INITIAL RUN by grammar_parsing_run.
  now econs.
Qed.

End GRAMMAR_CORRECTNESS.

Section GENERATED_PARSER_CORRECTNESS.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Theorem build_prepared_sound (prepared : PreparedParser N T) (x : list T) (tau : raw_parse_tree N T)
  (BUILT : build_prepared G = inr prepared)
  (RUN : run prepared x = inr tau)
  : parse_tree G x tau.
Proof.
  obtain BUILD with BUILT by build_prepared_table.
  rewrite run_operational_spec in RUN.
  pose proof (grammar_run_initial G prepared.(prepared_table) BUILD x) as INITIAL.
  obtain (TREE & ROOT & YIELD) with BUILD INITIAL RUN by grammar_parsing_run.
  now econs.
Qed.

Corollary build_prepared_language_sound (prepared : PreparedParser N T) (x : list T) (tau : raw_parse_tree N T)
  (BUILT : build_prepared G = inr prepared)
  (RUN : run prepared x = inr tau)
  : x \in language G.
Proof.
  obtain [GRAMMAR _] with BUILT by build_prepared_grammar.
  obtain TREE with BUILT RUN by build_prepared_sound.
  eapply parse_tree_language; [exact GRAMMAR | exact TREE].
Qed.

Theorem build_prepared_failure (prepared : PreparedParser N T) (x : list T) (error : ParseError N T)
  (BUILT : build_prepared G = inr prepared)
  (RUN : run prepared x = inl error)
  : exists q, exists t, error = UnexpectedToken q t.
Proof.
  obtain BUILD with BUILT by build_prepared_table.
  rewrite run_operational_spec in RUN.
  pose proof (grammar_run_initial G prepared.(prepared_table) BUILD x) as INITIAL.
  eapply grammar_parsing_run_error; [exact BUILD | exact INITIAL | exact RUN].
Qed.

End GENERATED_PARSER_CORRECTNESS.

Section GENERATOR_CORRECTNESS.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

#[local] Abbreviation M := (LALR1.construct G).
#[local] Opaque LR0.item_discovery.

Corollary build_conflict_free
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (UNIQUE : conflict_free G (LALR1.construct G))
  : exists P, build G = inr P.
Proof.
  exact (build_with_conflict_free G M GOOD PRODUCTIVE UNIQUE).
Qed.

Variant build_conditions : Prop :=
  | build_conditions_intro
    (GRAMMAR : isCFG G)
    (PRODUCTIVE : isAllProductive G)
    (SETTLED : forall q, forall t, candidates G M q t ≠ [] -> (exists a, wins G t (candidates G M q t) a) \/ blocked G t (candidates G M q t))
    : build_conditions.

Theorem build_spec
  : (exists P, build G = inr P) <-> build_conditions.
Proof.
  split.
  - intros (P & BUILD). obtain (GRAMMAR & PRODUCTIVE & _) with BUILD by build_inr.
    econs; [exact GRAMMAR | exact PRODUCTIVE | ].
    intros q t NONEMPTY. destruct (action_at P q t) as [a | ] eqn: ACTION.
    + left. exists a. rewrite <- build_action; [exact ACTION | exact BUILD].
    + right. pose proof (build_no_action G P q t BUILD) as NO_ACTION. rewrite NO_ACTION in ACTION.
      destruct ACTION as [EMPTY | BLOCKED]; [contradiction | exact BLOCKED].
  - intros [GRAMMAR PRODUCTIVE SETTLED]. now eapply build_resolved.
Qed.

Theorem build_failure_iff
  : (exists error, build G = inl error) <-> ~ build_conditions.
Proof.
  split.
  - intros (error & BUILD) CONDITIONS. rewrite <- build_spec in CONDITIONS.
    destruct CONDITIONS as (P & BUILD'). congruence.
  - intros INVALID. destruct (build G) as [error | P] eqn: BUILD; [now exists error | ].
    contradiction INVALID. rewrite <- build_spec. now exists P.
Qed.

Theorem build_prepared_spec
  : (exists prepared, build_prepared G = inr prepared) <-> (exists P, build G = inr P /\ initial_termination P).
Proof.
  split.
  - intros (prepared & BUILT). exists prepared.(prepared_table). split.
    + eapply build_prepared_table. exact BUILT.
    + exact prepared.(prepared_termination).
  - intros (P & BUILD & NORMAL). obtain (prepared & PREPARED) with NORMAL by prepare_complete.
    exists prepared. unfold build_prepared, prepare_built. rewrite BUILD. simpl. now rewrite PREPARED.
Qed.

End GENERATOR_CORRECTNESS.

Section COMPLETENESS.

#[local] Open Scope type_scope.
Context {N : Type} {T : Type}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Stack := (list (nat * raw_parse_tree N T)).

Inductive forest_pushes (q : nat) (stack : Stack) : raw_parse_forest N T -> nat -> Stack -> Prop :=
  | forest_pushes_nil
    : forest_pushes q stack [] q stack
  | forest_pushes_snoc (taus : raw_parse_forest N T) (q' : nat) (stack' : Stack) (q'' : nat) (tau : raw_parse_tree N T)
    (PUSH : forest_pushes q stack taus q' stack')
    : forest_pushes q stack (taus ++ [tau]) q'' ((q', tau) :: stack').

Lemma forest_pushes_pop (q : nat) (stack : Stack) (taus : raw_parse_forest N T) (q' : nat) (stack' : Stack)
  (PUSH : forest_pushes q stack taus q' stack')
  : forall omega, length omega = length taus -> stack_pop omega q' stack' q taus stack.
Proof.
  induction PUSH; intros omega LENGTH.
  - destruct omega; [econs | discriminate].
  - rewrite L.length_app in LENGTH. simpl in LENGTH.
    destruct omega as [ | X omega].
    + simpl in LENGTH. lia.
    + econs. eapply IHPUSH. simpl in LENGTH. lia.
Qed.

Lemma forest_pushes_app (q : nat) (stack : Stack) (taus : raw_parse_forest N T) (q' : nat) (stack' : Stack) (taus' : raw_parse_forest N T) (q'' : nat) (stack'' : Stack)
  (PUSH : forest_pushes q stack taus q' stack')
  (PUSH' : forest_pushes q' stack' taus' q'' stack'')
  : forest_pushes q stack (taus ++ taus') q'' stack''.
Proof.
  induction PUSH'.
  - now rewrite L.app_nil_r.
  - rewrite L.app_assoc. now econs.
Qed.

Context (G : CFG.t N T) (P : Parser N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
Context (BUILD : build G = inr P).
Context (UNIQUE : conflict_free G (LALR1.construct G)).
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery.

Corollary complete_good
  : isCFG G.
Proof.
  obtain [GOOD _] with BUILD by build_inr. exact GOOD.
Qed.

Lemma complete_state_nonzero (q : nat)
  (STATE : L.In q M.(LR0.states))
  : q ≠ 0.
Proof.
  pose proof complete_good as GOOD.
  obtain [_ FRESH _ _ _ _ _] with GOOD by LR0.construct_isGood.
  intros EQ. subst q. contradiction.
Qed.

Definition input_suffix (x : list T) : list (T_aug T) :=
  map of_T x ++ [EOF].

Lemma complete_shift (q : nat) (t : T_aug T) (q' : nat)
  (PATH : LR0.reaches M q' [inr t] q)
  : action_at P q t = Some (Shift q').
Proof.
  obtain TARGET with PATH by LR0.reaches_target.
  obtain EQ with PATH by LR0.reaches_fold. change (M.(LR0.transition) q (inr t) = q') in EQ. subst q'.
  assert (CANDIDATE : candidate G (LALR1.construct G) q t (Shift (M.(LR0.transition) q (inr t)))).
  { econs. now eapply complete_state_nonzero. }
  eapply build_candidate_unique; [exact BUILD | exact CANDIDATE | ].
  intros a' CANDIDATE'. eapply UNIQUE; [exact CANDIDATE' | exact CANDIDATE].
Qed.

Lemma complete_reduce (q : nat) (A : N_aug N) (omega : list Sigma) (alpha : list Sigma) (y : list T)
  (RULE : L.In (A, omega) (production_rules (G_aug G)))
  (SOURCE : A ≠ start_symbol')
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (TAIL : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (input_suffix y))
  (PATH : LR0.reaches M q (alpha ++ omega) M.(LR0.start_state))
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr (input_suffix y)))
  : action_at P q (input_lookahead y) = Some (Reduce A omega).
Proof.
  assert (REDUCE : candidate G (LALR1.construct G) q (input_lookahead y) (Reduce A omega)).
  { assert (CAN : LALR1.can_reduce G (LALR1.construct G) q (input_lookahead y) A omega).
    { obtain (GOOD & PRODUCTIVE & _) with BUILD by build_inr.
      rewrite LALR1.construct_can_reduce_grammar_iff by assumption.
      exists alpha, (match y with [] => [] | _ :: y' => input_suffix y' end).
      destruct y as [ | t y]; cbn [input_lookahead input_suffix L.hd_error maybe B.maybe] in *; now splits.
    }
    destruct CAN as [[STATE REDUCE] LOOKAHEAD]. now econs.
  }
  eapply build_candidate_unique; [exact BUILD | exact REDUCE | ].
  intros a CANDIDATE. eapply UNIQUE; [exact CANDIDATE | exact REDUCE].
Qed.

Lemma complete_rhs_path (q : nat) (A : N_aug N) (omega : list Sigma) (alpha : list Sigma) (z : list (T_aug T))
  (RULE : L.In (A, omega) (production_rules (G_aug G)))
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (TAIL : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z)
  (PREFIX : LR0.reaches M q alpha M.(LR0.start_state))
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
  : exists q', LR0.reaches M q' omega q.
Proof.
  pose proof complete_good as GOOD.
  obtain (i & INDEX) with RULE by L.In_nth_error.
  assert (VALID : LR0Item.valid_prefix G (alpha ++ omega) (i, length omega)).
  { eapply LR0Item.valid_prefix_intro with (A := A) (beta := omega) (omega := []) (alpha := alpha) (z := z).
    - rewrite L.app_nil_r. exact INDEX.
    - reflexivity.
    - reflexivity.
    - exact ALPHA.
    - exact TAIL.
    - exact CONTEXT.
  }
  assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ omega)).
  { rewrite L.Forall_app. split; [exact ALPHA | ].
    obtain [_ RULES] with GOOD by G_aug_isCFG.
    obtain [_ SYMBOLS] with RULE by RULES. exact SYMBOLS.
  }
  obtain (q' & PATH & ITEM) with GOOD SYMBOLS VALID by LR0.construct_path_of_valid_prefix.
  rewrite LR0.reaches_app in PATH. destruct PATH as (q'' & PREFIX' & PATH).
  obtain EQ with PREFIX' PREFIX by LR0.reaches_deterministic. subst q''. now exists q'.
Qed.

Lemma tree_forest_progress
  : (forall tau, tree_valid G tau -> forall alpha, forall q, forall q', forall stack, forall x, forall y, L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha -> LR0.reaches M q alpha M.(LR0.start_state) -> LR0.reaches M q' [tree_root tau] q -> rtc (rm_derive G) [inl start_symbol'] (alpha ++ tree_root tau :: map inr (input_suffix y)) -> L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (input_suffix y) -> yield tau = map of_T x -> tree_root tau ≠ inl start_symbol' -> rtc (parsing_step P) (mk_run_state q stack (x ++ y)) (mk_run_state q' ((q, tau) :: stack) y)) /\ (forall taus, forest_valid G taus -> forall alpha, forall q, forall q', forall stack, forall x, forall y, L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha -> LR0.reaches M q alpha M.(LR0.start_state) -> LR0.reaches M q' (forest_roots taus) q -> rtc (rm_derive G) [inl start_symbol'] (alpha ++ forest_roots taus ++ map inr (input_suffix y)) -> L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (input_suffix y) -> yield taus = map of_T x -> ~ L.In (inl start_symbol') (forest_roots taus) -> exists stack', forest_pushes q stack taus q' stack' /\ rtc (parsing_step P) (mk_run_state q stack (x ++ y)) (mk_run_state q' stack' y)).
Proof.
  pose proof complete_good as GOOD.
  apply tree_forest_valid_ind.
  - intros t TERMINAL alpha q q' stack x y ALPHA PREFIX PATH CONTEXT TAIL YIELD FRESH.
    rewrite yield_leaf in YIELD.
    destruct x as [ | t' x]; [discriminate | ]. simpl in YIELD.
    injection YIELD as -> EMPTY. destruct x; [ | discriminate].
    econs 2; [econs 1 | ]. eapply parsing_shift. eapply complete_shift. exact PATH.
  - intros A taus RULE CHILDREN IH alpha q q' stack x y ALPHA PREFIX PATH CONTEXT TAIL YIELD FRESH.
    change (inl A ≠ @inl (N_aug N) (T_aug T) start_symbol') in FRESH.
    assert (SOURCE : A ≠ start_symbol') by now intros EQ; subst A.
    obtain (q'' & CHILD_PATH) with RULE ALPHA TAIL PREFIX CONTEXT by complete_rhs_path.
    assert (CHILD_CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ forest_roots taus ++ map inr (input_suffix y))).
    { econs 2; [exact CONTEXT | ].
      rewrite <- word_terminal_string with (G := G).
      eapply rm_derive_intro; [exact ALPHA | exact TAIL | exact RULE].
    }
    obtain [CHILD_FRESH _] with RULE by production_fresh.
    obtain (stack' & PUSH & STEPS) with ALPHA PREFIX CHILD_PATH CHILD_CONTEXT TAIL YIELD CHILD_FRESH by IH.
    econs 2; [exact STEPS | ]. eapply parsing_reduce with (omega := forest_roots taus).
    + eapply complete_reduce; [exact RULE | exact SOURCE | exact ALPHA | exact TAIL | | exact CONTEXT].
      rewrite LR0.reaches_app. now exists q.
    + eapply forest_pushes_pop; [exact PUSH | ]. unfold forest_roots. now rewrite L.length_map.
    + rewrite build_goto with (BUILD := BUILD).
      obtain EQ with PATH by LR0.reaches_fold. exact EQ.
    + eapply complete_state_nonzero. eapply LR0.reaches_target. exact PATH.
  - intros alpha q q' stack x y ALPHA PREFIX PATH CONTEXT TAIL YIELD FRESH.
    destruct x; [ | discriminate YIELD]. rewrite LR0.reaches_nil_iff in PATH. destruct PATH as [_ <-].
    exists stack. split; [econs | econs 1].
  - intros tau taus TREE IH FOREST IH' alpha q q' stack x y ALPHA PREFIX PATH CONTEXT TAIL YIELD FRESH.
    change (yield tau ++ yield taus = map of_T x) in YIELD. symmetry in YIELD.
    obtain (x' & x'' & EQ & YIELD' & YIELD'') with YIELD by L.map_eq_app. subst x.
    rewrite forest_roots_cons in PATH, CONTEXT, FRESH.
    rewrite LR0.reaches_cons_iff in PATH. destruct PATH as [VALID REST].
    set (q'' := M.(LR0.transition) q (tree_root tau)).
    assert (HEAD_PATH : LR0.reaches M q'' [tree_root tau] q).
    { econs 2; [exact VALID | ]. econs 1. eapply LR0.reaches_source. exact REST. }
    assert (ROOT : L.In (tree_root tau) (vocabulary (G_aug G))).
    { eapply tree_valid_root; [exact complete_good | exact TREE]. }
    assert (HEAD_CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ tree_root tau :: map inr (input_suffix (x'' ++ y)))).
    { obtain HEAD with GOOD FOREST ALPHA ROOT TAIL CONTEXT by forest_head_context.
      unfold input_suffix in HEAD |- *. rewrite <- YIELD'' in HEAD. repeat rewrite L.map_app in HEAD. repeat rewrite L.map_app. repeat rewrite <- L.app_assoc in HEAD. repeat rewrite <- L.app_assoc.
      exact HEAD.
    }
    assert (HEAD_TAIL : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (input_suffix (x'' ++ y))).
    { unfold input_suffix. rewrite L.map_app, <- L.app_assoc, L.Forall_app.
      split; [ | exact TAIL]. rewrite YIELD''. now eapply forest_valid_yield.
    }
    assert (HEAD_FRESH : tree_root tau ≠ inl start_symbol') by now intros EQ; apply FRESH; left.
    assert (HEAD_YIELD : yield tau = map of_T x') by now symmetry.
    assert (HEAD_STEPS : rtc (parsing_step P) (mk_run_state q stack (x' ++ (x'' ++ y))) (mk_run_state q'' ((q, tau) :: stack) (x'' ++ y))).
    { eapply IH; [exact ALPHA | exact PREFIX | exact HEAD_PATH | exact HEAD_CONTEXT | exact HEAD_TAIL | exact HEAD_YIELD | exact HEAD_FRESH]. }
    assert (ALPHA' : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ [tree_root tau])).
    { rewrite L.Forall_app. split; [exact ALPHA | ]. econs; [exact ROOT | econs]. }
    assert (PREFIX' : LR0.reaches M q'' (alpha ++ [tree_root tau]) M.(LR0.start_state)).
    { rewrite LR0.reaches_app. now exists q. }
    assert (REST_CONTEXT : rtc (rm_derive G) [inl start_symbol'] ((alpha ++ [tree_root tau]) ++ forest_roots taus ++ map inr (input_suffix y))).
    { rewrite <- L.app_assoc. exact CONTEXT. }
    assert (REST_FRESH : ~ L.In (inl start_symbol') (forest_roots taus)) by now intros IN; apply FRESH; right.
    assert (REST_YIELD : yield taus = map of_T x'') by now symmetry.
    pose proof (IH' (alpha ++ [tree_root tau]) q'' q' ((q, tau) :: stack) x'' y ALPHA' PREFIX' REST REST_CONTEXT TAIL REST_YIELD REST_FRESH) as (stack' & PUSH & STEPS).
    exists stack'. split.
    + change (forest_pushes q stack ([tau] ++ taus) q' stack').
      eapply forest_pushes_app; [ | exact PUSH].
      change (forest_pushes q stack ([] ++ [tau]) q'' ((q, tau) :: stack)). econs. econs.
    + rewrite <- L.app_assoc. eapply rtc_trans; [exact HEAD_STEPS | exact STEPS].
Qed.

Theorem build_parsing_complete (x : list T) (tau : raw_parse_tree N T)
  (TREE : parse_tree G x tau)
  : parsing_run P (run_initial P x) (inr tau).
Proof.
  pose proof complete_good as GOOD.
  destruct TREE as [VALID ROOT YIELD].
  obtain PATH with GOOD by LR0.construct_start_accept_path.
  change (LR0.reaches M M.(LR0.final_state) ([inl (of_N G.(CFG.start_symbol))] ++ [inr EOF]) M.(LR0.start_state)) in PATH.
  rewrite LR0.reaches_app in PATH. destruct PATH as (q & HEAD & EOF_PATH).
  assert (PREFIX : LR0.reaches M M.(LR0.start_state) [] M.(LR0.start_state)).
  { econs 1. eapply LR0.reaches_source. exact HEAD. }
  assert (CONTEXT : rtc (rm_derive G) [inl start_symbol'] ([] ++ tree_root tau :: map inr (input_suffix []))).
  { rewrite ROOT. econs 2; [econs 1 | ].
    change (rm_derive G ([] ++ [inl start_symbol'] ++ map inr ([] : list (T_aug T))) ([] ++ [inl (of_N G.(CFG.start_symbol)); inr EOF] ++ map inr ([] : list (T_aug T)))).
    rewrite <- word_terminal_string with (G := G).
    eapply rm_derive_intro; [econs | econs | now left].
  }
  assert (TAIL : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (input_suffix [])).
  { econs; [now left | econs]. }
  assert (STEPS : rtc (parsing_step P) (mk_run_state M.(LR0.start_state) [] (x ++ [])) (mk_run_state q [(M.(LR0.start_state), tau)] [])).
  { eapply tree_forest_progress; [exact VALID | econs | exact PREFIX | | exact CONTEXT | exact TAIL | exact YIELD | ].
    - rewrite ROOT. exact HEAD.
    - rewrite ROOT. discriminate.
  }
  rewrite L.app_nil_r in STEPS.
  unfold run_initial.
  rewrite build_start with (BUILD := BUILD).
  eapply parsing_run_prefix; [exact STEPS | ].
  eapply parsing_run_accept. eapply parsing_accept_intro. eapply complete_shift. exact EOF_PATH.
Qed.

Corollary build_run_complete (TERMINATES : termination_condition P) (x : list T) (tau : raw_parse_tree N T)
  (TREE : parse_tree G x tau)
  : run_with_termination P TERMINATES x = inr tau.
Proof.
  rewrite run_with_termination_operational. now eapply build_parsing_complete.
Qed.

Theorem build_run_parse_tree_iff (TERMINATES : termination_condition P) (x : list T) (tau : raw_parse_tree N T)
  : run_with_termination P TERMINATES x = inr tau <-> parse_tree G x tau.
Proof.
  split.
  - eapply build_run_sound. exact BUILD.
  - eapply build_run_complete.
Qed.

Theorem build_run_language_iff (TERMINATES : termination_condition P) (x : list T)
  : (exists tau, run_with_termination P TERMINATES x = inr tau) <-> x \in language G.
Proof.
  split.
  - intros (tau & RUN). eapply parse_tree_language; [exact complete_good | ].
    eapply build_run_sound; [exact BUILD | exact RUN].
  - intros LANGUAGE. obtain (tau & TREE) with LANGUAGE by language_parse_tree.
    exists tau. now eapply build_run_complete.
Qed.

Theorem build_run_failure_iff (TERMINATES : termination_condition P) (x : list T)
  : (exists error, run_with_termination P TERMINATES x = inl error) <-> ~ x \in language G.
Proof.
  rewrite <- build_run_language_iff with (TERMINATES := TERMINATES). split.
  - intros (error & FAILURE) (tau & ACCEPT). congruence.
  - intros NONE. destruct (run_with_termination P TERMINATES x) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. now exists tau.
Qed.

End COMPLETENESS.

Section PREPARED_COMPLETENESS.

Context {N : Type} {T : Type} (G : CFG.t N T).
Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Theorem build_prepared_complete (prepared : PreparedParser N T) (x : list T) (tau : raw_parse_tree N T)
  (BUILT : build_prepared G = inr prepared)
  (UNIQUE : conflict_free G (LALR1.construct G))
  (TREE : parse_tree G x tau)
  : run prepared x = inr tau.
Proof.
  obtain BUILD with BUILT by build_prepared_table.
  rewrite run_operational_spec. eapply build_parsing_complete; [exact BUILD | exact UNIQUE | exact TREE].
Qed.

Theorem build_prepared_parse_tree_iff (prepared : PreparedParser N T) (x : list T) (tau : raw_parse_tree N T)
  (BUILT : build_prepared G = inr prepared)
  (UNIQUE : conflict_free G (LALR1.construct G))
  : run prepared x = inr tau <-> parse_tree G x tau.
Proof.
  split.
  - intros RUN. eapply build_prepared_sound; [exact BUILT | exact RUN].
  - intros TREE. eapply build_prepared_complete; [exact BUILT | exact UNIQUE | exact TREE].
Qed.

Theorem build_prepared_language_iff (prepared : PreparedParser N T) (x : list T)
  (BUILT : build_prepared G = inr prepared)
  (UNIQUE : conflict_free G (LALR1.construct G))
  : (exists tau, run prepared x = inr tau) <-> x \in language G.
Proof.
  split.
  - intros (tau & RUN). eapply build_prepared_language_sound; [exact BUILT | exact RUN].
  - intros LANGUAGE. obtain (tau & TREE) with LANGUAGE by language_parse_tree.
    exists tau. eapply build_prepared_complete; [exact BUILT | exact UNIQUE | exact TREE].
Qed.

Theorem build_prepared_failure_iff (prepared : PreparedParser N T) (x : list T)
  (BUILT : build_prepared G = inr prepared)
  (UNIQUE : conflict_free G (LALR1.construct G))
  : (exists error, run prepared x = inl error) <-> ~ x \in language G.
Proof.
  pose proof (build_prepared_language_iff prepared x BUILT UNIQUE) as LANGUAGE.
  rewrite <- LANGUAGE. split.
  - intros (error & FAILURE) (tau & ACCEPT). congruence.
  - intros NONE. destruct (run prepared x) as [error | tau] eqn: RUN.
    + now exists error.
    + contradiction NONE. now exists tau.
Qed.

End PREPARED_COMPLETENESS.

Section CANONICAL_TABLES.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

#[local] Abbreviation M := (LR1.construct G).
#[local] Opaque LR1.item_discovery.

Definition build_LR1 : BuildError N T + Parser N T :=
  build_using G (fun _ => M).

Definition build_prepared_LR1 : BuildError N T + PreparedParser N T :=
  prepare_built build_LR1.

Corollary build_LR1_inr (P : Parser N T)
  (BUILD : build_LR1 = inr P)
  : isCFG G /\ isAllProductive G /\ exists rows, P = mk (LR1.state G []) rows (goto_table G M) /\ action_table G M = inr rows.
Proof.
  exact (build_with_inr G M P BUILD).
Qed.

Lemma candidate_LR1_inside (q : nat) (t : T_aug T) (a : action N T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CANDIDATE : candidate G M q t a)
  : L.In q (LR1.machine G).(LR0.states) /\ L.In t (terminal_symbols (G_aug G)).
Proof.
  destruct CANDIDATE as [TARGET | A omega REDUCE LOOK].
  - obtain [STATE SYMBOL] with GOOD PRODUCTIVE TARGET by LR1.move_inside.
    rewrite in_vocabulary_iff with (G := G_aug G) in SYMBOL. now split.
  - change (L.In (inr t) (LR1.lookahead G q (inl A, omega))) in LOOK.
    obtain (STATE & TOKEN & _) with LOOK by LR1.lookahead_inside. now split.
Qed.

Theorem build_LR1_action (P : Parser N T) (q : nat) (t : T_aug T) (a : action N T)
  (BUILD : build_LR1 = inr P)
  : action_at P q t = Some a <-> wins G t (candidates G M q t) a.
Proof.
  rewrite <- resolve_spec.
  erewrite build_with_lookup with (G := G) (M := M); [reflexivity | exact BUILD | ].
  intros GOOD PRODUCTIVE NONEMPTY. obtain (b & CANDIDATE) with NONEMPTY by candidates_nonempty.
  obtain [STATE TOKEN] with GOOD PRODUCTIVE CANDIDATE by candidate_LR1_inside.
  split; [ | exact TOKEN]. eapply table_bound_spec. exact STATE.
Qed.

Theorem build_LR1_goto (P : Parser N T) (q : nat) (A : N_aug N)
  (BUILD : build_LR1 = inr P)
  : goto_at P q A = LR1.move G q (inl A).
Proof.
  eapply build_with_goto with (G := G) (M := M); [exact BUILD | ].
  intros GOOD PRODUCTIVE TARGET.
  obtain [STATE SYMBOL] with GOOD PRODUCTIVE TARGET by LR1.move_inside.
  rewrite in_vocabulary_iff with (G := G_aug G) in SYMBOL. split; [ | exact SYMBOL]. eapply table_bound_spec. exact STATE.
Qed.

Corollary build_LR1_conflict_free
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (UNIQUE : conflict_free G M)
  : exists P, build_LR1 = inr P.
Proof.
  exact (build_with_conflict_free G M GOOD PRODUCTIVE UNIQUE).
Qed.

Corollary build_prepared_LR1_table (prepared : PreparedParser N T)
  (BUILT : build_prepared_LR1 = inr prepared)
  : build_LR1 = inr prepared.(prepared_table).
Proof.
  exact (prepare_built_table build_LR1 prepared BUILT).
Qed.

End CANONICAL_TABLES.

End PGS.
