Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.Data.BinaryTrie.
Require Import PnV.Data.Graph.
Require Import PnV.Control.Regex.
Require Import PnV.Control.Monad.
Require Import PnV.Control.CFGrammar.
Require Import PnV.Control.Worklist.
Require Import PnV.Control.DFS.

Module StateNumbering.

Section NUMBERING.

Context {A : Type} {EQ_DEC : hasEqDec A} (states : list A).

Definition elements : list A :=
  L.nodup EQ_DEC states.

Definition numbers : list nat :=
  L.seq 1 (length elements).

Definition encode : A -> nat :=
  let HACK go := go elements in
  HACK $ fun qs => fun q => maybe 0 S (list_index q qs).

Definition decode : nat -> option A :=
  let HACK go := go elements in
  HACK $ fun qs => fun n =>
  match n with
  | O => None
  | S i => L.nth_error qs i
  end.

Lemma decode_encode (q : A)
  (IN : L.In q states)
  : decode (encode q) = Some q.
Proof.
  assert (IN' : L.In q elements) by now unfold elements; rewrite L.nodup_In.
  obtain (i & INDEX) with IN' by list_index_complete.
  unfold encode, decode, B.dollar. rewrite INDEX. now eapply list_index_sound.
Qed.

Lemma encode_closed (q : A)
  (IN : L.In q states)
  : L.In (encode q) numbers.
Proof.
  assert (IN' : L.In q elements) by now unfold elements; rewrite L.nodup_In.
  obtain (i & INDEX) with IN' by list_index_complete.
  obtain BOUND with INDEX by list_index_bound.
  unfold encode, numbers, B.dollar. rewrite INDEX, L.in_seq. simpl. lia.
Qed.

Lemma decode_spec (n : nat) (q : A)
  : decode n = Some q <-> (L.In q states /\ encode q = n).
Proof.
  destruct n as [ | i]; split.
  - discriminate.
  - intros [IN EQ]. obtain DECODE with IN by decode_encode. rewrite EQ in DECODE. discriminate.
  - intros INDEX. change (L.nth_error elements i = Some q) in INDEX.
    assert (IN : L.In q states).
    { rewrite <- L.nodup_In with (decA := EQ_DEC). eapply L.nth_error_In. exact INDEX. }
    split; [exact IN | ]. unfold encode, B.dollar.
    assert (NO_DUP : L.NoDup elements) by eapply L.NoDup_nodup.
    obtain INDEX' with NO_DUP INDEX by list_index_of_nth_error. now rewrite INDEX'.
  - intros [IN EQ]. rewrite <- EQ. now eapply decode_encode.
Qed.

Lemma decode_range (n : nat)
  : L.In n numbers <-> (exists q, decode n = Some q).
Proof.
  unfold numbers. rewrite L.in_seq. destruct n as [ | i]; split.
  - lia.
  - intros (q & DECODE). discriminate.
  - intros BOUND. destruct (L.nth_error elements i) as [q | ] eqn: INDEX.
    + now exists q.
    + rewrite L.nth_error_None in INDEX. lia.
  - intros (q & INDEX). change (L.nth_error elements i = Some q) in INDEX.
    assert (RANGE : i < length elements).
    { rewrite <- L.nth_error_Some. congruence. }
    lia.
Qed.

Lemma encode_zero (q : A)
  : encode q = 0 <-> ~ L.In q states.
Proof.
  split.
  - intros EQ IN. obtain DECODE with IN by decode_encode. rewrite EQ in DECODE. discriminate.
  - intros NOT_IN. unfold encode, B.dollar. destruct (list_index q elements) as [i | ] eqn: INDEX; [ | reflexivity].
    contradiction NOT_IN. rewrite <- L.nodup_In with (decA := EQ_DEC).
    eapply L.nth_error_In. eapply list_index_sound. exact INDEX.
Qed.

Lemma encode_bound (q : A)
  : encode q = 0 \/ L.In (encode q) numbers.
Proof.
  destruct (L.in_dec EQ_DEC q states) as [IN | NOT_IN].
  - right. now eapply encode_closed.
  - left. now rewrite encode_zero.
Qed.

Lemma encode_injective (q : A) (q' : A)
  (IN : L.In q states)
  (IN' : L.In q' states)
  (EQ : encode q = encode q')
  : q = q'.
Proof.
  obtain DECODE with IN by decode_encode.
  obtain DECODE' with IN' by decode_encode.
  congruence.
Qed.

Corollary zero_fresh
  : ~ L.In 0 numbers.
Proof.
  unfold numbers. rewrite L.in_seq. lia.
Qed.

End NUMBERING.

End StateNumbering.

Module Type Automaton.

#[universes(polymorphic=yes)]
Parameter t@{u0 u1 | } : forall Q : Type@{u0}, forall Sigma : Type@{u1}, Type@{max(u0, u1, Set + 1)}.

End Automaton.

Module eNFA <: Automaton.

#[universes(template), projections(primitive)]
Record TaggedENFA {Q : Type} {Sigma : Type} : Type :=
  mk
  { state_hasEqDec : hasEqDec Q
  ; states : list Q
  ; chars : list Sigma
  ; initial : Q
  ; delta : list (Q * option Sigma * Q)
  ; tagged_finals : list (Q * nat)
  } as M.

#[global] Arguments TaggedENFA : clear implicits.
#[global] Arguments mk {Q} {Sigma}.
#[global] Existing Instance state_hasEqDec.

#[universes(polymorphic=yes)]
Definition t@{u0 u1 | } (Q : Type@{u0}) (Sigma : Type@{u1}) : Type@{max(u0, u1, Set + 1)} :=
  TaggedENFA Q Sigma.

Section METHODS.

Section REACHES.

Context {Q : Type} {Sigma : Type} (M : TaggedENFA Q Sigma).

Variant isGood : Prop :=
  | TaggedENFA_isGood_intro
    (initial_closed : L.In M.(initial) M.(states))
    (delta_closed1 : forall q, forall l, forall q', L.In (q, l, q') M.(delta) -> L.In q M.(states))
    (delta_closed2 : forall q, forall c, forall q', L.In (q, Some c, q') M.(delta) -> L.In c M.(chars))
    (delta_closed3 : forall q, forall l, forall q', L.In (q, l, q') M.(delta) -> L.In q' M.(states))
    (finals_closed : forall q, forall tag, L.In (q, tag) M.(tagged_finals) -> L.In q M.(states))
    (finals_functional : forall q, forall tag1, forall tag2, L.In (q, tag1) M.(tagged_finals) -> L.In (q, tag2) M.(tagged_finals) -> tag1 = tag2).

Definition edge (q : Q) (label : option Sigma) (q' : Q) : Prop :=
  L.In (q, label, q') M.(delta).

Inductive reaches (q : Q) : list Sigma -> Q -> Prop :=
  | reaches_nil
    : q ~~~[ [] ]~~> q
  | reaches_epsilon q1 cs q2
    (EDGE : L.In (q2, None, q1) M.(delta))
    (REST : q1 ~~~[ cs ]~~> q)
    : q2 ~~~[ cs ]~~> q
  | reaches_char c q1 cs q2
    (EDGE : L.In (q2, Some c, q1) M.(delta))
    (REST : q1 ~~~[ cs ]~~> q)
    : q2 ~~~[ c :: cs ]~~> q
  where "q0 ~~~[ cs ]~~> q" := (reaches q cs q0).

Lemma reaches_iff_run (q : Q) (cs : list Sigma) (q0 : Q)
  : reaches q cs q0 <-> LabeledTransition.weak_run edge q0 cs q.
Proof.
  split; intros PATH.
  - induction PATH.
    + econs 1.
    + econs 2; eassumption.
    + econs 3; eassumption.
  - induction PATH.
    + econs 1.
    + econs 2; eassumption.
    + econs 3; eassumption.
Qed.

Variant accepts (cs : list Sigma) (tag : nat) : Prop :=
  | accepts_intro (q : Q)
    (PATH : M.(initial) ~~~[ cs ]~~> q)
    (FINAL : L.In (q, tag) M.(tagged_finals))
    : accepts cs tag.

End REACHES.

Notation "q0 ~~~[ cs ]~~>*( M ) q" := (reaches M q cs q0).

Section Path_properties.

Context {Q : Type} {Sigma : Type}.

Lemma reaches_app (M : TaggedENFA Q Sigma) (q0 : Q) (q1 : Q) (q2 : Q) (cs1 : list Sigma) (cs2 : list Sigma)
  (PATH1 : q0 ~~~[ cs1 ]~~>*( M ) q1)
  (PATH2 : q1 ~~~[ cs2 ]~~>*( M ) q2)
  : q0 ~~~[ cs1 ++ cs2 ]~~>*( M ) q2.
Proof.
  rewrite reaches_iff_run in PATH1, PATH2 |- *.
  eapply LabeledTransition.weak_run_app; eassumption.
Qed.

Lemma reaches_mono (M : TaggedENFA Q Sigma) (M' : TaggedENFA Q Sigma) (q0 : Q) (q : Q) (cs : list Sigma)
  (EDGES : forall edge, L.In edge M.(delta) -> L.In edge M'.(delta))
  (PATH : q0 ~~~[ cs ]~~>*( M ) q)
  : q0 ~~~[ cs ]~~>*( M' ) q.
Proof.
  rewrite reaches_iff_run in PATH |- *.
  eapply LabeledTransition.weak_homomorphism_run with (f := fun q : Q => q); [ | exact PATH].
  intros q' label q'' EDGE. eapply EDGES. exact EDGE.
Qed.

Lemma reaches_invariant (M : TaggedENFA Q Sigma) (P : Q -> list Sigma -> Prop) (q0 : Q) (q : Q) (cs : list Sigma)
  (EDGES : forall q1, forall label, forall q2, forall suffix, L.In (q1, label, q2) M.(delta) -> P q2 suffix -> P q1 (maybe suffix (fun c => c :: suffix) label))
  (FINAL : P q [])
  (PATH : q0 ~~~[ cs ]~~>*( M ) q)
  : P q0 cs.
Proof.
  induction PATH.
  - exact FINAL.
  - eapply EDGES with (label := None); eauto.
  - eapply EDGES with (label := Some c); eauto.
Qed.

End Path_properties.

Lemma reaches_epsilon_last {Q : Type} {Sigma : Type} (M : TaggedENFA Q Sigma) (q0 : Q) (q1 : Q) (q2 : Q) (cs : list Sigma)
  (PATH : q0 ~~~[ cs ]~~>*( M ) q1)
  (EDGE : L.In (q1, None, q2) M.(delta))
  : q0 ~~~[ cs ]~~>*( M ) q2.
Proof.
  rewrite <- L.app_nil_r with (l := cs). eapply reaches_app with (q1 := q1); [exact PATH | ].
  eapply reaches_epsilon; [exact EDGE | econs 1].
Qed.

Lemma reaches_change_source {Q : Type} {Sigma : Type} (M : TaggedENFA Q Sigma) (M' : TaggedENFA Q Sigma) (q0 : Q) (q0' : Q) (q : Q) (cs : list Sigma)
  (DISTINCT : q0 ≠ q)
  (EDGES : forall edge, L.In edge M.(delta) -> L.In edge M'.(delta))
  (FIRST : forall label, forall q1, L.In (q0, label, q1) M.(delta) -> L.In (q0', label, q1) M'.(delta))
  (PATH : q0 ~~~[ cs ]~~>*( M ) q)
  : q0' ~~~[ cs ]~~>*( M' ) q.
Proof.
  inv PATH.
  - contradiction.
  - eapply reaches_epsilon; eauto using reaches_mono.
  - eapply reaches_char; eauto using reaches_mono.
Qed.

End METHODS.

Notation "q0 ~~~[ cs ]~~>*( M ) q" := (reaches M q cs q0).

Section State_renaming.

Context {Q : Type} {Sigma : Type} (M : TaggedENFA Q Sigma).

Let rename_Q_hasEqDec : hasEqDec Q :=
  M.(state_hasEqDec).

#[local] Existing Instance rename_Q_hasEqDec.

Definition rename_encode : Q -> nat :=
  StateNumbering.encode M.(states).

Definition rename_decode : nat -> option Q :=
  StateNumbering.decode M.(states).

Definition rename_edges : list (nat * option Sigma * nat) :=
  let HACK go := go rename_encode in
  HACK $ fun number => L.map (fun '(q, label, q') => (number q, label, number q')) M.(delta).

Definition rename_finals : list (nat * nat) :=
  let HACK go := go rename_encode in
  HACK $ fun number => L.map (fun '(q, tag) => (number q, tag)) M.(tagged_finals).

Definition rename_states : TaggedENFA nat Sigma :=
  let HACK go := go (StateNumbering.elements M.(states)) in
  HACK $ fun qs =>
  let number := fun q => maybe 0 S (list_index q qs) in
  mk nat_hasEqDec (L.seq 1 (length qs)) M.(chars) (number M.(initial)) (L.map (fun '(q, label, q') => (number q, label, number q')) M.(delta)) (L.map (fun '(q, tag) => (number q, tag)) M.(tagged_finals)).

Lemma rename_edges_spec (n : nat) (label : option Sigma) (n' : nat)
  : L.In (n, label, n') rename_edges <-> (exists q, exists q', rename_encode q = n /\ rename_encode q' = n' /\ L.In (q, label, q') M.(delta)).
Proof.
  unfold rename_edges, B.dollar. rewrite L.in_map_iff. split.
  - intros ([[q label'] q'] & EQ & IN). inv EQ. now exists q, q'.
  - intros (q & q' & <- & <- & IN). now exists (q, label, q').
Qed.

Lemma rename_finals_spec (n : nat) (tag : nat)
  : L.In (n, tag) rename_finals <-> (exists q, rename_encode q = n /\ L.In (q, tag) M.(tagged_finals)).
Proof.
  unfold rename_finals, B.dollar. rewrite L.in_map_iff. split.
  - intros ([q tag'] & EQ & IN). inv EQ. now exists q.
  - intros (q & <- & IN). now exists (q, tag).
Qed.

Theorem rename_states_isGood
  (GOOD : isGood M)
  : isGood rename_states.
Proof.
  destruct GOOD as [START SOURCE CHAR TARGET FINALS FUNCTIONAL]. econs.
  - now eapply StateNumbering.encode_closed.
  - intros n label n' IN. obtain (q & q' & <- & EQ & IN') with IN by rename_edges_spec.
    eapply StateNumbering.encode_closed. eauto.
  - intros n c n' IN. obtain (q & q' & EQ & EQ' & IN') with IN by rename_edges_spec. eauto.
  - intros n label n' IN. obtain (q & q' & EQ & <- & IN') with IN by rename_edges_spec.
    eapply StateNumbering.encode_closed. eauto.
  - intros n tag IN. obtain (q & <- & IN') with IN by rename_finals_spec.
    eapply StateNumbering.encode_closed. eauto.
  - intros n tag1 tag2 IN1 IN2.
    obtain (q1 & EQ1 & IN1') with IN1 by rename_finals_spec.
    obtain (q2 & EQ2 & IN2') with IN2 by rename_finals_spec.
    assert (EQ : q1 = q2).
    { eapply StateNumbering.encode_injective; eauto.
      unfold rename_encode in *. congruence.
    }
    subst q2. eauto.
Qed.

Corollary rename_edges_homomorphism
  : LabeledTransition.isHomomorphism (edge M) (edge rename_states) rename_encode.
Proof.
  intros q label q' EDGE. setoid_rewrite rename_edges_spec. now exists q, q'.
Qed.

Lemma rename_reaches_forward (q : Q) (cs : list Sigma) (q0 : Q)
  (PATH : q0 ~~~[ cs ]~~>*( M ) q)
  : rename_encode q0 ~~~[ cs ]~~>*( rename_states ) rename_encode q.
Proof.
  rewrite reaches_iff_run in PATH. rewrite reaches_iff_run.
  eapply LabeledTransition.weak_homomorphism_run; [exact rename_edges_homomorphism | exact PATH].
Qed.

Theorem rename_states_reaches (q : Q) (cs : list Sigma) (q0 : Q)
  (GOOD : isGood M)
  (IN : L.In q M.(states))
  (IN0 : L.In q0 M.(states))
  : rename_encode q0 ~~~[ cs ]~~>*( rename_states ) rename_encode q <-> q0 ~~~[ cs ]~~>*( M ) q.
Proof.
  destruct GOOD as [START SOURCE CHAR TARGET FINALS FUNCTIONAL].
  set (decode := fun n : nat => maybe M.(initial) id (rename_decode n)).
  assert (INVERSE : forall q' : Q, L.In q' M.(states) -> decode (rename_encode q') = q').
  { intros q' IN'. unfold decode, rename_decode, rename_encode.
    rewrite StateNumbering.decode_encode by exact IN'. reflexivity.
  }
  assert (HOM : LabeledTransition.isHomomorphism (edge rename_states) (edge M) decode).
  { intros n label n' EDGE.
    obtain (q' & q'' & <- & <- & EDGE') with EDGE by rename_edges_spec.
    assert (IN' : L.In q' M.(states)).
    { eapply SOURCE. exact EDGE'. }
    assert (IN'' : L.In q'' M.(states)).
    { eapply TARGET. exact EDGE'. }
    rewrite !INVERSE by assumption. exact EDGE'.
  }
  rewrite !reaches_iff_run. symmetry.
  eapply LabeledTransition.weak_isomorphism_run with (from := decode).
  - exact rename_edges_homomorphism.
  - exact HOM.
  - now eapply INVERSE.
  - now eapply INVERSE.
Qed.

Theorem rename_states_accepts (cs : list Sigma) (tag : nat)
  (GOOD : isGood M)
  : accepts rename_states cs tag <-> accepts M cs tag.
Proof.
  pose proof GOOD as [START _ _ _ FINALS _]. split.
  - intros [n PATH FINAL]. obtain (q & <- & FINAL') with FINAL by rename_finals_spec.
    exists q; [ | exact FINAL'].
    rewrite <- rename_states_reaches; eauto.
  - intros [q PATH FINAL]. exists (rename_encode q).
    + now eapply rename_reaches_forward.
    + rewrite rename_finals_spec. now exists q.
Qed.

End State_renaming.

Section Thompson's_construction.

Context {Sigma : Type}.

#[projections(primitive)]
Record fragment : Type :=
  mkFragment
  { entry : nat
  ; exit : nat
  ; next : nat
  ; edges : list (nat * option Sigma * nat)
  } as f.

Fixpoint char_class (e : regex Sigma) {struct e} : option (list Sigma) :=
  match e with
  | Re.Null => Some []
  | Re.Char c => Some [c]
  | Re.Union e1 e2 =>
    liftM2 (@L.app Sigma) (char_class e1) (char_class e2)
  | _ => None
  end.

Lemma char_class_spec (e : regex Sigma) (cs : list Sigma) (s : list Sigma)
  (CLASS : char_class e = Some cs)
  : Re.in_regex eq s e <-> (exists c, L.In c cs /\ s = [c]).
Proof.
  revert cs s CLASS. induction e as [ | | c | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e1 IH1]; simpl; intros cs s CLASS; try discriminate.
  - inv CLASS. split.
    + intros LANG. inv LANG.
    + intros (c & [] & _).
  - inv CLASS. split.
    + intros LANG. inv LANG. exists c. split; [now left | now rewrite c_corres].
    + intros (c' & [<- | []] & ->). now econs.
  - destruct (char_class e1) as [cs1 | ] eqn: CLASS1; [ | discriminate].
    destruct (char_class e2) as [cs2 | ] eqn: CLASS2; [ | discriminate].
    inv CLASS. split.
    + intros LANG. inv LANG.
      * obtain (c & IN & ->) with H_inl by IH1.
        exists c. rewrite L.in_app_iff. split; [now left | reflexivity].
      * obtain (c & IN & ->) with H_inr by IH2.
        exists c. rewrite L.in_app_iff. split; [now right | reflexivity].
    + intros (c & IN & ->). rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
      * eapply Re.in_Union_l. eapply IH1; [reflexivity | now exists c].
      * eapply Re.in_Union_r. eapply IH2; [reflexivity | now exists c].
Qed.

#[local] Arguments char_class e : simpl never.

Definition class_fragment (cs : list Sigma) (fresh : nat) : fragment :=
  mkFragment fresh (S fresh) (S (S fresh)) (L.map (fun c => (fresh, Some c, S fresh)) cs).

Fixpoint thompson_fragment (e : regex Sigma) (fresh : nat) {struct e} : fragment :=
  match e with
  | Re.Null => class_fragment [] fresh
  | Re.Empty => mkFragment fresh (S fresh) (S (S fresh)) [(fresh, None, S fresh)]
  | Re.Char c => class_fragment [c] fresh
  | Re.Union e1 e2 =>
    match char_class e with
    | Some cs => class_fragment cs fresh
    | None =>
      let f1 := thompson_fragment e1 fresh in
      let f2 := thompson_fragment e2 f1.(next) in
      let qi := f2.(next) in
      let qf := S qi in
      mkFragment qi qf (S qf) ((qi, None, f1.(entry)) :: (qi, None, f2.(entry)) :: (f1.(exit), None, qf) :: (f2.(exit), None, qf) :: f1.(edges) ++ f2.(edges))
    end
  | Re.Append e1 e2 =>
    let f1 := thompson_fragment e1 fresh in
    let f2 := thompson_fragment e2 f1.(next) in
    mkFragment f1.(entry) f2.(exit) f2.(next) ((f1.(exit), None, f2.(entry)) :: f1.(edges) ++ f2.(edges))
  | Re.Star e1 =>
    let f1 := thompson_fragment e1 fresh in
    let qi := f1.(next) in
    let qf := S qi in
    mkFragment qi qf (S qf) ((qi, None, qf) :: (qi, None, f1.(entry)) :: (f1.(exit), None, f1.(entry)) :: (f1.(exit), None, qf) :: f1.(edges))
  end.

Fixpoint thompson_tagged_go (rules : list (regex Sigma * nat)) (fresh : nat) {struct rules} : nat * list (nat * option Sigma * nat) * list (nat * nat) :=
  match rules with
  | [] => (fresh, [], [])
  | (e, tag) :: rules' =>
    let f := thompson_fragment e fresh in
    let '(fresh', edges', finals') := thompson_tagged_go rules' f.(next) in
    (fresh', (0, None, f.(entry)) :: f.(edges) ++ edges', (f.(exit), tag) :: finals')
  end.

Definition thompson_tagged (rules : list (regex Sigma * nat)) : TaggedENFA nat Sigma :=
  let '(fresh, edges, finals) := thompson_tagged_go rules 1 in
  mk nat_hasEqDec (L.seq 0 fresh) (L.mapMaybe (fun edge => snd (fst edge)) edges) 0 edges finals.

Lemma thompson_fragment_bounds (e : regex Sigma) (fresh : nat) (f := thompson_fragment e fresh)
  : fresh <= f.(entry) < f.(next) /\ fresh <= f.(exit) < f.(next) /\ f.(entry) ≠ f.(exit) /\ (forall q, forall label, forall q', L.In (q, label, q') f.(edges) -> fresh <= q < f.(next) /\ fresh <= q' < f.(next)).
Proof.
  revert fresh f. induction e as [ | | c | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e1 IH1]; simpl; i.
  - splits; lia.
  - splits; try lia. intros q label q' [EQ | []]. inv EQ. lia.
  - splits; try lia. intros q label q' [EQ | []]. inv EQ. lia.
  - destruct (char_class (Re.Union e1 e2)) as [cs | ] eqn: CLASS.
    + simpl. splits; try lia. intros q label q' IN.
      rewrite L.in_map_iff in IN. destruct IN as (c & EQ & IN). inv EQ. lia.
    + simpl. pose proof (IH1 fresh) as (ENTRY1 & EXIT1 & NE1 & EDGES1).
      pose proof (IH2 (next (thompson_fragment e1 fresh))) as (ENTRY2 & EXIT2 & NE2 & EDGES2).
      splits; try lia. intros q label q' [EQ | [EQ | [EQ | [EQ | IN]]]]; try (inv EQ; lia).
      rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
      * obtain BOUND with IN by EDGES1. lia.
      * obtain BOUND with IN by EDGES2. lia.
  - pose proof (IH1 fresh) as (ENTRY1 & EXIT1 & NE1 & EDGES1).
    pose proof (IH2 (next (thompson_fragment e1 fresh))) as (ENTRY2 & EXIT2 & NE2 & EDGES2).
    splits; try lia. intros q label q' [EQ | IN]; try (inv EQ; lia).
    rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
    + obtain BOUND with IN by EDGES1. lia.
    + obtain BOUND with IN by EDGES2. lia.
  - pose proof (IH1 fresh) as (ENTRY1 & EXIT1 & NE1 & EDGES1).
    splits; try lia. intros q label q' [EQ | [EQ | [EQ | [EQ | IN]]]]; try (inv EQ; lia).
    obtain BOUND with IN by EDGES1. lia.
Qed.

Theorem thompson_tagged_isGood (rules : list (regex Sigma * nat))
  : isGood (thompson_tagged rules).
Proof.
  assert (TAGGED : forall rs : list (regex Sigma * nat), forall fresh,
    let '(limit, es, fs) := thompson_tagged_go rs fresh in
    fresh <= limit /\ (forall q, forall l, forall q', L.In (q, l, q') es -> (q = 0 \/ fresh <= q) /\ q < limit /\ fresh <= q' < limit) /\ (forall q, forall tag, L.In (q, tag) fs -> fresh <= q < limit) /\ (forall q, forall tag1, forall tag2, L.In (q, tag1) fs -> L.In (q, tag2) fs -> tag1 = tag2)
  ).
  { induction rs as [ | [e tag] rs IH]; simpl; i.
    - splits; [lia | intros q l q' [] | intros q tag [] | intros q tag1 tag2 []].
    - pose proof (thompson_fragment_bounds e fresh) as (ENTRY & EXIT & _ & EDGES).
      pose proof (IH (next (thompson_fragment e fresh))) as IH'.
      destruct (thompson_tagged_go rs (next (thompson_fragment e fresh))) as [[limit es] fs] eqn: H_GO; simpl in *.
      destruct IH' as (LIMIT & EDGES' & FINALS & FUNCTIONAL). splits; try lia.
      + intros q l q' [EQ | IN].
        * inv EQ. splits; eauto; lia.
        * rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
          { obtain BOUND with IN by EDGES. splits; eauto; lia. }
          { obtain BOUND with IN by EDGES'. lia. }
      + intros q tag' [EQ | IN].
        * inv EQ. lia.
        * obtain BOUND with IN by FINALS. lia.
      + intros q tag1 tag2 [EQ1 | IN1] [EQ2 | IN2].
        * congruence.
        * inv EQ1. obtain BOUND with IN2 by FINALS. lia.
        * inv EQ2. obtain BOUND with IN1 by FINALS. lia.
        * eauto.
  }
  pose proof (TAGGED rules 1) as BOUNDS. unfold thompson_tagged.
  destruct (thompson_tagged_go rules 1) as [[limit es] fs] eqn: H_GO.
  destruct BOUNDS as (LIMIT & EDGES & FINALS & FUNCTIONAL). econs; simpl.
  - rewrite L.in_seq. lia.
  - intros q l q' IN. obtain BOUND with IN by EDGES. rewrite L.in_seq. lia.
  - intros q c q' IN. rewrite L.in_mapMaybe_iff. now exists (q, Some c, q').
  - intros q l q' IN. obtain BOUND with IN by EDGES. rewrite L.in_seq. lia.
  - intros q tag IN. obtain BOUND with IN by FINALS. rewrite L.in_seq. lia.
  - eauto.
Qed.

Definition thompson (e : regex Sigma) (tag : nat) : TaggedENFA nat Sigma :=
  thompson_tagged [(e, tag)].

Corollary thompson_isGood (e : regex Sigma) (tag : nat)
  : isGood (thompson e tag).
Proof.
  eapply thompson_tagged_isGood.
Qed.

Definition thompson_rules (rules : list (regex Sigma)) : TaggedENFA nat Sigma :=
  thompson_tagged (L.mapi_from (fun tag => fun e => (e, tag)) 1 rules).

Corollary thompson_rules_isGood (rules : list (regex Sigma))
  : isGood (thompson_rules rules).
Proof.
  eapply thompson_tagged_isGood.
Qed.

Variant thompson_language (e : regex Sigma) (K : list Sigma -> Prop) (cs : list Sigma) : Prop :=
  | thompson_language_intro (prefix : list Sigma) (suffix : list Sigma)
    (SPLIT : cs = prefix ++ suffix)
    (PREFIX : Re.in_regex eq prefix e)
    (SUFFIX : K suffix)
    : thompson_language e K cs.

Definition thompson_annotation (es : list (nat * option Sigma * nat)) (P : nat -> list Sigma -> Prop) : Prop :=
  forall q, forall label, forall q', forall cs, L.In (q, label, q') es -> P q' cs -> P q (maybe cs (fun c => c :: cs) label).

Lemma thompson_language_append (e1 : regex Sigma) (e2 : regex Sigma) (K : list Sigma -> Prop) (cs : list Sigma)
  : thompson_language e1 (thompson_language e2 K) cs <-> thompson_language (Re.Append e1 e2) K cs.
Proof.
  split.
  - intros [xs ys -> HX [zs ws -> HZ HW]].
    eapply thompson_language_intro with (prefix := xs ++ zs) (suffix := ws); [eapply L.app_assoc | | exact HW]. econs; eauto.
  - intros [xs ys -> HX HY]. inv HX.
    eapply thompson_language_intro with (prefix := s1) (suffix := s2 ++ ys); [now rewrite L.app_assoc | eauto | ].
    econs; eauto.
Qed.

Lemma class_fragment_annotation (e : regex Sigma) (chars : list Sigma) (fresh : nat) (K : list Sigma -> Prop)
  (CLASS : char_class e = Some chars)
  : let f := class_fragment chars fresh in exists P, (forall cs, P f.(entry) cs <-> thompson_language e K cs) /\ (forall cs, P f.(exit) cs <-> K cs) /\ thompson_annotation f.(edges) P.
Proof.
  exists (fun q => if Nat.eq_dec q fresh then thompson_language e K else K).
  cbn -[Nat.eq_dec]. destruct (Nat.eq_dec fresh fresh); [ | contradiction].
  destruct (Nat.eq_dec (S fresh) fresh); [lia | ].
  splits; [tauto | tauto | ].
  intros q label q' cs IN HK. rewrite L.in_map_iff in IN. destruct IN as (c & EQ & IN).
  injection EQ as <- <- <-. cbn -[Nat.eq_dec] in *.
  destruct (Nat.eq_dec fresh fresh); [ | contradiction].
  destruct (Nat.eq_dec (S fresh) fresh); [lia | ].
  eapply thompson_language_intro with (prefix := [c]) (suffix := cs); [reflexivity | | exact HK].
  rewrite char_class_spec with (cs := chars) by exact CLASS. now exists c.
Qed.

Lemma thompson_fragment_annotation (e : regex Sigma) (fresh : nat) (K : list Sigma -> Prop)
  : let f := thompson_fragment e fresh in exists P, (forall cs, P f.(entry) cs <-> thompson_language e K cs) /\ (forall cs, P f.(exit) cs <-> K cs) /\ thompson_annotation f.(edges) P.
Proof.
  revert fresh K. induction e as [ | | c | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e1 IH1]; intros fresh K.
  - eapply class_fragment_annotation. reflexivity.
  - exists (fun q => K). simpl. splits.
    + intros cs. split.
      * intros HK. eapply thompson_language_intro with (prefix := []) (suffix := cs); [reflexivity | econs | exact HK].
      * intros [xs ys -> HX HY]. now inv HX.
    + tauto.
    + intros q label q' cs [EQ | []] HK. now inv EQ.
  - eapply class_fragment_annotation. reflexivity.
  - simpl. destruct (char_class (Re.Union e1 e2)) as [chars | ] eqn: CLASS; [now eapply class_fragment_annotation | ].
    pose proof (thompson_fragment_bounds e1 fresh) as (E1 & F1 & NE1 & D1).
    pose proof (thompson_fragment_bounds e2 (next (thompson_fragment e1 fresh))) as (E2 & F2 & NE2 & D2).
    pose proof (IH1 fresh K) as (P1 & ENTRY1 & EXIT1 & EDGE1).
    pose proof (IH2 (next (thompson_fragment e1 fresh)) K) as (P2 & ENTRY2 & EXIT2 & EDGE2).
    set (f1 := thompson_fragment e1 fresh) in *.
    set (f2 := thompson_fragment e2 (next f1)) in *.
    set (P := fun q =>
      if lt_dec q f1.(next) then
        P1 q
      else if lt_dec q f2.(next) then
        P2 q
      else if Nat.eq_dec q f2.(next) then
        thompson_language (Re.Union e1 e2) K
      else
        K
    ).
    assert (LOW1 : forall q, q < f1.(next) -> forall cs, P q cs <-> P1 q cs).
    { intros q LT cs. unfold P. destruct (lt_dec q (next f1)); tauto. }
    assert (LOW2 : forall q, f1.(next) <= q < f2.(next) -> forall cs, P q cs <-> P2 q cs).
    { intros q LT cs. unfold P.
      destruct (lt_dec q (next f1)); [lia | ].
      destruct (lt_dec q (next f2)); [tauto | lia].
    }
    assert (TOP : forall cs, P f2.(next) cs <-> thompson_language (Re.Union e1 e2) K cs).
    { intros cs. unfold P.
      destruct (lt_dec (next f2) (next f1)); [lia | ].
      destruct (lt_dec (next f2) (next f2)); [lia | ].
      destruct (Nat.eq_dec (next f2) (next f2)); tauto.
    }
    assert (LAST : forall cs, P (S f2.(next)) cs <-> K cs).
    { intros cs. unfold P.
      destruct (lt_dec (S (next f2)) (next f1)); [lia | ].
      destruct (lt_dec (S (next f2)) (next f2)); [lia | ].
      destruct (Nat.eq_dec (S (next f2)) (next f2)); [lia | tauto].
    }
    exists P. splits; [exact TOP | exact LAST | ].
    intros q label q' cs IN HK. simpl in IN. fold f1 f2 in IN.
    destruct IN as [EQ | [EQ | [EQ | [EQ | IN]]]]; try (inv EQ; simpl).
    + eapply TOP. rewrite LOW1, ENTRY1 in HK by lia.
      destruct HK as [xs ys -> HX HY]. eapply thompson_language_intro with (prefix := xs) (suffix := ys); [reflexivity | now econs | exact HY].
    + eapply TOP. rewrite LOW2, ENTRY2 in HK by lia.
      destruct HK as [xs ys -> HX HY]. eapply thompson_language_intro with (prefix := xs) (suffix := ys); [reflexivity | now eapply Re.in_Union_r | exact HY].
    + eapply LOW1; [lia | ]. eapply EXIT1. now rewrite LAST in HK.
    + eapply LOW2; [lia | ]. eapply EXIT2. now rewrite LAST in HK.
    + rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
      * obtain BOUND with IN by D1. eapply LOW1; [lia | ].
        eapply EDGE1; [exact IN | ]. eapply LOW1; [lia | exact HK].
      * obtain BOUND with IN by D2. eapply LOW2; [lia | ].
        eapply EDGE2; [exact IN | ]. eapply LOW2; [lia | exact HK].
  - pose proof (thompson_fragment_bounds e1 fresh) as (E1 & F1 & NE1 & D1).
    pose proof (thompson_fragment_bounds e2 (next (thompson_fragment e1 fresh))) as (E2 & F2 & NE2 & D2).
    pose proof (IH2 (next (thompson_fragment e1 fresh)) K) as (P2 & ENTRY2 & EXIT2 & EDGE2).
    pose proof (IH1 fresh (thompson_language e2 K)) as (P1 & ENTRY1 & EXIT1 & EDGE1).
    set (f1 := thompson_fragment e1 fresh) in *.
    set (f2 := thompson_fragment e2 (next f1)) in *.
    set (P := fun q => if lt_dec q f1.(next) then P1 q else P2 q).
    assert (LOW1 : forall q, q < f1.(next) -> forall cs, P q cs <-> P1 q cs).
    { intros q LT cs. unfold P. destruct (lt_dec q (next f1)); tauto. }
    assert (LOW2 : forall q, f1.(next) <= q -> forall cs, P q cs <-> P2 q cs).
    { intros q LT cs. unfold P. destruct (lt_dec q (next f1)); [lia | tauto]. }
    exists P. splits.
    + intros cs. change (P f1.(entry) cs <-> thompson_language (Re.Append e1 e2) K cs).
      rewrite LOW1, ENTRY1 by lia. now rewrite <- thompson_language_append.
    + intros cs. change (P f2.(exit) cs <-> K cs). rewrite LOW2 by lia. eapply EXIT2.
    + intros q label q' cs IN HK.
      change (L.In (q, label, q') ((f1.(exit), None, f2.(entry)) :: f1.(edges) ++ f2.(edges))) in IN.
      destruct IN as [EQ | IN].
      * inv EQ. simpl. eapply LOW1; [lia | ].
        rewrite EXIT1, <- ENTRY2. eapply LOW2; [lia | exact HK].
      * rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
        { obtain BOUND with IN by D1. eapply LOW1; [lia | ].
          eapply EDGE1; [exact IN | ]. eapply LOW1; [lia | exact HK].
        }
        { obtain BOUND with IN by D2. eapply LOW2; [lia | ].
          eapply EDGE2; [exact IN | ]. eapply LOW2; [lia | exact HK].
        }
  - pose proof (thompson_fragment_bounds e1 fresh) as (E1 & F1 & NE1 & D1).
    pose proof (IH1 fresh (thompson_language (Re.Star e1) K)) as (P1 & ENTRY1 & EXIT1 & EDGE1).
    set (f1 := thompson_fragment e1 fresh) in *.
    set (P := fun q =>
      if lt_dec q f1.(next) then
        P1 q
      else if Nat.eq_dec q f1.(next) then
        thompson_language (Re.Star e1) K
      else
        K
    ).
    assert (LOW : forall q, q < f1.(next) -> forall cs, P q cs <-> P1 q cs).
    { intros q LT cs. unfold P. destruct (lt_dec q (next f1)); tauto. }
    assert (TOP : forall cs, P f1.(next) cs <-> thompson_language (Re.Star e1) K cs).
    { intros cs. unfold P.
      destruct (lt_dec (next f1) (next f1)); [lia | ].
      destruct (Nat.eq_dec (next f1) (next f1)); tauto.
    }
    assert (LAST : forall cs, P (S f1.(next)) cs <-> K cs).
    { intros cs. unfold P.
      destruct (lt_dec (S (next f1)) (next f1)); [lia | ].
      destruct (Nat.eq_dec (S (next f1)) (next f1)); [lia | tauto].
    }
    assert (NIL : forall cs, K cs -> thompson_language (Re.Star e1) K cs).
    { intros cs HK. eapply thompson_language_intro with (prefix := []) (suffix := cs); [reflexivity | econs | exact HK]. }
    assert (APP : forall cs, thompson_language e1 (thompson_language (Re.Star e1) K) cs -> thompson_language (Re.Star e1) K cs).
    { intros cs [xs ys -> HX [zs ws -> HZ HW]].
      eapply thompson_language_intro with (prefix := xs ++ zs) (suffix := ws); [eapply L.app_assoc | | exact HW]. econs; eauto.
    }
    exists P. splits; [exact TOP | exact LAST | ].
    intros q label q' cs IN HK. simpl in IN. fold f1 in IN.
    destruct IN as [EQ | [EQ | [EQ | [EQ | IN]]]]; try (inv EQ; simpl).
    + eapply TOP, NIL. now rewrite LAST in HK.
    + eapply TOP, APP, ENTRY1. eapply LOW; [lia | exact HK].
    + eapply LOW; [lia | ]. eapply EXIT1, APP, ENTRY1. eapply LOW; [lia | exact HK].
    + eapply LOW; [lia | ]. eapply EXIT1, NIL. now rewrite LAST in HK.
    + obtain BOUND with IN by D1. eapply LOW; [lia | ].
      eapply EDGE1; [exact IN | ]. eapply LOW; [lia | exact HK].
Qed.

Lemma class_fragment_complete (e : regex Sigma) (chars : list Sigma) (fresh : nat) (cs : list Sigma) (M : TaggedENFA nat Sigma)
  (CLASS : char_class e = Some chars)
  (LANG : Re.in_regex eq cs e)
  (EDGES : forall edge, L.In edge (class_fragment chars fresh).(edges) -> L.In edge M.(delta))
  : (class_fragment chars fresh).(entry) ~~~[ cs ]~~>*( M ) (class_fragment chars fresh).(exit).
Proof.
  rewrite char_class_spec with (cs := chars) in LANG by exact CLASS. destruct LANG as (c & IN & ->).
  eapply reaches_char; [ | econs 1]. eapply EDGES. simpl. rewrite L.in_map_iff. now exists c.
Qed.

Lemma thompson_fragment_complete (e : regex Sigma) (cs : list Sigma)
  (LANG : Re.in_regex eq cs e)
  : forall fresh, forall M : TaggedENFA nat Sigma, (forall edge, L.In edge (thompson_fragment e fresh).(edges) -> L.In edge M.(delta)) -> (thompson_fragment e fresh).(entry) ~~~[ cs ]~~>*( M ) (thompson_fragment e fresh).(exit).
Proof.
  induction LANG as [ | c c' EQ | cs e1 e2 LANG IH | cs e1 e2 LANG IH | cs1 cs2 e1 e2 LANG1 IH1 LANG2 IH2 | e1 | e1 cs1 cs2 LANG1 IH1 LANG2 IH2]; simpl in *; intros fresh M EDGES.
  - eapply reaches_epsilon.
    + eapply EDGES. now left.
    + econs 1.
  - change (c = c') in EQ. subst c'. eapply reaches_char.
    + eapply EDGES. now left.
    + econs 1.
  - destruct (char_class (Re.Union e1 e2)) as [chars | ] eqn: CLASS.
    + eapply class_fragment_complete; [exact CLASS | now eapply Re.in_Union_l | exact EDGES].
    + eapply reaches_epsilon with (q1 := (thompson_fragment e1 fresh).(entry)).
      * eapply EDGES. now left.
      * eapply reaches_epsilon_last with (q1 := (thompson_fragment e1 fresh).(exit)).
        { eapply IH. intros edge IN. eapply EDGES. do 4 right. rewrite L.in_app_iff. now left. }
        { eapply EDGES. do 2 right. now left. }
  - destruct (char_class (Re.Union e1 e2)) as [chars | ] eqn: CLASS.
    + eapply class_fragment_complete; [exact CLASS | now eapply Re.in_Union_r | exact EDGES].
    + eapply reaches_epsilon with (q1 := (thompson_fragment e2 (thompson_fragment e1 fresh).(next)).(entry)).
      * eapply EDGES. right. now left.
      * eapply reaches_epsilon_last with (q1 := (thompson_fragment e2 (thompson_fragment e1 fresh).(next)).(exit)).
        { eapply IH. intros edge IN. eapply EDGES. do 4 right. rewrite L.in_app_iff. now right. }
        { eapply EDGES. do 3 right. now left. }
  - eapply reaches_app with (q1 := (thompson_fragment e1 fresh).(exit)).
    + eapply IH1. intros edge IN. eapply EDGES. right. rewrite L.in_app_iff. now left.
    + eapply reaches_epsilon with (q1 := (thompson_fragment e2 (thompson_fragment e1 fresh).(next)).(entry)).
      * eapply EDGES. now left.
      * eapply IH2. intros edge IN. eapply EDGES. right. rewrite L.in_app_iff. now right.
  - eapply reaches_epsilon.
    + eapply EDGES. now left.
    + econs 1.
  - eapply reaches_app with (q1 := (thompson_fragment e1 fresh).(exit)).
    + eapply reaches_epsilon with (q1 := (thompson_fragment e1 fresh).(entry)).
      * eapply EDGES. right. now left.
      * eapply IH1. intros edge IN. eapply EDGES. now do 4 right.
    + set (f := thompson_fragment e1 fresh) in *.
      set (N := mk nat_hasEqDec [] [] 0 ((f.(next), None, S f.(next)) :: (f.(next), None, f.(entry)) :: (f.(exit), None, f.(entry)) :: (f.(exit), None, S f.(next)) :: f.(edges)) []).
      pose proof (IH2 fresh N (fun edge => fun IN => IN)) as REST.
      pose proof (thompson_fragment_bounds e1 fresh) as (ENTRY & EXIT & DISTINCT & BOUNDS).
      fold f in ENTRY, EXIT, BOUNDS.
      eapply reaches_change_source with (M := N) (q0 := f.(next)).
      * lia.
      * exact EDGES.
      * intros label q1 IN. unfold N in IN. simpl in IN.
        destruct IN as [EQ | [EQ | [EQ | [EQ | IN]]]].
        { inv EQ. eapply EDGES. do 3 right. now left. }
        { inv EQ. eapply EDGES. do 2 right. now left. }
        { inv EQ. lia. }
        { inv EQ. lia. }
        { obtain BOUND with IN by BOUNDS. lia. }
      * exact REST.
Qed.

Lemma thompson_tagged_bounds (rules : list (regex Sigma * nat)) (fresh : nat)
  : let '(limit, es, fs) := thompson_tagged_go rules fresh in
    fresh <= limit /\ (forall q, forall label, forall q', L.In (q, label, q') es -> (q = 0 \/ fresh <= q) /\ q < limit /\ fresh <= q' < limit) /\ (forall q, forall tag, L.In (q, tag) fs -> fresh <= q < limit).
Proof.
  revert fresh. induction rules as [ | [e tag] rules IH]; simpl; i.
  - splits; [lia | intros q label q' [] | intros q tag []].
  - pose proof (thompson_fragment_bounds e fresh) as (ENTRY & EXIT & DISTINCT & BOUNDS).
    pose proof (IH (thompson_fragment e fresh).(next)) as IH'.
    destruct (thompson_tagged_go rules (thompson_fragment e fresh).(next)) as [[limit es] fs]; simpl in *.
    destruct IH' as (LIMIT & EDGES & FINALS). splits; try lia.
    + intros q label q' [EQ | IN].
      * inv EQ. splits; eauto; lia.
      * rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
        { obtain BOUND with IN by BOUNDS. splits; eauto; lia. }
        { obtain BOUND with IN by EDGES. lia. }
    + intros q t [EQ | IN].
      * inv EQ. lia.
      * obtain BOUND with IN by FINALS. lia.
Qed.

Lemma thompson_tagged_annotation (rules : list (regex Sigma * nat)) (fresh : nat) (tag : nat)
  (FRESH : 0 < fresh)
  : let '(_, es, fs) := thompson_tagged_go rules fresh in
    exists P, (forall cs, P 0 cs <-> (exists e, L.In (e, tag) rules /\ Re.in_regex eq cs e)) /\ (forall q, L.In (q, tag) fs -> P q []) /\ thompson_annotation es P.
Proof.
  revert fresh FRESH. induction rules as [ | [e t] rules IH]; simpl; intros fresh FRESH.
  - exists (fun _ => fun _ => False). splits.
    + intros cs. split; [intros [] | intros (e & [] & _)].
    + intros q [].
    + intros q label q' cs [].
  - pose proof (thompson_fragment_bounds e fresh) as (ENTRY & EXIT & DISTINCT & BOUNDS).
    pose proof (thompson_tagged_bounds rules (thompson_fragment e fresh).(next)) as TAIL.
    assert (NEXT : 0 < (thompson_fragment e fresh).(next)) by lia.
    obtain IH' with NEXT by IH.
    pose proof (thompson_fragment_annotation e fresh (fun cs => cs = [] /\ t = tag)) as (PF & ENTRY_F & EXIT_F & EDGE_F).
    destruct (thompson_tagged_go rules (thompson_fragment e fresh).(next)) as [[limit es] fs] eqn: GO; simpl in *.
    destruct IH' as (PT & START_T & FINAL_T & EDGE_T).
    destruct TAIL as (LIMIT & EDGES & FINALS).
    set (f := thompson_fragment e fresh) in *.
    set (P := fun q =>
      if Nat.eq_dec q 0 then
        (fun cs => exists e', L.In (e', tag) ((e, t) :: rules) /\ Re.in_regex eq cs e')
      else if lt_dec q f.(next) then
        PF q
      else
        PT q
    ).
    assert (START : forall cs, P 0 cs <-> (exists e', L.In (e', tag) ((e, t) :: rules) /\ Re.in_regex eq cs e')).
    { intros cs. unfold P. destruct (Nat.eq_dec 0 0); tauto. }
    assert (LOW : forall q, 0 < q < f.(next) -> forall cs, P q cs <-> PF q cs).
    { intros q RANGE cs. unfold P.
      destruct (Nat.eq_dec q 0); [lia | ].
      destruct (lt_dec q f.(next)); [tauto | lia].
    }
    assert (HIGH : forall q, f.(next) <= q -> forall cs, P q cs <-> PT q cs).
    { intros q RANGE cs. unfold P.
      destruct (Nat.eq_dec q 0); [lia | ].
      destruct (lt_dec q f.(next)); [lia | tauto].
    }
    exists P. splits; [exact START | | ].
    + intros q [EQ | IN].
      * inv EQ. eapply LOW; [lia | ]. now eapply EXIT_F.
      * obtain BOUND with IN by FINALS. eapply HIGH; [lia | ]. eauto.
    + intros q label q' cs [EQ | IN] HK.
      * inv EQ. simpl. eapply START. rewrite LOW, ENTRY_F in HK by lia.
        destruct HK as [xs ys -> HX [-> EQ]]. subst tag. rewrite L.app_nil_r.
        exists e. split; [now left | exact HX].
      * rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
        { obtain BOUND with IN by BOUNDS. eapply LOW; [lia | ].
          eapply EDGE_F; [exact IN | ]. eapply LOW; [lia | exact HK].
        }
        obtain ([ZERO | LOWER] & UPPER & TARGET) with IN by EDGES.
        { subst q. eapply START. rewrite HIGH in HK by lia.
          obtain HS with IN HK by EDGE_T. rewrite START_T in HS. destruct HS as (e' & IN' & LANG).
          exists e'. split; [now right | exact LANG].
        }
        { eapply HIGH; [lia | ]. eapply EDGE_T; [exact IN | ]. eapply HIGH; [lia | exact HK]. }
Qed.

Lemma thompson_tagged_complete (rules : list (regex Sigma * nat)) (fresh : nat) (e : regex Sigma) (cs : list Sigma) (tag : nat)
  (IN : L.In (e, tag) rules)
  (LANG : Re.in_regex eq cs e)
  : let '(_, es, fs) := thompson_tagged_go rules fresh in
    forall M : TaggedENFA nat Sigma, (forall edge, L.In edge es -> L.In edge M.(delta)) -> exists q, 0 ~~~[ cs ]~~>*( M ) q /\ L.In (q, tag) fs.
Proof.
  revert fresh IN. induction rules as [ | [e' t] rules IH]; simpl; intros fresh IN.
  - contradiction.
  - destruct (thompson_tagged_go rules (thompson_fragment e' fresh).(next)) as [[limit es] fs] eqn: GO.
    intros M EDGES. destruct IN as [EQ | IN].
    + injection EQ as -> ->. exists (thompson_fragment e fresh).(exit). split; [ | now left].
      eapply reaches_epsilon with (q1 := (thompson_fragment e fresh).(entry)).
      * eapply EDGES. now left.
      * eapply thompson_fragment_complete; [exact LANG | ].
        intros edge EDGE. eapply EDGES. right. rewrite L.in_app_iff. now left.
    + pose proof (IH (thompson_fragment e' fresh).(next) IN) as IH'. rewrite GO in IH'.
      assert (EDGES' : forall edge, L.In edge es -> L.In edge M.(delta)).
      { intros edge EDGE. eapply EDGES. right. rewrite L.in_app_iff. now right. }
      obtain (q & PATH & FINAL) with EDGES' by IH'.
      exists q. split; [exact PATH | now right].
Qed.

Theorem thompson_tagged_accepts (rules : list (regex Sigma * nat)) (cs : list Sigma) (tag : nat)
  : accepts (thompson_tagged rules) cs tag <-> (exists e, L.In (e, tag) rules /\ Re.in_regex eq cs e).
Proof.
  pose proof (thompson_tagged_annotation rules 1 tag (Nat.lt_0_succ 0)) as ANNOTATION.
  unfold thompson_tagged. destruct (thompson_tagged_go rules 1) as [[limit es] fs] eqn: GO.
  destruct ANNOTATION as (P & START & FINAL & EDGES). split.
  - intros [q PATH IN]. rewrite <- START.
    eapply reaches_invariant with (P := P) in PATH; [exact PATH | exact EDGES | now eapply FINAL].
  - intros (e & IN & LANG). pose proof (thompson_tagged_complete rules 1 e cs tag IN LANG) as COMPLETE.
    rewrite GO in COMPLETE. pose proof (COMPLETE (mk nat_hasEqDec (L.seq 0 limit) (L.mapMaybe (fun edge => snd (fst edge)) es) 0 es fs) (fun edge => fun EDGE => EDGE)) as (q & PATH & IN_FINAL).
    now exists q.
Qed.

Corollary thompson_accepts (e : regex Sigma) (tag : nat) (cs : list Sigma) (tag' : nat)
  : accepts (thompson e tag) cs tag' <-> (tag = tag' /\ Re.in_regex eq cs e).
Proof.
  unfold thompson. rewrite thompson_tagged_accepts. split.
  - intros (e' & [EQ | []] & LANG). now inv EQ.
  - intros [<- LANG]. exists e. split; [now left | exact LANG].
Qed.

Corollary thompson_rules_accepts (rules : list (regex Sigma)) (cs : list Sigma) (i : nat)
  : accepts (thompson_rules rules) cs (S i) <-> (exists e, L.nth_error rules i = Some e /\ Re.in_regex eq cs e).
Proof.
  unfold thompson_rules. rewrite thompson_tagged_accepts. split.
  - intros (e & IN & LANG). rewrite mapi_from_spec in IN. destruct IN as (j & e' & NTH & EQ).
    inv EQ. now exists e.
  - intros (e & NTH & LANG). exists e. split; [ | exact LANG].
    rewrite mapi_from_spec. now exists i, e.
Qed.

Corollary thompson_rules_rejects_zero (rules : list (regex Sigma)) (cs : list Sigma)
  : ~ accepts (thompson_rules rules) cs 0.
Proof.
  unfold thompson_rules. rewrite thompson_tagged_accepts. intros (e & IN & LANG).
  rewrite mapi_from_spec in IN. destruct IN as (i & e' & NTH & EQ). inv EQ.
Qed.

Corollary thompson_rules_first_match (rules : list (regex Sigma)) (cs : list Sigma) (i : nat)
  : (accepts (thompson_rules rules) cs (S i) /\ forall tag, accepts (thompson_rules rules) cs tag -> S i <= tag) <-> ((exists e, L.nth_error rules i = Some e /\ Re.in_regex eq cs e) /\ (forall j, j < i -> forall e, L.nth_error rules j = Some e -> ~ Re.in_regex eq cs e)).
Proof.
  rewrite thompson_rules_accepts. split.
  - intros [MATCH LEAST]. split; [exact MATCH | ]. intros j LT e NTH LANG.
    assert (ACCEPT : accepts (thompson_rules rules) cs (S j)) by now rewrite thompson_rules_accepts; exists e.
    obtain LE with ACCEPT by LEAST. lia.
  - intros [MATCH FIRST]. split; [exact MATCH | ]. intros [ | j] ACCEPT.
    + exfalso. eapply thompson_rules_rejects_zero. exact ACCEPT.
    + rewrite thompson_rules_accepts in ACCEPT. destruct ACCEPT as (e & NTH & LANG).
      destruct (lt_dec j i) as [LT | GE]; [ | lia].
      exfalso. eapply FIRST; eauto.
Qed.

Theorem thompson_fragment_reaches (e : regex Sigma) (fresh : nat) (M : TaggedENFA nat Sigma) (cs : list Sigma)
  (EDGES : M.(delta) = (thompson_fragment e fresh).(edges))
  : (thompson_fragment e fresh).(entry) ~~~[ cs ]~~>*( M ) (thompson_fragment e fresh).(exit) <-> Re.in_regex eq cs e.
Proof.
  split.
  - intros PATH. pose proof (thompson_fragment_annotation e fresh (fun suffix => suffix = [])) as (P & ENTRY & EXIT & STEP).
    eapply reaches_invariant with (P := P) in PATH.
    + rewrite ENTRY in PATH. destruct PATH as [prefix suffix -> LANG ->]. now rewrite L.app_nil_r.
    + now rewrite EDGES.
    + now rewrite EXIT.
  - intros LANG. eapply thompson_fragment_complete; [exact LANG | ].
    intros edge IN. now rewrite EDGES.
Qed.

End Thompson's_construction.

#[global] Arguments fragment : clear implicits.

End eNFA.

Module DFA <: Automaton.

#[universes(template), projections(primitive)]
Record TaggedDFA {Q : Type} {Sigma : Type} : Type :=
  mk
  { state_hasEqDec : hasEqDec Q
  ; states : list Q
  ; start_state : Q
  ; transition (q : Q) (c : Sigma) : Q
  ; tagged_finals : list (Q * nat)
  } as M.

#[global] Arguments TaggedDFA : clear implicits.
#[global] Arguments mk {Q} {Sigma}.
#[global] Existing Instance state_hasEqDec.

#[universes(polymorphic=yes)]
Definition t@{u0 u1 | } (Q : Type@{u0}) (Sigma : Type@{u1}) : Type@{max(u0, u1, Set + 1)} :=
  TaggedDFA Q Sigma.

Section METHODS.

Section SINGLE_AUTOMATON.

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma).

Variant isTotalDFA : Prop :=
  | isTotalDFA_intro
    (start_closed : L.In M.(start_state) M.(states))
    (transition_closed : forall q, forall c, L.In q M.(states) -> L.In (M.(transition) q c) M.(states))
    (finals_closed : forall q, forall tag, L.In (q, tag) M.(tagged_finals) -> L.In q M.(states))
    (finals_functional : forall q, forall tag1, forall tag2, L.In (q, tag1) M.(tagged_finals) -> L.In (q, tag2) M.(tagged_finals) -> tag1 = tag2).

Variant isPartialDFA (failure : Q) : Prop :=
  | isPartialDFA_intro
    (failure_fresh : ~ L.In failure M.(states))
    (start_closed : L.In M.(start_state) M.(states))
    (transition_closed : forall q, forall c, L.In q M.(states) -> (L.In (M.(transition) q c) M.(states) \/ M.(transition) q c = failure))
    (failure_absorbing : forall c, M.(transition) failure c = failure)
    (finals_closed : forall q, forall tag, L.In (q, tag) M.(tagged_finals) -> L.In q M.(states))
    (finals_functional : forall q, forall tag1, forall tag2, L.In (q, tag1) M.(tagged_finals) -> L.In (q, tag2) M.(tagged_finals) -> tag1 = tag2).

Definition edge (q : Q) (c : Sigma) (q' : Q) : Prop :=
  q' = M.(transition) q c.

Inductive reaches (q : Q) : list Sigma -> Q -> Prop :=
  | reaches_nil
    : q ---[ [] ]--> q
  | reaches_char c q0 cs
    (REST : M.(transition) q0 c ---[ cs ]--> q)
    : q0 ---[ c :: cs ]--> q
  where "q0 ---[ cs ]--> q" := (reaches q cs q0).

Lemma reaches_iff_run (q : Q) (cs : list Sigma) (q0 : Q)
  : reaches q cs q0 <-> LabeledTransition.run edge q0 cs q.
Proof.
  split; intros PATH.
  - induction PATH.
    + econs 1.
    + econs 2; [reflexivity | exact IHPATH].
  - induction PATH as [q' | q' c q'' cs q''' EDGE PATH IH].
    + econs 1.
    + unfold edge in EDGE. subst q''. econs 2. exact IH.
Qed.

Variant accepts (cs : list Sigma) (tag : nat) : Prop :=
  | accepts_intro (q : Q)
    (PATH : M.(start_state) ---[ cs ]--> q)
    (FINAL : L.In (q, tag) M.(tagged_finals))
    : accepts cs tag.

Definition run : list Sigma -> Q -> Q :=
  L.fold_left M.(transition).

Definition output (q : Q) : option nat :=
  fmap snd (L.find (fun final => @Prelude.eqb Q M.(state_hasEqDec) (fst final) q) M.(tagged_finals)).

Lemma reaches_run (q : Q) (cs : list Sigma) (q0 : Q)
  : q0 ---[ cs ]--> q <-> run cs q0 = q.
Proof.
  rewrite reaches_iff_run. unfold edge, run. now rewrite <- LabeledTransition.functional_run_iff.
Qed.

Corollary run_app (cs1 : list Sigma) (cs2 : list Sigma) (q : Q)
  : run (cs1 ++ cs2) q = run cs2 (run cs1 q).
Proof.
  unfold run. eapply L.fold_left_app.
Qed.

Lemma run_closed (q : Q) (cs : list Sigma)
  (TOTAL : isTotalDFA)
  (IN : L.In q M.(states))
  : L.In (run cs q) M.(states).
Proof.
  destruct TOTAL as [_ TRANSITION _ _].
  unfold run. now apply fold_left_closed.
Qed.

Lemma run_failure (failure : Q) (cs : list Sigma)
  (PARTIAL : isPartialDFA failure)
  : run cs failure = failure.
Proof.
  destruct PARTIAL as [FRESH START TRANSITION ABSORBING FINALS FUNCTIONAL].
  induction cs as [ | c cs IH].
  - reflexivity.
  - change (run cs (M.(transition) failure c) = failure).
    now rewrite ABSORBING.
Qed.

Corollary run_app_failure (failure : Q) (cs : list Sigma) (suffix : list Sigma) (q : Q)
  (PARTIAL : isPartialDFA failure)
  (FAILED : run cs q = failure)
  : run (cs ++ suffix) q = failure.
Proof.
  rewrite run_app, FAILED.
  now eapply run_failure.
Qed.

Lemma output_spec_functional (q : Q) (tag : nat)
  (FUNCTIONAL : forall q, forall tag1, forall tag2, L.In (q, tag1) M.(tagged_finals) -> L.In (q, tag2) M.(tagged_finals) -> tag1 = tag2)
  : output q = Some tag <-> L.In (q, tag) M.(tagged_finals).
Proof.
  unfold output. destruct (L.find (fun final => @Prelude.eqb Q M.(state_hasEqDec) (fst final) q) M.(tagged_finals)) as [[q' tag'] | ] eqn: FOUND; simpl.
  - obtain [IN EQ] with FOUND by L.find_some. rewrite Prelude.eqb_eq in EQ. simpl in EQ. subst q'. split.
    + intros EQ'. now inv EQ'.
    + intros IN'. f_equal. eauto.
  - split; [discriminate | intros IN].
    obtain EQ with FOUND IN by L.find_none. simpl in EQ.
    rewrite Prelude.eqb_neq in EQ. contradiction.
Qed.

Corollary output_spec (q : Q) (tag : nat)
  (TOTAL : isTotalDFA)
  : output q = Some tag <-> L.In (q, tag) M.(tagged_finals).
Proof.
  destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL]. now eapply output_spec_functional.
Qed.

Corollary partial_output_spec (failure : Q) (q : Q) (tag : nat)
  (PARTIAL : isPartialDFA failure)
  : output q = Some tag <-> L.In (q, tag) M.(tagged_finals).
Proof.
  destruct PARTIAL as [FRESH START TRANSITION ABSORBING FINALS FUNCTIONAL].
  now eapply output_spec_functional.
Qed.

Lemma output_failure (failure : Q)
  (PARTIAL : isPartialDFA failure)
  : output failure = None.
Proof.
  destruct (output failure) as [tag | ] eqn: OUTPUT; [ | reflexivity].
  rewrite partial_output_spec in OUTPUT by exact PARTIAL.
  destruct PARTIAL as [FRESH START TRANSITION ABSORBING FINALS FUNCTIONAL].
  exfalso. eapply FRESH. eapply FINALS. exact OUTPUT.
Qed.

Corollary output_app_failure (failure : Q) (cs : list Sigma) (suffix : list Sigma) (q : Q)
  (PARTIAL : isPartialDFA failure)
  (FAILED : run cs q = failure)
  : output (run (cs ++ suffix) q) = None.
Proof.
  rewrite run_app_failure with (failure := failure) by eauto.
  now eapply output_failure.
Qed.

Lemma accepts_output_functional (cs : list Sigma) (tag : nat)
  (FUNCTIONAL : forall q, forall tag1, forall tag2, L.In (q, tag1) M.(tagged_finals) -> L.In (q, tag2) M.(tagged_finals) -> tag1 = tag2)
  : accepts cs tag <-> output (run cs M.(start_state)) = Some tag.
Proof.
  rewrite output_spec_functional by exact FUNCTIONAL. split.
  - intros [q REACH FINAL]. rewrite reaches_run in REACH. now subst q.
  - intros FINAL. exists (run cs M.(start_state)); [now rewrite reaches_run | exact FINAL].
Qed.

Corollary accepts_output (cs : list Sigma) (tag : nat)
  (TOTAL : isTotalDFA)
  : accepts cs tag <-> output (run cs M.(start_state)) = Some tag.
Proof.
  destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL]. now eapply accepts_output_functional.
Qed.

Corollary partial_accepts_output (failure : Q) (cs : list Sigma) (tag : nat)
  (PARTIAL : isPartialDFA failure)
  : accepts cs tag <-> output (run cs M.(start_state)) = Some tag.
Proof.
  destruct PARTIAL as [FRESH START TRANSITION ABSORBING FINALS FUNCTIONAL].
  now eapply accepts_output_functional.
Qed.

Corollary rejects_failure_prefix (failure : Q) (cs : list Sigma) (suffix : list Sigma) (tag : nat)
  (PARTIAL : isPartialDFA failure)
  (FAILED : run cs M.(start_state) = failure)
  : ~ accepts (cs ++ suffix) tag.
Proof.
  rewrite partial_accepts_output with (failure := failure) by exact PARTIAL.
  rewrite output_app_failure with (failure := failure) by eauto.
  discriminate.
Qed.

End SINGLE_AUTOMATON.

Section MINIMALITY.

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma).

Definition language_equivalent {Q' : Type} (N : TaggedDFA Q' Sigma) : Prop :=
  forall cs, forall tag, accepts M cs tag <-> accepts N cs tag.

Definition isMinimal : Prop :=
  forall Q' : Type, forall N : TaggedDFA Q' Sigma, isTotalDFA N -> language_equivalent N -> length (L.nodup M.(state_hasEqDec) M.(states)) <= length (L.nodup N.(state_hasEqDec) N.(states)).

Lemma language_equivalent_output {Q' : Type} (N : TaggedDFA Q' Sigma) (cs : list Sigma)
  (TOTAL : isTotalDFA M)
  (TOTAL_N : isTotalDFA N)
  (EQUIVALENT : language_equivalent N)
  : output M (run M cs M.(start_state)) = output N (run N cs N.(start_state)).
Proof.
  assert (SOME : forall tag, output M (run M cs M.(start_state)) = Some tag <-> output N (run N cs N.(start_state)) = Some tag).
  { intros tag. rewrite <- accepts_output with (M := M), <- accepts_output with (M := N) by eauto.
    eapply EQUIVALENT.
  }
  destruct (output M (run M cs M.(start_state))) as [tag | ], (output N (run N cs N.(start_state))) as [tag' | ].
  - now eapply SOME.
  - assert (EQ : None = Some tag) by now eapply SOME. discriminate.
  - now eapply SOME.
  - reflexivity.
Qed.

Theorem minimal_of_reachable_distinguishable
  (TOTAL : isTotalDFA M)
  (REACHABLE : forall q, L.In q M.(states) -> exists cs, run M cs M.(start_state) = q)
  (DISTINGUISHABLE : forall q, forall q', L.In q M.(states) -> L.In q' M.(states) -> (forall cs, output M (run M cs q) = output M (run M cs q')) -> q = q')
  : isMinimal.
Proof.
  intros Q' N TOTAL_N EQUIVALENT.
  eapply @NoDup_exists_injective_length with (B_hasEqDec := N.(state_hasEqDec)) (R := fun q => fun q' => exists cs, run M cs M.(start_state) = q /\ run N cs N.(start_state) = q').
  - eapply L.NoDup_nodup.
  - intros q IN. rewrite L.nodup_In in IN. obtain (cs & PATH) with IN by REACHABLE.
    exists (run N cs N.(start_state)). split.
    + rewrite L.nodup_In. eapply run_closed; [exact TOTAL_N | ]. now destruct TOTAL_N.
    + now exists cs.
  - intros q1 q2 q' IN1 IN2 (cs1 & PATH1 & PATH1') (cs2 & PATH2 & PATH2').
    rewrite L.nodup_In in IN1, IN2. eapply DISTINGUISHABLE; [exact IN1 | exact IN2 | ].
    intros suffix.
    pose proof (language_equivalent_output N (cs1 ++ suffix) TOTAL TOTAL_N EQUIVALENT) as OUTPUT1.
    pose proof (language_equivalent_output N (cs2 ++ suffix) TOTAL TOTAL_N EQUIVALENT) as OUTPUT2.
    rewrite !run_app, PATH1, PATH1' in OUTPUT1.
    rewrite !run_app, PATH2, PATH2' in OUTPUT2. congruence.
Qed.

End MINIMALITY.

End METHODS.

Notation "q0 ---[ cs ]-->*( M ) q" := (reaches M q cs q0).

Section State_renaming.

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma) {Q_isPoset : isPoset Q} {Q_hasOrd : HsOrd Q}.

Let rename_Q_hasEqDec : hasEqDec Q :=
  M.(state_hasEqDec).

#[local] Existing Instance rename_Q_hasEqDec.

Definition rename_encode : Q -> nat :=
  let HACK go := go (FPM.index_map 1 (StateNumbering.elements M.(states))) in
  HACK $ fun index => fun q => maybe 0 id (FPM.lookup q index).

Lemma rename_encode_spec (q : Q)
  : rename_encode q = StateNumbering.encode M.(states) q.
Proof.
  unfold rename_encode, StateNumbering.encode, B.dollar. rewrite FPM.lookup_index_map.
  rewrite list_index_eq_dec with (EQ_DEC := HsOrd_implies_EqDec Q_hasOrd) (EQ_DEC' := rename_Q_hasEqDec).
  destruct (list_index q (StateNumbering.elements M.(states))); reflexivity.
Qed.

Definition rename_decode : nat -> option Q :=
  StateNumbering.decode M.(states).

Definition rename_transition : nat -> Sigma -> nat :=
  let HACK go := go rename_decode rename_encode in
  HACK $ fun decode => fun number => fun n => fun c => maybe 0 (fun q => number (M.(transition) q c)) (decode n).

Definition rename_finals : list (nat * nat) :=
  let HACK go := go rename_encode in
  HACK $ fun number => L.map (fun '(q, tag) => (number q, tag)) M.(tagged_finals).

Definition rename_states : TaggedDFA nat Sigma :=
  let HACK go := go (StateNumbering.elements M.(states)) in
  HACK $ fun qs =>
  let index := FPM.index_map 1 qs in
  let number := fun q => maybe 0 id (FPM.lookup q index) in
  let HACK decode := mk nat_hasEqDec (L.seq 1 (length qs)) (number M.(start_state)) (fun n => fun c => maybe 0 (fun q => number (M.(transition) q c)) (decode n)) (L.map (fun '(q, tag) => (number q, tag)) M.(tagged_finals)) in
  HACK $ fun n =>
    match n with
    | O => None
    | S i => L.nth_error qs i
    end.

Lemma rename_transition_encode (q : Q) (c : Sigma)
  (IN : L.In q M.(states))
  : rename_transition (rename_encode q) c = rename_encode (M.(transition) q c).
Proof.
  unfold rename_transition, B.dollar. rewrite rename_encode_spec with (q := q).
  unfold rename_decode. rewrite StateNumbering.decode_encode by exact IN. reflexivity.
Qed.

Lemma rename_finals_spec (n : nat) (tag : nat)
  : L.In (n, tag) rename_finals <-> (exists q, rename_encode q = n /\ L.In (q, tag) M.(tagged_finals)).
Proof.
  unfold rename_finals, B.dollar. rewrite L.in_map_iff. split.
  - intros ([q tag'] & EQ & IN). inv EQ. now exists q.
  - intros (q & <- & IN). now exists (q, tag).
Qed.

Theorem rename_states_isTotalDFA
  (TOTAL : isTotalDFA M)
  : isTotalDFA rename_states.
Proof.
  destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL]. econs.
  - change (L.In (rename_encode M.(start_state)) (StateNumbering.numbers M.(states))).
    rewrite rename_encode_spec. now eapply StateNumbering.encode_closed.
  - intros n c IN. obtain (q & DECODE) with IN by StateNumbering.decode_range.
    obtain (IN' & <-) with DECODE by StateNumbering.decode_spec.
    change (L.In (rename_transition (StateNumbering.encode M.(states) q) c) (StateNumbering.numbers M.(states))).
    rewrite <- rename_encode_spec, rename_transition_encode, rename_encode_spec by exact IN'.
    eapply StateNumbering.encode_closed. eauto.
  - intros n tag IN. obtain (q & <- & IN') with IN by rename_finals_spec.
    rewrite rename_encode_spec. eapply StateNumbering.encode_closed. eauto.
  - intros n tag1 tag2 IN1 IN2.
    obtain (q1 & EQ1 & IN1') with IN1 by rename_finals_spec.
    obtain (q2 & EQ2 & IN2') with IN2 by rename_finals_spec.
    assert (EQ : q1 = q2).
    { eapply StateNumbering.encode_injective; eauto.
      rewrite <- !rename_encode_spec. congruence.
    }
    subst q2. eauto.
Qed.

Theorem rename_states_isPartialDFA (failure : Q)
  (PARTIAL : isPartialDFA M failure)
  : isPartialDFA rename_states 0.
Proof.
  destruct PARTIAL as [FRESH START TRANSITION ABSORB FINALS FUNCTIONAL]. econs.
  - eapply StateNumbering.zero_fresh.
  - change (L.In (rename_encode M.(start_state)) (StateNumbering.numbers M.(states))).
    rewrite rename_encode_spec. now eapply StateNumbering.encode_closed.
  - intros n c IN. obtain (q & DECODE) with IN by StateNumbering.decode_range.
    obtain (IN' & <-) with DECODE by StateNumbering.decode_spec.
    change (L.In (rename_transition (StateNumbering.encode M.(states) q) c) (StateNumbering.numbers M.(states)) \/ rename_transition (StateNumbering.encode M.(states) q) c = 0).
    rewrite <- rename_encode_spec, rename_transition_encode, rename_encode_spec by exact IN'.
    pose proof (TRANSITION q c IN') as [NEXT | EQ'].
    + left. now eapply StateNumbering.encode_closed.
    + right. rewrite EQ'. now rewrite StateNumbering.encode_zero.
  - intros c. reflexivity.
  - intros n tag IN. obtain (q & <- & IN') with IN by rename_finals_spec.
    rewrite rename_encode_spec. eapply StateNumbering.encode_closed. eauto.
  - intros n tag1 tag2 IN1 IN2.
    obtain (q1 & EQ1 & IN1') with IN1 by rename_finals_spec.
    obtain (q2 & EQ2 & IN2') with IN2 by rename_finals_spec.
    assert (EQ : q1 = q2).
    { eapply StateNumbering.encode_injective; eauto.
      rewrite <- !rename_encode_spec. congruence.
    }
    subst q2. eauto.
Qed.

Lemma rename_run_total (cs : list Sigma) (q : Q)
  (TOTAL : isTotalDFA M)
  (IN : L.In q M.(states))
  : run rename_states cs (rename_encode q) = rename_encode (run M cs q).
Proof.
  destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL].
  change (L.fold_left rename_transition cs (rename_encode q) = rename_encode (L.fold_left M.(transition) cs q)).
  eapply LabeledTransition.functional_run_homomorphism with (P := fun q : Q => L.In q M.(states)).
  - exact TRANSITION.
  - intros q' c IN'. now eapply rename_transition_encode.
  - exact IN.
Qed.

Lemma rename_run_partial (failure : Q) (cs : list Sigma) (q : Q)
  (PARTIAL : isPartialDFA M failure)
  (IN : L.In q M.(states) \/ q = failure)
  : run rename_states cs (rename_encode q) = rename_encode (run M cs q).
Proof.
  destruct PARTIAL as [FRESH START TRANSITION ABSORB FINALS FUNCTIONAL].
  change (L.fold_left rename_transition cs (rename_encode q) = rename_encode (L.fold_left M.(transition) cs q)).
  eapply LabeledTransition.functional_run_homomorphism with (P := fun q : Q => L.In q M.(states) \/ q = failure).
  - intros q' c [IN' | ->].
    + now eapply TRANSITION.
    + right. eapply ABSORB.
  - intros q' c [IN' | ->].
    + now eapply rename_transition_encode.
    + rewrite ABSORB.
      assert (ZERO : rename_encode failure = 0) by now rewrite rename_encode_spec; rewrite StateNumbering.encode_zero.
      rewrite ZERO. reflexivity.
  - exact IN.
Qed.

Lemma rename_accepts_simulation (cs : list Sigma) (tag : nat)
  (FINALS : forall q, forall tag, L.In (q, tag) M.(tagged_finals) -> L.In q M.(states))
  (SIMULATION : run rename_states cs (rename_encode M.(start_state)) = rename_encode (run M cs M.(start_state)))
  : accepts rename_states cs tag <-> accepts M cs tag.
Proof.
  split.
  - intros [n REACH FINAL]. rewrite reaches_run in REACH.
    change (run rename_states cs (rename_encode M.(start_state)) = n) in REACH.
    rewrite SIMULATION in REACH. obtain (q & NUMBER & FINAL') with FINAL by rename_finals_spec.
    assert (IN : L.In q M.(states)) by eauto.
    assert (TARGET : run M cs M.(start_state) = q).
    { destruct (L.in_dec rename_Q_hasEqDec (run M cs M.(start_state)) M.(states)) as [VALID | INVALID].
      - eapply StateNumbering.encode_injective; eauto.
        rewrite <- !rename_encode_spec. congruence.
      - assert (ZERO : rename_encode (run M cs M.(start_state)) = 0) by now rewrite rename_encode_spec; rewrite StateNumbering.encode_zero.
        assert (NONZERO : rename_encode q ≠ 0).
        { rewrite rename_encode_spec. intros ZERO'. obtain NOT_IN with ZERO' by StateNumbering.encode_zero. contradiction. }
        congruence.
    }
    exists q; [now rewrite reaches_run | exact FINAL'].
  - intros [q REACH FINAL]. rewrite reaches_run in REACH. exists (rename_encode q).
    + rewrite reaches_run. change (run rename_states cs (rename_encode M.(start_state)) = rename_encode q).
      now rewrite SIMULATION, REACH.
    + rewrite rename_finals_spec. now exists q.
Qed.

Theorem rename_states_accepts_total (cs : list Sigma) (tag : nat)
  (TOTAL : isTotalDFA M)
  : accepts rename_states cs tag <-> accepts M cs tag.
Proof.
  pose proof TOTAL as [START _ FINALS _]. eapply rename_accepts_simulation.
  - exact FINALS.
  - now eapply rename_run_total.
Qed.

Theorem rename_states_accepts_partial (failure : Q) (cs : list Sigma) (tag : nat)
  (PARTIAL : isPartialDFA M failure)
  : accepts rename_states cs tag <-> accepts M cs tag.
Proof.
  pose proof PARTIAL as [_ START _ _ FINALS _]. eapply rename_accepts_simulation.
  - exact FINALS.
  - eapply rename_run_partial; eauto.
Qed.

End State_renaming.

Section Powerset_construction.

Import DoNotations.

#[local] Opaque Worklist.closure Worklist.closure_log.

Context {Q : Type} {Sigma : Type} (M : eNFA.t Q Sigma) {Sigma_hasEqDec : hasEqDec Sigma} {Q_isPoset : isPoset Q} {Q_hasOrd : HsOrd Q}.

Let powerset_Q_hasEqDec : hasEqDec Q :=
  M.(eNFA.state_hasEqDec).

#[local] Existing Instance powerset_Q_hasEqDec.

Definition powerset_vertices : list Q :=
  M.(eNFA.initial) :: L.remove M.(eNFA.state_hasEqDec) M.(eNFA.initial) M.(eNFA.states).

Definition powerset_vertex : Q -> N :=
  let HACK go := go (FPM.index_map 0 powerset_vertices) in
  HACK $ fun index => fun q =>
  match FPM.lookup q index with
  | Some i => N.of_nat i
  | None => 0%N
  end.

Lemma powerset_vertex_spec (q : Q)
  : powerset_vertex q = match list_index q powerset_vertices with Some i => N.of_nat i | None => 0%N end.
Proof.
  unfold powerset_vertex, B.dollar. rewrite FPM.lookup_index_map.
  rewrite list_index_eq_dec with (EQ_DEC := HsOrd_implies_EqDec Q_hasOrd) (EQ_DEC' := powerset_Q_hasEqDec).
  destruct (list_index q powerset_vertices); reflexivity.
Qed.

Definition powerset_bound : N :=
  N.of_nat (length powerset_vertices).

Lemma powerset_vertex_bound (q : Q)
  : (powerset_vertex q < powerset_bound)%N.
Proof.
  rewrite powerset_vertex_spec. unfold powerset_bound. destruct (list_index q powerset_vertices) as [i | ] eqn: H_INDEX.
  - obtain BOUND with H_INDEX by list_index_bound. lia.
  - unfold powerset_vertices. simpl. lia.
Qed.

Definition powerset_enum : list N :=
  L.map N.of_nat (L.seq 0 (length powerset_vertices)).

Lemma in_powerset_enum_iff (v : N)
  : L.In v powerset_enum <-> (v < powerset_bound)%N.
Proof.
  unfold powerset_enum, powerset_bound. rewrite L.in_map_iff. split.
  - intros (i & <- & IN). rewrite L.in_seq in IN. lia.
  - intros LT. exists (N.to_nat v). rewrite L.in_seq. split; [eapply N2Nat.id | lia].
Qed.

Definition powerset_edges : list (N * option Sigma * N) :=
  let HACK go := L.map (go powerset_vertex) M.(eNFA.delta) in
  HACK $ fun number => fun '(q, label, q') => (number q, label, number q').

Lemma in_powerset_edges_iff (i : N) (label : option Sigma) (j : N)
  : L.In (i, label, j) powerset_edges <-> (exists q, exists q', L.In (q, label, q') M.(eNFA.delta) /\ i = powerset_vertex q /\ j = powerset_vertex q').
Proof.
  unfold powerset_edges, B.dollar. rewrite L.in_map_iff. split.
  - intros ([[q label'] q'] & EQ & IN). simpl in EQ. inv EQ. now exists q, q'.
  - intros (q & q' & IN & -> & ->). now exists (q, label, q').
Qed.

#[refine]
Definition powerset_graph : Digraph.FiniteLabeledDigraph.t N (option Sigma) :=
  {|
    Digraph.FiniteLabeledDigraph.enum_vertices := powerset_enum;
    Digraph.FiniteLabeledDigraph.labeled_edges := fun src => fun dst => L.mapMaybe (fun '(q, label, q') => if N.eqb q src && N.eqb q' dst then Some label else None) powerset_edges;
    Digraph.FiniteLabeledDigraph.vertex_closed := _;
  |}.
Proof.
  intros src label dst IN. rewrite L.in_mapMaybe_iff in IN.
  destruct IN as ([[i l] i'] & H_IN & OBS). simpl in OBS.
  destruct (N.eqb i src && N.eqb i' dst) eqn: H_EQ; [ | discriminate].
  rewrite Bool.andb_true_iff, !N.eqb_eq in H_EQ. destruct H_EQ as [<- <-].
  change (L.In (i, l, i') powerset_edges) in H_IN. rewrite in_powerset_edges_iff in H_IN.
  destruct H_IN as (q & q' & _ & -> & ->). rewrite !in_powerset_enum_iff. split; eapply powerset_vertex_bound.
Defined.

Lemma powerset_graph_edge (i : N) (label : option Sigma) (j : N)
  : Digraph.edge powerset_graph i label j <-> (exists q, exists q', L.In (q, label, q') M.(eNFA.delta) /\ i = powerset_vertex q /\ j = powerset_vertex q').
Proof.
  rewrite <- in_powerset_edges_iff.
  change (L.In label (L.mapMaybe (fun '(q, l, q') => if N.eqb q i && N.eqb q' j then Some l else None) powerset_edges) <-> L.In (i, label, j) powerset_edges).
  rewrite L.in_mapMaybe_iff. split.
  - intros ([[k l] k'] & IN & EQ). simpl in EQ.
    destruct (N.eqb k i && N.eqb k' j) eqn: MATCH; inv EQ.
    rewrite Bool.andb_true_iff, !N.eqb_eq in MATCH. now destruct MATCH as [-> ->].
  - intros IN. exists (i, label, j). split; [exact IN | ]. simpl. now rewrite !N.eqb_refl.
Qed.

Definition powerset_out_table : fpmap N (list (option Sigma * N)) :=
  FPM.group (L.map (fun '(q, label, q') => (q, (label, q'))) powerset_edges).

Lemma powerset_out_table_spec (i : N) (label : option Sigma) (j : N)
  : L.In (label, j) (maybe [] id (FPM.lookup i powerset_out_table)) <-> Digraph.edge powerset_graph i label j.
Proof.
  unfold powerset_out_table. rewrite FPM.in_lookup_group, L.in_map_iff, powerset_graph_edge, <- in_powerset_edges_iff. split.
  - intros ([[q label'] q'] & EQ & IN). simpl in EQ. now inv EQ.
  - intros IN. now exists (i, label, j).
Qed.

Definition powerset_out : Digraph.OutEdges powerset_graph :=
  let table := powerset_out_table in
  {|
    Digraph.out_edges := fun i => maybe [] id (FPM.lookup i table);
    Digraph.out_edges_spec := powerset_out_table_spec;
  |}.

Definition powerset_closure_table (out : Digraph.OutEdges powerset_graph) : fpmap N (list N) :=
  FPM.tabulate (Digraph.eclosure_of id powerset_graph out) powerset_enum.

Lemma powerset_closure_table_spec (out : Digraph.OutEdges powerset_graph) (i : N) (j : N)
  : L.In j (maybe [i] id (FPM.lookup i (powerset_closure_table out))) <-> Digraph.reachable (Digraph.silent id powerset_graph) i j.
Proof.
  unfold powerset_closure_table. rewrite FPM.lookup_tabulate.
  destruct (L.in_dec _ i powerset_enum) as [IN | NOT_IN]; cbn [maybe B.maybe].
  - now setoid_rewrite Digraph.eclosure_of_spec.
  - split.
    + intros [<- | []]. reflexivity.
    + intros SILENT. obtain [EQ | [IN _]] with SILENT by Digraph.reachable_inv; [now left | ].
      exfalso. apply NOT_IN. exact IN.
Qed.

Definition powerset_closures_of (out : Digraph.OutEdges powerset_graph) : Digraph.ClosureTable id powerset_graph :=
  let table := powerset_closure_table out in
  {|
    Digraph.closure_of := fun i => maybe [i] id (FPM.lookup i table);
    Digraph.closure_of_spec := powerset_closure_table_spec out;
  |}.

Definition powerset_closures : Digraph.ClosureTable id powerset_graph :=
  powerset_closures_of powerset_out.

Definition powerset_chars : list Sigma :=
  L.nodup Sigma_hasEqDec M.(eNFA.chars).

Corollary in_powerset_chars_iff (c : Sigma)
  : L.In c powerset_chars <-> L.In c M.(eNFA.chars).
Proof.
  now setoid_rewrite L.nodup_In.
Qed.

#[local] Abbreviation powerset_dfa := (Digraph.determinize id powerset_graph powerset_out powerset_closures powerset_chars (FS.fromList [0%N])).

#[local] Abbreviation powerset_step := (Digraph.subset_step id powerset_graph powerset_out powerset_closures).

Definition powerset_start_subset : list N :=
  Digraph.subset_start id powerset_graph powerset_closures (FS.fromList [0%N]).

Definition powerset_discovery : fset (list N) * list (list N * list (list N)) :=
  Digraph.determinize_discovery id powerset_graph powerset_out powerset_closures powerset_chars (FS.fromList [0%N]).

Definition powerset_subsets : list (list N) :=
  L.filter nonempty (FSet.data (fst powerset_discovery)).

Lemma in_powerset_subsets_iff (qs : list N)
  : L.In qs powerset_subsets <-> (L.In qs (Digraph.enum_vertices powerset_dfa) /\ nonempty qs = true).
Proof.
  unfold powerset_subsets, powerset_discovery. rewrite L.filter_In, Digraph.determinize_discovery_fst. reflexivity.
Qed.

Definition powerset_index : fpmap (list N) nat :=
  FPM.index_map 0 powerset_subsets.

Definition powerset_encode : list N -> nat :=
  let HACK go := go powerset_index in
  HACK $ fun index => fun qs =>
  match FPM.lookup qs index with
  | Some i => S i
  | None => O
  end.

Lemma powerset_encode_spec (qs : list N)
  : powerset_encode qs = match list_index qs powerset_subsets with Some i => S i | None => O end.
Proof.
  unfold powerset_encode, powerset_index, B.dollar. rewrite FPM.lookup_index_map.
  replace (@list_index _ (HsOrd_implies_EqDec _) qs powerset_subsets) with (list_index qs powerset_subsets) by apply list_index_eq_dec.
  destruct (list_index qs powerset_subsets); reflexivity.
Qed.

Definition powerset_successors : fpmap (list N) (list (list N)) :=
  FPM.of_list (snd powerset_discovery).

Lemma powerset_successors_spec (qs : list N)
  (IN : L.In qs (Digraph.enum_vertices powerset_dfa))
  : maybe [] id (FPM.lookup qs powerset_successors) = L.map (fun c => powerset_step c qs) powerset_chars.
Proof.
  obtain LOGGED with IN by Digraph.determinize_discovery_complete.
  obtain (ys & LOOKUP) with LOGGED by FPM.lookup_of_list_complete.
  assert (FOUND : FPM.lookup qs powerset_successors = Some ys) by exact LOOKUP.
  rewrite FOUND. cbn [maybe B.maybe].
  obtain SOUND with LOOKUP by FPM.lookup_of_list_sound.
  eapply Digraph.determinize_discovery_log. exact SOUND.
Qed.

Definition powerset_rows : list (list (Sigma * nat)) :=
  L.map (fun qs => L.combine powerset_chars (L.map powerset_encode (maybe [] id (FPM.lookup qs powerset_successors)))) powerset_subsets.

Lemma powerset_rows_spec (i : nat) (qs : list N)
  (LOOKUP : L.nth_error powerset_subsets i = Some qs)
  : L.nth_error powerset_rows i = Some (L.map (fun c => (c, powerset_encode (powerset_step c qs))) powerset_chars).
Proof.
  obtain MEMBER with LOOKUP by L.nth_error_In. rewrite in_powerset_subsets_iff in MEMBER. destruct MEMBER as [IN _].
  unfold powerset_rows. rewrite L.nth_error_map, LOOKUP. cbn [option_map].
  rewrite powerset_successors_spec by exact IN. now rewrite L.map_map, combine_map_self.
Qed.

Definition powerset_transition : nat -> Sigma -> nat :=
  let HACK go := go powerset_rows in
  HACK $ fun rows => fun q =>
  match q with
  | O => fun c => 0
  | S i =>
    let HACK go := go (maybe [] id (L.nth_error rows i)) in
    HACK $ fun row => fun c => maybe 0 snd (L.find (fun entry => Prelude.eqb (fst entry) c) row)
  end.

Lemma powerset_transition_unfold (q : nat) (c : Sigma)
  : powerset_transition q c = match q with O => 0 | S i => maybe 0 (fun row => maybe 0 snd (L.find (fun entry => Prelude.eqb (fst entry) c) row)) (L.nth_error powerset_rows i) end.
Proof.
  unfold powerset_transition, B.dollar. destruct q as [ | i]; [reflexivity | ].
  destruct (L.nth_error powerset_rows i); reflexivity.
Qed.

Definition powerset_numbered_finals : list (N * nat) :=
  let HACK go := L.map (go powerset_vertex) M.(eNFA.tagged_finals) in
  HACK $ fun number => fun final => (number (fst final), snd final).

Definition powerset_tag : list N -> option nat :=
  let HACK go := go powerset_numbered_finals in
  HACK $ fun finals => fun qs =>
  list_minimum (L.mapMaybe (fun final => if L.existsb (N.eqb (fst final)) qs then Some (snd final) else None) finals).

Theorem powerset_tag_spec (qs : list N) (tag : nat)
  : powerset_tag qs = Some tag <-> ((exists q, L.In (q, tag) M.(eNFA.tagged_finals) /\ L.In (powerset_vertex q) qs) /\ (forall q, forall other, L.In (q, other) M.(eNFA.tagged_finals) -> L.In (powerset_vertex q) qs -> tag <= other)).
Proof.
  unfold powerset_tag, powerset_numbered_finals, B.dollar. rewrite list_minimum_spec.
  assert (MEMBER : forall t, L.In t (L.mapMaybe (fun final => if L.existsb (N.eqb (fst final)) qs then Some (snd final) else None) (L.map (fun final => (powerset_vertex (fst final), snd final)) M.(eNFA.tagged_finals))) <-> (exists q, L.In (q, t) M.(eNFA.tagged_finals) /\ L.In (powerset_vertex q) qs)).
  { intros t. rewrite L.in_mapMaybe_iff. split.
    - intros ([i t'] & IN & EQ). rewrite L.in_map_iff in IN. destruct IN as ([q t''] & EQ_FINAL & FINAL).
      simpl in EQ_FINAL, EQ. injection EQ_FINAL as <- <-.
      destruct (L.existsb (N.eqb (powerset_vertex q)) qs) eqn: PRESENT; inv EQ.
      rewrite L.existsb_exists in PRESENT. destruct PRESENT as (j & IN & EQ_INDEX). rewrite N.eqb_eq in EQ_INDEX.
      exists q. split; [exact FINAL | now rewrite EQ_INDEX].
    - intros (q & FINAL & IN). exists (powerset_vertex q, t). rewrite L.in_map_iff. split; [now exists (q, t) | ].
      assert (PRESENT : L.existsb (N.eqb (powerset_vertex q)) qs = true).
      { rewrite L.existsb_exists. exists (powerset_vertex q). split; [exact IN | eapply N.eqb_refl]. }
      simpl. now rewrite PRESENT.
  }
  rewrite MEMBER. split.
  - intros [FINAL LOW]. split; [exact FINAL | ].
    intros q other H_FINAL IN. eapply LOW. rewrite MEMBER. now exists q.
  - intros [FINAL LOW]. split; [exact FINAL | ].
    intros other IN. rewrite MEMBER in IN. destruct IN as (q & H_FINAL & IN). eauto.
Qed.

Lemma powerset_tag_exists (qs : list N) (q : Q) (tag : nat)
  (FINAL : L.In (q, tag) M.(eNFA.tagged_finals))
  (IN : L.In (powerset_vertex q) qs)
  : exists tag', powerset_tag qs = Some tag'.
Proof.
  unfold powerset_tag, powerset_numbered_finals, B.dollar.
  set (tags := L.mapMaybe (fun final => if L.existsb (N.eqb (fst final)) qs then Some (snd final) else None) (L.map (fun final => (powerset_vertex (fst final), snd final)) M.(eNFA.tagged_finals))).
  assert (MEMBER : L.In tag tags).
  { unfold tags. rewrite L.in_mapMaybe_iff. exists (powerset_vertex q, tag).
    rewrite L.in_map_iff. split; [now exists (q, tag) | ].
    enough (PRESENT : L.existsb (N.eqb (powerset_vertex q)) qs = true).
    { simpl. now rewrite PRESENT. }
    rewrite L.existsb_exists. exists (powerset_vertex q). split; [exact IN | eapply N.eqb_refl].
  }
  destruct (list_minimum tags) as [tag' | ] eqn: MINIMUM; [now exists tag' | rewrite list_minimum_None in MINIMUM].
  now rewrite MINIMUM in MEMBER.
Qed.

#[local] Open Scope monad_scope.

Definition powerset_finals : list (nat * nat) :=
  let HACK go := go powerset_subsets powerset_tag in
  HACK $ fun subsets => fun tag =>
  let HACK go := L.mapMaybe go (L.seq 0 (length subsets)) in
  HACK $ fun i => do
    'qs <- L.nth_error subsets i;
    'tag' <- tag qs;
    ret (S i, tag').

Definition powerset_assemble (graph : Digraph.FiniteLabeledDigraph.t N (option Sigma)) (out : Digraph.OutEdges graph) (cl : Digraph.ClosureTable id graph) : TaggedDFA nat Sigma :=
  let HACK go := go (Digraph.determinize_discovery id graph out cl powerset_chars (FS.fromList [0%N])) powerset_tag powerset_chars in
  HACK $ fun discovery => fun tag => fun chars =>
  let subsets := L.filter nonempty (FSet.data (fst discovery)) in
  let index := FPM.index_map 0 subsets in
  let encode := fun qs => match FPM.lookup qs index with Some i => S i | None => O end in
  let successors := FPM.of_list (snd discovery) in
  let rows := L.map (fun qs => L.combine chars (L.map encode (maybe [] id (FPM.lookup qs successors)))) subsets in
  let finals := L.mapMaybe (fun i => do 'qs <- L.nth_error subsets i; 'tag' <- tag qs; ret (S i, tag')) (L.seq 0 (length subsets)) in
  let HACK step := mk nat_hasEqDec (L.seq 0 (S (length subsets))) (encode (Digraph.subset_start id graph cl (FS.fromList [0%N]))) step finals in
  HACK $ fun q =>
    match q with
    | O => fun c => 0
    | S i =>
      let HACK go := go (maybe [] id (L.nth_error rows i)) in
      HACK $ fun row => fun c => maybe 0 snd (L.find (fun entry => Prelude.eqb (fst entry) c) row)
    end.

#[local] Close Scope monad_scope.

Definition powerset : TaggedDFA nat Sigma :=
  let HACK go := go powerset_out in
  HACK $ fun out => powerset_assemble powerset_graph out (powerset_closures_of out).

Lemma powerset_encode_bound (qs : list N)
  : powerset_encode qs < S (length powerset_subsets).
Proof.
  rewrite powerset_encode_spec.
  destruct (list_index qs powerset_subsets) as [i | ] eqn: H_INDEX; [ | lia].
  obtain BOUND with H_INDEX by list_index_bound. lia.
Qed.

Lemma powerset_transition_bound (q : nat) (c : Sigma)
  : powerset_transition q c < S (length powerset_subsets).
Proof.
  rewrite powerset_transition_unfold. destruct q as [ | i]; [lia | ].
  destruct (L.nth_error powerset_subsets i) as [qs | ] eqn: LOOKUP.
  - rewrite powerset_rows_spec with (qs := qs) by exact LOOKUP. cbn [maybe B.maybe].
    destruct (L.find _ _) as [[c' n] | ] eqn: FIND; cbn [maybe B.maybe snd]; [ | lia].
    obtain [IN _] with FIND by L.find_some. rewrite L.in_map_iff in IN.
    destruct IN as (c'' & EQ & _). inv EQ. eapply powerset_encode_bound.
  - unfold powerset_rows. rewrite L.nth_error_map, LOOKUP. cbn [option_map maybe B.maybe]. lia.
Qed.

Theorem powerset_isTotalDFA
  : isTotalDFA powerset.
Proof.
  assert (FINAL : forall q, forall tag, L.In (q, tag) powerset_finals -> (exists i, exists qs, q = S i /\ i < length powerset_subsets /\ L.nth_error powerset_subsets i = Some qs /\ powerset_tag qs = Some tag)).
  { intros q tag IN. unfold powerset_finals, B.dollar in IN. rewrite L.in_mapMaybe_iff in IN.
    destruct IN as (i & H_IN & OBS). rewrite L.in_seq in H_IN.
    obtain (qs & H_QS & H_BIND) with OBS by bind_Some_inv.
    obtain (tag' & H_TAG & H_RET) with H_BIND by bind_Some_inv.
    inv H_RET. exists i, qs. splits; eauto; lia.
  }
  econs.
  - change (L.In (powerset_encode powerset_start_subset) (L.seq 0 (S (length powerset_subsets)))).
    rewrite L.in_seq. split; [lia | eapply powerset_encode_bound].
  - intros q c _. change (L.In (powerset_transition q c) (L.seq 0 (S (length powerset_subsets)))).
    rewrite L.in_seq. split; [lia | eapply powerset_transition_bound].
  - intros q tag IN. obtain (i & qs & -> & H_BOUND & _) with IN by FINAL.
    change (L.In (S i) (L.seq 0 (S (length powerset_subsets)))). rewrite L.in_seq. lia.
  - intros q tag1 tag2 IN1 IN2.
    obtain (i1 & qs1 & EQ1 & _ & H_QS1 & H_TAG1) with IN1 by FINAL.
    obtain (i2 & qs2 & EQ2 & _ & H_QS2 & H_TAG2) with IN2 by FINAL.
    assert (EQ_i : i1 = i2) by lia. subst i2.
    assert (EQ_qs : qs1 = qs2) by congruence. subst qs2. congruence.
Qed.

Lemma powerset_vertices_closed (q : Q)
  (IN : L.In q M.(eNFA.states))
  : L.In q powerset_vertices.
Proof.
  unfold powerset_vertices. destruct (M.(eNFA.state_hasEqDec) q M.(eNFA.initial)) as [-> | NE].
  - now left.
  - right. eapply L.in_in_remove; [exact NE | exact IN].
Qed.

Lemma powerset_vertex_initial
  : powerset_vertex M.(eNFA.initial) = 0%N.
Proof.
  rewrite powerset_vertex_spec. unfold powerset_vertices. cbn [list_index]. unfold powerset_Q_hasEqDec.
  destruct (M.(eNFA.state_hasEqDec) M.(eNFA.initial) M.(eNFA.initial)) as [_ | NE]; [reflexivity | contradiction].
Qed.

Lemma powerset_vertex_injective (q : Q) (q' : Q)
  (IN : L.In q powerset_vertices)
  (IN' : L.In q' powerset_vertices)
  (EQ : powerset_vertex q = powerset_vertex q')
  : q = q'.
Proof.
  obtain (i & INDEX) with IN by list_index_complete.
  obtain (j & INDEX') with IN' by list_index_complete.
  rewrite !powerset_vertex_spec, INDEX, INDEX' in EQ. apply Nat2N.inj in EQ. subst j.
  obtain DECODE with INDEX by list_index_sound. obtain DECODE' with INDEX' by list_index_sound.
  congruence.
Qed.

Lemma powerset_weak_run (q : Q) (q' : Q) (cs : list Sigma)
  (GOOD : eNFA.isGood M)
  (IN : L.In q M.(eNFA.states))
  (IN' : L.In q' M.(eNFA.states))
  : Digraph.weak_run id powerset_graph (powerset_vertex q) cs (powerset_vertex q') <-> eNFA.reaches M q' cs q.
Proof.
  destruct GOOD as [INITIAL SOURCE ALPHABET TARGET FINALS FUNCTIONAL]. split.
  - rewrite Digraph.weak_run_iff. intros (tr & WALK & <-).
    remember (powerset_vertex q) as i eqn: SOURCE_EQ. revert q IN SOURCE_EQ.
    induction WALK as [ | i j label tr EDGE WALK IH]; intros q IN EQ.
    + cbn [L.map Digraph.spell L.mapMaybe].
      assert (EQ' : q' = q) by now eapply powerset_vertex_injective; eauto using powerset_vertices_closed.
      subst q'. econs 1.
    + rewrite powerset_graph_edge in EDGE. destruct EDGE as (p & p' & EDGE & -> & ->).
      assert (EQ' : p = q) by now eapply powerset_vertex_injective; eauto using powerset_vertices_closed.
      subst p. cbn [L.map Digraph.spell L.mapMaybe fst]. destruct label as [c | ].
      * eapply eNFA.reaches_char; [exact EDGE | ]. eapply IH; eauto.
      * eapply eNFA.reaches_epsilon; [exact EDGE | ]. eapply IH; eauto.
  - intros RUN. induction RUN as [ | p cs s EDGE RUN IH | c p cs s EDGE RUN IH].
    + simpl. reflexivity.
    + eapply Digraph.weak_run_silent_l with (v1 := powerset_vertex p).
      * eapply Digraph.reachable_step with (label := None).
        unfold Digraph.silent. rewrite Digraph.edge_restrict_labels_iff. split; [ | reflexivity].
        rewrite powerset_graph_edge. now exists s, p.
      * eapply IH. eauto.
    + simpl. exists (powerset_vertex p). split.
      * exists (powerset_vertex s), (Some c), (powerset_vertex p). splits; try reflexivity.
        rewrite powerset_graph_edge. now exists s, p.
      * eapply IH. eauto.
Qed.

Lemma powerset_encode_empty
  : powerset_encode [] = 0.
Proof.
  rewrite powerset_encode_spec. destruct (list_index [] powerset_subsets) as [i | ] eqn: INDEX; [ | reflexivity].
  obtain DECODE with INDEX by list_index_sound. obtain IN with DECODE by L.nth_error_In.
  rewrite in_powerset_subsets_iff in IN. destruct IN as [_ EMPTY]. discriminate.
Qed.

Lemma powerset_step_empty (c : Sigma)
  : powerset_step c [] = [].
Proof.
  eapply L.incl_l_nil. intros q IN.
  rewrite Digraph.subset_step_correct in IN; [ | intros p q' []].
  destruct IN as (p & [] & _).
Qed.

Lemma powerset_transition_encode (qs : list N) (c : Sigma)
  (IN : L.In qs (Digraph.enum_vertices powerset_dfa))
  (CHAR : L.In c M.(eNFA.chars))
  : powerset_transition (powerset_encode qs) c = powerset_encode (powerset_step c qs).
Proof.
  destruct qs as [ | q qs].
  - now rewrite powerset_encode_empty, powerset_step_empty, powerset_encode_empty.
  - assert (MEMBER : L.In (q :: qs) powerset_subsets) by now rewrite in_powerset_subsets_iff.
    obtain (i & INDEX) with MEMBER by list_index_complete.
    obtain LOOKUP with INDEX by list_index_sound.
    assert (ENCODE : powerset_encode (q :: qs) = S i).
    { rewrite powerset_encode_spec. now rewrite INDEX. }
    rewrite <- in_powerset_chars_iff in CHAR. rewrite ENCODE, powerset_transition_unfold.
    rewrite powerset_rows_spec with (qs := q :: qs) by exact LOOKUP. cbn [maybe B.maybe].
    rewrite find_key_map with (f := fun c => powerset_encode (powerset_step c (q :: qs))) by exact CHAR.
    reflexivity.
Qed.

Lemma powerset_subset_run (qs : list N) (cs : list Sigma)
  (IN : L.In qs (Digraph.enum_vertices powerset_dfa))
  (CHARS : L.Forall (fun c => L.In c M.(eNFA.chars)) cs)
  : Digraph.run powerset_dfa qs cs (L.fold_left (fun xs => fun c => powerset_step c xs) cs qs).
Proof.
  revert qs IN. induction CHARS as [ | c cs CHAR CHARS IH]; intros qs IN; cbn [L.fold_left].
  - now rewrite Digraph.run_nil_iff.
  - rewrite Digraph.run_cons_iff. exists (powerset_step c qs).
    assert (EDGE : Digraph.edge powerset_dfa qs c (powerset_step c qs)) by now rewrite Digraph.edge_determinize_iff, in_powerset_chars_iff.
    split; [exact EDGE | ]. eapply IH. eapply Digraph.hd_closed. exact EDGE.
Qed.

Corollary powerset_transition_eq
  : powerset.(transition) = powerset_transition.
Proof.
  reflexivity.
Qed.

Lemma powerset_run_encode (qs : list N) (cs : list Sigma)
  (IN : L.In qs (Digraph.enum_vertices powerset_dfa))
  (CHARS : L.Forall (fun c => L.In c M.(eNFA.chars)) cs)
  : run powerset cs (powerset_encode qs) = powerset_encode (L.fold_left (fun xs => fun c => powerset_step c xs) cs qs).
Proof.
  unfold run. rewrite powerset_transition_eq.
  eapply fold_left_homomorphism with (P := fun xs => L.In xs (Digraph.enum_vertices powerset_dfa)) (R := fun c => L.In c M.(eNFA.chars)).
  - intros xs c MEMBER CHAR.
    assert (EDGE : Digraph.edge powerset_dfa xs c (powerset_step c xs)) by now rewrite Digraph.edge_determinize_iff, in_powerset_chars_iff.
    eapply Digraph.hd_closed. exact EDGE.
  - intros xs c MEMBER CHAR. now eapply powerset_transition_encode.
  - exact CHARS.
  - exact IN.
Qed.

Lemma powerset_finals_spec (q : nat) (tag : nat)
  : L.In (q, tag) powerset_finals <-> (exists i, exists qs, q = S i /\ L.nth_error powerset_subsets i = Some qs /\ powerset_tag qs = Some tag).
Proof.
  unfold powerset_finals, B.dollar. rewrite L.in_mapMaybe_iff. split.
  - intros (i & IN & RESULT). obtain (qs & LOOKUP & BIND) with RESULT by bind_Some_inv.
    obtain (tag' & TAG & RET) with BIND by bind_Some_inv. inv RET.
    now exists i, qs.
  - intros (i & qs & -> & LOOKUP & TAG). exists i. split.
    + rewrite L.in_seq. split; [lia | ].
      setoid_rewrite <- L.nth_error_Some. congruence.
    + rewrite LOOKUP. cbn. now rewrite TAG.
Qed.

Lemma powerset_finals_encode (qs : list N) (tag : nat)
  (IN : L.In qs (Digraph.enum_vertices powerset_dfa))
  : L.In (powerset_encode qs, tag) powerset_finals <-> powerset_tag qs = Some tag.
Proof.
  destruct qs as [ | q qs].
  - rewrite powerset_encode_empty, powerset_finals_spec. split.
    + intros (i & xs & EQ & _). discriminate.
    + rewrite powerset_tag_spec. intros ((p & _ & []) & _).
  - assert (MEMBER : L.In (q :: qs) powerset_subsets) by now rewrite in_powerset_subsets_iff.
    obtain (i & INDEX) with MEMBER by list_index_complete.
    obtain LOOKUP with INDEX by list_index_sound.
    rewrite powerset_finals_spec, powerset_encode_spec, INDEX. split.
    + intros (j & xs & EQ & LOOKUP' & TAG). inv EQ. rewrite LOOKUP in LOOKUP'. now inv LOOKUP'.
    + intros TAG. now exists i, (q :: qs).
Qed.

Lemma powerset_reaches_zero (q : nat) (cs : list Sigma)
  (PATH : reaches powerset q cs 0)
  : q = 0.
Proof.
  remember 0 as q0 eqn: ZERO in PATH. revert ZERO.
  induction PATH as [ | c q0 cs PATH IH]; intros ZERO.
  - exact ZERO.
  - subst q0. now eapply IH.
Qed.

Lemma powerset_transition_nonzero (q : nat) (c : Sigma)
  (NONZERO : (powerset_transition q c ≠ 0)%type)
  : L.In c M.(eNFA.chars).
Proof.
  rewrite powerset_transition_unfold in NONZERO. destruct q as [ | i]; [contradiction | ].
  destruct (L.nth_error powerset_subsets i) as [qs | ] eqn: LOOKUP.
  - rewrite powerset_rows_spec with (qs := qs) in NONZERO by exact LOOKUP. cbn [maybe B.maybe] in NONZERO.
    destruct (L.find _ _) as [[c' n] | ] eqn: FIND; cbn [maybe B.maybe] in NONZERO; [ | contradiction].
    obtain [IN MATCH] with FIND by L.find_some. rewrite L.in_map_iff in IN. destruct IN as (c'' & EQ & IN). injection EQ as <- <-.
    cbn [fst] in MATCH. rewrite Prelude.eqb_eq in MATCH. subst c''. now rewrite <- in_powerset_chars_iff.
  - unfold powerset_rows in NONZERO. rewrite L.nth_error_map, LOOKUP in NONZERO. cbn [option_map maybe B.maybe] in NONZERO.
    contradiction.
Qed.

Lemma powerset_reaches_alphabet (q : nat) (cs : list Sigma) (q0 : nat)
  (PATH : reaches powerset q cs q0)
  (NONZERO : (q ≠ 0)%type)
  : L.Forall (fun c => L.In c M.(eNFA.chars)) cs.
Proof.
  induction PATH as [ | c q0 cs PATH IH].
  - econs.
  - econs; [ | exact IH].
    eapply powerset_transition_nonzero with (q := q0). intros ZERO. contradiction NONZERO.
    eapply powerset_reaches_zero with (cs := cs). rewrite powerset_transition_eq in PATH. now rewrite ZERO in PATH.
Qed.

Lemma powerset_accepts_alphabet (cs : list Sigma) (tag : nat)
  (ACCEPTS : accepts powerset cs tag)
  : L.Forall (fun c => L.In c M.(eNFA.chars)) cs.
Proof.
  destruct ACCEPTS as [q PATH FINAL]. change (L.In (q, tag) powerset_finals) in FINAL.
  rewrite powerset_finals_spec in FINAL. destruct FINAL as (i & qs & -> & _).
  eapply powerset_reaches_alphabet; [exact PATH | lia].
Qed.

Lemma powerset_correct_alphabet (cs : list Sigma) (tag : nat)
  (GOOD : eNFA.isGood M)
  (CHARS : L.Forall (fun c => L.In c M.(eNFA.chars)) cs)
  : accepts powerset cs tag <-> (eNFA.accepts M cs tag /\ (forall other, eNFA.accepts M cs other -> tag <= other)).
Proof.
  pose proof GOOD as [INITIAL SOURCE ALPHABET TARGET FINALS FUNCTIONAL].
  pose proof (Digraph.in_enum_vertices_determinize_start id powerset_graph powerset_out powerset_closures powerset_chars (FS.fromList [0%N])) as START.
  change (L.In powerset_start_subset (Digraph.enum_vertices powerset_dfa)) in START.
  obtain RUN with START CHARS by powerset_subset_run.
  set (qs := L.fold_left (fun xs => fun c => powerset_step c xs) cs powerset_start_subset) in *.
  assert (IN : L.In qs (Digraph.enum_vertices powerset_dfa)).
  { destruct RUN as (tr & WALK & _). eapply Digraph.lwalk_target_closed; [exact WALK | exact START]. }
  assert (MEMBER : forall q, L.In q M.(eNFA.states) -> (L.In (powerset_vertex q) qs <-> eNFA.reaches M q cs M.(eNFA.initial))).
  { intros q STATE. pose proof (Digraph.determinize_correct _ _ _ _ _ _ _ _ RUN (powerset_vertex q)) as CORRECT.
    rewrite CORRECT. split.
    - intros (p & SEED & WEAK). rewrite FS.in_fromList_eq_iff in SEED. destruct SEED as [<- | []].
      rewrite <- powerset_vertex_initial, powerset_weak_run in WEAK; eauto.
    - intros PATH. exists 0%N. split.
      + rewrite FS.in_fromList_eq_iff. now left.
      + rewrite <- powerset_vertex_initial, powerset_weak_run; eauto.
  }
  rewrite accepts_output by eapply powerset_isTotalDFA. rewrite output_spec by eapply powerset_isTotalDFA.
  change (L.In (run powerset cs (powerset_encode powerset_start_subset), tag) powerset_finals <-> (eNFA.accepts M cs tag /\ (forall other, eNFA.accepts M cs other -> tag <= other))).
  rewrite powerset_run_encode by eauto.
  change (L.In (powerset_encode qs, tag) powerset_finals <-> (eNFA.accepts M cs tag /\ (forall other, eNFA.accepts M cs other -> tag <= other))).
  rewrite powerset_finals_encode by exact IN. rewrite powerset_tag_spec. split.
  - intros ((q & FINAL & REACH) & LOW). split.
    + exists q; [ | exact FINAL]. rewrite <- MEMBER; eauto.
    + intros other [q' PATH FINAL']. eapply LOW; [exact FINAL' | ]. rewrite MEMBER; eauto.
  - intros [[q PATH FINAL] LOW]. split.
    + exists q. split; [exact FINAL | ]. rewrite MEMBER; eauto.
    + intros q' other FINAL' REACH. eapply LOW. exists q'; [ | exact FINAL'].
      rewrite <- MEMBER; eauto.
Qed.

Theorem powerset_correct (cs : list Sigma) (tag : nat)
  (GOOD : eNFA.isGood M)
  : accepts powerset cs tag <-> (eNFA.accepts M cs tag /\ (forall other, eNFA.accepts M cs other -> tag <= other)).
Proof.
  split.
  - intros ACCEPTS. obtain CHARS with ACCEPTS by powerset_accepts_alphabet.
    rewrite <- powerset_correct_alphabet; eauto.
  - intros [ACCEPTS LOW]. rewrite powerset_correct_alphabet; eauto.
    pose proof GOOD as [_ _ ALPHABET _ _ _]. destruct ACCEPTS as [q PATH FINAL].
    clear LOW FINAL. induction PATH as [ | q1 cs q2 EDGE PATH IH | c q1 cs q2 EDGE PATH IH].
    + econs.
    + exact IH.
    + econs; eauto.
Qed.

Theorem powerset_accepts_exists (cs : list Sigma)
  (GOOD : eNFA.isGood M)
  : (exists tag, accepts powerset cs tag) <-> (exists tag, eNFA.accepts M cs tag).
Proof.
  split.
  - intros (tag & ACCEPT).
    rewrite powerset_correct in ACCEPT by exact GOOD.
    exists tag. tauto.
  - intros (tag & ACCEPT).
    destruct ACCEPT as [q PATH FINAL].
    pose proof GOOD as [INITIAL SOURCE ALPHABET TARGET FINALS FUNCTIONAL].
    assert (CHARS : L.Forall (fun c => L.In c M.(eNFA.chars)) cs).
    { clear FINAL INITIAL.
      induction PATH as [ | q1 cs q2 EDGE PATH IH | c q1 cs q2 EDGE PATH IH].
      - econs.
      - exact IH.
      - econs; eauto.
    }
    pose proof (Digraph.in_enum_vertices_determinize_start id powerset_graph powerset_out powerset_closures powerset_chars (FS.fromList [0%N])) as START.
    change (L.In powerset_start_subset (Digraph.enum_vertices powerset_dfa)) in START.
    obtain RUN with START CHARS by powerset_subset_run.
    set (qs := L.fold_left (fun xs => fun c => powerset_step c xs) cs powerset_start_subset) in *.
    assert (IN : L.In qs (Digraph.enum_vertices powerset_dfa)).
    { destruct RUN as (tr & WALK & _). eapply Digraph.lwalk_target_closed; [exact WALK | exact START]. }
    assert (MEMBER : L.In (powerset_vertex q) qs).
    { pose proof (Digraph.determinize_correct _ _ _ _ _ _ _ _ RUN (powerset_vertex q)) as CORRECT.
      rewrite CORRECT. exists 0%N. split.
      - rewrite FS.in_fromList_eq_iff. now left.
      - rewrite <- powerset_vertex_initial, powerset_weak_run; eauto.
    }
    obtain (tag' & TAG) with FINAL MEMBER by powerset_tag_exists.
    exists tag'.
    rewrite accepts_output, output_spec by eapply powerset_isTotalDFA.
    change (L.In (run powerset cs (powerset_encode powerset_start_subset), tag') powerset_finals).
    rewrite powerset_run_encode by eauto.
    now rewrite powerset_finals_encode.
Qed.

End Powerset_construction.

Section Regex_construction_correctness.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma}.

Definition regex_dfa (e : regex Sigma) : TaggedDFA nat Sigma :=
  powerset (eNFA.thompson e 1).

Corollary regex_dfa_isTotalDFA (e : regex Sigma)
  : isTotalDFA (regex_dfa e).
Proof.
  exact (powerset_isTotalDFA (eNFA.thompson e 1)).
Qed.

Theorem regex_dfa_accepts (e : regex Sigma) (cs : list Sigma)
  : accepts (regex_dfa e) cs 1 <-> Re.in_regex eq cs e.
Proof.
  unfold regex_dfa. rewrite powerset_correct by exact (eNFA.thompson_isGood e 1).
  rewrite eNFA.thompson_accepts. split.
  - intros [[_ IN] _]. exact IN.
  - intros IN. split.
    + now split.
    + intros tag ACCEPT. rewrite eNFA.thompson_accepts in ACCEPT.
      destruct ACCEPT as [<- _]. reflexivity.
Qed.

Corollary powerset_thompson_rules_accepts (rules : list (regex Sigma)) (cs : list Sigma) (i : nat)
  : accepts (powerset (eNFA.thompson_rules rules)) cs (S i) <-> ((exists e, L.nth_error rules i = Some e /\ Re.in_regex eq cs e) /\ (forall j, j < i -> forall e, L.nth_error rules j = Some e -> ~ Re.in_regex eq cs e)).
Proof.
  rewrite powerset_correct by eapply eNFA.thompson_rules_isGood.
  now rewrite <- eNFA.thompson_rules_first_match.
Qed.

Corollary powerset_thompson_rules_output (rules : list (regex Sigma)) (cs : list Sigma) (i : nat)
  : let M := powerset (eNFA.thompson_rules rules) in output M (run M cs M.(start_state)) = Some (S i) <-> ((exists e, L.nth_error rules i = Some e /\ Re.in_regex eq cs e) /\ (forall j, j < i -> forall e, L.nth_error rules j = Some e -> ~ Re.in_regex eq cs e)).
Proof.
  cbn zeta. rewrite <- accepts_output by eapply powerset_isTotalDFA.
  now rewrite <- powerset_thompson_rules_accepts.
Qed.

End Regex_construction_correctness.

Section Dead_state_removal.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma) (alphabet : list Sigma) {Q_isPoset : isPoset Q} {Q_hasOrd : HsOrd Q}.

Let trim_Q_hasEqDec : hasEqDec Q :=
  M.(state_hasEqDec).

#[local] Existing Instance trim_Q_hasEqDec.

Definition reachable_states : list Q :=
  Worklist.ordered_finite_closure M.(states) (fun q => dedup (L.map (M.(transition) q) alphabet)) [M.(start_state)].

Definition trim_predecessor_table (rows : list (Q * list Q)) : fpmap Q (list Q) :=
  FPM.group (L.flat_map (fun row => L.map (fun q => (q, fst row)) (snd row)) rows).

Lemma trim_predecessor_table_spec (rows : list (Q * list Q)) (q : Q) (q' : Q)
  : L.In q' (maybe [] id (FPM.lookup q (trim_predecessor_table rows))) <-> (exists qs, L.In (q', qs) rows /\ L.In q qs).
Proof.
  unfold trim_predecessor_table. rewrite FPM.in_lookup_group, L.in_flat_map. split.
  - intros ([q'' qs] & IN & EDGE). rewrite L.in_map_iff in EDGE.
    destruct EDGE as (q''' & EQ & MEMBER). injection EQ as <- <-. now exists qs.
  - intros (qs & IN & MEMBER). exists (q', qs). split; [exact IN | ].
    rewrite L.in_map_iff. now exists q.
Qed.

Definition trim_predecessors : Q -> list Q :=
  let HACK go := go (trim_predecessor_table (L.map (fun q => (q, dedup (L.map (M.(transition) q) alphabet))) M.(states))) in
  HACK $ fun table => fun q => maybe [] id (FPM.lookup q table).

Definition live_states : list Q :=
  Worklist.ordered_finite_closure M.(states) trim_predecessors (L.map fst M.(tagged_finals)).

Definition trim_states : list Q :=
  let HACK go := go (FS.fromList live_states) reachable_states in
  HACK $ fun live => fun reachable =>
  M.(start_state) :: L.remove trim_Q_hasEqDec M.(start_state) (L.filter (fun q : Q => FS.mem q live) reachable).

Definition trim_encode : Q -> nat :=
  let HACK go := go (FPM.index_map 1 trim_states) in
  HACK $ fun index => fun q => maybe 0 id (FPM.lookup q index).

Lemma trim_encode_spec (q : Q)
  : trim_encode q = maybe 0 S (list_index q trim_states).
Proof.
  unfold trim_encode, B.dollar. rewrite FPM.lookup_index_map.
  rewrite list_index_eq_dec with (EQ_DEC := HsOrd_implies_EqDec Q_hasOrd) (EQ_DEC' := trim_Q_hasEqDec).
  destruct (list_index q trim_states); reflexivity.
Qed.

Definition trim_decode (n : nat) : option Q :=
  match n with
  | O => None
  | S i => L.nth_error trim_states i
  end.

Definition trim_transition : nat -> Sigma -> nat :=
  let HACK go := go trim_states (FS.fromList live_states) trim_encode in
  HACK $ fun qs => fun live => fun number => fun n =>
  match n with
  | O => fun c : Sigma => 0
  | S i =>
    match L.nth_error qs i with
    | None => fun c : Sigma => 0
    | Some q =>
      let next := M.(transition) q in
      fun c : Sigma => let q' := next c in if FS.mem q' live then number q' else 0
    end
  end.

Definition trim_finals : list (nat * nat) :=
  let HACK go := go (FS.fromList trim_states) trim_encode in
  HACK $ fun qs => fun number =>
  L.mapMaybe (fun '(q, tag) => if FS.mem q qs then Some (number q, tag) else None) M.(tagged_finals).

Definition trim_state_sets : list Q * list Q :=
  let HACK go := go (L.map (fun p => (p, dedup (L.map (M.(transition) p) alphabet))) M.(states)) in
  HACK $ fun rows =>
  let index := FPM.of_list rows in
  let predecessors := trim_predecessor_table rows in
  (Worklist.ordered_finite_closure M.(states) (fun q => maybe [] id (FPM.lookup q predecessors)) (L.map fst M.(tagged_finals)), Worklist.ordered_finite_closure M.(states) (fun q => maybe [] id (FPM.lookup q index)) [M.(start_state)]).

Lemma trim_state_sets_spec
  : trim_state_sets = (live_states, reachable_states).
Proof.
  unfold trim_state_sets, live_states, trim_predecessors, reachable_states, B.dollar. f_equal.
  rewrite !Worklist.ordered_finite_closure_eq. eapply finite_closure_next_ext.
  intros q IN r.
  assert (ROW : L.In (q, dedup (L.map (M.(transition) q) alphabet)) (L.map (fun p => (p, dedup (L.map (M.(transition) p) alphabet))) M.(states))).
  { rewrite L.in_map_iff. now exists q. }
  obtain (row & LOOKUP) with ROW by FPM.lookup_of_list_complete.
  obtain MEMBER with LOOKUP by FPM.lookup_of_list_sound.
  rewrite L.in_map_iff in MEMBER. destruct MEMBER as (p & EQ & _).
  injection EQ as <- <-. rewrite LOOKUP. reflexivity.
Qed.

Definition remove_dead_states : TaggedDFA nat Sigma :=
  let '(live, reachable) := trim_state_sets in
  let live_set := FS.fromList live in
  let qs := M.(start_state) :: L.remove trim_Q_hasEqDec M.(start_state) (L.filter (fun q : Q => FS.mem q live_set) reachable) in
  let index := FPM.index_map 1 qs in
  let number := fun q => maybe 0 id (FPM.lookup q index) in
  let qs_set := FS.fromList qs in
  let finals := L.mapMaybe (fun '(q, tag) => if FS.mem q qs_set then Some (number q, tag) else None) M.(tagged_finals) in
  let HACK step := mk nat_hasEqDec (L.seq 1 (length qs)) (number M.(start_state)) step finals in
  HACK $ fun n =>
    match n with
    | 0 => fun c : Sigma => 0
    | S i =>
      match L.nth_error qs i with
      | None => fun c : Sigma => 0
      | Some q =>
        let next := M.(transition) q in
        fun c : Sigma => let q' := next c in if FS.mem q' live_set then number q' else 0
      end
    end.

Corollary remove_dead_states_spec
  : remove_dead_states = mk nat_hasEqDec (L.seq 1 (length trim_states)) (trim_encode M.(start_state)) trim_transition trim_finals.
Proof.
  unfold remove_dead_states. rewrite trim_state_sets_spec. reflexivity.
Qed.

Corollary remove_dead_states_start
  : remove_dead_states.(start_state) = trim_encode M.(start_state).
Proof.
  rewrite remove_dead_states_spec. reflexivity.
Qed.

Corollary remove_dead_states_transition
  : remove_dead_states.(transition) = trim_transition.
Proof.
  rewrite remove_dead_states_spec. reflexivity.
Qed.

Corollary remove_dead_states_finals
  : remove_dead_states.(tagged_finals) = trim_finals.
Proof.
  rewrite remove_dead_states_spec. reflexivity.
Qed.

Definition trim_graph_labels (q : Q) (q' : Q) : list Sigma :=
  if L.in_dec trim_Q_hasEqDec q M.(states) then
    if L.in_dec trim_Q_hasEqDec q' M.(states) then L.filter (fun c : Sigma => @Prelude.eqb Q trim_Q_hasEqDec (M.(transition) q c) q') alphabet else []
  else
    [].

Lemma trim_graph_labels_spec (q : Q) (c : Sigma) (q' : Q)
  : L.In c (trim_graph_labels q q') <-> (L.In q M.(states) /\ L.In q' M.(states) /\ L.In c alphabet /\ M.(transition) q c = q').
Proof.
  unfold trim_graph_labels. destruct (L.in_dec trim_Q_hasEqDec q M.(states)).
  - destruct (L.in_dec trim_Q_hasEqDec q' M.(states)).
    + rewrite L.filter_In, eqb_eq. tauto.
    + simpl. tauto.
  - simpl. tauto.
Qed.

#[refine]
Definition trim_graph : Digraph.FiniteLabeledDigraph.t Q Sigma :=
  {|
    Digraph.FiniteLabeledDigraph.enum_vertices := M.(states);
    Digraph.FiniteLabeledDigraph.labeled_edges := trim_graph_labels;
    Digraph.FiniteLabeledDigraph.vertex_closed := _
  |}.
Proof.
  intros q c q' EDGE. rewrite trim_graph_labels_spec in EDGE. tauto.
Defined.

Corollary trim_graph_edge (q : Q) (c : Sigma) (q' : Q)
  : Digraph.edge trim_graph q c q' <-> (L.In q M.(states) /\ L.In q' M.(states) /\ L.In c alphabet /\ M.(transition) q c = q').
Proof.
  now rewrite <- trim_graph_labels_spec.
Qed.

Lemma trim_graph_run (q : Q) (cs : list Sigma) (q' : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  (IN : L.In q M.(states))
  : Digraph.run trim_graph q cs q' <-> run M cs q = q'.
Proof.
  pose proof TOTAL as [_ TRANSITION _ _]. revert q IN.
  induction cs as [ | c cs IH]; intros q IN.
  - rewrite Digraph.run_nil_iff. reflexivity.
  - rewrite Digraph.run_cons_iff. split.
    + intros (q'' & EDGE & PATH). rewrite trim_graph_edge in EDGE.
      destruct EDGE as (_ & IN' & _ & <-). now eapply IH.
    + intros PATH. exists (M.(transition) q c). split.
      * rewrite trim_graph_edge. splits; eauto.
      * eapply IH; eauto.
Qed.

Lemma reachable_states_graph (q : Q)
  (TOTAL : isTotalDFA M)
  : L.In q reachable_states <-> q ∈ Digraph.reachables_from trim_graph (FS.fromList [M.(start_state)]).
Proof.
  destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL]. unfold reachable_states.
  change (L.In q (Worklist.ordered_finite_closure (Digraph.enum_vertices trim_graph) (fun q : Q => dedup (L.map (M.(transition) q) alphabet)) [M.(start_state)]) <-> q ∈ Digraph.reachables_from trim_graph (FS.fromList [M.(start_state)])).
  eapply Digraph.ordered_reachables_from.
  - intros q' q'' IN. rewrite in_dedup_iff, L.in_map_iff, Digraph.in_underlying_iff.
    split.
    + intros (c & <- & MEMBER). exists c. rewrite trim_graph_edge. splits; eauto.
    + intros (c & EDGE). rewrite trim_graph_edge in EDGE. destruct EDGE as (_ & _ & MEMBER & EQ). now exists c.
  - intros q' [<- | []]. exact START.
Qed.

Lemma reachable_states_closed
  : forall q, L.In q reachable_states -> L.In q M.(states).
Proof.
  intros q IN. unfold reachable_states in IN. rewrite Worklist.ordered_finite_closure_eq in IN.
  now apply finite_closure_in_universe in IN.
Qed.

Lemma reachable_states_start
  (TOTAL : isTotalDFA M)
  : L.In M.(start_state) reachable_states.
Proof.
  destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL].
  unfold reachable_states. rewrite Worklist.ordered_finite_closure_eq.
  eapply finite_closure_contains; [exact START | now left].
Qed.

Lemma reachable_states_transition (q : Q) (c : Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q reachable_states)
  : L.In (M.(transition) q c) reachable_states.
Proof.
  destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL].
  unfold reachable_states in IN |- *. rewrite Worklist.ordered_finite_closure_eq in IN |- *.
  eapply finite_closure_closed with (x := q); [exact IN | rewrite in_dedup_iff; eapply L.in_map, COMPLETE | ].
  eapply TRANSITION. now apply finite_closure_in_universe in IN.
Qed.

Lemma reachable_states_run (q : Q) (cs : list Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q reachable_states)
  : L.In (run M cs q) reachable_states.
Proof.
  revert q IN. induction cs as [ | c cs IH]; intros q IN.
  - exact IN.
  - eapply IH. eapply reachable_states_transition; eauto.
Qed.

Theorem reachable_states_spec (q : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  : L.In q reachable_states <-> (exists cs, run M cs M.(start_state) = q).
Proof.
  rewrite reachable_states_graph by exact TOTAL. rewrite Digraph.reachables_from_correct. split.
  - intros (q' & START & PATH). rewrite FS.in_fromList_eq_iff in START. destruct START as [<- | []].
    rewrite Digraph.reachable_iff_run in PATH. destruct PATH as (cs & PATH). exists cs.
    rewrite <- trim_graph_run; eauto. destruct TOTAL. assumption.
  - intros (cs & PATH). exists M.(start_state). split.
    + rewrite FS.in_fromList_eq_iff. now left.
    + rewrite Digraph.reachable_iff_run. exists cs. rewrite trim_graph_run; eauto. destruct TOTAL. assumption.
Qed.

Lemma live_states_closed (q : Q)
  (IN : L.In q live_states)
  : L.In q M.(states).
Proof.
  unfold live_states in IN. rewrite Worklist.ordered_finite_closure_eq in IN.
  now apply finite_closure_in_universe in IN.
Qed.

Lemma trim_predecessors_spec (p : Q) (q : Q)
  : L.In p (trim_predecessors q) <-> (L.In p M.(states) /\ exists c, L.In c alphabet /\ M.(transition) p c = q).
Proof.
  unfold trim_predecessors, B.dollar. rewrite trim_predecessor_table_spec. split.
  - intros (qs & ROW & MEMBER). rewrite L.in_map_iff in ROW.
    destruct ROW as (p' & EQ & IN). injection EQ as <- <-.
    rewrite in_dedup_iff, L.in_map_iff in MEMBER. destruct MEMBER as (c & EQ & IN_C).
    split; [exact IN | now exists c].
  - intros (IN & c & IN_C & EQ). exists (dedup (L.map (M.(transition) p) alphabet)). split.
    + rewrite L.in_map_iff. now exists p.
    + rewrite in_dedup_iff, L.in_map_iff. now exists c.
Qed.

Lemma live_states_graph (q : Q)
  (TOTAL : isTotalDFA M)
  : L.In q live_states <-> q ∈ Digraph.coreachables_from trim_graph (FS.fromList (L.map fst M.(tagged_finals))).
Proof.
  destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL]. unfold live_states, Digraph.coreachables_from.
  change (L.In q (Worklist.ordered_finite_closure (Digraph.enum_vertices (Digraph.reverse trim_graph)) trim_predecessors (L.map fst M.(tagged_finals))) <-> q ∈ Digraph.reachables_from (Digraph.reverse trim_graph) (FS.fromList (L.map fst M.(tagged_finals)))).
  eapply Digraph.ordered_reachables_from.
  - intros q' q'' IN. rewrite trim_predecessors_spec, Digraph.in_underlying_iff. split.
    + intros (IN' & c & MEMBER & EQ). exists c. rewrite Digraph.edge_reverse_iff, trim_graph_edge. splits; assumption.
    + intros (c & EDGE). rewrite Digraph.edge_reverse_iff, trim_graph_edge in EDGE.
      destruct EDGE as (IN' & _ & MEMBER & EQ). split; [exact IN' | now exists c].
  - intros q' MEMBER. rewrite L.in_map_iff in MEMBER. destruct MEMBER as ([q'' tag] & EQ & FINAL).
    simpl in EQ. subst q''. eapply FINALS. exact FINAL.
Qed.

Lemma live_states_predecessor (q : Q) (c : Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q M.(states))
  (LIVE : L.In (M.(transition) q c) live_states)
  : L.In q live_states.
Proof.
  unfold live_states in LIVE |- *. rewrite Worklist.ordered_finite_closure_eq in LIVE |- *.
  eapply finite_closure_closed with (x := M.(transition) q c); [exact LIVE | | exact IN].
  rewrite trim_predecessors_spec. split; [exact IN | now exists c].
Qed.

Theorem live_states_spec (q : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q M.(states))
  : L.In q live_states <-> (exists cs, exists tag, output M (run M cs q) = Some tag).
Proof.
  rewrite live_states_graph by exact TOTAL. rewrite Digraph.coreachables_from_correct. split.
  - intros (q' & FINAL & PATH). rewrite FS.in_fromList_eq_iff, L.in_map_iff in FINAL.
    destruct FINAL as ([q'' tag] & EQ & FINAL). simpl in EQ. subst q''.
    rewrite Digraph.reachable_iff_run in PATH. destruct PATH as (cs & PATH).
    rewrite trim_graph_run in PATH by assumption. exists cs, tag. rewrite PATH, output_spec by exact TOTAL. exact FINAL.
  - intros (cs & tag & FINAL). rewrite output_spec in FINAL by exact TOTAL.
    exists (run M cs q). split.
    + rewrite FS.in_fromList_eq_iff, L.in_map_iff. now exists (run M cs q, tag).
    + rewrite Digraph.reachable_iff_run. exists cs. rewrite trim_graph_run by assumption. reflexivity.
Qed.

Lemma trim_states_spec (q : Q)
  : L.In q trim_states <-> (q = M.(start_state) \/ (L.In q reachable_states /\ L.In q live_states)).
Proof.
  unfold trim_states. cbv beta zeta delta [B.dollar]. simpl. rewrite L.in_remove_iff, L.filter_In, FS.mem_eq_spec, FS.in_fromList_eq_iff. split.
  - intros [EQ | ((REACH & LIVE) & NE)]; [now left | right].
    now split.
  - intros [EQ | (REACH & LIVE)]; [now left | ].
    destruct (trim_Q_hasEqDec q M.(start_state)) as [EQ | NE]; [now left | right].
    splits; assumption.
Qed.

Lemma trim_states_NoDup
  : L.NoDup trim_states.
Proof.
  unfold trim_states. cbv beta zeta delta [B.dollar]. econs.
  - eapply L.remove_In.
  - assert (NO_DUP : L.NoDup (L.filter (fun q : Q => FS.mem q (FS.fromList live_states)) reachable_states)).
    { eapply L.NoDup_filter. unfold reachable_states. rewrite Worklist.ordered_finite_closure_eq. eapply finite_closure_NoDup. }
    induction NO_DUP as [ | q qs NOT_IN NO_DUP IH]; simpl.
    + econs.
    + destruct (trim_Q_hasEqDec M.(start_state) q); [exact IH | ].
      econs; [ | exact IH]. intros IN. contradiction NOT_IN. eapply L.in_remove. exact IN.
Qed.

Lemma trim_states_reachable (q : Q)
  (TOTAL : isTotalDFA M)
  (IN : L.In q trim_states)
  : L.In q reachable_states.
Proof.
  rewrite trim_states_spec in IN. destruct IN as [-> | (REACH & LIVE)].
  - now eapply reachable_states_start.
  - exact REACH.
Qed.

Corollary trim_states_closed (q : Q)
  (TOTAL : isTotalDFA M)
  (IN : L.In q trim_states)
  : L.In q M.(states).
Proof.
  eapply reachable_states_closed. eapply trim_states_reachable; eauto.
Qed.

Lemma trim_decode_encode (q : Q)
  (IN : L.In q trim_states)
  : trim_decode (trim_encode q) = Some q.
Proof.
  obtain (i & INDEX) with IN by list_index_complete.
  rewrite trim_encode_spec, INDEX. simpl. now eapply list_index_sound.
Qed.

Lemma trim_encode_range (q : Q)
  (IN : L.In q trim_states)
  : L.In (trim_encode q) (L.seq 1 (length trim_states)).
Proof.
  obtain (i & INDEX) with IN by list_index_complete. obtain BOUND with INDEX by list_index_bound.
  rewrite trim_encode_spec, INDEX.
  change (L.In (S i) (L.seq 1 (length trim_states))). rewrite L.in_seq. lia.
Qed.

Lemma trim_decode_spec (n : nat) (q : Q)
  : trim_decode n = Some q <-> (L.In q trim_states /\ trim_encode q = n).
Proof.
  destruct n as [ | i]; split.
  - discriminate.
  - intros [IN EQ]. obtain DECODE with IN by trim_decode_encode. rewrite EQ in DECODE. discriminate.
  - intros INDEX. change (L.nth_error trim_states i = Some q) in INDEX.
    split; [eauto using L.nth_error_In | ].
    pose proof trim_states_NoDup as NO_DUP. obtain INDEX' with NO_DUP INDEX by list_index_of_nth_error.
    now rewrite trim_encode_spec, INDEX'.
  - intros [IN <-]. now eapply trim_decode_encode.
Qed.

Lemma trim_decode_range (n : nat)
  : L.In n (L.seq 1 (length trim_states)) <-> (exists q, trim_decode n = Some q).
Proof.
  rewrite L.in_seq. destruct n as [ | i]; split.
  - lia.
  - intros (q & DECODE). discriminate.
  - intros BOUND. destruct (L.nth_error trim_states i) as [q | ] eqn: INDEX.
    + now exists q.
    + rewrite L.nth_error_None in INDEX. lia.
  - intros (q & INDEX). change (L.nth_error trim_states i = Some q) in INDEX.
    assert (RANGE : i < length trim_states).
    { rewrite <- L.nth_error_Some. congruence. }
    lia.
Qed.

Lemma trim_encode_zero (q : Q)
  : trim_encode q = 0 <-> ~ L.In q trim_states.
Proof.
  split.
  - intros EQ IN. obtain DECODE with IN by trim_decode_encode. rewrite EQ in DECODE. discriminate.
  - intros NOT_IN. rewrite trim_encode_spec.
    destruct (list_index q trim_states) as [i | ] eqn: INDEX; [ | reflexivity].
    contradiction NOT_IN. eapply L.nth_error_In. eapply list_index_sound. exact INDEX.
Qed.

Lemma trim_transition_decode (n : nat) (c : Sigma)
  : trim_transition n c = maybe 0 (fun q => if L.in_dec trim_Q_hasEqDec (M.(transition) q c) live_states then trim_encode (M.(transition) q c) else 0) (trim_decode n).
Proof.
  destruct n as [ | i]; [reflexivity | ].
  unfold trim_transition, trim_decode, B.dollar. simpl.
  destruct (L.nth_error trim_states i) as [q | ]; simpl; [ | reflexivity].
  destruct (L.in_dec trim_Q_hasEqDec (M.(transition) q c) live_states) as [LIVE | DEAD].
  - assert (MEM : FS.mem (M.(transition) q c) (FS.fromList live_states) = true) by now rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff.
    now rewrite MEM.
  - destruct (FS.mem (M.(transition) q c) (FS.fromList live_states)) eqn: MEM; [ | reflexivity].
    rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff in MEM. contradiction.
Qed.

Corollary trim_transition_encode (q : Q) (c : Sigma)
  (IN : L.In q trim_states)
  : trim_transition (trim_encode q) c = if L.in_dec trim_Q_hasEqDec (M.(transition) q c) live_states then trim_encode (M.(transition) q c) else 0.
Proof.
  rewrite trim_transition_decode, trim_decode_encode by exact IN. reflexivity.
Qed.

Lemma trim_finals_spec (n : nat) (tag : nat)
  : L.In (n, tag) trim_finals <-> (exists q, trim_decode n = Some q /\ L.In (q, tag) M.(tagged_finals)).
Proof.
  unfold trim_finals. cbv beta zeta delta [B.dollar]. rewrite L.in_mapMaybe_iff. split.
  - intros ([q tag'] & IN & EQ). destruct (FS.mem q (FS.fromList trim_states)) eqn: IN_Q; inv EQ.
    rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff in IN_Q.
    exists q. split; [now eapply trim_decode_encode | exact IN].
  - intros (q & DECODE & FINAL). rewrite trim_decode_spec in DECODE. destruct DECODE as [IN EQ].
    exists (q, tag). split; [exact FINAL | ].
    assert (MEM : FS.mem q (FS.fromList trim_states) = true) by now rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff.
    now rewrite MEM, EQ.
Qed.

Theorem remove_dead_states_isPartialDFA
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  : isPartialDFA remove_dead_states 0.
Proof.
  rewrite remove_dead_states_spec.
  econs; simpl.
  - rewrite L.in_seq. lia.
  - eapply trim_encode_range. rewrite trim_states_spec. now left.
  - intros n c IN. obtain (q & DECODE) with IN by trim_decode_range.
    rewrite trim_transition_decode, DECODE. simpl.
    destruct (L.in_dec trim_Q_hasEqDec (M.(transition) q c) live_states) as [LIVE | DEAD]; [left | now right].
    eapply trim_encode_range. rewrite trim_states_spec. right. split; [ | exact LIVE].
    eapply reachable_states_transition; [exact TOTAL | exact COMPLETE | ].
    rewrite trim_decode_spec in DECODE. eapply trim_states_reachable; [exact TOTAL | tauto].
  - intros c. reflexivity.
  - intros n tag FINAL. rewrite trim_finals_spec in FINAL. destruct FINAL as (q & DECODE & FINAL).
    setoid_rewrite trim_decode_range. now exists q.
  - intros n tag1 tag2 FINAL1 FINAL2. rewrite trim_finals_spec in FINAL1, FINAL2.
    destruct FINAL1 as (q1 & DECODE1 & FINAL1), FINAL2 as (q2 & DECODE2 & FINAL2).
    assert (EQ : q1 = q2) by congruence. subst q2.
    destruct TOTAL as [START TRANSITION FINALS FUNCTIONAL]. eauto.
Qed.

Lemma live_states_run_predecessor (q : Q) (cs : list Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q M.(states))
  (LIVE : L.In (run M cs q) live_states)
  : L.In q live_states.
Proof.
  rewrite live_states_spec in LIVE by eauto using run_closed.
  destruct LIVE as (cs' & tag & FINAL). rewrite live_states_spec by assumption.
  exists (cs ++ cs'), tag. now rewrite run_app.
Qed.

Lemma trim_states_transition (q : Q) (c : Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q trim_states)
  (LIVE : L.In (M.(transition) q c) live_states)
  : L.In (M.(transition) q c) trim_states.
Proof.
  rewrite trim_states_spec. right. split; [ | exact LIVE].
  eapply reachable_states_transition; eauto using trim_states_reachable.
Qed.

Definition trim_reachable_graph : Digraph.FiniteLabeledDigraph.t Q Sigma :=
  Digraph.induced (fun q : Q => FS.mem q (FS.fromList reachable_states)) trim_graph.

Definition trim_live_graph : Digraph.FiniteLabeledDigraph.t Q Sigma :=
  Digraph.induced (fun q : Q => FS.mem q (FS.fromList live_states)) trim_reachable_graph.

Lemma trim_live_graph_run (q : Q) (cs : list Sigma) (q' : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  (REACH : L.In q reachable_states)
  (LIVE : L.In q' live_states)
  : Digraph.run trim_live_graph q cs q' <-> Digraph.run trim_graph q cs q'.
Proof.
  unfold trim_live_graph. rewrite Digraph.run_induced_of_backward_closed.
  - unfold trim_reachable_graph. eapply Digraph.run_induced_of_forward_closed.
    + intros q'' c q''' MEMBER EDGE. rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff in MEMBER |- *.
      rewrite trim_graph_edge in EDGE. destruct EDGE as (_ & _ & _ & <-).
      eapply reachable_states_transition; eauto.
    + now rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff.
  - intros q'' c q''' MEMBER EDGE. rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff in MEMBER |- *.
    unfold trim_reachable_graph in EDGE. rewrite Digraph.edge_induced_iff in EDGE.
    destruct EDGE as [EDGE _]. rewrite trim_graph_edge in EDGE. destruct EDGE as (IN & _ & _ & <-).
    eapply live_states_predecessor; eauto.
  - now rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff.
Qed.

Lemma trim_live_graph_homomorphism
  : LabeledTransition.isHomomorphism (Digraph.edge trim_live_graph) (edge remove_dead_states) trim_encode.
Proof.
  intros q c q' EDGE. unfold trim_live_graph, trim_reachable_graph in EDGE.
  rewrite !Digraph.edge_induced_iff in EDGE.
  destruct EDGE as ((EDGE & REACH & REACH') & LIVE & LIVE').
  rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff in REACH, REACH', LIVE, LIVE'.
  rewrite trim_graph_edge in EDGE. destruct EDGE as (_ & _ & _ & <-).
  assert (IN : L.In q trim_states) by now rewrite trim_states_spec; right.
  unfold edge. rewrite remove_dead_states_transition, trim_transition_encode by exact IN.
  destruct (L.in_dec trim_Q_hasEqDec (M.(transition) q c) live_states); [reflexivity | contradiction].
Qed.

Lemma trim_run_live (q : Q) (cs : list Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q trim_states)
  (LIVE : L.In (run M cs q) live_states)
  : run remove_dead_states cs (trim_encode q) = trim_encode (run M cs q).
Proof.
  rewrite <- reaches_run, reaches_iff_run.
  eapply LabeledTransition.homomorphism_run; [exact trim_live_graph_homomorphism | ].
  rewrite <- Digraph.run_iff_relational, trim_live_graph_run by eauto using trim_states_reachable.
  rewrite trim_graph_run by eauto using trim_states_closed. reflexivity.
Qed.

Lemma trim_run_failure (cs : list Sigma)
  : run remove_dead_states cs 0 = 0.
Proof.
  induction cs as [ | c cs IH].
  - reflexivity.
  - change (run remove_dead_states cs (remove_dead_states.(transition) 0 c) = 0).
    rewrite remove_dead_states_transition. exact IH.
Qed.

Lemma trim_run_sound (q : Q) (cs : list Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q trim_states)
  (SUCCESS : run remove_dead_states cs (trim_encode q) ≠ 0)
  : L.In (run M cs q) trim_states /\ run remove_dead_states cs (trim_encode q) = trim_encode (run M cs q).
Proof.
  revert q IN SUCCESS. induction cs as [ | c cs IH]; intros q IN SUCCESS.
  - split; [exact IN | reflexivity].
  - change ((run remove_dead_states cs (remove_dead_states.(transition) (trim_encode q) c) ≠ 0)%type) in SUCCESS.
    change (L.In (run M cs (M.(transition) q c)) trim_states /\ run remove_dead_states cs (remove_dead_states.(transition) (trim_encode q) c) = trim_encode (run M cs (M.(transition) q c))).
    rewrite remove_dead_states_transition in SUCCESS |- *.
    rewrite trim_transition_encode in SUCCESS |- * by exact IN.
    destruct (L.in_dec trim_Q_hasEqDec (M.(transition) q c) live_states) as [LIVE | DEAD].
    + eapply IH; [ | exact SUCCESS]. eapply trim_states_transition; eauto.
    + now rewrite trim_run_failure in SUCCESS.
Qed.

Theorem remove_dead_states_accepts (cs : list Sigma) (tag : nat)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  : accepts remove_dead_states cs tag <-> accepts M cs tag.
Proof.
  pose proof TOTAL as [_ _ FINALS _].
  assert (START : L.In M.(start_state) trim_states) by now rewrite trim_states_spec; left.
  split.
  - intros [n PATH FINAL]. rewrite reaches_run in PATH. rewrite remove_dead_states_finals, trim_finals_spec in FINAL.
    destruct FINAL as (q & DECODE & FINAL).
    rewrite remove_dead_states_start in PATH.
    assert (SUCCESS : (run remove_dead_states cs (trim_encode M.(start_state)) ≠ 0)%type).
    { rewrite PATH. intros EQ. rewrite EQ in DECODE. discriminate. }
    obtain (IN & RUN) with TOTAL COMPLETE START SUCCESS by trim_run_sound.
    rewrite RUN in PATH. rewrite <- PATH, trim_decode_encode in DECODE by exact IN. inv DECODE.
    exists (run M cs M.(start_state)); [now rewrite reaches_run | exact FINAL].
  - intros [q PATH FINAL]. rewrite reaches_run in PATH.
    assert (LIVE : L.In q live_states).
    { unfold live_states. rewrite Worklist.ordered_finite_closure_eq.
      eapply finite_closure_contains; [eauto | ].
      rewrite L.in_map_iff. now exists (q, tag).
    }
    assert (IN : L.In q trim_states).
    { rewrite trim_states_spec. right. split; [ | exact LIVE].
      rewrite reachable_states_spec by eauto. now exists cs.
    }
    exists (trim_encode q).
    + rewrite reaches_run, remove_dead_states_start.
      assert (LIVE' : L.In (run M cs M.(start_state)) live_states) by now rewrite PATH.
      rewrite trim_run_live by eauto. now rewrite PATH.
    + rewrite remove_dead_states_finals, trim_finals_spec. exists q. split; [now eapply trim_decode_encode | exact FINAL].
Qed.

End Dead_state_removal.

Section Hopcroft_minimization.

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma) (alphabet : list Sigma) {Q_isPoset : isPoset Q} {Q_hasOrd : HsOrd Q}.

Let hopcroft_Q_hasEqDec : hasEqDec Q :=
  M.(state_hasEqDec).

#[local] Existing Instance hopcroft_Q_hasEqDec.

Fixpoint hopcroft_insert_tag (tag_of : Q -> option nat) (tag : option nat) (q : Q) (blocks : list (list Q)) : list (list Q) :=
  match blocks with
  | [] => [[q]]
  | [] :: rest => hopcroft_insert_tag tag_of tag q rest
  | (p :: ps) :: rest =>
    if Prelude.eqb tag (tag_of p) then
      (q :: p :: ps) :: rest
    else
      (p :: ps) :: hopcroft_insert_tag tag_of tag q rest
  end.

Definition hopcroft_insert (q : Q) : list (list Q) -> list (list Q) :=
  hopcroft_insert_tag (output M) (output M q) q.

Lemma hopcroft_insert_tag_spec (tag_of : Q -> option nat) (q : Q) (blocks : list (list Q))
  (TAGS : forall q' : Q, tag_of q' = output M q')
  : hopcroft_insert_tag tag_of (tag_of q) q blocks = hopcroft_insert q blocks.
Proof.
  unfold hopcroft_insert. rewrite TAGS with (q' := q).
  induction blocks as [ | [ | q' qs] blocks IH]; simpl.
  - reflexivity.
  - exact IH.
  - now rewrite TAGS, IH.
Qed.

Definition hopcroft_initial : list (list Q) :=
  L.fold_right hopcroft_insert [] (reachable_states M alphabet).

Definition hopcroft_cached_output : Q -> option nat :=
  let HACK go := go (FPM.of_list M.(tagged_finals)) in
  HACK $ fun tags => fun q => FPM.lookup q tags.

Lemma hopcroft_cached_output_spec (q : Q)
  : hopcroft_cached_output q = output M q.
Proof.
  unfold hopcroft_cached_output, output, B.dollar.
  induction M.(tagged_finals) as [ | [q' tag] finals IH]; simpl.
  - eapply FPM.lookup_empty.
  - destruct (Prelude.eqb q' q) eqn: EQ.
    + rewrite Prelude.eqb_eq in EQ. subst q'. eapply FPM.lookup_insert_eq.
    + rewrite Prelude.eqb_neq in EQ. rewrite FPM.lookup_insert_ne_eq by congruence. exact IH.
Qed.

Lemma hopcroft_cached_initial_spec (vertices : list Q)
  : L.fold_right (fun q => hopcroft_insert_tag hopcroft_cached_output (hopcroft_cached_output q) q) [] vertices = L.fold_right hopcroft_insert [] vertices.
Proof.
  generalize hopcroft_cached_output_spec. generalize hopcroft_cached_output as tag_of.
  intros tag_of TAGS. induction vertices as [ | q vertices IH]; simpl.
  - reflexivity.
  - rewrite hopcroft_insert_tag_spec by exact TAGS. now rewrite IH.
Qed.

Definition hopcroft_schedule (block : list Q) (left : list Q) (right : list Q) (pending : list (list Q)) : list (list Q) :=
  if L.existsb (Prelude.eqb block) pending then
    left :: right :: L.remove (list_hasEqDec hopcroft_Q_hasEqDec) block pending
  else
    (if Nat.leb (length left) (length right) then left else right) :: pending.

Fixpoint hopcroft_refine (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q)) : list (list Q) * list (list Q) :=
  match blocks with
  | [] => ([], pending)
  | block :: rest =>
    let left := L.filter test block in
    let right := L.filter (fun q => negb (test q)) block in
    if nonempty left && nonempty right then
      let '(blocks', pending') := hopcroft_refine test rest (hopcroft_schedule block left right pending) in
      (left :: right :: blocks', pending')
    else
      let '(blocks', pending') := hopcroft_refine test rest pending in
      (block :: blocks', pending')
  end.

Definition hopcroft_round (splitter : list Q) : list (list Q) * list (list Q) -> list (list Q) * list (list Q) :=
  L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) alphabet.

Fixpoint hopcroft_loop (fuel : nat) (state : list (list Q) * list (list Q)) : list (list Q) * list (list Q) :=
  match fuel, snd state with
  | O, _ => state
  | _, [] => state
  | S fuel', splitter :: pending => hopcroft_loop fuel' (hopcroft_round splitter (fst state, pending))
  end.

Definition hopcroft_vertex (vertices : list Q) (q : Q) : option N :=
  option_map N.of_nat (list_index q vertices).

Lemma hopcroft_vertex_sound (vertices : list Q) (q : Q) (i : N)
  (INDEX : hopcroft_vertex vertices q = Some i)
  : L.nth_error vertices (N.to_nat i) = Some q.
Proof.
  unfold hopcroft_vertex in INDEX. destruct (list_index q vertices) as [i' | ] eqn: INDEX'; simpl in INDEX; inv INDEX.
  rewrite Nat2N.id. now eapply list_index_sound.
Qed.

Lemma hopcroft_vertex_complete (vertices : list Q) (q : Q)
  (IN : L.In q vertices)
  : exists i : N, hopcroft_vertex vertices q = Some i.
Proof.
  obtain (i & INDEX) with IN by list_index_complete.
  exists (N.of_nat i). unfold hopcroft_vertex. now rewrite INDEX.
Qed.

Definition hopcroft_cache_facts (vertices : list Q) : Sigma -> list (N * N) :=
  let HACK go := go (BinaryNumbering.index_map 0%N vertices) (L.map (fun iq => (N.of_nat (fst iq), snd iq)) (L.combine (L.seq 0 (length vertices)) vertices)) in
  HACK $ fun index => fun sources => fun c =>
  L.mapMaybe (fun iq => fmap (fun j => (j, fst iq)) (FPM.lookup (M.(transition) (snd iq) c) index)) sources.

Definition hopcroft_cache (vertices : list Q) : Sigma -> fpmap N (fset N) * fset N :=
  let HACK go := go (hopcroft_cache_facts vertices) in
  HACK $ fun facts_of => fun c =>
  let facts := facts_of c in
  (FPM.fromList facts, FS.fromList (L.map snd facts)).

Definition hopcroft_preimage (vertices : list Q) (table : fpmap N (fset N)) : list Q -> fset N :=
  L.fold_right (fun q => fun predecessors => maybe predecessors (fun j => FS.union (FPM.lookup_set table j) predecessors) (hopcroft_vertex vertices q)) FS.empty.

Definition hopcroft_cached_test (vertices : list Q) (c : Sigma) (cache : fpmap N (fset N) * fset N) (splitter : list Q) : Q -> bool :=
  let HACK go := go (hopcroft_preimage vertices (fst cache) splitter) in
  HACK $ fun predecessors => fun q =>
  match hopcroft_vertex vertices q with
  | Some i => if FS.mem i (snd cache) then FS.mem i predecessors else L.existsb (Prelude.eqb (M.(transition) q c)) splitter
  | None => L.existsb (Prelude.eqb (M.(transition) q c)) splitter
  end.

Lemma hopcroft_cache_facts_spec (vertices : list Q) (c : Sigma) (q : Q) (i : N) (j : N)
  (INDEX : hopcroft_vertex vertices q = Some i)
  : L.In (j, i) (hopcroft_cache_facts vertices c) <-> hopcroft_vertex vertices (M.(transition) q c) = Some j.
Proof.
  unfold hopcroft_cache_facts, B.dollar. rewrite L.in_mapMaybe_iff. split.
  - intros ([i' q'] & IN & OBS). rewrite L.in_map_iff in IN.
    destruct IN as ([i'' q''] & EQ & IN). simpl in EQ. injection EQ as <- <-. rewrite in_combine_seq in IN.
    simpl in OBS. rewrite BinaryNumbering.lookup_index_map in OBS.
    rewrite list_index_eq_dec with (EQ_DEC := HsOrd_implies_EqDec Q_hasOrd) (EQ_DEC' := hopcroft_Q_hasEqDec) in OBS.
    change (fmap (fun j' => (j', N.of_nat i'')) (hopcroft_vertex vertices (M.(transition) q'' c)) = Some (j, i)) in OBS.
    destruct (hopcroft_vertex vertices (M.(transition) q'' c)) as [j' | ] eqn: NEXT; inv OBS.
    obtain DECODE with INDEX by hopcroft_vertex_sound. rewrite Nat2N.id in DECODE.
    assert (EQ : q = q'') by congruence. now subst q''.
  - intros NEXT. exists (i, q). split.
    + rewrite L.in_map_iff. exists (N.to_nat i, q). split.
      * simpl. now rewrite N2Nat.id.
      * rewrite in_combine_seq. now eapply hopcroft_vertex_sound.
    + simpl. rewrite BinaryNumbering.lookup_index_map.
      rewrite list_index_eq_dec with (EQ_DEC := HsOrd_implies_EqDec Q_hasOrd) (EQ_DEC' := hopcroft_Q_hasEqDec).
      change (fmap (fun j' => (j', i)) (hopcroft_vertex vertices (M.(transition) q c)) = Some (j, i)).
      now rewrite NEXT.
Qed.

Lemma hopcroft_preimage_spec (vertices : list Q) (table : fpmap N (fset N)) (splitter : list Q) (i : N)
  : L.In i (FSet.data (hopcroft_preimage vertices table splitter)) <-> (exists q, L.In q splitter /\ exists j, hopcroft_vertex vertices q = Some j /\ L.In i (FSet.data (FPM.lookup_set table j))).
Proof.
  unfold hopcroft_preimage, B.dollar. induction splitter as [ | q splitter IH]; cbn [L.fold_right].
  - rewrite FS.in_empty_eq_iff. split; [intros [] | intros (r & [] & _)].
  - destruct (hopcroft_vertex vertices q) as [j | ] eqn: INDEX; cbn [maybe B.maybe].
    + rewrite FS.in_union_eq_iff, IH. split.
      * intros [IN | (r & IN & k & NEXT & IN_K)].
        { exists q. split; [now left | now exists j]. }
        { exists r. split; [now right | now exists k]. }
      * intros (r & [<- | IN] & k & NEXT & IN_K).
        { rewrite INDEX in NEXT. inv NEXT. now left. }
        { right. exists r. split; [exact IN | now exists k]. }
    + rewrite IH. split.
      * intros (r & IN & k & NEXT & IN_K). exists r. split; [now right | now exists k].
      * intros (r & [<- | IN] & k & NEXT & IN_K); [congruence | ].
        exists r. split; [exact IN | now exists k].
Qed.

Lemma hopcroft_cached_test_spec (vertices : list Q) (c : Sigma) (splitter : list Q) (q : Q)
  : hopcroft_cached_test vertices c (hopcroft_cache vertices c) splitter q = L.existsb (Prelude.eqb (M.(transition) q c)) splitter.
Proof.
  unfold hopcroft_cached_test, hopcroft_cache, B.dollar. cbn [fst snd].
  destruct (hopcroft_vertex vertices q) as [i | ] eqn: INDEX; [ | reflexivity].
  destruct (FS.mem i (FS.fromList (L.map snd (hopcroft_cache_facts vertices c)))) eqn: SAFE; [ | reflexivity].
  rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff, L.in_map_iff in SAFE.
  destruct SAFE as ([j k] & EQ & FACT). simpl in EQ. subst k.
  rewrite hopcroft_cache_facts_spec with (q := q) in FACT by exact INDEX.
  eapply Bool.eq_true_iff_eq. rewrite FS.mem_eq_spec, hopcroft_preimage_spec, L.existsb_exists. split.
  - intros (r & IN & k & TARGET & MEMBER).
    rewrite FPM.fromList_correct_eq, hopcroft_cache_facts_spec with (q := q) in MEMBER by exact INDEX.
    obtain DECODE with TARGET by hopcroft_vertex_sound. obtain DECODE' with MEMBER by hopcroft_vertex_sound.
    exists r. split; [exact IN | ]. rewrite Prelude.eqb_eq. congruence.
  - intros (r & IN & EQ). rewrite Prelude.eqb_eq in EQ. subst r.
    exists (M.(transition) q c). split; [exact IN | ]. exists j. split; [exact FACT | ].
    now rewrite FPM.fromList_correct_eq, hopcroft_cache_facts_spec with (q := q) by exact INDEX.
Qed.

Let hopcroft_numbered_hasEqDec : hasEqDec (option N * Q) :=
  pair_hasEqdec (option_hasEqDec N.eq_dec) hopcroft_Q_hasEqDec.

Definition hopcroft_mark (vertices : list Q) (q : Q) : option N * Q :=
  (hopcroft_vertex vertices q, q).

Definition hopcroft_indexed_mark (vertices : list Q) : Q -> option N * Q :=
  let HACK go := go (BinaryNumbering.index_map 0%N vertices) in
  HACK $ fun index => fun q => (FPM.lookup q index, q).

Lemma hopcroft_indexed_mark_blocks (vertices : list Q) (blocks : list (list Q))
  : L.map (L.map (hopcroft_indexed_mark vertices)) blocks = L.map (L.map (hopcroft_mark vertices)) blocks.
Proof.
  eapply L.map_ext. intros block. eapply L.map_ext. intros q.
  unfold hopcroft_indexed_mark, hopcroft_mark, hopcroft_vertex, B.dollar. rewrite BinaryNumbering.lookup_index_map.
  rewrite list_index_eq_dec with (EQ_DEC := HsOrd_implies_EqDec Q_hasOrd) (EQ_DEC' := hopcroft_Q_hasEqDec).
  now destruct (list_index q vertices).
Qed.

Definition hopcroft_mark_state (vertices : list Q) (state : list (list Q) * list (list Q)) : list (list (option N * Q)) * list (list (option N * Q)) :=
  (L.map (L.map (hopcroft_mark vertices)) (fst state), L.map (L.map (hopcroft_mark vertices)) (snd state)).

Definition hopcroft_unmark_state (state : list (list (option N * Q)) * list (list (option N * Q))) : list (list Q) * list (list Q) :=
  (L.map (L.map snd) (fst state), L.map (L.map snd) (snd state)).

Definition hopcroft_numbered_schedule (block : list (option N * Q)) (left : list (option N * Q)) (right : list (option N * Q)) (pending : list (list (option N * Q))) : list (list (option N * Q)) :=
  if L.existsb (@Prelude.eqb _ (list_hasEqDec hopcroft_numbered_hasEqDec) block) pending then
    left :: right :: L.remove (list_hasEqDec hopcroft_numbered_hasEqDec) block pending
  else
    (if Nat.leb (length left) (length right) then left else right) :: pending.

Fixpoint hopcroft_numbered_refine (test : (option N * Q) -> bool) (blocks : list (list (option N * Q))) (pending : list (list (option N * Q))) : list (list (option N * Q)) * list (list (option N * Q)) :=
  match blocks with
  | [] => ([], pending)
  | block :: rest =>
    let '(left', right') := L.partition test block in
    if nonempty left' && nonempty right' then
      let '(blocks', pending') := hopcroft_numbered_refine test rest (hopcroft_numbered_schedule block left' right' pending) in
      (left' :: right' :: blocks', pending')
    else
      let '(blocks', pending') := hopcroft_numbered_refine test rest pending in
      (block :: blocks', pending')
  end.

Definition hopcroft_numbered_preimage (table : fpmap N (fset N)) : list (option N * Q) -> fset N :=
  L.fold_right (fun iq => fun predecessors => maybe predecessors (fun j => FS.union (FPM.lookup_set table j) predecessors) (fst iq)) FS.empty.

Definition hopcroft_numbered_test_preimage (c : Sigma) (cache : fpmap N (fset N) * fset N) (splitter : list (option N * Q)) (predecessors : fset N) (iq : option N * Q) : bool :=
  match fst iq with
  | Some i => if FS.mem i (snd cache) then FS.mem i predecessors else L.existsb (fun r => Prelude.eqb (M.(transition) (snd iq) c) (snd r)) splitter
  | None => L.existsb (fun r => Prelude.eqb (M.(transition) (snd iq) c) (snd r)) splitter
  end.

Definition hopcroft_numbered_test (c : Sigma) (cache : fpmap N (fset N) * fset N) (splitter : list (option N * Q)) : (option N * Q) -> bool :=
  hopcroft_numbered_test_preimage c cache splitter (hopcroft_numbered_preimage (fst cache) splitter).

Definition hopcroft_numbered_round (tables : list (Sigma * (fpmap N (fset N) * fset N))) (splitter : list (option N * Q)) : list (list (option N * Q)) * list (list (option N * Q)) -> list (list (option N * Q)) * list (list (option N * Q)) :=
  L.fold_left (fun current => fun table => hopcroft_numbered_refine (hopcroft_numbered_test (fst table) (snd table) splitter) (fst current) (snd current)) tables.

Lemma hopcroft_mark_block_injective (vertices : list Q) (left : list Q) (right : list Q)
  (SAME : L.map (hopcroft_mark vertices) left = L.map (hopcroft_mark vertices) right)
  : left = right.
Proof.
  eapply f_equal with (f := L.map snd) in SAME. rewrite !L.map_map in SAME.
  change (L.map id left = L.map id right) in SAME. now rewrite !L.map_id in SAME.
Qed.

Lemma hopcroft_numbered_schedule_mark (vertices : list Q) (block : list Q) (left : list Q) (right : list Q) (pending : list (list Q))
  : hopcroft_numbered_schedule (L.map (hopcroft_mark vertices) block) (L.map (hopcroft_mark vertices) left) (L.map (hopcroft_mark vertices) right) (L.map (L.map (hopcroft_mark vertices)) pending) = L.map (L.map (hopcroft_mark vertices)) (hopcroft_schedule block left right pending).
Proof.
  unfold hopcroft_numbered_schedule, hopcroft_schedule.
  assert (MEM : L.existsb (@Prelude.eqb _ (list_hasEqDec hopcroft_numbered_hasEqDec) (L.map (hopcroft_mark vertices) block)) (L.map (L.map (hopcroft_mark vertices)) pending) = L.existsb (Prelude.eqb block) pending).
  { induction pending as [ | b pending IH]; simpl.
    - reflexivity.
    - rewrite IH.
      assert (EQ : @Prelude.eqb _ (list_hasEqDec hopcroft_numbered_hasEqDec) (L.map (hopcroft_mark vertices) block) (L.map (hopcroft_mark vertices) b) = Prelude.eqb block b).
      { eapply Bool.eq_true_iff_eq. rewrite !Prelude.eqb_eq. split; [eapply hopcroft_mark_block_injective | now intros ->]. }
      now rewrite EQ.
  }
  rewrite MEM, !L.length_map. destruct (L.existsb (Prelude.eqb block) pending); simpl.
  - do 2 f_equal. eapply remove_map_injective.
    intros b1 b2 EQ. eapply hopcroft_mark_block_injective. exact EQ.
  - destruct (Nat.leb (length left) (length right)); reflexivity.
Qed.

Lemma hopcroft_numbered_refine_mark (vertices : list Q) (test : (option N * Q) -> bool) (original : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  (SAME : forall q, test (hopcroft_mark vertices q) = original q)
  : hopcroft_numbered_refine test (L.map (L.map (hopcroft_mark vertices)) blocks) (L.map (L.map (hopcroft_mark vertices)) pending) = hopcroft_mark_state vertices (hopcroft_refine original blocks pending).
Proof.
  revert pending. induction blocks as [ | block blocks IH]; intros pending; simpl.
  - reflexivity.
  - rewrite L.partition_as_filter. simpl.
    assert (LEFT : L.filter test (L.map (hopcroft_mark vertices) block) = L.map (hopcroft_mark vertices) (L.filter original block)).
    { rewrite L.filter_map_swap. f_equal. eapply L.filter_ext. exact SAME. }
    assert (RIGHT : L.filter (fun iq => negb (test iq)) (L.map (hopcroft_mark vertices) block) = L.map (hopcroft_mark vertices) (L.filter (fun q => negb (original q)) block)).
    { rewrite L.filter_map_swap. f_equal. eapply L.filter_ext. intros q. now rewrite SAME. }
    assert (NE : forall xs : list Q, nonempty (L.map (hopcroft_mark vertices) xs) = nonempty xs).
    { intros [ | q xs]; reflexivity. }
    rewrite LEFT, RIGHT, !NE.
    destruct (nonempty (L.filter original block) && nonempty (L.filter (fun q => negb (original q)) block)).
    + rewrite hopcroft_numbered_schedule_mark, IH.
      destruct (hopcroft_refine original blocks (hopcroft_schedule block (L.filter original block) (L.filter (fun q => negb (original q)) block) pending)); reflexivity.
    + rewrite IH. destruct (hopcroft_refine original blocks pending); reflexivity.
Qed.

Lemma hopcroft_numbered_preimage_mark (vertices : list Q) (table : fpmap N (fset N)) (splitter : list Q)
  : hopcroft_numbered_preimage table (L.map (hopcroft_mark vertices) splitter) = hopcroft_preimage vertices table splitter.
Proof.
  unfold hopcroft_numbered_preimage, hopcroft_preimage, B.dollar.
  induction splitter as [ | q splitter IH]; cbn [L.map L.fold_right hopcroft_mark fst].
  - reflexivity.
  - now rewrite IH.
Qed.

Lemma hopcroft_numbered_test_mark (vertices : list Q) (c : Sigma) (splitter : list Q) (q : Q)
  : hopcroft_numbered_test c (hopcroft_cache vertices c) (L.map (hopcroft_mark vertices) splitter) (hopcroft_mark vertices q) = L.existsb (Prelude.eqb (M.(transition) q c)) splitter.
Proof.
  rewrite <- hopcroft_cached_test_spec with (vertices := vertices).
  unfold hopcroft_numbered_test, hopcroft_numbered_test_preimage, hopcroft_cached_test, B.dollar. rewrite hopcroft_numbered_preimage_mark.
  cbn [hopcroft_mark fst snd].
  assert (MEM : L.existsb (fun r => Prelude.eqb (M.(transition) q c) (snd r)) (L.map (hopcroft_mark vertices) splitter) = L.existsb (Prelude.eqb (M.(transition) q c)) splitter).
  { induction splitter as [ | r splitter IH]; simpl.
    - reflexivity.
    - now rewrite IH.
  }
  now rewrite MEM.
Qed.

Lemma hopcroft_numbered_fold_mark (vertices : list Q) (cs : list Sigma) (splitter : list Q) (state : list (list Q) * list (list Q))
  : hopcroft_numbered_round (L.map (fun c => (c, hopcroft_cache vertices c)) cs) (L.map (hopcroft_mark vertices) splitter) (hopcroft_mark_state vertices state) = hopcroft_mark_state vertices (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state).
Proof.
  unfold hopcroft_numbered_round. revert state.
  induction cs as [ | c cs IH]; intros [blocks pending]; cbn [L.map L.fold_left hopcroft_mark_state fst snd].
  - reflexivity.
  - rewrite hopcroft_numbered_refine_mark with (original := fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) by now intros q; eapply hopcroft_numbered_test_mark.
    eapply IH.
Qed.

Lemma hopcroft_unmark_mark (vertices : list Q) (state : list (list Q) * list (list Q))
  : hopcroft_unmark_state (hopcroft_mark_state vertices state) = state.
Proof.
  destruct state as [blocks pending]. unfold hopcroft_unmark_state, hopcroft_mark_state. cbn [fst snd]. f_equal.
  - rewrite L.map_map. transitivity (L.map id blocks); [ | eapply L.map_id].
    eapply L.map_ext. intros block. rewrite L.map_map. eapply L.map_id.
  - rewrite L.map_map. transitivity (L.map id pending); [ | eapply L.map_id].
    eapply L.map_ext. intros block. rewrite L.map_map. eapply L.map_id.
Qed.

Definition hopcroft_mass : list (list Q) -> nat :=
  L.fold_right (fun block => fun size => length block + size) 0.

Definition hopcroft_nonempty : list (list Q) -> Prop :=
  L.Forall (fun block : list Q => (block ≠ [])%type).

Lemma hopcroft_nonempty_mass (blocks : list (list Q))
  (NONEMPTY : hopcroft_nonempty blocks)
  : length blocks <= hopcroft_mass blocks.
Proof.
  induction NONEMPTY as [ | block blocks NE NONEMPTY IH]; simpl.
  - lia.
  - destruct block as [ | q block]; [contradiction | ].
    simpl. lia.
Qed.

Lemma hopcroft_insert_size (q : Q) (blocks : list (list Q))
  (NONEMPTY : hopcroft_nonempty blocks)
  : hopcroft_nonempty (hopcroft_insert q blocks) /\ hopcroft_mass (hopcroft_insert q blocks) = S (hopcroft_mass blocks).
Proof.
  unfold hopcroft_insert.
  induction NONEMPTY as [ | block blocks NE NONEMPTY [IH1 IH2]]; simpl.
  - split; [ | reflexivity]. econs; [discriminate | econs].
  - destruct block as [ | p ps]; [contradiction | ]. simpl.
    destruct (Prelude.eqb (output M q) (output M p)); simpl; split; try lia.
    + econs; [discriminate | exact NONEMPTY].
    + econs; [discriminate | exact IH1].
Qed.

Lemma hopcroft_initial_size
  : hopcroft_nonempty hopcroft_initial /\ hopcroft_mass hopcroft_initial = length (reachable_states M alphabet).
Proof.
  unfold hopcroft_initial. induction (reachable_states M alphabet) as [ | q qs [IH1 IH2]]; simpl.
  - split; [econs | reflexivity].
  - pose proof (hopcroft_insert_size q _ IH1) as [NE MASS]. split; [exact NE | lia].
Qed.

Lemma hopcroft_schedule_size (block : list Q) (left : list Q) (right : list Q) (pending : list (list Q))
  : length (hopcroft_schedule block left right pending) <= S (length pending).
Proof.
  unfold hopcroft_schedule. destruct (L.existsb (Prelude.eqb block) pending) eqn: IN; simpl.
  - rewrite L.existsb_exists in IN. destruct IN as (other & IN & EQ). rewrite Prelude.eqb_eq in EQ. subst other.
    pose proof (X.remove_length_lt (EQ_DEC := list_hasEqDec hopcroft_Q_hasEqDec) block pending IN) as LT. lia.
  - lia.
Qed.

Lemma hopcroft_refine_size (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  (NONEMPTY : hopcroft_nonempty blocks)
  : hopcroft_nonempty (fst (hopcroft_refine test blocks pending)) /\ hopcroft_mass (fst (hopcroft_refine test blocks pending)) = hopcroft_mass blocks /\ length blocks + length (snd (hopcroft_refine test blocks pending)) <= length (fst (hopcroft_refine test blocks pending)) + length pending.
Proof.
  revert pending. induction NONEMPTY as [ | block blocks NE NONEMPTY IH]; intros pending; simpl.
  - splits; [econs | reflexivity | lia].
  - destruct (nonempty (L.filter test block) && nonempty (L.filter (fun q => negb (test q)) block)) eqn: SPLIT.
    + rewrite Bool.andb_true_iff in SPLIT. destruct SPLIT as [LEFT RIGHT].
      pose proof (IH (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as IH'.
      destruct (hopcroft_refine test blocks (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as [blocks' pending'] eqn: STEP; simpl in *.
      destruct IH' as (NE' & MASS & SIZE). split.
      * econs; [now destruct (L.filter test block) | ].
        econs; [now destruct (L.filter (fun q => negb (test q)) block) | exact NE'].
      * split; simpl.
        { pose proof (filter_partition_length test block) as LENGTH. lia. }
        { pose proof (hopcroft_schedule_size block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending) as SCHEDULE. lia. }
    + pose proof (IH pending) as IH'. destruct (hopcroft_refine test blocks pending) as [blocks' pending'] eqn: STEP; simpl in *.
      destruct IH' as (NE' & MASS & SIZE). simpl. splits; [now econs | lia | lia].
Qed.

Lemma hopcroft_round_size (splitter : list Q) (blocks : list (list Q)) (pending : list (list Q))
  (NONEMPTY : hopcroft_nonempty blocks)
  : hopcroft_nonempty (fst (hopcroft_round splitter (blocks, pending))) /\ hopcroft_mass (fst (hopcroft_round splitter (blocks, pending))) = hopcroft_mass blocks /\ length blocks + length (snd (hopcroft_round splitter (blocks, pending))) <= length (fst (hopcroft_round splitter (blocks, pending))) + length pending.
Proof.
  unfold hopcroft_round, B.dollar. revert blocks pending NONEMPTY.
  induction alphabet as [ | c letters IH]; intros blocks pending NONEMPTY; simpl.
  - splits; [exact NONEMPTY | reflexivity | lia].
  - pose proof (hopcroft_refine_size (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) blocks pending NONEMPTY) as STEP.
    destruct (hopcroft_refine _ blocks pending) as [blocks' pending'] eqn: OBS; simpl in *.
    destruct STEP as (NE & MASS & SIZE). pose proof (IH blocks' pending' NE) as IH'.
    destruct (L.fold_left _ letters (blocks', pending')) as [blocks'' pending'']; simpl in *.
    destruct IH' as (NE' & MASS' & SIZE'). splits; [exact NE' | lia | lia].
Qed.

Lemma hopcroft_loop_finished (fuel : nat) (blocks : list (list Q)) (pending : list (list Q))
  (NONEMPTY : hopcroft_nonempty blocks)
  (ENOUGH : length pending + hopcroft_mass blocks <= fuel + length blocks)
  : snd (hopcroft_loop fuel (blocks, pending)) = [].
Proof.
  revert blocks pending NONEMPTY ENOUGH. induction fuel as [ | fuel IH]; intros blocks pending NONEMPTY ENOUGH.
  - obtain LE with NONEMPTY by hopcroft_nonempty_mass. simpl.
    destruct pending as [ | splitter pending]; [reflexivity | ].
    simpl in ENOUGH. lia.
  - destruct pending as [ | splitter pending]; [reflexivity | ]. cbn [hopcroft_loop fst snd].
    pose proof (hopcroft_round_size splitter blocks pending NONEMPTY) as STEP.
    destruct (hopcroft_round splitter (blocks, pending)) as [blocks' pending'] eqn: OBS; simpl in STEP.
    destruct STEP as (NE & MASS & SIZE). simpl in ENOUGH. eapply IH; [exact NE | lia].
Qed.

Definition hopcroft_agree (blocks : list (list Q)) (x : Q) (y : Q) : Prop :=
  forall block, L.In block blocks -> (L.In x block <-> L.In y block).

Variant hopcroft_related (blocks : list (list Q)) (x : Q) (y : Q) : Prop :=
  | hopcroft_related_intro (block : list Q)
    (IN : L.In block blocks)
    (IN_X : L.In x block)
    (IN_Y : L.In y block)
    : hopcroft_related blocks x y.

Definition hopcroft_complete (blocks : list (list Q)) (pending : list (list Q)) : Prop :=
  forall x, forall y, forall c, hopcroft_related blocks x y -> hopcroft_agree pending (M.(transition) x c) (M.(transition) y c) -> hopcroft_agree blocks (M.(transition) x c) (M.(transition) y c).

Lemma hopcroft_schedule_agree (test : Q -> bool) (block : list Q) (pending : list (list Q)) (x : Q) (y : Q)
  (AGREE : hopcroft_agree (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending) x y)
  : hopcroft_agree pending x y /\ ((L.In x block <-> L.In y block) -> (L.In x (L.filter test block) <-> L.In y (L.filter test block)) /\ (L.In x (L.filter (fun q => negb (test q)) block) <-> L.In y (L.filter (fun q => negb (test q)) block))).
Proof.
  unfold hopcroft_schedule in AGREE. destruct (L.existsb (Prelude.eqb block) pending).
  - assert (LEFT : L.In x (L.filter test block) <-> L.In y (L.filter test block)) by now eapply AGREE; left.
    assert (RIGHT : L.In x (L.filter (fun q => negb (test q)) block) <-> L.In y (L.filter (fun q => negb (test q)) block)) by now eapply AGREE; right; left.
    split; [ | eauto].
    intros b IN. destruct (list_hasEqDec hopcroft_Q_hasEqDec b block) as [-> | NE].
    + rewrite !L.filter_In in LEFT, RIGHT. destruct (test x), (test y); simpl in *; tauto.
    + eapply AGREE. do 2 right. now eapply L.in_in_remove.
  - split.
    + intros b IN. eapply AGREE. now right.
    + intros SAME. destruct (Nat.leb (length (L.filter test block)) (length (L.filter (fun q => negb (test q)) block))).
      * assert (LEFT : L.In x (L.filter test block) <-> L.In y (L.filter test block)) by now eapply AGREE; left.
        rewrite !L.filter_In in *. destruct (test x), (test y); simpl in *; tauto.
      * assert (RIGHT : L.In x (L.filter (fun q => negb (test q)) block) <-> L.In y (L.filter (fun q => negb (test q)) block)) by now eapply AGREE; left.
        rewrite !L.filter_In in *. destruct (test x), (test y); simpl in *; tauto.
Qed.

Lemma hopcroft_refine_agree (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q)) (x : Q) (y : Q)
  (AGREE : hopcroft_agree (snd (hopcroft_refine test blocks pending)) x y)
  : hopcroft_agree pending x y /\ (hopcroft_agree blocks x y -> hopcroft_agree (fst (hopcroft_refine test blocks pending)) x y).
Proof.
  revert pending AGREE. induction blocks as [ | block blocks IH]; intros pending AGREE; simpl in *.
  - split; [exact AGREE | intros _ b []].
  - destruct (nonempty (L.filter test block) && nonempty (L.filter (fun q => negb (test q)) block)) eqn: SPLIT.
    + pose proof (IH (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as IH'.
      destruct (hopcroft_refine test blocks (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as [blocks' pending'] eqn: REFINE; simpl in *.
      obtain [SCHEDULE REST] with AGREE by IH'.
      obtain [OLD PARTS] with SCHEDULE by hopcroft_schedule_agree.
      split; [exact OLD | ]. intros BEFORE b [<- | [<- | IN]].
      * eapply PARTS. eapply BEFORE. now left.
      * eapply PARTS. eapply BEFORE. now left.
      * eapply REST; [ | exact IN]. intros z IN_Z. eapply BEFORE. now right.
    + pose proof (IH pending) as IH'. destruct (hopcroft_refine test blocks pending) as [blocks' pending'] eqn: REFINE; simpl in *.
      obtain [OLD REST] with AGREE by IH'.
      split; [exact OLD | ]. intros BEFORE b [<- | IN].
      * eapply BEFORE. now left.
      * eapply REST; [ | exact IN]. intros z IN_Z. eapply BEFORE. now right.
Qed.

Lemma hopcroft_refine_origin (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  : forall block, L.In block (fst (hopcroft_refine test blocks pending)) -> (exists original, L.In original blocks /\ L.incl block original /\ (forall x, forall y, L.In x block -> L.In y block -> test x = test y)).
Proof.
  revert pending. induction blocks as [ | block blocks IH]; intros pending b IN; simpl in IN.
  - contradiction.
  - destruct (nonempty (L.filter test block) && nonempty (L.filter (fun q => negb (test q)) block)) eqn: SPLIT.
    + pose proof (IH (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending) b) as IH'.
      destruct (hopcroft_refine test blocks (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as [blocks' pending'] eqn: REFINE; simpl in IN, IH'.
      destruct IN as [<- | [<- | IN]].
      * exists block. splits; [now left | | ].
        { intros x IN. rewrite L.filter_In in IN. tauto. }
        { intros x y IN_X IN_Y. rewrite L.filter_In in IN_X, IN_Y. destruct IN_X as [_ HX], IN_Y as [_ HY]. congruence. }
      * exists block. splits; [now left | | ].
        { intros x IN. rewrite L.filter_In in IN. tauto. }
        { intros x y IN_X IN_Y. rewrite L.filter_In in IN_X, IN_Y. destruct IN_X as [_ HX], IN_Y as [_ HY].
          rewrite negb_true_iff in HX, HY. congruence.
        }
      * obtain (original & OLD & SUB & HOM) with IN by IH'.
        exists original. splits; [now right | exact SUB | exact HOM].
    + pose proof (IH pending b) as IH'. destruct (hopcroft_refine test blocks pending) as [blocks' pending'] eqn: REFINE; simpl in IN, IH'.
      destruct IN as [<- | IN].
      * exists block. splits; [now left | eapply L.incl_refl | ].
        intros x y IN_X IN_Y. destruct (test x) eqn: TX, (test y) eqn: TY; trivial; exfalso.
        { assert (LEFT : nonempty (L.filter test block) = true).
          { eapply nonempty_of_exists with (x := x). now rewrite L.filter_In. }
          assert (RIGHT : nonempty (L.filter (fun q => negb (test q)) block) = true).
          { eapply nonempty_of_exists with (x := y). rewrite L.filter_In. now rewrite TY. }
          rewrite LEFT, RIGHT in SPLIT. discriminate.
        }
        { assert (LEFT : nonempty (L.filter test block) = true).
          { eapply nonempty_of_exists with (x := y). now rewrite L.filter_In. }
          assert (RIGHT : nonempty (L.filter (fun q => negb (test q)) block) = true).
          { eapply nonempty_of_exists with (x := x). rewrite L.filter_In. now rewrite TX. }
          rewrite LEFT, RIGHT in SPLIT. discriminate.
        }
      * obtain (original & OLD & SUB & HOM) with IN by IH'.
        exists original. splits; [now right | exact SUB | exact HOM].
Qed.

Lemma hopcroft_refine_related (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q)) (x : Q) (y : Q)
  (RELATED : hopcroft_related (fst (hopcroft_refine test blocks pending)) x y)
  : hopcroft_related blocks x y /\ test x = test y.
Proof.
  destruct RELATED as [block IN IN_X IN_Y].
  obtain (original & OLD & SUB & HOM) with IN by hopcroft_refine_origin.
  split; [ | eauto].
  exists original; eauto.
Qed.

Lemma hopcroft_fold_agree (splitter : list Q) (cs : list Sigma) (state : list (list Q) * list (list Q)) (x : Q) (y : Q)
  (AGREE : hopcroft_agree (snd (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state)) x y)
  : hopcroft_agree (snd state) x y /\ (hopcroft_agree (fst state) x y -> hopcroft_agree (fst (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state)) x y).
Proof.
  revert state AGREE. induction cs as [ | c cs IH]; intros state AGREE; simpl in *.
  - eauto.
  - obtain [AFTER REST] with AGREE by IH.
    obtain [BEFORE FIRST] with AFTER by hopcroft_refine_agree. eauto.
Qed.

Lemma hopcroft_fold_related (splitter : list Q) (cs : list Sigma) (state : list (list Q) * list (list Q)) (x : Q) (y : Q)
  (RELATED : hopcroft_related (fst (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state)) x y)
  : hopcroft_related (fst state) x y /\ (forall c, L.In c cs -> L.existsb (Prelude.eqb (M.(transition) x c)) splitter = L.existsb (Prelude.eqb (M.(transition) y c)) splitter).
Proof.
  revert state RELATED. induction cs as [ | c cs IH]; intros state RELATED; simpl in *.
  - split; [exact RELATED | intros c []].
  - obtain [AFTER REST] with RELATED by IH.
    obtain [BEFORE FIRST] with AFTER by hopcroft_refine_related.
    split; [exact BEFORE | ]. intros c' [<- | IN]; eauto.
Qed.

Theorem hopcroft_round_complete (splitter : list Q) (blocks : list (list Q)) (pending : list (list Q))
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  (COMPLETE : hopcroft_complete blocks (splitter :: pending))
  : hopcroft_complete (fst (hopcroft_round splitter (blocks, pending))) (snd (hopcroft_round splitter (blocks, pending))).
Proof.
  unfold hopcroft_round. intros x y c RELATED AGREE.
  obtain [OLD SAME] with RELATED by hopcroft_fold_related.
  obtain [BEFORE AFTER] with AGREE by hopcroft_fold_agree.
  eapply AFTER. eapply COMPLETE; [exact OLD | ].
  intros block [<- | IN]; [ | eauto].
  assert (MEM : forall q, L.existsb (Prelude.eqb q) splitter = true <-> L.In q splitter).
  { intros q. rewrite L.existsb_exists. split.
    - intros (q' & IN & EQ). rewrite Prelude.eqb_eq in EQ. now subst q'.
    - intros IN. exists q. split; [exact IN | now rewrite Prelude.eqb_eq].
  }
  rewrite <- !MEM. rewrite SAME by eauto. reflexivity.
Qed.

Theorem hopcroft_loop_complete (fuel : nat) (state : list (list Q) * list (list Q))
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  (COMPLETE : hopcroft_complete (fst state) (snd state))
  : hopcroft_complete (fst (hopcroft_loop fuel state)) (snd (hopcroft_loop fuel state)).
Proof.
  revert state COMPLETE. induction fuel as [ | fuel IH]; intros [blocks pending] COMPLETE; simpl.
  - exact COMPLETE.
  - destruct pending as [ | splitter pending]; simpl.
    + exact COMPLETE.
    + eapply IH. now eapply hopcroft_round_complete.
Qed.

Definition hopcroft_uniform (blocks : list (list Q)) : Prop :=
  forall block, L.In block blocks -> forall x, forall y, L.In x block -> L.In y block -> output M x = output M y.

Lemma hopcroft_insert_permutation (q : Q) (blocks : list (list Q))
  : Permutation (L.concat (hopcroft_insert q blocks)) (q :: L.concat blocks).
Proof.
  unfold hopcroft_insert.
  induction blocks as [ | [ | p ps] blocks IH]; simpl.
  - reflexivity.
  - exact IH.
  - destruct (Prelude.eqb (output M q) (output M p)); simpl; [reflexivity | ].
    eapply Permutation_trans.
    + eapply Permutation_app_head with (l := p :: ps). exact IH.
    + eapply Permutation_sym. eapply Permutation_middle with (l1 := p :: ps).
Qed.

Lemma hopcroft_insert_uniform (q : Q) (blocks : list (list Q))
  (UNIFORM : hopcroft_uniform blocks)
  : hopcroft_uniform (hopcroft_insert q blocks).
Proof.
  unfold hopcroft_insert.
  revert UNIFORM. induction blocks as [ | [ | p ps] blocks IH]; intros UNIFORM block IN x y IN_X IN_Y; simpl in IN.
  - destruct IN as [<- | []]. destruct IN_X as [<- | []], IN_Y as [<- | []]. reflexivity.
  - eapply IH; [ | exact IN | exact IN_X | exact IN_Y].
    intros b IN_B. eapply UNIFORM. now right.
  - destruct (Prelude.eqb (output M q) (output M p)) eqn: EQ.
    + rewrite Prelude.eqb_eq in EQ. destruct IN as [<- | IN].
      * destruct IN_X as [<- | IN_X], IN_Y as [<- | IN_Y].
        { reflexivity. }
        { rewrite EQ. eapply UNIFORM with (block := p :: ps); simpl; eauto. }
        { rewrite EQ. eapply UNIFORM with (block := p :: ps); simpl; eauto. }
        { eapply UNIFORM with (block := p :: ps); simpl; eauto. }
      * eapply UNIFORM; simpl; eauto.
    + destruct IN as [<- | IN].
      * eapply UNIFORM; simpl; eauto.
      * eapply IH; [ | exact IN | exact IN_X | exact IN_Y].
        intros b IN_B. eapply UNIFORM. now right.
Qed.

Lemma hopcroft_initial_permutation
  : Permutation (L.concat hopcroft_initial) (reachable_states M alphabet).
Proof.
  unfold hopcroft_initial. induction (reachable_states M alphabet) as [ | q qs IH]; simpl.
  - reflexivity.
  - eapply Permutation_trans; [eapply hopcroft_insert_permutation | ].
    econs. exact IH.
Qed.

Lemma hopcroft_initial_uniform
  : hopcroft_uniform hopcroft_initial.
Proof.
  unfold hopcroft_initial. induction (reachable_states M alphabet) as [ | q qs IH]; simpl.
  - intros block [] x y IN_X IN_Y.
  - eapply hopcroft_insert_uniform. exact IH.
Qed.

Lemma hopcroft_refine_permutation (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  : Permutation (L.concat (fst (hopcroft_refine test blocks pending))) (L.concat blocks).
Proof.
  revert pending. induction blocks as [ | block blocks IH]; intros pending; simpl.
  - reflexivity.
  - destruct (nonempty (L.filter test block) && nonempty (L.filter (fun q => negb (test q)) block)).
    + pose proof (IH (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as IH'.
      destruct (hopcroft_refine test blocks (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as [blocks' pending']; simpl in *.
      rewrite L.app_assoc. eapply Permutation_app; [ | exact IH'].
      eapply Permutation_sym. eapply filter_partition_permutation.
    + pose proof (IH pending) as IH'. destruct (hopcroft_refine test blocks pending) as [blocks' pending']; simpl in *.
      eapply Permutation_app_head. exact IH'.
Qed.

Variant hopcroft_valid (blocks : list (list Q)) : Prop :=
  | hopcroft_valid_intro
    (PERM : Permutation (L.concat blocks) (reachable_states M alphabet))
    (UNIFORM : hopcroft_uniform blocks)
    (NONEMPTY : hopcroft_nonempty blocks)
    : hopcroft_valid blocks.

Lemma hopcroft_refine_valid (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  (VALID : hopcroft_valid blocks)
  : hopcroft_valid (fst (hopcroft_refine test blocks pending)).
Proof.
  destruct VALID as [PERM UNIFORM NONEMPTY]. econs.
  - eapply Permutation_trans; [eapply hopcroft_refine_permutation | exact PERM].
  - intros block IN x y IN_X IN_Y.
    obtain (original & IN_O & SUB & HOM) with IN by hopcroft_refine_origin.
    eapply UNIFORM with (block := original); eauto.
  - eapply hopcroft_refine_size. exact NONEMPTY.
Qed.

Lemma hopcroft_fold_valid (splitter : list Q) (cs : list Sigma) (state : list (list Q) * list (list Q))
  (VALID : hopcroft_valid (fst state))
  : hopcroft_valid (fst (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state)).
Proof.
  revert state VALID. induction cs as [ | c cs IH]; intros state VALID; simpl.
  - exact VALID.
  - eapply IH. now eapply hopcroft_refine_valid.
Qed.

Lemma hopcroft_loop_valid (fuel : nat) (state : list (list Q) * list (list Q))
  (VALID : hopcroft_valid (fst state))
  : hopcroft_valid (fst (hopcroft_loop fuel state)).
Proof.
  revert state VALID. induction fuel as [ | fuel IH]; intros [blocks pending] VALID; simpl.
  - exact VALID.
  - destruct pending as [ | splitter pending]; [exact VALID | ].
    eapply IH. unfold hopcroft_round, B.dollar. now eapply hopcroft_fold_valid.
Qed.

Definition hopcroft_column (vertices : list Q) (c : Sigma) : list Q :=
  L.map (fun q => M.(transition) q c) vertices.

Fixpoint hopcroft_distinct (vertices : list Q) (seen : list (list Q)) (cs : list Sigma) {struct cs} : list Sigma :=
  match cs with
  | [] => []
  | c :: cs' =>
    let column := hopcroft_column vertices c in
    if L.existsb (Prelude.eqb column) seen then hopcroft_distinct vertices seen cs' else c :: hopcroft_distinct vertices (column :: seen) cs'
  end.

Definition hopcroft_cache_column (vertices : list Q) : list Q -> fpmap N (fset N) * fset N :=
  let HACK go := go (BinaryNumbering.index_map 0%N vertices) (L.map N.of_nat (L.seq 0 (length vertices))) in
  HACK $ fun index => fun numbers => fun column =>
  let facts := L.mapMaybe (fun iq => fmap (fun j => (j, fst iq)) (FPM.lookup (snd iq) index)) (L.combine numbers column) in
  (FPM.fromList facts, FS.fromList (L.map snd facts)).

Lemma hopcroft_cache_column_spec (vertices : list Q) (c : Sigma)
  : hopcroft_cache_column vertices (hopcroft_column vertices c) = hopcroft_cache vertices c.
Proof.
  unfold hopcroft_cache_column, hopcroft_cache, hopcroft_cache_facts, hopcroft_column, B.dollar.
  eapply f_equal with (f := fun facts => (FPM.fromList facts, FS.fromList (L.map snd facts))).
  generalize (BinaryNumbering.index_map 0%N vertices) as index.
  generalize (L.seq 0 (length vertices)) as numbers.
  induction vertices as [ | q vertices IH]; intros [ | i numbers] index; simpl; try reflexivity.
  simpl in IH. rewrite IH. reflexivity.
Qed.

Definition hopcroft_rows : fpmap Q (list Q) :=
  FPM.tabulate (fun q : Q => L.map (M.(transition) q) alphabet) M.(states).

Lemma hopcroft_rows_spec (q : Q)
  (IN : L.In q M.(states))
  : maybe [] id (FPM.lookup q hopcroft_rows) = L.map (M.(transition) q) alphabet.
Proof.
  unfold hopcroft_rows. rewrite FPM.lookup_tabulate.
  destruct (L.in_dec _ q M.(states)); [reflexivity | contradiction].
Qed.

Definition hopcroft_vertices (rows : fpmap Q (list Q)) : list Q :=
  Worklist.ordered_finite_closure M.(states) (fun q : Q => dedup (maybe [] id (FPM.lookup q rows))) [M.(start_state)].

Lemma hopcroft_vertices_spec
  : hopcroft_vertices hopcroft_rows = reachable_states M alphabet.
Proof.
  unfold hopcroft_vertices, reachable_states. rewrite !Worklist.ordered_finite_closure_eq.
  eapply finite_closure_next_ext. intros q IN q'. now rewrite hopcroft_rows_spec.
Qed.

Definition hopcroft_columns (rows : fpmap Q (list Q)) : list Q -> list (list Q) :=
  L.fold_right (fun q : Q => fun columns : list (list Q) => L.map (fun cell : Q * list Q => fst cell :: snd cell) (L.combine (maybe [] id (FPM.lookup q rows)) columns)) (L.map (fun c : Sigma => []) alphabet).

Lemma hopcroft_columns_spec (vertices : list Q)
  (INSIDE : forall q : Q, L.In q vertices -> L.In q M.(states))
  : hopcroft_columns hopcroft_rows vertices = L.map (hopcroft_column vertices) alphabet.
Proof.
  unfold hopcroft_columns. induction vertices as [ | q vertices IH]; simpl.
  - eapply L.map_ext. intros c. reflexivity.
  - rewrite hopcroft_rows_spec by now eapply INSIDE; left.
    rewrite IH by now intros q' IN; eapply INSIDE; right.
    clear IH. unfold hopcroft_column. induction alphabet as [ | c alphabet' IH']; simpl; [reflexivity | ].
    now rewrite IH'.
Qed.

Fixpoint hopcroft_distinct_tables (cache : list Q -> fpmap N (fset N) * fset N) (seen : fset (list Q)) (columns : list (Sigma * list Q)) {struct columns} : list (Sigma * (fpmap N (fset N) * fset N)) :=
  match columns with
  | [] => []
  | (c, column) :: columns' =>
    if FS.mem column seen then hopcroft_distinct_tables cache seen columns' else (c, cache column) :: hopcroft_distinct_tables cache (FS.add column seen) columns'
  end.

Lemma hopcroft_distinct_tables_spec (vertices : list Q) (seen : list (list Q)) (cs : list Sigma)
  : hopcroft_distinct_tables (hopcroft_cache_column vertices) (FS.fromList seen) (L.map (fun c : Sigma => (c, hopcroft_column vertices c)) cs) = L.map (fun c => (c, hopcroft_cache vertices c)) (hopcroft_distinct vertices seen cs).
Proof.
  revert seen. induction cs as [ | c cs IH]; intros seen; cbn [hopcroft_distinct_tables hopcroft_distinct L.map]; [reflexivity | ].
  assert (MEM : FS.mem (hopcroft_column vertices c) (FS.fromList seen) = L.existsb (Prelude.eqb (hopcroft_column vertices c)) seen).
  { eapply Bool.eq_true_iff_eq. rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff, L.existsb_exists. split.
    - intros IN. exists (hopcroft_column vertices c). split; [exact IN | now rewrite Prelude.eqb_eq].
    - intros (column & IN & EQ). rewrite Prelude.eqb_eq in EQ. now subst column.
  }
  rewrite MEM. destruct (L.existsb (Prelude.eqb (hopcroft_column vertices c)) seen); simpl.
  - eapply IH.
  - rewrite hopcroft_cache_column_spec, <- FS.fromList_cons, IH. reflexivity.
Qed.

Lemma hopcroft_column_transition (vertices : list Q) (c : Sigma) (c' : Sigma) (q : Q)
  (SAME : hopcroft_column vertices c = hopcroft_column vertices c')
  (IN : L.In q vertices)
  : M.(transition) q c = M.(transition) q c'.
Proof.
  unfold hopcroft_column in SAME. induction vertices as [ | p vertices IH]; simpl in *.
  - contradiction.
  - injection SAME as HEAD TAIL. destruct IN as [<- | IN].
    + exact HEAD.
    + eapply IH; [exact TAIL | exact IN].
Qed.

Definition hopcroft_settled (test : Q -> bool) (blocks : list (list Q)) : Prop :=
  forall block, L.In block blocks -> forall x, forall y, L.In x block -> L.In y block -> test x = test y.

Lemma hopcroft_refine_settled (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  (SETTLED : hopcroft_settled test blocks)
  : hopcroft_refine test blocks pending = (blocks, pending).
Proof.
  revert pending SETTLED. induction blocks as [ | block blocks IH]; intros pending SETTLED; simpl.
  - reflexivity.
  - assert (KEEP : nonempty (L.filter test block) && nonempty (L.filter (fun q => negb (test q)) block) = false).
    { destruct (L.filter test block) as [ | x xs] eqn: LEFT; [reflexivity | ].
      destruct (L.filter (fun q => negb (test q)) block) as [ | y ys] eqn: RIGHT; [reflexivity | ].
      assert (IN_X : L.In x (x :: xs)) by now left.
      assert (IN_Y : L.In y (y :: ys)) by now left.
      rewrite <- LEFT, L.filter_In in IN_X. rewrite <- RIGHT, L.filter_In, negb_true_iff in IN_Y.
      destruct IN_X as [IN_X TEST_X], IN_Y as [IN_Y TEST_Y].
      assert (EQ : test x = test y).
      { eapply SETTLED with (block := block); [now left | exact IN_X | exact IN_Y]. }
      congruence.
    }
    assert (REST : hopcroft_settled test blocks) by now intros b IN; eapply SETTLED; right.
    rewrite KEEP, IH by exact REST. reflexivity.
Qed.

Lemma hopcroft_refine_ext (test : Q -> bool) (test' : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  (SAME : forall block, L.In block blocks -> forall q, L.In q block -> test q = test' q)
  : hopcroft_refine test blocks pending = hopcroft_refine test' blocks pending.
Proof.
  revert pending SAME. induction blocks as [ | block blocks IH]; intros pending SAME; simpl.
  - reflexivity.
  - assert (LEFT : L.filter test block = L.filter test' block).
    { eapply L.filter_ext_in. intros q IN. eapply SAME; [now left | exact IN]. }
    assert (RIGHT : L.filter (fun q => negb (test q)) block = L.filter (fun q => negb (test' q)) block).
    { eapply L.filter_ext_in. intros q IN. f_equal. eapply SAME; [now left | exact IN]. }
    assert (REST : forall b, L.In b blocks -> forall q, L.In q b -> test q = test' q) by now intros b IN; eapply SAME; right.
    rewrite LEFT, RIGHT, !IH by exact REST. reflexivity.
Qed.

Lemma hopcroft_distinct_fold (vertices : list Q) (splitter : list Q) (seen : list (list Q)) (cs : list Sigma) (state : list (list Q) * list (list Q))
  (INSIDE : forall block, L.In block (fst state) -> forall q, L.In q block -> L.In q vertices)
  (SEEN : forall column, L.In column seen -> exists c, hopcroft_column vertices c = column /\ hopcroft_settled (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst state))
  : L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) (hopcroft_distinct vertices seen cs) state = L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state.
Proof.
  revert seen state INSIDE SEEN. induction cs as [ | c cs IH]; intros seen state INSIDE SEEN; simpl.
  - reflexivity.
  - destruct (L.existsb (Prelude.eqb (hopcroft_column vertices c)) seen) eqn: FOUND; simpl.
    + rewrite L.existsb_exists in FOUND. destruct FOUND as (column & IN & EQ). rewrite Prelude.eqb_eq in EQ. subst column.
      obtain (c' & COLUMN & SETTLED) with IN by SEEN.
      assert (STAY : hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst state) (snd state) = state).
      { rewrite hopcroft_refine_ext with (test' := fun q => L.existsb (Prelude.eqb (M.(transition) q c')) splitter).
        - destruct state as [blocks pending]. eapply hopcroft_refine_settled. exact SETTLED.
        - intros block IN_B q IN_Q. assert (IN_V : L.In q vertices) by now eapply INSIDE with (block := block).
          rewrite hopcroft_column_transition with (vertices := vertices) (c' := c') (IN := IN_V) by now symmetry. reflexivity.
      }
      rewrite STAY. eapply IH; [exact INSIDE | exact SEEN].
    + eapply IH.
      * intros block IN q IN_Q. obtain (original & IN_O & SUB & _) with IN by hopcroft_refine_origin.
        eapply INSIDE; [exact IN_O | ]. eapply SUB. exact IN_Q.
      * intros column [<- | IN].
        { exists c. split; [reflexivity | ]. intros block IN_B x y IN_X IN_Y.
          obtain (original & _ & _ & SAME) with IN_B by hopcroft_refine_origin. eapply SAME; [exact IN_X | exact IN_Y].
        }
        obtain (c' & COLUMN & SETTLED) with IN by SEEN. exists c'. split; [exact COLUMN | ].
        intros block IN_B x y IN_X IN_Y. obtain (original & IN_O & SUB & _) with IN_B by hopcroft_refine_origin.
        eapply SETTLED; [exact IN_O | now eapply SUB | now eapply SUB].
Qed.

Definition hopcroft_inside (vertices : list Q) (blocks : list (list Q)) : Prop :=
  forall block, L.In block blocks -> forall q, L.In q block -> L.In q vertices.

Lemma hopcroft_schedule_inside (vertices : list Q) (block : list Q) (left : list Q) (right : list Q) (pending : list (list Q))
  (LEFT : forall q, L.In q left -> L.In q vertices)
  (RIGHT : forall q, L.In q right -> L.In q vertices)
  (PENDING : hopcroft_inside vertices pending)
  : hopcroft_inside vertices (hopcroft_schedule block left right pending).
Proof.
  unfold hopcroft_schedule. destruct (L.existsb (Prelude.eqb block) pending).
  - intros b [<- | [<- | IN]] q IN_Q.
    + now eapply LEFT.
    + now eapply RIGHT.
    + rewrite L.in_remove_iff in IN. destruct IN as [IN _]. eapply PENDING; [exact IN | exact IN_Q].
  - intros b [EQ | IN] q IN_Q.
    + destruct (Nat.leb (length left) (length right)); subst b; [now eapply LEFT | now eapply RIGHT].
    + eapply PENDING; [exact IN | exact IN_Q].
Qed.

Lemma hopcroft_refine_inside (vertices : list Q) (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  (BLOCKS : hopcroft_inside vertices blocks)
  (PENDING : hopcroft_inside vertices pending)
  : hopcroft_inside vertices (snd (hopcroft_refine test blocks pending)).
Proof.
  revert pending PENDING BLOCKS. induction blocks as [ | block blocks IH]; intros pending PENDING BLOCKS; simpl.
  - exact PENDING.
  - assert (REST : hopcroft_inside vertices blocks) by now intros b IN; eapply BLOCKS; right.
    assert (BLOCK : forall q, L.In q block -> L.In q vertices).
    { intros q IN. eapply BLOCKS; [now left | exact IN]. }
    destruct (nonempty (L.filter test block) && nonempty (L.filter (fun q => negb (test q)) block)).
    + assert (SCHEDULE : hopcroft_inside vertices (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)).
      { eapply hopcroft_schedule_inside; [ | | exact PENDING].
        - intros q IN. rewrite L.filter_In in IN. destruct IN as [IN _]. now eapply BLOCK.
        - intros q IN. rewrite L.filter_In in IN. destruct IN as [IN _]. now eapply BLOCK.
      }
      obtain IH' with SCHEDULE REST by IH.
      destruct (hopcroft_refine test blocks (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as [blocks' pending']. exact IH'.
    + obtain IH' with PENDING REST by IH.
      destruct (hopcroft_refine test blocks pending) as [blocks' pending']. exact IH'.
Qed.

Lemma hopcroft_fold_inside (vertices : list Q) (splitter : list Q) (cs : list Sigma) (state : list (list Q) * list (list Q))
  (BLOCKS : hopcroft_inside vertices (fst state))
  (PENDING : hopcroft_inside vertices (snd state))
  : hopcroft_inside vertices (snd (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state)).
Proof.
  revert state BLOCKS PENDING. induction cs as [ | c cs IH]; intros state BLOCKS PENDING; simpl.
  - exact PENDING.
  - eapply IH.
    + intros block IN q IN_Q. obtain (original & IN_O & SUB & _) with IN by hopcroft_refine_origin.
      eapply BLOCKS; [exact IN_O | now eapply SUB].
    + now eapply hopcroft_refine_inside.
Qed.

Lemma hopcroft_preimage_nil (vertices : list Q) (c : Sigma) (splitter : list Q) (q : Q)
  (EMPTY : FSet.data (hopcroft_preimage vertices (fst (hopcroft_cache vertices c)) splitter) = [])
  (SPLITTER : forall s, L.In s splitter -> L.In s vertices)
  (IN : L.In q vertices)
  : L.existsb (Prelude.eqb (M.(transition) q c)) splitter = false.
Proof.
  destruct (L.existsb (Prelude.eqb (M.(transition) q c)) splitter) eqn: FOUND; [ | reflexivity].
  rewrite L.existsb_exists in FOUND. destruct FOUND as (s & IN_S & EQ). rewrite Prelude.eqb_eq in EQ.
  obtain (i & INDEX) with IN by hopcroft_vertex_complete.
  assert (IN_V : L.In s vertices) by now eapply SPLITTER.
  obtain (j & INDEX') with IN_V by hopcroft_vertex_complete.
  assert (MEMBER : L.In i (FSet.data (hopcroft_preimage vertices (fst (hopcroft_cache vertices c)) splitter))).
  { rewrite hopcroft_preimage_spec. exists s. split; [exact IN_S | ]. exists j. split; [exact INDEX' | ].
    unfold hopcroft_cache. simpl fst. rewrite FPM.fromList_correct_eq, hopcroft_cache_facts_spec with (q := q) by exact INDEX.
    now rewrite EQ.
  }
  rewrite EMPTY in MEMBER. contradiction.
Qed.

Definition hopcroft_numbered_skip_round (tables : list (Sigma * (fpmap N (fset N) * fset N))) (splitter : list (option N * Q)) (state : list (list (option N * Q)) * list (list (option N * Q))) : list (list (option N * Q)) * list (list (option N * Q)) :=
  let HACK go := L.fold_left go tables state in
  HACK $ fun current => fun table =>
  let predecessors := hopcroft_numbered_preimage (fst (snd table)) splitter in
  if nonempty (FSet.data predecessors) then hopcroft_numbered_refine (hopcroft_numbered_test_preimage (fst table) (snd table) splitter predecessors) (fst current) (snd current) else current.

Lemma hopcroft_skip_fold_mark (vertices : list Q) (cs : list Sigma) (splitter : list Q) (state : list (list Q) * list (list Q))
  (BLOCKS : hopcroft_inside vertices (fst state))
  (SPLITTER : forall s, L.In s splitter -> L.In s vertices)
  : hopcroft_numbered_skip_round (L.map (fun c => (c, hopcroft_cache vertices c)) cs) (L.map (hopcroft_mark vertices) splitter) (hopcroft_mark_state vertices state) = hopcroft_mark_state vertices (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state).
Proof.
  unfold hopcroft_numbered_skip_round, B.dollar. revert state BLOCKS.
  induction cs as [ | c cs IH]; intros [blocks pending] BLOCKS; cbn [L.map L.fold_left hopcroft_mark_state fst snd] in *.
  - reflexivity.
  - rewrite hopcroft_numbered_preimage_mark.
    destruct (FSet.data (hopcroft_preimage vertices (fst (hopcroft_cache vertices c)) splitter)) as [ | i rest] eqn: PREIMAGE; simpl.
    + assert (FALSE : forall q, L.In q vertices -> L.existsb (Prelude.eqb (M.(transition) q c)) splitter = false).
      { intros q IN_Q. eapply hopcroft_preimage_nil; [exact PREIMAGE | exact SPLITTER | exact IN_Q]. }
      assert (STAY : hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) blocks pending = (blocks, pending)).
      { eapply hopcroft_refine_settled. intros block IN x y IN_X IN_Y.
        rewrite FALSE, FALSE by now eapply BLOCKS with (block := block). reflexivity.
      }
      rewrite STAY. eapply IH. exact BLOCKS.
    + rewrite hopcroft_numbered_refine_mark with (original := fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) by now intros q; rewrite <- hopcroft_numbered_preimage_mark; eapply hopcroft_numbered_test_mark.
      eapply IH. intros block IN q IN_Q. obtain (original & IN_O & SUB & _) with IN by hopcroft_refine_origin.
      eapply BLOCKS; [exact IN_O | now eapply SUB].
Qed.

Lemma hopcroft_distinct_loop_mark (fuel : nat) (state : list (list Q) * list (list Q))
  (VALID : hopcroft_valid (fst state))
  (PENDING : hopcroft_inside (reachable_states M alphabet) (snd state))
  : iter fuel (fun state => match snd state with [] => state | splitter :: pending => hopcroft_numbered_skip_round (L.map (fun c => (c, hopcroft_cache (reachable_states M alphabet) c)) (hopcroft_distinct (reachable_states M alphabet) [] alphabet)) splitter (fst state, pending) end) (hopcroft_mark_state (reachable_states M alphabet) state) = hopcroft_mark_state (reachable_states M alphabet) (hopcroft_loop fuel state).
Proof.
  revert state VALID PENDING. induction fuel as [ | fuel IH]; intros [blocks pending] VALID PENDING; simpl in *.
  - reflexivity.
  - destruct pending as [ | splitter pending]; simpl.
    + rewrite iter_fixed; reflexivity.
    + assert (INSIDE : hopcroft_inside (reachable_states M alphabet) blocks).
      { intros block IN q IN_Q. destruct VALID as [PERM _ _].
        eapply Permutation_in; [exact PERM | ]. rewrite L.in_concat. now exists block.
      }
      assert (SPLITTER : forall s, L.In s splitter -> L.In s (reachable_states M alphabet)).
      { intros s IN. eapply PENDING; [now left | exact IN]. }
      assert (REST : hopcroft_inside (reachable_states M alphabet) pending) by now intros b IN; eapply PENDING; right.
      pose proof (hopcroft_skip_fold_mark (reachable_states M alphabet) (hopcroft_distinct (reachable_states M alphabet) [] alphabet) splitter (blocks, pending) INSIDE SPLITTER) as STEP.
      rewrite hopcroft_distinct_fold in STEP; [ | exact INSIDE | intros column []].
      unfold hopcroft_mark_state in STEP. simpl in STEP. rewrite STEP. eapply IH.
      * unfold hopcroft_round. now eapply hopcroft_fold_valid.
      * unfold hopcroft_round. now eapply hopcroft_fold_inside.
Qed.

Definition hopcroft_cached_result : list (list Q) * list (list Q) :=
  let rows := hopcroft_rows in
  let vertices := hopcroft_vertices rows in
  let HACK go := go (hopcroft_cache_column vertices) (L.combine alphabet (hopcroft_columns rows vertices)) in
  HACK $ fun cache => fun columns =>
  let tables := hopcroft_distinct_tables cache (FS.fromList []) columns in
  let tag_of := hopcroft_cached_output in
  let blocks := L.map (L.map (hopcroft_indexed_mark vertices)) (L.fold_right (fun q => hopcroft_insert_tag tag_of (tag_of q) q) [] vertices) in
  let HACK go := go tables blocks (length vertices) in
  HACK $ fun tables' => fun blocks' => fun size =>
  let HACK step := hopcroft_unmark_state (iter size step (blocks', blocks')) in
  HACK $ fun state : list (list (option N * Q)) * list (list (option N * Q)) =>
  match snd state with
  | [] => state
  | splitter :: pending => hopcroft_numbered_skip_round tables' splitter (fst state, pending)
  end.

Theorem hopcroft_cached_result_spec
  : hopcroft_cached_result = let blocks := hopcroft_initial in hopcroft_loop (length (reachable_states M alphabet)) (blocks, blocks).
Proof.
  unfold hopcroft_cached_result, B.dollar. rewrite hopcroft_vertices_spec.
  rewrite hopcroft_columns_spec by eapply reachable_states_closed.
  rewrite combine_map_self.
  rewrite hopcroft_distinct_tables_spec, hopcroft_indexed_mark_blocks, hopcroft_cached_initial_spec.
  change (hopcroft_unmark_state (iter (length (reachable_states M alphabet)) (fun state => match snd state with [] => state | splitter :: pending => hopcroft_numbered_skip_round (L.map (fun c => (c, hopcroft_cache (reachable_states M alphabet) c)) (hopcroft_distinct (reachable_states M alphabet) [] alphabet)) splitter (fst state, pending) end) (hopcroft_mark_state (reachable_states M alphabet) (hopcroft_initial, hopcroft_initial))) = hopcroft_loop (length (reachable_states M alphabet)) (hopcroft_initial, hopcroft_initial)).
  rewrite hopcroft_distinct_loop_mark, hopcroft_unmark_mark; [reflexivity | | ].
  - econs; [eapply hopcroft_initial_permutation | eapply hopcroft_initial_uniform | eapply hopcroft_initial_size].
  - intros block IN q IN_Q. eapply Permutation_in; [eapply hopcroft_initial_permutation | ].
    rewrite L.in_concat. now exists block.
Qed.

Definition hopcroft_result : list (list Q) * list (list Q) :=
  hopcroft_cached_result.

Corollary hopcroft_result_spec
  : hopcroft_result = let blocks := hopcroft_initial in hopcroft_loop (length (reachable_states M alphabet)) (blocks, blocks).
Proof.
  eapply hopcroft_cached_result_spec.
Qed.

Definition hopcroft_blocks : list (list Q) :=
  fst hopcroft_result.

Definition hopcroft_block_index (blocks : list (list Q)) : fpmap Q nat :=
  L.fold_right (fun ib => fun index => L.fold_right (fun q => FPM.insert q (fst ib)) index (snd ib)) FPM.empty (L.combine (L.seq 0 (length blocks)) blocks).

Lemma hopcroft_block_index_spec (blocks : list (list Q)) (q : Q)
  : FPM.lookup q (hopcroft_block_index blocks) = option_map fst (L.find (fun ib => L.existsb (Prelude.eqb q) (snd ib)) (L.combine (L.seq 0 (length blocks)) blocks)).
Proof.
  unfold hopcroft_block_index. generalize (L.combine (L.seq 0 (length blocks)) blocks) as ibs.
  induction ibs as [ | [i block] ibs IH]; simpl.
  - eapply FPM.lookup_empty.
  - enough (INNER : FPM.lookup q (L.fold_right (fun p => FPM.insert p i) (L.fold_right (fun ib => fun index => L.fold_right (fun p => FPM.insert p (fst ib)) index (snd ib)) FPM.empty ibs) block) = if L.existsb (Prelude.eqb q) block then Some i else option_map fst (L.find (fun ib => L.existsb (Prelude.eqb q) (snd ib)) ibs)).
    { rewrite INNER. now destruct (L.existsb (Prelude.eqb q) block). }
    induction block as [ | p block IH_block]; simpl.
    + exact IH.
    + destruct (Prelude.eqb q p) eqn: EQ; simpl.
      * rewrite Prelude.eqb_eq in EQ. subst p. eapply FPM.lookup_insert_eq.
      * rewrite Prelude.eqb_neq in EQ. rewrite FPM.lookup_insert_ne_eq by exact EQ. exact IH_block.
Qed.

Definition hopcroft_encode : Q -> nat :=
  let HACK go := go (hopcroft_block_index hopcroft_blocks) in
  HACK $ fun index => fun q => maybe 0 id (FPM.lookup q index).

Definition hopcroft_transition : nat -> Sigma -> nat :=
  let HACK go := go hopcroft_blocks hopcroft_encode in
  HACK $ fun blocks => fun encode => fun i =>
  match L.nth_error blocks i with
  | Some (q :: _) =>
    let next := M.(transition) q in
    fun c => encode (next c)
  | _ => fun c => 0
  end.

Definition hopcroft_finals : list (nat * nat) :=
  let HACK go := go hopcroft_blocks in
  HACK $ fun blocks =>
  L.mapMaybe (fun ib => maybe None (fun q => fmap (fun tag => (fst ib, tag)) (output M q)) (L.hd_error (snd ib))) (L.combine (L.seq 0 (length blocks)) blocks).

Definition hopcroft : TaggedDFA nat Sigma :=
  let HACK go := go hopcroft_blocks in
  HACK $ fun blocks =>
  let index := hopcroft_block_index blocks in
  let encode := fun q => maybe 0 id (FPM.lookup q index) in
  let finals := L.mapMaybe (fun ib => maybe None (fun q => fmap (fun tag => (fst ib, tag)) (output M q)) (L.hd_error (snd ib))) (L.combine (L.seq 0 (length blocks)) blocks) in
  let HACK step := mk nat_hasEqDec (L.seq 0 (length blocks)) (encode M.(start_state)) step finals in
  HACK $ fun i =>
    match L.nth_error blocks i with
    | Some (q :: _) =>
      let next := M.(transition) q in
      fun c => encode (next c)
    | _ => fun c => 0
    end.

Theorem hopcroft_finished
  : snd hopcroft_result = [].
Proof.
  rewrite hopcroft_result_spec. pose proof hopcroft_initial_size as [NE MASS].
  eapply hopcroft_loop_finished; [exact NE | lia].
Qed.

Theorem hopcroft_result_complete
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  : hopcroft_complete (fst hopcroft_result) (snd hopcroft_result).
Proof.
  rewrite hopcroft_result_spec. eapply hopcroft_loop_complete; [exact COMPLETE_ALPHABET | ].
  intros x y c RELATED AGREE. exact AGREE.
Qed.

Theorem hopcroft_blocks_valid
  : hopcroft_valid hopcroft_blocks.
Proof.
  unfold hopcroft_blocks. rewrite hopcroft_result_spec. eapply hopcroft_loop_valid. simpl.
  econs; [eapply hopcroft_initial_permutation | eapply hopcroft_initial_uniform | eapply hopcroft_initial_size].
Qed.

Theorem hopcroft_blocks_cover (q : Q)
  : (exists block, L.In block hopcroft_blocks /\ L.In q block) <-> L.In q (reachable_states M alphabet).
Proof.
  rewrite <- L.in_concat. pose proof hopcroft_blocks_valid as [PERM _ _]. split.
  - eapply Permutation_in. exact PERM.
  - eapply Permutation_in. now eapply Permutation_sym.
Qed.

Corollary hopcroft_blocks_output
  : hopcroft_uniform hopcroft_blocks.
Proof.
  pose proof hopcroft_blocks_valid as [_ UNIFORM _]. exact UNIFORM.
Qed.

Theorem hopcroft_blocks_NoDup
  : L.NoDup (L.concat hopcroft_blocks).
Proof.
  pose proof hopcroft_blocks_valid as [PERM _ _].
  eapply Permutation_NoDup with (l := reachable_states M alphabet); [now eapply Permutation_sym | ].
  unfold reachable_states. rewrite Worklist.ordered_finite_closure_eq. eapply finite_closure_NoDup.
Qed.

Theorem hopcroft_blocks_stable
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  : forall x, forall y, forall c, hopcroft_related hopcroft_blocks x y -> hopcroft_related hopcroft_blocks (M.(transition) x c) (M.(transition) y c).
Proof.
  intros x y c RELATED.
  assert (IN_X : L.In x (reachable_states M alphabet)).
  { rewrite <- hopcroft_blocks_cover. destruct RELATED as [block IN IN_X IN_Y]. eauto. }
  assert (IN_NEXT : L.In (M.(transition) x c) (reachable_states M alphabet)) by now eapply reachable_states_transition.
  rewrite <- hopcroft_blocks_cover in IN_NEXT. destruct IN_NEXT as (block & IN & IN_NEXT).
  assert (PENDING : hopcroft_agree (snd hopcroft_result) (M.(transition) x c) (M.(transition) y c)).
  { rewrite hopcroft_finished. intros b []. }
  obtain AGREE with COMPLETE_ALPHABET RELATED PENDING by hopcroft_result_complete.
  exists block; [exact IN | exact IN_NEXT | ].
  eapply AGREE with (block := block); eauto.
Qed.

Theorem hopcroft_blocks_equivalent
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  : forall cs, forall x, forall y, hopcroft_related hopcroft_blocks x y -> output M (run M cs x) = output M (run M cs y).
Proof.
  intros cs. induction cs as [ | c cs IH]; intros x y RELATED; simpl.
  - destruct RELATED as [block IN IN_X IN_Y]. eapply hopcroft_blocks_output; eauto.
  - eapply IH. eapply hopcroft_blocks_stable; eauto.
Qed.

Lemma hopcroft_member_spec (q : Q) (block : list Q)
  : L.existsb (Prelude.eqb q) block = true <-> L.In q block.
Proof.
  rewrite L.existsb_exists. split.
  - intros (p & IN & EQ). rewrite Prelude.eqb_eq in EQ. now subst p.
  - intros IN. exists q. split; [exact IN | now rewrite Prelude.eqb_eq].
Qed.

Lemma hopcroft_encode_spec (q : Q) (i : nat) (block : list Q)
  (INDEX : L.nth_error hopcroft_blocks i = Some block)
  (IN : L.In q block)
  : hopcroft_encode q = i.
Proof.
  unfold hopcroft_encode. cbv beta zeta delta [B.dollar]. rewrite hopcroft_block_index_spec.
  destruct (L.find _ _) as [[j b] | ] eqn: FIND; simpl.
  - obtain [PAIR MEM] with FIND by L.find_some.
    rewrite in_combine_seq in PAIR. simpl in MEM. rewrite hopcroft_member_spec in MEM.
    eapply NoDup_concat_index_unique; eauto using hopcroft_blocks_NoDup.
  - rewrite <- in_combine_seq in INDEX. obtain ABSENT with FIND INDEX by L.find_none.
    simpl in ABSENT. rewrite <- hopcroft_member_spec in IN. congruence.
Qed.

Lemma hopcroft_encode_decode (q : Q)
  (IN : L.In q (reachable_states M alphabet))
  : exists block, L.nth_error hopcroft_blocks (hopcroft_encode q) = Some block /\ L.In q block.
Proof.
  rewrite <- hopcroft_blocks_cover in IN. destruct IN as (block & IN_BLOCK & IN_Q).
  obtain (i & INDEX) with IN_BLOCK by L.In_nth_error.
  exists block. rewrite hopcroft_encode_spec with (i := i) (block := block); eauto.
Qed.

Lemma hopcroft_encode_range (q : Q)
  (IN : L.In q (reachable_states M alphabet))
  : L.In (hopcroft_encode q) (L.seq 0 (length hopcroft_blocks)).
Proof.
  obtain (block & INDEX & IN_Q) with IN by hopcroft_encode_decode.
  rewrite L.in_seq. split; [lia | ].
  setoid_rewrite <- L.nth_error_Some. congruence.
Qed.

Lemma hopcroft_encode_related (x : Q) (y : Q)
  (IN_X : L.In x (reachable_states M alphabet))
  (IN_Y : L.In y (reachable_states M alphabet))
  : hopcroft_encode x = hopcroft_encode y <-> hopcroft_related hopcroft_blocks x y.
Proof.
  split.
  - intros EQ. obtain (left & LEFT & MEMBER_X) with IN_X by hopcroft_encode_decode.
    obtain (right & RIGHT & MEMBER_Y) with IN_Y by hopcroft_encode_decode.
    rewrite EQ in LEFT. rewrite LEFT in RIGHT. injection RIGHT as <-.
    exists left; eauto using L.nth_error_In.
  - intros [block IN MEMBER_X MEMBER_Y]. obtain (i & INDEX) with IN by L.In_nth_error.
    rewrite !hopcroft_encode_spec with (i := i) (block := block); eauto.
Qed.

Lemma hopcroft_transition_encode (q : Q) (c : Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  (IN : L.In q (reachable_states M alphabet))
  : hopcroft_transition (hopcroft_encode q) c = hopcroft_encode (M.(transition) q c).
Proof.
  obtain ([ | p rest] & INDEX & MEMBER) with IN by hopcroft_encode_decode; [contradiction | ].
  unfold hopcroft_transition. cbv beta zeta delta [B.dollar]. rewrite INDEX.
  assert (RELATED : hopcroft_related hopcroft_blocks p q).
  { exists (p :: rest); [eauto using L.nth_error_In | now left | exact MEMBER]. }
  rewrite hopcroft_encode_related.
  - now eapply hopcroft_blocks_stable.
  - eapply reachable_states_transition; [exact TOTAL | exact COMPLETE_ALPHABET | ].
    rewrite <- hopcroft_blocks_cover. exists (p :: rest). split; [eauto using L.nth_error_In | now left].
  - now eapply reachable_states_transition.
Qed.

Lemma hopcroft_finals_spec (i : nat) (tag : nat)
  : L.In (i, tag) hopcroft_finals <-> (exists q, exists rest, L.nth_error hopcroft_blocks i = Some (q :: rest) /\ output M q = Some tag).
Proof.
  unfold hopcroft_finals. cbv beta zeta delta [B.dollar]. rewrite L.in_mapMaybe_iff. split.
  - intros ([j [ | q rest]] & IN & EQ); simpl in EQ; [discriminate | ].
    destruct (output M q) as [tag' | ] eqn: OUT; simpl in EQ; inv EQ.
    exists q, rest. split; [now rewrite <- in_combine_seq | exact OUT].
  - intros (q & rest & INDEX & OUT). exists (i, q :: rest). split.
    + now rewrite in_combine_seq.
    + simpl. now rewrite OUT.
Qed.

Theorem hopcroft_isTotalDFA
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  : isTotalDFA hopcroft.
Proof.
  econs; simpl.
  - eapply hopcroft_encode_range. now eapply reachable_states_start.
  - intros i c IN. obtain [_ BOUND] with IN by L.in_seq.
    destruct (L.nth_error hopcroft_blocks i) as [[ | q rest] | ] eqn: INDEX.
    + pose proof hopcroft_blocks_valid as [_ _ NONEMPTY].
      unfold hopcroft_nonempty in NONEMPTY. rewrite L.Forall_forall in NONEMPTY.
      obtain IN' with INDEX by L.nth_error_In. obtain NE with IN' by NONEMPTY. contradiction.
    + assert (REACH : L.In q (reachable_states M alphabet)).
      { rewrite <- hopcroft_blocks_cover. exists (q :: rest). split; [eauto using L.nth_error_In | now left]. }
      eapply hopcroft_encode_range. now eapply reachable_states_transition.
    + rewrite L.nth_error_None in INDEX. lia.
  - intros i tag IN. obtain (q & rest & INDEX & OUT) with IN by hopcroft_finals_spec.
    rewrite L.in_seq. split; [lia | ].
    setoid_rewrite <- L.nth_error_Some. congruence.
  - intros i tag1 tag2 IN1 IN2.
    obtain (q1 & rest1 & INDEX1 & OUT1) with IN1 by hopcroft_finals_spec.
    obtain (q2 & rest2 & INDEX2 & OUT2) with IN2 by hopcroft_finals_spec.
    rewrite INDEX1 in INDEX2. inv INDEX2. congruence.
Qed.

Lemma hopcroft_finals_encode (q : Q) (tag : nat)
  (IN : L.In q (reachable_states M alphabet))
  : L.In (hopcroft_encode q, tag) hopcroft_finals <-> output M q = Some tag.
Proof.
  obtain ([ | p rest] & INDEX & MEMBER) with IN by hopcroft_encode_decode; [contradiction | ].
  assert (OUT : output M p = output M q).
  { eapply hopcroft_blocks_output; [eauto using L.nth_error_In | now left | exact MEMBER]. }
  rewrite hopcroft_finals_spec. split.
  - intros (p' & rest' & INDEX' & OUT'). rewrite INDEX in INDEX'. inv INDEX'. congruence.
  - intros OUT_Q. exists p, rest. split; [exact INDEX | congruence].
Qed.

Lemma hopcroft_output_encode (q : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  (IN : L.In q (reachable_states M alphabet))
  : output hopcroft (hopcroft_encode q) = output M q.
Proof.
  assert (OUT : forall tag, output hopcroft (hopcroft_encode q) = Some tag <-> output M q = Some tag).
  { intros tag. rewrite output_spec by now eapply hopcroft_isTotalDFA. now eapply hopcroft_finals_encode. }
  destruct (output hopcroft (hopcroft_encode q)) as [tag | ] eqn: LEFT.
  - symmetry. now eapply OUT.
  - destruct (output M q) as [tag | ] eqn: RIGHT; [ | reflexivity].
    now eapply OUT.
Qed.

Lemma hopcroft_run_encode (cs : list Sigma) (q : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  (IN : L.In q (reachable_states M alphabet))
  : run hopcroft cs (hopcroft_encode q) = hopcroft_encode (run M cs q).
Proof.
  revert q IN. induction cs as [ | c cs IH]; intros q IN.
  - reflexivity.
  - change (run hopcroft cs (hopcroft_transition (hopcroft_encode q) c) = hopcroft_encode (run M cs (M.(transition) q c))).
    rewrite hopcroft_transition_encode by eauto. eapply IH. now eapply reachable_states_transition.
Qed.

Lemma hopcroft_decode_range (i : nat)
  (IN : L.In i (L.seq 0 (length hopcroft_blocks)))
  : exists q, L.In q (reachable_states M alphabet) /\ hopcroft_encode q = i.
Proof.
  rewrite L.in_seq in IN. destruct IN as [_ BOUND].
  destruct (L.nth_error hopcroft_blocks i) as [[ | q rest] | ] eqn: INDEX.
  - pose proof hopcroft_blocks_valid as [_ _ NONEMPTY].
    unfold hopcroft_nonempty in NONEMPTY. rewrite L.Forall_forall in NONEMPTY.
    obtain IN' with INDEX by L.nth_error_In. obtain NE with IN' by NONEMPTY. contradiction.
  - exists q. split.
    + rewrite <- hopcroft_blocks_cover. exists (q :: rest). split; [eauto using L.nth_error_In | now left].
    + eapply hopcroft_encode_spec; [exact INDEX | now left].
  - rewrite L.nth_error_None in INDEX. lia.
Qed.

Theorem hopcroft_accepts
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  : forall cs, forall tag, accepts hopcroft cs tag <-> accepts M cs tag.
Proof.
  intros cs tag.
  rewrite accepts_output with (M := hopcroft), accepts_output with (M := M) by eauto using hopcroft_isTotalDFA.
  change (output hopcroft (run hopcroft cs (hopcroft_encode M.(start_state))) = Some tag <-> output M (run M cs M.(start_state)) = Some tag).
  assert (START : L.In M.(start_state) (reachable_states M alphabet)) by now eapply reachable_states_start.
  rewrite hopcroft_run_encode, hopcroft_output_encode by eauto using reachable_states_run.
  reflexivity.
Qed.

Theorem hopcroft_reachable
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  : forall i, L.In i hopcroft.(states) -> exists cs, run hopcroft cs hopcroft.(start_state) = i.
Proof.
  intros i IN. obtain (q & REACH & ENCODE) with IN by hopcroft_decode_range.
  rewrite reachable_states_spec in REACH by eauto. destruct REACH as (cs & PATH). exists cs.
  change (run hopcroft cs (hopcroft_encode M.(start_state)) = i).
  rewrite hopcroft_run_encode by eauto using reachable_states_start. now rewrite PATH.
Qed.

Lemma hopcroft_output_run_encode (cs : list Sigma) (q : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  (IN : L.In q (reachable_states M alphabet))
  : output hopcroft (run hopcroft cs (hopcroft_encode q)) = output M (run M cs q).
Proof.
  rewrite hopcroft_run_encode by eauto.
  eapply hopcroft_output_encode; eauto using reachable_states_run.
Qed.

Fixpoint hopcroft_grouped (blocks : list (list Q)) : Prop :=
  match blocks with
  | [] => True
  | [] :: _ => False
  | (p :: ps) :: rest =>
    (forall x, L.In x ps -> output M x = output M p) /\
    (forall x, L.In x (L.concat rest) -> (output M x ≠ output M p)%type) /\
    hopcroft_grouped rest
  end.

Lemma hopcroft_insert_grouped (q : Q) (blocks : list (list Q))
  (GROUPED : hopcroft_grouped blocks)
  : hopcroft_grouped (hopcroft_insert q blocks).
Proof.
  unfold hopcroft_insert.
  induction blocks as [ | [ | p ps] blocks IH]; simpl in *.
  - tauto.
  - contradiction.
  - destruct GROUPED as (UNIFORM & SEPARATE & GROUPED).
    destruct (Prelude.eqb (output M q) (output M p)) eqn: EQ; simpl.
    + rewrite Prelude.eqb_eq in EQ. splits.
      * intros x [<- | IN]; [congruence | ]. obtain EQ' with IN by UNIFORM. congruence.
      * intros x IN. obtain NE with IN by SEPARATE. congruence.
      * exact GROUPED.
    + rewrite Prelude.eqb_neq in EQ. splits.
      * exact UNIFORM.
      * intros x IN. assert (OLD : L.In x (q :: L.concat blocks)).
        { eapply Permutation_in; [eapply hopcroft_insert_permutation | exact IN]. }
        destruct OLD as [<- | IN_OLD]; eauto.
      * eauto.
Qed.

Lemma hopcroft_grouped_member (blocks : list (list Q))
  (GROUPED : hopcroft_grouped blocks)
  : forall block, L.In block blocks -> forall x, forall y, L.In x block -> L.In y (L.concat blocks) -> output M x = output M y -> L.In y block.
Proof.
  induction blocks as [ | [ | p ps] blocks IH]; simpl in GROUPED.
  - intros block [].
  - contradiction.
  - destruct GROUPED as (UNIFORM & SEPARATE & GROUPED).
    intros block [<- | IN_BLOCK] x y IN_X IN_Y EQ; change (L.In y ((p :: ps) ++ L.concat blocks)) in IN_Y; rewrite L.in_app_iff in IN_Y.
    + destruct IN_Y as [IN_Y | IN_Y]; [exact IN_Y | ].
      exfalso. eapply SEPARATE; [exact IN_Y | ]. rewrite <- EQ.
      destruct IN_X as [<- | IN_X]; [reflexivity | eauto].
    + destruct IN_Y as [IN_Y | IN_Y]; [ | eauto].
      exfalso. eapply SEPARATE with (x := x).
      * rewrite L.in_concat. now exists block.
      * rewrite EQ. destruct IN_Y as [<- | IN_Y]; [reflexivity | eauto].
Qed.

Definition hopcroft_equivalent (x : Q) (y : Q) : Prop :=
  forall cs, output M (run M cs x) = output M (run M cs y).

Definition hopcroft_saturated (block : list Q) : Prop :=
  forall x, forall y, L.In x (reachable_states M alphabet) -> L.In y (reachable_states M alphabet) -> hopcroft_equivalent x y -> L.In x block -> L.In y block.

Definition hopcroft_saturated_blocks (blocks : list (list Q)) : Prop :=
  forall block, L.In block blocks -> hopcroft_saturated block.

Lemma hopcroft_initial_saturated
  : hopcroft_saturated_blocks hopcroft_initial.
Proof.
  assert (GROUPED : hopcroft_grouped hopcroft_initial).
  { unfold hopcroft_initial. induction (reachable_states M alphabet) as [ | q qs IH]; simpl.
    - exact I.
    - now eapply hopcroft_insert_grouped.
  }
  intros block IN x y IN_X IN_Y EQUIV MEMBER.
  assert (IN_Y' : L.In y (L.concat hopcroft_initial)).
  { eapply Permutation_in; [ | exact IN_Y]. eapply Permutation_sym. eapply hopcroft_initial_permutation. }
  eapply hopcroft_grouped_member; eauto; exact (EQUIV []).
Qed.

Lemma hopcroft_filter_saturated (test : Q -> bool) (block : list Q)
  (SATURATED : hopcroft_saturated block)
  (RESPECTS : forall x, forall y, L.In x (reachable_states M alphabet) -> L.In y (reachable_states M alphabet) -> hopcroft_equivalent x y -> test x = test y)
  : hopcroft_saturated (L.filter test block).
Proof.
  intros x y IN_X IN_Y EQUIV MEMBER. rewrite L.filter_In in MEMBER |- *. destruct MEMBER as [MEMBER TEST].
  obtain SAME with IN_X IN_Y EQUIV by RESPECTS.
  split; [ | congruence]. eapply SATURATED with (x := x); eauto.
Qed.

Lemma hopcroft_schedule_saturated (block : list Q) (left : list Q) (right : list Q) (pending : list (list Q))
  (LEFT : hopcroft_saturated left)
  (RIGHT : hopcroft_saturated right)
  (PENDING : hopcroft_saturated_blocks pending)
  : hopcroft_saturated_blocks (hopcroft_schedule block left right pending).
Proof.
  unfold hopcroft_schedule. destruct (L.existsb (Prelude.eqb block) pending).
  - intros b [<- | [<- | IN]]; [exact LEFT | exact RIGHT | ].
    eapply PENDING. eapply L.in_remove. exact IN.
  - destruct (Nat.leb (length left) (length right)); intros b [<- | IN]; eauto.
Qed.

Lemma hopcroft_refine_saturated (test : Q -> bool) (blocks : list (list Q)) (pending : list (list Q))
  (BLOCKS : hopcroft_saturated_blocks blocks)
  (PENDING : hopcroft_saturated_blocks pending)
  (RESPECTS : forall x, forall y, L.In x (reachable_states M alphabet) -> L.In y (reachable_states M alphabet) -> hopcroft_equivalent x y -> test x = test y)
  : hopcroft_saturated_blocks (fst (hopcroft_refine test blocks pending)) /\ hopcroft_saturated_blocks (snd (hopcroft_refine test blocks pending)).
Proof.
  revert pending BLOCKS PENDING. induction blocks as [ | block blocks IH]; intros pending BLOCKS PENDING; simpl.
  - split; [intros b [] | exact PENDING].
  - assert (BLOCK : hopcroft_saturated block) by now eapply BLOCKS; left.
    assert (REST : hopcroft_saturated_blocks blocks) by now intros b IN; eapply BLOCKS; right.
    assert (LEFT : hopcroft_saturated (L.filter test block)) by now eapply hopcroft_filter_saturated.
    assert (RIGHT : hopcroft_saturated (L.filter (fun q => negb (test q)) block)).
    { eapply hopcroft_filter_saturated; [exact BLOCK | ].
      intros x y IN_X IN_Y EQUIV. f_equal. eauto.
    }
    destruct (nonempty (L.filter test block) && nonempty (L.filter (fun q => negb (test q)) block)).
    + pose proof (hopcroft_schedule_saturated block _ _ _ LEFT RIGHT PENDING) as SCHEDULE.
      obtain IH' with REST SCHEDULE by IH.
      destruct (hopcroft_refine test blocks (hopcroft_schedule block (L.filter test block) (L.filter (fun q => negb (test q)) block) pending)) as [blocks' pending']; simpl in *.
      destruct IH' as [AFTER TODO]. split; [ | exact TODO].
      intros b [<- | [<- | IN]]; eauto.
    + obtain IH' with REST PENDING by IH. destruct (hopcroft_refine test blocks pending) as [blocks' pending']; simpl in *.
      destruct IH' as [AFTER TODO]. split; [ | exact TODO].
      intros b [<- | IN]; eauto.
Qed.

Lemma hopcroft_splitter_respects (splitter : list Q) (c : Sigma)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (SPLITTER : hopcroft_saturated splitter)
  : forall x, forall y, L.In x (reachable_states M alphabet) -> L.In y (reachable_states M alphabet) -> hopcroft_equivalent x y -> L.existsb (Prelude.eqb (M.(transition) x c)) splitter = L.existsb (Prelude.eqb (M.(transition) y c)) splitter.
Proof.
  intros x y IN_X IN_Y EQUIV.
  assert (NEXT_X : L.In (M.(transition) x c) (reachable_states M alphabet)) by now eapply reachable_states_transition.
  assert (NEXT_Y : L.In (M.(transition) y c) (reachable_states M alphabet)) by now eapply reachable_states_transition.
  assert (NEXT : hopcroft_equivalent (M.(transition) x c) (M.(transition) y c)).
  { intros cs. exact (EQUIV (c :: cs)). }
  assert (MEMBER : L.In (M.(transition) x c) splitter <-> L.In (M.(transition) y c) splitter).
  { split; intros IN.
    - eapply SPLITTER with (x := M.(transition) x c); eauto.
    - eapply SPLITTER with (x := M.(transition) y c); eauto.
      intros cs. symmetry. eapply NEXT.
  }
  rewrite <- !hopcroft_member_spec in MEMBER.
  destruct (L.existsb (Prelude.eqb (M.(transition) x c)) splitter), (L.existsb (Prelude.eqb (M.(transition) y c)) splitter); intuition congruence.
Qed.

Lemma hopcroft_fold_saturated (splitter : list Q) (cs : list Sigma) (state : list (list Q) * list (list Q))
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (SPLITTER : hopcroft_saturated splitter)
  (BLOCKS : hopcroft_saturated_blocks (fst state))
  (PENDING : hopcroft_saturated_blocks (snd state))
  : hopcroft_saturated_blocks (fst (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state)) /\ hopcroft_saturated_blocks (snd (L.fold_left (fun current => fun c => hopcroft_refine (fun q => L.existsb (Prelude.eqb (M.(transition) q c)) splitter) (fst current) (snd current)) cs state)).
Proof.
  revert state BLOCKS PENDING. induction cs as [ | c cs IH]; intros state BLOCKS PENDING; simpl.
  - eauto.
  - pose proof (hopcroft_splitter_respects splitter c TOTAL COMPLETE SPLITTER) as RESPECTS.
    obtain [AFTER TODO] with BLOCKS PENDING RESPECTS by hopcroft_refine_saturated.
    now eapply IH.
Qed.

Lemma hopcroft_loop_saturated (fuel : nat) (state : list (list Q) * list (list Q))
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (BLOCKS : hopcroft_saturated_blocks (fst state))
  (PENDING : hopcroft_saturated_blocks (snd state))
  : hopcroft_saturated_blocks (fst (hopcroft_loop fuel state)).
Proof.
  revert state BLOCKS PENDING. induction fuel as [ | fuel IH]; intros [blocks pending] BLOCKS PENDING; simpl.
  - exact BLOCKS.
  - destruct pending as [ | splitter pending]; [exact BLOCKS | ].
    assert (SPLITTER : hopcroft_saturated splitter) by now eapply PENDING; left.
    assert (TODO : hopcroft_saturated_blocks pending) by now intros b IN; eapply PENDING; right.
    pose proof (hopcroft_fold_saturated splitter alphabet (blocks, pending) TOTAL COMPLETE SPLITTER BLOCKS TODO) as [AFTER REST].
    now eapply IH.
Qed.

Theorem hopcroft_blocks_coarsest (x : Q) (y : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c, L.In c alphabet)
  (IN_X : L.In x (reachable_states M alphabet))
  (IN_Y : L.In y (reachable_states M alphabet))
  (EQUIVALENT : forall cs, output M (run M cs x) = output M (run M cs y))
  : hopcroft_related hopcroft_blocks x y.
Proof.
  assert (SATURATED : hopcroft_saturated_blocks hopcroft_blocks).
  { unfold hopcroft_blocks. rewrite hopcroft_result_spec.
    eapply hopcroft_loop_saturated; eauto using hopcroft_initial_saturated.
  }
  obtain (block & IN & MEMBER) with IN_X by hopcroft_blocks_cover.
  exists block; [exact IN | exact MEMBER | ].
  eapply SATURATED with (x := x); eauto.
Qed.

Theorem hopcroft_equivalence_classes (x : Q) (y : Q)
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  (IN_X : L.In x (reachable_states M alphabet))
  (IN_Y : L.In y (reachable_states M alphabet))
  : hopcroft_encode x = hopcroft_encode y <-> (forall cs, output M (run M cs x) = output M (run M cs y)).
Proof.
  rewrite hopcroft_encode_related by eauto. split.
  - intros RELATED cs. now eapply hopcroft_blocks_equivalent.
  - intros EQUIVALENT. eapply hopcroft_blocks_coarsest; eauto.
Qed.

Theorem hopcroft_isMinimal
  (TOTAL : isTotalDFA M)
  (COMPLETE_ALPHABET : forall c, L.In c alphabet)
  : isMinimal hopcroft.
Proof.
  eapply minimal_of_reachable_distinguishable.
  - now eapply hopcroft_isTotalDFA.
  - now eapply hopcroft_reachable.
  - intros i j IN_I IN_J EQUIVALENT.
    obtain (x & IN_X & <-) with IN_I by hopcroft_decode_range.
    obtain (y & IN_Y & <-) with IN_J by hopcroft_decode_range.
    rewrite hopcroft_equivalence_classes by eauto. intros cs.
    pose proof (hopcroft_output_run_encode cs x TOTAL COMPLETE_ALPHABET IN_X) as LEFT.
    pose proof (hopcroft_output_run_encode cs y TOTAL COMPLETE_ALPHABET IN_Y) as RIGHT.
    rewrite <- LEFT, <- RIGHT. eapply EQUIVALENT.
Qed.

End Hopcroft_minimization.

(** Freeze these finite data rather than normalizing a function whose body
    contains the complete transition table.  Interpretation shares the rows
    across calls to the transition function. *)
#[universes(template), projections(primitive)]
Record Table (Sigma : Type) : Type :=
  mk_table
  { table_states : list nat
  ; table_start_state : nat
  ; table_rows : list (list (Sigma * nat))
  ; table_tagged_finals : list (nat * nat)
  } as table.

#[global] Arguments mk_table {Sigma}.
#[global] Arguments table_states {Sigma}.
#[global] Arguments table_start_state {Sigma}.
#[global] Arguments table_rows {Sigma}.
#[global] Arguments table_tagged_finals {Sigma}.

Definition transition_from_rows {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (rows : list (list (Sigma * nat))) : nat -> Sigma -> nat :=
  let HACK go := go rows in
  HACK $ fun rows' : list (list (Sigma * nat)) => fun q : nat =>
  let HACK go := go (maybe [] id (L.nth_error rows' q)) in
  HACK $ fun row : list (Sigma * nat) => fun c : Sigma => maybe 0 snd (L.find (fun entry : Sigma * nat => Prelude.eqb (fst entry) c) row).

Definition table_to_dfa {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (table : Table Sigma) : TaggedDFA nat Sigma :=
  mk nat_hasEqDec table.(table_states) table.(table_start_state) (transition_from_rows table.(table_rows)) table.(table_tagged_finals).

#[projections(primitive)]
Record RuntimeTable : Type :=
  mk_runtime_table
  { runtime_start : nat
  ; runtime_rows : BinaryTrie.NMap.t (BinaryTrie.NMap.t BinNums.N)
  ; runtime_finals : BinaryTrie.NMap.t nat
  } as runtime.

Definition runtime_row {Sigma : Type} (encode : Sigma -> BinNums.N) (row : list (Sigma * nat)) : BinaryTrie.NMap.t BinNums.N :=
  let HACK step := L.fold_right step BinaryTrie.NMap.empty row in
  HACK $ fun entry : Sigma * nat =>
  match snd entry with
  | O => BinaryTrie.NMap.remove (encode (fst entry))
  | S _ => BinaryTrie.NMap.insert (encode (fst entry)) (N.of_nat (snd entry))
  end.

Definition compile_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (table : Table Sigma) : RuntimeTable :=
  mk_runtime_table table.(table_start_state) (BinaryTrie.NMap.indexed (L.map (runtime_row encode) table.(table_rows))) (BinaryTrie.NMap.of_list (L.map (fun entry : nat * nat => (N.of_nat (fst entry), snd entry)) table.(table_tagged_finals))).

Definition runtime_next {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : RuntimeTable) (q : BinNums.N) (c : Sigma) : BinNums.N :=
  maybe 0%N (fun row : BinaryTrie.NMap.t BinNums.N => maybe 0%N id (BinaryTrie.NMap.lookup (encode c) row)) (BinaryTrie.NMap.lookup q runtime.(runtime_rows)).

Definition runtime_tag (runtime : RuntimeTable) (q : BinNums.N) : option nat :=
  BinaryTrie.NMap.lookup q runtime.(runtime_finals).

Definition runtime_transition {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : RuntimeTable) (q : nat) (c : Sigma) : nat :=
  N.to_nat (runtime_next encode runtime (N.of_nat q) c).

Definition runtime_output (runtime : RuntimeTable) (q : nat) : option nat :=
  runtime_tag runtime (N.of_nat q).

Section RUNTIME_TABLE.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (encode : Sigma -> BinNums.N).
Hypothesis INJECTIVE : forall c : Sigma, forall c' : Sigma, encode c = encode c' -> c = c'.

Lemma runtime_row_lookup (row : list (Sigma * nat)) (c : Sigma)
  : maybe 0%N id (BinaryTrie.NMap.lookup (encode c) (runtime_row encode row)) = N.of_nat (maybe 0 snd (L.find (fun entry : Sigma * nat => Prelude.eqb (fst entry) c) row)).
Proof.
  induction row as [ | [c' q] row IH].
  - unfold runtime_row, B.dollar. simpl. now rewrite BinaryTrie.NMap.lookup_empty.
  - unfold runtime_row, B.dollar. simpl.
    destruct (Prelude.eqb c' c) eqn: EQ.
    + rewrite Prelude.eqb_eq in EQ. subst c'.
      destruct q as [ | q].
      * now rewrite BinaryTrie.NMap.lookup_remove_eq.
      * now rewrite BinaryTrie.NMap.lookup_insert_eq.
    + rewrite Prelude.eqb_neq in EQ.
      assert (NE : encode c ≠ encode c').
      { intros SAME. eapply EQ. eapply INJECTIVE. symmetry. exact SAME. }
      destruct q as [ | q].
      * rewrite BinaryTrie.NMap.lookup_remove_ne by exact NE. exact IH.
      * rewrite BinaryTrie.NMap.lookup_insert_ne by exact NE. exact IH.
Qed.

Lemma compile_runtime_next (table : Table Sigma) (q : nat) (c : Sigma)
  : runtime_next encode (compile_runtime encode table) (N.of_nat q) c = N.of_nat ((table_to_dfa table).(transition) q c).
Proof.
  unfold runtime_next, compile_runtime. simpl. rewrite BinaryTrie.NMap.lookup_indexed, L.nth_error_map.
  unfold table_to_dfa, transition_from_rows, B.dollar. simpl.
  destruct (L.nth_error table.(table_rows) q) as [row | ]; simpl; [ | reflexivity].
  change (maybe 0%N (fun row' : BinaryTrie.NMap.t BinNums.N => maybe 0%N id (BinaryTrie.NMap.lookup (encode c) row')) (Some (runtime_row encode row)) = N.of_nat (maybe 0 snd (L.find (fun entry : Sigma * nat => Prelude.eqb (fst entry) c) row))).
  simpl. eapply runtime_row_lookup.
Qed.

Corollary compile_runtime_transition (table : Table Sigma) (q : nat) (c : Sigma)
  : runtime_transition encode (compile_runtime encode table) q c = (table_to_dfa table).(transition) q c.
Proof.
  unfold runtime_transition. rewrite compile_runtime_next. eapply Nat2N.id.
Qed.

Lemma compile_runtime_output (table : Table Sigma) (q : nat)
  : runtime_output (compile_runtime encode table) q = output (table_to_dfa table) q.
Proof.
  unfold runtime_output, runtime_tag, compile_runtime, output, table_to_dfa. simpl.
  rewrite BinaryTrie.NMap.lookup_of_list.
  induction table.(table_tagged_finals) as [ | [q' tag] finals IH]; simpl; [reflexivity | ].
  destruct (Prelude.eqb q' q) eqn: EQ.
  - rewrite Prelude.eqb_eq in EQ. subst q'. now rewrite N.eqb_refl.
  - rewrite Prelude.eqb_neq in EQ.
    assert (NE : N.eqb (N.of_nat q') (N.of_nat q) = false).
    { rewrite N.eqb_neq. lia. }
    now rewrite NE.
Qed.

End RUNTIME_TABLE.

Section Transition_table.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (M : TaggedDFA nat Sigma) (alphabet : list Sigma).

Definition tabulate_bound : nat :=
  S (L.list_max M.(states)).

Definition tabulate_row (q : nat) : list (Sigma * nat) :=
  let HACK go := go (M.(transition) q) in
  HACK $ fun step => L.filter (fun entry => negb (Nat.eqb (snd entry) 0)) (L.map (fun c => (c, step c)) alphabet).

Definition tabulate_rows : list (list (Sigma * nat)) :=
  L.map tabulate_row (L.seq 0 tabulate_bound).

Definition tabulate_transition : nat -> Sigma -> nat :=
  transition_from_rows tabulate_rows.

Definition tabulate_data : Table Sigma :=
  mk_table M.(states) M.(start_state) tabulate_rows M.(tagged_finals).

Definition tabulate : TaggedDFA nat Sigma :=
  table_to_dfa tabulate_data.

Lemma tabulate_transition_unfold (q : nat) (c : Sigma)
  : tabulate_transition q c = maybe 0 (fun row => maybe 0 snd (L.find (fun entry => Prelude.eqb (fst entry) c) row)) (L.nth_error tabulate_rows q).
Proof.
  unfold tabulate_transition, transition_from_rows, B.dollar.
  destruct (L.nth_error tabulate_rows q); reflexivity.
Qed.

Lemma tabulate_bound_spec (q : nat)
  (IN : L.In q M.(states))
  : q < tabulate_bound.
Proof.
  unfold tabulate_bound. assert (LE : L.list_max M.(states) <= L.list_max M.(states)) by reflexivity.
  rewrite L.list_max_le, L.Forall_forall in LE. obtain LE_q with IN by LE. lia.
Qed.

Lemma tabulate_transition_spec (q : nat) (c : Sigma)
  (BOUND : q < tabulate_bound)
  (IN : L.In c alphabet)
  : tabulate_transition q c = M.(transition) q c.
Proof.
  rewrite tabulate_transition_unfold. unfold tabulate_rows. rewrite L.nth_error_map, L.nth_error_seq.
  rewrite <- Nat.ltb_lt in BOUND. rewrite BOUND. cbn [option_map maybe B.maybe Nat.add]. unfold tabulate_row, B.dollar.
  eapply find_key_filter_map with (f := M.(transition) q) (p := fun n => negb (Nat.eqb n 0)); [exact IN | ].
  intros ZERO. rewrite negb_false_iff, Nat.eqb_eq in ZERO. exact ZERO.
Qed.

Corollary tabulate_transition_eq
  : tabulate.(transition) = tabulate_transition.
Proof.
  reflexivity.
Qed.

Lemma tabulate_run (q : nat) (cs : list Sigma)
  (PARTIAL : isPartialDFA M 0)
  (COMPLETE : forall c, L.In c alphabet)
  (IN : L.In q M.(states) \/ q = 0)
  : run tabulate cs q = run M cs q.
Proof.
  destruct PARTIAL as [FRESH START TRANSITION ABSORBING FINALS FUNCTIONAL]. revert q IN.
  induction cs as [ | c cs IH]; intros q IN; [reflexivity | ].
  change (run tabulate cs (tabulate_transition q c) = run M cs (M.(transition) q c)).
  assert (BOUND : q < tabulate_bound).
  { destruct IN as [IN | ->].
    - now eapply tabulate_bound_spec.
    - unfold tabulate_bound. lia.
  }
  rewrite tabulate_transition_spec by first [exact BOUND | eapply COMPLETE].
  eapply IH. destruct IN as [IN | ->].
  - eapply TRANSITION. exact IN.
  - right. eapply ABSORBING.
Qed.

Theorem tabulate_isPartialDFA
  (PARTIAL : isPartialDFA M 0)
  (COMPLETE : forall c, L.In c alphabet)
  : isPartialDFA tabulate 0.
Proof.
  pose proof PARTIAL as [FRESH START TRANSITION ABSORBING FINALS FUNCTIONAL]. econs.
  - exact FRESH.
  - exact START.
  - intros q c IN. change (L.In (tabulate_transition q c) M.(states) \/ tabulate_transition q c = 0).
    assert (BOUND : q < tabulate_bound) by now eapply tabulate_bound_spec.
    rewrite tabulate_transition_spec by first [exact BOUND | eapply COMPLETE].
    eapply TRANSITION. exact IN.
  - intros c. change (tabulate_transition 0 c = 0).
    assert (BOUND : 0 < tabulate_bound) by eapply Nat.lt_0_succ.
    rewrite tabulate_transition_spec by first [exact BOUND | eapply COMPLETE].
    eapply ABSORBING.
  - exact FINALS.
  - exact FUNCTIONAL.
Qed.

Theorem tabulate_accepts (cs : list Sigma) (tag : nat)
  (PARTIAL : isPartialDFA M 0)
  (COMPLETE : forall c, L.In c alphabet)
  : accepts tabulate cs tag <-> accepts M cs tag.
Proof.
  pose proof PARTIAL as [_ START _ _ _ _].
  assert (RUN : run tabulate cs M.(start_state) = run M cs M.(start_state)).
  { eapply tabulate_run; [exact PARTIAL | exact COMPLETE | ]. now left. }
  split.
  - intros [q PATH FINAL]. rewrite reaches_run in PATH. change (run tabulate cs M.(start_state) = q) in PATH.
    exists q; [ | exact FINAL]. rewrite reaches_run. now rewrite <- RUN.
  - intros [q PATH FINAL]. rewrite reaches_run in PATH. exists q; [ | exact FINAL].
    rewrite reaches_run. change (run tabulate cs M.(start_state) = q). now rewrite RUN.
Qed.

End Transition_table.

Section Regex_extraction.

Section REGEX_PATHS.

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma).

Variant path_through (ks : list Q) (p : Q) (cs : list Sigma) (q : Q) : Prop :=
  | path_through_intro
    (RUN : run M cs p = q)
    (INTERNAL : forall cs' : list Sigma, forall cs'' : list Sigma, cs = cs' ++ cs'' -> cs' ≠ [] -> cs'' ≠ [] -> L.In (run M cs' p) ks).

Lemma _path_through_nil (ks : list Q) (p : Q)
  : path_through ks p [] p.
Proof.
  econs; [reflexivity | ]. intros cs' cs'' EQ NONEMPTY NONEMPTY'.
  destruct cs'; [contradiction | discriminate].
Qed.

Lemma _path_through_tail (ks : list Q) (p : Q) (c : Sigma) (cs : list Sigma) (q : Q)
  (PATH : path_through ks p (c :: cs) q)
  : path_through ks (M.(transition) p c) cs q.
Proof.
  destruct PATH as [RUN INTERNAL]. econs; [exact RUN | ].
  intros cs' cs'' EQ NONEMPTY NONEMPTY'.
  eapply INTERNAL with (cs' := c :: cs') (cs'' := cs''); [now rewrite EQ | discriminate | exact NONEMPTY'].
Qed.

Lemma _path_through_middle (ks : list Q) (p : Q) (c : Sigma) (cs : list Sigma) (q : Q)
  (PATH : path_through ks p (c :: cs) q)
  (NONEMPTY : cs ≠ [])
  : L.In (M.(transition) p c) ks.
Proof.
  destruct PATH as [RUN INTERNAL].
  eapply INTERNAL with (cs' := [c]) (cs'' := cs); [reflexivity | discriminate | exact NONEMPTY].
Qed.

Lemma _path_through_cons (ks : list Q) (p : Q) (c : Sigma) (cs : list Sigma) (q : Q)
  (PATH : path_through ks (M.(transition) p c) cs q)
  (MIDDLE : cs ≠ [] -> L.In (M.(transition) p c) ks)
  : path_through ks p (c :: cs) q.
Proof.
  destruct PATH as [RUN INTERNAL]. econs; [exact RUN | ].
  intros [ | c' cs'] cs'' EQ NONEMPTY NONEMPTY'; [contradiction | ].
  injection EQ as <- EQ. destruct cs' as [ | c' cs'].
  - simpl in EQ. subst cs. apply MIDDLE. exact NONEMPTY'.
  - eapply INTERNAL with (cs' := c' :: cs') (cs'' := cs''); [exact EQ | discriminate | exact NONEMPTY'].
Qed.

Corollary _path_through_one (ks : list Q) (p : Q) (c : Sigma)
  : path_through ks p [c] (M.(transition) p c).
Proof.
  eapply _path_through_cons; [apply _path_through_nil | ]. intros NONEMPTY. contradiction.
Qed.

Lemma _path_through_mono (ks : list Q) (ks' : list Q) (p : Q) (cs : list Sigma) (q : Q)
  (SUBSET : L.incl ks ks')
  (PATH : path_through ks p cs q)
  : path_through ks' p cs q.
Proof.
  destruct PATH as [RUN INTERNAL]. econs; [exact RUN | ].
  intros cs' cs'' EQ NONEMPTY NONEMPTY'. apply SUBSET.
  eapply INTERNAL; [exact EQ | exact NONEMPTY | exact NONEMPTY'].
Qed.

Lemma _path_through_app (ks : list Q) (p : Q) (cs : list Sigma) (k : Q) (cs' : list Sigma) (q : Q)
  (PATH : path_through ks p cs k)
  (PATH' : path_through ks k cs' q)
  (MIDDLE : L.In k ks)
  : path_through ks p (cs ++ cs') q.
Proof.
  revert p PATH. induction cs as [ | c cs IH]; intros p PATH.
  - destruct PATH as [RUN INTERNAL]. simpl in RUN. subst p. exact PATH'.
  - simpl. eapply _path_through_cons.
    + eapply IH. eapply _path_through_tail. exact PATH.
    + intros NONEMPTY. destruct cs as [ | c' cs].
      * destruct PATH as [RUN INTERNAL]. exact (eq_ind_r (fun k => L.In k ks) MIDDLE RUN).
      * eapply _path_through_middle; [exact PATH | discriminate].
Qed.

Lemma _path_through_first (ks : list Q) (k : Q) (p : Q) (cs : list Sigma) (q : Q)
  (PATH : path_through (k :: ks) p cs q)
  : path_through ks p cs q \/ exists cs', exists cs'', cs = cs' ++ cs'' /\ cs' ≠ [] /\ cs'' ≠ [] /\ path_through ks p cs' k /\ path_through (k :: ks) k cs'' q.
Proof.
  revert p PATH. induction cs as [ | c cs IH]; intros p PATH.
  - left. destruct PATH as [RUN INTERNAL]. simpl in RUN. subst q. apply _path_through_nil.
  - destruct cs as [ | c' cs].
    + left. destruct PATH as [RUN INTERNAL]. change (M.(transition) p c = q) in RUN. subst q. apply _path_through_one.
    + assert (NONEMPTY : c' :: cs ≠ []) by discriminate.
      obtain MIDDLE with PATH NONEMPTY by _path_through_middle.
      obtain TAIL with PATH by _path_through_tail.
      destruct (M.(state_hasEqDec) (M.(transition) p c) k) as [EQ | NE].
      * right. exists [c]. exists (c' :: cs). splits; try discriminate; [reflexivity | | ].
        { rewrite <- EQ. apply _path_through_one. }
        rewrite EQ in TAIL. exact TAIL.
      * destruct MIDDLE as [EQ | MIDDLE]; [congruence | ].
        obtain [DIRECT | (cs' & cs'' & EQ & NONEMPTY' & NONEMPTY'' & FIRST & REST)] with TAIL by IH.
        { left. eapply _path_through_cons; [exact DIRECT | ]. intros _. exact MIDDLE. }
        right. exists (c :: cs'). exists cs''. splits; try discriminate.
        { simpl. now rewrite EQ. }
        { exact NONEMPTY''. }
        { eapply _path_through_cons; [exact FIRST | ]. intros _. exact MIDDLE. }
        exact REST.
Qed.

End REGEX_PATHS.

Section REGEX_PATH_LANGUAGE.

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma).

Lemma _path_through_star (ks : list Q) (k : Q) (e : regex Sigma) (cs : list Sigma)
  (EDGE : forall cs' : list Sigma, Re.in_regex eq cs' e -> path_through M ks k cs' k)
  (LANG : Re.in_regex eq cs (Re.Star e))
  : path_through M (k :: ks) k cs k.
Proof.
  remember (Re.Star e) as e' eqn: EQ in LANG.
  induction LANG as [ | c c' CHAR | cs' e' e'' LANG IH | cs' e' e'' LANG IH | cs' cs'' e' e'' LANG IH LANG' IH' | e' | e' cs' cs'' LANG IH LANG' IH']; inv EQ.
  - apply _path_through_nil.
  - eapply _path_through_app with (k := k).
    + eapply _path_through_mono with (ks := ks).
      * intros q IN. now right.
      * apply EDGE. exact LANG.
    + apply IH'. reflexivity.
    + now left.
Qed.

Lemma _path_through_loops (ks : list Q) (k : Q) (q : Q) (R : Q -> Q -> regex Sigma)
  (SPEC : forall p : Q, forall cs : list Sigma, forall q' : Q, path_through M ks p cs q' -> Re.in_regex eq cs (R p q'))
  : forall cs : list Sigma, path_through M (k :: ks) k cs q -> Re.in_regex eq cs (Re.Append (Re.Star (R k k)) (R k q)).
Proof.
  intros cs. remember (length cs) as n eqn: SIZE. revert cs SIZE.
  induction n as [n IH] using lt_wf_ind; intros cs SIZE PATH.
  obtain [DIRECT | (cs' & cs'' & EQ & NONEMPTY & NONEMPTY' & FIRST & REST)] with PATH by _path_through_first.
  - change (Re.in_regex eq ([] ++ cs) (Re.Append (Re.Star (R k k)) (R k q))).
    econs; [econs | ]. eapply SPEC. exact DIRECT.
  - assert (LT : length cs'' < n).
    { rewrite EQ, length_app in SIZE. destruct cs'; [contradiction | ]. simpl in SIZE. lia. }
    pose proof (IH (length cs'') LT cs'' eq_refl REST) as LOOPS.
    rewrite in_regex_append in LOOPS. destruct LOOPS as (cs''' & cs'''' & EQ' & LOOPS & LAST).
    rewrite EQ, EQ', L.app_assoc. econs; [ | exact LAST].
    econs; [ | exact LOOPS]. eapply SPEC. exact FIRST.
Qed.

Lemma _path_through_step (ks : list Q) (k : Q) (p : Q) (cs : list Sigma) (q : Q) (R : Q -> Q -> regex Sigma)
  (SPEC : forall p' : Q, forall cs' : list Sigma, forall q' : Q, Re.in_regex eq cs' (R p' q') <-> path_through M ks p' cs' q')
  : Re.in_regex eq cs (Re.Union (R p q) (Re.Append (R p k) (Re.Append (Re.Star (R k k)) (R k q)))) <-> path_through M (k :: ks) p cs q.
Proof.
  rewrite in_regex_union. split.
  - intros [DIRECT | VIA].
    + rewrite SPEC in DIRECT. eapply _path_through_mono; [ | exact DIRECT]. intros q' IN. now right.
    + rewrite in_regex_append in VIA. destruct VIA as (cs' & cs'' & EQ & FIRST & REST).
      rewrite in_regex_append in REST. destruct REST as (cs''' & cs'''' & EQ' & LOOPS & LAST).
      rewrite SPEC in FIRST, LAST. subst cs cs''.
      eapply _path_through_app with (k := k).
      * eapply _path_through_mono; [ | exact FIRST]. intros q' IN. now right.
      * eapply _path_through_app with (k := k).
        { eapply _path_through_star; [ | exact LOOPS]. intros cs''''' LANG. now rewrite <- SPEC. }
        { eapply _path_through_mono; [ | exact LAST]. intros q' IN. now right. }
        now left.
      * now left.
  - intros PATH. obtain [DIRECT | (cs' & cs'' & EQ & NONEMPTY & NONEMPTY' & FIRST & REST)] with PATH by _path_through_first.
    + left. now rewrite SPEC.
    + right. subst cs. econs.
      * apply SPEC. exact FIRST.
      * eapply _path_through_loops; [ | exact REST]. intros p' cs''' q' PATH'. now rewrite SPEC.
Qed.

End REGEX_PATH_LANGUAGE.

Section REGEX_CONSTRUCTION.

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma) (alphabet : list Sigma) {Sigma_hasEqDec : hasEqDec Sigma}.

Definition _kleene_union (es : list (regex Sigma)) : regex Sigma :=
  _union_regex_list (_union_regex_trim (_regex_distinct (L.flat_map _union_regex_parts es) [])).

Lemma _kleene_union_spec (es : list (regex Sigma)) (cs : list Sigma)
  : Re.in_regex eq cs (_kleene_union es) <-> (exists e, L.In e es /\ Re.in_regex eq cs e).
Proof.
  unfold _kleene_union. rewrite _union_regex_list_spec, _union_regex_trim_spec. split.
  - intros (e & IN & LANG). rewrite _regex_distinct_spec in IN. destruct IN as [IN _].
    rewrite L.in_flat_map in IN. destruct IN as (e' & MEMBER & PART).
    exists e'. split; [exact MEMBER | ]. rewrite <- _union_regex_parts_spec. now exists e.
  - intros (e & MEMBER & LANG). rewrite <- _union_regex_parts_spec in LANG.
    destruct LANG as (e' & PART & LANG). exists e'. split; [ | exact LANG].
    rewrite _regex_distinct_spec. split.
    + rewrite L.in_flat_map. now exists e.
    + intros [].
Qed.

Definition _kleene_edges (p : Q) : list (Sigma * Q) :=
  L.map (fun c => (c, M.(transition) p c)) alphabet.

Definition _kleene_base_from (p : Q) (q : Q) (edges : list (Sigma * Q)) : regex Sigma :=
  union_regex (if M.(state_hasEqDec) p q then Re.Empty else Re.Null) (_kleene_union (L.map (fun edge => if M.(state_hasEqDec) (snd edge) q then Re.Char (fst edge) else Re.Null) edges)).

Definition kleene_base (p : Q) (q : Q) : regex Sigma :=
  _kleene_base_from p q (_kleene_edges p).

Definition _kleene_row (table : list (Q * list (Q * regex Sigma))) (p : Q) : list (Q * regex Sigma) :=
  maybe [] snd (L.find (fun entry => @Prelude.eqb Q M.(state_hasEqDec) (fst entry) p) table).

Definition _kleene_cell (row : list (Q * regex Sigma)) (q : Q) : regex Sigma :=
  maybe Re.Null snd (L.find (fun entry => @Prelude.eqb Q M.(state_hasEqDec) (fst entry) q) row).

Definition _kleene_lookup (table : list (Q * list (Q * regex Sigma))) (p : Q) : Q -> regex Sigma :=
  _kleene_cell (_kleene_row table p).

Definition _kleene_tabulate (qs : list Q) (R : Q -> Q -> regex Sigma) : list (Q * list (Q * regex Sigma)) :=
  L.map (fun p => (p, L.map (fun q => (q, R p q)) qs)) qs.

Definition _kleene_concat (e : regex Sigma) (e' : regex Sigma) : regex Sigma :=
  match e, e' with
  | Re.Null, _ => Re.Null
  | _, Re.Null => Re.Null
  | Re.Empty, _ => e'
  | _, Re.Empty => e
  | _, _ => append_regex e e'
  end.

Definition _kleene_union_fast (e : regex Sigma) (e' : regex Sigma) : regex Sigma :=
  match e, e' with
  | Re.Null, _ => e'
  | _, Re.Null => e
  | _, _ => union_regex e e'
  end.

Definition _kleene_merge (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma) : regex Sigma :=
  _kleene_union_fast e (_kleene_concat e' e'').

Definition _kleene_zip (e : regex Sigma) : list (Q * regex Sigma) -> list (Q * regex Sigma) -> list (Q * regex Sigma) :=
  fix go (row : list (Q * regex Sigma)) (row' : list (Q * regex Sigma)) : list (Q * regex Sigma) :=
  match row, row' with
  | (q, e') :: row'', (_, e'') :: row''' => (q, _kleene_merge e' e e'') :: go row'' row'''
  | _, _ => []
  end.

Definition _kleene_at (row : list (Q * regex Sigma)) (i : nat) : regex Sigma :=
  maybe Re.Null snd (L.nth_error row i).

Definition _kleene_suffix_row (e : regex Sigma) (row : list (Q * regex Sigma)) : list (Q * regex Sigma) :=
  match e with
  | Re.Empty => row
  | _ => L.map (fun entry => (fst entry, _kleene_concat e (snd entry))) row
  end.

Definition _kleene_update_row (i : nat) (row : list (Q * regex Sigma)) (entry : Q * list (Q * regex Sigma)) : Q * list (Q * regex Sigma) :=
  let '(p, row') := entry in
  match _kleene_at row' i with
  | Re.Null => entry
  | e => (p, _kleene_zip e row' row)
  end.

Definition _kleene_update (qs : list Q) (table : list (Q * list (Q * regex Sigma))) (k : Q) : list (Q * list (Q * regex Sigma)) :=
  let i := maybe 0 id (@list_index Q M.(state_hasEqDec) k qs) in
  let row := maybe [] snd (L.nth_error table i) in
  let loop := star_regex (_kleene_at row i) in
  let row' := _kleene_suffix_row loop row in
  L.map (_kleene_update_row i row') table.

Definition _kleene_initial (qs : list Q) : list (Q * list (Q * regex Sigma)) :=
  L.map (fun p =>
    let edges := _kleene_edges p in
    (p, L.map (fun q => (q, _kleene_base_from p q edges)) qs)
  ) qs.

Definition _kleene_table (qs : list Q) : list Q -> list (Q * list (Q * regex Sigma)) :=
  fix go (ks : list Q) : list (Q * list (Q * regex Sigma)) :=
  match ks with
  | [] => _kleene_initial qs
  | k :: ks' => let table := go ks' in _kleene_update qs table k
  end.

Definition kleene_path (ks : list Q) (p : Q) (q : Q) : regex Sigma :=
  _kleene_lookup (_kleene_table (L.nodup M.(state_hasEqDec) (p :: q :: ks)) ks) p q.

Lemma _kleene_lookup_tabulate (qs : list Q) (R : Q -> Q -> regex Sigma) (p : Q) (q : Q)
  (IN : L.In p qs)
  (IN' : L.In q qs)
  : _kleene_lookup (_kleene_tabulate qs R) p q = R p q.
Proof.
  unfold _kleene_lookup, _kleene_row, _kleene_tabulate.
  rewrite find_key_map by exact IN. simpl. unfold _kleene_cell.
  rewrite find_key_map by exact IN'. reflexivity.
Qed.

Lemma _kleene_concat_spec (e : regex Sigma) (e' : regex Sigma)
  : regex_equiv (_kleene_concat e e') (Re.Append e e').
Proof.
  destruct e as [ | | c | e e'' | e e'' | e]; destruct e' as [ | | c' | e' e''' | e' e''' | e']; try now setoid_rewrite append_regex_spec.
  all: symmetry.
  all: first [now rewrite regex_append_null_l | now rewrite regex_append_null_r | now rewrite regex_append_empty_l | now rewrite regex_append_empty_r].
Qed.

Lemma _kleene_union_fast_spec (e : regex Sigma) (e' : regex Sigma)
  : regex_equiv (_kleene_union_fast e e') (Re.Union e e').
Proof.
  destruct e as [ | | c | e e'' | e e'' | e]; destruct e' as [ | | c' | e' e''' | e' e''' | e']; try now setoid_rewrite union_regex_spec.
  all: symmetry.
  all: first [now rewrite regex_union_null_l | now rewrite regex_union_null_r].
Qed.

Lemma _kleene_merge_spec (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma)
  : regex_equiv (_kleene_merge e e' e'') (Re.Union e (Re.Append e' e'')).
Proof.
  unfold _kleene_merge. etransitivity; [now rewrite _kleene_union_fast_spec | ].
  apply regex_union_congr; [reflexivity | now rewrite <- _kleene_concat_spec].
Qed.

Corollary _kleene_zip_map (qs : list Q) (e : regex Sigma) (R : Q -> regex Sigma) (R' : Q -> regex Sigma)
  : _kleene_zip e (L.map (fun q => (q, R q)) qs) (L.map (fun q => (q, R' q)) qs) = L.map (fun q => (q, _kleene_merge (R q) e (R' q))) qs.
Proof.
  induction qs as [ | q qs IH]; simpl; [reflexivity | now rewrite IH].
Qed.

Lemma _kleene_suffix_row_map (e : regex Sigma) (qs : list Q) (R : Q -> regex Sigma)
  : _kleene_suffix_row e (L.map (fun q => (q, R q)) qs) = L.map (fun q => (q, _kleene_concat e (R q))) qs.
Proof.
  destruct e as [ | | c | e e' | e e' | e]; try now unfold _kleene_suffix_row; rewrite L.map_map.
  unfold _kleene_suffix_row. apply L.map_ext. intros q. destruct (R q) as [ | | c | e e' | e e' | e]; reflexivity.
Qed.

Lemma _kleene_update_tabulate (qs : list Q) (R : Q -> Q -> regex Sigma) (k : Q)
  (IN : L.In k qs)
  : _kleene_update qs (_kleene_tabulate qs R) k = _kleene_tabulate qs (fun p => fun q => _kleene_merge (R p q) (R p k) (_kleene_concat (star_regex (R k k)) (R k q))).
Proof.
  assert (EXISTS : exists i, @list_index Q M.(state_hasEqDec) k qs = Some i) by now apply list_index_complete.
  destruct EXISTS as (i & INDEX). obtain NTH with INDEX by list_index_sound.
  unfold _kleene_update, _kleene_tabulate. rewrite INDEX. simpl. unfold id.
  rewrite L.nth_error_map, NTH. simpl. unfold _kleene_at. rewrite L.nth_error_map, NTH. simpl.
  rewrite _kleene_suffix_row_map, L.map_map. apply L.map_ext. intros p. unfold _kleene_update_row, _kleene_at.
  rewrite L.nth_error_map, NTH. simpl.
  destruct (R p k) as [ | | c | e e' | e e' | e] eqn: EDGE; f_equal.
  { apply L.map_ext. intros q. unfold _kleene_merge, _kleene_concat. destruct (R p q) as [ | | c | e e' | e e' | e]; reflexivity. }
  all: apply _kleene_zip_map.
Qed.

Lemma _kleene_table_shape (qs : list Q) (ks : list Q)
  (COVERS : forall k : Q, L.In k ks -> L.In k qs)
  : exists R, _kleene_table qs ks = _kleene_tabulate qs R.
Proof.
  induction ks as [ | k ks IH].
  - exists kleene_base. reflexivity.
  - assert (IN : L.In k qs) by now apply COVERS; left.
    assert (COVERS' : forall k' : Q, L.In k' ks -> L.In k' qs).
    { intros k' MEMBER. apply COVERS. now right. }
    obtain (R & SHAPE) with COVERS' by IH.
    change (exists R', _kleene_update qs (_kleene_table qs ks) k = _kleene_tabulate qs R').
    rewrite SHAPE, _kleene_update_tabulate by exact IN. eexists. reflexivity.
Qed.

Lemma _kleene_lookup_update (qs : list Q) (R : Q -> Q -> regex Sigma) (k : Q) (p : Q) (q : Q)
  (IN_K : L.In k qs)
  (IN : L.In p qs)
  (IN' : L.In q qs)
  : regex_equiv (_kleene_lookup (_kleene_update qs (_kleene_tabulate qs R) k) p q) (Re.Union (R p q) (Re.Append (R p k) (Re.Append (Re.Star (R k k)) (R k q)))).
Proof.
  rewrite _kleene_update_tabulate by exact IN_K. rewrite _kleene_lookup_tabulate by assumption.
  rewrite _kleene_merge_spec, _kleene_concat_spec, star_regex_spec. reflexivity.
Qed.

Lemma kleene_base_spec (p : Q) (cs : list Sigma) (q : Q)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  : Re.in_regex eq cs (kleene_base p q) <-> path_through M [] p cs q.
Proof.
  unfold kleene_base, _kleene_base_from, _kleene_edges. rewrite L.map_map.
  pose proof (union_regex_spec (if M.(state_hasEqDec) p q then Re.Empty else Re.Null) (_kleene_union (L.map (fun c => if M.(state_hasEqDec) (M.(transition) p c) q then Re.Char c else Re.Null) alphabet))) as EQ.
  unfold regex_equiv in EQ. rewrite EQ, in_regex_union, _kleene_union_spec. clear EQ. split.
  - intros [LANG | (e & IN & LANG)].
    + destruct (M.(state_hasEqDec) p q) as [EQ | NE]; [ | now rewrite in_regex_null in LANG].
      rewrite in_regex_empty in LANG. subst cs q. apply _path_through_nil.
    + rewrite L.in_map_iff in IN. destruct IN as (c & EQ & IN). subst e.
      destruct (M.(state_hasEqDec) (M.(transition) p c) q) as [EQ | NE]; [ | now rewrite in_regex_null in LANG].
      inv LANG. rewrite c_corres. apply _path_through_one.
  - intros PATH. destruct cs as [ | c cs].
    + left. destruct PATH as [RUN INTERNAL]. change (p = q) in RUN. subst q.
      destruct (M.(state_hasEqDec) p p); [econs | contradiction].
    + destruct cs as [ | c' cs].
      * right. exists (Re.Char c). split.
        { rewrite L.in_map_iff. exists c. split; [ | apply COMPLETE].
          destruct PATH as [RUN INTERNAL]. change (M.(transition) p c = q) in RUN.
          destruct (M.(state_hasEqDec) (M.(transition) p c) q); [reflexivity | contradiction].
        }
        econs. reflexivity.
      * assert (NONEMPTY : c' :: cs ≠ []) by discriminate.
        obtain BAD with PATH NONEMPTY by _path_through_middle. contradiction.
Qed.

Lemma _kleene_table_spec (ks : list Q) (qs : list Q) (p : Q) (cs : list Sigma) (q : Q)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  (COVERS : forall k : Q, L.In k ks -> L.In k qs)
  (IN : L.In p qs)
  (IN' : L.In q qs)
  : Re.in_regex eq cs (_kleene_lookup (_kleene_table qs ks) p q) <-> path_through M ks p cs q.
Proof.
  revert qs p cs q COVERS IN IN'. induction ks as [ | k ks IH]; intros qs p cs q COVERS IN IN'.
  - change (Re.in_regex eq cs (_kleene_lookup (_kleene_tabulate qs kleene_base) p q) <-> path_through M [] p cs q).
    rewrite _kleene_lookup_tabulate by assumption. apply kleene_base_spec. exact COMPLETE.
  - assert (IN_K : L.In k qs) by now apply COVERS; left.
    assert (COVERS' : forall k' : Q, L.In k' ks -> L.In k' qs).
    { intros k' MEMBER. apply COVERS. now right. }
    assert (SPEC : forall p' : Q, forall cs' : list Sigma, forall q' : Q, Re.in_regex eq cs' (kleene_path ks p' q') <-> path_through M ks p' cs' q').
    { intros p' cs' q'. unfold kleene_path. apply IH.
      - intros k' MEMBER. rewrite L.nodup_In. simpl. now right; right.
      - rewrite L.nodup_In. now left.
      - rewrite L.nodup_In. now right; left.
    }
    obtain (R & SHAPE) with COVERS' by _kleene_table_shape.
    assert (SAME : forall p' : Q, forall q' : Q, L.In p' qs -> L.In q' qs -> regex_equiv (R p' q') (kleene_path ks p' q')).
    { intros p' q' MEMBER MEMBER' cs'. rewrite SPEC.
      rewrite <- _kleene_lookup_tabulate with (qs := qs) (R := R) by assumption. rewrite <- SHAPE.
      apply IH; assumption.
    }
    change (Re.in_regex eq cs (_kleene_lookup (_kleene_update qs (_kleene_table qs ks) k) p q) <-> path_through M (k :: ks) p cs q).
    rewrite SHAPE, _kleene_lookup_update, !SAME by assumption. now apply _path_through_step.
Qed.

Theorem kleene_path_spec (ks : list Q) (p : Q) (cs : list Sigma) (q : Q)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  : Re.in_regex eq cs (kleene_path ks p q) <-> path_through M ks p cs q.
Proof.
  unfold kleene_path. apply _kleene_table_spec; [exact COMPLETE | | | ].
  - intros k IN. rewrite L.nodup_In. simpl. now right; right.
  - rewrite L.nodup_In. now left.
  - rewrite L.nodup_In. now right; left.
Qed.

Corollary kleene_path_perm (ks : list Q) (ks' : list Q) (p : Q) (q : Q)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  (SAME : forall k : Q, L.In k ks <-> L.In k ks')
  : regex_equiv (kleene_path ks p q) (kleene_path ks' p q).
Proof.
  intros cs. rewrite !kleene_path_spec by exact COMPLETE. split; intros PATH.
  - eapply _path_through_mono; [ | exact PATH]. intros k IN. now rewrite <- SAME.
  - eapply _path_through_mono; [ | exact PATH]. intros k IN. now rewrite SAME.
Qed.

Definition _kleene_states : list Q :=
  L.nodup M.(state_hasEqDec) (M.(start_state) :: L.map fst M.(tagged_finals) ++ M.(states)).

Definition to_regex (tag : nat) : regex Sigma :=
  let finals := L.filter (fun final => Nat.eqb (snd final) tag) M.(tagged_finals) in
  if L.null finals then
    Re.Null
  else
    let table := _kleene_table _kleene_states M.(states) in
    let row := _kleene_row table M.(start_state) in
    _kleene_union (L.map (fun final => _kleene_cell row (fst final)) finals).

Lemma _to_regex_spec (cs : list Sigma) (tag : nat)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  : Re.in_regex eq cs (to_regex tag) <-> (exists q, L.In (q, tag) M.(tagged_finals) /\ path_through M M.(states) M.(start_state) cs q).
Proof.
  assert (COVERS : forall k : Q, L.In k M.(states) -> L.In k _kleene_states).
  { intros k IN. unfold _kleene_states. rewrite L.nodup_In. right. rewrite L.in_app_iff. now right. }
  assert (START : L.In M.(start_state) _kleene_states).
  { unfold _kleene_states. rewrite L.nodup_In. now left. }
  assert (FINAL : forall q : Q, L.In (q, tag) M.(tagged_finals) -> L.In q _kleene_states).
  { intros q IN. unfold _kleene_states. rewrite L.nodup_In. right. rewrite L.in_app_iff. left.
    rewrite L.in_map_iff. now exists (q, tag).
  }
  unfold to_regex. destruct (L.null (L.filter (fun final => Nat.eqb (snd final) tag) M.(tagged_finals))) eqn: EMPTY.
  - rewrite L.null_spec in EMPTY. rewrite in_regex_null. split; [contradiction | ].
    intros (q & IN & PATH).
    assert (MEMBER : L.In (q, tag) (L.filter (fun final => Nat.eqb (snd final) tag) M.(tagged_finals))).
    { rewrite L.filter_In. split; [exact IN | ]. simpl. apply Nat.eqb_refl. }
    rewrite EMPTY in MEMBER. contradiction.
  - rewrite _kleene_union_spec. split.
    + intros (e & IN & LANG). rewrite L.in_map_iff in IN.
      destruct IN as ([q tag'] & EQ & IN). simpl in EQ. subst e.
      rewrite L.filter_In in IN. destruct IN as [IN TAG]. simpl in TAG. rewrite Nat.eqb_eq in TAG. subst tag'.
      exists q. split; [exact IN | ].
      change (Re.in_regex eq cs (_kleene_lookup (_kleene_table _kleene_states M.(states)) M.(start_state) q)) in LANG.
      rewrite _kleene_table_spec in LANG; [exact LANG | exact COMPLETE | exact COVERS | exact START | now apply FINAL].
    + intros (q & IN & PATH). exists (_kleene_lookup (_kleene_table _kleene_states M.(states)) M.(start_state) q). split.
      * rewrite L.in_map_iff. exists (q, tag). split; [reflexivity | ].
        rewrite L.filter_In. split; [exact IN | ]. simpl. apply Nat.eqb_refl.
      * rewrite _kleene_table_spec; [exact PATH | exact COMPLETE | exact COVERS | exact START | now apply FINAL].
Qed.

Theorem to_regex_total (cs : list Sigma) (tag : nat)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  : Re.in_regex eq cs (to_regex tag) <-> accepts M cs tag.
Proof.
  rewrite _to_regex_spec by exact COMPLETE. split.
  - intros (q & FINAL & [RUN INTERNAL]). exists q; [now rewrite reaches_run | exact FINAL].
  - intros [q PATH FINAL]. exists q. split; [exact FINAL | ].
    rewrite reaches_run in PATH. econs; [exact PATH | ].
    intros cs' cs'' EQ NONEMPTY NONEMPTY'. eapply run_closed; [exact TOTAL | ]. now destruct TOTAL.
Qed.

Lemma _run_partial_closed (failure : Q) (cs : list Sigma) (p : Q)
  (PARTIAL : isPartialDFA M failure)
  (IN : L.In p M.(states))
  : L.In (run M cs p) M.(states) \/ run M cs p = failure.
Proof.
  revert p IN. induction cs as [ | c cs IH]; intros p IN; [now left | ].
  change (L.In (run M cs (M.(transition) p c)) M.(states) \/ run M cs (M.(transition) p c) = failure).
  pose proof PARTIAL as [FRESH START TRANSITION ABSORBING FINALS FUNCTIONAL].
  pose proof (TRANSITION p c IN) as [IN' | EQ].
  - apply IH. exact IN'.
  - right. rewrite EQ. now eapply run_failure.
Qed.

Theorem to_regex_partial (failure : Q) (cs : list Sigma) (tag : nat)
  (PARTIAL : isPartialDFA M failure)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  : Re.in_regex eq cs (to_regex tag) <-> accepts M cs tag.
Proof.
  rewrite _to_regex_spec by exact COMPLETE. split.
  - intros (q & FINAL & [RUN INTERNAL]). exists q; [now rewrite reaches_run | exact FINAL].
  - intros [q PATH FINAL]. exists q. split; [exact FINAL | ].
    rewrite reaches_run in PATH. econs; [exact PATH | ].
    intros cs' cs'' EQ NONEMPTY NONEMPTY'.
    pose proof PARTIAL as [FRESH START TRANSITION ABSORBING FINALS FUNCTIONAL].
    pose proof (_run_partial_closed failure cs' M.(start_state) PARTIAL START) as [IN | FAILED].
    + exact IN.
    + exfalso. eapply FRESH. eapply FINALS with (tag := tag).
      assert (RUN : run M cs M.(start_state) = failure).
      { rewrite EQ. eapply run_app_failure; [exact PARTIAL | exact FAILED]. }
      rewrite PATH in RUN. now rewrite <- RUN.
Qed.

End REGEX_CONSTRUCTION.

Section REGEX_MINIMIZATION.

Context {Q : Type} {Sigma : Type} (M : TaggedDFA Q Sigma) (alphabet : list Sigma) {Sigma_hasEqDec : hasEqDec Sigma} {Q_isPoset : isPoset Q} {Q_hasOrd : HsOrd Q}.

Corollary to_regex_hopcroft (cs : list Sigma) (tag : nat)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  : Re.in_regex eq cs (to_regex (hopcroft M alphabet) alphabet tag) <-> accepts M cs tag.
Proof.
  pose proof (hopcroft_isTotalDFA M alphabet TOTAL COMPLETE) as TOTAL'.
  rewrite to_regex_total by assumption. exact (hopcroft_accepts M alphabet TOTAL COMPLETE cs tag).
Qed.

Corollary to_regex_remove_dead_states (cs : list Sigma) (tag : nat)
  (TOTAL : isTotalDFA M)
  (COMPLETE : forall c : Sigma, L.In c alphabet)
  : Re.in_regex eq cs (to_regex (remove_dead_states M alphabet) alphabet tag) <-> accepts M cs tag.
Proof.
  pose proof (remove_dead_states_isPartialDFA M alphabet TOTAL COMPLETE) as PARTIAL.
  rewrite to_regex_partial with (failure := 0) by assumption. exact (remove_dead_states_accepts M alphabet cs tag TOTAL COMPLETE).
Qed.

End REGEX_MINIMIZATION.

End Regex_extraction.

Section Kleene_theorem.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma}.

Theorem regular_iff_dfa (alphabet : list Sigma) (P : list Sigma -> Prop)
  (COMPLETE : forall c, L.In c alphabet)
  : (exists e : regex Sigma, forall cs : list Sigma, P cs <-> Re.in_regex eq cs e) <-> (exists M : TaggedDFA nat Sigma, exists tag : nat, isTotalDFA M /\ forall cs : list Sigma, P cs <-> accepts M cs tag).
Proof.
  split.
  - intros (e & LANGUAGE). exists (regex_dfa e), 1. split.
    + exact (regex_dfa_isTotalDFA e).
    + intros cs. rewrite regex_dfa_accepts. apply LANGUAGE.
  - intros (M & tag & TOTAL & LANGUAGE). exists (to_regex M alphabet tag).
    intros cs. rewrite to_regex_total by assumption. apply LANGUAGE.
Qed.

Corollary regex_dfa_roundtrip (alphabet : list Sigma) (e : regex Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : regex_equiv (to_regex (regex_dfa e) alphabet 1) e.
Proof.
  intros cs. rewrite to_regex_total by first [exact (regex_dfa_isTotalDFA e) | exact COMPLETE].
  now rewrite <- regex_dfa_accepts.
Qed.

End Kleene_theorem.

End DFA.

(** Finite discovery for both item types. The log stores one successor
    per symbol, in vocabulary order, for every explored set. *)
Module ItemCollection.

Section CONSTRUCTION.

Context {Item : Type} {Item_isPoset : isPoset Item} {HsOrd_Item : HsOrd Item}.
Context {Sigma : Type} (universe : list Item) (step : list Item -> Sigma -> list Item) (alphabet : list Sigma) (initial : list Item).

#[local] Opaque Worklist.closure Worklist.closure_log.

Variant isItemSet (I : list Item) : Prop :=
  | isItemSet_intro (S : fset Item)
    (DATA : FSet.data S = I)
    (BOUND : forall i, L.In i (FSet.data S) -> L.In i universe)
    : isItemSet I.

Definition item_next : list Item -> list (list Item) :=
  let HACK go := go step alphabet in
  HACK $ fun goto => fun alphabet => fun I => map (goto I) alphabet.

Hypothesis GOTO : forall I, forall X, isItemSet (step I X).
Hypothesis SEED : isItemSet initial.

Lemma item_domain_closed (I : list Item)
  (IN : isItemSet I)
  : forall J, L.In J (item_next I) -> isItemSet J.
Proof.
  intros J H_J. unfold item_next, B.dollar in H_J. rewrite L.in_map_iff in H_J.
  destruct H_J as (X & <- & H_X). apply GOTO.
Qed.

Lemma item_domain_finite
  : exists bound, forall Is : fset (list Item), (forall I, L.In I (FSet.data Is) -> isItemSet I) -> length (FSet.data Is) <= bound.
Proof.
  exists (pow2 (length (FSet.data (FS.fromList universe)))). intros Is IN.
  eapply fset_length_le_pow2. intros I H_I. obtain [items EQ BOUND] with H_I by IN.
  exists items. split; [exact EQ | ]. intros i H_i. rewrite FS.in_fromList_eq_iff. now eapply BOUND.
Qed.

Definition item_seeds : fset (list Item) :=
  FS.fromList [initial].

Lemma item_seeds_in_domain (I : list Item)
  (IN : L.In I (FSet.data item_seeds))
  : isItemSet I.
Proof.
  unfold item_seeds in IN. rewrite FS.in_fromList_eq_iff in IN. destruct IN as [<- | []].
  exact SEED.
Qed.

Definition item_discovery : fset (list Item) * list (list Item * list (list Item)) :=
  Worklist.closure_log item_next isItemSet item_domain_closed item_domain_finite item_seeds item_seeds_in_domain.

Definition item_states : fset (list Item) :=
  fst item_discovery.

Definition item_sets : list (list Item) :=
  L.filter nonempty (FSet.data item_states).

Corollary item_states_in_domain (I : list Item)
  (IN : L.In I (FSet.data item_states))
  : isItemSet I.
Proof.
  unfold item_states, item_discovery in IN. rewrite Worklist.closure_log_fst in IN.
  eapply Worklist.closure_in_domain. exact IN.
Qed.

Lemma item_states_complete
  : L.In initial (FSet.data item_states) /\ (forall I, forall X, L.In I (FSet.data item_states) -> L.In X alphabet -> L.In (step I X) (FSet.data item_states)).
Proof.
  unfold item_states, item_discovery. rewrite Worklist.closure_log_fst. pose proof (Worklist.closure_complete item_next isItemSet item_domain_closed item_domain_finite item_seeds item_seeds_in_domain) as [INITIAL STEP].
  split.
  - eapply INITIAL. unfold item_seeds. rewrite FS.in_fromList_eq_iff. now left.
  - intros I X H_I H_X. eapply STEP; [exact H_I | ]. unfold item_next, B.dollar. now eapply L.in_map.
Qed.

Theorem item_states_spec (I : list Item)
  : L.In I (FSet.data item_states) <-> rtc (fun J => fun K => exists X, L.In X alphabet /\ step J X = K) initial I.
Proof.
  split.
  - unfold item_states, item_discovery. rewrite Worklist.closure_log_fst. revert I. eapply Worklist.closure_sound.
    + intros J K REACH IN. unfold item_next, B.dollar in IN. rewrite L.in_map_iff in IN.
      destruct IN as (X & EQ & SYMBOL). eapply rtc_step with (y := J); [exact REACH | ].
      now exists X.
    + intros J IN. unfold item_seeds in IN. rewrite FS.in_fromList_eq_iff in IN.
      destruct IN as [<- | []]. eapply rtc_refl.
  - intros REACH. pose proof item_states_complete as [INITIAL STEP].
    induction REACH as [ | J K REACH IH (X & SYMBOL & <-)].
    + exact INITIAL.
    + now eapply STEP.
Qed.

Definition number (Is : list (list Item)) : list Item -> nat :=
  let index := FPM.index_map 1 Is in
  fun I => maybe 0 id (FPM.lookup I index).

Lemma number_spec (Is : list (list Item)) (I : list Item)
  : number Is I = match list_index I Is with Some i => S i | None => O end.
Proof.
  unfold number. rewrite FPM.lookup_index_map.
  transitivity (maybe 0 id (option_map (Nat.add 1) (list_index I Is))).
  - f_equal. f_equal. apply list_index_eq_dec.
  - now destruct (list_index I Is).
Qed.

Definition decode (Is : list (list Item)) : nat -> list Item :=
  fun q => match q with O => [] | S i => maybe [] id (L.nth_error Is i) end.

Definition rows (Is : list (list Item)) (index : list Item -> nat) (log : list (list Item * list (list Item))) : list (list (Sigma * nat)) :=
  let successors := FPM.of_list log in
  L.map (fun I => L.combine alphabet (L.map index (maybe [] id (FPM.lookup I successors)))) Is.

Definition item_successors : fpmap (list Item) (list (list Item)) :=
  FPM.of_list (snd item_discovery).

Lemma item_successors_spec (I : list Item)
  (IN : L.In I (FSet.data item_states))
  : maybe [] id (FPM.lookup I item_successors) = item_next I.
Proof.
  unfold item_states, item_discovery in IN. rewrite Worklist.closure_log_fst in IN.
  obtain LOGGED with IN by Worklist.closure_log_complete.
  obtain (Is & LOOKUP) with LOGGED by FPM.lookup_of_list_complete.
  assert (FOUND : FPM.lookup I item_successors = Some Is) by exact LOOKUP.
  rewrite FOUND. cbn [maybe B.maybe].
  obtain SOUND with LOOKUP by FPM.lookup_of_list_sound.
  eapply Worklist.closure_log_sound. exact SOUND.
Qed.

Lemma rows_eq
  : rows item_sets (number item_sets) (snd item_discovery) = L.map (fun I => L.map (fun X => (X, number item_sets (step I X))) alphabet) item_sets.
Proof.
  unfold rows. eapply L.map_ext_in. intros I MEMBER.
  unfold item_sets in MEMBER. rewrite L.filter_In in MEMBER. destruct MEMBER as [IN _].
  fold item_successors.
  rewrite item_successors_spec by exact IN. unfold item_next, B.dollar.
  now rewrite L.map_map, combine_map_self.
Qed.

End CONSTRUCTION.

End ItemCollection.

Module LR0 <: Automaton.

Import FactsAboutCFG.

#[universes(template), projections(primitive)]
Record LR0Automaton' {Q : Type} {Sigma : Type} : Type :=
  mk
  { state_hasEqDec : hasEqDec Q
  ; states : list Q
  ; start_state : Q
  ; transition (q : Q) (c : Sigma) : Q
  ; final_state : Q
  ; reduce (q : Q) : list (Sigma * list Sigma)
  } as M.

#[global] Arguments LR0Automaton' : clear implicits.
#[global] Arguments mk {Q} {Sigma}.
#[global] Existing Instance state_hasEqDec.

#[universes(polymorphic=yes)]
Definition t@{u0 u1 | } (Q : Type@{u0}) (Sigma : Type@{u1}) : Type@{max(u0, u1, Set + 1)} :=
  LR0Automaton' Q Sigma.

Definition LR0Automaton {N : Type} {T : Type} (G : CFG.t N T) (Q : Type) : Type :=
  LR0.t Q (N_aug N + T_aug T).

Section METHODS.

Section REACHES.

Context {Q : Type} {Sigma : Type} (M : LR0Automaton' Q Sigma).

Variant edge (q : Q) (c : Sigma) (q' : Q) : Prop :=
  | edge_intro
    (SOURCE : L.In q M.(states))
    (TARGET : L.In q' M.(states))
    (STEP : q' = M.(transition) q c)
    : edge q c q'.

Inductive reaches (q : Q) : list Sigma -> Q -> Prop :=
  | reaches_nil
    (VALID : L.In q M.(states))
    : q ~~~[ [] ]~~> q
  | reaches_char c q0 cs
    (VALID : L.In q0 M.(states))
    (REST : M.(transition) q0 c ~~~[ cs ]~~> q)
    : q0 ~~~[ c :: cs ]~~> q
  where "q0 ~~~[ cs ]~~> q" := (reaches q cs q0).

Lemma reaches_iff_run (q : Q) (cs : list Sigma) (q0 : Q)
  : reaches q cs q0 <-> (L.In q0 M.(states) /\ LabeledTransition.run edge q0 cs q).
Proof.
  split.
  - intros PATH. induction PATH as [VALID | c q0 cs VALID REST [SOURCE PATH]].
    + split; [exact VALID | econs 1].
    + split; [exact VALID | ]. econs 2; [ | exact PATH].
      econs; [exact VALID | exact SOURCE | reflexivity].
  - intros [SOURCE PATH]. revert SOURCE.
    induction PATH as [q' | q' c q'' cs q''' EDGE PATH IH]; intros SOURCE.
    + now econs 1.
    + destruct EDGE as [_ TARGET ->]. econs 2; [exact SOURCE | now eapply IH].
Qed.

Lemma reaches_nil_iff (q : Q) (q' : Q)
  : reaches q' [] q <-> (L.In q M.(states) /\ q = q').
Proof.
  rewrite reaches_iff_run, LabeledTransition.run_nil_iff. reflexivity.
Qed.

Lemma reaches_cons_iff (q : Q) (c : Sigma) (cs : list Sigma) (q0 : Q)
  : reaches q (c :: cs) q0 <-> (L.In q0 M.(states) /\ reaches q cs (M.(transition) q0 c)).
Proof.
  split.
  - intros PATH. now inv PATH.
  - intros [SOURCE PATH]. now econs 2.
Qed.

Lemma reaches_source (q : Q) (cs : list Sigma) (q0 : Q)
  (PATH : reaches q cs q0)
  : L.In q0 M.(states).
Proof.
  rewrite reaches_iff_run in PATH. exact (proj1 PATH).
Qed.

Lemma reaches_target (q : Q) (cs : list Sigma) (q0 : Q)
  (PATH : reaches q cs q0)
  : L.In q M.(states).
Proof.
  rewrite reaches_iff_run in PATH. destruct PATH as [SOURCE PATH].
  eapply LabeledTransition.run_invariant with (P := fun q : Q => L.In q M.(states)); [ | exact SOURCE | exact PATH].
  intros q' c q'' IN EDGE. now destruct EDGE.
Qed.

Lemma reaches_fold (q : Q) (cs : list Sigma) (q0 : Q)
  (PATH : reaches q cs q0)
  : L.fold_left M.(transition) cs q0 = q.
Proof.
  rewrite reaches_iff_run in PATH. destruct PATH as [SOURCE PATH].
  rewrite <- LabeledTransition.functional_run_iff.
  eapply LabeledTransition.run_mono; [ | exact PATH].
  intros q' c q'' EDGE. now destruct EDGE.
Qed.

Lemma reaches_app (q : Q) (xs : list Sigma) (ys : list Sigma) (q0 : Q)
  : reaches q (xs ++ ys) q0 <-> (exists q1, reaches q1 xs q0 /\ reaches q ys q1).
Proof.
  rewrite reaches_iff_run, LabeledTransition.run_app_iff. split.
  - intros (SOURCE & q' & PREFIX & SUFFIX). exists q'. split.
    + now rewrite reaches_iff_run.
    + rewrite reaches_iff_run. split; [ | exact SUFFIX].
      eapply LabeledTransition.run_invariant with (P := fun q : Q => L.In q M.(states)); [ | exact SOURCE | exact PREFIX].
      intros q'' c q''' IN EDGE. now destruct EDGE.
  - intros (q' & PREFIX & SUFFIX). rewrite reaches_iff_run in PREFIX, SUFFIX.
    destruct PREFIX as [SOURCE PREFIX], SUFFIX as [_ SUFFIX]. split; [exact SOURCE | now exists q'].
Qed.

Lemma reaches_deterministic (q : Q) (q' : Q) (cs : list Sigma) (q0 : Q)
  (PATH : reaches q cs q0)
  (PATH' : reaches q' cs q0)
  : q = q'.
Proof.
  rewrite reaches_iff_run in PATH, PATH'.
  eapply LabeledTransition.run_deterministic; [ | exact (proj2 PATH) | exact (proj2 PATH')].
  intros q'' c q''' q'''' EDGE EDGE'. destruct EDGE, EDGE'. congruence.
Qed.

End REACHES.

Context {N : Type} {T : Type} {Q : Type} (G : CFG.t N T) (M : LR0Automaton G Q).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Variant isGood (failure : Q) : Prop :=
  | isGood_intro
    (grammar_valid : isCFG G)
    (failure_fresh : ~ L.In failure M.(states))
    (start_closed : L.In M.(start_state) M.(states))
    (final_closed : L.In M.(final_state) M.(states))
    (transition_closed : forall q, forall c, L.In q M.(states) -> (L.In (M.(transition) q c) M.(states) \/ M.(transition) q c = failure))
    (failure_absorbing : forall c, M.(transition) failure c = failure)
    (reduce_valid : forall q, forall lhs, forall rhs, L.In q M.(states) -> L.In (lhs, rhs) (M.(reduce) q) -> exists A, lhs = inl A /\ L.In (A, rhs) (production_rules (G_aug G))).

Lemma reaches_fold_iff (failure : Q) (q : Q) (cs : list Sigma) (q0 : Q)
  (GOOD : isGood failure)
  (SOURCE : L.In q0 M.(states))
  (TARGET : L.In q M.(states))
  : reaches M q cs q0 <-> L.fold_left M.(transition) cs q0 = q.
Proof.
  split; [eapply reaches_fold | ].
  destruct GOOD as [GRAMMAR FRESH START FINAL CLOSED ABSORB REDUCE].
  assert (FAILURE : forall xs, L.fold_left M.(transition) xs failure = failure).
  { induction xs as [ | c xs IH]; simpl.
    - reflexivity.
    - now rewrite ABSORB.
  }
  revert q0 SOURCE. induction cs as [ | c cs IH]; intros q0 SOURCE EQ; simpl in EQ.
  - subst q0. now econs 1.
  - econs 2; [exact SOURCE | ]. eapply IH; [ | exact EQ].
    pose proof (CLOSED q0 c SOURCE) as [VALID | DEAD]; [exact VALID | ].
    rewrite DEAD, FAILURE in EQ. subst q. contradiction.
Qed.

Variant can_reduce (q : Q) (t : T_aug T) (A : N_aug N) (rhs : list Sigma) : Prop :=
  | can_reduce_intro
    (STATE : L.In q M.(states))
    (REDUCE : L.In (inl A, rhs) (M.(reduce) q))
    : can_reduce q t A rhs.

End METHODS.

Notation "q0 ~~~[ cs ]~~>*( M ) q" := (reaches M q cs q0).

Section STATE_RENAMING.

Context {Q : Type} {Sigma : Type} (M : LR0Automaton' Q Sigma).

Let rename_Q_hasEqDec : hasEqDec Q :=
  M.(state_hasEqDec).

#[local] Existing Instance rename_Q_hasEqDec.

Definition rename_encode : Q -> nat :=
  StateNumbering.encode M.(states).

Definition rename_decode : nat -> option Q :=
  StateNumbering.decode M.(states).

Definition rename_transition : nat -> Sigma -> nat :=
  let HACK go := go rename_encode rename_decode in
  HACK $ fun encode => fun decode => fun n => fun c => maybe 0 (fun q => encode (M.(transition) q c)) (decode n).

Definition rename_reduce : nat -> list (Sigma * list Sigma) :=
  let HACK go := go rename_decode in
  HACK $ fun decode => fun n => maybe [] M.(reduce) (decode n).

Definition rename_states : LR0Automaton' nat Sigma :=
  let qs := StateNumbering.elements M.(states) in
  let HACK go := go (fun q => maybe 0 S (list_index q qs)) in
  HACK $ fun encode =>
  let HACK decode := mk nat_hasEqDec (L.seq 1 (length qs)) (encode M.(start_state)) (fun n => fun c => maybe 0 (fun q => encode (M.(transition) q c)) (decode n)) (encode M.(final_state)) (fun n => maybe [] M.(reduce) (decode n)) in
  HACK $ fun n =>
    match n with
    | O => None
    | S i => L.nth_error qs i
    end.

Lemma rename_encode_valid (q : Q)
  : L.In (rename_encode q) rename_states.(states) <-> L.In q M.(states).
Proof.
  split.
  - intros IN. destruct (L.in_dec rename_Q_hasEqDec q M.(states)) as [VALID | INVALID]; [exact VALID | ].
    assert (ZERO : rename_encode q = 0) by now setoid_rewrite StateNumbering.encode_zero.
    rewrite ZERO in IN. exfalso. eapply StateNumbering.zero_fresh. exact IN.
  - eapply StateNumbering.encode_closed.
Qed.

Lemma rename_transition_encode (q : Q) (c : Sigma)
  (IN : L.In q M.(states))
  : rename_transition (rename_encode q) c = rename_encode (M.(transition) q c).
Proof.
  unfold rename_transition. cbv beta zeta delta [B.dollar].
  unfold rename_decode, rename_encode. rewrite StateNumbering.decode_encode by exact IN. reflexivity.
Qed.

Lemma rename_reduce_encode (q : Q)
  (IN : L.In q M.(states))
  : rename_reduce (rename_encode q) = M.(reduce) q.
Proof.
  unfold rename_reduce. cbv beta zeta delta [B.dollar].
  unfold rename_decode, rename_encode. rewrite StateNumbering.decode_encode by exact IN. reflexivity.
Qed.

Theorem rename_states_reaches (cs : list Sigma) (source : Q) (target : Q)
  (SOURCE : L.In source M.(states))
  (TARGET : L.In target M.(states))
  : rename_encode source ~~~[ cs ]~~>*( rename_states ) rename_encode target <-> source ~~~[ cs ]~~>*( M ) target.
Proof.
  set (decode := fun n : nat => maybe source id (rename_decode n)).
  assert (DECODE : forall n : nat, L.In n rename_states.(states) -> L.In (decode n) M.(states) /\ rename_encode (decode n) = n).
  { intros n IN. obtain (q & SPEC) with IN by StateNumbering.decode_range.
    unfold decode, rename_decode. rewrite SPEC. simpl. now rewrite_prj1 <- StateNumbering.decode_spec.
  }
  assert (INVERSE : forall q : Q, L.In q M.(states) -> decode (rename_encode q) = q).
  { intros q IN. unfold decode, rename_decode, rename_encode.
    rewrite StateNumbering.decode_encode by exact IN. reflexivity.
  }
  assert (HOM : LabeledTransition.isHomomorphism (edge M) (edge rename_states) rename_encode).
  { intros q c q' [IN IN' STEP]. econs.
    - now rewrite rename_encode_valid.
    - now rewrite rename_encode_valid.
    - change (rename_encode q' = rename_transition (rename_encode q) c).
      rewrite rename_transition_encode by exact IN. now rewrite STEP.
  }
  assert (HOM' : LabeledTransition.isHomomorphism (edge rename_states) (edge M) decode).
  { intros n c n' [IN IN' STEP].
    obtain (VALID & ENCODE) with IN by DECODE.
    obtain (VALID' & ENCODE') with IN' by DECODE.
    change (n' = rename_transition n c) in STEP.
    rewrite <- ENCODE, rename_transition_encode in STEP by exact VALID.
    assert (NEXT : L.In (M.(transition) (decode n) c) M.(states)).
    { rewrite <- rename_encode_valid, <- STEP. exact IN'. }
    econs; [exact VALID | exact VALID' | ].
    eapply StateNumbering.encode_injective with (states := M.(states)); [exact VALID' | exact NEXT | ].
    change (rename_encode (decode n') = rename_encode (M.(transition) (decode n) c)). congruence.
  }
  assert (SOURCE' : decode (rename_encode source) = source) by now eapply INVERSE.
  assert (TARGET' : decode (rename_encode target) = target) by now eapply INVERSE.
  pose proof (LabeledTransition.isomorphism_run (edge M) (edge rename_states) rename_encode decode source cs target HOM HOM' SOURCE' TARGET') as RUN.
  now rewrite !reaches_iff_run, rename_encode_valid, <- RUN.
Qed.

End STATE_RENAMING.

Section STATE_RENAMING_SPEC.

Context {N : Type} {T : Type} {Q : Type} (G : CFG.t N T) (M : LR0Automaton G Q).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Let rename_spec_Q_hasEqDec : hasEqDec Q :=
  M.(state_hasEqDec).

#[local] Existing Instance rename_spec_Q_hasEqDec.

Theorem rename_states_isGood (failure : Q)
  (GOOD : isGood G M failure)
  : isGood G (rename_states M) 0.
Proof.
  destruct GOOD as [GRAMMAR FRESH START FINAL CLOSED ABSORB REDUCE]. econs.
  - exact GRAMMAR.
  - eapply StateNumbering.zero_fresh.
  - now eapply StateNumbering.encode_closed.
  - now eapply StateNumbering.encode_closed.
  - intros n c IN. obtain (q & DECODE) with IN by StateNumbering.decode_range.
    change (rename_decode M n = Some q) in DECODE.
    change (L.In (rename_transition M n c) (StateNumbering.numbers M.(states)) \/ rename_transition M n c = 0).
    unfold rename_transition. cbv beta zeta delta [B.dollar]. rewrite DECODE. simpl.
    pose proof (StateNumbering.encode_bound M.(states) (M.(transition) q c)) as [ZERO | VALID]; eauto.
  - reflexivity.
  - intros n lhs rhs IN RED. obtain (q & DECODE) with IN by StateNumbering.decode_range.
    change (rename_decode M n = Some q) in DECODE.
    change (L.In (lhs, rhs) (rename_reduce M n)) in RED.
    unfold rename_reduce in RED. cbv beta zeta delta [B.dollar] in RED. rewrite DECODE in RED. simpl in RED.
    obtain (VALID & EQ) with DECODE by StateNumbering.decode_spec.
    eapply REDUCE; eauto.
Qed.

Theorem rename_states_can_reduce (q : Q) (t : T_aug T) (A : N_aug N) (rhs : list Sigma)
  (IN : L.In q M.(states))
  : can_reduce G (rename_states M) (rename_encode M q) t A rhs <-> can_reduce G M q t A rhs.
Proof.
  split.
  - intros [STATE REDUCE]. change (L.In (inl A, rhs) (rename_reduce M (rename_encode M q))) in REDUCE.
    rewrite rename_reduce_encode in REDUCE by exact IN. now econs.
  - intros [STATE REDUCE]. econs.
    + now rewrite rename_encode_valid.
    + change (L.In (inl A, rhs) (rename_reduce M (rename_encode M q))). now rewrite rename_reduce_encode by exact IN.
Qed.

End STATE_RENAMING_SPEC.

Section CONSTRUCTION.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Opaque Worklist.closure Worklist.closure_log.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Lemma goto_isItemSet (I : list LR0Item.t) (X : Sigma)
  : ItemCollection.isItemSet (LR0Item.all G) (LR0Item.goto G I X).
Proof.
  rewrite LR0Item.goto_unfold.
  exists (LR0Item.closure_set G (LR0Item.shift G I X)); [reflexivity | ].
  intros i H_i. eapply LR0Item.closure_in_all. exact H_i.
Qed.

Lemma initial_isItemSet
  : ItemCollection.isItemSet (LR0Item.all G) (LR0Item.initial G).
Proof.
  exists (LR0Item.closure_set G [(0, 0)]); [reflexivity | ].
  intros i H_i. eapply LR0Item.closure_in_all. exact H_i.
Qed.

Definition item_discovery : fset (list LR0Item.t) * list (list LR0Item.t * list (list LR0Item.t)) :=
  Worklist.closure_log (ItemCollection.item_next (LR0Item.goto G) (vocabulary (G_aug G))) (ItemCollection.isItemSet (LR0Item.all G)) (ItemCollection.item_domain_closed _ _ _ goto_isItemSet) (ItemCollection.item_domain_finite _) (ItemCollection.item_seeds (LR0Item.initial G)) (ItemCollection.item_seeds_in_domain _ _ initial_isItemSet).

Definition item_states : fset (list LR0Item.t) :=
  fst item_discovery.

Definition item_sets : list (list LR0Item.t) :=
  L.filter nonempty (FSet.data item_states).

Definition encode : list LR0Item.t -> nat :=
  ItemCollection.number item_sets.

Corollary encode_spec (I : list LR0Item.t)
  : encode I = match list_index I item_sets with Some i => S i | None => O end.
Proof.
  apply ItemCollection.number_spec.
Qed.

Definition state_items : nat -> list LR0Item.t :=
  ItemCollection.decode item_sets.

Definition construct_rows : list (list (Sigma * nat)) :=
  ItemCollection.rows (vocabulary (G_aug G)) item_sets encode (snd item_discovery).

Corollary construct_rows_eq
  : construct_rows = L.map (fun I => L.map (fun X => (X, encode (LR0Item.goto G I X))) (vocabulary (G_aug G))) item_sets.
Proof.
  exact (ItemCollection.rows_eq _ _ _ _ goto_isItemSet initial_isItemSet).
Qed.

Corollary construct_rows_spec (i : nat) (I : list LR0Item.t)
  (LOOKUP : L.nth_error item_sets i = Some I)
  : L.nth_error construct_rows i = Some (L.map (fun X => (X, encode (LR0Item.goto G I X))) (vocabulary (G_aug G))).
Proof.
  rewrite construct_rows_eq, L.nth_error_map, LOOKUP. reflexivity.
Qed.

Definition transition_index (rows : list (list (Sigma * nat))) : fpmap BinNums.N (list (Sigma * nat)) :=
  FPM.of_list (L.mapi_from (fun q => fun row => (N.of_nat q, L.filter (fun entry => negb (Nat.eqb (snd entry) 0)) row)) 0 rows).

Lemma transition_index_spec (rows : list (list (Sigma * nat))) (q : nat)
  : FPM.lookup (N.of_nat q) (transition_index rows) = option_map (L.filter (fun entry => negb (Nat.eqb (snd entry) 0))) (L.nth_error rows q).
Proof.
  unfold transition_index.
  assert (VALUE : forall row, L.In (N.of_nat q, row) (L.mapi_from (fun q => fun row => (N.of_nat q, L.filter (fun entry => negb (Nat.eqb (snd entry) 0)) row)) 0 rows) -> exists row', L.nth_error rows q = Some row' /\ row = L.filter (fun entry => negb (Nat.eqb (snd entry) 0)) row').
  { intros row MEMBER. rewrite mapi_from_spec in MEMBER. destruct MEMBER as (q' & row' & INDEX & EQ).
    simpl in EQ. injection EQ as EQ_Q EQ_ROW. assert (SAME : q' = q) by lia.
    subst q'. exists row'. split; [exact INDEX | now symmetry].
  }
  destruct (L.nth_error rows q) as [row | ] eqn: INDEX.
  - assert (MEMBER : L.In (N.of_nat q, L.filter (fun entry => negb (Nat.eqb (snd entry) 0)) row) (L.mapi_from (fun q => fun row => (N.of_nat q, L.filter (fun entry => negb (Nat.eqb (snd entry) 0)) row)) 0 rows)).
    { rewrite mapi_from_spec. exists q, row. split; [exact INDEX | reflexivity]. }
    obtain (row' & LOOKUP) with MEMBER by FPM.lookup_of_list_complete.
    obtain FOUND with LOOKUP by FPM.lookup_of_list_sound.
    obtain (row'' & INDEX' & EQ) with FOUND by VALUE. injection INDEX' as <-.
    now rewrite LOOKUP, EQ.
  - destruct (FPM.lookup _ _) as [row | ] eqn: LOOKUP; [ | reflexivity].
    obtain FOUND with LOOKUP by FPM.lookup_of_list_sound.
    obtain (row' & INDEX' & _) with FOUND by VALUE. discriminate INDEX'.
Qed.

Definition indexed_transition (rows : list (list (Sigma * nat))) : nat -> Sigma -> nat :=
  let HACK go := go (transition_index rows) in
  HACK $ fun index => fun q =>
  let HACK go := go (maybe [] id (FPM.lookup (N.of_nat q) index)) in
  HACK $ fun row => fun X => maybe 0 snd (L.find (fun entry => Prelude.eqb (fst entry) X) row).

Lemma indexed_transition_spec (rows : list (list (Sigma * nat))) (q : nat) (X : Sigma)
  : indexed_transition rows q X = maybe 0 (fun row => maybe 0 snd (L.find (fun entry => Prelude.eqb (fst entry) X) (L.filter (fun entry => negb (Nat.eqb (snd entry) 0)) row))) (L.nth_error rows q).
Proof.
  unfold indexed_transition, B.dollar. rewrite transition_index_spec.
  destruct (L.nth_error rows q); reflexivity.
Qed.

Definition construct_transition : nat -> Sigma -> nat :=
  indexed_transition ([] :: construct_rows).

Lemma sparse_transition_row_spec (f : Sigma -> nat) (alphabet : list Sigma) (X : Sigma)
  : maybe 0 snd (L.find (fun entry => Prelude.eqb (fst entry) X) (L.filter (fun entry => negb (Nat.eqb (snd entry) 0)) (L.map (fun Y => (Y, f Y)) alphabet))) = if L.existsb (Prelude.eqb X) alphabet then f X else 0.
Proof.
  destruct (L.existsb (Prelude.eqb X) alphabet) eqn: SYMBOL.
  - assert (IN : L.In X alphabet).
    { rewrite L.existsb_exists in SYMBOL. destruct SYMBOL as (Y & IN & EQ).
      rewrite eqb_eq in EQ. now subst Y.
    }
    eapply find_key_filter_map with (f := f) (p := fun n => negb (Nat.eqb n 0)); [exact IN | ].
    intros ZERO. now rewrite negb_false_iff, Nat.eqb_eq in ZERO.
  - rewrite L.filter_map_swap, find_key_map_absent; [reflexivity | ]. intros IN.
    rewrite L.filter_In in IN. destruct IN as [IN _].
    assert (PRESENT : L.existsb (Prelude.eqb X) alphabet = true).
    { rewrite L.existsb_exists. exists X. split; [exact IN | now rewrite eqb_eq]. }
    rewrite PRESENT in SYMBOL. discriminate.
Qed.

Lemma indexed_transition_map_spec {Item : Type} (Is : list (list Item)) (alphabet : list Sigma) (step : list Item -> Sigma -> nat) (q : nat) (X : Sigma)
  : indexed_transition ([] :: L.map (fun I => L.map (fun X => (X, step I X)) alphabet) Is) q X = match q with O => O | S i => match L.nth_error Is i with None => O | Some I' => if L.existsb (Prelude.eqb X) alphabet then step I' X else O end end.
Proof.
  rewrite indexed_transition_spec. destruct q as [ | i]; [reflexivity | ].
  cbn [L.nth_error]. rewrite L.nth_error_map.
  destruct (L.nth_error Is i) as [I | ]; cbn [option_map maybe B.maybe]; [ | reflexivity].
  eapply sparse_transition_row_spec.
Qed.

Lemma construct_transition_spec (q : nat) (X : Sigma)
  : construct_transition q X = match q with O => O | S i => match L.nth_error item_sets i with None => O | Some I' => if L.existsb (Prelude.eqb X) (vocabulary (G_aug G)) then encode (LR0Item.goto G I' X) else O end end.
Proof.
  unfold construct_transition. rewrite construct_rows_eq.
  eapply indexed_transition_map_spec.
Qed.

Definition construct_reduce : nat -> list (Sigma * list Sigma) :=
  let HACK go := go item_sets (LR0Item.reductions G) in
  HACK $ fun Is => fun reductions =>
  let HACK decode := fun q => maybe [] (fun I => map (fun rho => (inl (fst rho), snd rho)) (reductions I)) (decode q) in
  HACK $ fun q =>
  match q with
  | O => None
  | S i => L.nth_error Is i
  end.

Definition construct : LR0Automaton G nat :=
  let HACK go := go item_discovery (vocabulary (G_aug G)) (LR0Item.reductions G) in
  HACK $ fun discovery => fun alphabet => fun reductions =>
  let Is := L.filter nonempty (FSet.data (fst discovery)) in
  let index := FPM.index_map 1 Is in
  let number := fun I => maybe 0 id (FPM.lookup I index) in
  let successors := FPM.of_list (snd discovery) in
  let rows := [] :: L.map (fun I => L.combine alphabet (L.map number (maybe [] id (FPM.lookup I successors)))) Is in
  let HACK decode := mk nat_hasEqDec (L.seq 1 (length Is)) (number (LR0Item.initial G)) (indexed_transition rows) (number LR0Item.final) (fun q => maybe [] (fun I => map (fun rho => (inl (fst rho), snd rho)) (reductions I)) (decode q)) in
  HACK $ fun q =>
  match q with
  | O => None
  | S i => L.nth_error Is i
  end.

Corollary item_states_complete
  : L.In (LR0Item.initial G) (FSet.data item_states) /\ (forall I, forall X, L.In I (FSet.data item_states) -> L.In X (vocabulary (G_aug G)) -> L.In (LR0Item.goto G I X) (FSet.data item_states)).
Proof.
  exact (ItemCollection.item_states_complete _ _ _ _ goto_isItemSet initial_isItemSet).
Qed.

Corollary item_states_spec (I : list LR0Item.t)
  : L.In I (FSet.data item_states) <-> rtc (fun J => fun K => exists X, L.In X (vocabulary (G_aug G)) /\ LR0Item.goto G J X = K) (LR0Item.initial G) I.
Proof.
  exact (ItemCollection.item_states_spec _ _ _ _ goto_isItemSet initial_isItemSet I).
Qed.

Lemma initial_in_item_sets
  : L.In (LR0Item.initial G) item_sets.
Proof.
  pose proof item_states_complete as [INITIAL _].
  unfold item_sets. rewrite L.filter_In. split; [exact INITIAL | ].
  eapply nonempty_of_exists with (x := (0, 0)). eapply LR0Item.initial_contains.
Qed.

Lemma item_sets_closed (I : list LR0Item.t) (X : Sigma)
  (IN : L.In I item_sets)
  (SYMBOL : L.In X (vocabulary (G_aug G)))
  (NONEMPTY : nonempty (LR0Item.goto G I X) = true)
  : L.In (LR0Item.goto G I X) item_sets.
Proof.
  unfold item_sets in *. rewrite L.filter_In in *. destruct IN as [IN _]. split; [ | exact NONEMPTY].
  pose proof item_states_complete as [_ STEP]. eapply STEP; eauto.
Qed.

Lemma encode_bound (I : list LR0Item.t)
  : encode I = 0 \/ L.In (encode I) (L.seq 1 (length item_sets)).
Proof.
  rewrite encode_spec. destruct (list_index I item_sets) as [i | ] eqn: INDEX; [right | now left].
  rewrite L.in_seq. obtain BOUND with INDEX by list_index_bound. lia.
Qed.

Lemma encode_closed (I : list LR0Item.t)
  (IN : L.In I item_sets)
  : L.In (encode I) (L.seq 1 (length item_sets)).
Proof.
  obtain (i & INDEX) with IN by list_index_complete. obtain BOUND with INDEX by list_index_bound.
  rewrite encode_spec, INDEX, L.in_seq. lia.
Qed.

Lemma state_items_encode (I : list LR0Item.t)
  (IN : L.In I item_sets)
  : state_items (encode I) = I.
Proof.
  obtain (i & INDEX) with IN by list_index_complete. obtain OBS with INDEX by list_index_sound.
  rewrite encode_spec. unfold state_items, ItemCollection.decode. rewrite INDEX. now rewrite OBS.
Qed.

Theorem construct_transition_encode (I : list LR0Item.t) (X : Sigma)
  (IN : L.In I item_sets)
  (SYMBOL : L.In X (vocabulary (G_aug G)))
  : (construct.(transition) (encode I) X) = encode (LR0Item.goto G I X).
Proof.
  obtain (i & INDEX) with IN by list_index_complete. obtain OBS with INDEX by list_index_sound.
  change (construct_transition (encode I) X = encode (LR0Item.goto G I X)).
  rewrite encode_spec. rewrite construct_transition_spec. rewrite INDEX, OBS.
  assert (PRESENT : L.existsb (Prelude.eqb X) (vocabulary (G_aug G)) = true).
  { rewrite L.existsb_exists. exists X. split; [exact SYMBOL | now rewrite eqb_eq]. }
  now rewrite PRESENT.
Qed.

Theorem construct_reduce_spec (I : list LR0Item.t) (A : N_aug N) (rhs : list Sigma)
  (IN : L.In I item_sets)
  : L.In (inl A, rhs) (construct.(reduce) (encode I)) <-> (exists i, L.In i I /\ fst i ≠ 0 /\ LR0Item.rule G i = Some (A, rhs) /\ snd i = length rhs).
Proof.
  obtain (j & INDEX) with IN by list_index_complete. obtain OBS with INDEX by list_index_sound.
  change (L.In (inl A, rhs) (construct_reduce (encode I)) <-> (exists i, L.In i I /\ fst i ≠ 0 /\ LR0Item.rule G i = Some (A, rhs) /\ snd i = length (snd (A, rhs)))).
  rewrite encode_spec. unfold construct_reduce, B.dollar. rewrite INDEX, OBS. cbn [maybe B.maybe]. rewrite L.in_map_iff, <- LR0Item.reductions_spec. split.
  - intros ([B omega] & EQ & IN'). now inv EQ.
  - intros IN'. now exists (A, rhs).
Qed.

Lemma final_in_item_sets
  (GOOD : isCFG G)
  : L.In LR0Item.final item_sets.
Proof.
  assert (START : L.In (inl (of_N G.(CFG.start_symbol))) (vocabulary (G_aug G))).
  { rewrite in_vocabulary_iff with (G := G_aug G). simpl. right. rewrite L.in_map_iff.
    exists G.(CFG.start_symbol). split; [reflexivity | now destruct GOOD].
  }
  assert (EOF_IN : L.In (inr EOF) (vocabulary (G_aug G))).
  { rewrite in_vocabulary_iff with (G := G_aug G). now left. }
  pose proof item_states_complete as [INITIAL STEP]. unfold item_sets. rewrite L.filter_In.
  split; [ | reflexivity]. pose proof (LR0Item.initial_final G) as FINAL. rewrite <- FINAL.
  eapply STEP; [ | exact EOF_IN]. eapply STEP; [exact INITIAL | exact START].
Qed.

Theorem construct_isGood
  (GOOD : isCFG G)
  : isGood G construct 0.
Proof.
  econs.
  - exact GOOD.
  - change (~ L.In 0 (L.seq 1 (length item_sets))). rewrite L.in_seq. lia.
  - change (L.In (encode (LR0Item.initial G)) (L.seq 1 (length item_sets))).
    eapply encode_closed. eapply initial_in_item_sets.
  - change (L.In (encode LR0Item.final) (L.seq 1 (length item_sets))).
    eapply encode_closed. now eapply final_in_item_sets.
  - intros q X _. change (L.In (construct_transition q X) (L.seq 1 (length item_sets)) \/ construct_transition q X = 0).
    rewrite construct_transition_spec. destruct q as [ | i]; [now right | ].
    destruct (L.nth_error item_sets i) as [I | ]; [ | now right].
    destruct (L.existsb (Prelude.eqb X) (vocabulary (G_aug G))); [ | now right].
    change (L.In (encode (LR0Item.goto G I X)) (L.seq 1 (length item_sets)) \/ encode (LR0Item.goto G I X) = 0).
    pose proof (encode_bound (LR0Item.goto G I X)) as [FAILURE | CLOSED]; eauto.
  - intros X. change (construct_transition 0 X = 0). exact (construct_transition_spec 0 X).
  - intros q lhs rhs _ IN. change (L.In (lhs, rhs) (construct_reduce q)) in IN.
    unfold construct_reduce, B.dollar in IN. destruct q as [ | i]; [contradiction | ].
    destruct (L.nth_error item_sets i) as [I | ]; [ | contradiction].
    cbn [maybe B.maybe] in IN. rewrite L.in_map_iff in IN. destruct IN as ([A omega] & EQ & IN). inv EQ.
    exists A. split; [reflexivity | ]. eapply LR0Item.reductions_valid with (I := I). exact IN.
Qed.

Corollary item_sets_NoDup
  : L.NoDup item_sets.
Proof.
  unfold item_sets. eapply L.NoDup_filter. eapply fset_NoDup.
Qed.

Lemma state_items_valid (q : nat)
  (VALID : L.In q construct.(states))
  : L.In (state_items q) item_sets.
Proof.
  change (L.In q (L.seq 1 (length item_sets))) in VALID. rewrite L.in_seq in VALID.
  destruct q as [ | i]; [lia | ].
  assert (BOUND : L.nth_error item_sets i ≠ None) by now rewrite L.nth_error_Some; lia.
  destruct (L.nth_error item_sets i) as [I | ] eqn: INDEX; [ | contradiction].
  unfold state_items, ItemCollection.decode. rewrite INDEX. simpl. eapply L.nth_error_In. exact INDEX.
Qed.

Lemma encode_state_items (q : nat)
  (VALID : L.In q construct.(states))
  : encode (state_items q) = q.
Proof.
  change (L.In q (L.seq 1 (length item_sets))) in VALID. rewrite L.in_seq in VALID.
  destruct q as [ | i]; [lia | ].
  assert (BOUND : L.nth_error item_sets i ≠ None) by now rewrite L.nth_error_Some; lia.
  destruct (L.nth_error item_sets i) as [I | ] eqn: INDEX; [ | contradiction].
  rewrite encode_spec. unfold state_items, ItemCollection.decode. rewrite INDEX. simpl.
  rewrite list_index_of_nth_error with (i := i) by eauto using item_sets_NoDup. reflexivity.
Qed.

Lemma encode_empty
  : encode [] = 0.
Proof.
  rewrite encode_spec. destruct (list_index [] item_sets) as [i | ] eqn: INDEX; [ | reflexivity].
  obtain OBS with INDEX by list_index_sound. obtain IN with OBS by L.nth_error_In.
  unfold item_sets in IN. rewrite L.filter_In in IN. destruct IN as [_ NONEMPTY]. discriminate.
Qed.

Lemma item_states_goto_word (I : list LR0Item.t) (cs : list Sigma)
  (IN : L.In I (FSet.data item_states))
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs)
  : L.In (L.fold_left (LR0Item.goto G) cs I) (FSet.data item_states).
Proof.
  pose proof item_states_complete as [_ CLOSED]. revert I IN.
  induction SYMBOLS as [ | X cs SYMBOL SYMBOLS IH]; intros I IN; simpl.
  - exact IN.
  - eapply IH. now eapply CLOSED.
Qed.

Lemma state_items_encode_reachable (I : list LR0Item.t)
  (IN : L.In I (FSet.data item_states))
  : state_items (encode I) = I.
Proof.
  destruct I as [ | i I].
  - now rewrite encode_empty.
  - eapply state_items_encode. unfold item_sets. now rewrite L.filter_In.
Qed.

Lemma construct_transition_reachable (I : list LR0Item.t) (X : Sigma)
  (IN : L.In I (FSet.data item_states))
  (SYMBOL : L.In X (vocabulary (G_aug G)))
  : construct.(transition) (encode I) X = encode (LR0Item.goto G I X).
Proof.
  destruct I as [ | i I].
  - rewrite LR0Item.goto_empty, encode_empty.
    change (construct_transition 0 X = 0). exact (construct_transition_spec 0 X).
  - eapply construct_transition_encode; [ | exact SYMBOL].
    unfold item_sets. now rewrite L.filter_In.
Qed.

Theorem construct_fold (I : list LR0Item.t) (cs : list Sigma)
  (IN : L.In I (FSet.data item_states))
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs)
  : L.fold_left construct.(transition) cs (encode I) = encode (L.fold_left (LR0Item.goto G) cs I).
Proof.
  pose proof item_states_complete as [_ CLOSED].
  eapply fold_left_homomorphism with (P := fun I => L.In I (FSet.data item_states)) (R := fun X => L.In X (vocabulary (G_aug G))).
  - exact CLOSED.
  - exact construct_transition_reachable.
  - exact SYMBOLS.
  - exact IN.
Qed.

Theorem construct_state_items (cs : list Sigma)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs)
  : state_items (L.fold_left construct.(transition) cs construct.(start_state)) = L.fold_left (LR0Item.goto G) cs (LR0Item.initial G).
Proof.
  pose proof item_states_complete as [INITIAL _].
  change (state_items (L.fold_left construct.(transition) cs (encode (LR0Item.initial G))) = L.fold_left (LR0Item.goto G) cs (LR0Item.initial G)).
  rewrite construct_fold by eauto. eapply state_items_encode_reachable. now eapply item_states_goto_word.
Qed.

Theorem construct_reaches_spec (q : nat) (cs : list Sigma)
  (GOOD : isCFG G)
  (VALID : L.In q construct.(states))
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs)
  : construct.(start_state) ~~~[ cs ]~~>*( construct ) q <-> L.fold_left (LR0Item.goto G) cs (LR0Item.initial G) = state_items q.
Proof.
  pose proof item_states_complete as [INITIAL _].
  assert (START : L.In construct.(start_state) construct.(states)).
  { eapply encode_closed. eapply initial_in_item_sets. }
  rewrite reaches_fold_iff with (failure := 0) by eauto using construct_isGood. split.
  - intros EQ. rewrite <- construct_state_items by exact SYMBOLS. now rewrite EQ.
  - intros EQ. change (L.fold_left construct.(transition) cs (encode (LR0Item.initial G)) = q).
    rewrite construct_fold, EQ by eauto. now eapply encode_state_items.
Qed.

Corollary construct_final_items
  (GOOD : isCFG G)
  : state_items construct.(final_state) = LR0Item.final.
Proof.
  eapply state_items_encode. now eapply final_in_item_sets.
Qed.

Theorem construct_EOF_spec (q : nat)
  (GOOD : isCFG G)
  (VALID : L.In q construct.(states))
  : construct.(transition) q (inr EOF) = construct.(final_state) <-> L.In (0, 1) (state_items q).
Proof.
  assert (ITEMS : L.In (state_items q) item_sets) by now eapply state_items_valid.
  assert (EOF_IN : L.In (inr EOF) (vocabulary (G_aug G))).
  { rewrite in_vocabulary_iff with (G := G_aug G). now left. }
  rewrite <- encode_state_items with (q := q) at 1 by exact VALID.
  rewrite construct_transition_encode by eauto.
  destruct (L.in_dec (pair_hasEqdec nat_hasEqDec nat_hasEqDec) (0, 1) (state_items q)) as [IN | ABSENT].
  - rewrite LR0Item.goto_EOF by exact IN. split; eauto.
  - rewrite LR0Item.goto_EOF_absent, encode_empty by exact ABSENT. split; [ | contradiction].
    intros EQ. assert (FINAL : L.In construct.(final_state) (L.seq 1 (length item_sets))).
    { eapply encode_closed. now eapply final_in_item_sets. }
    rewrite <- EQ, L.in_seq in FINAL. lia.
Qed.

Theorem construct_valid_prefix (q : nat) (cs : list Sigma) (i : LR0Item.t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs)
  (PATH : construct.(start_state) ~~~[ cs ]~~>*( construct ) q)
  (IN : L.In i (state_items q))
  : LR0Item.valid_prefix G cs i.
Proof.
  assert (VALID : L.In q construct.(states)) by eauto using reaches_target.
  rewrite construct_reaches_spec in PATH by eauto.
  rewrite <- PATH in IN. eapply LR0Item.goto_word_valid_prefix; eauto.
Qed.

Theorem construct_reduction_sound (q : nat) (cs : list Sigma) (A : N_aug N) (rhs : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs)
  (PATH : construct.(start_state) ~~~[ cs ]~~>*( construct ) q)
  (REDUCE : L.In (inl A, rhs) (construct.(reduce) q))
  : exists alpha, exists z, cs = alpha ++ rhs /\ L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) z /\ rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z).
Proof.
  assert (VALID : L.In q construct.(states)) by eauto using reaches_target.
  rewrite <- encode_state_items with (q := q) in REDUCE by exact VALID.
  rewrite construct_reduce_spec in REDUCE by now eapply state_items_valid.
  destruct REDUCE as (i & IN & INDEX & RULE & DONE).
  eapply LR0Item.valid_prefix_reduction; [ | exact RULE | exact DONE].
  eapply construct_valid_prefix; eauto.
Qed.

Theorem construct_item_spec (q : nat) (cs : list Sigma) (i : LR0Item.t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs)
  (PATH : construct.(start_state) ~~~[ cs ]~~>*( construct ) q)
  : L.In i (state_items q) <-> LR0Item.valid_prefix G cs i.
Proof.
  assert (VALID : L.In q construct.(states)) by eauto using reaches_target.
  rewrite construct_reaches_spec in PATH by eauto.
  rewrite <- PATH. now eapply LR0Item.goto_word_valid_prefix_iff.
Qed.

Theorem construct_reduction_context (q : nat) (cs : list Sigma) (A : N_aug N) (rhs : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs)
  (PATH : construct.(start_state) ~~~[ cs ]~~>*( construct ) q)
  (PRODUCTION : L.In (A, rhs) (production_rules (G_aug G)))
  (SOURCE : A ≠ start_symbol')
  : L.In (inl A, rhs) (construct.(reduce) q) <-> (exists alpha, exists z, cs = alpha ++ rhs /\ L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) z /\ rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z)).
Proof.
  split; [eapply construct_reduction_sound; eauto | ].
  intros (alpha & z & EQ & ALPHA & Z & DERIVES).
  obtain (r & RULE) with PRODUCTION by L.In_nth_error.
  assert (INDEX : (r ≠ 0)%type).
  { intros ZERO. subst r. simpl in RULE. now inv RULE. }
  assert (PREFIX : LR0Item.valid_prefix G cs (r, length rhs)).
  { eapply LR0Item.valid_prefix_intro with (A := A) (beta := rhs) (omega := []) (alpha := alpha) (z := z); eauto.
    now rewrite L.app_nil_r.
  }
  assert (VALID : L.In q construct.(states)) by eauto using reaches_target.
  rewrite <- encode_state_items with (q := q) by exact VALID.
  rewrite construct_reduce_spec by now eapply state_items_valid.
  exists (r, length rhs). splits; eauto.
  now rewrite construct_item_spec with (cs := cs).
Qed.

Lemma construct_transition_symbol (q : nat) (X : Sigma)
  (TARGET : construct.(transition) q X ≠ 0)
  : L.In X (vocabulary (G_aug G)).
Proof.
  change (construct_transition q X ≠ 0)%type in TARGET.
  rewrite construct_transition_spec in TARGET. destruct q as [ | i]; [contradiction | ].
  destruct (L.nth_error item_sets i) as [I | ]; [ | contradiction].
  destruct (L.existsb (Prelude.eqb X) (vocabulary (G_aug G))) eqn: SYMBOL; [ | contradiction].
  rewrite L.existsb_exists in SYMBOL. destruct SYMBOL as (Y & IN & EQ). rewrite eqb_eq in EQ. now subst Y.
Qed.

Lemma construct_transition_source (q : nat) (X : Sigma)
  (TARGET : construct.(transition) q X ≠ 0)
  : L.In q construct.(states).
Proof.
  change (construct_transition q X ≠ 0)%type in TARGET.
  rewrite construct_transition_spec in TARGET. destruct q as [ | i]; [contradiction | ].
  destruct (L.nth_error item_sets i) as [I | ] eqn: ITEMS; [ | contradiction].
  assert (BOUND : i < length item_sets).
  { rewrite <- L.nth_error_Some. rewrite ITEMS. discriminate. }
  change (L.In (S i) (L.seq 1 (length item_sets))). rewrite L.in_seq. lia.
Qed.

Lemma construct_reduce_source (q : nat) (rho : Sigma * list Sigma)
  (REDUCE : L.In rho (construct.(reduce) q))
  : L.In q construct.(states).
Proof.
  change (L.In rho (construct_reduce q)) in REDUCE.
  unfold construct_reduce, B.dollar in REDUCE. destruct q as [ | i]; [contradiction | ].
  destruct (L.nth_error item_sets i) as [I | ] eqn: ITEMS; [ | contradiction].
  assert (BOUND : i < length item_sets).
  { rewrite <- L.nth_error_Some. rewrite ITEMS. discriminate. }
  change (L.In (S i) (L.seq 1 (length item_sets))). rewrite L.in_seq. lia.
Qed.

Lemma construct_reaches_symbols (q : nat) (cs : list Sigma) (q0 : nat)
  (PATH : q0 ~~~[ cs ]~~>*( construct ) q)
  : L.Forall (fun X => L.In X (vocabulary (G_aug G))) cs.
Proof.
  induction PATH as [VALID | X source cs VALID REST IH].
  - econs.
  - econs; [ | exact IH].
    eapply construct_transition_symbol with (q := source). intros ZERO.
    obtain SOURCE with REST by reaches_source. rewrite ZERO in SOURCE.
    change (L.In 0 (L.seq 1 (length item_sets))) in SOURCE. rewrite L.in_seq in SOURCE. lia.
Qed.

Lemma construct_reachable (q : nat)
  (GOOD : isCFG G)
  (STATE : L.In q (construct).(states))
  : exists gamma, L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma /\ reaches (construct) q gamma (construct).(start_state).
Proof.
  obtain ITEMS with STATE by state_items_valid.
  unfold item_sets in ITEMS. rewrite L.filter_In in ITEMS. destruct ITEMS as [ITEMS NONEMPTY].
  rewrite item_states_spec in ITEMS.
  assert (WORDS : exists gamma, L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma /\ L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G) = state_items q).
  { clear NONEMPTY. induction ITEMS as [ | I J PATH IH (X & SYMBOL & <-)].
    - exists []. split; [econs | reflexivity].
    - destruct IH as (gamma & VALID & EQ). exists (gamma ++ [X]). split.
      + rewrite L.Forall_app. split; [exact VALID | ]. econs; [exact SYMBOL | econs].
      + rewrite L.fold_left_app. simpl. now f_equal.
  }
  destruct WORDS as (gamma & VALID & EQ). exists gamma. split; [exact VALID | ].
  now rewrite construct_reaches_spec.
Qed.

Lemma construct_realization (q : nat) (gamma : list (N_aug N + T_aug T))
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma)
  (PATH : reaches (construct) q gamma (construct).(start_state))
  : exists z, L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z /\ rtc (rm_derive G) [inl start_symbol'] (gamma ++ map inr z).
Proof.
  assert (STATE : L.In q construct.(states)) by eauto using reaches_target.
  obtain ITEMS with STATE by state_items_valid.
  unfold item_sets in ITEMS. rewrite L.filter_In in ITEMS. destruct ITEMS as [_ NONEMPTY].
  destruct (state_items q) as [ | i items] eqn: ITEMS; [discriminate | ].
  eapply valid_prefix_realization with (i := i); [exact GOOD | exact PRODUCTIVE | ].
  eapply construct_valid_prefix; eauto.
  rewrite ITEMS. now left.
Qed.

Lemma state_items_epsilon_closed (q : nat) (i : LR0Item.t) (j : LR0Item.t)
  (STATE : L.In q construct.(states))
  (ITEM : L.In i (state_items q))
  (EDGE : L.In j (LR0Item.epsilon G i))
  : L.In j (state_items q).
Proof.
  obtain ITEMS with STATE by state_items_valid.
  unfold item_sets in ITEMS. rewrite L.filter_In in ITEMS. destruct ITEMS as [ITEMS _].
  rewrite item_states_spec in ITEMS.
  assert (CLOSED : forall I, rtc (fun J => fun K => exists X, L.In X (vocabulary (G_aug G)) /\ LR0Item.goto G J X = K) (LR0Item.initial G) I -> forall k, forall l, L.In k I -> L.In l (LR0Item.epsilon G k) -> L.In l I).
  { intros I PATH. induction PATH as [ | I J PATH IH (X & SYMBOL & <-)]; intros k l IN NEXT.
    - change (L.In l (LR0Item.closure G [(0, 0)])).
      eapply LR0Item.closure_closed; [exact IN | exact NEXT].
    - rewrite LR0Item.goto_unfold in IN |- *.
      eapply LR0Item.closure_closed; [exact IN | exact NEXT].
  }
  eapply CLOSED; [exact ITEMS | exact ITEM | exact EDGE].
Qed.

Lemma construct_item_transition (q : nat) (i : LR0Item.t) (X : Sigma)
  (GOOD : isCFG G)
  (STATE : L.In q construct.(states))
  (ITEM : L.In i (state_items q))
  (NEXT : LR0Item.next G i = Some X)
  : L.In (construct.(transition) q X) construct.(states) /\ L.In (LR0Item.advance i) (state_items (construct.(transition) q X)).
Proof.
  assert (SYMBOL : L.In X (vocabulary (G_aug G))).
  { unfold LR0Item.next, B.dollar in NEXT. destruct (LR0Item.rule G i) as [[A rhs] | ] eqn: RULE; [ | discriminate].
    assert (PRODUCTION : L.In (A, rhs) (production_rules (G_aug G))).
    { eapply L.nth_error_In. exact RULE. }
    obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with PRODUCTION by RULES.
    rewrite L.Forall_forall in RHS. eapply RHS. eapply L.nth_error_In. exact NEXT.
  }
  obtain ADVANCE with ITEM NEXT by LR0Item.goto_contains.
  assert (IN : L.In (LR0Item.goto G (state_items q) X) item_sets).
  { eapply item_sets_closed; [now eapply state_items_valid | exact SYMBOL | ].
    eapply nonempty_of_exists. exact ADVANCE.
  }
  assert (STEP : construct.(transition) q X = encode (LR0Item.goto G (state_items q) X)).
  { rewrite <- encode_state_items with (q := q) at 1 by exact STATE.
    eapply construct_transition_encode; [now eapply state_items_valid | exact SYMBOL].
  }
  rewrite STEP. split; [now eapply encode_closed | ].
  now rewrite state_items_encode.
Qed.

#[local] Opaque item_discovery.

Lemma construct_reduce_nonstart (q : nat) (A : N_aug N) (omega : list Sigma)
  (REDUCE : L.In (inl A, omega) (construct.(reduce) q))
  : A ≠ start_symbol'.
Proof.
  obtain STATE with REDUCE by construct_reduce_source.
  rewrite <- encode_state_items with (q := q) in REDUCE by exact STATE.
  rewrite construct_reduce_spec in REDUCE by now eapply state_items_valid.
  destruct REDUCE as ([r d] & ITEM & INDEX & RULE & DOT). simpl in INDEX.
  destruct r as [ | r]; [now contradiction INDEX | ].
  eapply LR0Item.rules_succ_nonstart. exact RULE.
Qed.

Lemma construct_start_accept_path
  (GOOD : isCFG G)
  : reaches construct construct.(final_state) [inl (of_N G.(CFG.start_symbol)); inr EOF] construct.(start_state).
Proof.
  obtain [_ _ _ FINAL _ _ _] with GOOD by construct_isGood.
  assert (START : L.In (inl (of_N G.(CFG.start_symbol))) (vocabulary (G_aug G))).
  { rewrite in_vocabulary_iff with (G := G_aug G). simpl. right. rewrite L.in_map_iff.
    exists G.(CFG.start_symbol). split; [reflexivity | now destruct GOOD].
  }
  assert (EOF_IN : L.In (inr EOF) (vocabulary (G_aug G))).
  { rewrite in_vocabulary_iff with (G := G_aug G). now left. }
  rewrite construct_reaches_spec; [ | exact GOOD | exact FINAL | ].
  - simpl L.fold_left. rewrite LR0Item.initial_final.
    symmetry. eapply construct_final_items. exact GOOD.
  - econs; [exact START | ]. econs; [exact EOF_IN | econs].
Qed.

Lemma construct_path_of_valid_prefix (gamma : list Sigma) (I : LR0Item.t)
  (GOOD : isCFG G)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma)
  (PREFIX : LR0Item.valid_prefix G gamma I)
  : exists q, reaches construct q gamma construct.(start_state) /\ L.In I (state_items q).
Proof.
  assert (ITEM : L.In I (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G))).
  { eapply LR0Item.valid_prefix_complete. exact PREFIX. }
  pose proof (item_states_complete) as [INITIAL _].
  assert (REACHABLE : L.In (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G)) (FSet.data (item_states))).
  { eapply item_states_goto_word; [exact INITIAL | exact SYMBOLS]. }
  assert (ITEMS : L.In (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G)) item_sets).
  { unfold item_sets. rewrite L.filter_In. split; [exact REACHABLE | ].
    eapply nonempty_of_exists. exact ITEM.
  }
  exists (encode (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G))). split.
  - rewrite construct_reaches_spec; [ | exact GOOD | | exact SYMBOLS].
    + symmetry. eapply state_items_encode. exact ITEMS.
    + eapply encode_closed. exact ITEMS.
  - rewrite state_items_encode by exact ITEMS. exact ITEM.
Qed.

Lemma construct_accept_context (q : nat) (gamma : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PATH : reaches construct q gamma construct.(start_state))
  (ACCEPT : construct.(transition) q (inr EOF) ≠ 0)
  : gamma = [inl (of_N G.(CFG.start_symbol))].
Proof.
  obtain STATE with PATH by reaches_target.
  obtain SYMBOLS with PATH by construct_reaches_symbols.
  assert (ITEMS : L.In (state_items q) item_sets) by now eapply state_items_valid.
  assert (ITEM : L.In (0, 1) (state_items q)).
  { destruct (L.in_dec (pair_hasEqdec nat_hasEqDec nat_hasEqDec) (0, 1) (state_items q)) as [ITEM | ABSENT]; [exact ITEM | ].
    rewrite <- encode_state_items with (q := q) in ACCEPT by exact STATE.
    rewrite construct_transition_encode in ACCEPT.
    - rewrite LR0Item.goto_EOF_absent, encode_empty in ACCEPT by exact ABSENT. contradiction.
    - exact ITEMS.
    - rewrite in_vocabulary_iff with (G := G_aug G). now left.
  }
  obtain PREFIX with GOOD PRODUCTIVE SYMBOLS PATH ITEM by construct_valid_prefix.
  destruct PREFIX as [A beta omega alpha z RULE DOT EQ ALPHA Z DERIVES].
  change (Some (start_symbol', [inl (of_N G.(CFG.start_symbol)); inr EOF]) = Some (A, beta ++ omega)) in RULE.
  injection RULE as <- RULE.
  obtain [EMPTY _] with DERIVES by rm_derives_start_context. subst alpha.
  simpl in DOT, EQ. subst gamma.
  destruct beta as [ | X beta]; [discriminate DOT | ].
  destruct beta as [ | X' beta]; simpl in DOT; [ | lia].
  simpl in RULE. injection RULE as ROOT _. now rewrite <- ROOT.
Qed.

Corollary construct_accept_symbol (q : nat) (X : Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PATH : reaches construct q [X] construct.(start_state))
  (ACCEPT : construct.(transition) q (inr EOF) ≠ 0)
  : X = inl (of_N G.(CFG.start_symbol)).
Proof.
  obtain EQ with GOOD PRODUCTIVE PATH ACCEPT by construct_accept_context. now injection EQ.
Qed.

Lemma state_items_set (q : nat)
  (STATE : L.In q construct.(states))
  : exists S : fset LR0Item.t, FSet.data S = state_items q.
Proof.
  obtain ITEMS with STATE by state_items_valid.
  unfold item_sets in ITEMS. rewrite L.filter_In in ITEMS. destruct ITEMS as [ITEMS _].
  rewrite item_states_spec in ITEMS.
  induction ITEMS as [ | I I' ITEMS IH (X & SYMBOL & <-)].
  - exists (LR0Item.closure_set G [(0, 0)]). reflexivity.
  - rewrite LR0Item.goto_unfold. exists (LR0Item.closure_set G (LR0Item.shift G I X)). reflexivity.
Qed.

Lemma state_items_ext (q : nat) (q' : nat)
  (STATE : L.In q construct.(states))
  (STATE' : L.In q' construct.(states))
  (ITEMS : forall I, L.In I (state_items q) <-> L.In I (state_items q'))
  : q = q'.
Proof.
  obtain (S & DATA) with STATE by state_items_set.
  obtain (S' & DATA') with STATE' by state_items_set.
  assert (EQ : FSet.data S = FSet.data S').
  { rewrite <- FS.data_eq_iff, fset_eq_spec. intros I.
    rewrite !InA_eqProp_iff, DATA, DATA'. eapply ITEMS.
  }
  rewrite DATA, DATA' in EQ.
  rewrite <- encode_state_items with (q := q) by exact STATE.
  rewrite <- encode_state_items with (q := q') by exact STATE'.
  now rewrite EQ.
Qed.

Lemma construct_transition_items (q : nat) (X : Sigma)
  (TARGET : construct.(transition) q X ≠ 0)
  : state_items (construct.(transition) q X) = LR0Item.goto G (state_items q) X.
Proof.
  obtain STATE with TARGET by construct_transition_source.
  obtain SYMBOL with TARGET by construct_transition_symbol.
  obtain ITEMS with STATE by state_items_valid.
  assert (STEP : construct.(transition) q X = encode (LR0Item.goto G (state_items q) X)).
  { rewrite <- encode_state_items with (q := q) at 1 by exact STATE.
    eapply construct_transition_encode; [exact ITEMS | exact SYMBOL].
  }
  rewrite STEP. eapply state_items_encode_reachable.
  pose proof item_states_complete as [_ CLOSED].
  eapply CLOSED; [ | exact SYMBOL]. unfold item_sets in ITEMS.
  rewrite L.filter_In in ITEMS. exact (proj1 ITEMS).
Qed.

Theorem construct_incoming_unique (q : nat) (q' : nat) (X : Sigma) (X' : Sigma)
  (TARGET : construct.(transition) q X ≠ 0)
  (SAME : construct.(transition) q X = construct.(transition) q' X')
  : X = X'.
Proof.
  assert (TARGET' : construct.(transition) q' X' ≠ 0) by now rewrite <- SAME.
  assert (ITEMS : LR0Item.goto G (state_items q) X = LR0Item.goto G (state_items q') X').
  { rewrite <- construct_transition_items by exact TARGET.
    rewrite <- construct_transition_items by exact TARGET'. now rewrite SAME.
  }
  eapply LR0Item.goto_incoming_unique; [ | exact ITEMS].
  intros EMPTY. obtain STATE with TARGET by construct_transition_source.
  obtain SYMBOL with TARGET by construct_transition_symbol.
  obtain SOURCE with STATE by state_items_valid.
  rewrite <- encode_state_items with (q := q) in TARGET by exact STATE.
  rewrite construct_transition_encode in TARGET by assumption.
  rewrite EMPTY, encode_empty in TARGET. contradiction.
Qed.

End CONSTRUCTION.

End LR0.

Module LALR1 <: Automaton.

Import FactsAboutCFG.

#[local] Infix "\in" := E.In.

#[universes(template), projections(primitive)]
Record LALR1Automaton' {Q : Type} {Sigma : Type} : Type :=
  mk
  { lr0 : LR0.LR0Automaton' Q Sigma
  ; lookahead (q : Q) (production : Sigma * list Sigma) : list Sigma
  } as M.

#[global] Arguments LALR1Automaton' : clear implicits.
#[global] Arguments mk {Q} {Sigma}.

#[universes(polymorphic=yes)]
Definition t@{u0 u1 | } (Q : Type@{u0}) (Sigma : Type@{u1}) : Type@{max(u0, u1, Set + 1)} :=
  LALR1Automaton' Q Sigma.

Definition LALR1Automaton {N : Type} {T : Type} (G : CFG.t N T) (Q : Type) : Type :=
  LALR1.t Q (N_aug N + T_aug T).

Section METHODS.

Definition reaches {Q : Type} {Sigma : Type} (M : LALR1Automaton' Q Sigma) : Q -> list Sigma -> Q -> Prop :=
  LR0.reaches M.(lr0).

Section LOOKAHEAD_SEMANTICS.

Context {N : Type} {T : Type} {Q : Type} (G : CFG.t N T) (M : LR0.LR0Automaton G Q).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Transition := (Q * N_aug N)%type.

Variant nonterminal_transition (source : Transition) : Prop :=
  | nonterminal_transition_intro
    (STATE : L.In (fst source) M.(LR0.states))
    (DECLARED : L.In (snd source) (nonterminal_symbols (G_aug G)))
    (NEXT : L.In (M.(LR0.transition) (fst source) (inl (snd source))) M.(LR0.states))
    : nonterminal_transition source.

Inductive nullable_read (q : Q) (t : T_aug T) : Prop :=
  | nullable_read_terminal
    (TERMINAL : L.In t (terminal_symbols (G_aug G)))
    (TARGET : L.In (M.(LR0.transition) q (inr t)) M.(LR0.states))
    : nullable_read q t
  | nullable_read_nonterminal (A : N_aug N)
    (TRANSITION : nonterminal_transition (q, A))
    (NULLABLE : isNullable G [inl A])
    (REST : nullable_read (M.(LR0.transition) q (inl A)) t)
    : nullable_read q t.

Variant includes_context (target : Transition) (source : Transition) : Prop :=
  | includes_context_intro (beta : list Sigma) (gamma : list Sigma)
    (TARGET : nonterminal_transition target)
    (SOURCE : nonterminal_transition source)
    (PATH : L.fold_left M.(LR0.transition) beta (fst source) = fst target)
    (RULE : L.In (snd source, beta ++ inl (snd target) :: gamma) (production_rules (G_aug G)))
    (NULLABLE : isNullable G gamma)
    : includes_context target source.

Variant follow_context (source : Transition) (t : T_aug T) : Prop :=
  | follow_context_intro (target : Transition)
    (INCLUDES : rtc includes_context source target)
    (TARGET : nonterminal_transition target)
    (READ : nullable_read (M.(LR0.transition) (fst target) (inl (snd target))) t)
    : follow_context source t.

Variant reduction_context (q : Q) (A : N_aug N) (rhs : list Sigma) (t : T_aug T) : Prop :=
  | reduction_context_intro (p : Q)
    (STATE : L.In q M.(LR0.states))
    (REDUCE : L.In (inl A, rhs) (M.(LR0.reduce) q))
    (RULE : L.In (A, rhs) (production_rules (G_aug G)))
    (TRANSITION : nonterminal_transition (p, A))
    (PATH : L.fold_left M.(LR0.transition) rhs p = q)
    (FOLLOW : follow_context (p, A) t)
    : reduction_context q A rhs t.

Variant grammar_follow (source : Transition) (t : T_aug T) : Prop :=
  | grammar_follow_intro (alpha : list Sigma) (z : list (T_aug T))
    (TERMINAL : L.In t (terminal_symbols (G_aug G)))
    (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
    (Z : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) z)
    (PATH : LR0.reaches M (fst source) alpha M.(LR0.start_state))
    (DERIVES : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl (snd source) :: inr t :: map inr z))
    : grammar_follow source t.

End LOOKAHEAD_SEMANTICS.

Section NULLABLE_READ_PATH.

Context {N : Type} {T : Type} {Q : Type} (G : CFG.t N T) (M : LR0.LR0Automaton G Q).

Theorem nullable_read_path (q : Q) (t : T_aug T)
  (SOURCE : L.In q M.(LR0.states))
  : nullable_read G M q t <-> (exists gamma, exists q', L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma /\ isNullable G gamma /\ LR0.reaches M q' gamma q /\ L.In t (terminal_symbols (G_aug G)) /\ L.In (M.(LR0.transition) q' (inr t)) M.(LR0.states)).
Proof.
  split.
  - intros READ. revert SOURCE. induction READ as [q t TERMINAL TARGET | q t A TRANSITION NULL READ IH]; intros SOURCE.
    + exists [], q. splits; [econs | econs | now econs 1 | exact TERMINAL | exact TARGET].
    + destruct TRANSITION as [STATE DECLARED NEXT]. cbn [fst snd] in *.
      obtain (gamma & q' & VALID & NULL_GAMMA & PATH & TERMINAL & TARGET) with NEXT by IH.
      exists (inl A :: gamma), q'. splits; [ | | now econs 2 | exact TERMINAL | exact TARGET].
      * econs; [now rewrite in_vocabulary_iff | exact VALID].
      * unfold isNullable in *. eapply rtc_trans with (y := gamma); [ | exact NULL_GAMMA].
        pose proof (derives_closure G gamma [inl A] [] VALID NULL) as [_ DERIVES]. exact DERIVES.
  - intros (gamma & q' & VALID & NULL & PATH & TERMINAL & TARGET).
    unfold isNullable in NULL. rewrite rtc_iff_rtcn in NULL. destruct NULL as [n NULL].
    assert (ALL : forall X, L.In X gamma -> either (fun A => L.In A (nonterminal_symbols (G_aug G)) /\ isNullable G [inl A]) (fun _ => False) X).
    { intros X IN. obtain (A & m & -> & DECLARED & LE & DERIVES) with VALID NULL IN by nullable_implies_nullables.
      split; [exact DECLARED | ]. unfold isNullable. rewrite rtc_iff_rtcn. now exists m.
    }
    clear SOURCE VALID NULL n. induction PATH as [VALID | X q cs VALID REST IH].
    + now econs 1.
    + assert (HEAD : either (fun A => L.In A (nonterminal_symbols (G_aug G)) /\ isNullable G [inl A]) (fun _ => False) X) by now eapply ALL; left.
      destruct X as [A | c]; [destruct HEAD as [DECLARED NULL] | contradiction].
      eapply nullable_read_nonterminal with (A := A).
      * econs; [exact VALID | exact DECLARED | ].
        eapply LR0.reaches_source. exact REST.
      * exact NULL.
      * eapply IH. intros X IN. eapply ALL. now right.
Qed.

End NULLABLE_READ_PATH.

Context {N : Type} {T : Type} {Q : Type} (G : CFG.t N T) (M : LALR1Automaton G Q).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation base := M.(lr0).

Variant isGood (failure : Q) : Prop :=
  | isGood_intro
    (lr0_good : LR0.isGood G base failure)
    (lookahead_valid : forall q, forall production, forall c, L.In q base.(LR0.states) -> L.In production (base.(LR0.reduce) q) -> L.In c (M.(lookahead) q production) -> exists t, c = inr t /\ L.In t (terminal_symbols (G_aug G))).

Variant can_reduce (q : Q) (t : T_aug T) (A : N_aug N) (rhs : list Sigma) : Prop :=
  | can_reduce_intro
    (BASE : LR0.can_reduce G base q t A rhs)
    (LOOKAHEAD : L.In (inr t) (M.(lookahead) q (inl A, rhs)))
    : can_reduce q t A rhs.

End METHODS.

Notation "q0 ---[ cs ]-->*( M ) q" := (reaches M q cs q0).

Section STATE_RENAMING.

Context {Q : Type} {Sigma : Type} (M : LALR1Automaton' Q Sigma).

Definition rename_encode : Q -> nat :=
  LR0.rename_encode M.(lr0).

Definition rename_decode : nat -> option Q :=
  LR0.rename_decode M.(lr0).

Definition rename_lookahead : nat -> (Sigma * list Sigma) -> list Sigma :=
  let HACK go := go rename_decode in
  HACK $ fun decode => fun n => fun production => maybe [] (fun q => M.(lookahead) q production) (decode n).

Definition rename_states : LALR1Automaton' nat Sigma :=
  let qs := @StateNumbering.elements Q M.(lr0).(LR0.state_hasEqDec) M.(lr0).(LR0.states) in
  let HACK go := go (fun q => maybe 0 S (@list_index Q M.(lr0).(LR0.state_hasEqDec) q qs)) in
  HACK $ fun encode =>
  let HACK decode := mk (LR0.mk nat_hasEqDec (L.seq 1 (length qs)) (encode M.(lr0).(LR0.start_state)) (fun n => fun c => maybe 0 (fun q => encode (M.(lr0).(LR0.transition) q c)) (decode n)) (encode M.(lr0).(LR0.final_state)) (fun n => maybe [] M.(lr0).(LR0.reduce) (decode n))) (fun n => fun production => maybe [] (fun q => M.(lookahead) q production) (decode n)) in
  HACK $ fun n =>
    match n with
    | O => None
    | S i => L.nth_error qs i
    end.

Lemma rename_lookahead_encode (q : Q) (production : Sigma * list Sigma)
  (IN : L.In q M.(lr0).(LR0.states))
  : rename_lookahead (rename_encode q) production = M.(lookahead) q production.
Proof.
  unfold rename_lookahead. cbv beta zeta delta [B.dollar].
  unfold rename_decode, rename_encode, LR0.rename_decode, LR0.rename_encode.
  rewrite StateNumbering.decode_encode by exact IN. reflexivity.
Qed.

Corollary rename_states_reaches (cs : list Sigma) (source : Q) (target : Q)
  (SOURCE : L.In source M.(lr0).(LR0.states))
  (TARGET : L.In target M.(lr0).(LR0.states))
  : rename_encode source ---[ cs ]-->*( rename_states ) rename_encode target <-> source ---[ cs ]-->*( M ) target.
Proof.
  now eapply LR0.rename_states_reaches.
Qed.

End STATE_RENAMING.

Section STATE_RENAMING_SPEC.

Context {N : Type} {T : Type} {Q : Type} (G : CFG.t N T) (M : LALR1Automaton G Q).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Let rename_spec_Q_hasEqDec : hasEqDec Q :=
  M.(lr0).(LR0.state_hasEqDec).

#[local] Existing Instance rename_spec_Q_hasEqDec.

Theorem rename_states_isGood (failure : Q)
  (GOOD : isGood G M failure)
  : isGood G (rename_states M) 0.
Proof.
  destruct GOOD as [BASE LOOKAHEAD]. econs.
  - eapply LR0.rename_states_isGood. exact BASE.
  - intros n production c IN RED LOOK. obtain (q & DECODE) with IN by StateNumbering.decode_range.
    change (rename_decode M n = Some q) in DECODE.
    change (L.In production (maybe [] M.(lr0).(LR0.reduce) (rename_decode M n))) in RED.
    change (L.In c (rename_lookahead M n production)) in LOOK.
    unfold rename_lookahead in LOOK. cbv beta zeta delta [B.dollar] in LOOK.
    rewrite DECODE in RED, LOOK. simpl in RED, LOOK.
    obtain (VALID & EQ) with DECODE by StateNumbering.decode_spec.
    eapply LOOKAHEAD; eauto.
Qed.

Theorem rename_states_can_reduce (q : Q) (t : T_aug T) (A : N_aug N) (rhs : list Sigma)
  (IN : L.In q M.(lr0).(LR0.states))
  : can_reduce G (rename_states M) (rename_encode M q) t A rhs <-> can_reduce G M q t A rhs.
Proof.
  split.
  - intros [BASE LOOKAHEAD]. change (LR0.can_reduce G (LR0.rename_states M.(lr0)) (LR0.rename_encode M.(lr0) q) t A rhs) in BASE.
    change (L.In (inr t) (rename_lookahead M (rename_encode M q) (inl A, rhs))) in LOOKAHEAD.
    rewrite LR0.rename_states_can_reduce in BASE by exact IN.
    rewrite rename_lookahead_encode in LOOKAHEAD by exact IN. now econs.
  - intros [BASE LOOKAHEAD]. econs.
    + change (LR0.can_reduce G (LR0.rename_states M.(lr0)) (LR0.rename_encode M.(lr0) q) t A rhs). now rewrite LR0.rename_states_can_reduce by exact IN.
    + change (L.In (inr t) (rename_lookahead M (rename_encode M q) (inl A, rhs))). now rewrite rename_lookahead_encode by exact IN.
Qed.

End STATE_RENAMING_SPEC.

Section CONSTRUCTION.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Node := (nat * nat)%type.
#[local] Abbreviation Production := (N_aug N * list Sigma)%type.

Definition nonterminals : list (N_aug N) :=
  L.nodup (N_aug_hasEqDec N_hasEqDec) (nonterminal_symbols (G_aug G)).

Definition terminals : list (T_aug T) :=
  L.nodup (T_aug_hasEqDec T_hasEqDec) (terminal_symbols (G_aug G)).

Definition encode_node (node : Node) : BinNums.N * BinNums.N :=
  (N.of_nat (fst node), N.of_nat (snd node)).

Definition decode_node (node : BinNums.N * BinNums.N) : Node :=
  (N.to_nat (fst node), N.to_nat (snd node)).

Corollary decode_encode_node (node : Node)
  : decode_node (encode_node node) = node.
Proof.
  destruct node as [q i]. unfold decode_node, encode_node. simpl. now rewrite !Nat2N.id.
Qed.

Corollary encode_decode_node (node : BinNums.N * BinNums.N)
  : encode_node (decode_node node) = node.
Proof.
  destruct node as [q i]. unfold decode_node, encode_node. simpl. now rewrite !N2Nat.id.
Qed.

Section LOOKAHEAD.

Variable M : LR0.LR0Automaton G nat.

Definition node_target : Node -> nat :=
  let HACK go := go nonterminals in
  HACK $ fun symbols => fun node => maybe 0 (fun A => M.(LR0.transition) (fst node) (inl A)) (L.nth_error symbols (snd node)).

Definition transition_nodes : list Node :=
  let HACK go := go nonterminals in
  HACK $ fun symbols =>
  let numbered := L.combine (L.seq 0 (length symbols)) symbols in
  let HACK go := L.flat_map go M.(LR0.states) in
  HACK $ fun q =>
  let step := M.(LR0.transition) q in
  L.map (fun entry => (q, fst entry)) (L.filter (fun entry => negb (Nat.eqb (step (inl (snd entry))) 0)) numbered).

Definition direct_read_row : nat -> list nat :=
  let HACK go := go terminals in
  HACK $ fun symbols =>
  let numbered := L.combine (L.seq 0 (length symbols)) symbols in
  fun q =>
  let step := M.(LR0.transition) q in
  L.map fst (L.filter (fun entry => negb (Nat.eqb (step (inr (snd entry))) 0)) numbered).

Definition direct_read : Node -> list nat :=
  let HACK go := go node_target direct_read_row in
  HACK $ fun target => fun direct => fun node => direct (target node).

Definition reads_rows_with (nullable : N_aug N -> bool) (nodes : list Node) : fpmap nat (list Node) :=
  let HACK go := go nonterminals in
  HACK $ fun symbols =>
  FPM.group (L.map (fun node => (fst node, node)) (L.filter (fun node => maybe false nullable (L.nth_error symbols (snd node))) nodes)).

Definition reads_rows_of : list Node -> fpmap nat (list Node) :=
  reads_rows_with (Nullable.nonterminal G).

Definition reads_rows : fpmap nat (list Node) :=
  reads_rows_of transition_nodes.

Definition reads_dependencies_of (rows : fpmap nat (list Node)) : Node -> list Node :=
  let HACK go := go node_target in
  HACK $ fun target => fun node => maybe [] id (FPM.lookup (target node) rows).

Definition reads_dependencies : Node -> list Node :=
  reads_dependencies_of reads_rows.

Definition read_seeds_of (nodes : list Node) : fpmap Node (fset nat) :=
  let HACK go := go node_target direct_read_row in
  HACK $ fun target => fun direct =>
  let targets := FS.fromList (L.map (fun node => N.of_nat (target node)) nodes) in
  let rows := FPM.tabulate (fun q => FS.fromList (direct (N.to_nat q))) (FSet.data targets) in
  FPM.tabulate (fun node => FPM.lookup_set rows (N.of_nat (target node))) nodes.

Definition read_seeds : fpmap Node (fset nat) :=
  read_seeds_of transition_nodes.

Definition read_table : fpmap Node (fset nat) :=
  let nodes := transition_nodes in
  FPM.fromFSet (Digraph.propagation_facts (read_seeds_of nodes) (FS.fromList nodes) (reads_dependencies_of (reads_rows_of nodes))).

Definition read_sets : Node -> fset nat :=
  FPM.lookup_set read_table.

Definition numbered_occurrences_of (nullable : list Sigma -> bool) : list (nat * (list Sigma * nat)) :=
  let HACK go := go nonterminals in
  HACK $ fun symbols =>
  let HACK go := L.mapMaybe go (Nullable.occurrences_of G nullable) in
  HACK $ fun '(A, beta, A') =>
  liftM2 (fun i => fun i' => (i, (beta, i'))) (list_index A symbols) (list_index A' symbols).

Definition numbered_occurrences : list (nat * (list Sigma * nat)) :=
  numbered_occurrences_of (Nullable.word G).

Definition includes_edges_with (occurrences : fpmap nat (list (list Sigma * nat))) (nodes : list Node) (members : fset Node) : list (Node * Node) :=
  let HACK go := L.flat_map go nodes in
  HACK $ fun source =>
  let HACK go := L.mapMaybe go (maybe [] id (FPM.lookup (snd source) occurrences)) in
  HACK $ fun '(beta, i) =>
  let target := (L.fold_left M.(LR0.transition) beta (fst source), i) in
  if FS.mem target members then Some (target, source) else None.

Definition includes_edges_of : list Node -> fset Node -> list (Node * Node) :=
  includes_edges_with (FPM.group numbered_occurrences).

Definition includes_edges : list (Node * Node) :=
  let nodes := transition_nodes in includes_edges_of nodes (FS.fromList nodes).

Definition includes_dependencies_of (edges : list (Node * Node)) : Node -> list Node :=
  let HACK go := go (FPM.fromList edges) in
  HACK $ fun table => fun node => FSet.data (FPM.lookup_set table node).

Definition includes_dependencies : Node -> list Node :=
  includes_dependencies_of includes_edges.

Definition follow_sets : Node -> fset nat :=
  Digraph.least_solution read_table (FS.fromList transition_nodes) includes_dependencies.

Definition transition_columns_of (nodes : list Node) : fpmap nat (list Node) :=
  FPM.group (L.map (fun node => (snd node, node)) nodes).

Definition transition_columns : fpmap nat (list Node) :=
  transition_columns_of transition_nodes.

Definition lookback_nodes_of (columns : fpmap nat (list Node)) : nat -> Production -> list Node :=
  let HACK go := go nonterminals in
  HACK $ fun symbols => fun q => fun rho =>
  match list_index (fst rho) symbols with
  | None => []
  | Some i => L.filter (fun node => Nat.eqb (L.fold_left M.(LR0.transition) (snd rho) (fst node)) q) (maybe [] id (FPM.lookup i columns))
  end.

Definition lookback_nodes : nat -> Production -> list Node :=
  lookback_nodes_of transition_columns.

Definition reduction_indices : nat -> list nat :=
  let HACK go := go (production_rules (G_aug G)) in
  HACK $ fun rules => fun q =>
  let HACK go := L.mapMaybe go (M.(LR0.reduce) q) in
  HACK $ fun '(lhs, rhs) =>
  match lhs with
  | inl A => list_index (A, rhs) rules
  | inr _ => None
  end.

Definition lookahead_set {A : Type} {A_isPoset : isPoset A} {HsOrd_A : HsOrd A} (follow : Node -> fset A) (lookback : nat -> Production -> list Node) (q : nat) (rho : Production) : fset A :=
  L.fold_right (fun node => FS.union (follow node)) FS.empty (lookback q rho).

Definition lookahead_table_of {A : Type} {A_isPoset : isPoset A} {HsOrd_A : HsOrd A} (follow : Node -> fset A) (lookback : nat -> Production -> list Node) : fpmap (nat * nat) (fset A) :=
  let HACK go := go reduction_indices (production_rules (G_aug G)) in
  HACK $ fun reductions => fun rules =>
  FPM.tabulate (fun '(q, r) => maybe FS.empty (lookahead_set follow lookback q) (L.nth_error rules r)) (L.flat_map (fun q => L.map (fun r => (q, r)) (reductions q)) M.(LR0.states)).

Definition numbered_follow_table (seeds : fpmap Node (fset nat)) (members : fset Node) (reads : Node -> list Node) (includes : Node -> list Node) : fpmap (BinNums.N * BinNums.N) (fset BinNums.N) :=
  let members' := Digraph.transported_nodes encode_node members in
  let reads' := Digraph.propagate_table (Digraph.transported_seed encode_node N.of_nat seeds members) members' (Digraph.transported_adjacency encode_node reads decode_node) in
  FPM.fromFSet (Digraph.propagation_facts reads' members' (Digraph.transported_adjacency encode_node includes decode_node)).

Definition numbered_follow_sets (seeds : fpmap Node (fset nat)) (members : fset Node) (reads : Node -> list Node) (includes : Node -> list Node) : Node -> fset nat :=
  Digraph.decoded_solution encode_node N.to_nat (numbered_follow_table seeds members reads includes).

#[local] Opaque Digraph.propagation_facts.

Lemma numbered_follow_sets_data (seeds : fpmap Node (fset nat)) (members : fset Node) (reads : Node -> list Node) (includes : Node -> list Node) (node : Node)
  : FSet.data (numbered_follow_sets seeds members reads includes node) = FSet.data (Digraph.least_solution (FPM.fromFSet (Digraph.propagation_facts seeds members reads)) members includes node).
Proof.
  change (FSet.data (Digraph.transported_solution_from encode_node members includes decode_node N.to_nat (Digraph.propagate_table (Digraph.transported_seed encode_node N.of_nat seeds members) (Digraph.transported_nodes encode_node members) (Digraph.transported_adjacency encode_node reads decode_node)) node) = FSet.data (Digraph.least_solution (FPM.fromFSet (Digraph.propagation_facts seeds members reads)) members includes node)).
  eapply Digraph.transported_solution_from_data with (encode_x := N.of_nat).
  - eapply decode_encode_node.
  - eapply encode_decode_node.
  - eapply Nat2N.id.
  - eapply N2Nat.id.
  - intros node' i NODE. rewrite Digraph.propagate_table_spec. unfold Digraph.least_solution. rewrite !FPM.fromFSet_correct_eq.
    eapply Digraph.transported_facts_spec.
    + eapply decode_encode_node.
    + eapply encode_decode_node.
    + eapply Nat2N.id.
    + eapply N2Nat.id.
Qed.

Lemma numbered_follow_table_spec (seeds : fpmap Node (fset nat)) (members : fset Node) (reads : Node -> list Node) (includes : Node -> list Node) (node : Node) (i : nat)
  : L.In (N.of_nat i) (FSet.data (Digraph.encoded_solution encode_node (numbered_follow_table seeds members reads includes) node)) <-> L.In i (FSet.data (Digraph.least_solution (FPM.fromFSet (Digraph.propagation_facts seeds members reads)) members includes node)).
Proof.
  rewrite <- numbered_follow_sets_data. unfold numbered_follow_sets. symmetry.
  eapply Digraph.decoded_solution_encoded_spec; [eapply Nat2N.id | eapply N2Nat.id].
Qed.

Definition lookahead_table : fpmap (nat * nat) (fset nat) :=
  let nodes := transition_nodes in
  let members := FS.fromList nodes in
  let nullable := Nullable.nonterminal G in
  let occurrences := FPM.group (numbered_occurrences_of (L.forallb (either nullable (fun _ => false)))) in
  let follow := Digraph.encoded_solution encode_node (numbered_follow_table (read_seeds_of nodes) members (reads_dependencies_of (reads_rows_with nullable nodes)) (includes_dependencies_of (includes_edges_with occurrences nodes members))) in
  FPM.map (FS.map N.to_nat) (lookahead_table_of follow (lookback_nodes_of (transition_columns_of nodes))).

Definition construct_lookahead : nat -> (Sigma * list Sigma) -> list Sigma :=
  let HACK go := go lookahead_table terminals (production_rules (G_aug G)) in
  HACK $ fun table => fun symbols => fun rules => fun q => fun '(lhs, rhs) =>
  match lhs with
  | inr _ => []
  | inl A =>
    match list_index (A, rhs) rules with
    | None => []
    | Some r => L.mapMaybe (fun i => option_map inr (L.nth_error symbols i)) (FSet.data (FPM.lookup_set table (q, r)))
    end
  end.

Lemma transition_nodes_spec (node : Node)
  : L.In node transition_nodes <-> (L.In (fst node) M.(LR0.states) /\ (exists A, L.nth_error nonterminals (snd node) = Some A /\ M.(LR0.transition) (fst node) (inl A) ≠ 0)).
Proof.
  destruct node as [q i]. unfold transition_nodes, B.dollar.
  rewrite L.in_flat_map. cbn [fst snd]. split.
  - intros (q' & STATE & IN). rewrite L.in_map_iff in IN. destruct IN as ([i' A] & EQ & IN).
    injection EQ as <- <-. rewrite L.filter_In, in_combine_seq in IN. destruct IN as [SYMBOL TARGET].
    simpl in TARGET. rewrite negb_true_iff, Nat.eqb_neq in TARGET. split; [exact STATE | now exists A].
  - intros (STATE & A & SYMBOL & TARGET). exists q. split; [exact STATE | ].
    rewrite L.in_map_iff. exists (i, A). split; [reflexivity | ].
    rewrite L.filter_In, in_combine_seq. split; [exact SYMBOL | ].
    simpl. now rewrite negb_true_iff, Nat.eqb_neq.
Qed.

Lemma direct_read_spec (node : Node) (i : nat)
  : L.In i (direct_read node) <-> (exists t, L.nth_error terminals i = Some t /\ M.(LR0.transition) (node_target node) (inr t) ≠ 0).
Proof.
  unfold direct_read, direct_read_row, B.dollar. rewrite L.in_map_iff. split.
  - intros ([i' t] & EQ & IN). simpl in EQ. subst i'.
    rewrite L.filter_In, in_combine_seq in IN. destruct IN as [SYMBOL TARGET].
    simpl in TARGET. rewrite negb_true_iff, Nat.eqb_neq in TARGET. now exists t.
  - intros (t & SYMBOL & TARGET). exists (i, t). split; [reflexivity | ].
    rewrite L.filter_In, in_combine_seq. split; [exact SYMBOL | ].
    simpl. now rewrite negb_true_iff, Nat.eqb_neq.
Qed.

Lemma reads_dependencies_spec (node : Node) (next : Node)
  : L.In next (reads_dependencies node) <-> (L.In next transition_nodes /\ fst next = node_target node /\ (exists A, L.nth_error nonterminals (snd next) = Some A /\ Nullable.nonterminal G A = true)).
Proof.
  unfold reads_dependencies, reads_dependencies_of, reads_rows, reads_rows_of, reads_rows_with, B.dollar. rewrite FPM.in_lookup_group, L.in_map_iff. split.
  - intros (node' & EQ & IN). injection EQ as STATE EQ. subst node'.
    rewrite L.filter_In in IN. destruct IN as [NEXT OBS].
    destruct (L.nth_error nonterminals (snd next)) as [A | ] eqn: SYMBOL; cbn [maybe B.maybe] in OBS; [ | discriminate].
    splits; [exact NEXT | exact STATE | ]. now exists A.
  - intros (NEXT & STATE & A & SYMBOL & NULL). exists next. split.
    + now rewrite STATE.
    + rewrite L.filter_In. split; [exact NEXT | ]. now rewrite SYMBOL.
Qed.

Lemma numbered_occurrences_spec (i : nat) (beta : list Sigma) (i' : nat)
  : L.In (i, (beta, i')) numbered_occurrences <-> (exists A, exists A', L.nth_error nonterminals i = Some A /\ list_index A' nonterminals = Some i' /\ L.In (A, beta, A') (Nullable.occurrences G)).
Proof.
  unfold numbered_occurrences, numbered_occurrences_of, B.dollar. rewrite L.in_mapMaybe_iff. split.
  - intros ([[A beta'] A'] & OCCURRENCE & OBS).
    destruct (list_index A nonterminals) as [j | ] eqn: INDEX; [ | discriminate].
    destruct (list_index A' nonterminals) as [j' | ] eqn: INDEX'; inv OBS.
    exists A, A'. splits; [now eapply list_index_sound | exact INDEX' | exact OCCURRENCE].
  - intros (A & A' & SYMBOL & INDEX' & OCCURRENCE).
    assert (INDEX : list_index A nonterminals = Some i).
    { eapply list_index_of_nth_error; [eapply L.NoDup_nodup | exact SYMBOL]. }
    exists (A, beta, A'). split; [exact OCCURRENCE | ]. now rewrite INDEX, INDEX'.
Qed.

Lemma includes_edges_spec (target : Node) (source : Node)
  : L.In (target, source) includes_edges <-> (L.In source transition_nodes /\ L.In target transition_nodes /\ (exists B, exists beta, exists A, L.nth_error nonterminals (snd source) = Some B /\ list_index A nonterminals = Some (snd target) /\ fst target = L.fold_left M.(LR0.transition) beta (fst source) /\ L.In (B, beta, A) (Nullable.occurrences G))).
Proof.
  unfold includes_edges, includes_edges_of, includes_edges_with, B.dollar. rewrite L.in_flat_map. split.
  - intros (source' & SOURCE & IN).
    rewrite L.in_mapMaybe_iff in IN. destruct IN as ([beta i] & OCCURRENCE & OBS).
    rewrite FPM.in_lookup_group, numbered_occurrences_spec in OCCURRENCE.
    destruct OCCURRENCE as (B & A & SYMBOL & INDEX & OCCURRENCE).
    destruct (FS.mem (L.fold_left M.(LR0.transition) beta (fst source'), i) (FS.fromList transition_nodes)) eqn: TARGET; inv OBS.
    rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff in TARGET. splits; eauto.
    exists B, beta, A. eauto.
  - intros (SOURCE & TARGET & B & beta & A & SYMBOL & INDEX & STATE & OCCURRENCE).
    exists source. split; [exact SOURCE | ]. rewrite L.in_mapMaybe_iff. exists (beta, snd target). split.
    + rewrite FPM.in_lookup_group, numbered_occurrences_spec. now exists B, A.
    + cbn beta iota zeta.
      assert (PAIR : (L.fold_left M.(LR0.transition) beta (fst source), snd target) = target).
      { rewrite <- STATE. now destruct target. }
      rewrite PAIR. assert (MEM : FS.mem target (FS.fromList transition_nodes) = true) by now rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff.
      now rewrite MEM.
Qed.

Lemma includes_edges_nullable_spec (target : Node) (source : Node)
  (GOOD : isCFG G)
  : L.In (target, source) includes_edges <-> (L.In source transition_nodes /\ L.In target transition_nodes /\ (exists B, exists beta, exists A, exists gamma, L.nth_error nonterminals (snd source) = Some B /\ L.nth_error nonterminals (snd target) = Some A /\ fst target = L.fold_left M.(LR0.transition) beta (fst source) /\ L.In (B, beta ++ inl A :: gamma) (production_rules (G_aug G)) /\ isNullable G gamma)).
Proof.
  rewrite includes_edges_spec. split.
  - intros (SOURCE & TARGET & B & beta & A & SYMBOL & INDEX & STATE & OCCURRENCE).
    rewrite Nullable.occurrences_nullable_spec in OCCURRENCE by exact GOOD. destruct OCCURRENCE as (gamma & RULE & NULL).
    splits; [exact SOURCE | exact TARGET | ]. exists B, beta, A, gamma. splits; eauto using list_index_sound.
  - intros (SOURCE & TARGET & B & beta & A & gamma & SYMBOL & INDEX & STATE & RULE & NULL).
    splits; [exact SOURCE | exact TARGET | ]. exists B, beta, A. splits; eauto.
    + eapply list_index_of_nth_error; [eapply L.NoDup_nodup | exact INDEX].
    + rewrite Nullable.occurrences_nullable_spec by exact GOOD. now exists gamma.
Qed.

Lemma lookback_nodes_spec (q : nat) (rho : Production) (node : Node)
  : L.In node (lookback_nodes q rho) <-> (L.In node transition_nodes /\ L.nth_error nonterminals (snd node) = Some (fst rho) /\ L.fold_left M.(LR0.transition) (snd rho) (fst node) = q).
Proof.
  unfold lookback_nodes, lookback_nodes_of, transition_columns, transition_columns_of, B.dollar.
  destruct (list_index (fst rho) nonterminals) as [i | ] eqn: INDEX.
  - rewrite L.filter_In, FPM.in_lookup_group, L.in_map_iff, Nat.eqb_eq. split.
    + intros ((node' & EQ & NODE) & STATE). injection EQ as SYMBOL EQ. subst node'.
      subst i. splits; [exact NODE | now eapply list_index_sound | exact STATE].
    + intros (NODE & SYMBOL & STATE). split; [ | exact STATE].
      assert (INDEX' : list_index (fst rho) nonterminals = Some (snd node)).
      { eapply list_index_of_nth_error; [eapply L.NoDup_nodup | exact SYMBOL]. }
      rewrite INDEX in INDEX'. inv INDEX'. now exists node.
  - split; [intros [] | intros (NODE & SYMBOL & STATE)].
    assert (INDEX' : list_index (fst rho) nonterminals = Some (snd node)).
    { eapply list_index_of_nth_error; [eapply L.NoDup_nodup | exact SYMBOL]. }
    congruence.
Qed.

Lemma read_seeds_spec (node : Node) (i : nat)
  : L.In i (FSet.data (FPM.lookup_set read_seeds node)) <-> (L.In node transition_nodes /\ L.In i (direct_read node)).
Proof.
  unfold read_seeds, read_seeds_of, FPM.lookup_set, B.dollar. rewrite FPM.lookup_tabulate.
  destruct (L.in_dec _ node transition_nodes) as [NODE | NODE]; cbn beta iota.
  - rewrite FPM.lookup_tabulate.
    destruct (L.in_dec _ _ _) as [TARGET | TARGET]; cbn beta iota.
    + rewrite Nat2N.id, FS.in_fromList_eq_iff. unfold direct_read, B.dollar. tauto.
    + contradiction TARGET. rewrite FS.in_fromList_eq_iff, L.in_map_iff. now exists node.
  - rewrite FS.in_empty_eq_iff. tauto.
Qed.

Corollary reads_dependencies_closed (node : Node) (next : Node)
  (IN : L.In next (reads_dependencies node))
  : L.In next transition_nodes.
Proof.
  rewrite reads_dependencies_spec in IN. tauto.
Qed.

Corollary includes_dependencies_closed (node : Node) (next : Node)
  (IN : L.In next (includes_dependencies node))
  : L.In next transition_nodes.
Proof.
  unfold includes_dependencies, includes_dependencies_of, B.dollar in IN. rewrite FPM.fromList_correct_eq, includes_edges_spec in IN. tauto.
Qed.

Theorem read_sets_spec (node : Node) (i : nat)
  (IN : L.In node transition_nodes)
  : L.In i (FSet.data (read_sets node)) <-> (exists source, rtc (fun node => fun next => L.In next (reads_dependencies node)) node source /\ L.In i (direct_read source)).
Proof.
  change (read_sets node) with (Digraph.least_solution read_seeds (FS.fromList transition_nodes) reads_dependencies node).
  rewrite Digraph.least_solution_correct with (A := fun edge => L.In (snd edge) (reads_dependencies (fst edge))).
  - split.
    + intros (w & TRACE). clear IN. induction TRACE as [node SEED | node next w EDGE TRACE IH].
      * rewrite read_seeds_spec in SEED. exists node. split; [eapply rtc_refl | tauto].
      * destruct IH as (source & PATH & DIRECT). exists source. split; [ | exact DIRECT].
        eapply rtc_cons with (y := next); [exact EDGE | exact PATH].
    + intros (source & PATH & DIRECT).
      assert (SOURCE : L.In source transition_nodes).
      { induction PATH as [ | mid last PATH' IH EDGE].
        - exact IN.
        - eapply reads_dependencies_closed. exact EDGE.
      }
      assert (TRACE : exists w, w \in Digraph.propagate_trace (fun edge => L.In (snd edge) (reads_dependencies (fst edge))) read_seeds i source).
      { exists []. eapply Digraph.propagate_trace_init. now rewrite read_seeds_spec. }
      clear DIRECT SOURCE. revert TRACE. induction PATH as [ | next source PATH IH EDGE]; intros (w & TRACE).
      * now exists w.
      * eapply IH. exists (source :: w). eapply Digraph.propagate_trace_step; [exact EDGE | exact TRACE].
  - intros node' next. reflexivity.
  - intros node' _ next EDGE. rewrite FS.in_fromList_eq_iff. eapply reads_dependencies_closed. exact EDGE.
  - now rewrite FS.in_fromList_eq_iff.
Qed.

Theorem follow_sets_spec (node : Node) (i : nat)
  (IN : L.In node transition_nodes)
  : L.In i (FSet.data (follow_sets node)) <-> (exists source, rtc (fun node => fun next => L.In next (includes_dependencies node)) node source /\ L.In i (FSet.data (read_sets source))).
Proof.
  unfold follow_sets. rewrite Digraph.least_solution_correct with (A := fun edge => L.In (snd edge) (includes_dependencies (fst edge))).
  - split.
    + intros (w & TRACE). clear IN. induction TRACE as [node SEED | node next w EDGE TRACE IH].
      * exists node. split; [eapply rtc_refl | exact SEED].
      * destruct IH as (source & PATH & READ). exists source. split; [ | exact READ].
        eapply rtc_cons with (y := next); [exact EDGE | exact PATH].
    + intros (source & PATH & READ).
      assert (TRACE : exists w, w \in Digraph.propagate_trace (fun edge => L.In (snd edge) (includes_dependencies (fst edge))) read_table i source).
      { exists []. now eapply Digraph.propagate_trace_init. }
      clear READ. revert TRACE. induction PATH as [ | next source PATH IH EDGE]; intros (w & TRACE).
      * now exists w.
      * eapply IH. exists (source :: w). eapply Digraph.propagate_trace_step; [exact EDGE | exact TRACE].
  - intros node' next. reflexivity.
  - intros node' _ next EDGE. rewrite FS.in_fromList_eq_iff. eapply includes_dependencies_closed. exact EDGE.
  - now rewrite FS.in_fromList_eq_iff.
Qed.

Theorem read_sets_lfp
  : (forall node, L.In node transition_nodes -> forall i, L.In i (FSet.data (read_sets node)) <-> (L.In i (direct_read node) \/ (exists next, L.In next (reads_dependencies node) /\ L.In i (FSet.data (read_sets next))))) /\ (forall F : Node -> nat -> Prop, (forall node, L.In node transition_nodes -> forall i, F node i <-> (L.In i (direct_read node) \/ (exists next, L.In next (reads_dependencies node) /\ F next i))) -> forall node, L.In node transition_nodes -> forall i, L.In i (FSet.data (read_sets node)) -> F node i).
Proof.
  assert (ADJ : forall node, forall next, L.In next (reads_dependencies node) <-> (node, next) \in (fun edge => L.In (snd edge) (reads_dependencies (fst edge)))) by reflexivity.
  assert (CLOSED : forall node, L.In node (FSet.data (FS.fromList transition_nodes)) -> forall next, (node, next) \in (fun edge => L.In (snd edge) (reads_dependencies (fst edge))) -> L.In next (FSet.data (FS.fromList transition_nodes))).
  { intros node _ next EDGE. rewrite FS.in_fromList_eq_iff. eapply reads_dependencies_closed. exact EDGE. }
  pose proof (Digraph.least_solution_of_recursive_equation _ read_seeds _ _ ADJ CLOSED) as [FIXED LEAST].
  split.
  - intros node IN i. assert (NODE : L.In node (FSet.data (FS.fromList transition_nodes))) by now rewrite FS.in_fromList_eq_iff.
    pose proof (FIXED node NODE i) as FIXED'. unfold E.In in FIXED'. unnw. rewrite read_seeds_spec in FIXED'.
    change (L.In i (FSet.data (read_sets node)) <-> (L.In node transition_nodes /\ L.In i (direct_read node) \/ (exists next, L.In i (FSet.data (read_sets next)) /\ L.In next (reads_dependencies node)))) in FIXED'.
    rewrite FIXED'. split.
    + intros [[_ SEED] | (next & LOOK & EDGE)]; eauto.
    + intros [SEED | (next & EDGE & LOOK)]; eauto.
  - intros F EQ node IN i LOOKAHEAD. eapply LEAST; [ | now rewrite FS.in_fromList_eq_iff | exact LOOKAHEAD].
    intros next NODE j. rewrite FS.in_fromList_eq_iff in NODE. unfold E.In. unnw.
    rewrite read_seeds_spec, EQ by exact NODE. split.
    + intros [SEED | (source & EDGE & LOOK)]; eauto.
    + intros [[_ SEED] | (source & LOOK & EDGE)]; eauto.
Qed.

Theorem follow_sets_lfp
  : (forall node, L.In node transition_nodes -> forall i, L.In i (FSet.data (follow_sets node)) <-> (L.In i (FSet.data (read_sets node)) \/ (exists next, L.In next (includes_dependencies node) /\ L.In i (FSet.data (follow_sets next))))) /\ (forall F : Node -> nat -> Prop, (forall node, L.In node transition_nodes -> forall i, F node i <-> (L.In i (FSet.data (read_sets node)) \/ (exists next, L.In next (includes_dependencies node) /\ F next i))) -> forall node, L.In node transition_nodes -> forall i, L.In i (FSet.data (follow_sets node)) -> F node i).
Proof.
  assert (ADJ : forall node, forall next, L.In next (includes_dependencies node) <-> (node, next) \in (fun edge => L.In (snd edge) (includes_dependencies (fst edge)))) by reflexivity.
  assert (CLOSED : forall node, L.In node (FSet.data (FS.fromList transition_nodes)) -> forall next, (node, next) \in (fun edge => L.In (snd edge) (includes_dependencies (fst edge))) -> L.In next (FSet.data (FS.fromList transition_nodes))).
  { intros node _ next EDGE. rewrite FS.in_fromList_eq_iff. eapply includes_dependencies_closed. exact EDGE. }
  pose proof (Digraph.least_solution_of_recursive_equation _ read_table _ _ ADJ CLOSED) as [FIXED LEAST].
  split.
  - intros node IN i. assert (NODE : L.In node (FSet.data (FS.fromList transition_nodes))) by now rewrite FS.in_fromList_eq_iff.
    pose proof (FIXED node NODE i) as FIXED'. unfold E.In in FIXED'. unnw.
    change (L.In i (FSet.data (follow_sets node)) <-> (L.In i (FSet.data (read_sets node)) \/ (exists next, L.In i (FSet.data (follow_sets next)) /\ L.In next (includes_dependencies node)))) in FIXED'.
    rewrite FIXED'. split; intros [SEED | (next & LEFT & RIGHT)]; eauto.
  - intros F EQ node IN i LOOKAHEAD. eapply LEAST; [ | now rewrite FS.in_fromList_eq_iff | exact LOOKAHEAD].
    intros next NODE j. rewrite FS.in_fromList_eq_iff in NODE. unfold E.In. unnw.
    change (F next j <-> (L.In j (FSet.data (read_sets next)) \/ (exists source, F source j /\ L.In source (includes_dependencies next)))).
    rewrite EQ by exact NODE. split; intros [SEED | (source & LEFT & RIGHT)]; eauto.
Qed.

Lemma reduction_indices_spec (q : nat) (r : nat)
  : L.In r (reduction_indices q) <-> (exists A, exists rhs, L.In (inl A, rhs) (M.(LR0.reduce) q) /\ list_index (A, rhs) (production_rules (G_aug G)) = Some r).
Proof.
  unfold reduction_indices, B.dollar. rewrite L.in_mapMaybe_iff. split.
  - intros ([[A | t] rhs] & IN & INDEX); [eauto | discriminate].
  - intros (A & rhs & IN & INDEX). now exists (inl A, rhs).
Qed.

Lemma lookahead_table_of_spec {A : Type} {A_isPoset : isPoset A} {HsOrd_A : HsOrd A} (follow : Node -> fset A) (lookback : nat -> Production -> list Node) (q : nat) (r : nat) (i : A)
  : L.In i (FSet.data (FPM.lookup_set (lookahead_table_of follow lookback) (q, r))) <-> (L.In q M.(LR0.states) /\ L.In r (reduction_indices q) /\ exists rho, L.nth_error (production_rules (G_aug G)) r = Some rho /\ exists node, L.In node (lookback q rho) /\ L.In i (FSet.data (follow node))).
Proof.
  assert (CELL : forall q', forall rho, L.In i (FSet.data (lookahead_set follow lookback q' rho)) <-> (exists node, L.In node (lookback q' rho) /\ L.In i (FSet.data (follow node)))).
  { intros q' rho. unfold lookahead_set. generalize (lookback q' rho) as nodes.
    intros nodes. induction nodes as [ | node nodes IH]; cbn [L.fold_right].
    - rewrite FS.in_empty_eq_iff. split; [contradiction | intros (node & [] & _)].
    - rewrite FS.in_union_eq_iff, IH. split.
      + intros [IN | (node' & NODE & IN)].
        * exists node. split; [now left | exact IN].
        * exists node'. split; [now right | exact IN].
      + intros (node' & [<- | NODE] & IN).
        * now left.
        * right. now exists node'.
  }
  assert (KEY : L.In (q, r) (L.flat_map (fun q => L.map (fun r => (q, r)) (reduction_indices q)) M.(LR0.states)) <-> (L.In q M.(LR0.states) /\ L.In r (reduction_indices q))).
  { rewrite L.in_flat_map. split.
    - intros (q' & STATE & IN). rewrite L.in_map_iff in IN. destruct IN as (r' & EQ & REDUCE).
      injection EQ as <- <-. now split.
    - intros [STATE REDUCE]. exists q. split; [exact STATE | ].
      rewrite L.in_map_iff. now exists r.
  }
  unfold lookahead_table_of, FPM.lookup_set, B.dollar. rewrite FPM.lookup_tabulate.
  destruct (L.in_dec _ _ _) as [IN | ABSENT]; cbn beta iota.
  - rewrite KEY in IN. destruct IN as [STATE REDUCE].
    destruct (L.nth_error (production_rules (G_aug G)) r) as [rho | ] eqn: RULE; cbn [maybe B.maybe].
    + rewrite CELL. split.
      * intros BACK. splits; [exact STATE | exact REDUCE | ]. now exists rho.
      * intros (_ & _ & rho' & RULE' & BACK). injection RULE' as <-. exact BACK.
    + rewrite FS.in_empty_eq_iff. split; [contradiction | ].
      intros (_ & _ & rho & RULE' & _). discriminate.
  - rewrite FS.in_empty_eq_iff. split; [contradiction | ].
    intros (STATE & REDUCE & _). contradiction ABSENT. rewrite KEY. now split.
Qed.

Lemma lookahead_table_spec (q : nat) (r : nat) (i : nat)
  : L.In i (FSet.data (FPM.lookup_set lookahead_table (q, r))) <-> (L.In q M.(LR0.states) /\ L.In r (reduction_indices q) /\ exists rho, L.nth_error (production_rules (G_aug G)) r = Some rho /\ exists node, L.In node (lookback_nodes q rho) /\ L.In i (FSet.data (follow_sets node))).
Proof.
  unfold lookahead_table. rewrite FPM.lookup_set_map, FS.in_map_eq_iff. split.
  - intros (i' & EQ & IN). assert (EQ' : i' = N.of_nat i) by lia. subst i'.
    rewrite lookahead_table_of_spec in IN. setoid_rewrite numbered_follow_table_spec in IN.
    exact IN.
  - intros IN. exists (N.of_nat i). split; [eapply Nat2N.id | ].
    rewrite lookahead_table_of_spec. setoid_rewrite numbered_follow_table_spec.
    exact IN.
Qed.

Theorem construct_lookahead_spec (q : nat) (A : N_aug N) (rhs : list Sigma) (t : T_aug T)
  : L.In (inr t) (construct_lookahead q (inl A, rhs)) <-> (L.In q M.(LR0.states) /\ L.In (inl A, rhs) (M.(LR0.reduce) q) /\ L.In (A, rhs) (production_rules (G_aug G)) /\ exists node, L.In node (lookback_nodes q (A, rhs)) /\ exists i, L.nth_error terminals i = Some t /\ L.In i (FSet.data (follow_sets node))).
Proof.
  unfold construct_lookahead, B.dollar, V. cbn beta iota zeta.
  destruct (list_index (A, rhs) (production_rules (G_aug G))) as [r | ] eqn: INDEX.
  - obtain RULE with INDEX by list_index_sound. rewrite L.in_mapMaybe_iff. split.
    + intros (i & IN & OBS). destruct (L.nth_error terminals i) as [t' | ] eqn: TERMINAL; inv OBS.
      rewrite lookahead_table_spec in IN. destruct IN as (STATE & REDUCE & rho & RULE' & node & BACK & FOLLOW).
      assert (EQ : rho = (A, rhs)) by now unfold P, V in *; congruence. subst rho.
      rewrite reduction_indices_spec in REDUCE. destruct REDUCE as (B & omega & REDUCE & INDEX').
      obtain RULE'' with INDEX' by list_index_sound.
      assert (EQ : (B, omega) = (A, rhs)) by now unfold P, V in *; congruence. inv EQ.
      splits; eauto using L.nth_error_In.
    + intros (STATE & REDUCE & PRODUCTION & node & BACK & i & TERMINAL & FOLLOW).
      exists i. split; [ | now rewrite TERMINAL].
      rewrite lookahead_table_spec. splits; eauto.
      rewrite reduction_indices_spec. eauto.
  - split; [intros [] | intros (_ & _ & PRODUCTION & _)].
    obtain (r & INDEX') with PRODUCTION by list_index_complete. congruence.
Qed.

Lemma construct_lookahead_valid (q : nat) (production : Sigma * list Sigma) (c : Sigma)
  (IN : L.In c (construct_lookahead q production))
  : exists t, c = inr t /\ L.In t (terminal_symbols (G_aug G)).
Proof.
  destruct production as [[A | t] rhs]; unfold construct_lookahead, B.dollar, V in IN; cbn beta iota zeta in IN; [ | contradiction].
  destruct (list_index (A, rhs) (production_rules (G_aug G))) as [r | ]; [ | contradiction].
  rewrite L.in_mapMaybe_iff in IN. destruct IN as (i & _ & OBS).
  destruct (L.nth_error terminals i) as [t | ] eqn: TERMINAL; inv OBS.
  exists t. split; [reflexivity | ].
  obtain IN with TERMINAL by L.nth_error_In. unfold terminals in IN. now rewrite L.nodup_In in IN.
Qed.

Section CORRECTNESS.

Variable GOOD : LR0.isGood G M 0.

#[local] Abbreviation Transition := (nat * N_aug N)%type.

Lemma transition_valid_iff (q : nat) (X : Sigma)
  (SOURCE : L.In q M.(LR0.states))
  : L.In (M.(LR0.transition) q X) M.(LR0.states) <-> M.(LR0.transition) q X ≠ 0.
Proof.
  pose proof GOOD as [_ FRESH _ _ CLOSED _ _]. split.
  - intros TARGET EQ. rewrite EQ in TARGET. contradiction.
  - intros NONZERO. pose proof (CLOSED q X SOURCE) as [VALID | FAIL]; tauto.
Qed.

Definition decode_transition (node : Node) : Transition :=
  (fst node, maybe start_symbol' id (L.nth_error (nonterminals) (snd node))).

Definition encode_transition (source : Transition) : Node :=
  (fst source, maybe 0 id (list_index (snd source) (nonterminals))).

Lemma decode_transition_valid (node : Node)
  (NODE : L.In node (transition_nodes))
  : nonterminal_transition G M (decode_transition node).
Proof.
  rewrite transition_nodes_spec in NODE. destruct NODE as (STATE & A & SYMBOL & TARGET).
  unfold decode_transition. cbn [fst snd]. rewrite SYMBOL. cbn [maybe B.maybe id].
  econs; [exact STATE | | now rewrite transition_valid_iff].
  obtain IN with SYMBOL by L.nth_error_In. unfold nonterminals in IN. now rewrite L.nodup_In in IN.
Qed.

Lemma encode_transition_valid (source : Transition)
  (SOURCE : nonterminal_transition G M source)
  : L.In (encode_transition source) (transition_nodes).
Proof.
  destruct source as [q A]. destruct SOURCE as [STATE SYMBOL TARGET]. cbn [fst snd] in *.
  assert (IN : L.In A nonterminals) by now unfold nonterminals; rewrite L.nodup_In.
  obtain (i & INDEX) with IN by list_index_complete.
  unfold encode_transition. cbn [fst snd]. rewrite INDEX. cbn [maybe B.maybe id].
  rewrite transition_nodes_spec. cbn [fst snd]. split; [exact STATE | ].
  exists A. split; [now eapply list_index_sound | now rewrite <- transition_valid_iff].
Qed.

Lemma decode_encode_transition (source : Transition)
  (SOURCE : nonterminal_transition G M source)
  : decode_transition (encode_transition source) = source.
Proof.
  destruct source as [q A]. destruct SOURCE as [STATE SYMBOL TARGET]. cbn [fst snd] in *.
  assert (IN : L.In A nonterminals) by now unfold nonterminals; rewrite L.nodup_In.
  obtain (i & INDEX) with IN by list_index_complete. obtain SYMBOL' with INDEX by list_index_sound.
  unfold decode_transition, encode_transition. cbn [fst snd]. rewrite INDEX. cbn [maybe B.maybe id].
  change ((q, maybe start_symbol' id (L.nth_error nonterminals i)) = (q, A)).
  now rewrite SYMBOL'.
Qed.

Lemma encode_decode_transition (node : Node)
  (NODE : L.In node (transition_nodes))
  : encode_transition (decode_transition node) = node.
Proof.
  destruct node as [q i]. rewrite transition_nodes_spec in NODE. destruct NODE as (STATE & A & SYMBOL & TARGET). cbn [fst snd] in *.
  unfold decode_transition, encode_transition. cbn [fst snd]. rewrite SYMBOL. cbn [maybe B.maybe id].
  assert (INDEX : list_index A nonterminals = Some i).
  { eapply list_index_of_nth_error; [eapply L.NoDup_nodup | exact SYMBOL]. }
  change ((q, maybe 0 id (list_index A nonterminals)) = (q, i)).
  now rewrite INDEX.
Qed.

Lemma node_target_decode (node : Node)
  (NODE : L.In node (transition_nodes))
  : node_target node = M.(LR0.transition) (fst (decode_transition node)) (inl (snd (decode_transition node))).
Proof.
  rewrite transition_nodes_spec in NODE. destruct NODE as (STATE & A & SYMBOL & TARGET).
  unfold node_target, decode_transition, B.dollar. cbn [fst snd]. now rewrite SYMBOL.
Qed.

Lemma reads_nullable_step (node : Node) (next : Node) (t : T_aug T)
  (EDGE : L.In next (reads_dependencies node))
  (READ : nullable_read G M (node_target next) t)
  : nullable_read G M (node_target node) t.
Proof.
  pose proof GOOD as [CFG _ _ _ _ _ _].
  rewrite reads_dependencies_spec in EDGE. destruct EDGE as (NEXT & STATE & A & SYMBOL & NULL).
  obtain VALID with NEXT by decode_transition_valid.
  unfold decode_transition in VALID. cbn [fst snd] in VALID. rewrite SYMBOL in VALID.
  change (nonterminal_transition G M (fst next, A)) in VALID.
  rewrite Nullable.nonterminal_spec in NULL by exact CFG.
  rewrite <- STATE. eapply nullable_read_nonterminal with (A := A); [exact VALID | tauto | ].
  unfold node_target, B.dollar in READ. rewrite SYMBOL in READ. exact READ.
Qed.

Theorem read_sets_nullable_spec (node : Node) (i : nat)
  (NODE : L.In node (transition_nodes))
  : L.In i (FSet.data (read_sets node)) <-> (exists t, L.nth_error (terminals) i = Some t /\ nullable_read G M (node_target node) t).
Proof.
  pose proof GOOD as [CFG _ _ _ _ _ _]. split.
  - rewrite read_sets_spec by exact NODE. intros (source & PATH & DIRECT).
    rewrite direct_read_spec in DIRECT. destruct DIRECT as (t & SYMBOL & TARGET).
    exists t. split; [exact SYMBOL | ].
    assert (SOURCE : L.In source transition_nodes).
    { induction PATH as [ | mid last PATH' IH EDGE].
      - exact NODE.
      - eapply reads_dependencies_closed. exact EDGE.
    }
    assert (SOURCE_VALID : L.In (node_target source) M.(LR0.states)).
    { rewrite node_target_decode by exact SOURCE. obtain VALID with SOURCE by decode_transition_valid.
      destruct VALID as [_ _ VALID]. exact VALID.
    }
    assert (READ : nullable_read G M (node_target source) t).
    { eapply nullable_read_terminal.
      - obtain IN with SYMBOL by L.nth_error_In. unfold terminals in IN. now rewrite L.nodup_In in IN.
      - now rewrite transition_valid_iff.
    }
    clear SOURCE SOURCE_VALID TARGET SYMBOL. revert READ.
    induction PATH as [ | next source PATH IH EDGE]; intros READ.
    + exact READ.
    + eapply IH. eapply reads_nullable_step; eauto.
  - intros (t & SYMBOL & READ). remember (node_target node) as q eqn: TARGET.
    revert node NODE TARGET. induction READ as [q t TERMINAL VALID | q t A TRANSITION NULL READ IH]; intros node NODE TARGET; subst q.
    + rewrite_prj1 read_sets_lfp; [ | exact NODE]. left. rewrite direct_read_spec. exists t. split; [exact SYMBOL | ].
      rewrite <- transition_valid_iff; [exact VALID | ].
      rewrite node_target_decode by exact NODE. obtain TRANSITION with NODE by decode_transition_valid.
      destruct TRANSITION as [_ _ TRANSITION]. exact TRANSITION.
    + destruct TRANSITION as [STATE DECLARED VALID]. cbn [fst snd] in *.
      assert (IN : L.In A nonterminals) by now unfold nonterminals; rewrite L.nodup_In.
      obtain (j & INDEX) with IN by list_index_complete. obtain SYMBOL' with INDEX by list_index_sound.
      assert (NEXT : L.In (node_target node, j) transition_nodes).
      { rewrite transition_nodes_spec. cbn [fst snd]. split; [exact STATE | ].
        exists A. split; [exact SYMBOL' | now rewrite <- transition_valid_iff].
      }
      rewrite_prj1 read_sets_lfp; [ | exact NODE]. right. exists (node_target node, j). split.
      * rewrite reads_dependencies_spec. splits; [exact NEXT | reflexivity | ].
        exists A. split; [exact SYMBOL' | ]. now rewrite Nullable.nonterminal_spec.
      * eapply IH; [exact SYMBOL | exact NEXT | ].
        unfold node_target, B.dollar. cbn [fst snd]. now rewrite SYMBOL'.
Qed.

Lemma includes_dependencies_context (target : Node) (source : Node)
  (TARGET : L.In target (transition_nodes))
  (SOURCE : L.In source (transition_nodes))
  : L.In source (includes_dependencies target) <-> includes_context G M (decode_transition target) (decode_transition source).
Proof.
  pose proof GOOD as [CFG _ _ _ _ _ _].
  obtain TARGET_VALID with TARGET by decode_transition_valid.
  obtain SOURCE_VALID with SOURCE by decode_transition_valid.
  obtain (_ & A & A_INDEX & _) with TARGET by transition_nodes_spec.
  obtain (_ & B & B_INDEX & _) with SOURCE by transition_nodes_spec.
  unfold includes_dependencies, includes_dependencies_of, B.dollar. rewrite FPM.fromList_correct_eq, includes_edges_nullable_spec by exact CFG.
  unfold decode_transition in *. cbn [fst snd] in *. rewrite A_INDEX, B_INDEX in *. cbn [maybe B.maybe] in *.
  split.
  - intros (_ & _ & B' & beta & A' & gamma & B_INDEX' & A_INDEX' & STATE & RULE & NULL).
    assert (EQ_A : A' = A) by congruence. assert (EQ_B : B' = B) by congruence. subst A' B'.
    eapply includes_context_intro with (beta := beta) (gamma := gamma); eauto.
  - intros [beta gamma _ _ STATE RULE NULL]. splits; [exact SOURCE | exact TARGET | ].
    exists B, beta, A, gamma. eauto.
Qed.

Lemma includes_dependencies_decode (target : Node) (source : Node)
  (EDGE : L.In source (includes_dependencies target))
  : includes_context G M (decode_transition target) (decode_transition source).
Proof.
  assert (TARGET : L.In target transition_nodes).
  { unfold includes_dependencies, includes_dependencies_of, B.dollar in EDGE. rewrite FPM.fromList_correct_eq, includes_edges_spec in EDGE. tauto. }
  obtain SOURCE with EDGE by includes_dependencies_closed.
  now rewrite <- includes_dependencies_context.
Qed.

Lemma includes_context_encode (target : Transition) (source : Transition)
  (EDGE : includes_context G M target source)
  : L.In (encode_transition source) (includes_dependencies (encode_transition target)).
Proof.
  pose proof EDGE as [_ _ TARGET SOURCE _ _ _].
  rewrite includes_dependencies_context by now eapply encode_transition_valid.
  rewrite !decode_encode_transition by assumption. exact EDGE.
Qed.

Theorem follow_sets_context_spec (node : Node) (i : nat)
  (NODE : L.In node (transition_nodes))
  : L.In i (FSet.data (follow_sets node)) <-> (exists t, L.nth_error (terminals) i = Some t /\ follow_context G M (decode_transition node) t).
Proof.
  rewrite follow_sets_spec by exact NODE. split.
  - intros (source & PATH & READ).
    assert (SOURCE : L.In source transition_nodes).
    { induction PATH as [ | mid last PATH' IH EDGE].
      - exact NODE.
      - eapply includes_dependencies_closed. exact EDGE.
    }
    rewrite read_sets_nullable_spec in READ by exact SOURCE. destruct READ as (t & INDEX & READ).
    exists t. split; [exact INDEX | ]. exists (decode_transition source).
    + eapply @rtc_map with (R := fun node => fun next => L.In next (includes_dependencies node)); [ | exact PATH].
      intros target next EDGE. now eapply includes_dependencies_decode.
    + now eapply decode_transition_valid.
    + now rewrite <- node_target_decode.
  - intros (t & INDEX & [source PATH SOURCE READ]).
    exists (encode_transition source). split.
    + rewrite <- encode_decode_transition at 1 by exact NODE.
      eapply @rtc_map with (R := includes_context G M); [ | exact PATH].
      intros target next EDGE. now eapply includes_context_encode.
    + rewrite read_sets_nullable_spec by now eapply encode_transition_valid.
      exists t. split; [exact INDEX | ]. rewrite node_target_decode by now eapply encode_transition_valid.
      now rewrite decode_encode_transition.
Qed.

Theorem construct_lookahead_context (q : nat) (A : N_aug N) (rhs : list Sigma) (t : T_aug T)
  : L.In (inr t) (construct_lookahead q (inl A, rhs)) <-> reduction_context G M q A rhs t.
Proof.
  rewrite construct_lookahead_spec. split.
  - intros (STATE & REDUCE & RULE & node & BACK & i & INDEX & FOLLOW).
    rewrite lookback_nodes_spec in BACK. destruct BACK as (NODE & SYMBOL & PATH). cbn [fst snd] in *.
    rewrite follow_sets_context_spec in FOLLOW by exact NODE. destruct FOLLOW as (t' & INDEX' & FOLLOW).
    assert (EQ : t' = t) by congruence. subst t'.
    assert (DECODE : decode_transition node = (fst node, A)).
    { unfold decode_transition. now rewrite SYMBOL. }
    eapply reduction_context_intro with (p := fst node); [exact STATE | exact REDUCE | exact RULE | | exact PATH | ].
    + rewrite <- DECODE. now eapply decode_transition_valid.
    + rewrite <- DECODE. exact FOLLOW.
  - intros [p STATE REDUCE RULE TRANSITION PATH FOLLOW].
    assert (NODE : L.In (encode_transition (p, A)) transition_nodes) by now eapply encode_transition_valid.
    splits; [exact STATE | exact REDUCE | exact RULE | ]. exists (encode_transition (p, A)). split.
    + rewrite lookback_nodes_spec. splits; [exact NODE | | exact PATH].
      obtain (_ & B & INDEX & _) with NODE by transition_nodes_spec. cbn [fst snd].
      obtain DECODE with TRANSITION by decode_encode_transition.
      unfold decode_transition in DECODE. rewrite INDEX in DECODE.
      change ((p, B) = (p, A)) in DECODE. inv DECODE. exact INDEX.
    + assert (TERMINAL : L.In t terminals).
      { destruct FOLLOW as [source _ _ READ]. induction READ.
        - unfold terminals. now rewrite L.nodup_In.
        - exact IHREAD.
      }
      obtain (i & INDEX) with TERMINAL by list_index_complete. obtain SYMBOL with INDEX by list_index_sound.
      exists i. split; [exact SYMBOL | ].
      rewrite follow_sets_context_spec by exact NODE. exists t. split; [exact SYMBOL | ].
      now rewrite decode_encode_transition.
Qed.

Lemma includes_context_paths (target : Transition) (source : Transition)
  : includes_context G M target source <-> (nonterminal_transition G M target /\ nonterminal_transition G M source /\ exists beta, exists gamma, LR0.reaches M (fst target) beta (fst source) /\ L.In (snd source, beta ++ inl (snd target) :: gamma) (production_rules (G_aug G)) /\ isNullable G gamma).
Proof.
  split.
  - intros [beta gamma TARGET SOURCE PATH RULE NULL].
    pose proof TARGET as [TARGET_STATE _ _]. pose proof SOURCE as [SOURCE_STATE _ _].
    splits; [exact TARGET | exact SOURCE | ]. exists beta, gamma. splits; [ | exact RULE | exact NULL].
    now rewrite LR0.reaches_fold_iff with (G := G) (failure := 0).
  - intros (TARGET & SOURCE & beta & gamma & PATH & RULE & NULL).
    eapply includes_context_intro with (beta := beta) (gamma := gamma); [exact TARGET | exact SOURCE | | exact RULE | exact NULL].
    eapply LR0.reaches_fold. exact PATH.
Qed.

Lemma reduction_context_paths (q : nat) (A : N_aug N) (rhs : list Sigma) (t : T_aug T)
  : reduction_context G M q A rhs t <-> (L.In q M.(LR0.states) /\ L.In (inl A, rhs) (M.(LR0.reduce) q) /\ L.In (A, rhs) (production_rules (G_aug G)) /\ exists p, nonterminal_transition G M (p, A) /\ LR0.reaches M q rhs p /\ follow_context G M (p, A) t).
Proof.
  split.
  - intros [p STATE REDUCE RULE TRANSITION PATH FOLLOW].
    pose proof TRANSITION as [SOURCE_STATE _ _].
    splits; [exact STATE | exact REDUCE | exact RULE | ]. exists p. splits; [exact TRANSITION | | exact FOLLOW].
    now rewrite LR0.reaches_fold_iff with (G := G) (failure := 0).
  - intros (STATE & REDUCE & RULE & p & TRANSITION & PATH & FOLLOW).
    eapply reduction_context_intro with (p := p); [exact STATE | exact REDUCE | exact RULE | exact TRANSITION | | exact FOLLOW].
    eapply LR0.reaches_fold. exact PATH.
Qed.

End CORRECTNESS.

End LOOKAHEAD.

Definition construct : LALR1Automaton G nat :=
  let HACK go := go (LR0.construct G) in
  HACK $ fun M => mk M (construct_lookahead M).

Theorem construct_isGood
  (GOOD : isCFG G)
  : isGood G construct 0.
Proof.
  econs.
  - eapply LR0.construct_isGood. exact GOOD.
  - intros q production c _ _ IN. eapply construct_lookahead_valid. exact IN.
Qed.

Theorem construct_can_reduce_context (q : nat) (t : T_aug T) (A : N_aug N) (rhs : list Sigma)
  (GOOD : isCFG G)
  : can_reduce G construct q t A rhs <-> reduction_context G (LR0.construct G) q A rhs t.
Proof.
  split.
  - intros [BASE LOOKAHEAD]. change (L.In (inr t) (construct_lookahead (LR0.construct G) q (inl A, rhs))) in LOOKAHEAD.
    rewrite construct_lookahead_context in LOOKAHEAD by now eapply LR0.construct_isGood. exact LOOKAHEAD.
  - intros CONTEXT. pose proof CONTEXT as [p STATE REDUCE _ _ _ _]. econs.
    + econs; [exact STATE | exact REDUCE].
    + exact (proj2 (construct_lookahead_context (LR0.construct G) (LR0.construct_isGood G GOOD) q A rhs t) CONTEXT).
Qed.

Section GRAMMAR_CORRECTNESS.

#[local] Opaque LR0.item_discovery.

Let M : LR0.LR0Automaton G nat :=
  LR0.construct G.

Lemma item_first_nullable_read (q : nat) (i : LR0Item.t) (A : N_aug N) (beta : list Sigma) (gamma : list Sigma) (t : T_aug T)
  (GOOD : isCFG G)
  (STATE : L.In q M.(LR0.states))
  (ITEM : L.In i (LR0.state_items G q))
  (RULE : LR0Item.rule G i = Some (A, beta ++ gamma))
  (DOT : snd i = length beta)
  (FIRST : First.first G gamma t)
  : nullable_read G M q t.
Proof.
  revert q i A beta STATE ITEM RULE DOT.
  induction FIRST as [t gamma TERMINAL | B omega gamma t PRODUCTION FIRST IH | B gamma t NULL FIRST IH]; intros q i A beta STATE ITEM RULE DOT.
  - eapply nullable_read_terminal; [exact TERMINAL | ].
    assert (NEXT : LR0Item.next G i = Some (inr t)).
    { unfold LR0Item.next, B.dollar. rewrite RULE. simpl. rewrite DOT, L.nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    obtain [TARGET _] with GOOD STATE ITEM NEXT by LR0.construct_item_transition. exact TARGET.
  - assert (NEXT : LR0Item.next G i = Some (inl B)).
    { unfold LR0Item.next, B.dollar. rewrite RULE. simpl. rewrite DOT, L.nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    obtain (r & PRODUCTION_INDEX) with PRODUCTION by L.In_nth_error.
    eapply IH with (i := (r, 0)) (A := B) (beta := []); [exact STATE | | exact PRODUCTION_INDEX | reflexivity].
    eapply LR0.state_items_epsilon_closed; [exact STATE | exact ITEM | ].
    rewrite LR0Item.epsilon_spec. exists B. splits; [exact NEXT | reflexivity | ].
    exists omega. exact PRODUCTION_INDEX.
  - assert (NEXT : LR0Item.next G i = Some (inl B)).
    { unfold LR0Item.next, B.dollar. rewrite RULE. simpl. rewrite DOT, L.nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    obtain [TARGET ADVANCE] with GOOD STATE ITEM NEXT by LR0.construct_item_transition.
    eapply nullable_read_nonterminal with (A := B); [ | exact NULL | ].
    + econs; [exact STATE | | exact TARGET].
      rewrite <- in_vocabulary_iff with (G := G_aug G) (X := inl B).
      eapply LR0.construct_transition_symbol with (G := G) (N_hasEqDec := N_hasEqDec) (T_hasEqDec := T_hasEqDec) (q := q). intros ZERO.
      change (L.In ((LR0.construct G).(LR0.transition) q (inl B)) (L.seq 1 (length (LR0.item_sets G)))) in TARGET.
      rewrite ZERO, L.in_seq in TARGET. lia.
    + eapply IH with (i := LR0Item.advance i) (A := A) (beta := beta ++ [inl B]); [exact TARGET | exact ADVANCE | | ].
      * change (LR0Item.rule G i = Some (A, (beta ++ [inl B]) ++ gamma)). rewrite <- L.app_assoc.
        exact RULE.
      * simpl. rewrite L.length_app. simpl. lia.
Qed.

Lemma direct_context_sound (source : nat * N_aug N) (t : T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SOURCE : nonterminal_transition G M source)
  (READ : nullable_read G M (M.(LR0.transition) (fst source) (inl (snd source))) t)
  : grammar_follow G M source t.
Proof.
  destruct source as [p A]. destruct SOURCE as [STATE DECLARED TARGET]. cbn [fst snd] in *.
  rewrite nullable_read_path in READ by exact TARGET.
  destruct READ as (gamma & q & GAMMA & NULL & PATH & TERMINAL & NEXT).
  obtain (alpha & ALPHA & PREFIX) with GOOD STATE by LR0.construct_reachable.
  assert (A_IN : L.In (inl A) (vocabulary (G_aug G))) by now rewrite in_vocabulary_iff with (G := G_aug G).
  assert (T_IN : L.In (inr t) (vocabulary (G_aug G))) by now rewrite in_vocabulary_iff with (G := G_aug G).
  assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ inl A :: gamma ++ [inr t])).
  { rewrite !L.Forall_app, L.Forall_cons_iff, L.Forall_app. splits; eauto. }
  assert (FULL : LR0.reaches M (M.(LR0.transition) q (inr t)) (alpha ++ inl A :: gamma ++ [inr t]) M.(LR0.start_state)).
  { rewrite LR0.reaches_app. exists p. split; [exact PREFIX | ]. econs 2; [exact STATE | ].
    rewrite LR0.reaches_app. exists q. split; [exact PATH | ].
    obtain STATE' with PATH by LR0.reaches_target.
    econs 2; [exact STATE' | ]. now econs 1.
  }
  obtain (z & Z & DERIVES) with GOOD PRODUCTIVE SYMBOLS FULL by LR0.construct_realization.
  eapply grammar_follow_intro with (alpha := alpha) (z := z); [exact TERMINAL | exact ALPHA | exact Z | exact PREFIX | ].
  assert (CONTEXT : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ [inl A])).
  { rewrite L.Forall_app. split; [exact ALPHA | ]. econs; [exact A_IN | econs]. }
  assert (SUFFIX : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z)) by now econs.
  obtain ERASE with GOOD CONTEXT GAMMA SUFFIX NULL by nullable_rightmost_context.
  eapply rtc_trans; [exact DERIVES | ]. unfold V in *.
  rewrite <- !L.app_assoc in ERASE |- *. simpl in ERASE |- *.
  rewrite <- ?L.app_assoc in ERASE |- *. simpl in ERASE |- *. exact ERASE.
Qed.

Lemma includes_context_sound (target : nat * N_aug N) (source : nat * N_aug N) (t : T_aug T)
  (GOOD : isCFG G)
  (EDGE : includes_context G M target source)
  (FOLLOW : grammar_follow G M source t)
  : grammar_follow G M target t.
Proof.
  destruct target as [q A], source as [p B].
  destruct EDGE as [beta gamma TARGET SOURCE PATH RULE NULL]. cbn [fst snd] in *.
  pose proof TARGET as [TARGET_STATE _ _]. pose proof SOURCE as [SOURCE_STATE _ _].
  destruct FOLLOW as [alpha z TERMINAL ALPHA Z PREFIX DERIVES].
  obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with RULE by RULES.
  rewrite L.Forall_app, L.Forall_cons_iff in RHS. destruct RHS as (BETA & A_IN & GAMMA).
  assert (CONTEXT : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ beta)) by now rewrite L.Forall_app.
  assert (SUFFIX : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z)) by now econs.
  eapply grammar_follow_intro with (alpha := alpha ++ beta) (z := z); [exact TERMINAL | exact CONTEXT | exact Z | | ].
  - rewrite LR0.reaches_app. exists p. split; [exact PREFIX | ].
    rewrite LR0.reaches_fold_iff with (G := G) (failure := 0) by eauto using LR0.construct_isGood.
    exact PATH.
  - eapply rtc_trans; [exact DERIVES | ].
    eapply rtc_cons with (y := alpha ++ (beta ++ inl A :: gamma) ++ map inr (t :: z)).
    + obtain STEP with ALPHA SUFFIX RULE by rm_derive_intro.
      now rewrite word_terminal_string in STEP.
    + assert (PRE : L.Forall (fun X => L.In X (vocabulary (G_aug G))) ((alpha ++ beta) ++ [inl A])).
      { rewrite L.Forall_app. split; [exact CONTEXT | ]. econs; [exact A_IN | econs]. }
      obtain ERASE with GOOD PRE GAMMA SUFFIX NULL by nullable_rightmost_context.
      unfold V in *. rewrite <- !L.app_assoc in ERASE |- *. simpl in ERASE |- *.
      replace (alpha ++ beta ++ inl A :: inr t :: map inr z) with (((alpha ++ beta) ++ [inl A]) ++ inr t :: map inr z) by now rewrite <- !L.app_assoc.
      exact ERASE.
Qed.

Theorem follow_context_sound (source : nat * N_aug N) (t : T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (FOLLOW : follow_context G M source t)
  : grammar_follow G M source t.
Proof.
  destruct FOLLOW as [target PATH TARGET READ].
  assert (END : grammar_follow G M target t) by now eapply direct_context_sound.
  clear TARGET READ. induction PATH as [ | next target PATH IH EDGE].
  - exact END.
  - eapply IH. eapply includes_context_sound; eauto.
Qed.

Theorem reduction_context_sound (q : nat) (A : N_aug N) (rhs : list (N_aug N + T_aug T)) (t : T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (CONTEXT : reduction_context G M q A rhs t)
  : exists alpha, exists z, L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z) /\ LR0.reaches M q (alpha ++ rhs) M.(LR0.start_state) /\ rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z).
Proof.
  destruct CONTEXT as [p STATE REDUCE RULE TRANSITION PATH FOLLOW].
  pose proof TRANSITION as [SOURCE_STATE _ _].
  obtain [alpha z TERMINAL ALPHA Z PREFIX DERIVES] with GOOD PRODUCTIVE FOLLOW by follow_context_sound.
  exists alpha, z. splits; [exact ALPHA | now econs | | exact DERIVES].
  rewrite LR0.reaches_app. exists p. split; [exact PREFIX | ].
  rewrite LR0.reaches_fold_iff with (G := G) (failure := 0) by eauto using LR0.construct_isGood.
  exact PATH.
Qed.

Theorem construct_can_reduce_sound (q : nat) (t : T_aug T) (A : N_aug N) (rhs : list (N_aug N + T_aug T))
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (REDUCE : can_reduce G construct q t A rhs)
  : exists alpha, exists z, L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z) /\ LR0.reaches M q (alpha ++ rhs) M.(LR0.start_state) /\ rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z).
Proof.
  eapply reduction_context_sound; [exact GOOD | exact PRODUCTIVE | ].
  unfold M. now rewrite <- construct_can_reduce_context.
Qed.

Definition follows_sentential (gamma : list Sigma) : Prop :=
  forall alpha, forall A, forall suffix, forall p, forall t, forall z, gamma = alpha ++ inl A :: suffix -> LR0.reaches M p alpha M.(LR0.start_state) -> L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z) -> rtc (derive G) suffix (map inr (t :: z)) -> nonterminal_transition G M (p, A) /\ follow_context G M (p, A) t.

Lemma initial_follows_sentential
  : follows_sentential [inl start_symbol'].
Proof.
  intros alpha A suffix p t z EQ PATH TERMINALS DERIVES.
  destruct alpha as [ | X alpha]; simpl in EQ.
  - inv EQ. rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES].
    pose proof (terminal_string_derives_inv G _ [] _ DERIVES) as [_ EQ']. discriminate.
  - inv EQ. destruct alpha; discriminate.
Qed.

Lemma rm_derive_follows_sentential (gamma : list Sigma) (gamma' : list Sigma)
  (GOOD : isCFG G)
  (PREDICTS : LR0Item.predicts G gamma)
  (FOLLOWS : follows_sentential gamma)
  (STEP : rm_derive G gamma gamma')
  : follows_sentential gamma'.
Proof.
  destruct STEP as [base suffix0 B omega BASE SUFFIX0 RULE].
  rewrite word_terminal_string in PREDICTS, FOLLOWS |- *.
  change (LR0Item.predicts G (base ++ inl B :: map inr suffix0)) in PREDICTS.
  change (follows_sentential (base ++ inl B :: map inr suffix0)) in FOLLOWS.
  intros alpha A suffix p t z EQ PATH TERMINALS DERIVES. unfold V in *.
  obtain [(tail & EARLIER) | (rest & PREFIX & RHS)] with EQ by split_occurrence_app.
  - assert (TAIL : L.Forall (fun X => L.In X (vocabulary (G_aug G))) tail).
    { rewrite EARLIER, L.Forall_app, L.Forall_cons_iff in BASE. tauto. }
    assert (SUFFIX_EQ : suffix = tail ++ omega ++ map inr suffix0).
    { rewrite EARLIER, <- L.app_assoc in EQ. obtain EQ' with EQ by L.app_inv_head. now inv EQ'. }
    eapply FOLLOWS with (alpha := alpha) (suffix := tail ++ inl B :: map inr suffix0) (z := z); [ | exact PATH | exact TERMINALS | ].
    + rewrite EARLIER. now rewrite <- L.app_assoc.
    + eapply rtc_cons with (y := tail ++ omega ++ map inr suffix0).
      * obtain WORD with SUFFIX0 by terminal_string_in_vocabulary.
        obtain EXPAND with TAIL WORD RULE by derive_intro.
        now rewrite word_terminal_string in EXPAND.
      * now rewrite <- SUFFIX_EQ.
  - obtain [(tail & INSIDE) | (rest' & PREFIX' & IMPOSSIBLE)] with RHS by split_occurrence_app.
    + assert (SUFFIX_EQ : suffix = tail ++ map inr suffix0).
      { rewrite INSIDE, <- L.app_assoc in RHS. obtain EQ' with RHS by L.app_inv_head. now inv EQ'. }
      assert (PATH' : LR0.reaches M p (base ++ rest) M.(LR0.start_state)) by now rewrite <- PREFIX.
      rewrite LR0.reaches_app in PATH'. destruct PATH' as (base_state & BASE_PATH & REST_PATH).
      obtain BASE_STATE with BASE_PATH by LR0.reaches_target.
      obtain STATE with PATH by LR0.reaches_target.
      obtain SYMBOLS with PATH by LR0.construct_reaches_symbols.
      obtain (r & INDEX) with RULE by L.In_nth_error.
      change (L.nth_error (LR0Item.rules G) r = Some (B, omega)) in INDEX.
      assert (START_ITEM : L.In (r, 0) (L.fold_left (LR0Item.goto G) base (LR0Item.initial G))).
      { eapply PREDICTS with (A := B) (beta := map inr suffix0) (rhs := omega); [reflexivity | exact INDEX]. }
      assert (ITEM : L.In (r, length rest) (LR0.state_items G p)).
      { obtain ITEMS with GOOD STATE SYMBOLS PATH by LR0.construct_reaches_spec.
        rewrite <- ITEMS, PREFIX, L.fold_left_app.
        eapply LR0Item.goto_rule_prefix with (A := B) (omega := inl A :: tail); [ | exact START_ITEM].
        rewrite <- INSIDE. exact INDEX.
      }
      assert (NEXT : LR0Item.next G (r, length rest) = Some (inl A)).
      { unfold LR0Item.next, B.dollar. change (LR0Item.rule G (r, length rest)) with (L.nth_error (LR0Item.rules G) r).
        rewrite INDEX, INSIDE. simpl. rewrite L.nth_error_app2, Nat.sub_diag by lia. reflexivity.
      }
      obtain [TARGET ADVANCE] with GOOD STATE ITEM NEXT by LR0.construct_item_transition.
      obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ VALID_RHS] with RULE by RULES.
      rewrite INSIDE, L.Forall_app, L.Forall_cons_iff in VALID_RHS. destruct VALID_RHS as (REST & DECLARED & TAIL).
      rewrite in_vocabulary_iff in DECLARED. simpl in DECLARED.
      assert (TRANSITION : nonterminal_transition G M (p, A)) by now econs.
      split; [exact TRANSITION | ]. rewrite SUFFIX_EQ in DERIVES.
      obtain [(NULL & SUFFIX) | (w & W & TAIL_DERIVES)] with TERMINALS DERIVES by derives_before_terminal_suffix.
      * assert (EMPTY : rtc (derive G) (map inr suffix0) (map inr (t :: z))) by now rewrite SUFFIX; econs.
        pose proof (FOLLOWS base B (map inr suffix0) base_state t z eq_refl BASE_PATH TERMINALS EMPTY) as [BASE_TRANSITION BASE_FOLLOW].
        destruct BASE_FOLLOW as [target FOLLOW_PATH VALID_TARGET READ].
        exists target; [ | exact VALID_TARGET | exact READ]. eapply rtc_cons with (y := (base_state, B)); [ | exact FOLLOW_PATH].
        eapply includes_context_intro with (beta := rest) (gamma := tail); [exact TRANSITION | exact BASE_TRANSITION | | | exact NULL].
        { eapply LR0.reaches_fold. exact REST_PATH. }
        { cbn [snd]. rewrite <- INSIDE. exact RULE. }
      * exists (p, A); [econs | exact TRANSITION | ].
        eapply item_first_nullable_read with (i := LR0Item.advance (r, length rest)) (A := B) (beta := rest ++ [inl A]) (gamma := tail); [exact GOOD | exact TARGET | exact ADVANCE | | | ].
        { change (L.nth_error (LR0Item.rules G) r = Some (B, (rest ++ [inl A]) ++ tail)). rewrite <- L.app_assoc. simpl. rewrite <- INSIDE. exact INDEX. }
        { simpl. rewrite L.length_app. simpl. lia. }
        { eapply First.first_derives; eauto. }
    + assert (IN : L.In (inl A) (map inr suffix0)) by now rewrite IMPOSSIBLE, L.in_app_iff; right; left.
      rewrite L.in_map_iff in IN. destruct IN as (c & SAME & _). discriminate.
Qed.

Theorem grammar_follow_complete (source : nat * N_aug N) (t : T_aug T)
  (GOOD : isCFG G)
  (FOLLOW : grammar_follow G M source t)
  : nonterminal_transition G M source /\ follow_context G M source t.
Proof.
  destruct source as [p A]. destruct FOLLOW as [alpha z TERMINAL ALPHA Z PATH DERIVES]. cbn [fst snd] in *.
  assert (INVARIANT : LR0Item.predicts G (alpha ++ inl A :: inr t :: map inr z) /\ follows_sentential (alpha ++ inl A :: inr t :: map inr z)).
  { induction DERIVES as [ | gamma gamma' DERIVES IH STEP].
    - split; [eapply LR0Item.initial_predicts | eapply initial_follows_sentential].
    - destruct IH as [PREDICTS FOLLOWS]. split.
      + eapply LR0Item.rm_derive_predicts; eauto.
      + eapply rm_derive_follows_sentential; eauto.
  }
  destruct INVARIANT as [_ FOLLOWS].
  eapply FOLLOWS with (alpha := alpha) (suffix := inr t :: map inr z) (z := z); [reflexivity | exact PATH | now econs | econs].
Qed.

Lemma construct_context_goto (q : nat) (A : N_aug N) (alpha : list Sigma) (t : T_aug T) (z : list (T_aug T))
  (GOOD : isCFG G)
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (TERMINALS : L.Forall (fun t' => L.In t' (terminal_symbols (G_aug G))) (t :: z))
  (PATH : LR0.reaches M q alpha M.(LR0.start_state))
  (DERIVES : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z))
  : L.In (M.(LR0.transition) q (inl A)) M.(LR0.states) /\ M.(LR0.transition) q (inl A) ≠ 0 /\ LR0.reaches M (M.(LR0.transition) q (inl A)) (alpha ++ [inl A]) M.(LR0.start_state).
Proof.
  assert (FOLLOW : grammar_follow G M (q, A) t).
  { inv TERMINALS. now eapply grammar_follow_intro with (alpha := alpha) (z := z). }
  obtain [TRANSITION _] with GOOD FOLLOW by grammar_follow_complete.
  destruct TRANSITION as [STATE DECLARED TARGET].
  change (L.In q M.(LR0.states)) in STATE.
  change (L.In (M.(LR0.transition) q (inl A)) M.(LR0.states)) in TARGET.
  splits.
  - exact TARGET.
  - obtain [_ FRESH _ _ _ _ _] with GOOD by LR0.construct_isGood.
    intros ZERO. now rewrite ZERO in TARGET.
  - rewrite LR0.reaches_app. exists q. split; [exact PATH | ].
    econs 2; [exact STATE | ]. econs 1. exact TARGET.
Qed.

Lemma construct_reduction_goto (q : nat) (q' : nat) (alpha : list Sigma) (A : N_aug N) (omega : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PREFIX : LR0.reaches M q alpha M.(LR0.start_state))
  (PATH : LR0.reaches M q' omega q)
  (REDUCE : L.In (inl A, omega) (M.(LR0.reduce) q'))
  : L.In (M.(LR0.transition) q (inl A)) M.(LR0.states) /\ M.(LR0.transition) q (inl A) ≠ 0 /\ LR0.reaches M (M.(LR0.transition) q (inl A)) (alpha ++ [inl A]) M.(LR0.start_state).
Proof.
  assert (FULL : LR0.reaches M q' (alpha ++ omega) M.(LR0.start_state)).
  { rewrite LR0.reaches_app. now exists q. }
  obtain SYMBOLS with FULL by LR0.construct_reaches_symbols.
  obtain (alpha' & z & EQ & ALPHA & Z & DERIVES) with GOOD PRODUCTIVE SYMBOLS FULL REDUCE by LR0.construct_reduction_sound.
  obtain SAME with EQ by L.app_inv_tail. subst alpha'.
  obtain SOURCE with REDUCE by LR0.construct_reduce_nonstart.
  obtain NONEMPTY with SOURCE DERIVES by rm_derives_nonstart_suffix_nonempty.
  destruct z as [ | t z]; [now contradiction NONEMPTY | ].
  eapply construct_context_goto; [exact GOOD | exact ALPHA | exact Z | exact PREFIX | exact DERIVES].
Qed.

Theorem reduction_context_complete (q : nat) (A : N_aug N) (rhs : list Sigma) (t : T_aug T) (alpha : list Sigma) (z : list (T_aug T))
  (GOOD : isCFG G)
  (REDUCE : L.In (inl A, rhs) (M.(LR0.reduce) q))
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (TERMINALS : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z))
  (PATH : LR0.reaches M q (alpha ++ rhs) M.(LR0.start_state))
  (DERIVES : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z))
  : reduction_context G M q A rhs t.
Proof.
  obtain STATE with PATH by LR0.reaches_target.
  assert (RULE : L.In (A, rhs) (production_rules (G_aug G))).
  { obtain VALID with GOOD by LR0.construct_isGood. destruct VALID as [_ _ _ _ _ _ RULES].
    obtain (B & EQ & RULE) with STATE REDUCE by RULES. now inv EQ.
  }
  rewrite LR0.reaches_app in PATH. destruct PATH as (p & PREFIX & SUFFIX).
  assert (GRAMMAR : grammar_follow G M (p, A) t).
  { inv TERMINALS. now eapply grammar_follow_intro with (alpha := alpha) (z := z). }
  obtain [TRANSITION FOLLOW] with GOOD GRAMMAR by grammar_follow_complete.
  obtain FOLD with SUFFIX by LR0.reaches_fold.
  now eapply reduction_context_intro with (p := p).
Qed.

Theorem construct_can_reduce_grammar_iff (q : nat) (t : T_aug T) (A : N_aug N) (rhs : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PRODUCTION : L.In (A, rhs) (production_rules (G_aug G)))
  (SOURCE : A ≠ start_symbol')
  : can_reduce G construct q t A rhs <-> (exists alpha, exists z, L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z) /\ LR0.reaches M q (alpha ++ rhs) M.(LR0.start_state) /\ rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z)).
Proof.
  split.
  - intros REDUCE. eapply construct_can_reduce_sound; eauto.
  - intros (alpha & z & ALPHA & TERMINALS & PATH & DERIVES).
    rewrite construct_can_reduce_context; [ | exact GOOD].
    eapply reduction_context_complete with (alpha := alpha) (z := z); eauto.
    obtain SYMBOLS with PATH by LR0.construct_reaches_symbols.
    unfold M. rewrite LR0.construct_reduction_context with (cs := alpha ++ rhs); eauto.
    exists alpha, (t :: z). now splits.
Qed.

End GRAMMAR_CORRECTNESS.

End CONSTRUCTION.

End LALR1.

Module LR1.

Import FactsAboutCFG.

Section CONSTRUCTION.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Item := (LR0Item.t * T_aug T)%type.

#[local] Opaque Worklist.closure Worklist.closure_log LR0.item_discovery.

Lemma goto_isItemSet (I : list Item) (X : Sigma)
  : ItemCollection.isItemSet (LR1Item.all G) (LR1Item.goto G I X).
Proof.
  exists (LR1Item.closure_set G (LR1Item.shift G I X)); [reflexivity | ].
  intros i H_i. eapply LR1Item.closure_in_all. exact H_i.
Qed.

Lemma initial_isItemSet
  : ItemCollection.isItemSet (LR1Item.all G) (LR1Item.initial G).
Proof.
  exists (LR1Item.closure_set G [((0, 0), EOF)]); [reflexivity | ].
  intros i H_i. eapply LR1Item.closure_in_all. exact H_i.
Qed.

Definition item_discovery : fset (list Item) * list (list Item * list (list Item)) :=
  ItemCollection.item_discovery (LR1Item.all G) (LR1Item.goto G) (vocabulary (G_aug G)) (LR1Item.initial G) goto_isItemSet initial_isItemSet.

Definition item_states : fset (list Item) :=
  fst item_discovery.

Definition item_sets : list (list Item) :=
  L.filter nonempty (FSet.data item_states).

Corollary numbered_elements
  : StateNumbering.elements item_sets = item_sets.
Proof.
  unfold StateNumbering.elements. eapply L.nodup_fixed_point. eapply L.NoDup_filter. eapply fset_NoDup.
Qed.

Definition encode : list Item -> nat :=
  ItemCollection.number item_sets.

Corollary encode_spec (I : list Item)
  : encode I = StateNumbering.encode item_sets I.
Proof.
  unfold encode, StateNumbering.encode, B.dollar. rewrite numbered_elements, ItemCollection.number_spec.
  now destruct (list_index I item_sets).
Qed.

Definition state_items : nat -> list Item :=
  ItemCollection.decode item_sets.

Corollary state_items_spec (q : nat)
  : state_items q = maybe [] id (StateNumbering.decode item_sets q).
Proof.
  unfold state_items, ItemCollection.decode, StateNumbering.decode, B.dollar. rewrite numbered_elements. now destruct q.
Qed.

Definition goto_word : list Sigma -> list Item :=
  LR1Item.goto_word G.

Definition state (gamma : list Sigma) : nat :=
  encode (goto_word gamma).

Definition move : nat -> Sigma -> nat :=
  LR0.indexed_transition ([] :: ItemCollection.rows (vocabulary (G_aug G)) item_sets encode (snd item_discovery)).

Lemma move_spec (q : nat) (X : Sigma)
  : move q X = match q with O => O | S i => match L.nth_error item_sets i with None => O | Some I' => if L.existsb (Prelude.eqb X) (vocabulary (G_aug G)) then encode (LR1Item.goto G I' X) else O end end.
Proof.
  assert (ROWS : ItemCollection.rows (vocabulary (G_aug G)) item_sets encode (snd item_discovery) = L.map (fun I => L.map (fun X => (X, encode (LR1Item.goto G I X))) (vocabulary (G_aug G))) item_sets).
  { exact (ItemCollection.rows_eq _ _ _ _ goto_isItemSet initial_isItemSet). }
  unfold move. rewrite ROWS, LR0.indexed_transition_map_spec with (step := fun I => fun X => encode (LR1Item.goto G I X)).
  destruct q as [ | i]; [reflexivity | ]. destruct (L.nth_error item_sets i) as [I | ]; [ | reflexivity].
  assert (MEMBER : forall d : hasEqDec Sigma, @L.memberb Sigma d X (vocabulary (G_aug G)) = @L.memberb Sigma (HsOrd_implies_EqDec _) X (vocabulary (G_aug G))).
  { intros d. apply Bool.eq_true_iff_eq. now rewrite !L.memberb_spec. }
  unfold L.memberb in MEMBER. now rewrite MEMBER.
Qed.

Definition reductions_of (items : nat -> list Item) : nat -> list (Sigma * list Sigma) :=
  fun q => map (fun rho => (inl (fst rho), snd rho)) (LR0Item.reductions G (L.nodup (HsOrd_implies_EqDec _) (map fst (items q)))).

Definition lookahead_of (items : nat -> list Item) : nat -> Sigma * list Sigma -> list Sigma :=
  let rule := LR0Item.rule G in
  fun q => fun rho =>
  match rho with
  | (inl A, omega) =>
    L.mapMaybe (fun '(i, t) => if Prelude.eqb (rule i) (Some (A, omega)) && Prelude.eqb (snd i) (length omega) && negb (Prelude.eqb (fst i) 0) then Some (inr t) else None) (items q)
  | (inr _, _) => []
  end.

Definition reductions : nat -> list (Sigma * list Sigma) :=
  reductions_of state_items.

Definition lookahead : nat -> Sigma * list Sigma -> list Sigma :=
  lookahead_of state_items.

Definition machine_of (Is : list (list Item)) (index : list Item -> nat) (items : nat -> list Item) (log : list (list Item * list (list Item))) : LR0.LR0Automaton G nat :=
  LR0.mk nat_hasEqDec (L.seq 1 (length Is)) (index (LR1Item.initial G)) (LR0.indexed_transition ([] :: ItemCollection.rows (vocabulary (G_aug G)) Is index log)) (index [((0, 2), EOF)]) (reductions_of items).

Definition machine : LR0.LR0Automaton G nat :=
  machine_of item_sets encode state_items (snd item_discovery).

Definition assemble (discovery : fset (list Item) * list (list Item * list (list Item))) : LALR1.LALR1Automaton G nat * (nat -> list Item) :=
  let Is := L.filter nonempty (FSet.data (fst discovery)) in
  let items := ItemCollection.decode Is in
  (LALR1.mk (machine_of Is (ItemCollection.number Is) items (snd discovery)) (lookahead_of items), items).

Definition construct : LALR1.LALR1Automaton G nat :=
  fst (assemble item_discovery).

Corollary states_spec
  : machine.(LR0.states) = StateNumbering.numbers item_sets.
Proof.
  unfold StateNumbering.numbers. now rewrite numbered_elements.
Qed.

Lemma states_iff (q : nat)
  : L.In q machine.(LR0.states) <-> (L.In (state_items q) item_sets /\ encode (state_items q) = q).
Proof.
  rewrite states_spec, StateNumbering.decode_range, state_items_spec, encode_spec. split.
  - intros (I & EQ). rewrite EQ. now rewrite StateNumbering.decode_spec in EQ.
  - intros IN. eexists. now rewrite StateNumbering.decode_spec.
Qed.

Lemma item_states_iff (I : list Item)
  : L.In I (FSet.data item_states) <-> (exists gamma, L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma /\ goto_word gamma = I).
Proof.
  pose proof (ItemCollection.item_states_spec _ _ (vocabulary (G_aug G)) _ goto_isItemSet initial_isItemSet I) as REACH.
  unfold item_states, item_discovery. rewrite REACH. clear REACH. split.
  - intros PATH. induction PATH as [ | J K PATH IH (X & SYMBOL & <-)].
    + exists []. split; [econs | reflexivity].
    + destruct IH as (gamma & SYMBOLS & <-). exists (gamma ++ [X]). split.
      * rewrite L.Forall_app. split; [exact SYMBOLS | now econs].
      * unfold goto_word, LR1Item.goto_word. now rewrite L.fold_left_app.
  - intros (gamma & SYMBOLS & <-).
    induction gamma as [ | X gamma IH] using L.rev_ind.
    + eapply rtc_refl.
    + rewrite L.Forall_app, L.Forall_cons_iff in SYMBOLS. destruct SYMBOLS as (GAMMA & SYMBOL & _).
      unfold goto_word, LR1Item.goto_word. rewrite L.fold_left_app.
      eapply rtc_step with (y := goto_word gamma); [now eapply IH | now exists X].
Qed.

Corollary item_states_in_domain (I : list Item)
  (IN : L.In I (FSet.data item_states))
  : ItemCollection.isItemSet (LR1Item.all G) I.
Proof.
  exact (ItemCollection.item_states_in_domain _ _ (vocabulary (G_aug G)) _ goto_isItemSet initial_isItemSet I IN).
Qed.

#[local] Opaque item_discovery.

Lemma goto_symbols (gamma : list Sigma) (p : Item)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (IN : L.In p (goto_word gamma))
  : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma.
Proof.
  destruct p as [i t]. unfold goto_word in IN. rewrite LR1Item.goto_word_valid_iff in IN by assumption.
  destruct IN as [A beta omega alpha z LOOK RULE DOT -> ALPHA Z CONTEXT].
  assert (PRODUCTION : L.In (A, beta ++ omega) (production_rules (G_aug G))).
  { eapply L.nth_error_In. exact RULE. }
  obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with PRODUCTION by RULES.
  rewrite L.Forall_app in RHS |- *. tauto.
Qed.

Corollary encode_empty
  : encode [] = 0.
Proof.
  rewrite encode_spec, StateNumbering.encode_zero. unfold item_sets. rewrite L.filter_In. now intros [_ EQ].
Qed.

Lemma live (gamma : list Sigma) (p : Item)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (IN : L.In p (goto_word gamma))
  : L.In (state gamma) machine.(LR0.states).
Proof.
  unfold state. rewrite encode_spec, states_spec. eapply StateNumbering.encode_closed.
  unfold item_sets. rewrite L.filter_In, item_states_iff. split.
  - exists gamma. split; [ | reflexivity]. eapply goto_symbols; eauto.
  - eapply nonempty_of_exists. exact IN.
Qed.

Corollary nonzero (q : nat)
  (VALID : L.In q machine.(LR0.states))
  : q ≠ 0.
Proof.
  rewrite states_spec in VALID. intros ->. now eapply StateNumbering.zero_fresh in VALID.
Qed.

Lemma state_items_state (gamma : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : state_items (state gamma) = goto_word gamma.
Proof.
  destruct (goto_word gamma) as [ | p I] eqn: EQ.
  - unfold state. rewrite EQ, encode_empty. reflexivity.
  - assert (IN : L.In p (goto_word gamma)).
    { rewrite EQ. now left. }
    obtain SYMBOLS with GOOD PRODUCTIVE IN by goto_symbols.
    unfold state. rewrite state_items_spec, encode_spec, EQ, StateNumbering.decode_encode; [reflexivity | ].
    unfold item_sets. rewrite L.filter_In, item_states_iff. split; [now exists gamma | reflexivity].
Qed.

Lemma state_iff (gamma : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : state gamma ≠ 0 <-> (exists i, LR0Item.valid_prefix G gamma i).
Proof.
  split.
  - intros NONZERO. unfold state in NONZERO. destruct (goto_word gamma) as [ | [i t] I] eqn: EQ.
    + now rewrite encode_empty in NONZERO.
    + exists i. rewrite <- LR1Item.goto_word_core by assumption. unfold goto_word in EQ. rewrite EQ. now left.
  - intros (i & VALID). rewrite <- LR1Item.goto_word_core in VALID by assumption.
    rewrite L.in_map_iff in VALID. destruct VALID as (p & EQ & IN).
    eapply nonzero. eapply live; eauto.
Qed.

Lemma move_items (q : nat) (X : Sigma)
  : move q X = if L.existsb (Prelude.eqb X) (vocabulary (G_aug G)) then encode (LR1Item.goto G (state_items q) X) else 0.
Proof.
  assert (EMPTY : LR1Item.goto G [] X = []).
  { destruct (LR1Item.goto G [] X) as [ | p I] eqn: OBS; [reflexivity | ].
    assert (IN : L.In p (LR1Item.goto G [] X)).
    { rewrite OBS. now left. }
    exfalso. eapply Worklist.closure_sound with (P := fun _ => False) (x := p); [tauto | | exact IN].
    intros j SEED. rewrite LR1Item.seeds_spec in SEED. now destruct SEED as [[] _].
  }
  rewrite move_spec. unfold state_items, ItemCollection.decode.
  destruct q as [ | i].
  - now rewrite EMPTY, encode_empty; destruct (L.existsb _ _).
  - destruct (L.nth_error item_sets i); [reflexivity | ].
    cbn [maybe B.maybe]. now rewrite EMPTY, encode_empty; destruct (L.existsb _ _).
Qed.

Lemma state_snoc (gamma : list Sigma) (X : Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : move (state gamma) X = state (gamma ++ [X]).
Proof.
  rewrite move_items, state_items_state by assumption.
  destruct (L.existsb (Prelude.eqb X) (vocabulary (G_aug G))) eqn: TEST.
  - unfold state, goto_word, LR1Item.goto_word. now rewrite L.fold_left_app.
  - unfold state. destruct (goto_word (gamma ++ [X])) as [ | p I] eqn: EQ; [now rewrite encode_empty | ].
    assert (IN : L.In p (goto_word (gamma ++ [X]))).
    { rewrite EQ. now left. }
    obtain SYMBOLS with GOOD PRODUCTIVE IN by goto_symbols. rewrite L.Forall_app in SYMBOLS.
    destruct SYMBOLS as [_ SYMBOLS]. rewrite L.Forall_cons_iff in SYMBOLS.
    assert (PRESENT : L.existsb (Prelude.eqb X) (vocabulary (G_aug G)) = true).
    { rewrite L.existsb_exists. exists X. split; [exact (proj1 SYMBOLS) | now rewrite eqb_eq]. }
    congruence.
Qed.

Lemma state_step (gamma : list Sigma) (X : Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : move (state gamma) X ≠ 0 <-> (exists i, LR0Item.valid_prefix G gamma i /\ LR0Item.next G i = Some X).
Proof.
  rewrite state_snoc, state_iff by assumption. split.
  - intros (j & PREFIX). rewrite <- LR0Item.goto_word_valid_prefix_iff in PREFIX by assumption.
    rewrite L.fold_left_app in PREFIX. cbn [L.fold_left] in PREFIX. rewrite LR0Item.goto_spec in PREFIX.
    destruct PREFIX as (i & IN & NEXT & PATH). exists i. split; [ | exact NEXT].
    eapply LR0Item.goto_word_valid_prefix; eauto.
  - intros (i & PREFIX & NEXT). exists (LR0Item.advance i). now eapply LR0Item.valid_prefix_advance.
Qed.

Lemma reachable (q : nat)
  (VALID : L.In q machine.(LR0.states))
  : exists gamma, L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma /\ state gamma = q.
Proof.
  rewrite states_iff in VALID. destruct VALID as [IN EQ].
  unfold item_sets in IN. rewrite L.filter_In, item_states_iff in IN.
  destruct IN as [(gamma & SYMBOLS & REACH) _]. exists gamma. split; [exact SYMBOLS | ].
  unfold state. now rewrite REACH.
Qed.

Lemma move_inside (q : nat) (X : Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (TARGET : move q X ≠ 0)
  : L.In q machine.(LR0.states) /\ L.In X (vocabulary (G_aug G)).
Proof.
  rewrite move_spec in TARGET. destruct q as [ | i]; [contradiction | ].
  destruct (L.nth_error item_sets i) as [I | ] eqn: INDEX; [ | contradiction].
  destruct (L.existsb _ _) eqn: TEST; [ | contradiction]. split.
  - rewrite states_spec, StateNumbering.decode_range. exists I.
    unfold StateNumbering.decode, B.dollar. now rewrite numbered_elements.
  - rewrite L.existsb_exists in TEST. destruct TEST as (Y & IN & EQ). now rewrite eqb_eq in EQ; subst Y.
Qed.

Lemma lookahead_spec (q : nat) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  : L.In (inr t) (lookahead q (inl A, omega)) <-> (exists i, L.In (i, t) (state_items q) /\ LR0Item.rule G i = Some (A, omega) /\ snd i = length omega /\ fst i ≠ 0).
Proof.
  unfold lookahead, lookahead_of. rewrite L.in_mapMaybe_iff. split.
  - intros ([i t'] & IN & EQ). destruct (_ && _)%bool eqn: TEST; inv EQ.
    rewrite !Bool.andb_true_iff, Bool.negb_true_iff, !eqb_eq, eqb_neq in TEST. exists i. tauto.
  - intros (i & IN & RULE & DOT & POS). exists (i, t). split; [exact IN | ].
    destruct (_ && _)%bool eqn: TEST; [reflexivity | ].
    exfalso. apply Bool.diff_true_false. rewrite <- TEST. symmetry. now rewrite !Bool.andb_true_iff, Bool.negb_true_iff, !eqb_eq, eqb_neq.
Qed.

Lemma lookahead_inside (q : nat) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (LOOK : L.In (inr t) (lookahead q (inl A, omega)))
  : L.In q machine.(LR0.states) /\ L.In t (terminal_symbols (G_aug G)) /\ L.In (inl A, omega) (reductions q).
Proof.
  rewrite lookahead_spec in LOOK. destruct LOOK as (i & IN & RULE & DOT & POS).
  assert (VALID : L.In q machine.(LR0.states)).
  { rewrite states_spec, StateNumbering.decode_range. rewrite state_items_spec in IN.
    destruct (StateNumbering.decode _ q) as [I | ]; [now exists I | contradiction].
  }
  splits; [exact VALID | | ].
  - rewrite states_iff in VALID. destruct VALID as [SETS _]. unfold item_sets in SETS. rewrite L.filter_In in SETS.
    destruct SETS as [SEEN _].
    obtain [S EQ BOUND] with SEEN by item_states_in_domain.
    rewrite <- EQ in IN. obtain ITEM with IN by BOUND. unfold LR1Item.all in ITEM. now rewrite L.in_prod_iff in ITEM.
  - unfold reductions, reductions_of. rewrite L.in_map_iff. exists (A, omega). split; [reflexivity | ].
    rewrite LR0Item.reductions_spec. exists i. splits; [ | exact POS | exact RULE | exact DOT].
    rewrite L.nodup_In, L.in_map_iff. now exists (i, t).
Qed.

Lemma lookahead_state (gamma : list Sigma) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : L.In (inr t) (lookahead (state gamma) (inl A, omega)) <-> lr1_reduction G gamma t A omega.
Proof.
  rewrite lookahead_spec, state_items_state by assumption. unfold goto_word. split.
  - intros ([r d] & IN & RULE & DOT & INDEX). rewrite LR1Item.goto_word_valid_iff in IN by assumption.
    destruct IN as [B beta omega' alpha z LOOK RULE' DOT' EQ ALPHA Z CONTEXT].
    rewrite RULE in RULE'. injection RULE' as <- SAME. subst omega.
    rewrite L.length_app in DOT. assert (EMPTY : length omega' = 0) by lia. rewrite L.length_zero_iff_nil in EMPTY.
    subst omega'. rewrite L.app_nil_r in RULE |- *.
    assert (NONSTART : A ≠ start_symbol').
    { destruct r as [ | r]; [contradiction | ]. eapply LR0Item.rules_succ_nonstart. exact RULE. }
    obtain NONEMPTY with NONSTART CONTEXT by rm_derives_nonstart_suffix_nonempty.
    destruct z as [ | t' z]; [contradiction | ]. simpl in LOOK. subst t'.
    econs; [ | exact NONSTART | exact ALPHA | exact Z | exact EQ | exact CONTEXT].
    eapply L.nth_error_In. exact RULE.
  - intros [alpha z RULE NONSTART ALPHA Z EQ CONTEXT].
    obtain (r & INDEX) with RULE by L.In_nth_error.
    exists (r, length omega). splits.
    + rewrite LR1Item.goto_word_valid_iff by assumption.
      eapply LR1Item.valid_prefix_intro with (alpha := alpha) (A := A) (beta := omega) (omega := []) (z := t :: z); eauto.
      now rewrite L.app_nil_r.
    + exact INDEX.
    + reflexivity.
    + destruct r as [ | r]; [ | discriminate].
      inv INDEX. contradiction.
Qed.

Lemma reaches_state (gamma : list Sigma) (q : nat)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : LR0.reaches machine q gamma machine.(LR0.start_state) <-> (state gamma = q /\ q ≠ 0).
Proof.
  revert q. induction gamma as [ | X gamma IH] using L.rev_ind; intros q.
  - rewrite LR0.reaches_nil_iff. change (L.In (state []) machine.(LR0.states) /\ state [] = q <-> (state [] = q /\ q ≠ 0)).
    assert (VALID : L.In (state []) machine.(LR0.states)).
    { eapply live with (p := ((0, 0), EOF)); [exact GOOD | exact PRODUCTIVE | ].
      unfold goto_word. rewrite LR1Item.goto_word_valid_iff by assumption. eapply LR1Item.initial_valid_prefix.
    }
    obtain POS with VALID by nonzero. split; intros [H EQ]; subst; tauto.
  - rewrite LR0.reaches_app, <- state_snoc by assumption. split.
    + intros (q' & PREFIX & STEP). rewrite IH in PREFIX. destruct PREFIX as [<- POS].
      obtain VALID with STEP by LR0.reaches_target. split; [ | now eapply nonzero].
      exact (LR0.reaches_fold _ _ _ _ STEP).
    + intros [<- POS]. obtain [SOURCE SYMBOL] with GOOD PRODUCTIVE POS by move_inside.
      assert (PREFIX : LR0.reaches machine (state gamma) gamma machine.(LR0.start_state)).
      { rewrite IH. split; [reflexivity | now eapply nonzero]. }
      exists (state gamma). split; [exact PREFIX | ].
      econs 2; [exact SOURCE | ]. econs 1. change (L.In (move (state gamma) X) machine.(LR0.states)).
      rewrite state_snoc in POS |- * by assumption. unfold state in POS |- *. rewrite encode_spec in POS |- *. rewrite states_spec.
      destruct (StateNumbering.encode_bound item_sets (goto_word (gamma ++ [X]))); [contradiction | assumption].
Qed.

Theorem construct_can_reduce_iff (q : nat) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : LALR1.can_reduce G construct q t A omega <-> (exists gamma, LR0.reaches machine q gamma machine.(LR0.start_state) /\ lr1_reduction G gamma t A omega).
Proof.
  split.
  - intros [[VALID REDUCE] LOOK]. obtain (gamma & SYMBOLS & EQ) with VALID by reachable.
    exists gamma. split.
    + rewrite reaches_state by assumption. split; [exact EQ | now eapply nonzero].
    + rewrite <- lookahead_state, EQ by assumption. exact LOOK.
  - intros (gamma & PATH & REDUCE). rewrite reaches_state in PATH by assumption. destruct PATH as [<- POS].
    rewrite <- lookahead_state in REDUCE by assumption. obtain (VALID & TOKEN & RULE) with REDUCE by lookahead_inside.
    econs; [now econs | exact REDUCE].
Qed.

(** This map only supplies an alignment to the independent checker.
    Neither numbering nor correctness of the map is trusted there. *)
Definition project (items : nat -> list Item) : nat -> nat :=
  let number := LR0.encode G in
  fun q => number (FSet.data (FS.fromList (map fst (items q)))).

Definition core_map : nat -> nat :=
  project state_items.

Definition canonical : LALR1.LALR1Automaton G nat * (nat -> nat) * (nat -> list Item) :=
  let data := assemble item_discovery in
  (fst data, project (snd data), snd data).

Corollary canonical_eq
  : canonical = (construct, core_map, state_items).
Proof.
  reflexivity.
Qed.

Theorem reduction_goto (alpha : list Sigma) (t : T_aug T) (A : N_aug N) (omega : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (REDUCE : lr1_reduction G (alpha ++ omega) t A omega)
  : move (state alpha) (inl A) ≠ 0.
Proof.
  destruct REDUCE as [beta z RULE SOURCE BETA Z EQ CONTEXT]. apply L.app_inv_tail in EQ. subst beta.
  obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with RULE by RULES.
  assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ omega)) by now rewrite L.Forall_app.
  obtain (i & PREFIX) with BETA Z RULE CONTEXT by lr1_complete_item.
  obtain (q & PATH & ITEM) with GOOD SYMBOLS PREFIX by LR0.construct_path_of_valid_prefix.
  rewrite LR0.reaches_app in PATH. destruct PATH as (q' & BEFORE & AFTER).
  obtain (TARGET & POS & PATH) with GOOD BETA Z BEFORE CONTEXT by LALR1.construct_context_goto.
  obtain ITEMS with TARGET by LR0.state_items_valid.
  unfold LR0.item_sets in ITEMS. rewrite L.filter_In in ITEMS. destruct ITEMS as [_ LIVE].
  obtain (j & IN) with LIVE by nonempty_exists.
  rewrite state_snoc, state_iff by assumption. exists j.
  eapply LR0.construct_valid_prefix; [exact GOOD | exact PRODUCTIVE | | exact PATH | ].
  - eapply LR0.construct_reaches_symbols; eauto.
  - exact IN.
Qed.

End CONSTRUCTION.

Section CORE_PROJECTION.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation M := (LR0.construct G).
#[local] Opaque LR0.item_discovery item_states.

Corollary core_map_zero
  : core_map G 0 = 0.
Proof.
  change (LR0.encode G [] = 0). apply LR0.encode_empty.
Qed.

Context (GOOD : isCFG G) (PRODUCTIVE : isAllProductive G).

(** Removing lookaheads can introduce duplicates. The numbering of
    LR(0) states is applied only after canonicalizing the item set. *)
Lemma core_items (gamma : list Sigma)
  : FSet.data (FS.fromList (map fst (state_items G (state G gamma)))) = L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G).
Proof.
  assert (SET : exists S : fset LR0Item.t, FSet.data S = L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G)).
  { destruct gamma as [ | X gamma] using L.rev_ind.
    - exists (LR0Item.closure_set G [(0, 0)]). reflexivity.
    - rewrite L.fold_left_app. cbn [L.fold_left]. rewrite LR0Item.goto_unfold.
      eexists. reflexivity.
  }
  destruct SET as (S & DATA). rewrite <- DATA, <- FS.data_eq_iff, fset_eq_spec. intros I.
  rewrite !InA_eqProp_iff, FS.in_fromList_eq_iff, DATA, state_items_state by assumption.
  unfold goto_word. now rewrite LR1Item.goto_word_core, LR0Item.goto_word_valid_prefix_iff by assumption.
Qed.

Theorem core_map_state (gamma : list Sigma)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma)
  : core_map G (state G gamma) = L.fold_left M.(LR0.transition) gamma M.(LR0.start_state).
Proof.
  unfold core_map, project. rewrite core_items.
  change (LR0.encode G (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G)) = L.fold_left M.(LR0.transition) gamma (LR0.encode G (LR0Item.initial G))).
  pose proof (LR0.item_states_complete G) as [INITIAL _]. now rewrite LR0.construct_fold by assumption.
Qed.

Corollary core_map_start
  : core_map G (machine G).(LR0.start_state) = M.(LR0.start_state).
Proof.
  exact (core_map_state [] (L.Forall_nil _)).
Qed.

Theorem core_map_path (q : nat) (gamma : list Sigma)
  (PATH : LR0.reaches (machine G) q gamma (machine G).(LR0.start_state))
  : LR0.reaches M (core_map G q) gamma M.(LR0.start_state).
Proof.
  rewrite reaches_state in PATH by assumption. destruct PATH as [<- POS].
  rewrite state_iff in POS by assumption. destruct POS as (I & PREFIX).
  assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma).
  { rewrite <- LR1Item.goto_word_core in PREFIX by assumption.
    rewrite L.in_map_iff in PREFIX. destruct PREFIX as (p & EQ & IN).
    eapply goto_symbols; eassumption.
  }
  obtain (q' & REACH & _) with GOOD SYMBOLS PREFIX by LR0.construct_path_of_valid_prefix.
  obtain EQ with REACH by LR0.reaches_fold. now rewrite core_map_state, EQ by assumption.
Qed.

Lemma core_map_inside (q : nat)
  (STATE : L.In q (machine G).(LR0.states))
  : L.In (core_map G q) M.(LR0.states).
Proof.
  obtain (gamma & SYMBOLS & EQ) with STATE by reachable.
  assert (PATH : LR0.reaches (machine G) q gamma (machine G).(LR0.start_state)).
  { rewrite reaches_state by assumption. split; [exact EQ | now eapply nonzero]. }
  obtain PROJECTED with PATH by core_map_path. eapply LR0.reaches_target. exact PROJECTED.
Qed.

Theorem core_map_items (q : nat) (I : LR0Item.t)
  (STATE : L.In q (machine G).(LR0.states))
  : L.In I (LR0.state_items G (core_map G q)) <-> L.In I (map fst (state_items G q)).
Proof.
  obtain (gamma & SYMBOLS & <-) with STATE by reachable.
  rewrite core_map_state, LR0.construct_state_items by assumption.
  rewrite <- core_items, FS.in_fromList_eq_iff. reflexivity.
Qed.

Theorem core_map_unique (q : nat) (q' : nat)
  (STATE : L.In q (machine G).(LR0.states))
  (STATE' : L.In q' M.(LR0.states))
  (CORE : forall I, L.In I (LR0.state_items G q') <-> L.In I (map fst (state_items G q)))
  : core_map G q = q'.
Proof.
  eapply LR0.state_items_ext; [now apply core_map_inside | exact STATE' | ].
  intros I. now rewrite core_map_items, CORE by assumption.
Qed.

Lemma core_map_outside (q : nat)
  (OUTSIDE : ~ L.In q (machine G).(LR0.states))
  : core_map G q = 0.
Proof.
  unfold core_map, project. rewrite state_items_spec. rewrite states_spec, StateNumbering.decode_range in OUTSIDE.
  destruct (StateNumbering.decode (item_sets G) q) as [I | ] eqn: LOOKUP.
  - exfalso. apply OUTSIDE. now exists I.
  - change (LR0.encode G [] = 0). apply LR0.encode_empty.
Qed.

(** This covers both terminal shifts and nonterminal gotos. A symbol
    outside the vocabulary takes both machines to the sentinel. *)
Theorem core_map_transition (q : nat) (X : Sigma)
  : core_map G (move G q X) = M.(LR0.transition) (core_map G q) X.
Proof.
  destruct (L.in_dec nat_hasEqDec q (machine G).(LR0.states)) as [STATE | OUTSIDE].
  - obtain (gamma & SYMBOLS & <-) with STATE by reachable.
    destruct (L.existsb (Prelude.eqb X) (vocabulary (G_aug G))) eqn: TEST.
    + rewrite L.existsb_exists in TEST. destruct TEST as (Y & IN & SAME). rewrite eqb_eq in SAME. subst Y.
      assert (SYMBOLS' : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (gamma ++ [X])).
      { rewrite L.Forall_app. split; [exact SYMBOLS | ]. econs; [exact IN | econs]. }
      rewrite state_snoc, !core_map_state by assumption. now rewrite L.fold_left_app.
    + assert (ABSENT : ~ L.In X (vocabulary (G_aug G))).
      { intros IN. rewrite <- Bool.not_true_iff_false, L.existsb_exists in TEST.
        apply TEST. exists X. split; [exact IN | now rewrite eqb_eq].
      }
      assert (ZERO : move G (state G gamma) X = 0).
      { destruct (Nat.eq_dec (move G (state G gamma) X) 0) as [EQ | NONZERO]; [exact EQ | ].
        obtain [_ SYMBOL] with GOOD PRODUCTIVE NONZERO by move_inside. contradiction.
      }
      rewrite ZERO, core_map_zero.
      destruct (Nat.eq_dec (M.(LR0.transition) (core_map G (state G gamma)) X) 0) as [EQ | NONZERO]; [now symmetry | ].
      obtain SYMBOL with NONZERO by LR0.construct_transition_symbol. contradiction.
  - assert (ZERO : move G q X = 0).
    { destruct (Nat.eq_dec (move G q X) 0) as [EQ | NONZERO]; [exact EQ | ].
      obtain [STATE _] with GOOD PRODUCTIVE NONZERO by move_inside. contradiction.
    }
    rewrite ZERO, core_map_zero, core_map_outside by assumption.
    symmetry. exact (LR0.construct_transition_spec G 0 X).
Qed.

End CORE_PROJECTION.

End LR1.

Module Pushdown.

Section MODEL.

Context {Q : Type} {Sigma : Type}.

Variant rule : Type :=
  | Pop (q : Q) (X : Sigma) (q' : Q)
  | Replace (q : Q) (X : Sigma) (q' : Q) (Y : Sigma)
  | Push (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (Y' : Sigma).

Variable rules : list rule.

Inductive step : Q * list Sigma -> Q * list Sigma -> Prop :=
  | step_pop (q : Q) (X : Sigma) (q' : Q) (omega : list Sigma)
    (RULE : L.In (Pop q X q') rules)
    : step (q, X :: omega) (q', omega)
  | step_replace (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (omega : list Sigma)
    (RULE : L.In (Replace q X q' Y) rules)
    : step (q, X :: omega) (q', Y :: omega)
  | step_push (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (Y' : Sigma) (omega : list Sigma)
    (RULE : L.In (Push q X q' Y Y') rules)
    : step (q, X :: omega) (q', Y :: Y' :: omega).

Inductive pops : Q -> Sigma -> Q -> Prop :=
  | pops_pop (q : Q) (X : Sigma) (q' : Q)
    (RULE : L.In (Pop q X q') rules)
    : pops q X q'
  | pops_replace (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (q'' : Q)
    (RULE : L.In (Replace q X q' Y) rules)
    (POP : pops q' Y q'')
    : pops q X q''
  | pops_push (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (Y' : Sigma) (q'' : Q) (q''' : Q)
    (RULE : L.In (Push q X q' Y Y') rules)
    (POP : pops q' Y q'')
    (POP' : pops q'' Y' q''')
    : pops q X q'''.

Inductive head_step : Q * Sigma -> Q * Sigma -> Prop :=
  | head_replace (q : Q) (X : Sigma) (q' : Q) (Y : Sigma)
    (RULE : L.In (Replace q X q' Y) rules)
    : head_step (q, X) (q', Y)
  | head_push_first (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (Y' : Sigma)
    (RULE : L.In (Push q X q' Y Y') rules)
    : head_step (q, X) (q', Y)
  | head_push_second (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (Y' : Sigma) (q'' : Q)
    (RULE : L.In (Push q X q' Y Y') rules)
    (POP : pops q' Y q'')
    : head_step (q, X) (q'', Y').

Lemma step_append (state : Q * list Sigma) (state' : Q * list Sigma) (omega : list Sigma)
  (STEP : step state state')
  : step (fst state, snd state ++ omega) (fst state', snd state' ++ omega).
Proof.
  destruct STEP; simpl.
  - now eapply step_pop.
  - now eapply step_replace.
  - now eapply step_push.
Qed.

Lemma steps_append (state : Q * list Sigma) (state' : Q * list Sigma) (omega : list Sigma)
  (STEPS : rtc step state state')
  : rtc step (fst state, snd state ++ omega) (fst state', snd state' ++ omega).
Proof.
  eapply rtc_map with (f := fun state => (fst state, snd state ++ omega)); [ | exact STEPS].
  intros state'' state''' STEP. now eapply step_append.
Qed.

Lemma positive_steps_append (state : Q * list Sigma) (state' : Q * list Sigma) (omega : list Sigma)
  (STEPS : positive_steps step state state')
  : positive_steps step (fst state, snd state ++ omega) (fst state', snd state' ++ omega).
Proof.
  eapply positive_steps_map with (f := fun state => (fst state, snd state ++ omega)); [ | exact STEPS].
  intros state'' state''' STEP. now eapply step_append.
Qed.

Lemma pops_path (q : Q) (X : Sigma) (q' : Q)
  (POP : pops q X q')
  : forall omega, positive_steps step (q, X :: omega) (q', omega).
Proof.
  induction POP; intros omega.
  - eapply positive_steps_once. now eapply step_pop.
  - eapply positive_steps_cons.
    + eapply step_replace. exact RULE.
    + eapply IHPOP.
  - eapply positive_steps_cons.
    + eapply step_push. exact RULE.
    + eapply positive_steps_trans; [eapply IHPOP1 | eapply IHPOP2].
Qed.

Lemma head_step_path (q : Q) (X : Sigma) (q' : Q) (X' : Sigma)
  (STEP : head_step (q, X) (q', X'))
  : exists omega, forall omega', positive_steps step (q, X :: omega') (q', X' :: omega ++ omega').
Proof.
  inv STEP.
  - exists []. intros omega'. eapply positive_steps_once. now eapply step_replace.
  - exists [Y']. intros omega'. eapply positive_steps_once. now eapply step_push.
  - exists []. intros omega'. eapply positive_steps_cons.
    + eapply step_push. exact RULE.
    + eapply pops_path. exact POP.
Qed.

Inductive word_pops : Q -> list Sigma -> Q -> Prop :=
  | word_pops_nil (q : Q)
    : word_pops q [] q
  | word_pops_cons (q : Q) (X : Sigma) (omega : list Sigma) (q' : Q) (q'' : Q)
    (POP : pops q X q')
    (POPS : word_pops q' omega q'')
    : word_pops q (X :: omega) q''.

Lemma word_pops_step (state : Q * list Sigma) (state' : Q * list Sigma) (q : Q)
  (STEP : step state state')
  (POPS : word_pops (fst state') (snd state') q)
  : word_pops (fst state) (snd state) q.
Proof.
  destruct STEP; simpl in *.
  - eapply word_pops_cons.
    + eapply pops_pop. exact RULE.
    + exact POPS.
  - inv POPS. eapply word_pops_cons.
    + eapply pops_replace; [exact RULE | exact POP].
    + exact POPS0.
  - inv POPS. inv POPS0. eapply word_pops_cons.
    + eapply pops_push; [exact RULE | exact POP | exact POP0].
    + exact POPS.
Qed.

Lemma word_pops_steps (state : Q * list Sigma) (state' : Q * list Sigma) (q : Q)
  (STEPS : rtc step state state')
  (POPS : word_pops (fst state') (snd state') q)
  : word_pops (fst state) (snd state) q.
Proof.
  revert POPS. induction STEPS as [ | state' state'' STEPS IH STEP]; intros POPS.
  - exact POPS.
  - eapply IH. eapply word_pops_step; [exact STEP | exact POPS].
Qed.

Theorem pops_iff (q : Q) (X : Sigma) (q' : Q)
  : pops q X q' <-> rtc step (q, [X]) (q', []).
Proof.
  split.
  - intros POP. pose proof (pops_path q X q' POP []) as [state FIRST REST].
    eapply rtc_cons; [exact FIRST | exact REST].
  - intros STEPS. assert (POPS : word_pops q [X] q').
    { eapply word_pops_steps with (state := (q, [X])) (state' := (q', [])); [exact STEPS | econs]. }
    inv POPS. inv POPS0. exact POP.
Qed.

Inductive word_reaches (head : Q * Sigma) : Q -> list Sigma -> Prop :=
  | word_reaches_head (q : Q) (X : Sigma) (omega : list Sigma)
    (PATH : rtc head_step (q, X) head)
    : word_reaches head q (X :: omega)
  | word_reaches_tail (q : Q) (X : Sigma) (omega : list Sigma) (q' : Q)
    (POP : pops q X q')
    (REST : word_reaches head q' omega)
    : word_reaches head q (X :: omega).

Lemma word_reaches_step (state : Q * list Sigma) (state' : Q * list Sigma) (head : Q * Sigma)
  (STEP : step state state')
  (PATH : word_reaches head (fst state') (snd state'))
  : word_reaches head (fst state) (snd state).
Proof.
  destruct STEP; simpl in *.
  - eapply word_reaches_tail.
    + eapply pops_pop. exact RULE.
    + exact PATH.
  - inv PATH.
    + eapply word_reaches_head. eapply rtc_cons.
      * eapply head_replace. exact RULE.
      * exact PATH0.
    + eapply word_reaches_tail.
      * eapply pops_replace; [exact RULE | exact POP].
      * exact REST.
  - inv PATH.
    + eapply word_reaches_head. eapply rtc_cons.
      * eapply head_push_first. exact RULE.
      * exact PATH0.
    + inv REST.
      * eapply word_reaches_head. eapply rtc_cons.
        { eapply head_push_second; [exact RULE | exact POP]. }
        { exact PATH. }
      * eapply word_reaches_tail.
        { eapply pops_push; [exact RULE | exact POP | exact POP0]. }
        { exact REST0. }
Qed.

Lemma word_reaches_steps (state : Q * list Sigma) (state' : Q * list Sigma) (head : Q * Sigma)
  (STEPS : rtc step state state')
  (PATH : word_reaches head (fst state') (snd state'))
  : word_reaches head (fst state) (snd state).
Proof.
  revert PATH. induction STEPS as [ | state' state'' STEPS IH STEP]; intros PATH.
  - exact PATH.
  - eapply IH. eapply word_reaches_step; [exact STEP | exact PATH].
Qed.

Lemma head_steps_path (head : Q * Sigma) (head' : Q * Sigma)
  (PATH : rtc head_step head head')
  : exists omega, forall omega', rtc step (fst head, snd head :: omega') (fst head', snd head' :: omega ++ omega').
Proof.
  induction PATH as [ | [q' X'] [q'' X''] PATH IH STEP].
  - exists []. intros omega'. econs 1.
  - destruct IH as (omega & PATH').
    obtain (omega'' & NEXT) with STEP by head_step_path.
    exists (omega'' ++ omega). intros omega'. simpl in *.
    eapply rtc_trans; [eapply PATH' | ].
    rewrite <- L.app_assoc. pose proof (NEXT (omega ++ omega')) as [state FIRST REST].
    eapply rtc_cons; [exact FIRST | exact REST].
Qed.

Theorem head_reachable_iff (q : Q) (X : Sigma) (q' : Q) (X' : Sigma)
  : rtc head_step (q, X) (q', X') <-> (exists omega, rtc step (q, [X]) (q', X' :: omega)).
Proof.
  split.
  - intros PATH. obtain (omega & STEPS) with PATH by head_steps_path.
    exists omega. pose proof (STEPS []) as PATH'. now rewrite L.app_nil_r in PATH'.
  - intros (omega & STEPS).
    assert (PATH : word_reaches (q', X') q [X]).
    { eapply word_reaches_steps with (state := (q, [X])) (state' := (q', X' :: omega)); [exact STEPS | ].
      eapply word_reaches_head. econs 1.
    }
    inv PATH; [exact PATH0 | inv REST].
Qed.

Lemma positive_path_head (q : Q) (X : Sigma) (q' : Q) (X' : Sigma) (omega : list Sigma)
  (STEPS : positive_steps step (q, [X]) (q', X' :: omega))
  : positive_steps head_step (q, X) (q', X').
Proof.
  destruct STEPS as [state FIRST REST].
  assert (TARGET : word_reaches (q', X') (fst state) (snd state)).
  { eapply word_reaches_steps with (state' := (q', X' :: omega)); [exact REST | ].
    eapply word_reaches_head. econs 1.
  }
  clear REST. inv FIRST; simpl in TARGET.
  - inv TARGET.
  - inv TARGET; [ | inv REST].
    econs; [ | exact PATH]. eapply head_replace. exact RULE.
  - inv TARGET.
    + econs; [ | exact PATH]. eapply head_push_first. exact RULE.
    + inv REST; [ | inv REST0].
      econs; [ | exact PATH]. eapply head_push_second; [exact RULE | exact POP].
Qed.

End MODEL.

#[global] Arguments rule : clear implicits.

Section TERMINATION.

Context {Q : Type} {Sigma : Type}.

Variable rules : list (rule Q Sigma).

Lemma head_sn (head : Q * Sigma)
  (NORMAL : SN.sn (head_step rules) head)
  : forall omega, (forall q', (pops rules) (fst head) (snd head) q' -> SN.sn (step rules) (q', omega)) -> SN.sn (step rules) (fst head, snd head :: omega).
Proof.
  revert head NORMAL. fix IH 2. intros head [NEXT]. destruct head as [q X]. intros omega CONTINUE.
  econs. intros [q' omega'] STEP. inv STEP.
  - eapply CONTINUE. eapply pops_pop. exact RULE.
  - eapply IH with (head := (q', Y)).
    + eapply NEXT. eapply head_replace. exact RULE.
    + intros q'' POP. eapply CONTINUE. eapply pops_replace; [exact RULE | exact POP].
  - eapply IH with (head := (q', Y)).
    + eapply NEXT. eapply head_push_first. exact RULE.
    + intros q'' POP. eapply IH with (head := (q'', Y')).
      * eapply NEXT. eapply head_push_second; [exact RULE | exact POP].
      * intros q''' POP'. eapply CONTINUE. eapply pops_push; [exact RULE | exact POP | exact POP'].
Defined.

Lemma reachable_heads_sn (q : Q) (omega : list Sigma)
  (HEADS : forall q', forall X, forall omega', rtc (step rules) (q, omega) (q', X :: omega') -> SN.sn (head_step rules) (q', X))
  : SN.sn (step rules) (q, omega).
Proof.
  revert q HEADS. induction omega as [ | X omega IH]; intros q HEADS.
  - econs. intros state STEP. inv STEP.
  - eapply head_sn with (head := (q, X)).
    + eapply HEADS. econs 1.
    + intros q' POP. eapply IH. intros q'' X' omega' REACH.
      eapply HEADS. eapply rtc_trans; [ | exact REACH].
      pose proof (pops_path rules q X q' POP omega) as [state FIRST REST].
      eapply rtc_cons; [exact FIRST | exact REST].
Defined.

Lemma head_positive_path (head : Q * Sigma) (head' : Q * Sigma)
  (PATH : positive_steps (head_step rules) head head')
  : exists omega, forall omega', positive_steps (step rules) (fst head, snd head :: omega') (fst head', snd head' :: omega ++ omega').
Proof.
  destruct PATH as [[q' X'] FIRST REST]. destruct head as [q X].
  obtain (omega & FIRST') with FIRST by head_step_path.
  obtain (omega' & REST') with REST by head_steps_path.
  exists (omega' ++ omega). intros omega''. simpl in *.
  pose proof (FIRST' omega'') as [state STEP STEPS].
  eapply positive_steps_intro; [exact STEP | ].
  eapply rtc_trans; [exact STEPS | ].
  rewrite <- L.app_assoc. eapply REST'.
Qed.

Theorem head_positive_iff (q : Q) (X : Sigma) (q' : Q) (X' : Sigma)
  : positive_steps (head_step rules) (q, X) (q', X') <-> (exists omega, positive_steps (step rules) (q, [X]) (q', X' :: omega)).
Proof.
  split.
  - intros PATH. obtain (omega & STEPS) with PATH by head_positive_path.
    exists omega. pose proof (STEPS []) as STEPS'. now rewrite L.app_nil_r in STEPS'.
  - intros (omega & STEPS). eapply positive_path_head. exact STEPS.
Qed.

Lemma pump_forever (head : Q * Sigma) (omega : list Sigma)
  (PUMP : forall omega', positive_steps (step rules) (fst head, snd head :: omega') (fst head, snd head :: omega ++ omega'))
  : forall omega', SN.forever (step rules) (fst head, snd head :: omega').
Proof.
  intros omega'. eapply RelationDigraph.forever_of_positive_map with (encode := fun omega'' : list Sigma => (fst head, snd head :: omega'')) (next := fun omega'' : list Sigma => omega ++ omega'').
  exact PUMP.
Qed.

Lemma head_cycle_forever (head : Q * Sigma)
  (CYCLE : positive_steps (head_step rules) head head)
  : forall omega, SN.forever (step rules) (fst head, snd head :: omega).
Proof.
  obtain (omega' & PUMP) with CYCLE by head_positive_path.
  eapply pump_forever. exact PUMP.
Qed.

Lemma reachable_head_cycle_forever (state : Q * list Sigma) (head : Q * Sigma) (omega : list Sigma)
  (REACH : rtc (step rules) state (fst head, snd head :: omega))
  (CYCLE : positive_steps (head_step rules) head head)
  : SN.forever (step rules) state.
Proof.
  eapply RelationDigraph.forever_prefix; [exact REACH | ]. eapply head_cycle_forever. exact CYCLE.
Qed.

Corollary head_cycle_not_sn (head : Q * Sigma)
  (CYCLE : positive_steps (head_step rules) head head)
  : forall omega, ~ SN.sn (step rules) (fst head, snd head :: omega).
Proof.
  intros omega NORMAL. eapply SN.sn_not_forever; [exact NORMAL | ].
  eapply head_cycle_forever. exact CYCLE.
Qed.

Corollary reachable_head_cycle_not_sn (state : Q * list Sigma) (head : Q * Sigma) (omega : list Sigma)
  (REACH : rtc (step rules) state (fst head, snd head :: omega))
  (CYCLE : positive_steps (head_step rules) head head)
  : ~ SN.sn (step rules) state.
Proof.
  intros NORMAL. eapply SN.sn_not_forever; [exact NORMAL | ].
  eapply reachable_head_cycle_forever; [exact REACH | exact CYCLE].
Qed.

End TERMINATION.

Section SATURATION.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (rule Q Sigma).

Definition rule_source (rho : rule Q Sigma) : Q * Sigma :=
  match rho with
  | Pop q X _ => (q, X)
  | Replace q X _ _ => (q, X)
  | Push q X _ _ _ => (q, X)
  end.

Definition rule_target (rho : rule Q Sigma) : Q :=
  match rho with
  | Pop _ _ q' => q'
  | Replace _ _ q' _ => q'
  | Push _ _ q' _ _ => q'
  end.

Definition pop_domain : list ((Q * Sigma) * Q) :=
  let qs := map rule_target rules in
  L.flat_map (fun head => map (fun q => (head, q)) qs) (map rule_source rules).

Lemma pops_source (q : Q) (X : Sigma) (q' : Q)
  (POP : pops rules q X q')
  : L.In (q, X) (map rule_source rules).
Proof.
  destruct POP; rewrite L.in_map_iff.
  - exists (Pop q X q'). now split.
  - exists (Replace q X q' Y). now split.
  - exists (Push q X q' Y Y'). now split.
Qed.

Lemma pops_target (q : Q) (X : Sigma) (q' : Q)
  (POP : pops rules q X q')
  : L.In q' (map rule_target rules).
Proof.
  induction POP.
  - rewrite L.in_map_iff. exists (Pop q X q'). now split.
  - exact IHPOP.
  - exact IHPOP2.
Qed.

Lemma pops_inside (q : Q) (X : Sigma) (q' : Q)
  (POP : pops rules q X q')
  : L.In ((q, X), q') pop_domain.
Proof.
  unfold pop_domain. rewrite L.in_flat_map.
  exists (q, X). split.
  - eapply pops_source. exact POP.
  - rewrite L.in_map_iff. exists q'. split; [reflexivity | ].
    eapply pops_target. exact POP.
Qed.

Definition pop_destinations (known : list ((Q * Sigma) * Q)) (q : Q) (X : Sigma) : list Q :=
  L.mapMaybe (fun fact => if Prelude.eqb (fst fact) (q, X) then Some (snd fact) else None) known.

Lemma pop_destinations_spec (known : list ((Q * Sigma) * Q)) (q : Q) (X : Sigma) (q' : Q)
  : L.In q' (pop_destinations known q X) <-> L.In ((q, X), q') known.
Proof.
  unfold pop_destinations. rewrite L.in_mapMaybe_iff. split.
  - intros ([[q'' X'] q'''] & MEMBER & EQ). simpl in EQ.
    destruct (Prelude.eqb (q'', X') (q, X)) eqn: SAME; [ | discriminate].
    rewrite Prelude.eqb_eq in SAME. injection SAME as -> ->. injection EQ as ->. exact MEMBER.
  - intros MEMBER. exists ((q, X), q'). split; [exact MEMBER | ].
    simpl. assert (SAME : Prelude.eqb (q, X) (q, X) = true) by now rewrite Prelude.eqb_eq.
    now rewrite SAME.
Qed.

Definition expand_rule (known : list ((Q * Sigma) * Q)) (rho : rule Q Sigma) : list ((Q * Sigma) * Q) :=
  match rho with
  | Pop q X q' => [((q, X), q')]
  | Replace q X q' Y => map (fun q'' => ((q, X), q'')) (pop_destinations known q' Y)
  | Push q X q' Y Y' =>
    L.flat_map (fun q'' => map (fun q''' => ((q, X), q''')) (pop_destinations known q'' Y')) (pop_destinations known q' Y)
  end.

Definition pop_expand (known : list ((Q * Sigma) * Q)) : list ((Q * Sigma) * Q) :=
  L.flat_map (expand_rule known) rules.

Definition pop_table : list ((Q * Sigma) * Q) :=
  FiniteSaturation.run pop_domain pop_expand [].

Lemma pop_expand_sound (known : list ((Q * Sigma) * Q))
  (SOUND : forall q, forall X, forall q', L.In ((q, X), q') known -> pops rules q X q')
  : forall q, forall X, forall q', L.In ((q, X), q') (pop_expand known) -> pops rules q X q'.
Proof.
  intros q X q' MEMBER. unfold pop_expand in MEMBER. rewrite L.in_flat_map in MEMBER.
  destruct MEMBER as (rho & RULE & MEMBER). destruct rho; simpl in MEMBER.
  - destruct MEMBER as [EQ | []]. injection EQ as <- <- <-. now eapply pops_pop.
  - rewrite L.in_map_iff in MEMBER. destruct MEMBER as (q'' & EQ & MEMBER).
    injection EQ as <- <- <-. rewrite pop_destinations_spec in MEMBER.
    eapply pops_replace; [exact RULE | ]. eapply SOUND. exact MEMBER.
  - rewrite L.in_flat_map in MEMBER. destruct MEMBER as (q'' & MEMBER & MEMBER').
    rewrite L.in_map_iff in MEMBER'. destruct MEMBER' as (q''' & EQ & MEMBER').
    injection EQ as <- <- <-. rewrite pop_destinations_spec in MEMBER, MEMBER'.
    eapply pops_push; [exact RULE | | ].
    + eapply SOUND. exact MEMBER.
    + eapply SOUND. exact MEMBER'.
Qed.

Lemma pop_table_sound (q : Q) (X : Sigma) (q' : Q)
  (MEMBER : L.In ((q, X), q') pop_table)
  : pops rules q X q'.
Proof.
  unfold pop_table in MEMBER.
  eapply FiniteSaturation.run_least with (x := ((q, X), q')) (P := fun fact => pops rules (fst (fst fact)) (snd (fst fact)) (snd fact)); [ | | exact MEMBER].
  - intros fact [].
  - intros known SOUND [[q'' X'] q'''] INSIDE ENABLED. simpl.
    eapply pop_expand_sound; [ | exact ENABLED].
    intros q'''' X'' q'''''. eapply SOUND.
Qed.

Lemma pop_table_complete (q : Q) (X : Sigma) (q' : Q)
  (POP : pops rules q X q')
  : L.In ((q, X), q') pop_table.
Proof.
  induction POP; unfold pop_table in *; eapply FiniteSaturation.run_closed.
  - eapply pops_inside. now eapply pops_pop.
  - unfold pop_expand. rewrite L.in_flat_map. exists (Pop q X q'). split; [exact RULE | now left].
  - eapply pops_inside. eapply pops_replace; [exact RULE | exact POP].
  - unfold pop_expand. rewrite L.in_flat_map. exists (Replace q X q' Y). split; [exact RULE | ].
    simpl. rewrite L.in_map_iff. exists q''. split; [reflexivity | now rewrite pop_destinations_spec].
  - eapply pops_inside. eapply pops_push; [exact RULE | exact POP1 | exact POP2].
  - unfold pop_expand. rewrite L.in_flat_map. exists (Push q X q' Y Y'). split; [exact RULE | ].
    simpl. rewrite L.in_flat_map. exists q''. split; [now rewrite pop_destinations_spec | ].
    rewrite L.in_map_iff. exists q'''. split; [reflexivity | now rewrite pop_destinations_spec].
Qed.

Corollary pop_table_spec (q : Q) (X : Sigma) (q' : Q)
  : L.In ((q, X), q') pop_table <-> pops rules q X q'.
Proof.
  split; [eapply pop_table_sound | eapply pop_table_complete].
Qed.

Definition expand_heads (known : list ((Q * Sigma) * Q)) (rho : rule Q Sigma) : list ((Q * Sigma) * (Q * Sigma)) :=
  match rho with
  | Pop _ _ _ => []
  | Replace q X q' Y => [((q, X), (q', Y))]
  | Push q X q' Y Y' =>
    ((q, X), (q', Y)) :: map (fun q'' => ((q, X), (q'', Y'))) (pop_destinations known q' Y)
  end.

Definition head_edges : list ((Q * Sigma) * (Q * Sigma)) :=
  let known := pop_table in
  L.flat_map (expand_heads known) rules.

Lemma head_edges_spec (head : Q * Sigma) (head' : Q * Sigma)
  : L.In (head, head') head_edges <-> head_step rules head head'.
Proof.
  unfold head_edges. rewrite L.in_flat_map. split.
  - intros (rho & RULE & MEMBER). destruct rho; simpl in MEMBER; [contradiction | | ].
    + destruct MEMBER as [EQ | []]. injection EQ as <- <-. now eapply head_replace.
    + destruct MEMBER as [EQ | MEMBER].
      * injection EQ as <- <-. eapply head_push_first. exact RULE.
      * rewrite L.in_map_iff in MEMBER. destruct MEMBER as (q'' & EQ & MEMBER).
        injection EQ as <- <-. rewrite pop_destinations_spec, pop_table_spec in MEMBER.
        eapply head_push_second; [exact RULE | exact MEMBER].
  - intros STEP. destruct STEP.
    + exists (Replace q X q' Y). split; [exact RULE | now left].
    + exists (Push q X q' Y Y'). split; [exact RULE | now left].
    + exists (Push q X q' Y Y'). split; [exact RULE | ].
      right. rewrite L.in_map_iff. exists q''. split; [reflexivity | ].
      now rewrite pop_destinations_spec, pop_table_spec.
Qed.

Definition head_next : Q * Sigma -> list (Q * Sigma) :=
  let edges := head_edges in
  fun head => L.mapMaybe (fun edge => if Prelude.eqb (fst edge) head then Some (snd edge) else None) edges.

Lemma head_next_edges (head : Q * Sigma) (head' : Q * Sigma)
  : L.In head' (head_next head) <-> L.In (head, head') head_edges.
Proof.
  unfold head_next. rewrite L.in_mapMaybe_iff. split.
  - intros ([head'' head'''] & MEMBER & EQ). simpl in EQ.
    destruct (Prelude.eqb head'' head) eqn: SAME; [ | discriminate].
    rewrite Prelude.eqb_eq in SAME. subst head''. injection EQ as ->. exact MEMBER.
  - intros MEMBER. exists (head, head'). split; [exact MEMBER | ].
    simpl. assert (SAME : Prelude.eqb head head = true) by now rewrite Prelude.eqb_eq.
    now rewrite SAME.
Qed.

Corollary head_next_spec (head : Q * Sigma) (head' : Q * Sigma)
  : L.In head' (head_next head) <-> head_step rules head head'.
Proof.
  now rewrite head_next_edges, head_edges_spec.
Qed.

Definition head_domain : list (Q * Sigma) :=
  let edges := head_edges in
  map fst edges ++ map snd edges.

Lemma head_next_inside (head : Q * Sigma) (head' : Q * Sigma)
  (NEXT : L.In head' (head_next head))
  : L.In head' head_domain.
Proof.
  rewrite head_next_edges in NEXT. unfold head_domain. rewrite L.in_app_iff. right.
  rewrite L.in_map_iff. exists (head, head'). now split.
Qed.

Definition head_graph (initial : Q * Sigma) : list (Q * Sigma) * ((Q * Sigma) -> list (Q * Sigma)) :=
  let HACK go := go head_edges in
  HACK $ fun edges =>
    (initial :: (map fst edges ++ map snd edges), fun head => L.mapMaybe (fun edge => if Prelude.eqb (fst edge) head then Some (snd edge) else None) edges).

Definition head_live_next (initial : Q * Sigma) : ((Q * Sigma) -> bool) -> (Q * Sigma) -> list (Q * Sigma) :=
  let graph := head_graph initial in
  SuccessorDigraph.live_next (fst graph) (snd graph) initial.

Definition head_bad (initial : Q * Sigma) : ((Q * Sigma) -> bool) -> option (Q * Sigma) :=
  let graph := head_graph initial in
  SuccessorDigraph.bad (fst graph) (snd graph) initial.

Lemma head_bad_some (initial : Q * Sigma) (frozen : (Q * Sigma) -> bool) (head : Q * Sigma)
  (FOUND : head_bad initial frozen = Some head)
  : frozen head = true /\ rtc (head_step rules) initial head /\ positive_steps (head_step rules) head head.
Proof.
  change (SuccessorDigraph.bad (initial :: head_domain) head_next initial frozen = Some head) in FOUND.
  obtain (FROZEN & REACHED & LOOP) with FOUND by SuccessorDigraph.bad_some.
  - intros head' head'' STEP. right. eapply head_next_inside. exact STEP.
  - splits; [exact FROZEN | | ].
    + eapply rtc_map with (f := id); [ | exact REACHED].
      intros head' head'' STEP. unfold SuccessorDigraph.edge in STEP.
      now rewrite head_next_spec in STEP.
    + eapply positive_steps_map with (f := id); [ | exact LOOP].
      intros head' head'' STEP. unfold SuccessorDigraph.edge in STEP.
      rewrite SuccessorDigraph.live_next_spec in STEP. destruct STEP as (_ & STEP & _).
      now rewrite head_next_spec in STEP.
Qed.

Corollary head_bad_none_sn (initial : Q * Sigma) (frozen : (Q * Sigma) -> bool)
  (NONE : head_bad initial frozen = None)
  : SN.hasSN (SuccessorDigraph.edge (head_live_next initial frozen)).
Proof.
  change (SN.hasSN (SuccessorDigraph.edge (SuccessorDigraph.live_next (initial :: head_domain) head_next initial frozen))).
  eapply SuccessorDigraph.bad_none_sn.
  - intros head head' STEP. right. eapply head_next_inside. exact STEP.
  - exact NONE.
Defined.

Lemma head_bad_none_reachable_sn (initial : Q * Sigma) (frozen : (Q * Sigma) -> bool) (head : Q * Sigma)
  (CLOSED : forall head', forall head'', frozen head' = true -> head_step rules head' head'' -> frozen head'' = true)
  (NONE : head_bad initial frozen = None)
  (REACHED : rtc (head_step rules) initial head)
  (FROZEN : frozen head = true)
  : SN.sn (head_step rules) head.
Proof.
  eapply SN.subrelation_sn with (R' := SuccessorDigraph.edge head_next).
  - intros head' head'' STEP. unfold SuccessorDigraph.edge. now rewrite head_next_spec.
  - eapply SuccessorDigraph.bad_none_reachable_sn with (domain := initial :: head_domain) (initial := initial) (frozen := frozen).
    + intros head' head'' STEP. right. eapply head_next_inside. exact STEP.
    + intros head' head'' FROZEN' STEP. eapply CLOSED; [exact FROZEN' | ].
      now rewrite <- head_next_spec.
    + exact NONE.
    + eapply rtc_map with (f := id); [ | exact REACHED].
      intros head' head'' STEP. unfold SuccessorDigraph.edge. now rewrite head_next_spec.
    + exact FROZEN.
Defined.

Lemma head_bad_none_initial_sn (q : Q) (X : Sigma)
  (NONE : head_bad (q, X) (fun _ => true) = None)
  : SN.sn (step rules) (q, [X]).
Proof.
  eapply reachable_heads_sn. intros q' X' omega REACHED.
  eapply head_bad_none_reachable_sn with (initial := (q, X)) (frozen := fun _ => true).
  - intros head head' FROZEN STEP. reflexivity.
  - exact NONE.
  - rewrite head_reachable_iff. now exists omega.
  - reflexivity.
Defined.

Lemma head_bad_some_initial_forever (q : Q) (X : Sigma) (head : Q * Sigma)
  (FOUND : head_bad (q, X) (fun _ => true) = Some head)
  : SN.forever (step rules) (q, [X]).
Proof.
  obtain (FROZEN & REACHED & LOOP) with FOUND by head_bad_some.
  destruct head as [q' X']. rewrite head_reachable_iff in REACHED.
  destruct REACHED as (omega & REACHED).
  eapply reachable_head_cycle_forever with (head := (q', X')) (omega := omega); [exact REACHED | exact LOOP].
Qed.

Theorem head_bad_initial_sn_iff (q : Q) (X : Sigma)
  : head_bad (q, X) (fun _ => true) = None <-> SN.sn (step rules) (q, [X]).
Proof.
  split; [eapply head_bad_none_initial_sn | ]. intros NORMAL.
  destruct (head_bad (q, X) (fun _ => true)) as [head | ] eqn: FOUND; [ | reflexivity].
  exfalso. eapply SN.sn_not_forever; [exact NORMAL | ].
  eapply head_bad_some_initial_forever. exact FOUND.
Qed.

Theorem head_bad_initial_forever_iff (q : Q) (X : Sigma)
  : (exists head, head_bad (q, X) (fun _ => true) = Some head) <-> SN.forever (step rules) (q, [X]).
Proof.
  split.
  - intros (head & FOUND). eapply head_bad_some_initial_forever. exact FOUND.
  - intros INFINITE. destruct (head_bad (q, X) (fun _ => true)) as [head | ] eqn: FOUND; [now exists head | ].
    exfalso. eapply SN.sn_not_forever; [ | exact INFINITE].
    eapply head_bad_none_initial_sn. exact FOUND.
Qed.

End SATURATION.

End Pushdown.

Module PushdownCertificate.

#[projections(primitive)]
Record t : Type :=
  mk
  { stem : list nat
  ; loop : list nat
  } as cert.

Section CHECK.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (Pushdown.rule Q Sigma).
#[local] Abbreviation State := (Q * list Sigma)%type.
#[local] Abbreviation Head := (Q * Sigma)%type.
Import DoNotations.
#[local] Open Scope monad_scope.

Definition apply_rule (rho : Pushdown.rule Q Sigma) (state : State) : option State :=
  match state with
  | (q, X :: omega) =>
    if Prelude.eqb (q, X) (Pushdown.rule_source rho) then
      match rho with
      | Pushdown.Pop _ _ q' => ret (q', omega)
      | Pushdown.Replace _ _ q' Y => ret (q', Y :: omega)
      | Pushdown.Push _ _ q' Y Y' => ret (q', Y :: Y' :: omega)
      end
    else
      None
  | (_, []) => None
  end.

Definition transition (i : nat) (state : State) : option State := do
  'rho <- L.nth_error rules i;
  apply_rule rho state.

Fixpoint replay (trace : list nat) (state : State) {struct trace} : option State :=
  match trace with
  | [] => Some state
  | i :: trace' => do
    'state' <- transition i state;
    replay trace' state'
  end.

Definition ends_at (head : Head) (result : option State) : bool :=
  match result with
  | Some (q, X :: _) => Prelude.eqb (q, X) head
  | _ => false
  end.

(** The singleton stack isolates the loop from the suffix reached by the stem. *)
Definition check (initial : Head) (head : Head) (cert : t) : bool :=
  if L.null cert.(loop) then
    false
  else if ends_at head (replay cert.(stem) (fst initial, [snd initial])) then
    ends_at head (replay cert.(loop) (fst head, [snd head]))
  else
    false.

Lemma transition_rule (i : nat) (state : State) (state' : State)
  (RUN : transition i state = Some state')
  : exists rho, L.nth_error rules i = Some rho /\ Pushdown.step [rho] state state'.
Proof.
  unfold transition, apply_rule in RUN. destruct (L.nth_error rules i) as [rho | ]; [ | discriminate].
  destruct state as [q [ | X omega]]; [discriminate | ]. simpl in RUN.
  destruct (Prelude.eqb (q, X) (Pushdown.rule_source rho)) eqn: SOURCE; [ | discriminate].
  rewrite eqb_eq in SOURCE. exists rho. split; [reflexivity | ].
  destruct rho; simpl in SOURCE; inv SOURCE; inv RUN; econs; now left.
Qed.

Lemma transition_sound (i : nat) (state : State) (state' : State)
  (RUN : transition i state = Some state')
  : Pushdown.step rules state state'.
Proof.
  obtain (rho & INDEX & STEP) with RUN by transition_rule.
  obtain IN with INDEX by L.nth_error_In.
  destruct STEP; destruct RULE as [-> | []]; econs; exact IN.
Qed.

Lemma transition_controls (i : nat) (state : State) (state' : State)
  (RUN : transition i state = Some state')
  : exists rho, L.nth_error rules i = Some rho /\ fst (Pushdown.rule_source rho) = fst state /\ Pushdown.rule_target rho = fst state'.
Proof.
  obtain (rho & INDEX & STEP) with RUN by transition_rule. exists rho.
  destruct STEP; destruct RULE as [-> | []]; now splits.
Qed.

Lemma transition_complete (state : State) (state' : State)
  (STEP : Pushdown.step rules state state')
  : exists i, transition i state = Some state'.
Proof.
  destruct STEP; obtain (i & INDEX) with RULE by L.In_nth_error; exists i;
    unfold transition, apply_rule; rewrite INDEX; simpl.
  all: assert (SAME : Prelude.eqb (q, X) (q, X) = true) by now rewrite eqb_eq.
  all: now rewrite SAME.
Qed.

Lemma replay_sound (trace : list nat) (state : State) (state' : State)
  (RUN : replay trace state = Some state')
  : rtc (Pushdown.step rules) state state'.
Proof.
  revert state RUN. induction trace as [ | i trace IH]; intros state RUN.
  - simpl in RUN. injection RUN as <-. econs 1.
  - simpl in RUN. destruct (transition i state) as [state'' | ] eqn: STEP; [ | discriminate].
    eapply rtc_cons.
    + eapply transition_sound. exact STEP.
    + eapply IH. exact RUN.
Qed.

Lemma replay_complete (state : State) (state' : State)
  (PATH : rtc (Pushdown.step rules) state state')
  : exists trace, replay trace state = Some state'.
Proof.
  rewrite rtc_iff_rtcn in PATH. destruct PATH as (n & PATH).
  revert state PATH. induction n as [ | n IH]; intros state PATH.
  - exists []. simpl in PATH. now subst state'.
  - destruct PATH as (state'' & STEP & PATH).
    obtain (i & INDEX) with STEP by transition_complete. obtain (trace & RUN) with PATH by IH.
    exists (i :: trace). simpl. now rewrite INDEX.
Qed.

Lemma transition_append (i : nat) (state : State) (state' : State) (omega : list Sigma)
  (RUN : transition i state = Some state')
  : transition i (fst state, snd state ++ omega) = Some (fst state', snd state' ++ omega).
Proof.
  unfold transition in RUN |- *. destruct (L.nth_error rules i) as [rho | ]; [ | discriminate].
  simpl in RUN |- *. destruct state as [q [ | X omega']]; [discriminate | ]. simpl in RUN |- *.
  destruct (Prelude.eqb (q, X) (Pushdown.rule_source rho)); [ | discriminate].
  destruct rho; simpl in RUN |- *; injection RUN as <-; reflexivity.
Qed.

(** A replay reads only the top of the stack, so it runs unchanged above any suffix. *)
Lemma replay_append (trace : list nat) (state : State) (state' : State) (omega : list Sigma)
  (RUN : replay trace state = Some state')
  : replay trace (fst state, snd state ++ omega) = Some (fst state', snd state' ++ omega).
Proof.
  revert state RUN. induction trace as [ | i trace IH]; intros state RUN; simpl in RUN |- *.
  - injection RUN as <-. reflexivity.
  - destruct (transition i state) as [state'' | ] eqn: STEP; [ | discriminate].
    pose proof (transition_append i state state'' omega STEP) as STEP'. rewrite STEP'.
    eapply IH. exact RUN.
Qed.

Lemma ends_at_spec (head : Head) (result : option State)
  : ends_at head result = true <-> (exists omega, result = Some (fst head, snd head :: omega)).
Proof.
  destruct head as [q X], result as [[q' [ | X' omega]] | ]; simpl.
  - split; [discriminate | ]. intros (omega & EQ). discriminate.
  - rewrite eqb_eq. split.
    + intros EQ. injection EQ as -> ->. now exists omega.
    + intros (omega' & EQ). now inv EQ.
  - split; [discriminate | ]. intros (omega & EQ). discriminate.
Qed.

Lemma check_spec (initial : Head) (head : Head) (cert : t)
  : check initial head cert = true <-> (cert.(loop) ≠ [] /\ ends_at head (replay cert.(stem) (fst initial, [snd initial])) = true /\ ends_at head (replay cert.(loop) (fst head, [snd head])) = true).
Proof.
  unfold check. destruct cert as [stem [ | i loop]]; cbn [L.null PushdownCertificate.loop PushdownCertificate.stem].
  - split; [discriminate | ]. intros [NONEMPTY _]. contradiction.
  - destruct (ends_at head (replay stem (fst initial, [snd initial]))) eqn: STEM; split.
    + intros LOOP. splits; congruence.
    + intros (_ & _ & LOOP). exact LOOP.
    + discriminate.
    + intros (_ & STEM' & _). discriminate.
Qed.

Theorem check_replay (initial : Head) (head : Head) (cert : t)
  (CHECK : check initial head cert = true)
  : exists omega, replay cert.(stem) (fst initial, [snd initial]) = Some (fst head, snd head :: omega) /\ SN.forever (Pushdown.step rules) (fst head, snd head :: omega).
Proof.
  rewrite check_spec in CHECK. destruct CHECK as (NONEMPTY & STEM & LOOP).
  rewrite ends_at_spec in STEM, LOOP. destruct STEM as (omega & STEM), LOOP as (omega' & LOOP).
  exists omega. split; [exact STEM | ].
  eapply Pushdown.pump_forever with (head := head) (omega := omega'). intros omega''.
  destruct cert.(loop) as [ | i loop]; [contradiction | ]. simpl in LOOP.
  destruct (transition i (fst head, [snd head])) as [state | ] eqn: STEP; [ | discriminate].
  assert (PUMP : positive_steps (Pushdown.step rules) (fst head, [snd head]) (fst head, snd head :: omega')).
  { econs.
    - eapply transition_sound. exact STEP.
    - eapply replay_sound. exact LOOP.
  }
  exact (Pushdown.positive_steps_append rules _ _ omega'' PUMP).
Qed.

Corollary check_sound (initial : Head) (head : Head) (cert : t)
  (CHECK : check initial head cert = true)
  : exists omega, rtc (Pushdown.step rules) (fst initial, [snd initial]) (fst head, snd head :: omega) /\ SN.forever (Pushdown.step rules) (fst head, snd head :: omega).
Proof.
  obtain (omega & RUN & INFINITE) with CHECK by check_replay.
  exists omega. split; [ | exact INFINITE]. eapply replay_sound. exact RUN.
Qed.

(** The loop pumps: replayed above [beta ^ n ++ alpha], it ends above [beta ^ (S n) ++ alpha]. *)
Lemma check_pump (initial : Head) (head : Head) (cert : t)
  (CHECK : check initial head cert = true)
  : exists alpha, exists beta, replay cert.(stem) (fst initial, [snd initial]) = Some (fst head, snd head :: alpha) /\ (forall n, replay cert.(loop) (fst head, snd head :: Nat.iter n (app beta) alpha) = Some (fst head, snd head :: Nat.iter (S n) (app beta) alpha)).
Proof.
  rewrite check_spec in CHECK. destruct CHECK as (_ & STEM & LOOP).
  rewrite ends_at_spec in STEM, LOOP. destruct STEM as (alpha & STEM), LOOP as (beta & LOOP).
  exists alpha, beta. split; [exact STEM | ].
  intros n. pose proof (replay_append cert.(loop) (fst head, [snd head]) (fst head, snd head :: beta) (Nat.iter n (app beta) alpha) LOOP) as PUMP.
  exact PUMP.
Qed.

Corollary check_initial_forever (initial : Head) (head : Head) (cert : t)
  (CHECK : check initial head cert = true)
  : SN.forever (Pushdown.step rules) (fst initial, [snd initial]).
Proof.
  obtain (omega & PATH & INFINITE) with CHECK by check_sound.
  eapply RelationDigraph.forever_prefix; [exact PATH | exact INFINITE].
Qed.

Theorem check_complete (initial : Head) (head : Head)
  (REACHED : rtc (Pushdown.head_step rules) initial head)
  (CYCLE : positive_steps (Pushdown.head_step rules) head head)
  : exists cert, check initial head cert = true.
Proof.
  destruct initial as [q X], head as [q' X'].
  rewrite Pushdown.head_reachable_iff in REACHED. destruct REACHED as (omega & REACHED).
  obtain (stem & STEM) with REACHED by replay_complete.
  obtain (omega' & PUMP) with CYCLE by Pushdown.head_positive_path.
  pose proof (PUMP []) as LOOP. rewrite L.app_nil_r in LOOP.
  destruct LOOP as [state STEP REST]. obtain (i & INDEX) with STEP by transition_complete.
  obtain (loop & RUN) with REST by replay_complete.
  exists (mk stem (i :: loop)). rewrite check_spec. splits.
  - discriminate.
  - rewrite ends_at_spec. now exists omega.
  - rewrite ends_at_spec. exists omega'. simpl in INDEX, RUN |- *. rewrite INDEX. exact RUN.
Qed.

Theorem check_heads (initial : Head) (head : Head) (cert : t)
  (CHECK : check initial head cert = true)
  : rtc (Pushdown.head_step rules) initial head /\ positive_steps (Pushdown.head_step rules) head head.
Proof.
  rewrite check_spec in CHECK. destruct CHECK as (NONEMPTY & STEM & LOOP).
  rewrite ends_at_spec in STEM, LOOP. destruct STEM as (omega & STEM), LOOP as (omega' & LOOP).
  destruct initial as [q X], head as [q' X']. simpl in STEM, LOOP.
  rewrite Pushdown.head_reachable_iff, Pushdown.head_positive_iff. split.
  - exists omega. eapply replay_sound. exact STEM.
  - exists omega'. destruct cert.(loop) as [ | i loop]; [contradiction | ]. simpl in LOOP.
    destruct (transition i (q', [X'])) as [state | ] eqn: STEP; [ | discriminate].
    econs.
    + eapply transition_sound. exact STEP.
    + eapply replay_sound. exact LOOP.
Qed.

Theorem check_heads_iff (initial : Head) (head : Head)
  : (exists cert, check initial head cert = true) <-> (rtc (Pushdown.head_step rules) initial head /\ positive_steps (Pushdown.head_step rules) head head).
Proof.
  split.
  - intros (cert & CHECK). eapply check_heads. exact CHECK.
  - intros [REACHED CYCLE]. eapply check_complete; [exact REACHED | exact CYCLE].
Qed.

End CHECK.

Module Search.

Section SEARCH.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (Pushdown.rule Q Sigma).
#[local] Abbreviation State := (Q * list Sigma)%type.
#[local] Abbreviation Head := (Q * Sigma)%type.
#[local] Abbreviation Entry := (State * list nat)%type.

(** Entries share reversed path prefixes. Only applicable rules produce
    successors, and every successor gets its original rule index. *)
Definition successors : Entry -> list Entry :=
  let HACK go := go (L.combine (L.seq 0 (length rules)) rules) in
  HACK $ fun indexed => fun '(state, back) => L.mapMaybe (fun '(i, rho) => fmap (fun state' => (state', i :: back)) (apply_rule rho state)) indexed.

Lemma successors_spec (state : State) (back : list nat) (entry : Entry)
  : L.In entry (successors (state, back)) <-> (exists i, exists state', transition rules i state = Some state' /\ entry = (state', i :: back)).
Proof.
  unfold successors, B.dollar. rewrite L.in_mapMaybe_iff. split.
  - intros ([i rho] & INDEX & FOUND). rewrite in_combine_seq in INDEX.
    destruct (apply_rule rho state) as [state' | ] eqn: STEP; [ | discriminate].
    injection FOUND as <-. exists i, state'. unfold transition. rewrite INDEX. now split.
  - intros (i & state' & FOUND & ->). unfold transition in FOUND.
    destruct (L.nth_error rules i) as [rho | ] eqn: INDEX; [ | discriminate].
    exists (i, rho). rewrite in_combine_seq. split; [exact INDEX | ]. simpl in FOUND. now rewrite FOUND.
Qed.

Lemma replay_snoc (trace : list nat) (state : State) (state' : State) (i : nat) (state'' : State)
  (RUN : replay rules trace state = Some state')
  (STEP : transition rules i state' = Some state'')
  : replay rules (trace ++ [i]) state = Some state''.
Proof.
  revert state RUN. induction trace as [ | i' trace IH]; intros state RUN; simpl in RUN |- *.
  - injection RUN as ->. now rewrite STEP.
  - destruct (transition rules i' state) as [next | ]; [ | discriminate]. now eapply IH.
Qed.

Variable head : Head.
Variable positive : bool.

Definition accepts (trace : list nat) (result : option State) : bool :=
  (negb positive || negb (L.null trace)) && ends_at head result.

Lemma accepts_rev (trace : list nat) (result : option State)
  : accepts (L.rev trace) result = accepts trace result.
Proof.
  unfold accepts. enough (L.null (L.rev trace) = L.null trace) as EQ by now rewrite EQ.
  destruct (L.null trace) eqn: EMPTY; rewrite L.null_spec in EMPTY |- *; simpl in *.
  - now subst trace.
  - intros EQ. apply EMPTY. rewrite <- L.rev_involutive with (l := trace). now rewrite EQ.
Qed.

Definition eligible (entry : Entry) : bool :=
  accepts (snd entry) (Some (fst entry)).

Definition search_step (frontier : list Entry) : list Entry + list nat :=
  match L.find eligible frontier with
  | Some entry => inr (L.rev (snd entry))
  | None => inl (L.flat_map successors frontier)
  end.

(** A trace reaching the requested head bounds the number of breadth-first
    rounds. A shorter successful trace may stop the search earlier. *)
Lemma frontier_normal (trace : list nat) (target : State)
  : forall state : State, forall back : list nat, forall frontier : list Entry, L.In (state, back) frontier -> replay rules trace state = Some target -> accepts (L.rev trace ++ back) (Some target) = true -> SN.sn (SN.step_relation search_step) frontier.
Proof.
  induction trace as [ | i trace IH]; intros state back frontier MEMBER RUN OK; econs; intros frontier' NEXT.
  all: unfold SN.step_relation, search_step in NEXT; destruct (L.find eligible frontier) as [entry | ] eqn: FOUND; [discriminate | ]; injection NEXT as <-.
  - simpl in RUN. injection RUN as ->. simpl in OK.
    obtain BAD with FOUND MEMBER by L.find_none. change (accepts back (Some target) = false) in BAD. congruence.
  - simpl in RUN. destruct (transition rules i state) as [state' | ] eqn: STEP; [ | discriminate].
    eapply IH with (state := state') (back := i :: back); [ | exact RUN | ].
    + rewrite L.in_flat_map. exists (state, back). rewrite successors_spec. split; [exact MEMBER | now exists i, state'].
    + simpl in OK. rewrite <- L.app_assoc in OK. exact OK.
Qed.

Definition valid_frontier (start : State) (frontier : list Entry) : Prop :=
  forall entry, L.In entry frontier -> replay rules (L.rev (snd entry)) start = Some (fst entry).

Lemma search_step_sound (start : State) (frontier : list Entry) (trace : list nat)
  (RUN : SN.evaluates search_step frontier trace)
  (VALID : valid_frontier start frontier)
  : accepts trace (replay rules trace start) = true.
Proof.
  revert VALID. induction RUN as [frontier trace STOP | frontier frontier' trace STEP REST IH]; intros VALID.
  - unfold search_step in STOP. destruct (L.find eligible frontier) as [[state back] | ] eqn: FOUND; [ | discriminate].
    injection STOP as <-. obtain [IN OK] with FOUND by L.find_some.
    obtain REPLAY with IN by VALID. simpl in REPLAY |- *. rewrite REPLAY, accepts_rev. exact OK.
  - apply IH. unfold search_step in STEP. destruct (L.find eligible frontier); [discriminate | ]. injection STEP as <-.
    intros entry IN. rewrite L.in_flat_map in IN. destruct IN as ([state back] & MEMBER & CHILD).
    rewrite successors_spec in CHILD. destruct CHILD as (i & state' & NEXT & ->).
    simpl. eapply replay_snoc; [ | exact NEXT]. exact (VALID (state, back) MEMBER).
Qed.

Definition find_trace (start : State)
  (EXISTS : exists trace, accepts trace (replay rules trace start) = true)
  : {trace : list nat | accepts trace (replay rules trace start) = true}.
Proof.
  assert (NORMAL : SN.sn (SN.step_relation search_step) [(start, [])]).
  { destruct EXISTS as (trace & OK). destruct (replay rules trace start) as [target | ] eqn: RUN.
    - eapply frontier_normal with (trace := trace) (target := target) (state := start) (back := []); [now left | exact RUN | ].
      now rewrite L.app_nil_r, accepts_rev.
    - unfold accepts in OK. rewrite andb_true_iff in OK. destruct OK as [_ BAD]. discriminate.
  }
  exists (SN.run search_step [(start, [])] (SN.sn_intro_deferred 50 (fun _ : unit => NORMAL))).
  eapply search_step_sound; [apply SN.run_sound | ]. intros entry [<- | []]. reflexivity.
Defined.

End SEARCH.

End Search.

Section GENERATION.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (Pushdown.rule Q Sigma).
#[local] Abbreviation Head := (Q * Sigma)%type.

Definition generate (initial : Head) (head : Head)
  (REACHED : rtc (Pushdown.head_step rules) initial head)
  (CYCLE : positive_steps (Pushdown.head_step rules) head head)
  : { cert : t | check rules initial head cert = true }.
Proof.
  assert (BOTH : (exists trace, Search.accepts head false trace (replay rules trace (fst initial, [snd initial])) = true) /\ (exists trace, Search.accepts head true trace (replay rules trace (fst head, [snd head])) = true)).
  { obtain (cert & OK) with REACHED CYCLE by check_complete.
    destruct cert as [stem [ | i loop]]; [discriminate | ]. unfold check in OK. simpl in OK.
    destruct (ends_at head (replay rules stem (fst initial, [snd initial]))) eqn: STEM; [ | discriminate].
    split; [now exists stem | now exists (i :: loop)].
  }
  destruct (Search.find_trace rules head false (fst initial, [snd initial]) (proj1 BOTH)) as [stem STEM].
  destruct (Search.find_trace rules head true (fst head, [snd head]) (proj2 BOTH)) as [loop LOOP].
  exists (mk stem loop). unfold check, Search.accepts in *. simpl in STEM, LOOP |- *.
  destruct loop as [ | i loop]; [discriminate LOOP | ]. simpl. now rewrite STEM.
Defined.

End GENERATION.

Module Compressed.

Import BinaryTrie.

Variant node : Type :=
  | Pop (i : N)
  | Replace (i : N) (j : N)
  | Push (i : N) (j : N) (j' : N).

Variant hop : Type :=
  | ReplaceHead (i : N)
  | PushFirst (i : N)
  | PushSecond (i : N) (j : N).

#[projections(primitive)]
Record t : Type :=
  mk
  { pops : list node
  ; stem : list hop
  ; loop : list hop
  } as cert.

Section FOLD.

Context {A : Type} (atom : N -> A) (join : A -> A -> A) (empty : A).

Definition value (table : NMap.t A) (j : N) : A :=
  maybe empty id (NMap.lookup j table).

Definition node_value (table : NMap.t A) (d : node) : A :=
  match d with
  | Pop i => atom i
  | Replace i j => join (atom i) (value table j)
  | Push i j j' => join (atom i) (join (value table j) (value table j'))
  end.

Fixpoint fold_nodes (nodes : list node) (next : N) (table : NMap.t A) {struct nodes} : NMap.t A :=
  match nodes with
  | [] => table
  | d :: nodes' => fold_nodes nodes' (N.succ next) (NMap.insert next (node_value table d) table)
  end.

Definition hop_value (table : NMap.t A) (e : hop) : A :=
  match e with
  | ReplaceHead i | PushFirst i => atom i
  | PushSecond i j => join (atom i) (value table j)
  end.

Definition fold_path (table : NMap.t A) : list hop -> A :=
  L.fold_right (fun e => join (hop_value table e)) empty.

End FOLD.

Section FUSION.

Context {A : Type} {A' : Type} (R : A -> A' -> Prop).
Context (atom : N -> A) (join : A -> A -> A) (empty : A).
Context (atom' : N -> A') (join' : A' -> A' -> A') (empty' : A').
Hypothesis ATOM : forall i, R (atom i) (atom' i).
Hypothesis JOIN : forall x, forall x', forall y, forall y', R x y -> R x' y' -> R (join x x') (join' y y').
Hypothesis EMPTY : R empty empty'.

Definition related (table : NMap.t A) (table' : NMap.t A') : Prop :=
  forall i, R (value empty table i) (value empty' table' i).

Lemma related_empty
  : related NMap.empty NMap.empty.
Proof.
  intros i. unfold value. now rewrite !NMap.lookup_empty.
Qed.

Lemma fold_nodes_fusion (nodes : list node) (next : N) (table : NMap.t A) (table' : NMap.t A')
  (REL : related table table')
  : related (fold_nodes atom join empty nodes next table) (fold_nodes atom' join' empty' nodes next table').
Proof.
  revert next table table' REL. induction nodes as [ | d nodes IH]; intros next table table' REL; [exact REL | ].
  simpl. apply IH. intros i. unfold value. destruct (N.eq_dec next i) as [-> | NE].
  - rewrite !NMap.lookup_insert_eq. simpl. destruct d; simpl; eauto.
  - rewrite !NMap.lookup_insert_ne by congruence. exact (REL i).
Qed.

Lemma fold_path_fusion (table : NMap.t A) (table' : NMap.t A') (path : list hop)
  (REL : related table table')
  : R (fold_path atom join empty table path) (fold_path atom' join' empty' table' path).
Proof.
  induction path as [ | e path IH]; simpl; [exact EMPTY | ]. apply JOIN; [ | exact IH].
  destruct e; simpl; eauto.
Qed.

End FUSION.

Definition ordinal (i : N) : list nat :=
  [N.to_nat i].

Definition expand (cert : t) : PushdownCertificate.t :=
  let table := fold_nodes ordinal (@app nat) [] cert.(pops) 0%N NMap.empty in
  PushdownCertificate.mk (fold_path ordinal (@app nat) [] table cert.(stem)) (fold_path ordinal (@app nat) [] table cert.(loop)).

Section CHECK.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
#[local] Abbreviation Head := (Q * Sigma)%type.
#[local] Abbreviation Fact := (Head * Q)%type.
#[local] Abbreviation Index := (NMap.t (Pushdown.rule Q Sigma)).
Import DoNotations.
#[local] Open Scope monad_scope.

Definition pop_target (table : NMap.t Fact) (j : N) (head : Head) : option Q := do
  '(head', q) <- NMap.lookup j table;
  if Prelude.eqb head head' then ret q else None.

Definition infer_node (index : Index) (table : NMap.t Fact) (d : node) : option Fact := do
  let i := match d with Pop i | Replace i _ | Push i _ _ => i end;
  'rho <- NMap.lookup i index;
  match d, rho with
  | Pop _, Pushdown.Pop q X q' => ret ((q, X), q')
  | Replace _ j, Pushdown.Replace q X q' Y => do
    'q'' <- pop_target table j (q', Y);
    ret ((q, X), q'')
  | Push _ j j', Pushdown.Push q X q' Y Y' => do
    'q'' <- pop_target table j (q', Y);
    'q''' <- pop_target table j' (q'', Y');
    ret ((q, X), q''')
  | _, _ => None
  end.

Definition infer_hop (index : Index) (table : NMap.t Fact) (e : hop) : option (Head * Head) := do
  let i := match e with ReplaceHead i | PushFirst i | PushSecond i _ => i end;
  'rho <- NMap.lookup i index;
  match e, rho with
  | ReplaceHead _, Pushdown.Replace q X q' Y => ret ((q, X), (q', Y))
  | PushFirst _, Pushdown.Push q X q' Y _ => ret ((q, X), (q', Y))
  | PushSecond _ j, Pushdown.Push q X q' Y Y' => do
    'q'' <- pop_target table j (q', Y);
    ret ((q, X), (q'', Y'))
  | _, _ => None
  end.

Definition build_table (index : Index) : list node -> N -> NMap.t Fact -> option (NMap.t Fact) :=
  fix go (nodes : list node) (next : N) (table : NMap.t Fact) {struct nodes} : option (NMap.t Fact) :=
  match nodes with
  | [] => Some table
  | d :: nodes' => do
    'fact <- infer_node index table d;
    go nodes' (N.succ next) (NMap.insert next fact table)
  end.

Definition walk (index : Index) (table : NMap.t Fact) : list hop -> Head -> option Head :=
  fix go (path : list hop) (head : Head) {struct path} : option Head :=
  match path with
  | [] => Some head
  | e :: path' => do
    '(head', head'') <- infer_hop index table e;
    if Prelude.eqb head head' then go path' head'' else None
  end.

Definition check (rules : list (Pushdown.rule Q Sigma)) (initial : Head) (head : Head) (cert : t) : bool :=
  if L.null cert.(loop) then
    false
  else
    let index := NMap.indexed rules in
    match build_table index cert.(pops) 0%N NMap.empty with
    | Some table =>
      if Prelude.eqb (walk index table cert.(stem) initial) (Some head) then
        Prelude.eqb (walk index table cert.(loop) head) (Some head)
      else
        false
    | None => false
    end.

Lemma check_intro (rules : list (Pushdown.rule Q Sigma)) (initial : Head) (head : Head) (cert : t) (table : NMap.t Fact)
  (TABLE : build_table (NMap.indexed rules) cert.(pops) 0%N NMap.empty = Some table)
  (STEM : walk (NMap.indexed rules) table cert.(stem) initial = Some head)
  (LOOP : walk (NMap.indexed rules) table cert.(loop) head = Some head)
  (NONEMPTY : cert.(loop) ≠ [])
  : check rules initial head cert = true.
Proof.
  unfold check. destruct (L.null cert.(loop)) eqn: NULL.
  - destruct cert.(loop); [contradiction | discriminate].
  - rewrite TABLE, STEM, LOOP. assert (EQ : Prelude.eqb (Some head) (Some head) = true) by now rewrite eqb_eq.
    now rewrite EQ.
Qed.

Lemma pop_target_spec (table : NMap.t Fact) (j : N) (head : Head) (q : Q)
  : pop_target table j head = Some q <-> NMap.lookup j table = Some (head, q).
Proof.
  unfold pop_target. destruct (NMap.lookup j table) as [[head' q'] | ]; simpl.
  - destruct (Prelude.eqb head head') eqn: EQ.
    + rewrite eqb_eq in EQ. subst head'. split; intros SOME; now inv SOME.
    + split; [discriminate | ]. intros SOME. injection SOME as -> ->.
      assert (SAME : Prelude.eqb head head = true) by now rewrite eqb_eq. congruence.
  - split; discriminate.
Qed.

Variable rules : list (Pushdown.rule Q Sigma).
#[local] Abbreviation index := (NMap.indexed rules).
#[local] Abbreviation trace := (node_value ordinal (@app nat) []).
#[local] Abbreviation edge_trace := (hop_value ordinal (@app nat) []).
#[local] Abbreviation traces := (fold_nodes ordinal (@app nat) []).
#[local] Abbreviation path_trace := (fold_path ordinal (@app nat) []).

Lemma indexed_rule (i : N) (rho : Pushdown.rule Q Sigma)
  (FOUND : NMap.lookup i index = Some rho)
  : L.nth_error rules (N.to_nat i) = Some rho.
Proof.
  rewrite <- NMap.lookup_indexed, N2Nat.id. exact FOUND.
Qed.

Lemma replay_cat (u : list nat) (v : list nat) (state : Q * list Sigma) (state' : Q * list Sigma)
  (RUN : PushdownCertificate.replay rules u state = Some state')
  : PushdownCertificate.replay rules (u ++ v) state = PushdownCertificate.replay rules v state'.
Proof.
  revert state RUN. induction u as [ | i u IH]; intros state RUN; simpl in RUN |- *.
  - injection RUN as ->. reflexivity.
  - destruct (PushdownCertificate.transition rules i state); [now apply IH | discriminate].
Qed.

Definition table_replays (table : NMap.t Fact) (words : NMap.t (list nat)) : Prop :=
  forall j, forall q, forall X, forall q', NMap.lookup j table = Some ((q, X), q') -> forall omega, PushdownCertificate.replay rules (value [] words j) (q, X :: omega) = Some (q', omega).

Lemma apply_index (i : N) (rho : Pushdown.rule Q Sigma) (omega : list Sigma)
  (FOUND : NMap.lookup i index = Some rho)
  : PushdownCertificate.transition rules (N.to_nat i) (fst (Pushdown.rule_source rho), snd (Pushdown.rule_source rho) :: omega) = Some (Pushdown.rule_target rho, match rho with Pushdown.Pop _ _ _ => omega | Pushdown.Replace _ _ _ Y => Y :: omega | Pushdown.Push _ _ _ Y Y' => Y :: Y' :: omega end).
Proof.
  obtain RULE with FOUND by indexed_rule. unfold PushdownCertificate.transition. rewrite RULE.
  destruct rho; simpl; unfold PushdownCertificate.apply_rule; simpl.
  all: assert (SAME : Prelude.eqb (q, X) (q, X) = true) by now rewrite eqb_eq.
  all: now rewrite SAME.
Qed.

Lemma infer_node_replay (table : NMap.t Fact) (words : NMap.t (list nat)) (d : node) (q : Q) (X : Sigma) (q' : Q)
  (WORDS : table_replays table words)
  (CHECK : infer_node index table d = Some ((q, X), q'))
  : forall omega, PushdownCertificate.replay rules (trace words d) (q, X :: omega) = Some (q', omega).
Proof.
  intros omega. destruct d as [i | i j | i j j']; unfold infer_node in CHECK.
  all: destruct (NMap.lookup i index) as [rho | ] eqn: RULE; [ | discriminate].
  all: pose proof (apply_index i rho omega RULE) as RUN.
  all: destruct rho as [r Y r' | r Y r' Y' | r Y r' Y' Y'']; try discriminate;
    cbn [Pushdown.rule_source Pushdown.rule_target fst snd] in RUN.
  - injection CHECK as -> -> ->. cbn [node_value ordinal PushdownCertificate.replay]. now rewrite RUN.
  - simpl in CHECK. destruct (pop_target table j (r', Y')) as [r'' | ] eqn: CHILD; [ | discriminate].
    injection CHECK as -> -> ->. rewrite pop_target_spec in CHILD.
    cbn [node_value ordinal app PushdownCertificate.replay]. rewrite RUN. exact (WORDS j _ _ _ CHILD omega).
  - simpl in CHECK. destruct (pop_target table j (r', Y')) as [r'' | ] eqn: CHILD; [ | discriminate].
    simpl in CHECK. destruct (pop_target table j' (r'', Y'')) as [r''' | ] eqn: CHILD'; [ | discriminate].
    injection CHECK as -> -> ->. rewrite pop_target_spec in CHILD, CHILD'.
    cbn [node_value ordinal app PushdownCertificate.replay]. rewrite RUN. simpl.
    rewrite replay_cat with (state' := (r'', Y'' :: omega)); [exact (WORDS j' _ _ _ CHILD' omega) | exact (WORDS j _ _ _ CHILD (Y'' :: omega))].
Qed.

Lemma build_table_replays (nodes : list node) (next : N) (table : NMap.t Fact) (table' : NMap.t Fact) (words : NMap.t (list nat))
  (WORDS : table_replays table words)
  (BUILD : build_table index nodes next table = Some table')
  : table_replays table' (traces nodes next words).
Proof.
  revert next table words WORDS BUILD. induction nodes as [ | d nodes IH]; intros next table words WORDS BUILD.
  - injection BUILD as <-. exact WORDS.
  - simpl in BUILD |- *. destruct (infer_node index table d) as [[[q X] q'] | ] eqn: CHECK; [ | discriminate].
    eapply IH; [ | exact BUILD]. intros j r Y r' FOUND omega.
    destruct (N.eq_dec next j) as [-> | NE].
    + rewrite NMap.lookup_insert_eq in FOUND. injection FOUND as <- <- <-.
      unfold value. rewrite NMap.lookup_insert_eq. exact (infer_node_replay table words d q X q' WORDS CHECK omega).
    + rewrite NMap.lookup_insert_ne in FOUND by congruence. unfold value. rewrite NMap.lookup_insert_ne by congruence.
      exact (WORDS j _ _ _ FOUND omega).
Qed.

Lemma infer_hop_replay (table : NMap.t Fact) (words : NMap.t (list nat)) (e : hop) (head : Head) (head' : Head)
  (WORDS : table_replays table words)
  (CHECK : infer_hop index table e = Some (head, head'))
  : exists beta, forall omega, PushdownCertificate.replay rules (edge_trace words e) (fst head, snd head :: omega) = Some (fst head', snd head' :: (beta ++ omega)).
Proof.
  destruct e as [i | i | i j]; unfold infer_hop in CHECK.
  all: destruct (NMap.lookup i index) as [rho | ] eqn: RULE; [ | discriminate].
  all: pose proof (fun omega => apply_index i rho omega RULE) as RUN.
  all: destruct rho as [q X q' | q X q' Y | q X q' Y Y']; try discriminate;
    cbn [Pushdown.rule_source Pushdown.rule_target fst snd] in RUN.
  - injection CHECK as <- <-. exists []. intros omega. cbn [fst snd hop_value ordinal PushdownCertificate.replay app]. now rewrite RUN.
  - injection CHECK as <- <-. exists [Y']. intros omega. cbn [fst snd hop_value ordinal PushdownCertificate.replay app]. now rewrite RUN.
  - simpl in CHECK. destruct (pop_target table j (q', Y)) as [q'' | ] eqn: CHILD; [ | discriminate].
    injection CHECK as <- <-. rewrite pop_target_spec in CHILD. exists []. intros omega.
    cbn [fst snd hop_value ordinal PushdownCertificate.replay app]. rewrite RUN. exact (WORDS j _ _ _ CHILD (Y' :: omega)).
Qed.

Lemma walk_replay (table : NMap.t Fact) (words : NMap.t (list nat)) (path : list hop) (head : Head) (head' : Head)
  (WORDS : table_replays table words)
  (WALK : walk index table path head = Some head')
  : forall omega, exists omega', PushdownCertificate.replay rules (path_trace words path) (fst head, snd head :: omega) = Some (fst head', snd head' :: omega').
Proof.
  revert head WALK. induction path as [ | e path IH]; intros head WALK omega.
  - injection WALK as ->. now exists omega.
  - simpl in WALK. destruct (infer_hop index table e) as [[head'' head'''] | ] eqn: CHECK; [ | discriminate].
    simpl in WALK. destruct (Prelude.eqb head head'') eqn: SAME; [ | discriminate].
    rewrite eqb_eq in SAME. subst head''. obtain (beta & RUN) with WORDS CHECK by infer_hop_replay.
    destruct (IH head''' WALK (beta ++ omega)) as (omega' & REST). exists omega'. simpl.
    rewrite replay_cat with (state' := (fst head''', snd head''' :: (beta ++ omega))); [exact REST | exact (RUN omega)].
Qed.

Lemma path_trace_nonempty (words : NMap.t (list nat)) (path : list hop)
  (NONEMPTY : path ≠ [])
  : path_trace words path ≠ [].
Proof.
  destruct path as [ | [i | i | i j] path]; [contradiction | discriminate | discriminate | discriminate].
Qed.

Theorem check_expand (initial : Head) (head : Head) (cert : t)
  (CHECK : check rules initial head cert = true)
  : PushdownCertificate.check rules initial head (expand cert) = true.
Proof.
  unfold check in CHECK. destruct (L.null cert.(loop)) eqn: NULL; [discriminate | ].
  destruct (build_table index cert.(pops) 0%N NMap.empty) as [table | ] eqn: BUILD; [ | discriminate].
  destruct (Prelude.eqb (walk index table cert.(stem) initial) (Some head)) eqn: STEM; [ | discriminate].
  rewrite eqb_eq in STEM, CHECK.
  assert (WORDS : table_replays table (traces cert.(pops) 0%N NMap.empty)).
  { eapply build_table_replays; [ | exact BUILD]. intros j q X q' FOUND. rewrite NMap.lookup_empty in FOUND. discriminate. }
  rewrite PushdownCertificate.check_spec. unfold expand. cbn [PushdownCertificate.stem PushdownCertificate.loop]. splits.
  - apply path_trace_nonempty. intros EMPTY. rewrite EMPTY in NULL. discriminate.
  - rewrite PushdownCertificate.ends_at_spec. exact (walk_replay table _ cert.(stem) initial head WORDS STEM []).
  - rewrite PushdownCertificate.ends_at_spec. exact (walk_replay table _ cert.(loop) head head WORDS CHECK []).
Qed.

End CHECK.

Section ORDINALS.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (Pushdown.rule Q Sigma).
#[local] Abbreviation Head := (Q * Sigma)%type.
#[local] Abbreviation Fact := (Head * Q)%type.
#[local] Abbreviation index := (NMap.indexed rules).
#[local] Abbreviation limit := (N.of_nat (length rules)).

Definition node_ordinals (bound : N) (next : N) (d : node) : Prop :=
  match d with
  | Pop i => (i < bound)%N
  | Replace i j => (i < bound /\ j < next)%N
  | Push i j j' => (i < bound /\ j < next /\ j' < next)%N
  end.

Definition hop_ordinals (bound : N) (next : N) (e : hop) : Prop :=
  match e with
  | ReplaceHead i | PushFirst i => (i < bound)%N
  | PushSecond i j => (i < bound /\ j < next)%N
  end.

Definition allocated (table : NMap.t Fact) (next : N) : Prop :=
  forall j, forall fact, NMap.lookup j table = Some fact -> (j < next)%N.

Lemma rule_ordinal (i : N) (rho : Pushdown.rule Q Sigma)
  (INDEX : NMap.lookup i index = Some rho)
  : (i < limit)%N.
Proof.
  obtain LOOK with INDEX by indexed_rule.
  assert (BOUND : N.to_nat i < length rules) by now rewrite <- L.nth_error_Some, LOOK.
  lia.
Qed.

Lemma node_ordinal (table : NMap.t Fact) (next : N) (d : node) (fact : Fact)
  (ALLOCATED : allocated table next)
  (CHECK : infer_node index table d = Some fact)
  : node_ordinals limit next d.
Proof.
  destruct d as [i | i j | i j j']; unfold infer_node in CHECK.
  all: destruct (NMap.lookup i index) as [rho | ] eqn: IDX; [ | discriminate].
  all: obtain BOUND with IDX by rule_ordinal.
  all: destruct rho as [q X q' | q X q' Y | q X q' Y Y']; simpl in CHECK |- *; try discriminate.
  - exact BOUND.
  - destruct (pop_target table j (q', Y)) as [q'' | ] eqn: CHILD; [ | discriminate].
    rewrite pop_target_spec in CHILD. split; [exact BOUND | exact (ALLOCATED _ _ CHILD)].
  - destruct (pop_target table j (q', Y)) as [q'' | ] eqn: CHILD; [ | discriminate].
    simpl in CHECK. destruct (pop_target table j' (q'', Y')) eqn: CHILD'; [ | discriminate].
    rewrite pop_target_spec in CHILD, CHILD'. splits; [exact BOUND | exact (ALLOCATED _ _ CHILD) | exact (ALLOCATED _ _ CHILD')].
Qed.

Lemma build_ordinals (nodes : list node) (next : N) (table : NMap.t Fact) (table' : NMap.t Fact)
  (ALLOCATED : allocated table next)
  (BUILD : build_table index nodes next table = Some table')
  : (forall i, forall d, L.nth_error nodes i = Some d -> node_ordinals limit (next + N.of_nat i)%N d) /\ allocated table' (next + N.of_nat (length nodes))%N.
Proof.
  revert next table ALLOCATED BUILD. induction nodes as [ | d nodes IH]; intros next table ALLOCATED BUILD.
  - injection BUILD as <-. split; [now intros [ | i] d BAD; discriminate | now rewrite N.add_0_r].
  - simpl in BUILD. destruct (infer_node index table d) as [fact | ] eqn: CHECK; [ | discriminate].
    assert (NEXT : allocated (NMap.insert next fact table) (N.succ next)).
    { intros j fact' FOUND. destruct (N.eq_dec j next) as [-> | NE]; [lia | ].
      rewrite NMap.lookup_insert_ne in FOUND by congruence. obtain BOUND with FOUND by ALLOCATED. lia.
    }
    obtain [NODES TABLE] with NEXT BUILD by IH. split.
    + intros [ | i] d' LOOK.
      * injection LOOK as <-. rewrite N.add_0_r. eapply node_ordinal; eassumption.
      * replace (next + N.of_nat (S i))%N with (N.succ next + N.of_nat i)%N by lia. now eapply NODES.
    + simpl length. replace (next + N.of_nat (S (length nodes)))%N with (N.succ next + N.of_nat (length nodes))%N by lia. exact TABLE.
Qed.

Lemma walk_ordinals (table : NMap.t Fact) (next : N) (path : list hop) (head : Head) (head' : Head)
  (ALLOCATED : allocated table next)
  (WALK : walk index table path head = Some head')
  : L.Forall (hop_ordinals limit next) path.
Proof.
  revert head WALK. induction path as [ | e path IH]; intros head WALK; [econs | ].
  simpl in WALK. destruct (infer_hop index table e) as [[h h'] | ] eqn: CHECK; [ | discriminate].
  simpl in WALK. destruct (Prelude.eqb head h); [ | discriminate]. econs; [ | exact (IH h' WALK)].
  destruct e as [i | i | i j]; unfold infer_hop in CHECK.
  all: destruct (NMap.lookup i index) as [rho | ] eqn: IDX; [ | discriminate].
  all: obtain BOUND with IDX by rule_ordinal.
  all: destruct rho as [q X q' | q X q' Y | q X q' Y Y']; simpl in CHECK |- *; try discriminate; try exact BOUND.
  destruct (pop_target table j (q', Y)) eqn: CHILD; [ | discriminate].
  rewrite pop_target_spec in CHILD. split; [exact BOUND | exact (ALLOCATED _ _ CHILD)].
Qed.

(** Every rule ordinal belongs to the original table. In the i-th pop node all
    child ordinals are strictly below i, including when both references agree. *)
Theorem check_ordinals (initial : Head) (head : Head) (cert : t)
  (CHECK : check rules initial head cert = true)
  : (forall i, forall d, L.nth_error cert.(pops) i = Some d -> node_ordinals limit (N.of_nat i) d) /\ L.Forall (hop_ordinals limit (N.of_nat (length cert.(pops)))) cert.(stem) /\ L.Forall (hop_ordinals limit (N.of_nat (length cert.(pops)))) cert.(loop).
Proof.
  unfold check in CHECK. destruct (L.null cert.(loop)); [discriminate | ].
  destruct (build_table index cert.(pops) 0%N NMap.empty) as [table | ] eqn: BUILD; [ | discriminate].
  destruct (Prelude.eqb (walk index table cert.(stem) initial) (Some head)) eqn: STEM; [ | discriminate].
  rewrite eqb_eq in STEM, CHECK.
  assert (EMPTY : allocated NMap.empty 0%N).
  { intros j fact FOUND. rewrite NMap.lookup_empty in FOUND. discriminate. }
  obtain [NODES TABLE] with EMPTY BUILD by build_ordinals. splits; [exact NODES | | ].
  - eapply walk_ordinals; [exact TABLE | exact STEM].
  - eapply walk_ordinals; [exact TABLE | exact CHECK].
Qed.

End ORDINALS.

End Compressed.

End PushdownCertificate.

Module PushdownCertificateDomain.

Section DOMAIN.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (Pushdown.rule Q Sigma).
Variable initial head : Q * Sigma.

Definition rule_controls (rho : Pushdown.rule Q Sigma) : list Q :=
  [fst (Pushdown.rule_source rho); Pushdown.rule_target rho].

Definition rule_symbols (rho : Pushdown.rule Q Sigma) : list Sigma :=
  match rho with
  | Pushdown.Pop _ X _ => [X]
  | Pushdown.Replace _ X _ Y => [X; Y]
  | Pushdown.Push _ X _ Y Y' => [X; Y; Y']
  end.

Definition controls : list Q :=
  L.nodup Q_hasEqDec (fst initial :: fst head :: L.flat_map rule_controls rules).

Definition symbols : list Sigma :=
  L.nodup Sigma_hasEqDec (snd initial :: snd head :: L.flat_map rule_symbols rules).

Definition heads : list (Q * Sigma) :=
  L.list_prod controls symbols.

Lemma heads_length
  : length heads = length controls * length symbols.
Proof.
  apply L.length_prod.
Qed.

Lemma head_initial
  : L.In initial heads.
Proof.
  unfold heads, controls, symbols. destruct initial as [q X]. rewrite L.in_prod_iff, !L.nodup_In. simpl. tauto.
Qed.

Lemma head_target
  : L.In head heads.
Proof.
  unfold heads, controls, symbols. destruct head as [q X]. rewrite L.in_prod_iff, !L.nodup_In. simpl. tauto.
Qed.

Lemma rule_control_inside (rho : Pushdown.rule Q Sigma) (q : Q)
  (RULE : L.In rho rules)
  (CONTROL : L.In q (rule_controls rho))
  : L.In q controls.
Proof.
  unfold controls. rewrite L.nodup_In. right; right. rewrite L.in_flat_map. now exists rho.
Qed.

Lemma rule_symbol_inside (rho : Pushdown.rule Q Sigma) (X : Sigma)
  (RULE : L.In rho rules)
  (SYMBOL : L.In X (rule_symbols rho))
  : L.In X symbols.
Proof.
  unfold symbols. rewrite L.nodup_In. right; right. rewrite L.in_flat_map. now exists rho.
Qed.

Lemma rule_source_inside (rho : Pushdown.rule Q Sigma)
  (RULE : L.In rho rules)
  : L.In (Pushdown.rule_source rho) heads.
Proof.
  destruct rho; cbn [Pushdown.rule_source]; unfold heads; rewrite L.in_prod_iff; split.
  all: first [eapply rule_control_inside; [exact RULE | now left] | eapply rule_symbol_inside; [exact RULE | now left]].
Qed.

Lemma pops_destination_inside (q : Q) (X : Sigma) (q' : Q)
  (POP : Pushdown.pops rules q X q')
  : L.In q' controls.
Proof.
  obtain TARGET with POP by Pushdown.pops_target. rewrite L.in_map_iff in TARGET. destruct TARGET as (rho & <- & RULE).
  eapply rule_control_inside; [exact RULE | now right; left].
Qed.

Lemma head_source_inside (head' : Q * Sigma) (head'' : Q * Sigma)
  (STEP : Pushdown.head_step rules head' head'')
  : L.In head' heads.
Proof.
  destruct STEP.
  - exact (rule_source_inside (Pushdown.Replace q X q' Y) RULE).
  - exact (rule_source_inside (Pushdown.Push q X q' Y Y') RULE).
  - exact (rule_source_inside (Pushdown.Push q X q' Y Y') RULE).
Qed.

Lemma head_target_inside (head' : Q * Sigma) (head'' : Q * Sigma)
  (STEP : Pushdown.head_step rules head' head'')
  : L.In head'' heads.
Proof.
  destruct STEP; unfold heads; rewrite L.in_prod_iff; split.
  - eapply rule_control_inside; [exact RULE | now right; left].
  - eapply rule_symbol_inside; [exact RULE | now right; left].
  - eapply rule_control_inside; [exact RULE | now right; left].
  - eapply rule_symbol_inside; [exact RULE | now right; left].
  - eapply pops_destination_inside. exact POP.
  - eapply rule_symbol_inside; [exact RULE | now right; right; left].
Qed.

(** A bound in terms of distinct symbols and controls, including the two
    endpoints even when neither has an incident rule. *)
Lemma facts_bound (facts : list ((Q * Sigma) * Q))
  (UNIQUE : L.NoDup facts)
  (POPS : forall q, forall X, forall q', L.In ((q, X), q') facts -> Pushdown.pops rules q X q')
  : length facts <= length controls * length symbols * length controls.
Proof.
  rewrite <- heads_length, <- L.length_prod. eapply L.NoDup_incl_length; [exact UNIQUE | ].
  intros [[q X] q'] IN. obtain POP with IN by POPS. rewrite L.in_prod_iff. split.
  - obtain SOURCE with POP by Pushdown.pops_source. rewrite L.in_map_iff in SOURCE. destruct SOURCE as (rho & <- & RULE).
    now eapply rule_source_inside.
  - eapply pops_destination_inside. exact POP.
Qed.

End DOMAIN.

End PushdownCertificateDomain.

Module PushdownCertificateGen.

Import PushdownCertificate.Compressed.
Import BinaryTrie.
Import DoNotations.
#[local] Open Scope monad_scope.

Section GENERATION.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (Pushdown.rule Q Sigma).
#[local] Abbreviation Head := (Q * Sigma)%type.
#[local] Abbreviation Fact := (Head * Q)%type.
#[local] Abbreviation index := (NMap.indexed rules).
#[local] Abbreviation Table := (NMap.t Fact).
#[local] Abbreviation Index := (NMap.t (Pushdown.rule Q Sigma)).

(** List the destinations and their proof IDs once per source head. *)
Definition destinations (facts : list (N * Fact)) (head : Head) : list (N * Q) :=
  let HACK go := L.mapMaybe go facts in
  HACK $ fun '(j, (head', q)) => if Prelude.eqb head head' then Some (j, q) else None.

Lemma destinations_spec (facts : list (N * Fact)) (head : Head) (j : N) (q : Q)
  : L.In (j, q) (destinations facts head) <-> L.In (j, (head, q)) facts.
Proof.
  unfold destinations, B.dollar. rewrite L.in_mapMaybe_iff. split.
  - intros ([j' [head' q']] & MEMBER & EQ).
    destruct (Prelude.eqb head head') eqn: SAME; [ | discriminate]. rewrite eqb_eq in SAME.
    injection EQ as -> ->. now subst.
  - intros MEMBER. exists (j, (head, q)). split; [exact MEMBER | ].
    assert (EQ : Prelude.eqb head head = true) by now rewrite eqb_eq. now rewrite EQ.
Qed.

Definition roots (entries : list (N * Pushdown.rule Q Sigma)) : list node :=
  let HACK go := L.mapMaybe go entries in
  HACK $ fun '(i, rho) =>
    match rho with
    | Pushdown.Pop _ _ _ => Some (Pop i)
    | _ => None
    end.

(** A new fact may discharge either premise of a push. The second premise
    can be the new fact itself. *)
Definition activate (facts : list (N * Fact)) (j : N) (fact : Fact) (entry : N * Pushdown.rule Q Sigma) : list node :=
  let '(i, rho) := entry in
  match rho with
  | Pushdown.Pop _ _ _ => []
  | Pushdown.Replace _ _ q X => if Prelude.eqb (fst fact) (q, X) then [Replace i j] else []
  | Pushdown.Push _ _ q X X' =>
    let lefts := if Prelude.eqb (fst fact) (q, X) then map (fun item => Push i j (fst item)) (destinations facts (snd fact, X')) else [] in
    let rights := if Prelude.eqb (snd (fst fact)) X' then L.mapMaybe (fun item => if Prelude.eqb (snd item) (fst (fst fact)) then Some (Push i (fst item) j) else None) (destinations facts (q, X)) else [] in
    lefts ++ rights
  end.

#[projections(primitive)]
Record state : Type :=
  mk_state
  { known : list Fact
  ; back : list node
  ; next : N
  ; conclusions : Table
  ; agenda : list node
  } as st.

Definition fresh (rule_index : Index) (st : state) (d : node) : option Fact := do
  'fact <- infer_node rule_index st.(conclusions) d;
  if L.in_dec (fun x => fun y => B.decide (x = y)) fact st.(known) then None else Some fact.

Definition pick (rule_index : Index) (st : state) : list node -> option (node * Fact * list node) :=
  fix go (pending : list node) {struct pending} : option (node * Fact * list node) :=
  match pending with
  | [] => None
  | d :: pending' =>
    match fresh rule_index st d with
    | Some fact => Some (d, fact, pending')
    | None => go pending'
    end
  end.

Lemma pick_some (st : state) (pending : list node) (d : node) (fact : Fact) (pending' : list node)
  (PICK : pick index st pending = Some (d, fact, pending'))
  : fresh index st d = Some fact /\ forall d', forall fact', L.In d' pending -> fresh index st d' = Some fact' -> d' = d \/ L.In d' pending'.
Proof.
  induction pending as [ | d' pending IH]; simpl in PICK; [discriminate | ].
  destruct (fresh index st d') as [fact' | ] eqn: OBS.
  - injection PICK as <- <- <-. split; [exact OBS | ]. intros d'' fact'' [<- | MEMBER] _; tauto.
  - obtain [FOUND REST] with PICK by IH. split; [exact FOUND | ].
    intros d'' fact'' [<- | MEMBER] FOUND'; [congruence | exact (REST d'' fact'' MEMBER FOUND')].
Qed.

Lemma pick_none (st : state) (pending : list node)
  (NONE : pick index st pending = None)
  : forall d, L.In d pending -> fresh index st d = None.
Proof.
  induction pending as [ | d pending IH]; simpl in NONE; [now intros d [] | ].
  destruct (fresh index st d) eqn: OBS; [discriminate | ].
  intros d' [<- | IN]; [exact OBS | now eapply IH].
Qed.

Lemma fresh_spec (st : state) (d : node) (fact : Fact)
  : fresh index st d = Some fact <-> (infer_node index st.(conclusions) d = Some fact /\ ~ L.In fact st.(known)).
Proof.
  unfold fresh. destruct (infer_node index st.(conclusions) d) as [fact' | ]; simpl; [ | split; [discriminate | intuition discriminate]].
  destruct (L.in_dec (fun x => fun y => B.decide (x = y)) fact' st.(known)) as [KNOWN | ABSENT].
  - split; [discriminate | ]. intros [EQ MISSING]. injection EQ as ->. contradiction.
  - split.
    + intros EQ. injection EQ as ->. now split.
    + intros [EQ _]. exact EQ.
Qed.

Definition extend (entries : list (N * Pushdown.rule Q Sigma)) (st : state) (d : node) (fact : Fact) (pending : list node) : state :=
  let j := st.(next) in
  let table := NMap.insert j fact st.(conclusions) in
  let added := L.flat_map (activate (NMap.elements table) j fact) entries in
  mk_state (fact :: st.(known)) (d :: st.(back)) (N.succ j) table (added ++ pending).

Definition advance (rule_index : Index) (entries : list (N * Pushdown.rule Q Sigma)) (st : state) : state + state :=
  match pick rule_index st st.(agenda) with
  | Some (d, fact, pending) => inl (extend entries st d fact pending)
  | None => inr st
  end.

Definition justified (fact : Fact) : Prop :=
  Pushdown.pops rules (fst (fst fact)) (snd (fst fact)) (snd fact).

Definition typed (table : Table) : Prop :=
  forall j, forall fact, NMap.lookup j table = Some fact -> justified fact.

Lemma indexed_member (i : N) (rho : Pushdown.rule Q Sigma)
  (FOUND : NMap.lookup i index = Some rho)
  : L.In rho rules.
Proof.
  eapply L.nth_error_In. eapply indexed_rule. exact FOUND.
Qed.

Lemma infer_typed (table : Table) (d : node) (fact : Fact)
  (TYPED : typed table)
  (INFER : infer_node index table d = Some fact)
  : justified fact.
Proof.
  destruct d as [i | i j | i j j']; unfold infer_node in INFER;
    destruct (NMap.lookup i index) as [rho | ] eqn: RULE; [ | discriminate | | discriminate | | discriminate];
    obtain RULE' with RULE by indexed_member;
    destruct rho as [q X q' | q X q' Y | q X q' Y Y']; simpl in INFER; try discriminate.
  - injection INFER as <-. now econs.
  - destruct (pop_target table j (q', Y)) as [q'' | ] eqn: POP; [ | discriminate].
    injection INFER as <-. eapply Pushdown.pops_replace; [exact RULE' | ].
    rewrite pop_target_spec in POP. exact (TYPED _ _ POP).
  - destruct (pop_target table j (q', Y)) as [q'' | ] eqn: POP; [ | discriminate].
    simpl in INFER.
    destruct (pop_target table j' (q'', Y')) as [q''' | ] eqn: POP'; [ | discriminate].
    injection INFER as <-. rewrite pop_target_spec in POP, POP'.
    eapply Pushdown.pops_push; [exact RULE' | exact (TYPED _ _ POP) | exact (TYPED _ _ POP')].
Qed.

Lemma typed_extend (st : state) (fact : Fact)
  (TYPED : typed st.(conclusions))
  (FACT : justified fact)
  : typed (NMap.insert st.(next) fact st.(conclusions)).
Proof.
  intros j fact' FOUND. destruct (N.eq_dec j st.(next)) as [-> | NE].
  - rewrite NMap.lookup_insert_eq in FOUND. now injection FOUND as <-.
  - rewrite NMap.lookup_insert_ne in FOUND by exact NE. exact (TYPED _ _ FOUND).
Qed.

Lemma advance_sn (entries : list (N * Pushdown.rule Q Sigma))
  : forall st, typed st.(conclusions) -> SN.sn (SN.step_relation (advance index entries)) st.
Proof.
  intros st. pose proof (SN.finite_growth_hasSN (Pushdown.pop_domain rules) (fun fact => L.In fact st.(known))) as NORMAL.
  remember (fun fact => L.In fact st.(known)) as seen eqn: SAME. revert st SAME.
  induction NORMAL as [seen _ IH]. intros st -> TYPED. econs. intros st' STEP.
  unfold SN.step_relation, advance in STEP. destruct (pick index st st.(agenda)) as [[[d fact] pending] | ] eqn: PICK; [ | discriminate].
  injection STEP as <-. obtain [FOUND _] with PICK by pick_some. rewrite fresh_spec in FOUND. destruct FOUND as [INFER ABSENT].
  obtain FACT with TYPED INFER by infer_typed. eapply IH with (x' := fun x => L.In x (fact :: st.(known))).
  - eapply SN.finite_growth_intro with (x := fact).
    + destruct fact as [[q X] q']. now eapply Pushdown.pops_inside.
    + exact ABSENT.
    + now left.
    + intros x IN. now right.
  - reflexivity.
  - now eapply typed_extend.
Defined.

Definition initial (entries : list (N * Pushdown.rule Q Sigma)) : state :=
  mk_state [] [] 0%N NMap.empty (roots entries).

Lemma initial_typed (entries : list (N * Pushdown.rule Q Sigma))
  : typed (initial entries).(conclusions).
Proof.
  intros j fact IN. change (NMap.lookup j NMap.empty = Some fact) in IN. rewrite NMap.lookup_empty in IN. discriminate.
Qed.

Definition saturate : state :=
  let rule_index := index in
  let entries := NMap.elements rule_index in
  let st := initial entries in
  SN.run (advance rule_index entries) st (SN.sn_intro_deferred 50 (fun _ : unit => advance_sn entries st (initial_typed entries))).

Lemma saturate_eval
  : SN.evaluates (advance index (NMap.elements index)) (initial (NMap.elements index)) saturate.
Proof.
  apply SN.run_sound.
Qed.

Lemma target_other (table : Table) (j : N) (fact : Fact) (j' : N) (head : Head)
  (NE : j' ≠ j)
  : pop_target (NMap.insert j fact table) j' head = pop_target table j' head.
Proof.
  unfold pop_target. now rewrite NMap.lookup_insert_ne.
Qed.

Lemma activate_left (facts : list (N * Fact)) (i : N) (j : N) (j' : N) (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (Y' : Sigma) (q'' : Q) (q''' : Q)
  (CHILD : L.In (j', ((q'', Y'), q''')) facts)
  : L.In (Push i j j') (activate facts j ((q', Y), q'') (i, Pushdown.Push q X q' Y Y')).
Proof.
  unfold activate. cbn [fst snd]. rewrite L.in_app_iff. left.
  assert (EQ : Prelude.eqb (q', Y) (q', Y) = true) by now rewrite eqb_eq.
  rewrite EQ, L.in_map_iff. exists (j', q'''). split; [reflexivity | now rewrite destinations_spec].
Qed.

Lemma activate_right (facts : list (N * Fact)) (i : N) (j : N) (j' : N) (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (Y' : Sigma) (q'' : Q) (q''' : Q)
  (CHILD : L.In (j, ((q', Y), q'')) facts)
  : L.In (Push i j j') (activate facts j' ((q'', Y'), q''') (i, Pushdown.Push q X q' Y Y')).
Proof.
  unfold activate. cbn [fst snd]. rewrite L.in_app_iff. right.
  assert (EQ : Prelude.eqb Y' Y' = true) by now rewrite eqb_eq.
  rewrite EQ, L.in_mapMaybe_iff. exists (j, q''). split; [now rewrite destinations_spec | ].
  cbn [fst snd]. assert (EQ' : Prelude.eqb q'' q'' = true) by now rewrite eqb_eq. now rewrite EQ'.
Qed.

Lemma activate_covers (table : Table) (j : N) (fact : Fact) (d : node) (fact' : Fact)
  (INFER : infer_node index (NMap.insert j fact table) d = Some fact')
  : infer_node index table d = Some fact' \/ L.In d (L.flat_map (activate (NMap.elements (NMap.insert j fact table)) j fact) (NMap.elements index)).
Proof.
  destruct d as [i | i k | i k k']; unfold infer_node in INFER |- *;
    destruct (NMap.lookup i index) as [rho | ] eqn: RULE; [ | discriminate | | discriminate | | discriminate].
  all: assert (MEMBER : L.In (i, rho) (NMap.elements index)) by now rewrite NMap.elements_spec.
  all: destruct rho as [q X q' | q X q' Y | q X q' Y Y']; simpl in INFER |- *; try discriminate.
  - now left.
  - destruct (N.eq_dec k j) as [-> | NE]; [ | left; now rewrite target_other in INFER].
    destruct (pop_target (NMap.insert j fact table) j (q', Y)) as [q'' | ] eqn: POP; [ | discriminate].
    rewrite pop_target_spec in POP. rewrite NMap.lookup_insert_eq in POP. injection POP as ->.
    right. rewrite L.in_flat_map. eexists; split; [exact MEMBER | ].
    unfold activate. cbn [fst snd]. assert (EQ : Prelude.eqb (q', Y) (q', Y) = true) by now rewrite eqb_eq. rewrite EQ. now left.
  - destruct (pop_target (NMap.insert j fact table) k (q', Y)) as [q'' | ] eqn: POP; [ | discriminate]. simpl in INFER.
    destruct (pop_target (NMap.insert j fact table) k' (q'', Y')) as [q''' | ] eqn: POP'; [ | discriminate].
    destruct (N.eq_dec k j) as [-> | NE].
    + right. rewrite L.in_flat_map. eexists; split; [exact MEMBER | ]. rewrite pop_target_spec in POP, POP'.
      rewrite NMap.lookup_insert_eq in POP. injection POP as ->. apply activate_left with (q''' := q'''). now rewrite NMap.elements_spec.
    + destruct (N.eq_dec k' j) as [-> | NE'].
      * right. rewrite L.in_flat_map. eexists; split; [exact MEMBER | ]. rewrite pop_target_spec in POP, POP'.
        rewrite NMap.lookup_insert_eq in POP'. injection POP' as ->. apply activate_right. now rewrite NMap.elements_spec.
      * left. rewrite target_other in POP by exact NE. rewrite target_other in POP' by exact NE'.
        rewrite POP. simpl. now rewrite POP'.
Qed.

Lemma build_snoc (nodes : list node) (start : N) (table : Table) (table' : Table) (d : node) (fact : Fact)
  (BUILD : build_table index nodes start table = Some table')
  (INFER : infer_node index table' d = Some fact)
  : build_table index (nodes ++ [d]) start table = Some (NMap.insert (start + N.of_nat (length nodes))%N fact table').
Proof.
  revert start table BUILD. induction nodes as [ | d' nodes IH]; intros start table BUILD.
  - injection BUILD as <-. cbn [app build_table length]. rewrite INFER, N.add_0_r. reflexivity.
  - cbn [app build_table] in BUILD |- *. destruct (infer_node index table d') as [fact' | ] eqn: FIRST; [ | discriminate].
    cbn [length]. replace (start + N.of_nat (S (length nodes)))%N with (N.succ start + N.of_nat (length nodes))%N by lia.
    now apply IH.
Qed.

#[projections(primitive)]
Record invariant (st : state) : Prop :=
  { consistent : build_table index (rev st.(back)) 0%N NMap.empty = Some st.(conclusions)
  ; numbered : st.(next) = N.of_nat (length st.(back))
  ; aligned : length st.(back) = length st.(known)
  ; unique : L.NoDup st.(known)
  ; bounded : forall j, forall fact, NMap.lookup j st.(conclusions) = Some fact -> (j < st.(next))%N
  ; represented : forall fact, L.In fact st.(known) -> exists j, NMap.lookup j st.(conclusions) = Some fact
  ; sound : typed st.(conclusions)
  ; scheduled : forall d, forall fact, infer_node index st.(conclusions) d = Some fact -> L.In fact st.(known) \/ L.In d st.(agenda)
  }.

Lemma initial_invariant
  : invariant (initial (NMap.elements index)).
Proof.
  econs; cbn [initial conclusions known back next agenda].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - econs.
  - intros j fact LOOK. rewrite NMap.lookup_empty in LOOK. discriminate.
  - now intros fact [].
  - exact (initial_typed (NMap.elements index)).
  - intros d fact INFER. right.
    destruct d as [i | i j | i j j']; unfold infer_node in INFER;
      destruct (NMap.lookup i index) as [rho | ] eqn: RULE; [ | discriminate | | discriminate | | discriminate];
      destruct rho as [q X q' | q X q' Y | q X q' Y Y']; simpl in INFER; try discriminate.
    + unfold roots, B.dollar. rewrite L.in_mapMaybe_iff. exists (i, Pushdown.Pop q X q'). split; [now rewrite NMap.elements_spec | reflexivity].
    + unfold pop_target in INFER. rewrite NMap.lookup_empty in INFER. discriminate.
    + unfold pop_target in INFER. rewrite NMap.lookup_empty with (key := j) in INFER. discriminate.
Qed.

Lemma invariant_step (st : state) (st' : state)
  (VALID : invariant st)
  (STEP : advance index (NMap.elements index) st = inl st')
  : invariant st'.
Proof.
  unfold advance in STEP. destruct (pick index st st.(agenda)) as [[[d fact] pending] | ] eqn: PICK; [ | discriminate].
  injection STEP as <-. obtain [FOUND REST] with PICK by pick_some. rewrite fresh_spec in FOUND. destruct FOUND as [INFER ABSENT].
  destruct VALID as [BUILD NUMBER LENGTH ND BOUND REPR TYPED COVER]. econs; cbn [extend known back next conclusions agenda].
  - rewrite NUMBER, <- L.length_rev. eapply build_snoc; [exact BUILD | exact INFER].
  - cbn [length]. lia.
  - cbn [length]. lia.
  - now econs.
  - intros j fact' LOOK. destruct (N.eq_dec j st.(next)) as [-> | NE]; [lia | ].
    rewrite NMap.lookup_insert_ne in LOOK by exact NE. obtain SMALL with LOOK by BOUND. lia.
  - intros fact' [<- | MEMBER]; [exists st.(next); apply NMap.lookup_insert_eq | ].
    obtain (j & LOOK) with MEMBER by REPR. exists j. obtain SMALL with LOOK by BOUND. now rewrite NMap.lookup_insert_ne by lia.
  - eapply typed_extend; [exact TYPED | eapply infer_typed; eauto].
  - intros d' fact' INFER'. obtain [OLD | ADDED] with INFER' by activate_covers; [ | right; apply L.in_or_app; now left].
    destruct (COVER _ _ OLD) as [PRESENT | MEMBER]; [left; now right | ].
    destruct (L.in_dec (fun x => fun y => B.decide (x = y)) fact' st.(known)) as [PRESENT | MISSING]; [left; now right | ].
    assert (FRESH : fresh index st d' = Some fact') by now rewrite fresh_spec.
    destruct (REST _ _ MEMBER FRESH) as [-> | KEPT]; [left; left; congruence | right; apply L.in_or_app; now right].
Qed.

Lemma saturated_invariant
  : invariant saturate /\ pick index saturate saturate.(agenda) = None.
Proof.
  pose proof saturate_eval as EVAL.
  remember (initial (NMap.elements index)) as st eqn: INIT in EVAL.
  assert (VALID : invariant st) by now subst st; apply initial_invariant. clear INIT.
  induction EVAL as [st result STOP | st st' result STEP EVAL IH].
  - unfold advance in STOP. destruct (pick index st st.(agenda)) as [[[d fact] pending] | ] eqn: PICK; [discriminate | ].
    now injection STOP as <-.
  - apply IH. eapply invariant_step; eauto.
Qed.

Corollary saturated_table
  : build_table index (rev saturate.(back)) 0%N NMap.empty = Some saturate.(conclusions).
Proof.
  apply consistent. exact (proj1 saturated_invariant).
Qed.

Lemma saturated_closed (d : node) (fact : Fact)
  (INFER : infer_node index saturate.(conclusions) d = Some fact)
  : exists j, NMap.lookup j saturate.(conclusions) = Some fact.
Proof.
  destruct saturated_invariant as [VALID DONE]. eapply represented; [exact VALID | ].
  destruct (scheduled _ VALID _ _ INFER) as [KNOWN | TODO]; [exact KNOWN | ].
  obtain DISABLED with DONE TODO by pick_none.
  destruct (L.in_dec (fun x => fun y => B.decide (x = y)) fact saturate.(known)) as [KNOWN | ABSENT]; [exact KNOWN | ].
  assert (FRESH : fresh index saturate d = Some fact) by now rewrite fresh_spec. congruence.
Qed.

Lemma original_index (rho : Pushdown.rule Q Sigma)
  (MEMBER : L.In rho rules)
  : exists i, NMap.lookup i index = Some rho.
Proof.
  obtain (n & LOOK) with MEMBER by L.In_nth_error. exists (N.of_nat n). now rewrite NMap.lookup_indexed.
Qed.

Theorem saturated_pop (q : Q) (X : Sigma) (q' : Q)
  (POP : Pushdown.pops rules q X q')
  : exists j, NMap.lookup j saturate.(conclusions) = Some ((q, X), q').
Proof.
  induction POP; obtain (i & INDEX) with RULE by original_index.
  - eapply saturated_closed with (d := Pop i). unfold infer_node. now rewrite INDEX.
  - destruct IHPOP as [j LOOK]. rewrite <- pop_target_spec in LOOK.
    eapply saturated_closed with (d := Replace i j). unfold infer_node. rewrite INDEX. simpl. now rewrite LOOK.
  - destruct IHPOP1 as [j LOOK]. destruct IHPOP2 as [j' LOOK']. rewrite <- pop_target_spec in LOOK, LOOK'.
    eapply saturated_closed with (d := Push i j j'). unfold infer_node. rewrite INDEX. simpl. rewrite LOOK. simpl. now rewrite LOOK'.
Qed.

Corollary saturated_spec (q : Q) (X : Sigma) (q' : Q)
  : (exists j, NMap.lookup j saturate.(conclusions) = Some ((q, X), q')) <-> Pushdown.pops rules q X q'.
Proof.
  split; [ | apply saturated_pop]. intros [j LOOK]. exact (sound _ (proj1 saturated_invariant) _ _ LOOK).
Qed.

Corollary saturated_bound (initial : Head) (head : Head)
  : length (rev saturate.(back)) <= length (PushdownCertificateDomain.controls rules initial head) * length (PushdownCertificateDomain.symbols rules initial head) * length (PushdownCertificateDomain.controls rules initial head).
Proof.
  destruct saturated_invariant as [VALID DONE]. rewrite L.length_rev, aligned by exact VALID.
  eapply PushdownCertificateDomain.facts_bound; [exact (unique _ VALID) | ].
  intros q X q' IN. obtain (j & LOOK) with VALID IN by represented. now rewrite <- saturated_spec; exists j.
Qed.

End GENERATION.


Section PATHS.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (Pushdown.rule Q Sigma).
#[local] Abbreviation Head := (Q * Sigma)%type.
#[local] Abbreviation Edge := ((Head * hop) * Head)%type.
#[local] Abbreviation Fact := (Head * Q)%type.
#[local] Abbreviation index := (NMap.indexed rules).

(** Keep rule positions, including distinct positions with equal rules. *)
Definition rule_hops (facts : list (N * Fact)) (entry : N * Pushdown.rule Q Sigma) : list Edge :=
  let '(i, rho) := entry in
  match rho with
  | Pushdown.Pop _ _ _ => []
  | Pushdown.Replace q X q' Y => [((q, X), ReplaceHead i, (q', Y))]
  | Pushdown.Push q X q' Y Y' =>
    let HACK go := ((q, X), PushFirst i, (q', Y)) :: map go (destinations facts (q', Y)) in
    HACK $ fun '(j, q'') => ((q, X), PushSecond i j, (q'', Y'))
  end.

Definition labeled_edges (table : NMap.t Fact) : list Edge :=
  L.flat_map (rule_hops (NMap.elements table)) (NMap.elements index).

Lemma rule_index_exists (rho : Pushdown.rule Q Sigma)
  (RULE : L.In rho rules)
  : exists i, L.In (i, rho) (NMap.elements index).
Proof.
  obtain (i & FOUND) with RULE by original_index. exists i. now rewrite NMap.elements_spec.
Qed.

Lemma labeled_edge_infer (table : NMap.t Fact) (head : Head) (e : hop) (head' : Head)
  (EDGE : L.In (head, e, head') (labeled_edges table))
  : infer_hop index table e = Some (head, head') /\ L.In head (map Pushdown.rule_source rules).
Proof.
  unfold labeled_edges in EDGE. rewrite L.in_flat_map in EDGE. destruct EDGE as ([i rho] & IN & EDGE).
  rewrite NMap.elements_spec in IN. obtain AT with IN by indexed_rule. obtain RULE with AT by L.nth_error_In.
  destruct rho as [q X q' | q X q' Y | q X q' Y Y']; simpl in EDGE; [contradiction | | ].
  - destruct EDGE as [EQ | []]. injection EQ as <- <- <-. split.
    + unfold infer_hop. now rewrite IN.
    + exact (in_map Pushdown.rule_source _ _ RULE).
  - destruct EDGE as [EQ | EDGE].
    + injection EQ as <- <- <-. split; [unfold infer_hop; now rewrite IN | exact (in_map Pushdown.rule_source _ _ RULE)].
    + rewrite in_map_iff in EDGE. destruct EDGE as ([j q''] & EQ & FOUND). injection EQ as <- <- <-.
      rewrite destinations_spec, NMap.elements_spec in FOUND. rewrite <- pop_target_spec in FOUND.
      split; [ | exact (in_map Pushdown.rule_source _ _ RULE)]. unfold infer_hop. rewrite IN. simpl. now rewrite FOUND.
Qed.

Lemma labeled_edges_complete (table : NMap.t Fact) (head : Head) (head' : Head)
  (POPS : forall q, forall X, forall q', Pushdown.pops rules q X q' -> exists j, NMap.lookup j table = Some ((q, X), q'))
  (STEP : Pushdown.head_step rules head head')
  : LabeledSearch.edge (labeled_edges table) head head'.
Proof.
  destruct STEP as [q X q' Y RULE | q X q' Y Y' RULE | q X q' Y Y' q'' RULE POP].
  - obtain (i & IN) with RULE by rule_index_exists. exists (ReplaceHead i). unfold labeled_edges. rewrite L.in_flat_map.
    exists (i, Pushdown.Replace q X q' Y). split; [exact IN | now left].
  - obtain (i & IN) with RULE by rule_index_exists. exists (PushFirst i). unfold labeled_edges. rewrite L.in_flat_map.
    exists (i, Pushdown.Push q X q' Y Y'). split; [exact IN | now left].
  - obtain (i & IN) with RULE by rule_index_exists. obtain (j & FOUND) with POP by POPS.
    exists (PushSecond i j). unfold labeled_edges. rewrite L.in_flat_map. exists (i, Pushdown.Push q X q' Y Y').
    split; [exact IN | ]. right. rewrite in_map_iff. exists (j, q''). split; [reflexivity | ]. now rewrite destinations_spec, NMap.elements_spec.
Qed.

Lemma check_walk (table : NMap.t Fact) (initial : Head) (path : list hop) (head : Head)
  (PATH : LabeledSearch.walk (labeled_edges table) initial path head)
  : walk index table path initial = Some head.
Proof.
  induction PATH as [v | v e v' labels v'' EDGE REST IH]; [reflexivity | ].
  obtain [INFER _] with EDGE by labeled_edge_infer. simpl. rewrite INFER. simpl.
  assert (SAME : Prelude.eqb v v = true) by now rewrite eqb_eq. now rewrite SAME.
Qed.

Definition assemble (nodes : list node) (table : NMap.t Fact) (initial : Head) (head : Head) : option t := do
  '(stem, loop) <- LabeledSearch.paths (labeled_edges table) initial head;
  ret (mk nodes stem loop).

Lemma assemble_complete (nodes : list node) (table : NMap.t Fact) (initial : Head) (head : Head)
  (POPS : forall q, forall X, forall q', Pushdown.pops rules q X q' -> exists j, NMap.lookup j table = Some ((q, X), q'))
  (REACHED : rtc (Pushdown.head_step rules) initial head)
  (CYCLE : positive_steps (Pushdown.head_step rules) head head)
  : exists cert, assemble nodes table initial head = Some cert.
Proof.
  assert (STEP : forall h, forall h', Pushdown.head_step rules h h' -> LabeledSearch.edge (labeled_edges table) h h') by now intros; eapply labeled_edges_complete; eassumption.
  assert (REACH' : rtc (LabeledSearch.edge (labeled_edges table)) initial head) by exact (rtc_map _ id _ _ STEP REACHED).
  assert (CYCLE' : positive_steps (LabeledSearch.edge (labeled_edges table)) head head) by exact (positive_steps_map _ id _ _ STEP CYCLE).
  obtain (u & v & FOUND & _) with REACH' CYCLE' by LabeledSearch.paths_complete.
  exists (mk nodes u v). unfold assemble. now rewrite FOUND.
Qed.

Definition records (cert : t) : nat :=
  length cert.(pops) + length cert.(stem) + length cert.(loop).

Definition record_bound (initial : Head) (head : Head) : nat :=
  let c := length (PushdownCertificateDomain.controls rules initial head) in
  let g := length (PushdownCertificateDomain.symbols rules initial head) in
  c * g * c + 2 * (c * g) - 1.

Lemma assemble_sound (nodes : list node) (table : NMap.t Fact) (initial : Head) (head : Head) (cert : t)
  (TABLE : build_table index nodes 0%N NMap.empty = Some table)
  (FOUND : assemble nodes table initial head = Some cert)
  : check rules initial head cert = true /\ records cert <= length nodes + 2 * length (PushdownCertificateDomain.heads rules initial head) - 1.
Proof.
  unfold assemble in FOUND. destruct (LabeledSearch.paths (labeled_edges table) initial head) as [[u v] | ] eqn: PATHS; [ | discriminate].
  injection FOUND as <-. set (domain := PushdownCertificateDomain.heads rules initial head).
  assert (ROOT : L.In head domain) by apply PushdownCertificateDomain.head_target.
  assert (SOURCES : forall h, forall e, forall h', L.In (h, e, h') (labeled_edges table) -> L.In h domain).
  { intros h e h' EDGE. obtain [_ IN] with EDGE by labeled_edge_infer. rewrite in_map_iff in IN.
    destruct IN as (rho & <- & RULE). now apply PushdownCertificateDomain.rule_source_inside.
  }
  obtain (WALK & WALK' & NONEMPTY & LEN & LEN') with ROOT SOURCES PATHS by LabeledSearch.paths_bound. split.
  - eapply check_intro with (table := table); [exact TABLE | now apply check_walk | now apply check_walk | exact NONEMPTY].
  - unfold records. simpl. fold domain. lia.
Qed.

End PATHS.

Section ISSUE.

Context {Q : Type} {Sigma : Type} {Q_hasEqDec : hasEqDec Q} {Sigma_hasEqDec : hasEqDec Sigma}.
Variable rules : list (Pushdown.rule Q Sigma).
#[local] Abbreviation Head := (Q * Sigma)%type.

(** Saturate once, then share the numbered pop facts between both paths. *)
Definition issue (initial : Head) (head : Head) : option t :=
  let st := saturate rules in
  assemble rules (L.rev_append st.(back) []) st.(conclusions) initial head.

Lemma issue_sound (initial : Head) (head : Head) (cert : t)
  (ISSUED : issue initial head = Some cert)
  : check rules initial head cert = true /\ records cert <= record_bound rules initial head.
Proof.
  unfold issue in ISSUED. rewrite L.rev_append_rev, L.app_nil_r in ISSUED.
  pose proof (saturated_table rules) as TABLE. obtain [CHECK LEN] with TABLE ISSUED by assemble_sound.
  split; [exact CHECK | ]. pose proof (saturated_bound rules initial head) as POPS.
  unfold record_bound. rewrite PushdownCertificateDomain.heads_length in LEN. lia.
Qed.

Lemma issue_complete (initial : Head) (head : Head)
  (REACHED : rtc (Pushdown.head_step rules) initial head)
  (CYCLE : positive_steps (Pushdown.head_step rules) head head)
  : exists cert, issue initial head = Some cert.
Proof.
  unfold issue. eapply assemble_complete; [apply saturated_pop | exact REACHED | exact CYCLE].
Qed.

Definition generate (initial : Head) (head : Head) (REACHED : rtc (Pushdown.head_step rules) initial head) (CYCLE : positive_steps (Pushdown.head_step rules) head head) : {cert : t | check rules initial head cert = true}.
Proof.
  destruct (issue initial head) as [cert | ] eqn: ISSUED.
  - exists cert. exact (proj1 (issue_sound initial head cert ISSUED)).
  - exfalso. obtain (cert & SOME) with REACHED CYCLE by issue_complete. congruence.
Defined.

Corollary generate_bound (initial : Head) (head : Head)
  (REACHED : rtc (Pushdown.head_step rules) initial head)
  (CYCLE : positive_steps (Pushdown.head_step rules) head head)
  : records (proj1_sig (generate initial head REACHED CYCLE)) <= record_bound rules initial head.
Proof.
  unfold generate. generalize (issue_sound initial head), (issue_complete initial head REACHED CYCLE).
  destruct (issue initial head) as [cert | ]; intros SOUND [cert' SOME]; [ | discriminate]. exact (proj2 (SOUND cert eq_refl)).
Qed.

Theorem bounded_check_heads_iff (initial : Head) (head : Head)
  : (exists cert, check rules initial head cert = true /\ records cert <= record_bound rules initial head) <-> (rtc (Pushdown.head_step rules) initial head /\ positive_steps (Pushdown.head_step rules) head head).
Proof.
  split.
  - intros (cert & CHECK & _). obtain OLD with CHECK by check_expand. exact (PushdownCertificate.check_heads rules initial head _ OLD).
  - intros [REACHED CYCLE]. obtain (cert & ISSUED) with REACHED CYCLE by issue_complete.
    exists cert. now apply issue_sound.
Qed.

Corollary bounded_check_iff (initial : Head) (head : Head)
  : (exists cert, check rules initial head cert = true /\ records cert <= record_bound rules initial head) <-> (exists cert, PushdownCertificate.check rules initial head cert = true).
Proof.
  now rewrite bounded_check_heads_iff, PushdownCertificate.check_heads_iff.
Qed.

Theorem issue_iff (initial : Head) (head : Head)
  : (exists cert, issue initial head = Some cert) <-> (exists old, PushdownCertificate.check rules initial head old = true).
Proof.
  rewrite <- bounded_check_iff. split.
  - intros (cert & ISSUED). exists cert. now apply issue_sound.
  - rewrite bounded_check_heads_iff. intros [REACHED CYCLE]. now apply issue_complete.
Qed.

End ISSUE.

End PushdownCertificateGen.

Module DemandPop.

Import Pushdown.

Section INSTRUCTIONS.

Context {Q : Type} {Sigma : Type}.

#[local] Abbreviation Head := (Q * Sigma)%type.

Variant instruction : Type :=
  | Return (q : Q)
  | Tail (head : Head)
  | Call (head : Head) (Y : Sigma).

Definition instruction_of_rule (rho : rule Q Sigma) : instruction :=
  match rho with
  | Pop _ _ q => Return q
  | Replace _ _ q X => Tail (q, X)
  | Push _ _ q X Y => Call (q, X) Y
  end.

Variant task : Type :=
  | Need (head : Head)
  | Fact (head : Head) (q : Q).

End INSTRUCTIONS.

#[global] Arguments instruction : clear implicits.
#[global] Arguments task : clear implicits.

End DemandPop.

Module DemandFacts.
Import DemandPop.

Section FACTS.
Context {Q : Type} {Sigma : Type}.
#[local] Abbreviation Head := (Q * Sigma)%type.
Variable oracle : Head -> list (instruction Q Sigma).
Variable inside : Head -> bool.
Variable target : Q -> bool.

Inductive answers : Head -> Q -> Prop :=
  | answers_return (head : Head) (q : Q)
    (RULE : L.In (Return q) (oracle head))
    : answers head q
  | answers_tail (head : Head) (head' : Head) (q : Q)
    (RULE : L.In (Tail head') (oracle head))
    (ANSWER : answers head' q)
    : answers head q
  | answers_call (head : Head) (head' : Head) (Y : Sigma) (q : Q) (q' : Q)
    (RULE : L.In (Call head' Y) (oracle head))
    (FIRST : answers head' q)
    (REST : answers (q, Y) q')
    : answers head q'.

Variant bounded_instruction : instruction Q Sigma -> Prop :=
  | bounded_return (q : Q)
    (TARGET : target q = true)
    : bounded_instruction (Return q)
  | bounded_tail (head : Head)
    (INSIDE : inside head = true)
    : bounded_instruction (Tail head)
  | bounded_call (head : Head) (Y : Sigma)
    (INSIDE : inside head = true)
    (RESIDUAL : forall q, target q = true -> inside (q, Y) = true)
    : bounded_instruction (Call head Y).

Hypothesis BOUNDED : forall head, inside head = true -> forall rho, L.In rho (oracle head) -> bounded_instruction rho.

Lemma answers_target (head : Head) (q : Q)
  (ANSWER : answers head q)
  (INSIDE : inside head = true)
  : target q = true.
Proof.
  revert INSIDE. induction ANSWER; intros INSIDE.
  - obtain BOUND with INSIDE RULE by BOUNDED. now inv BOUND.
  - obtain BOUND with INSIDE RULE by BOUNDED. inv BOUND. now eapply IHANSWER.
  - obtain BOUND with INSIDE RULE by BOUNDED. inv BOUND.
    eapply IHANSWER2. eapply RESIDUAL. now eapply IHANSWER1.
Qed.

End FACTS.
End DemandFacts.

Module DemandCorrespondence.

Import Pushdown.
Import DemandPop.
Section CORRESPONDENCE.
Context {Q : Type} {Sigma : Type}.
Definition rule_of_instruction (head : Q * Sigma) (rho : instruction Q Sigma) : rule Q Sigma :=
  match rho with
  | Return q => Pop (fst head) (snd head) q
  | Tail (q, X) => Replace (fst head) (snd head) q X
  | Call (q, X) Y => Push (fst head) (snd head) q X Y
  end.
Corollary rule_of_instruction_spec (rho : rule Q Sigma)
  : rule_of_instruction (rule_source rho) (instruction_of_rule rho) = rho.
Proof.
  destruct rho; reflexivity.
Qed.
Variable rules : list (rule Q Sigma).
Variable oracle : Q * Sigma -> list (instruction Q Sigma).
Hypothesis ORACLE : forall head, forall rho, L.In rho (oracle head) <-> L.In (rule_of_instruction head rho) rules.
Lemma answers_sound (head : Q * Sigma) (q : Q)
  (ANSWER : DemandFacts.answers oracle head q)
  : pops rules (fst head) (snd head) q.
Proof.
  induction ANSWER.
  - rewrite ORACLE in RULE. destruct head. now eapply pops_pop.
  - rewrite ORACLE in RULE. destruct head, head'. eapply pops_replace; [exact RULE | exact IHANSWER].
  - rewrite ORACLE in RULE. destruct head, head'. eapply pops_push; [exact RULE | exact IHANSWER1 | exact IHANSWER2].
Qed.
Lemma answers_complete (q : Q) (X : Sigma) (q' : Q)
  (POP : pops rules q X q')
  : DemandFacts.answers oracle (q, X) q'.
Proof.
  induction POP.
  - eapply DemandFacts.answers_return. now rewrite ORACLE.
  - eapply DemandFacts.answers_tail with (head' := (q', Y)); [ | exact IHPOP]. now rewrite ORACLE.
  - eapply DemandFacts.answers_call with (head' := (q', Y)) (Y := Y') (q := q''); [ | exact IHPOP1 | exact IHPOP2]. now rewrite ORACLE.
Qed.
Corollary answers_iff (head : Q * Sigma) (q : Q)
  : DemandFacts.answers oracle head q <-> pops rules (fst head) (snd head) q.
Proof.
  destruct head. split; [eapply answers_sound | eapply answers_complete].
Qed.
Variable query : Q * Sigma -> list (rule Q Sigma).
Hypothesis QUERY : forall head, forall rho, L.In rho (query head) <-> (L.In rho rules /\ rule_source rho = head).
Lemma query_instructions (head : Q * Sigma) (rho : instruction Q Sigma)
  : L.In rho (map instruction_of_rule (query head)) <-> L.In (rule_of_instruction head rho) rules.
Proof.
  rewrite L.in_map_iff. split.
  - intros (rho' & <- & MEMBER). rewrite QUERY in MEMBER. destruct MEMBER as [MEMBER <-].
    now rewrite rule_of_instruction_spec.
  - intros MEMBER. exists (rule_of_instruction head rho). split.
    + destruct head as [q' X']; destruct rho as [q | [q X] | [q X] Y]; reflexivity.
    + rewrite QUERY. split; [exact MEMBER | ]. destruct head as [q' X']; destruct rho as [q | [q X] | [q X] Y]; reflexivity.
Qed.
End CORRESPONDENCE.
End DemandCorrespondence.

Module PushdownNumbering.

Section MAPPING.

Context {Q : Type} {Q' : Type} {Sigma : Type} {Sigma' : Type}.
Variable f : Q -> Q'.
Variable g : Sigma -> Sigma'.

Definition map_rule (rho : Pushdown.rule Q Sigma) : Pushdown.rule Q' Sigma' :=
  match rho with
  | Pushdown.Pop q X q' => Pushdown.Pop (f q) (g X) (f q')
  | Pushdown.Replace q X q' Y => Pushdown.Replace (f q) (g X) (f q') (g Y)
  | Pushdown.Push q X q' Y Y' => Pushdown.Push (f q) (g X) (f q') (g Y) (g Y')
  end.

Variable rules : list (Pushdown.rule Q Sigma).

Lemma map_step (state : Q * list Sigma) (state' : Q * list Sigma)
  (STEP : Pushdown.step rules state state')
  : Pushdown.step (map map_rule rules) (f (fst state), map g (snd state)) (f (fst state'), map g (snd state')).
Proof.
  destruct STEP; simpl.
  - eapply Pushdown.step_pop. change (L.In (map_rule (Pushdown.Pop q X q')) (map map_rule rules)).
    now eapply L.in_map.
  - eapply Pushdown.step_replace. change (L.In (map_rule (Pushdown.Replace q X q' Y)) (map map_rule rules)).
    now eapply L.in_map.
  - eapply Pushdown.step_push. change (L.In (map_rule (Pushdown.Push q X q' Y Y')) (map map_rule rules)).
    now eapply L.in_map.
Defined.

Lemma map_pops (q : Q) (X : Sigma) (q' : Q)
  (POP : Pushdown.pops rules q X q')
  : Pushdown.pops (map map_rule rules) (f q) (g X) (f q').
Proof.
  induction POP.
  - eapply Pushdown.pops_pop. change (L.In (map_rule (Pushdown.Pop q X q')) (map map_rule rules)).
    now eapply L.in_map.
  - eapply Pushdown.pops_replace; [ | exact IHPOP].
    change (L.In (map_rule (Pushdown.Replace q X q' Y)) (map map_rule rules)).
    now eapply L.in_map.
  - eapply Pushdown.pops_push; [ | exact IHPOP1 | exact IHPOP2].
    change (L.In (map_rule (Pushdown.Push q X q' Y Y')) (map map_rule rules)).
    now eapply L.in_map.
Defined.

Lemma map_head_step (head : Q * Sigma) (head' : Q * Sigma)
  (STEP : Pushdown.head_step rules head head')
  : Pushdown.head_step (map map_rule rules) (f (fst head), g (snd head)) (f (fst head'), g (snd head')).
Proof.
  destruct STEP; simpl.
  - eapply Pushdown.head_replace. change (L.In (map_rule (Pushdown.Replace q X q' Y)) (map map_rule rules)).
    now eapply L.in_map.
  - eapply Pushdown.head_push_first with (Y' := g Y'). change (L.In (map_rule (Pushdown.Push q X q' Y Y')) (map map_rule rules)).
    now eapply L.in_map.
  - eapply Pushdown.head_push_second with (q' := f q') (Y := g Y).
    + change (L.In (map_rule (Pushdown.Push q X q' Y Y')) (map map_rule rules)).
      now eapply L.in_map.
    + now eapply map_pops.
Defined.

End MAPPING.

Section ROUNDTRIP.

Context {Q : Type} {Q' : Type} {Sigma : Type} {Sigma' : Type}.
Variable f : Q -> Q'.
Variable f' : Q' -> Q.
Variable g : Sigma -> Sigma'.
Variable g' : Sigma' -> Sigma.

Definition rule_states (rho : Pushdown.rule Q Sigma) : list Q :=
  match rho with
  | Pushdown.Pop q _ q' => [q; q']
  | Pushdown.Replace q _ q' _ => [q; q']
  | Pushdown.Push q _ q' _ _ => [q; q']
  end.

Definition rule_symbols (rho : Pushdown.rule Q Sigma) : list Sigma :=
  match rho with
  | Pushdown.Pop _ X _ => [X]
  | Pushdown.Replace _ X _ Y => [X; Y]
  | Pushdown.Push _ X _ Y Y' => [X; Y; Y']
  end.

Lemma map_rule_roundtrip (rho : Pushdown.rule Q Sigma)
  (STATES : forall q, L.In q (rule_states rho) -> f' (f q) = q)
  (SYMBOLS : forall X, L.In X (rule_symbols rho) -> g' (g X) = X)
  : map_rule f' g' (map_rule f g rho) = rho.
Proof.
  destruct rho; simpl in *.
  - rewrite STATES, STATES, SYMBOLS by now auto. reflexivity.
  - rewrite STATES, STATES, SYMBOLS, SYMBOLS by now auto. reflexivity.
  - rewrite STATES, STATES, SYMBOLS, SYMBOLS, SYMBOLS by now auto. reflexivity.
Qed.

Variable rules : list (Pushdown.rule Q Sigma).
Hypothesis ROUNDTRIP : forall rho, L.In rho rules -> map_rule f' g' (map_rule f g rho) = rho.

Lemma map_rules_roundtrip
  : map (map_rule f' g') (map (map_rule f g) rules) = rules.
Proof.
  rewrite L.map_map. transitivity (map id rules).
  - eapply L.map_ext_in. exact ROUNDTRIP.
  - eapply L.map_id.
Qed.

Corollary map_pops_decode (q : Q') (X : Sigma') (q' : Q')
  (POP : Pushdown.pops (map (map_rule f g) rules) q X q')
  : Pushdown.pops rules (f' q) (g' X) (f' q').
Proof.
  rewrite <- map_rules_roundtrip. now eapply map_pops.
Defined.

Corollary map_step_decode (state : Q' * list Sigma') (state' : Q' * list Sigma')
  (STEP : Pushdown.step (map (map_rule f g) rules) state state')
  : Pushdown.step rules (f' (fst state), map g' (snd state)) (f' (fst state'), map g' (snd state')).
Proof.
  rewrite <- map_rules_roundtrip. now eapply map_step.
Defined.

Corollary map_head_step_decode (head : Q' * Sigma') (head' : Q' * Sigma')
  (STEP : Pushdown.head_step (map (map_rule f g) rules) head head')
  : Pushdown.head_step rules (f' (fst head), g' (snd head)) (f' (fst head'), g' (snd head')).
Proof.
  rewrite <- map_rules_roundtrip. now eapply map_head_step.
Defined.

Lemma map_pops_iff (q : Q) (X : Sigma) (q' : Q)
  (STATE : f' (f q) = q)
  (STATE' : f' (f q') = q')
  (SYMBOL : g' (g X) = X)
  : Pushdown.pops (map (map_rule f g) rules) (f q) (g X) (f q') <-> Pushdown.pops rules q X q'.
Proof.
  split.
  - intros POP. rewrite <- STATE, <- STATE', <- SYMBOL.
    now eapply map_pops_decode.
  - intros POP. now eapply map_pops.
Qed.

End ROUNDTRIP.

Section INCLUSION.
Context {Q : Type} {Sigma : Type}.
Variable rules : list (Pushdown.rule Q Sigma).
Variable rules' : list (Pushdown.rule Q Sigma).
Hypothesis INCLUDE : incl rules rules'.
Lemma pops_incl (q : Q) (X : Sigma) (q' : Q)
  (POP : Pushdown.pops rules q X q')
  : Pushdown.pops rules' q X q'.
Proof.
  induction POP.
  - eapply Pushdown.pops_pop. now eapply INCLUDE.
  - eapply Pushdown.pops_replace; [ | exact IHPOP]. now eapply INCLUDE.
  - eapply Pushdown.pops_push; [ | exact IHPOP1 | exact IHPOP2]. now eapply INCLUDE.
Defined.
Lemma head_step_incl (head : Q * Sigma) (head' : Q * Sigma)
  (STEP : Pushdown.head_step rules head head')
  : Pushdown.head_step rules' head head'.
Proof.
  destruct STEP.
  - eapply Pushdown.head_replace. now eapply INCLUDE.
  - eapply Pushdown.head_push_first with (Y' := Y'). eapply INCLUDE. exact RULE.
  - eapply Pushdown.head_push_second with (q' := q') (Y := Y).
    + eapply INCLUDE. exact RULE.
    + now eapply pops_incl.
Defined.
Lemma step_incl (state : Q * list Sigma) (state' : Q * list Sigma)
  (STEP : Pushdown.step rules state state')
  : Pushdown.step rules' state state'.
Proof.
  destruct STEP.
  - eapply Pushdown.step_pop. now eapply INCLUDE.
  - eapply Pushdown.step_replace. now eapply INCLUDE.
  - eapply Pushdown.step_push. now eapply INCLUDE.
Defined.
End INCLUSION.
End PushdownNumbering.

Module DemandPushdown.

Import Pushdown.

Section ROOTS.

Context {Q : Type} {Sigma : Type}.
Context {Q_isPoset : isPoset Q} {Sigma_isPoset : isPoset Sigma} {HsOrd_Q : HsOrd Q} {HsOrd_Sigma : HsOrd Sigma}.
Variable head_rules : list (rule Q Sigma).

Definition roots : list (Q * Sigma) :=
  let HACK go := FSet.data (FS.fromList (L.mapMaybe go head_rules)) in
  HACK $ fun rho : rule Q Sigma =>
  match rho with
  | Push _ _ q X _ => Some (q, X)
  | _ => None
  end.

Variable rules : list (rule Q Sigma).
Hypothesis HEAD_RULES : forall rho, L.In rho head_rules <-> (L.In rho rules /\ match rho with Pop _ _ _ => False | _ => True end).

Lemma root_push (q : Q) (X : Sigma) (q' : Q) (Y : Sigma) (Y' : Sigma)
  (RULE : L.In (Push q X q' Y Y') rules)
  : L.In (q', Y) roots.
Proof.
  unfold roots, B.dollar. rewrite FS.in_fromList_eq_iff, L.in_mapMaybe_iff. exists (Push q X q' Y Y'). split; [ | reflexivity].
  rewrite HEAD_RULES. now split.
Qed.

End ROOTS.

End DemandPushdown.

Module BinaryDemand.
Import DemandPop.
Import BinaryTrie.
#[local] Abbreviation Head := (N * N)%type.
#[local] Abbreviation instruction := (DemandPop.instruction N N).
#[local] Abbreviation task := (DemandPop.task N N).
#[local] Abbreviation known_table := (HMap.t NSet.t).
#[local] Abbreviation waiting_table := (HMap.t HSet.t).
#[local] Abbreviation calling_table := (HMap.t (list (Head * N))).

Definition known_row (table : known_table) (head : Head) : NSet.t :=
  maybe NSet.empty id (HMap.lookup head table).

Definition waiting_row (table : waiting_table) (head : Head) : HSet.t :=
  maybe HSet.empty id (HMap.lookup head table).

Definition add_known (head : Head) (q : N) (table : known_table) : known_table :=
  HMap.insert head (NSet.add q (known_row table head)) table.

Definition add_waiting (head : Head) (parent : Head) (table : waiting_table) : waiting_table :=
  HMap.insert head (HSet.add parent (waiting_row table head)) table.

Definition destinations (known : known_table) (head : Head) : list N :=
  NSet.elements (known_row known head).

Definition parents (waiting : waiting_table) (head : Head) : list Head :=
  HSet.elements (waiting_row waiting head).

Definition callers (calling : calling_table) (head : Head) : list (Head * N) :=
  maybe [] id (HMap.lookup head calling).

#[projections(primitive)]
Record State : Type :=
  mk_state
  { requested : HSet.t
  ; known : known_table
  ; waiting : waiting_table
  ; calling : calling_table
  ; pending : list task
  } as state.

Definition add_wait (parent : Head) (head : Head) (state : State) : State :=
  let row := waiting_row state.(waiting) head in
  if HSet.mem parent row then
    state
  else
    mk_state state.(requested) state.(known) (HMap.insert head (HSet.add parent row) state.(waiting)) state.(calling) (Need head :: L.rev_append (map (Fact parent) (destinations state.(known) head)) state.(pending)).

Fixpoint replay_call (parent : Head) (Y : N) (qs : list N) (state : State) : State :=
  match qs with
  | [] => state
  | q :: qs' => replay_call parent Y qs' (add_wait parent (q, Y) state)
  end.

Definition add_call (parent : Head) (head : Head) (Y : N) (state : State) : State :=
  let state' := mk_state state.(requested) state.(known) state.(waiting) (HMap.insert head ((parent, Y) :: callers state.(calling) head) state.(calling)) (Need head :: state.(pending)) in
  replay_call parent Y (destinations state.(known) head) state'.

Definition install (parent : Head) (rho : instruction) (state : State) : State :=
  match rho with
  | Return q => mk_state state.(requested) state.(known) state.(waiting) state.(calling) (Fact parent q :: state.(pending))
  | Tail head => add_wait parent head state
  | Call head Y => add_call parent head Y state
  end.

Fixpoint install_all (parent : Head) (rhos : list instruction) (state : State) : State :=
  match rhos with
  | [] => state
  | rho :: rhos' => install_all parent rhos' (install parent rho state)
  end.

Fixpoint activate (q : N) (entries : list (Head * N)) (state : State) : State :=
  match entries with
  | [] => state
  | (parent, Y) :: entries' => activate q entries' (add_wait parent (q, Y) state)
  end.

Section SOLVER.
Variable oracle : Head -> list instruction.
Variable inside : Head -> bool.
Variable target : N -> bool.

Definition advance_need (head : Head) (state : State) (pending' : list task) : State :=
  install_all head (oracle head) (mk_state (HSet.add head state.(requested)) state.(known) state.(waiting) state.(calling) pending').

Definition advance_fact (head : Head) (q : N) (state : State) (pending' : list task) : State :=
  let state' := mk_state state.(requested) (add_known head q state.(known)) state.(waiting) state.(calling) (L.rev_append (map (fun parent => Fact parent q) (parents state.(waiting) head)) pending') in
  activate q (callers state.(calling) head) state'.

Definition step (state : State) : State + known_table :=
  match state.(pending) with
  | [] => inr state.(known)
  | Need head :: pending' =>
    if HSet.mem head state.(requested) then
      inl (mk_state state.(requested) state.(known) state.(waiting) state.(calling) pending')
    else if inside head then
      inl (advance_need head state pending')
    else
      inl (mk_state state.(requested) state.(known) state.(waiting) state.(calling) pending')
  | Fact head q :: pending' =>
    if NSet.mem q (known_row state.(known) head) then
      inl (mk_state state.(requested) state.(known) state.(waiting) state.(calling) pending')
    else if inside head && target q then
      inl (advance_fact head q state pending')
    else
      inl (mk_state state.(requested) state.(known) state.(waiting) state.(calling) pending')
  end.

Definition initial (roots : list Head) : State :=
  mk_state HSet.empty HMap.empty HMap.empty HMap.empty (map Need roots).

Definition solve (roots : list Head) (NORMAL : unit -> SN.hasSN (SN.step_relation step)) : known_table :=
  SN.run step (initial roots) (SN.sn_intro_generator 30 (fun state => NORMAL tt state) (initial roots)).

Corollary solve_normal (roots : list Head) (NORMAL : unit -> SN.hasSN (SN.step_relation step))
  : solve roots NORMAL = SN.run step (initial roots) (NORMAL tt (initial roots)).
Proof.
  unfold solve. eapply SN.run_pirrel.
Qed.

End SOLVER.

Definition keys (state : State) : HSet.t * known_table :=
  (state.(requested), state.(known)).

Corollary add_wait_keys (parent : Head) (head : Head) (state : State)
  : keys (add_wait parent head state) = keys state.
Proof.
  unfold add_wait. destruct (HSet.mem parent (waiting_row state.(waiting) head)); reflexivity.
Qed.

Lemma replay_call_keys (parent : Head) (Y : N) (qs : list N) (state : State)
  : keys (replay_call parent Y qs state) = keys state.
Proof.
  revert state. induction qs as [ | q qs IH]; intros state; simpl; [reflexivity | ].
  rewrite IH. eapply add_wait_keys.
Qed.

Corollary add_call_keys (parent : Head) (head : Head) (Y : N) (state : State)
  : keys (add_call parent head Y state) = keys state.
Proof.
  unfold add_call. rewrite replay_call_keys. reflexivity.
Qed.

Corollary install_keys (parent : Head) (rho : instruction) (state : State)
  : keys (install parent rho state) = keys state.
Proof.
  destruct rho; simpl; [reflexivity | eapply add_wait_keys | eapply add_call_keys].
Qed.

Lemma install_all_keys (parent : Head) (rhos : list instruction) (state : State)
  : keys (install_all parent rhos state) = keys state.
Proof.
  revert state. induction rhos as [ | rho rhos IH]; intros state; simpl; [reflexivity | ].
  rewrite IH. eapply install_keys.
Qed.

Lemma activate_keys (q : N) (entries : list (Head * N)) (state : State)
  : keys (activate q entries state) = keys state.
Proof.
  revert state. induction entries as [ | [parent Y] entries IH]; intros state; simpl; [reflexivity | ].
  rewrite IH. eapply add_wait_keys.
Qed.

Corollary advance_need_keys (oracle : Head -> list instruction) (head : Head) (state : State) (pending' : list task)
  : keys (advance_need oracle head state pending') = (HSet.add head state.(requested), state.(known)).
Proof.
  unfold advance_need. rewrite install_all_keys. reflexivity.
Qed.

Corollary advance_fact_keys (head : Head) (q : N) (state : State) (pending' : list task)
  : keys (advance_fact head q state pending') = (state.(requested), add_known head q state.(known)).
Proof.
  unfold advance_fact. rewrite activate_keys. reflexivity.
Qed.

Definition present (state : State) (q : N) (X : N) (q' : option N) : Prop :=
  match q' with
  | None => HSet.mem (q, X) (fst (keys state)) = true
  | Some q' => NSet.mem q' (known_row (snd (keys state)) (q, X)) = true
  end.

Definition progress (state : State) : (N -> N -> option N -> Prop) * list task :=
  (present state, state.(pending)).

Lemma known_add (head : Head) (q : N) (table : known_table) (head' : Head) (q' : N)
  : NSet.mem q' (known_row (add_known head q table) head') = true <-> ((head' = head /\ q' = q) \/ NSet.mem q' (known_row table head') = true).
Proof.
  unfold add_known, known_row. destruct (pair_hasEqdec N.eq_dec N.eq_dec head' head) as [-> | NE].
  - rewrite HMap.lookup_insert_eq.
    change (NSet.mem q' (NSet.add q (known_row table head)) = true <-> ((head = head /\ q' = q) \/ NSet.mem q' (known_row table head) = true)).
    rewrite NSet.mem_add. tauto.
  - rewrite HMap.lookup_insert_ne by exact NE. tauto.
Qed.

Section NORMALISATION.
Variable oracle : Head -> list instruction.
Variable inside : Head -> bool.
Variable target : N -> bool.
Variable controls : list N.
Variable symbols : list N.
Variable targets : list N.
Hypothesis INSIDE : forall q, forall X, inside (q, X) = true -> L.In q controls /\ L.In X symbols.
Hypothesis TARGET : forall q, target q = true -> L.In q targets.

Definition values : list (option N) :=
  None :: map Some targets.

Lemma need_progress (head : Head) (state : State) (pending' : list task)
  (FRESH : HSet.mem head state.(requested) = false)
  (MEMBER : inside head = true)
  : FiniteCubeSN.growth controls symbols values (present state) (present (advance_need oracle head state pending')).
Proof.
  destruct head as [q X]. eapply FiniteCubeSN.growth_intro with (x := q) (y := X) (z := None).
  - obtain [CONTROL SYMBOL] with MEMBER by INSIDE. exact CONTROL.
  - obtain [CONTROL SYMBOL] with MEMBER by INSIDE. exact SYMBOL.
  - now left.
  - unfold present, keys. cbn [fst]. congruence.
  - unfold present. rewrite advance_need_keys. cbn [fst snd]. rewrite HSet.mem_add. now left.
  - intros q' X' [q'' | ] PRESENT; unfold present in *; rewrite advance_need_keys; cbn [fst snd].
    + exact PRESENT.
    + rewrite HSet.mem_add. now right.
Defined.

Lemma fact_progress (head : Head) (q : N) (state : State) (pending' : list task)
  (FRESH : NSet.mem q (known_row state.(known) head) = false)
  (MEMBER : inside head && target q = true)
  : FiniteCubeSN.growth controls symbols values (present state) (present (advance_fact head q state pending')).
Proof.
  destruct head as [q' X]. eapply FiniteCubeSN.growth_intro with (x := q') (y := X) (z := Some q).
  - assert (MEMBER' : inside (q', X) = true).
    { rewrite andb_true_iff in MEMBER. exact (proj1 MEMBER). }
    obtain [CONTROL SYMBOL] with MEMBER' by INSIDE. exact CONTROL.
  - assert (MEMBER' : inside (q', X) = true).
    { rewrite andb_true_iff in MEMBER. exact (proj1 MEMBER). }
    obtain [CONTROL SYMBOL] with MEMBER' by INSIDE. exact SYMBOL.
  - right. rewrite L.in_map_iff. exists q. split; [reflexivity | ].
    eapply TARGET. rewrite andb_true_iff in MEMBER. exact (proj2 MEMBER).
  - unfold present, keys. cbn [snd]. congruence.
  - unfold present. rewrite advance_fact_keys. cbn [fst snd]. rewrite known_add. now left.
  - intros q'' X' [q''' | ] PRESENT; unfold present in *; rewrite advance_fact_keys; cbn [fst snd].
    + rewrite known_add. now right.
    + exact PRESENT.
Defined.

Lemma step_progress (state : State) (state' : State)
  (STEP : step oracle inside target state = inl state')
  : SN.lexicographic (FiniteCubeSN.growth controls symbols values) (fun _ => @strict_suffix task) (progress state) (progress state').
Proof.
  unfold step in STEP. destruct state.(pending) as [ | [head | head q] pending'] eqn: PENDING; [discriminate | | ].
  - destruct (HSet.mem head state.(requested)) eqn: KNOWN.
    + injection STEP as <-. eapply SN.lexicographic_second; [reflexivity | ].
      eapply strict_suffix_intro with (prefix := [Need head]); [discriminate | ]. simpl. exact PENDING.
    + destruct (inside head) eqn: MEMBER; injection STEP as <-.
      * eapply SN.lexicographic_first. eapply need_progress; [exact KNOWN | exact MEMBER].
      * eapply SN.lexicographic_second; [reflexivity | ].
        eapply strict_suffix_intro with (prefix := [Need head]); [discriminate | ]. simpl. exact PENDING.
  - destruct (NSet.mem q (known_row state.(known) head)) eqn: KNOWN.
    + injection STEP as <-. eapply SN.lexicographic_second; [reflexivity | ].
      eapply strict_suffix_intro with (prefix := [Fact head q]); [discriminate | ]. simpl. exact PENDING.
    + destruct (inside head && target q) eqn: MEMBER; injection STEP as <-.
      * eapply SN.lexicographic_first. eapply fact_progress; [exact KNOWN | exact MEMBER].
      * eapply SN.lexicographic_second; [reflexivity | ].
        eapply strict_suffix_intro with (prefix := [Fact head q]); [discriminate | ]. simpl. exact PENDING.
Defined.

Theorem step_hasSN
  : SN.hasSN (SN.step_relation (step oracle inside target)).
Proof.
  eapply SN.inverse_image_hasSN with (f := progress).
  - eapply step_progress.
  - eapply SN.lexicographic_hasSN.
    + intros p. eapply SN.strict_suffix_hasSN.
    + eapply @FiniteCubeSN.growth_hasSN with (EQ_DEC := N.eq_dec) (EQ_DEC' := N.eq_dec) (EQ_DEC'' := option_hasEqDec N.eq_dec).
Defined.

End NORMALISATION.

End BinaryDemand.

Import BinaryTrie.

Module BinaryFacts.
Import DemandPop.
Import DemandFacts.
Import BinaryDemand.

Section FACTS.
#[local] Abbreviation Q := N.
#[local] Abbreviation Sigma := N.
#[local] Abbreviation Q_hasEqDec := N.eq_dec.
#[local] Abbreviation Sigma_hasEqDec := N.eq_dec.

#[local] Abbreviation Head := (Q * Sigma)%type.

Corollary destinations_empty (head : Head)
  : destinations HMap.empty head = [].
Proof.
  unfold destinations, known_row. rewrite HMap.lookup_empty. reflexivity.
Qed.

Corollary parents_empty (head : Head)
  : parents HMap.empty head = [].
Proof.
  unfold parents, waiting_row. rewrite HMap.lookup_empty. reflexivity.
Qed.

Corollary callers_empty (head : Head)
  : callers HMap.empty head = [].
Proof.
  unfold callers. rewrite HMap.lookup_empty. reflexivity.
Qed.

Lemma destinations_add (known : HMap.t NSet.t) (head : Head) (q : Q) (head' : Head) (q' : Q)
  : L.In q' (destinations (add_known head q known) head') <-> ((head' = head /\ q' = q) \/ L.In q' (destinations known head')).
Proof.
  unfold destinations, add_known, known_row.
  destruct (pair_hasEqdec N.eq_dec N.eq_dec head' head) as [-> | NE].
  - rewrite HMap.lookup_insert_eq.
    change (L.In q' (NSet.elements (NSet.add q (known_row known head))) <-> ((head = head /\ q' = q) \/ L.In q' (NSet.elements (known_row known head)))).
    rewrite NSet.in_add_iff. tauto.
  - rewrite HMap.lookup_insert_ne by exact NE. tauto.
Qed.

Lemma parents_add (waiting : HMap.t HSet.t) (head : Head) (parent : Head) (head' : Head) (parent' : Head)
  : L.In parent' (parents (HMap.insert head (HSet.add parent (waiting_row waiting head)) waiting) head') <-> ((head' = head /\ parent' = parent) \/ L.In parent' (parents waiting head')).
Proof.
  unfold parents, waiting_row.
  destruct (pair_hasEqdec N.eq_dec N.eq_dec head' head) as [-> | NE].
  - rewrite HMap.lookup_insert_eq.
    change (L.In parent' (HSet.elements (HSet.add parent (waiting_row waiting head))) <-> ((head = head /\ parent' = parent) \/ L.In parent' (HSet.elements (waiting_row waiting head)))).
    rewrite HSet.in_add_iff. tauto.
  - rewrite HMap.lookup_insert_ne by exact NE. tauto.
Qed.

Lemma callers_insert (calling : HMap.t (list (Head * N))) (head : Head) (parent : Head) (Y : Sigma) (head' : Head) (parent' : Head) (Y' : Sigma)
  : L.In (parent', Y') (callers (HMap.insert head ((parent, Y) :: callers calling head) calling) head') <-> ((head' = head /\ parent' = parent /\ Y' = Y) \/ L.In (parent', Y') (callers calling head')).
Proof.
  unfold callers. destruct (pair_hasEqdec N.eq_dec N.eq_dec head' head) as [-> | NE].
  - rewrite HMap.lookup_insert_eq. simpl. intuition congruence.
  - rewrite HMap.lookup_insert_ne by exact NE. intuition congruence.
Qed.

Definition available (state : BinaryDemand.State) (item : task Q Sigma) : Prop :=
  match item with
  | Need head => L.In head (HSet.elements state.(requested)) \/ L.In item state.(pending)
  | Fact head q => L.In q (destinations state.(known) head) \/ L.In item state.(pending)
  end.

Variant grows (state : BinaryDemand.State) (state' : BinaryDemand.State) : Prop :=
  | grows_intro
    (REQUESTED : forall head, L.In head (HSet.elements state.(requested)) -> L.In head (HSet.elements state'.(requested)))
    (KNOWN : forall head, forall q, L.In q (destinations state.(known) head) -> L.In q (destinations state'.(known) head))
    (WAITING : forall head, forall parent, L.In parent (parents state.(waiting) head) -> L.In parent (parents state'.(waiting) head))
    (CALLING : forall head, forall parent, forall Y, L.In (parent, Y) (callers state.(calling) head) -> L.In (parent, Y) (callers state'.(calling) head))
    (AVAILABLE : forall item, available state item -> available state' item).

Corollary grows_refl (state : BinaryDemand.State)
  : grows state state.
Proof.
  econs; auto.
Qed.

Corollary grows_trans (state : BinaryDemand.State) (state' : BinaryDemand.State) (state'' : BinaryDemand.State)
  (FIRST : grows state state')
  (REST : grows state' state'')
  : grows state state''.
Proof.
  destruct FIRST. destruct REST. econs; eauto.
Qed.

Corollary grows_available (state : BinaryDemand.State) (state' : BinaryDemand.State) (item : task Q Sigma)
  (GROWS : grows state state')
  (AVAILABLE : available state item)
  : available state' item.
Proof.
  destruct GROWS. now eapply AVAILABLE0.
Qed.

Definition ready_waiting (state : BinaryDemand.State) : Prop :=
  forall head, forall parent, L.In parent (parents state.(waiting) head) -> available state (Need head).

Definition joined (state : BinaryDemand.State) : Prop :=
  forall head, forall parent, forall q, L.In parent (parents state.(waiting) head) -> L.In q (destinations state.(known) head) -> available state (Fact parent q).

Variant installed (state : BinaryDemand.State) (parent : Head) : instruction Q Sigma -> Prop :=
  | installed_return (q : Q)
    (AVAILABLE : available state (Fact parent q))
    : installed state parent (Return q)
  | installed_tail (head : Head)
    (AVAILABLE : available state (Need head))
    (WAITING : L.In parent (parents state.(waiting) head))
    : installed state parent (Tail head)
  | installed_call (head : Head) (Y : Sigma)
    (AVAILABLE : available state (Need head))
    (CALLING : L.In (parent, Y) (callers state.(calling) head))
    : installed state parent (Call head Y).

Lemma installed_grows (state : BinaryDemand.State) (state' : BinaryDemand.State) (parent : Head) (rho : instruction Q Sigma)
  (GROWS : grows state state')
  (INSTALLED : installed state parent rho)
  : installed state' parent rho.
Proof.
  destruct GROWS. destruct INSTALLED.
  - econs; eauto.
  - econs; eauto.
  - econs; eauto.
Qed.

Definition activated (state : BinaryDemand.State) : Prop :=
  forall head, forall parent, forall Y, forall q, L.In (parent, Y) (callers state.(calling) head) -> L.In q (destinations state.(known) head) -> installed state parent (Tail (q, Y)).

Definition ready_calling (state : BinaryDemand.State) : Prop :=
  forall head, forall parent, forall Y, L.In (parent, Y) (callers state.(calling) head) -> available state (Need head).

Corollary add_wait_fields (parent : Head) (head : Head) (state : BinaryDemand.State)
  : (add_wait parent head state).(requested) = state.(requested) /\ (add_wait parent head state).(known) = state.(known) /\ (add_wait parent head state).(calling) = state.(calling).
Proof.
  unfold add_wait. destruct (HSet.mem parent (waiting_row state.(waiting) head)); auto.
Qed.

Lemma add_wait_grows (parent : Head) (head : Head) (state : BinaryDemand.State)
  : grows state (add_wait parent head state).
Proof.
  unfold add_wait. destruct (HSet.mem parent (waiting_row state.(waiting) head)); [eapply grows_refl | ].
  econs; cbn [requested known waiting calling].
  - auto.
  - auto.
  - intros head' parent' MEMBER. rewrite parents_add. now right.
  - auto.
  - intros [head' | head' q] [MEMBER | MEMBER].
    + now left.
    + right. right. rewrite L.rev_append_rev, L.in_app_iff. now right.
    + now left.
    + right. right. rewrite L.rev_append_rev, L.in_app_iff. now right.
Qed.

Lemma add_wait_installed (parent : Head) (head : Head) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  : installed (add_wait parent head state) parent (Tail head).
Proof.
  unfold add_wait. destruct (HSet.mem parent (waiting_row state.(waiting) head)) eqn: MEMBER.
  - rewrite HSet.mem_spec in MEMBER. eapply installed_tail; [ | exact MEMBER]. eapply READY. exact MEMBER.
  - econs.
    + right. now left.
    + cbn [waiting]. rewrite parents_add. left. now split.
Qed.

Lemma add_wait_ready (parent : Head) (head : Head) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  : ready_waiting (add_wait parent head state).
Proof.
  unfold add_wait. destruct (HSet.mem parent (waiting_row state.(waiting) head)); [exact READY | ].
  intros head' parent' MEMBER. cbn [waiting] in MEMBER. rewrite parents_add in MEMBER.
  destruct MEMBER as [(-> & ->) | MEMBER].
  - right. now left.
  - obtain [REQ | TODO] with MEMBER by READY.
    + now left.
    + right. right. rewrite L.rev_append_rev, L.in_app_iff. now right.
Qed.

Lemma add_wait_joined (parent : Head) (head : Head) (state : BinaryDemand.State)
  (JOINED : joined state)
  : joined (add_wait parent head state).
Proof.
  unfold add_wait. destruct (HSet.mem parent (waiting_row state.(waiting) head)); [exact JOINED | ].
  intros head' parent' q WAIT KNOWN. cbn [waiting] in WAIT. rewrite parents_add in WAIT.
  destruct WAIT as [(-> & ->) | WAIT].
  - right. right. rewrite L.rev_append_rev, L.in_app_iff. left. rewrite <- L.in_rev. now eapply L.in_map.
  - obtain [KNOWN' | TODO] with WAIT KNOWN by JOINED.
    + now left.
    + right. right. rewrite L.rev_append_rev, L.in_app_iff. now right.
Qed.

Lemma replay_call_fields (parent : Head) (Y : Sigma) (qs : list Q) (state : BinaryDemand.State)
  : (replay_call parent Y qs state).(requested) = state.(requested) /\ (replay_call parent Y qs state).(known) = state.(known) /\ (replay_call parent Y qs state).(calling) = state.(calling).
Proof.
  revert state. induction qs as [ | q qs IH]; intros state; simpl; [auto | ].
  rewrite_prj1 IH. rewrite_prj2 IH. rewrite_prj3 IH. eapply add_wait_fields.
Qed.

Lemma replay_call_grows (parent : Head) (Y : Sigma) (qs : list Q) (state : BinaryDemand.State)
  : grows state (replay_call parent Y qs state).
Proof.
  revert state. induction qs as [ | q qs IH]; intros state; simpl.
  - eapply grows_refl.
  - eapply grows_trans; [eapply add_wait_grows | eapply IH].
Qed.

Lemma replay_call_ready (parent : Head) (Y : Sigma) (qs : list Q) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  : ready_waiting (replay_call parent Y qs state).
Proof.
  revert state READY. induction qs as [ | q qs IH]; intros state READY; simpl; [exact READY | ].
  eapply IH. now eapply add_wait_ready.
Qed.

Lemma replay_call_joined (parent : Head) (Y : Sigma) (qs : list Q) (state : BinaryDemand.State)
  (JOINED : joined state)
  : joined (replay_call parent Y qs state).
Proof.
  revert state JOINED. induction qs as [ | q qs IH]; intros state JOINED; simpl; [exact JOINED | ].
  eapply IH. now eapply add_wait_joined.
Qed.

Lemma replay_call_installed (parent : Head) (Y : Sigma) (qs : list Q) (state : BinaryDemand.State) (q : Q)
  (READY : ready_waiting state)
  (MEMBER : L.In q qs)
  : installed (replay_call parent Y qs state) parent (Tail (q, Y)).
Proof.
  revert state READY. induction qs as [ | q' qs IH]; intros state READY; [contradiction | ].
  simpl. destruct MEMBER as [-> | MEMBER].
  - eapply installed_grows; [eapply replay_call_grows | ]. now eapply add_wait_installed.
  - eapply IH; [exact MEMBER | ]. now eapply add_wait_ready.
Qed.

Lemma add_call_grows (parent : Head) (head : Head) (Y : Sigma) (state : BinaryDemand.State)
  : grows state (add_call parent head Y state).
Proof.
  unfold add_call. eapply grows_trans; [ | eapply replay_call_grows].
  econs; cbn [requested known waiting calling available pending].
  - auto.
  - auto.
  - auto.
  - intros head' parent' Y' MEMBER. rewrite callers_insert. now right.
  - intros [head' | head' q] [MEMBER | MEMBER].
    + now left.
    + right. now right.
    + now left.
    + right. now right.
Qed.

Corollary add_call_fields (parent : Head) (head : Head) (Y : Sigma) (state : BinaryDemand.State)
  : (add_call parent head Y state).(requested) = state.(requested) /\ (add_call parent head Y state).(known) = state.(known) /\ (add_call parent head Y state).(calling) = HMap.insert head ((parent, Y) :: callers state.(calling) head) state.(calling).
Proof.
  unfold add_call. rewrite_prj1 replay_call_fields. rewrite_prj2 replay_call_fields. rewrite_prj3 replay_call_fields. auto.
Qed.

Lemma add_call_ready (parent : Head) (head : Head) (Y : Sigma) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  : ready_waiting (add_call parent head Y state).
Proof.
  unfold add_call. eapply replay_call_ready. intros head' parent' MEMBER.
  obtain [REQ | TODO] with MEMBER by READY; [now left | ]. right. now right.
Qed.

Lemma add_call_joined (parent : Head) (head : Head) (Y : Sigma) (state : BinaryDemand.State)
  (JOINED : joined state)
  : joined (add_call parent head Y state).
Proof.
  unfold add_call. eapply replay_call_joined. intros head' parent' q WAIT KNOWN.
  obtain [KNOWN' | TODO] with WAIT KNOWN by JOINED; [now left | ]. right. now right.
Qed.

Lemma add_call_activated (parent : Head) (head : Head) (Y : Sigma) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  (ACTIVE : activated state)
  : activated (add_call parent head Y state).
Proof.
  intros head' parent' Y' q CALL KNOWN.
  rewrite_prj3 add_call_fields in CALL. rewrite_prj2 add_call_fields in KNOWN.
  rewrite callers_insert in CALL. destruct CALL as [(-> & -> & ->) | CALL].
  - unfold add_call. eapply replay_call_installed; [ | exact KNOWN].
    intros head' parent' WAIT. obtain [REQ | TODO] with WAIT by READY; [now left | ]. right. now right.
  - eapply installed_grows; [eapply add_call_grows | ]. eapply ACTIVE; [exact CALL | exact KNOWN].
Qed.

Lemma install_grows (parent : Head) (rho : instruction Q Sigma) (state : BinaryDemand.State)
  : grows state (install parent rho state).
Proof.
  destruct rho; cbn [install].
  - econs; cbn [requested known waiting calling].
    + auto.
    + auto.
    + auto.
    + auto.
    + intros [head | head q'] [MEMBER | MEMBER].
      * now left.
      * right. now right.
      * now left.
      * right. now right.
  - eapply add_wait_grows.
  - eapply add_call_grows.
Qed.

Lemma install_fields (parent : Head) (rho : instruction Q Sigma) (state : BinaryDemand.State)
  : (install parent rho state).(requested) = state.(requested) /\ (install parent rho state).(known) = state.(known).
Proof.
  destruct rho; cbn [install]; [auto | | ].
  - rewrite_prj1 add_wait_fields. rewrite_prj2 add_wait_fields. auto.
  - rewrite_prj1 add_call_fields. rewrite_prj2 add_call_fields. auto.
Qed.

Lemma install_installed (parent : Head) (rho : instruction Q Sigma) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  : installed (install parent rho state) parent rho.
Proof.
  destruct rho; cbn [install].
  - econs. right. now left.
  - now eapply add_wait_installed.
  - econs.
    + unfold add_call. eapply grows_available; [eapply replay_call_grows | ]. right. now left.
    + rewrite_prj3 add_call_fields. rewrite callers_insert. left. now split.
Qed.

Lemma install_ready (parent : Head) (rho : instruction Q Sigma) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  : ready_waiting (install parent rho state).
Proof.
  destruct rho; cbn [install].
  - intros head parent' MEMBER. obtain [REQ | TODO] with MEMBER by READY; [now left | ]. right. now right.
  - now eapply add_wait_ready.
  - now eapply add_call_ready.
Qed.

Lemma install_joined (parent : Head) (rho : instruction Q Sigma) (state : BinaryDemand.State)
  (JOINED : joined state)
  : joined (install parent rho state).
Proof.
  destruct rho; cbn [install].
  - intros head parent' q' WAIT KNOWN. obtain [KNOWN' | TODO] with WAIT KNOWN by JOINED; [now left | ]. right. now right.
  - now eapply add_wait_joined.
  - now eapply add_call_joined.
Qed.

Lemma install_activated (parent : Head) (rho : instruction Q Sigma) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  (ACTIVE : activated state)
  : activated (install parent rho state).
Proof.
  destruct rho; cbn [install].
  - intros head parent' Y q' CALL KNOWN.
    eapply installed_grows with (state := state); [exact (install_grows parent (Return q) state) | ].
    eapply ACTIVE; [exact CALL | exact KNOWN].
  - intros head' parent' Y q CALL KNOWN.
    rewrite_prj3 add_wait_fields in CALL. rewrite_prj2 add_wait_fields in KNOWN.
    eapply installed_grows; [eapply add_wait_grows | ]. eapply ACTIVE; [exact CALL | exact KNOWN].
  - now eapply add_call_activated.
Qed.

Lemma install_calling (parent : Head) (rho : instruction Q Sigma) (state : BinaryDemand.State)
  (READY : ready_calling state)
  : ready_calling (install parent rho state).
Proof.
  destruct rho; cbn [install].
  - intros head parent' Y CALL. obtain [REQ | TODO] with CALL by READY; [now left | ]. right. now right.
  - intros head' parent' Y CALL. rewrite_prj3 add_wait_fields in CALL.
    eapply grows_available; [eapply add_wait_grows | ]. eapply READY. exact CALL.
  - intros head' parent' Y' CALL. rewrite_prj3 add_call_fields in CALL. rewrite callers_insert in CALL.
    destruct CALL as [(-> & -> & ->) | CALL].
    + unfold add_call. eapply grows_available; [eapply replay_call_grows | ]. right. now left.
    + eapply grows_available; [eapply add_call_grows | ]. eapply READY. exact CALL.
Qed.

Lemma install_all_grows (parent : Head) (rhos : list (instruction Q Sigma)) (state : BinaryDemand.State)
  : grows state (install_all parent rhos state).
Proof.
  revert state. induction rhos as [ | rho rhos IH]; intros state; simpl.
  - eapply grows_refl.
  - eapply grows_trans; [eapply install_grows | eapply IH].
Qed.

Lemma install_all_fields (parent : Head) (rhos : list (instruction Q Sigma)) (state : BinaryDemand.State)
  : (install_all parent rhos state).(requested) = state.(requested) /\ (install_all parent rhos state).(known) = state.(known).
Proof.
  revert state. induction rhos as [ | rho rhos IH]; intros state; simpl; [auto | ].
  rewrite_prj1 IH. rewrite_prj2 IH. eapply install_fields.
Qed.

Lemma install_all_ready (parent : Head) (rhos : list (instruction Q Sigma)) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  : ready_waiting (install_all parent rhos state).
Proof.
  revert state READY. induction rhos as [ | rho rhos IH]; intros state READY; simpl; [exact READY | ].
  eapply IH. now eapply install_ready.
Qed.

Lemma install_all_installed (parent : Head) (rhos : list (instruction Q Sigma)) (state : BinaryDemand.State) (rho : instruction Q Sigma)
  (READY : ready_waiting state)
  (MEMBER : L.In rho rhos)
  : installed (install_all parent rhos state) parent rho.
Proof.
  revert state READY. induction rhos as [ | rho' rhos IH]; intros state READY; [contradiction | ].
  simpl. destruct MEMBER as [-> | MEMBER].
  - eapply installed_grows; [eapply install_all_grows | ]. now eapply install_installed.
  - eapply IH; [exact MEMBER | ]. now eapply install_ready.
Qed.

Lemma install_all_joined (parent : Head) (rhos : list (instruction Q Sigma)) (state : BinaryDemand.State)
  (JOINED : joined state)
  : joined (install_all parent rhos state).
Proof.
  revert state JOINED. induction rhos as [ | rho rhos IH]; intros state JOINED; simpl; [exact JOINED | ].
  eapply IH. now eapply install_joined.
Qed.

Lemma install_all_activated (parent : Head) (rhos : list (instruction Q Sigma)) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  (ACTIVE : activated state)
  : activated (install_all parent rhos state).
Proof.
  revert state READY ACTIVE. induction rhos as [ | rho rhos IH]; intros state READY ACTIVE; simpl; [exact ACTIVE | ].
  eapply IH; [now eapply install_ready | ]. now eapply install_activated.
Qed.

Lemma install_all_calling (parent : Head) (rhos : list (instruction Q Sigma)) (state : BinaryDemand.State)
  (READY : ready_calling state)
  : ready_calling (install_all parent rhos state).
Proof.
  revert state READY. induction rhos as [ | rho rhos IH]; intros state READY; simpl; [exact READY | ].
  eapply IH. now eapply install_calling.
Qed.

Lemma activate_grows (q : Q) (entries : list (Head * N)) (state : BinaryDemand.State)
  : grows state (activate q entries state).
Proof.
  revert state. induction entries as [ | [parent Y] entries IH]; intros state; simpl.
  - eapply grows_refl.
  - eapply grows_trans; [eapply add_wait_grows | eapply IH].
Qed.

Lemma activate_fields (q : Q) (entries : list (Head * N)) (state : BinaryDemand.State)
  : (activate q entries state).(requested) = state.(requested) /\ (activate q entries state).(known) = state.(known) /\ (activate q entries state).(calling) = state.(calling).
Proof.
  revert state. induction entries as [ | [parent Y] entries IH]; intros state; simpl; [auto | ].
  rewrite_prj1 IH. rewrite_prj2 IH. rewrite_prj3 IH. eapply add_wait_fields.
Qed.

Lemma activate_ready (q : Q) (entries : list (Head * N)) (state : BinaryDemand.State)
  (READY : ready_waiting state)
  : ready_waiting (activate q entries state).
Proof.
  revert state READY. induction entries as [ | [parent Y] entries IH]; intros state READY; simpl; [exact READY | ].
  eapply IH. now eapply add_wait_ready.
Qed.

Lemma activate_joined (q : Q) (entries : list (Head * N)) (state : BinaryDemand.State)
  (JOINED : joined state)
  : joined (activate q entries state).
Proof.
  revert state JOINED. induction entries as [ | [parent Y] entries IH]; intros state JOINED; simpl; [exact JOINED | ].
  eapply IH. now eapply add_wait_joined.
Qed.

Lemma activate_installed (q : Q) (entries : list (Head * N)) (state : BinaryDemand.State) (parent : Head) (Y : Sigma)
  (READY : ready_waiting state)
  (MEMBER : L.In (parent, Y) entries)
  : installed (activate q entries state) parent (Tail (q, Y)).
Proof.
  revert state READY. induction entries as [ | [parent' Y'] entries IH]; intros state READY; [contradiction | ].
  simpl. destruct MEMBER as [EQ | MEMBER].
  - injection EQ as <- <-. eapply installed_grows; [eapply activate_grows | ]. now eapply add_wait_installed.
  - eapply IH; [exact MEMBER | ]. now eapply add_wait_ready.
Qed.

End FACTS.
End BinaryFacts.

Module BinarySound.
Import DemandPop.
Import DemandFacts.
Import BinaryDemand.
Import BinaryFacts.
Section SOUND.
#[local] Abbreviation Q := N.
#[local] Abbreviation Sigma := N.
#[local] Abbreviation Q_hasEqDec := N.eq_dec.
#[local] Abbreviation Sigma_hasEqDec := N.eq_dec.

#[local] Abbreviation Head := (Q * Sigma)%type.
Variable oracle : Head -> list (instruction Q Sigma).
Variable inside : Head -> bool.
Variable target : Q -> bool.
Hypothesis BOUNDED : forall head, inside head = true -> forall rho, L.In rho (oracle head) -> bounded_instruction inside target rho.

Variant valid_task : task Q Sigma -> Prop :=
  | valid_need (head : Head)
    (INSIDE : inside head = true)
    : valid_task (Need head)
  | valid_fact (head : Head) (q : Q)
    (INSIDE : inside head = true)
    (ANSWER : answers oracle head q)
    : valid_task (Fact head q).

Variant valid_wait (parent : Head) (head : Head) : Prop :=
  | valid_wait_intro
    (PARENT : inside parent = true)
    (CHILD : inside head = true)
    (ANSWER : forall q, answers oracle head q -> answers oracle parent q).

Variant valid_call (parent : Head) (head : Head) (Y : Sigma) : Prop :=
  | valid_call_intro
    (PARENT : inside parent = true)
    (RULE : L.In (Call head Y) (oracle parent)).

Variant sound (state : BinaryDemand.State) : Prop :=
  | sound_intro
    (KNOWN : forall head, forall q, L.In q (destinations state.(known) head) -> answers oracle head q)
    (TODO : forall item, L.In item state.(pending) -> valid_task item)
    (WAITING : forall head, forall parent, L.In parent (parents state.(waiting) head) -> valid_wait parent head)
    (CALLING : forall head, forall parent, forall Y, L.In (parent, Y) (callers state.(calling) head) -> valid_call parent head Y).

Corollary pending_need_inside (state : BinaryDemand.State) (head : Head)
  (SOUND : sound state)
  (MEMBER : L.In (Need head) state.(pending))
  : inside head = true.
Proof.
  destruct SOUND as [KNOWN TODO WAITING CALLING]. obtain VALID with MEMBER by TODO. now inv VALID.
Qed.

Lemma pending_fact_inside_target (state : BinaryDemand.State) (head : Head) (q : Q)
  (SOUND : sound state)
  (MEMBER : L.In (Fact head q) state.(pending))
  : inside head = true /\ target q = true.
Proof.
  destruct SOUND as [KNOWN TODO WAITING CALLING]. obtain VALID with MEMBER by TODO. inv VALID.
  split; [exact INSIDE | ]. eapply answers_target; [exact BOUNDED | exact ANSWER | exact INSIDE].
Qed.

Lemma initial_sound (roots : list Head)
  (ROOTS : forall head, L.In head roots -> inside head = true)
  : sound (initial roots).
Proof.
  econs; cbn [initial known pending waiting calling].
  - intros head q MEMBER. rewrite destinations_empty in MEMBER. contradiction.
  - intros item MEMBER. rewrite L.in_map_iff in MEMBER. destruct MEMBER as (head & <- & MEMBER). econs. now eapply ROOTS.
  - intros head parent MEMBER. rewrite parents_empty in MEMBER. contradiction.
  - intros head parent Y MEMBER. rewrite callers_empty in MEMBER. contradiction.
Qed.

Lemma add_wait_sound (parent : Head) (head : Head) (state : BinaryDemand.State)
  (SOUND : sound state)
  (WAIT : valid_wait parent head)
  : sound (add_wait parent head state).
Proof.
  unfold add_wait. destruct (HSet.mem parent (waiting_row state.(waiting) head)); [exact SOUND | ].
  destruct SOUND as [KNOWN TODO WAITING CALLING]. destruct WAIT as [PARENT CHILD ANSWER]. econs; cbn [known pending waiting calling].
  - exact KNOWN.
  - intros item [<- | MEMBER]; [now econs | ].
    rewrite L.rev_append_rev, L.in_app_iff, <- L.in_rev in MEMBER. destruct MEMBER as [MEMBER | MEMBER]; [ | now eapply TODO].
    rewrite L.in_map_iff in MEMBER. destruct MEMBER as (q & <- & MEMBER). econs; [exact PARENT | ]. eapply ANSWER. now eapply KNOWN.
  - intros head' parent' MEMBER. rewrite parents_add in MEMBER. destruct MEMBER as [(-> & ->) | MEMBER].
    + now econs.
    + eapply WAITING. exact MEMBER.
  - exact CALLING.
Qed.

Lemma residual_wait (parent : Head) (head : Head) (Y : Sigma) (q : Q)
  (CALL : valid_call parent head Y)
  (FIRST : answers oracle head q)
  : valid_wait parent (q, Y).
Proof.
  destruct CALL as [PARENT RULE]. obtain BOUND with PARENT RULE by BOUNDED. inv BOUND.
  econs; [exact PARENT | | ].
  - eapply RESIDUAL. eapply answers_target; [exact BOUNDED | exact FIRST | exact INSIDE].
  - intros q' REST. eapply answers_call; [exact RULE | exact FIRST | exact REST].
Qed.

Lemma replay_call_sound (parent : Head) (head : Head) (Y : Sigma) (qs : list Q) (state : BinaryDemand.State)
  (SOUND : sound state)
  (CALL : valid_call parent head Y)
  (ANSWERS : forall q, L.In q qs -> answers oracle head q)
  : sound (replay_call parent Y qs state).
Proof.
  revert state SOUND. induction qs as [ | q qs IH]; intros state SOUND; simpl; [exact SOUND | ].
  eapply IH.
  - intros q' MEMBER. eapply ANSWERS. now right.
  - eapply add_wait_sound; [exact SOUND | ]. eapply residual_wait; [exact CALL | ]. eapply ANSWERS. now left.
Qed.

Lemma add_call_sound (parent : Head) (head : Head) (Y : Sigma) (state : BinaryDemand.State)
  (SOUND : sound state)
  (CALL : valid_call parent head Y)
  : sound (add_call parent head Y state).
Proof.
  destruct SOUND as [KNOWN TODO WAITING CALLING]. destruct CALL as [PARENT RULE].
  obtain BOUND with PARENT RULE by BOUNDED. inv BOUND.
  unfold add_call. eapply replay_call_sound with (head := head).
  - econs; cbn [known pending waiting calling].
    + exact KNOWN.
    + intros item [<- | MEMBER]; [now econs | now eapply TODO].
    + exact WAITING.
    + intros head' parent' Y' MEMBER. rewrite callers_insert in MEMBER.
      destruct MEMBER as [(-> & -> & ->) | MEMBER]; [now econs | now eapply CALLING].
  - now econs.
  - intros q MEMBER. eapply KNOWN. exact MEMBER.
Qed.

Lemma install_sound (parent : Head) (rho : instruction Q Sigma) (state : BinaryDemand.State)
  (SOUND : sound state)
  (PARENT : inside parent = true)
  (RULE : L.In rho (oracle parent))
  : sound (install parent rho state).
Proof.
  destruct rho as [q | head | head Y]; simpl.
  - destruct SOUND as [KNOWN TODO WAITING CALLING]. econs; cbn [known pending waiting calling].
    + exact KNOWN.
    + intros item [<- | MEMBER]; [ | now eapply TODO]. econs; [exact PARENT | ]. now eapply answers_return.
    + exact WAITING.
    + exact CALLING.
  - eapply add_wait_sound; [exact SOUND | ]. obtain BOUND with PARENT RULE by BOUNDED. inv BOUND.
    econs; [exact PARENT | exact INSIDE | ]. intros q ANSWER. eapply answers_tail; [exact RULE | exact ANSWER].
  - eapply add_call_sound; [exact SOUND | now econs].
Qed.

Lemma install_all_sound (parent : Head) (rhos : list (instruction Q Sigma)) (state : BinaryDemand.State)
  (SOUND : sound state)
  (PARENT : inside parent = true)
  (RULES : forall rho, L.In rho rhos -> L.In rho (oracle parent))
  : sound (install_all parent rhos state).
Proof.
  revert state SOUND. induction rhos as [ | rho rhos IH]; intros state SOUND; simpl; [exact SOUND | ].
  eapply IH.
  - intros rho' MEMBER. eapply RULES. now right.
  - eapply install_sound; [exact SOUND | exact PARENT | ]. eapply RULES. now left.
Qed.

Lemma activate_sound (head : Head) (q : Q) (entries : list (Head * Sigma)) (state : BinaryDemand.State)
  (SOUND : sound state)
  (FIRST : answers oracle head q)
  (CALLS : forall parent, forall Y, L.In (parent, Y) entries -> valid_call parent head Y)
  : sound (activate q entries state).
Proof.
  revert state SOUND. induction entries as [ | [parent Y] entries IH]; intros state SOUND; simpl; [exact SOUND | ].
  eapply IH.
  - intros parent' Y' MEMBER. eapply CALLS. now right.
  - eapply add_wait_sound; [exact SOUND | ]. eapply residual_wait; [ | exact FIRST]. eapply CALLS. now left.
Qed.

Lemma pop_sound (state : BinaryDemand.State) (item : task Q Sigma) (pending' : list (task Q Sigma))
  (SOUND : sound state)
  (PENDING : state.(pending) = item :: pending')
  : sound (mk_state state.(requested) state.(known) state.(waiting) state.(calling) pending').
Proof.
  destruct SOUND as [KNOWN TODO WAITING CALLING]. econs; cbn [known pending waiting calling]; try assumption.
  intros item' MEMBER. eapply TODO. rewrite PENDING. now right.
Qed.

Lemma advance_need_sound (head : Head) (state : BinaryDemand.State) (pending' : list (task Q Sigma))
  (SOUND : sound state)
  (PENDING : state.(pending) = Need head :: pending')
  (INSIDE : inside head = true)
  : sound (advance_need oracle head state pending').
Proof.
  unfold advance_need. eapply install_all_sound; [ | exact INSIDE | ].
  - destruct SOUND as [KNOWN TODO WAITING CALLING]. econs; cbn [known pending waiting calling]; try assumption.
    intros item MEMBER. eapply TODO. rewrite PENDING. now right.
  - intros rho MEMBER. exact MEMBER.
Qed.

Lemma advance_fact_sound (head : Head) (q : Q) (state : BinaryDemand.State) (pending' : list (task Q Sigma))
  (SOUND : sound state)
  (PENDING : state.(pending) = Fact head q :: pending')
  : sound (advance_fact head q state pending').
Proof.
  destruct SOUND as [KNOWN TODO WAITING CALLING].
  assert (MEMBER : L.In (Fact head q) state.(pending)).
  { rewrite PENDING. now left. }
  obtain VALID with MEMBER by TODO. inv VALID.
  unfold advance_fact. eapply activate_sound with (head := head); [ | exact ANSWER | ].
  - econs; cbn [known pending waiting calling].
    + intros head' q' MEMBER'. rewrite destinations_add in MEMBER'.
      destruct MEMBER' as [(-> & ->) | MEMBER']; [exact ANSWER | now eapply KNOWN].
    + intros item MEMBER'. rewrite L.rev_append_rev, L.in_app_iff, <- L.in_rev in MEMBER'.
      destruct MEMBER' as [MEMBER' | MEMBER'].
      * rewrite L.in_map_iff in MEMBER'. destruct MEMBER' as (parent & <- & MEMBER').
        obtain WAIT with MEMBER' by WAITING. destruct WAIT as [PARENT CHILD ANSWER'].
        econs; [exact PARENT | ]. eapply ANSWER'. exact ANSWER.
      * eapply TODO. rewrite PENDING. now right.
    + exact WAITING.
    + exact CALLING.
  - intros parent Y MEMBER'. eapply CALLING. exact MEMBER'.
Qed.

Theorem step_sound (state : BinaryDemand.State) (state' : BinaryDemand.State)
  (SOUND : sound state)
  (STEP : step oracle inside target state = inl state')
  : sound state'.
Proof.
  unfold step in STEP. destruct state.(pending) as [ | [head | head q] pending'] eqn: PENDING; [discriminate | | ].
  - destruct (HSet.mem head state.(requested)) eqn: REQUESTED.
    + injection STEP as <-. eapply pop_sound; [exact SOUND | exact PENDING].
    + destruct (inside head) eqn: INSIDE; injection STEP as <-.
      * eapply advance_need_sound; [exact SOUND | exact PENDING | exact INSIDE].
      * eapply pop_sound; [exact SOUND | exact PENDING].
  - destruct (NSet.mem q (known_row state.(known) head)) eqn: KNOWN.
    + injection STEP as <-. eapply pop_sound; [exact SOUND | exact PENDING].
    + destruct (inside head && target q) eqn: INSIDE; injection STEP as <-.
      * eapply advance_fact_sound; [exact SOUND | exact PENDING].
      * eapply pop_sound; [exact SOUND | exact PENDING].
Qed.

Lemma stop_sound (state : BinaryDemand.State) (result : HMap.t NSet.t)
  (SOUND : sound state)
  (STOP : step oracle inside target state = inr result)
  : forall head, forall q, L.In q (destinations result head) -> answers oracle head q.
Proof.
  unfold step in STOP. destruct state.(pending) as [ | [head | head q] pending']; simpl in STOP.
  - injection STOP as <-. destruct SOUND. exact KNOWN.
  - des_ifs.
  - des_ifs.
Qed.

Theorem solve_sound (roots : list Head) (head : Head) (q : Q)
  (NORMAL : unit -> SN.hasSN (SN.step_relation (step oracle inside target)))
  (ROOTS : forall head', L.In head' roots -> inside head' = true)
  (MEMBER : L.In q (destinations (solve oracle inside target roots NORMAL) head))
  : answers oracle head q.
Proof.
  unfold solve in MEMBER.
  pose proof (SN.run_sound (step oracle inside target) (initial roots) (SN.sn_intro_generator 30 (fun state => NORMAL tt state) (initial roots))) as EVALUATES.
  assert (SOUND : sound (initial roots)) by now eapply initial_sound.
  revert SOUND MEMBER. induction EVALUATES as [state result STOP | state state' result STEP EVALUATES IH]; intros SOUND MEMBER.
  - eapply stop_sound; [exact SOUND | exact STOP | exact MEMBER].
  - eapply IH; [ | exact MEMBER]. eapply step_sound; [exact SOUND | exact STEP].
Qed.
End SOUND.
End BinarySound.

Module BinaryComplete.
Import DemandPop.
Import DemandFacts.
Import BinaryDemand.
Import BinaryFacts.
Section COMPLETE.
#[local] Abbreviation Q := N.
#[local] Abbreviation Sigma := N.
#[local] Abbreviation Q_hasEqDec := N.eq_dec.
#[local] Abbreviation Sigma_hasEqDec := N.eq_dec.

#[local] Abbreviation Head := (Q * Sigma)%type.
Variable oracle : Head -> list (instruction Q Sigma).
Variable inside : Head -> bool.
Variable target : Q -> bool.
Variable roots : list Head.

Variant complete (state : BinaryDemand.State) : Prop :=
  | complete_intro
    (ROOTS : forall head, L.In head roots -> available state (Need head))
    (INSTALLED : forall head, L.In head (HSet.elements state.(requested)) -> forall rho, L.In rho (oracle head) -> installed state head rho)
    (WAITING : ready_waiting state)
    (CALLING : ready_calling state)
    (JOINED : joined state)
    (ACTIVATED : activated state).

Lemma initial_complete
  : complete (initial roots).
Proof.
  econs; cbn [initial requested known waiting calling pending].
  - intros head MEMBER. right. now eapply L.in_map.
  - intros head MEMBER. contradiction.
  - intros head parent MEMBER. cbn [initial waiting] in MEMBER. rewrite parents_empty in MEMBER. contradiction.
  - intros head parent Y MEMBER. cbn [initial calling] in MEMBER. rewrite callers_empty in MEMBER. contradiction.
  - intros head parent q MEMBER. cbn [initial waiting] in MEMBER. rewrite parents_empty in MEMBER. contradiction.
  - intros head parent Y q MEMBER. cbn [initial calling] in MEMBER. rewrite callers_empty in MEMBER. contradiction.
Qed.

Definition popped (state : BinaryDemand.State) : list (task Q Sigma) -> BinaryDemand.State :=
  mk_state state.(requested) state.(known) state.(waiting) state.(calling).

Lemma popped_grows (state : BinaryDemand.State) (item : task Q Sigma) (items : list (task Q Sigma))
  (PENDING : state.(pending) = item :: items)
  (PRESENT : match item with Need head => L.In head (HSet.elements state.(requested)) | Fact head q => L.In q (destinations state.(known) head) end)
  : grows state (popped state items).
Proof.
  econs; cbn [popped requested known waiting calling].
  - auto.
  - auto.
  - auto.
  - auto.
  - intros [head | head q] [MEMBER | MEMBER]; [now left | | now left | ].
    + rewrite PENDING in MEMBER. destruct MEMBER as [EQ | MEMBER].
      * subst item. now left.
      * now right.
    + rewrite PENDING in MEMBER. destruct MEMBER as [EQ | MEMBER].
      * subst item. now left.
      * now right.
Qed.

Lemma popped_complete (state : BinaryDemand.State) (item : task Q Sigma) (items : list (task Q Sigma))
  (CORRECT : complete state)
  (PENDING : state.(pending) = item :: items)
  (PRESENT : match item with Need head => L.In head (HSet.elements state.(requested)) | Fact head q => L.In q (destinations state.(known) head) end)
  : complete (popped state items).
Proof.
  assert (GROWS : grows state (popped state items)).
  { eapply popped_grows; [exact PENDING | exact PRESENT]. }
  destruct CORRECT as [ROOTS INSTALLED WAIT CALL JOIN ACTIVE]. econs; cbn [popped requested known waiting calling].
  - intros head MEMBER. eapply grows_available; [exact GROWS | ]. now eapply ROOTS.
  - intros head MEMBER rho RULE. eapply installed_grows; [exact GROWS | ]. eapply INSTALLED; [exact MEMBER | exact RULE].
  - intros head parent MEMBER. eapply grows_available; [exact GROWS | ]. eapply WAIT. exact MEMBER.
  - intros head parent Y MEMBER. eapply grows_available; [exact GROWS | ]. eapply CALL. exact MEMBER.
  - intros head parent q MEMBER KNOWN. eapply grows_available; [exact GROWS | ]. eapply JOIN; [exact MEMBER | exact KNOWN].
  - intros head parent Y q MEMBER KNOWN. eapply installed_grows; [exact GROWS | ]. eapply ACTIVE; [exact MEMBER | exact KNOWN].
Qed.

Definition need_base (head : Head) (state : BinaryDemand.State) : list (task Q Sigma) -> BinaryDemand.State :=
  mk_state (HSet.add head state.(requested)) state.(known) state.(waiting) state.(calling).

Lemma need_base_grows (head : Head) (state : BinaryDemand.State) (items : list (task Q Sigma))
  (PENDING : state.(pending) = Need head :: items)
  : grows state (need_base head state items).
Proof.
  econs; cbn [need_base requested known waiting calling].
  - intros head' MEMBER. rewrite HSet.in_add_iff. now right.
  - auto.
  - auto.
  - auto.
  - intros [head' | head' q] [MEMBER | MEMBER].
    + left. cbn [need_base requested]. rewrite HSet.in_add_iff. now right.
    + rewrite PENDING in MEMBER. destruct MEMBER as [EQ | MEMBER].
      * injection EQ as <-. left. cbn [need_base requested]. rewrite HSet.in_add_iff. now left.
      * now right.
    + now left.
    + rewrite PENDING in MEMBER. destruct MEMBER as [EQ | MEMBER]; [discriminate | now right].
Qed.

Lemma need_complete (head : Head) (state : BinaryDemand.State) (items : list (task Q Sigma))
  (CORRECT : complete state)
  (PENDING : state.(pending) = Need head :: items)
  : complete (advance_need oracle head state items).
Proof.
  assert (BASE : grows state (need_base head state items)) by now eapply need_base_grows.
  assert (GROWS : grows state (advance_need oracle head state items)).
  { eapply grows_trans; [exact BASE | ]. eapply install_all_grows. }
  destruct CORRECT as [ROOTS INSTALLED WAIT CALL JOIN ACTIVE].
  assert (READY : ready_waiting (need_base head state items)).
  { intros head' parent MEMBER. eapply grows_available; [exact BASE | ]. eapply WAIT. exact MEMBER. }
  econs.
  - intros head' MEMBER. eapply grows_available; [exact GROWS | ]. now eapply ROOTS.
  - intros head' MEMBER rho RULE. unfold advance_need in MEMBER. rewrite_prj1 @install_all_fields in MEMBER.
    cbn [requested] in MEMBER. rewrite HSet.in_add_iff in MEMBER. destruct MEMBER as [EQ | MEMBER].
    + subst head'. eapply install_all_installed; [exact READY | exact RULE].
    + eapply installed_grows; [exact GROWS | ]. eapply INSTALLED; [exact MEMBER | exact RULE].
  - eapply install_all_ready. exact READY.
  - eapply install_all_calling. intros head' parent Y MEMBER.
    eapply grows_available; [exact BASE | ]. eapply CALL. exact MEMBER.
  - eapply install_all_joined. intros head' parent q MEMBER KNOWN.
    eapply grows_available; [exact BASE | ]. eapply JOIN; [exact MEMBER | exact KNOWN].
  - eapply install_all_activated; [exact READY | ]. intros head' parent Y q MEMBER KNOWN.
    eapply installed_grows; [exact BASE | ]. eapply ACTIVE; [exact MEMBER | exact KNOWN].
Qed.

Definition fact_base (head : Head) (q : Q) (state : BinaryDemand.State) (items : list (task Q Sigma)) : BinaryDemand.State :=
  mk_state state.(requested) (add_known head q state.(known)) state.(waiting) state.(calling) (L.rev_append (map (fun parent => Fact parent q) (parents state.(waiting) head)) items).

Lemma fact_base_grows (head : Head) (q : Q) (state : BinaryDemand.State) (items : list (task Q Sigma))
  (PENDING : state.(pending) = Fact head q :: items)
  : grows state (fact_base head q state items).
Proof.
  econs; cbn [fact_base requested known waiting calling].
  - auto.
  - intros head' q' MEMBER. rewrite destinations_add. now right.
  - auto.
  - auto.
  - intros [head' | head' q'] [MEMBER | MEMBER].
    + now left.
    + rewrite PENDING in MEMBER. destruct MEMBER as [EQ | MEMBER]; [discriminate | ].
      right. cbn [fact_base pending]. rewrite L.rev_append_rev, L.in_app_iff. now right.
    + left. cbn [fact_base known]. rewrite destinations_add. now right.
    + rewrite PENDING in MEMBER. destruct MEMBER as [EQ | MEMBER].
      * injection EQ as <- <-. left. cbn [fact_base known]. rewrite destinations_add. left. now split.
      * right. cbn [fact_base pending]. rewrite L.rev_append_rev, L.in_app_iff. now right.
Qed.

Lemma fact_base_joined (head : Head) (q : Q) (state : BinaryDemand.State) (items : list (task Q Sigma))
  (PENDING : state.(pending) = Fact head q :: items)
  (JOINED : joined state)
  : joined (fact_base head q state items).
Proof.
  intros head' parent q' WAIT KNOWN. cbn [fact_base known] in KNOWN. rewrite destinations_add in KNOWN.
  destruct KNOWN as [(-> & ->) | KNOWN].
  - right. cbn [fact_base pending]. rewrite L.rev_append_rev, L.in_app_iff. left. rewrite <- L.in_rev. eapply L.in_map with (f := fun parent' => Fact parent' q). exact WAIT.
  - eapply grows_available; [now eapply fact_base_grows | ]. eapply JOINED; [exact WAIT | exact KNOWN].
Qed.

Lemma fact_complete (head : Head) (q : Q) (state : BinaryDemand.State) (items : list (task Q Sigma))
  (CORRECT : complete state)
  (PENDING : state.(pending) = Fact head q :: items)
  : complete (advance_fact head q state items).
Proof.
  assert (BASE : grows state (fact_base head q state items)) by now eapply fact_base_grows.
  assert (GROWS : grows state (advance_fact head q state items)).
  { eapply grows_trans; [exact BASE | ]. eapply activate_grows. }
  destruct CORRECT as [ROOTS INSTALLED WAIT CALL JOIN ACTIVE].
  assert (READY : ready_waiting (fact_base head q state items)).
  { intros head' parent MEMBER. eapply grows_available; [exact BASE | ]. eapply WAIT. exact MEMBER. }
  econs.
  - intros head' MEMBER. eapply grows_available; [exact GROWS | ]. now eapply ROOTS.
  - intros head' MEMBER rho RULE. unfold advance_fact in MEMBER. rewrite_prj1 @activate_fields in MEMBER.
    eapply installed_grows; [exact GROWS | ]. eapply INSTALLED; [exact MEMBER | exact RULE].
  - eapply activate_ready. exact READY.
  - intros head' parent Y MEMBER. unfold advance_fact in MEMBER. rewrite_prj3 @activate_fields in MEMBER.
    eapply grows_available; [exact GROWS | ]. eapply CALL. exact MEMBER.
  - eapply activate_joined. now eapply fact_base_joined.
  - intros head' parent Y q' MEMBER KNOWN. unfold advance_fact in MEMBER, KNOWN.
    rewrite_prj3 @activate_fields in MEMBER. rewrite_prj2 @activate_fields in KNOWN.
    cbn [known] in KNOWN. rewrite destinations_add in KNOWN. destruct KNOWN as [(-> & ->) | KNOWN].
    + eapply activate_installed; [exact READY | exact MEMBER].
    + eapply installed_grows; [exact GROWS | ]. eapply ACTIVE; [exact MEMBER | exact KNOWN].
Qed.

Theorem step_complete (state : BinaryDemand.State) (state' : BinaryDemand.State)
  (CORRECT : complete state)
  (NEEDS : forall head, L.In (Need head) state.(pending) -> inside head = true)
  (FACTS : forall head, forall q, L.In (Fact head q) state.(pending) -> inside head = true /\ target q = true)
  (STEP : step oracle inside target state = inl state')
  : complete state'.
Proof.
  unfold step in STEP. destruct state.(pending) as [ | [head | head q] items] eqn: PENDING; [discriminate | | ].
  - destruct (HSet.mem head state.(requested)) eqn: KNOWN.
    + injection STEP as <-. eapply popped_complete with (item := Need head); [exact CORRECT | exact PENDING | ].
      now rewrite HSet.mem_spec in KNOWN.
    + destruct (inside head) eqn: INSIDE.
      * injection STEP as <-. now eapply need_complete.
      * exfalso. assert (INSIDE' : inside head = true).
        { eapply NEEDS. now left. }
        congruence.
  - destruct (NSet.mem q (known_row state.(known) head)) eqn: KNOWN.
    + injection STEP as <-. eapply popped_complete with (item := Fact head q); [exact CORRECT | exact PENDING | ].
      now rewrite NSet.mem_spec in KNOWN.
    + destruct (inside head && target q) eqn: INSIDE.
      * injection STEP as <-. now eapply fact_complete.
      * exfalso. assert (MEMBER : L.In (Fact head q) (Fact head q :: items)) by now left.
        obtain [IN TARGET] with MEMBER by FACTS. rewrite IN, TARGET in INSIDE. discriminate.
Qed.

Corollary final_requested (state : BinaryDemand.State) (head : Head)
  (EMPTY : state.(pending) = [])
  (AVAILABLE : available state (Need head))
  : L.In head (HSet.elements state.(requested)).
Proof.
  destruct AVAILABLE as [MEMBER | MEMBER]; [exact MEMBER | ]. rewrite EMPTY in MEMBER. contradiction.
Qed.

Corollary final_known (state : BinaryDemand.State) (head : Head) (q : Q)
  (EMPTY : state.(pending) = [])
  (AVAILABLE : available state (Fact head q))
  : L.In q (destinations state.(known) head).
Proof.
  destruct AVAILABLE as [MEMBER | MEMBER]; [exact MEMBER | ]. rewrite EMPTY in MEMBER. contradiction.
Qed.

Theorem final_complete (state : BinaryDemand.State)
  (CORRECT : complete state)
  (EMPTY : state.(pending) = [])
  : forall head, forall q, answers oracle head q -> L.In head (HSet.elements state.(requested)) -> L.In q (destinations state.(known) head).
Proof.
  destruct CORRECT as [ROOTS INSTALLED WAIT CALL JOIN ACTIVE].
  intros head q ANSWER. induction ANSWER; intros REQUESTED.
  - obtain INST with REQUESTED RULE by INSTALLED. inv INST. now eapply final_known.
  - obtain INST with REQUESTED RULE by INSTALLED. inv INST.
    assert (CHILD : L.In head' (HSet.elements state.(requested))) by now eapply final_requested.
    assert (KNOWN : L.In q (destinations state.(known) head')) by now eapply IHANSWER.
    eapply final_known; [exact EMPTY | ]. eapply JOIN; [exact WAITING | exact KNOWN].
  - obtain INST with REQUESTED RULE by INSTALLED. inv INST.
    assert (CHILD : L.In head' (HSet.elements state.(requested))) by now eapply final_requested.
    assert (KNOWN : L.In q (destinations state.(known) head')) by now eapply IHANSWER1.
    obtain INST with CALLING KNOWN by ACTIVE. inv INST.
    assert (CHILD' : L.In (q, Y) (HSet.elements state.(requested))) by now eapply final_requested.
    assert (KNOWN' : L.In q' (destinations state.(known) (q, Y))) by now eapply IHANSWER2.
    eapply final_known; [exact EMPTY | ]. eapply JOIN; [exact WAITING | exact KNOWN'].
Qed.

Corollary final_root_complete (state : BinaryDemand.State) (head : Head) (q : Q)
  (CORRECT : complete state)
  (EMPTY : state.(pending) = [])
  (ROOT : L.In head roots)
  (ANSWER : answers oracle head q)
  : L.In q (destinations state.(known) head).
Proof.
  eapply final_complete; [exact CORRECT | exact EMPTY | exact ANSWER | ].
  eapply final_requested; [exact EMPTY | ]. destruct CORRECT. now eapply ROOTS.
Qed.

Hypothesis BOUNDED : forall head, inside head = true -> forall rho, L.In rho (oracle head) -> bounded_instruction inside target rho.
Hypothesis ROOTS : forall head, L.In head roots -> inside head = true.

Theorem solve_complete (head : Head) (q : Q)
  (NORMAL : unit -> SN.hasSN (SN.step_relation (step oracle inside target)))
  (ROOT : L.In head roots)
  (ANSWER : answers oracle head q)
  : L.In q (destinations (solve oracle inside target roots NORMAL) head).
Proof.
  unfold solve.
  pose proof (SN.run_sound (step oracle inside target) (initial roots) (SN.sn_intro_generator 30 (fun state => NORMAL tt state) (initial roots))) as EVALUATES.
  assert (SOUND : BinarySound.sound oracle inside (initial roots)) by now eapply BinarySound.initial_sound.
  assert (COMPLETE : complete (initial roots)) by eapply initial_complete.
  revert SOUND COMPLETE. induction EVALUATES as [state result STOP | state state' result STEP EVALUATES IH]; intros SOUND COMPLETE.
  - unfold step in STOP. destruct state.(pending) as [ | [head' | head' q'] items] eqn: PENDING.
    + injection STOP as <-. eapply final_root_complete; [exact COMPLETE | exact PENDING | exact ROOT | exact ANSWER].
    + des_ifs.
    + des_ifs.
  - eapply IH.
    + eapply BinarySound.step_sound; [exact BOUNDED | exact SOUND | exact STEP].
    + eapply step_complete; [exact COMPLETE | | | exact STEP].
      * intros head' MEMBER. eapply BinarySound.pending_need_inside; [exact SOUND | exact MEMBER].
      * intros head' q' MEMBER. eapply BinarySound.pending_fact_inside_target; [exact BOUNDED | exact SOUND | exact MEMBER].
Qed.

Theorem solve_spec (head : Head) (q : Q)
  (NORMAL : unit -> SN.hasSN (SN.step_relation (step oracle inside target)))
  (ROOT : L.In head roots)
  : L.In q (destinations (solve oracle inside target roots NORMAL) head) <-> answers oracle head q.
Proof.
  split.
  - intros MEMBER. eapply BinarySound.solve_sound; [exact BOUNDED | exact ROOTS | exact MEMBER].
  - intros ANSWER. eapply solve_complete; [exact ROOT | exact ANSWER].
Qed.

End COMPLETE.
End BinaryComplete.

Module BinarySummaryDigraph.
Import Pushdown.
Import BinaryTrie.

Section SOLVER.

#[local] Abbreviation Head := (N * N)%type.
Variable head_rules : list (rule N N).
Variable summary : Head -> list N.

Definition source_set : HSet.t :=
  HSet.from_list (map rule_source head_rules).

Definition keep (head : Head) : bool :=
  HSet.mem head source_set.

Definition head_domain : list Head :=
  HSet.elements source_set.

Definition add_rule (rows : HMap.t (list (rule N N))) (rho : rule N N) : HMap.t (list (rule N N)) :=
  HMap.insert (rule_source rho) (rho :: maybe [] id (HMap.lookup (rule_source rho) rows)) rows.

Definition rule_rows : HMap.t (list (rule N N)) :=
  L.fold_left add_rule head_rules HMap.empty.

Lemma add_rule_spec (rows : HMap.t (list (rule N N))) (rho : rule N N) (head : Head) (rho' : rule N N)
  : L.In rho' (maybe [] id (HMap.lookup head (add_rule rows rho))) <-> ((rho' = rho /\ rule_source rho = head) \/ L.In rho' (maybe [] id (HMap.lookup head rows))).
Proof.
  unfold add_rule. destruct (pair_hasEqdec N.eq_dec N.eq_dec head (rule_source rho)) as [-> | NE].
  - rewrite HMap.lookup_insert_eq. simpl. intuition congruence.
  - rewrite HMap.lookup_insert_ne by exact NE. intuition congruence.
Qed.

Lemma fold_rule_spec (rhos : list (rule N N)) (rows : HMap.t (list (rule N N))) (head : Head) (rho : rule N N)
  : L.In rho (maybe [] id (HMap.lookup head (L.fold_left add_rule rhos rows))) <-> ((L.In rho rhos /\ rule_source rho = head) \/ L.In rho (maybe [] id (HMap.lookup head rows))).
Proof.
  revert rows. induction rhos as [ | rho' rhos IH]; intros rows; simpl; [tauto | ].
  rewrite IH, add_rule_spec. intuition congruence.
Qed.

Definition expand_destinations (sources : HSet.t) (summary : Head -> list N) (rho : rule N N) : list Head :=
  match rho with
  | Pop _ _ _ => []
  | Replace q X q' Y => if HSet.mem (q', Y) sources then [(q', Y)] else []
  | Push q X q' Y Y' =>
    (if HSet.mem (q', Y) sources then [(q', Y)] else []) ++ L.mapMaybe (fun q'' => if HSet.mem (q'', Y') sources then Some (q'', Y') else None) (summary (q', Y))
  end.

Definition next_with (sources : HSet.t) (summary : Head -> list N) (rows : HMap.t (list (rule N N))) : Head -> list Head :=
  fun head => L.flat_map (expand_destinations sources summary) (maybe [] id (HMap.lookup head rows)).

Definition head_next : Head -> list Head :=
  next_with source_set summary rule_rows.

Definition graph : list Head * (Head -> list Head) :=
  let sources := source_set in
  (HSet.elements sources, next_with sources summary rule_rows).

Corollary graph_unfold
  : graph = (head_domain, head_next).
Proof.
  reflexivity.
Qed.

Definition head_bad (initial : Head) : (Head -> bool) -> option Head :=
  let graph' := graph in
  BinaryFiniteDigraph.bad (initial :: fst graph') (snd graph') initial.

Definition head_cycle : option Head :=
  let graph' := graph in
  BinaryFiniteDigraph.cycle (fst graph') (snd graph') (fst graph').

Variable rules : list (rule N N).
Hypothesis HEAD_RULES : forall rho, L.In rho head_rules <-> (L.In rho rules /\ match rho with Pop _ _ _ => False | _ => True end).
Hypothesis SUMMARY : forall q, forall X, forall q', forall Y, forall Y', L.In (Push q X q' Y Y') rules -> forall q'', L.In q'' (summary (q', Y)) <-> pops rules q' Y q''.

Lemma head_step_source (head : Head) (head' : Head)
  (STEP : head_step rules head head')
  : keep head = true.
Proof.
  unfold keep, source_set. rewrite HSet.mem_spec, HSet.from_list_spec, L.in_map_iff.
  destruct STEP.
  - exists (Replace q X q' Y). split; [reflexivity | ]. rewrite HEAD_RULES. now split.
  - exists (Push q X q' Y Y'). split; [reflexivity | ]. rewrite HEAD_RULES. now split.
  - exists (Push q X q' Y Y'). split; [reflexivity | ]. rewrite HEAD_RULES. now split.
Qed.

Corollary rule_rows_spec (head : Head) (rho : rule N N)
  : L.In rho (maybe [] id (HMap.lookup head rule_rows)) <-> (L.In rho head_rules /\ rule_source rho = head).
Proof.
  unfold rule_rows. rewrite fold_rule_spec, HMap.lookup_empty. simpl. tauto.
Qed.

Lemma head_next_spec (head : Head) (head' : Head)
  : L.In head' (head_next head) <-> RelationSinks.restricted (head_step rules) keep head head'.
Proof.
  unfold head_next, next_with. rewrite L.in_flat_map. split.
  - intros (rho & RULE & MEMBER). rewrite rule_rows_spec in RULE. destruct RULE as [RULE <-].
    rewrite HEAD_RULES in RULE. destruct RULE as [RULE NONPOP].
    destruct rho as [q X q' | q X q' Y | q X q' Y Y']; cbn [expand_destinations] in MEMBER; [contradiction | | ].
    + destruct (HSet.mem (q', Y) source_set) eqn: KEPT; [ | contradiction].
      destruct MEMBER as [<- | []]. econs; [now eapply head_replace | exact KEPT].
    + rewrite L.in_app_iff, L.in_mapMaybe_iff in MEMBER. destruct MEMBER as [MEMBER | (q'' & POP & EQ)].
      * destruct (HSet.mem (q', Y) source_set) eqn: KEPT; [ | contradiction].
        destruct MEMBER as [<- | []]. econs; [ | exact KEPT].
        eapply head_push_first. exact RULE.
      * destruct (HSet.mem (q'', Y') source_set) eqn: KEPT; [ | discriminate]. injection EQ as <-.
        econs; [ | exact KEPT]. eapply head_push_second; [exact RULE | ].
        eapply SUMMARY; [exact RULE | exact POP].
  - intros [STEP KEPT]. destruct STEP.
    + exists (Replace q X q' Y). split.
      * rewrite rule_rows_spec, HEAD_RULES. now split.
      * cbn [expand_destinations]. unfold keep in KEPT. rewrite KEPT. now left.
    + exists (Push q X q' Y Y'). split.
      * rewrite rule_rows_spec, HEAD_RULES. now split.
      * cbn [expand_destinations]. unfold keep in KEPT. rewrite KEPT. now left.
    + exists (Push q X q' Y Y'). split.
      * rewrite rule_rows_spec, HEAD_RULES. now split.
      * cbn [expand_destinations]. rewrite L.in_app_iff, L.in_mapMaybe_iff. right. exists q''. split.
        { eapply SUMMARY; [exact RULE | exact POP]. }
        unfold keep in KEPT. now rewrite KEPT.
Qed.

Lemma head_next_inside (head : Head) (head' : Head)
  (NEXT : L.In head' (head_next head))
  : L.In head' head_domain.
Proof.
  rewrite head_next_spec in NEXT. destruct NEXT as [STEP KEPT].
  unfold keep in KEPT. now rewrite HSet.mem_spec in KEPT.
Qed.

Lemma head_bad_some (initial : Head) (frozen : Head -> bool) (head : Head)
  (FOUND : head_bad initial frozen = Some head)
  : frozen head = true /\ rtc (head_step rules) initial head /\ positive_steps (head_step rules) head head.
Proof.
  change (BinaryFiniteDigraph.bad (initial :: head_domain) head_next initial frozen = Some head) in FOUND.
  obtain (FROZEN & REACHED & LOOP) with FOUND by BinaryFiniteDigraph.bad_some.
  - now left.
  - intros head' head'' STEP. right. eapply head_next_inside. exact STEP.
  - splits; [exact FROZEN | | ].
    + eapply rtc_map with (f := id); [ | exact REACHED].
      intros head' head'' STEP. unfold SuccessorDigraph.edge in STEP. rewrite head_next_spec in STEP. destruct STEP as [STEP KEPT]. exact STEP.
    + eapply positive_steps_map with (f := id); [ | exact LOOP].
      intros head' head'' STEP. unfold SuccessorDigraph.edge in STEP. rewrite head_next_spec in STEP. destruct STEP as [STEP KEPT]. exact STEP.
Qed.

Lemma head_bad_none_reachable_sn (initial : Head) (frozen : Head -> bool) (head : Head)
  (CLOSED : forall head', forall head'', frozen head' = true -> head_step rules head' head'' -> frozen head'' = true)
  (NONE : head_bad initial frozen = None)
  (REACHED : rtc (head_step rules) initial head)
  (FROZEN : frozen head = true)
  : SN.sn (head_step rules) head.
Proof.
  destruct (keep head) eqn: KEPT.
  - eapply RelationSinks.sn_original with (keep := keep); [eapply head_step_source | ].
    eapply SN.subrelation_sn with (R' := fun head' => fun head'' => L.In head'' (head_next head')).
    + intros head' head'' STEP. now rewrite head_next_spec.
    + eapply @BinaryFiniteDigraph.bad_none_reachable_sn with (domain := initial :: head_domain) (initial := initial) (frozen := frozen).
      * now left.
      * intros head' head'' STEP. right. eapply head_next_inside. exact STEP.
      * intros head' head'' FROZEN' STEP. unfold SuccessorDigraph.edge in STEP. rewrite head_next_spec in STEP. destruct STEP as [STEP KEPT'].
        eapply CLOSED; [exact FROZEN' | exact STEP].
      * exact NONE.
      * assert (RESTRICTED : rtc (RelationSinks.restricted (head_step rules) keep) initial head).
        { eapply RelationSinks.reaches_restricted; [eapply head_step_source | exact REACHED | exact KEPT]. }
        eapply rtc_map with (f := id); [ | exact RESTRICTED].
        intros head' head'' STEP. unfold SuccessorDigraph.edge. now rewrite head_next_spec.
      * exact FROZEN.
  - econs. intros head' STEP. obtain KEPT' with STEP by head_step_source. congruence.
Defined.

Lemma head_bad_none_initial_sn (q : N) (X : N)
  (NONE : head_bad (q, X) (fun _ => true) = None)
  : SN.sn (Pushdown.step rules) (q, [X]).
Proof.
  eapply reachable_heads_sn. intros q' X' omega REACHED.
  eapply head_bad_none_reachable_sn with (initial := (q, X)) (frozen := fun _ => true).
  - intros head head' FROZEN STEP. reflexivity.
  - exact NONE.
  - rewrite head_reachable_iff. now exists omega.
  - reflexivity.
Defined.

Lemma head_bad_some_initial_forever (q : N) (X : N) (head : N * N)
  (FOUND : head_bad (q, X) (fun _ => true) = Some head)
  : SN.forever (Pushdown.step rules) (q, [X]).
Proof.
  obtain (FROZEN & REACHED & LOOP) with FOUND by head_bad_some.
  destruct head as [q' X']. rewrite head_reachable_iff in REACHED.
  destruct REACHED as (omega & REACHED).
  eapply reachable_head_cycle_forever with (head := (q', X')) (omega := omega); [exact REACHED | exact LOOP].
Qed.

Theorem head_bad_initial_sn_iff (q : N) (X : N)
  : head_bad (q, X) (fun _ => true) = None <-> SN.sn (Pushdown.step rules) (q, [X]).
Proof.
  split; [eapply head_bad_none_initial_sn | ]. intros NORMAL'.
  destruct (head_bad (q, X) (fun _ => true)) as [head | ] eqn: FOUND; [ | reflexivity].
  exfalso. eapply SN.sn_not_forever; [exact NORMAL' | ].
  eapply head_bad_some_initial_forever. exact FOUND.
Qed.

Theorem head_bad_initial_forever_iff (q : N) (X : N)
  : (exists head, head_bad (q, X) (fun _ => true) = Some head) <-> SN.forever (Pushdown.step rules) (q, [X]).
Proof.
  split.
  - intros (head & FOUND). eapply head_bad_some_initial_forever. exact FOUND.
  - intros INFINITE. destruct (head_bad (q, X) (fun _ => true)) as [head | ] eqn: FOUND; [now exists head | ].
    exfalso. eapply SN.sn_not_forever; [ | exact INFINITE].
    eapply head_bad_none_initial_sn. exact FOUND.
Qed.

Lemma head_cycle_some (head : Head)
  (FOUND : head_cycle = Some head)
  : positive_steps (head_step rules) head head.
Proof.
  change (BinaryFiniteDigraph.cycle head_domain head_next head_domain = Some head) in FOUND.
  assert (LOOP : positive_steps (fun head' => fun head'' => L.In head'' (head_next head')) head head).
  { eapply @BinaryFiniteDigraphGlobal.cycle_some with (domain := head_domain) (next := head_next); [eapply head_next_inside | exact FOUND]. }
  eapply positive_steps_map with (f := id); [ | exact LOOP].
  intros head' head'' STEP. rewrite head_next_spec in STEP. destruct STEP as [STEP KEPT]. exact STEP.
Qed.

Lemma head_cycle_none_hasSN
  (NONE : head_cycle = None)
  : SN.hasSN (head_step rules).
Proof.
  intros head. eapply RelationSinks.sn_original with (keep := keep); [eapply head_step_source | ].
  eapply SN.subrelation_sn with (R' := fun head' => fun head'' => L.In head'' (head_next head')).
  - intros head' head'' STEP. now rewrite head_next_spec.
  - eapply @BinaryFiniteDigraphGlobal.cycle_none_sn with (domain := head_domain).
    + eapply head_next_inside.
    + exact NONE.
Defined.

Theorem head_cycle_none_iff
  : head_cycle = None <-> SN.hasSN (head_step rules).
Proof.
  split; [eapply head_cycle_none_hasSN | ]. intros NORMAL'.
  destruct head_cycle as [head | ] eqn: FOUND; [ | reflexivity].
  exfalso. eapply SN.positive_steps_irrefl with (x := head); [eapply NORMAL' | ]. eapply head_cycle_some. exact FOUND.
Qed.

End SOLVER.

End BinarySummaryDigraph.

Module BinaryPushdown.
Import Pushdown.
#[local] Abbreviation Head := (N * N)%type.
Section SOLVER.
Variable head_rules : list (rule N N).
Variable oracle : Head -> list (DemandPop.instruction N N).
Variable inside : Head -> bool.
Variable target : N -> bool.
Variable NORMAL : unit -> SN.hasSN (SN.step_relation (BinaryDemand.step oracle inside target)).

Definition table : BinaryTrie.HMap.t BinaryTrie.NSet.t :=
  BinaryDemand.solve oracle inside target (DemandPushdown.roots head_rules) NORMAL.

Definition head_bad : Head -> (Head -> bool) -> option Head :=
  BinarySummaryDigraph.head_bad head_rules (BinaryDemand.destinations table).

Definition head_cycle : option Head :=
  BinarySummaryDigraph.head_cycle head_rules (BinaryDemand.destinations table).

Variable rules : list (rule N N).
Hypothesis HEAD_RULES : forall rho, L.In rho head_rules <-> (L.In rho rules /\ match rho with Pop _ _ _ => False | _ => True end).
Hypothesis ORACLE : forall head, forall rho, L.In rho (oracle head) <-> L.In (DemandCorrespondence.rule_of_instruction head rho) rules.
Hypothesis BOUNDED : forall head, inside head = true -> forall rho, L.In rho (oracle head) -> DemandFacts.bounded_instruction inside target rho.
Hypothesis ROOTS : forall head, L.In head (DemandPushdown.roots head_rules) -> inside head = true.

Lemma table_spec (q : N) (X : N) (q' : N)
  (ROOT : L.In (q, X) (DemandPushdown.roots head_rules))
  : L.In q' (BinaryDemand.destinations table (q, X)) <-> pops rules q X q'.
Proof.
  unfold table. rewrite BinaryComplete.solve_spec; [ | exact BOUNDED | exact ROOTS | exact ROOT].
  eapply DemandCorrespondence.answers_iff. exact ORACLE.
Qed.

Corollary summary_spec (q : N) (X : N) (q' : N) (Y : N) (Y' : N)
  (RULE : L.In (Push q X q' Y Y') rules)
  : forall q'', L.In q'' (BinaryDemand.destinations table (q', Y)) <-> pops rules q' Y q''.
Proof.
  intros q''. eapply table_spec. eapply DemandPushdown.root_push; [exact HEAD_RULES | exact RULE].
Qed.

Corollary head_bad_some (initial : Head) (frozen : Head -> bool) (head : Head)
  (FOUND : head_bad initial frozen = Some head)
  : frozen head = true /\ rtc (head_step rules) initial head /\ positive_steps (head_step rules) head head.
Proof.
  eapply BinarySummaryDigraph.head_bad_some; [exact HEAD_RULES | eapply summary_spec | exact FOUND].
Qed.

Corollary head_bad_none_reachable_sn (initial : Head) (frozen : Head -> bool) (head : Head)
  (CLOSED : forall head', forall head'', frozen head' = true -> head_step rules head' head'' -> frozen head'' = true)
  (NONE : head_bad initial frozen = None)
  (REACHED : rtc (head_step rules) initial head)
  (FROZEN : frozen head = true)
  : SN.sn (head_step rules) head.
Proof.
  eapply BinarySummaryDigraph.head_bad_none_reachable_sn; [exact HEAD_RULES | eapply summary_spec | exact CLOSED | exact NONE | exact REACHED | exact FROZEN].
Defined.

Corollary head_cycle_some (head : Head)
  (FOUND : head_cycle = Some head)
  : positive_steps (head_step rules) head head.
Proof.
  eapply BinarySummaryDigraph.head_cycle_some; [exact HEAD_RULES | eapply summary_spec | exact FOUND].
Qed.

Corollary head_cycle_none_hasSN
  (NONE : head_cycle = None)
  : SN.hasSN (head_step rules).
Proof.
  eapply BinarySummaryDigraph.head_cycle_none_hasSN; [exact HEAD_RULES | eapply summary_spec | exact NONE].
Defined.

End SOLVER.
End BinaryPushdown.

(** Finite-alphabet completeness for Kleene deduction. The right expression
    supplies a finite automaton of partial derivatives. We bound the left
    expression by the sum of prefixes ending in accepting states, then bound
    that sum by the right expression. Both bounds hold in any Kleene algebra. *)
Module FiniteKleeneCompleteness.

Module KAPartial.

Import Re.

Section DERIVATIVES.

Context {Sigma : Type} {EQ_DEC : hasEqDec Sigma}.

Definition _suffix (e : regex Sigma) : list (regex Sigma) -> list (regex Sigma) :=
  L.map (fun e' => Append e' e).

(** Antimirov partial derivatives keep each alternative as a separate residual. *)
Definition derivative (c : Sigma) : regex Sigma -> list (regex Sigma) :=
  fix go (e : regex Sigma) {struct e} : list (regex Sigma) :=
  match e with
  | Null | Empty => []
  | Char c' => if EQ_DEC c c' then [Empty] else []
  | Union e' e'' => go e' ++ go e''
  | Append e' e'' => _suffix e'' (go e') ++ (if nullable_regex e' then go e'' else [])
  | Star e' => _suffix (Star e') (go e')
  end.

(** A finite list containing every residual reached after at least one letter. *)
Fixpoint support (e : regex Sigma) : list (regex Sigma) :=
  match e with
  | Null | Empty => []
  | Char _ => [Empty]
  | Union e' e'' => support e' ++ support e''
  | Append e' e'' => _suffix e'' (support e') ++ support e''
  | Star e' => _suffix (Star e') (support e')
  end.

Lemma derivative_in_support (c : Sigma) (e : regex Sigma) (e' : regex Sigma)
  (IN : L.In e' (derivative c e))
  : L.In e' (support e).
Proof.
  revert e' IN. induction e as [ | | c' | e IH e' IH' | e IH e' IH' | e IH]; simpl; intros e'' IN.
  - exact IN.
  - exact IN.
  - destruct (EQ_DEC c c'); [exact IN | contradiction].
  - rewrite L.in_app_iff in IN |- *. destruct IN; auto.
  - rewrite L.in_app_iff in IN |- *. destruct IN as [IN | IN].
    + left. eapply L.incl_map; [exact IH | exact IN].
    + destruct (nullable_regex e); [ | contradiction]. right. now apply IH'.
  - eapply L.incl_map; [exact IH | exact IN].
Qed.

Lemma support_closed (c : Sigma) (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma)
  (MEMBER : L.In e' (support e))
  (IN : L.In e'' (derivative c e'))
  : L.In e'' (support e).
Proof.
  revert e' e'' MEMBER IN. induction e as [ | | c' | e IH e' IH' | e IH e' IH' | e IH]; simpl; intros e'' e''' MEMBER IN.
  - contradiction.
  - contradiction.
  - destruct MEMBER as [<- | []]. contradiction.
  - rewrite L.in_app_iff in MEMBER |- *. destruct MEMBER as [MEMBER | MEMBER].
    + left. exact (IH e'' e''' MEMBER IN).
    + right. exact (IH' e'' e''' MEMBER IN).
  - rewrite L.in_app_iff in MEMBER |- *. destruct MEMBER as [MEMBER | MEMBER].
    + unfold _suffix in MEMBER. rewrite L.in_map_iff in MEMBER. destruct MEMBER as (e'''' & <- & MEMBER).
      simpl in IN. rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
      * left. eapply L.incl_map; [ | exact IN]. intros e''''' FOUND. exact (IH e'''' e''''' MEMBER FOUND).
      * destruct (nullable_regex e''''); [ | contradiction]. right. exact (derivative_in_support c e' e''' IN).
    + right. exact (IH' e'' e''' MEMBER IN).
  - unfold _suffix in MEMBER. rewrite L.in_map_iff in MEMBER. destruct MEMBER as (e'''' & <- & MEMBER).
    simpl in IN. rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
    + eapply L.incl_map; [ | exact IN]. intros e''''' FOUND. exact (IH e'''' e''''' MEMBER FOUND).
    + destruct (nullable_regex e''''); [ | contradiction]. eapply L.incl_map; [ | exact IN].
      intros e''''' FOUND. now apply derivative_in_support with (c := c).
Qed.

Lemma _derivative_accepts (cs : list Sigma) (e : regex Sigma)
  (ACCEPT : Re.in_regex eq cs e)
  : forall c : Sigma, forall cs' : list Sigma, cs = c :: cs' -> exists e', L.In e' (derivative c e) /\ Re.in_regex eq cs' e'.
Proof.
  induction ACCEPT; intros c'' cs EQ; subst.
  - discriminate.
  - inv EQ. simpl. red in c_corres. subst. destruct (EQ_DEC c' c'); [ | contradiction].
    exists Empty. split; [now left | econs].
  - pose proof (IHACCEPT c'' cs eq_refl) as (e' & IN & MATCH).
    exists e'. split; [ | exact MATCH]. simpl. apply L.in_or_app. now left.
  - pose proof (IHACCEPT c'' cs eq_refl) as (e' & IN & MATCH).
    exists e'. split; [ | exact MATCH]. simpl. apply L.in_or_app. now right.
  - destruct s1 as [ | c s1].
    + simpl in EQ. subst s2. pose proof (IHACCEPT0 c'' cs eq_refl) as (e' & IN & MATCH).
      exists e'. split; [ | exact MATCH]. simpl. apply L.in_or_app. right.
      change (in_regex eq [] e1) in H_in1. rewrite <- nullable_regex_spec in H_in1. now rewrite H_in1.
    + simpl in EQ. injection EQ as -> <-. pose proof (IHACCEPT c'' s1 eq_refl) as (e' & IN & MATCH).
      exists (Append e' e2). split; [ | now econs]. simpl. apply L.in_or_app. left.
      apply L.in_map with (f := fun e'' => Append e'' e2). exact IN.
  - discriminate.
  - destruct s1 as [ | c s1].
    + simpl in EQ. now apply IHACCEPT0.
    + simpl in EQ. injection EQ as -> <-. pose proof (IHACCEPT c'' s1 eq_refl) as (e' & IN & MATCH).
      exists (Append e' (Star e1)). split; [ | now econs]. apply L.in_map with (f := fun e'' => Append e'' (Star e1)). exact IN.
Qed.

End DERIVATIVES.

Section BOUNDS.

Import KleeneAlgebra.

Context {Sigma : Type} {A : Type} {KA : operations A} {SETOID : isSetoid A} {LAWS : Laws KA} (valuation : Sigma -> A).

#[local] Abbreviation denote := (KleeneDeduction.interpret valuation).

Lemma nullable_le (e : regex Sigma)
  (NULLABLE : nullable_regex e = true)
  : le one (denote e).
Proof.
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; simpl in NULLABLE; simpl; try discriminate.
  - apply le_refl.
  - rewrite Bool.orb_true_iff in NULLABLE. destruct NULLABLE as [NULLABLE | NULLABLE].
    + eapply le_trans; [now apply IH | apply le_plus_l].
    + eapply le_trans; [now apply IH' | apply le_plus_r].
  - rewrite Bool.andb_true_iff in NULLABLE. destruct NULLABLE as [NULLABLE NULLABLE'].
    rewrite <- @left_id with (isIdentityElementOf := times_one) (x := one) at 1.
    apply times_mono; [now apply IH | now apply IH'].
  - apply one_le_star.
Qed.

Context {EQ_DEC : hasEqDec Sigma}.

Lemma derivative_le (c : Sigma) (e : regex Sigma) (e' : regex Sigma)
  (IN : L.In e' (derivative c e))
  : le (times (valuation c) (denote e')) (denote e).
Proof.
  revert e' IN. induction e as [ | | c' | e IH e' IH' | e IH e' IH' | e IH]; intros e'' IN; simpl in IN; simpl.
  - contradiction.
  - contradiction.
  - destruct (EQ_DEC c c') as [-> | NE]; [ | contradiction]. destruct IN as [<- | []].
    simpl. rewrite right_id. apply le_refl.
  - rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
    + eapply le_trans; [now apply IH | apply le_plus_l].
    + eapply le_trans; [now apply IH' | apply le_plus_r].
  - rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
    + unfold _suffix in IN. rewrite L.in_map_iff in IN. destruct IN as (e''' & <- & IN).
      simpl. rewrite times_assoc. apply times_mono; [now apply IH | apply le_refl].
    + destruct (nullable_regex e) eqn: NULLABLE; [ | contradiction].
      eapply le_trans; [now apply IH' | ].
      rewrite <- @left_id with (isIdentityElementOf := times_one) (x := denote e') at 1.
      apply times_mono; [now apply nullable_le | apply le_refl].
  - unfold _suffix in IN. rewrite L.in_map_iff in IN. destruct IN as (e''' & <- & IN).
    simpl. rewrite times_assoc. eapply le_trans; [ | apply step_l].
    apply times_mono; [now apply IH | apply le_refl].
Qed.

End BOUNDS.

Lemma derivative_spec {Sigma : Type} {EQ_DEC : hasEqDec Sigma} (c : Sigma) (e : regex Sigma) (cs : list Sigma)
  : Re.in_regex eq (c :: cs) e <-> (exists e', L.In e' (derivative c e) /\ Re.in_regex eq cs e').
Proof.
  split.
  - intros ACCEPT. exact (_derivative_accepts _ _ ACCEPT c cs eq_refl).
  - intros (e' & IN & MATCH). pose proof (derivative_le Char c e e' IN) as LE.
    rewrite !KleeneDeduction.interpret_char in LE.
    rewrite regex_le_iff in LE. apply LE.
    change (Re.in_regex eq ([c] ++ cs) (Append (Char c) e')). econs; [now econs | exact MATCH].
Qed.

End KAPartial.

Module KleenePaths.

Section PATHS.

Import KleeneAlgebra.

Context {A : Type} {SETOID : isSetoid A} {KA : operations A} {LAWS : Laws KA} {Q : Type}.

#[local] Infix "⊑" := le (at level 70).
#[local] Infix "⊕" := plus (at level 50, left associativity).
#[local] Infix "⊗" := times (at level 40, left associativity).

(** Adding k to the permitted intermediate states allows any number of loops at k. *)
Definition extend (C : Q -> Q -> A) (k : Q) (i : Q) (j : Q) : A :=
  C i j ⊕ ((C i k ⊗ star (C k k)) ⊗ C k j).

Definition paths (w : Q -> Q -> A) : list Q -> Q -> Q -> A :=
  fix go (ks : list Q) (i : Q) (j : Q) {struct ks} : A :=
  match ks with
  | [] => w i j
  | k :: ks' => extend (go ks') k i j
  end.

Lemma paths_base (w : Q -> Q -> A) (ks : list Q) (i : Q) (j : Q)
  : w i j ⊑ paths w ks i j.
Proof.
  induction ks as [ | k ks IH]; simpl; [apply le_refl | ].
  etransitivity; [exact IH | apply le_plus_l].
Qed.

Corollary _left_bound (x : A) (x' : A) (x'' : A)
  (LE : x' ⊑ x'')
  : x ⊗ x' ⊑ x ⊗ x''.
Proof.
  apply times_mono; [apply le_refl | exact LE].
Qed.

Corollary _right_bound (x : A) (x' : A) (x'' : A)
  (LE : x ⊑ x')
  : x ⊗ x'' ⊑ x' ⊗ x''.
Proof.
  apply times_mono; [exact LE | apply le_refl].
Qed.

(** An upper bound preserved by each edge is preserved by every path expression. *)
Lemma paths_col (w : Q -> Q -> A) (f : Q -> A) (ks : list Q)
  (STEP : forall i : Q, forall j : Q, w i j ⊗ f j ⊑ f i)
  : forall i : Q, forall j : Q, paths w ks i j ⊗ f j ⊑ f i.
Proof.
  induction ks as [ | k ks IH]; intros i j; [apply STEP | ].
  simpl. unfold extend. rewrite right_distr. apply plus_le; [apply IH | ].
  rewrite <- !times_assoc. etransitivity; [ | apply IH with (j := k)].
  apply _left_bound. etransitivity.
  - apply _left_bound. apply IH.
  - apply induct_l. apply IH.
Qed.

Lemma _prefix_star (x : A) (x' : A)
  : x ⊑ x ⊗ star x'.
Proof.
  rewrite <- @right_id with (isIdentityElementOf := times_one) (x := x) at 1.
  apply _left_bound. apply one_le_star.
Qed.

Lemma _suffix_star (x : A) (x' : A)
  : x' ⊑ star x ⊗ x'.
Proof.
  rewrite <- @left_id with (isIdentityElementOf := times_one) (x := x') at 1.
  apply _right_bound. apply one_le_star.
Qed.

Lemma _extend_enter (C : Q -> Q -> A) (k : Q) (i : Q)
  : extend C k i k ⊑ C i k ⊗ star (C k k).
Proof.
  unfold extend. apply plus_le; [apply _prefix_star | ].
  rewrite <- times_assoc. apply _left_bound. apply step_r.
Qed.

Lemma _extend_exit (C : Q -> Q -> A) (k : Q) (j : Q)
  : extend C k k j ⊑ star (C k k) ⊗ C k j.
Proof.
  unfold extend. apply plus_le; [apply _suffix_star | ].
  apply _right_bound. apply step_l.
Qed.

Lemma _star_contract (x : A) (x' : A) (x'' : A)
  : (x ⊗ star x') ⊗ (star x' ⊗ x'') ⊑ (x ⊗ star x') ⊗ x''.
Proof.
  rewrite times_assoc. apply _right_bound.
  rewrite <- times_assoc. apply _left_bound. apply star_times_le.
Qed.

Lemma _extend_previous (C : Q -> Q -> A) (k : Q) (q : Q)
  (VIA : forall i : Q, forall j : Q, C i q ⊗ C q j ⊑ C i j)
  : forall i : Q, forall j : Q, C i q ⊗ extend C k q j ⊑ extend C k i j.
Proof.
  intros i j. unfold extend. rewrite left_distr. apply plus_le.
  - etransitivity; [apply VIA | apply le_plus_l].
  - etransitivity; [ | apply le_plus_r]. rewrite !times_assoc.
    apply _right_bound. apply _right_bound. apply VIA.
Qed.

Theorem paths_via (w : Q -> Q -> A) (ks : list Q) (i : Q) (k : Q) (j : Q)
  (IN : L.In k ks)
  : paths w ks i k ⊗ paths w ks k j ⊑ paths w ks i j.
Proof.
  revert i j IN. induction ks as [ | q ks IH]; intros i j IN; [contradiction | ].
  destruct IN as [<- | IN]; simpl.
  - etransitivity.
    + apply times_mono; [apply _extend_enter | apply _extend_exit].
    + etransitivity; [apply _star_contract | apply le_plus_r].
  - assert (VIA : forall i : Q, forall j : Q, paths w ks i k ⊗ paths w ks k j ⊑ paths w ks i j).
    { intros i' j'. now apply IH. }
    unfold extend at 1. rewrite right_distr. apply plus_le.
    + apply _extend_previous. exact VIA.
    + rewrite <- times_assoc. etransitivity; [ | apply le_plus_r].
      etransitivity; [ | apply _star_contract]. apply _left_bound.
      etransitivity; [ | apply _extend_exit]. apply _extend_previous. exact VIA.
Qed.

Definition sum (f : Q -> A) : list Q -> A :=
  L.fold_right (fun q => fun x => f q ⊕ x) zero.

Lemma le_sum (f : Q -> A) (qs : list Q) (q : Q)
  (IN : L.In q qs)
  : f q ⊑ sum f qs.
Proof.
  induction qs as [ | q' qs IH]; [contradiction | ]. destruct IN as [<- | IN].
  - apply le_plus_l.
  - etransitivity; [now apply IH | apply le_plus_r].
Qed.

Lemma sum_le (f : Q -> A) (qs : list Q) (x : A)
  (BOUND : forall q : Q, L.In q qs -> f q ⊑ x)
  : sum f qs ⊑ x.
Proof.
  induction qs as [ | q qs IH]; [apply zero_le | ]. apply plus_le.
  - apply BOUND. now left.
  - apply IH. intros q' IN. apply BOUND. now right.
Qed.

Lemma times_sum (x : A) (f : Q -> A) (qs : list Q)
  : x ⊗ sum f qs == sum (fun q => x ⊗ f q) qs.
Proof.
  induction qs as [ | q qs IH]; [apply right_ann | ].
  cbn [sum L.fold_right] in *. now rewrite left_distr, IH.
Qed.

Lemma sum_times (f : Q -> A) (qs : list Q) (x : A)
  : sum f qs ⊗ x == sum (fun q => f q ⊗ x) qs.
Proof.
  induction qs as [ | q qs IH]; [apply left_ann | ].
  cbn [sum L.fold_right] in *. now rewrite right_distr, IH.
Qed.

End PATHS.

End KleenePaths.

Module KleeneImage.

Section IMAGE.

Context {Sigma : Type} {Q : Type} {EQ_DEC : hasEqDec Q}.
Variable states : list Q.
Variable delta : Q -> Sigma -> Q.

(** For star, close the initial states under one execution of the body. *)
Fixpoint post (e : regex Sigma) (qs : list Q) {struct e} : list Q :=
  match e with
  | Re.Null => []
  | Re.Empty => qs
  | Re.Char c => L.map (fun q => delta q c) qs
  | Re.Union e' e'' => post e' qs ++ post e'' qs
  | Re.Append e' e'' => post e'' (post e' qs)
  | Re.Star e' => X.finite_closure states (fun q => post e' [q]) qs
  end.

Hypothesis CLOSED : forall q : Q, forall c : Sigma, L.In q states -> L.In (delta q c) states.

Lemma post_valid (e : regex Sigma) (qs : list Q)
  (INSIDE : L.incl qs states)
  : L.incl (post e qs) states.
Proof.
  revert qs INSIDE. induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; intros qs INSIDE q IN; simpl in IN.
  - contradiction.
  - now apply INSIDE.
  - rewrite L.in_map_iff in IN. destruct IN as (q' & <- & IN). apply CLOSED. now apply INSIDE.
  - rewrite L.in_app_iff in IN. destruct IN as [IN | IN]; [exact (IH qs INSIDE q IN) | exact (IH' qs INSIDE q IN)].
  - exact (IH' (post e qs) (IH qs INSIDE) q IN).
  - eapply finite_closure_in_universe. exact IN.
Qed.

Lemma _star_image (e : regex Sigma) (next : Q -> list Q) (q : Q) (q' : Q)
  (NEXT : forall q : Q, forall q' : Q, L.In q states -> (L.In q' (next q) <-> (exists cs, Re.in_regex eq cs e /\ L.fold_left delta cs q = q')))
  (IN : L.In q states)
  : rtc (fun x => fun y => L.In y (next x) /\ L.In y states) q q' <-> (exists cs, Re.in_regex eq cs (Re.Star e) /\ L.fold_left delta cs q = q').
Proof.
  split.
  - intros PATH. induction PATH as [ | q' q'' INIT IH (EDGE & IN')].
    + exists []. split; [econs | reflexivity].
    + destruct IH as (cs & MATCH & <-).
      assert (INSIDE : L.In (L.fold_left delta cs q) states) by now apply fold_left_closed.
      rewrite NEXT in EDGE by exact INSIDE. destruct EDGE as (cs' & MATCH' & <-).
      exists (cs ++ cs'). split; [ | apply L.fold_left_app].
      apply in_regex_star_append; [exact MATCH | now apply star_intro1].
  - intros (cs & MATCH & <-). remember (Re.Star e) as r eqn: EQ in MATCH.
    revert q IN. induction MATCH; inv EQ; intros q IN.
    + econs 1.
    + rewrite L.fold_left_app. eapply rtc_cons with (y := L.fold_left delta s1 q).
      * split; [ | now apply fold_left_closed]. rewrite NEXT by exact IN. now exists s1.
      * apply IHMATCH0; [reflexivity | now apply fold_left_closed].
Qed.

Theorem post_spec (e : regex Sigma) (qs : list Q) (q' : Q)
  (INSIDE : L.incl qs states)
  : L.In q' (post e qs) <-> (exists q, exists cs, L.In q qs /\ Re.in_regex eq cs e /\ L.fold_left delta cs q = q').
Proof.
  revert qs q' INSIDE. induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; intros qs q' INSIDE; simpl.
  - split; [contradiction | ]. intros (q & cs & IN & MATCH & RUN). inv MATCH.
  - split.
    + intros IN. exists q', []. splits; [exact IN | econs | reflexivity].
    + intros (q & cs & IN & MATCH & <-). inv MATCH. exact IN.
  - rewrite L.in_map_iff. split.
    + intros (q & <- & IN). exists q, [c]. splits; [exact IN | | reflexivity].
      now econs.
    + intros (q & cs & IN & MATCH & <-). inv MATCH. red in c_corres. subst. now exists q.
  - rewrite L.in_app_iff, IH, IH' by exact INSIDE. split.
    + intros [(q & cs & IN & MATCH & RUN) | (q & cs & IN & MATCH & RUN)].
      * exists q, cs. splits; [exact IN | now apply Re.in_Union_l | exact RUN].
      * exists q, cs. splits; [exact IN | now apply Re.in_Union_r | exact RUN].
    + intros (q & cs & IN & MATCH & RUN). rewrite in_regex_union in MATCH.
      destruct MATCH as [MATCH | MATCH]; [left | right]; now exists q, cs.
  - rewrite IH' by now apply post_valid. split.
    + intros (q'' & cs' & MEMBER & MATCH' & RUN). rewrite IH in MEMBER by exact INSIDE.
      destruct MEMBER as (q & cs & IN & MATCH & <-).
      exists q, (cs ++ cs'). splits; [exact IN | now apply Re.in_Append | now rewrite L.fold_left_app].
    + intros (q & cs & IN & MATCH & RUN). rewrite in_regex_append in MATCH.
      destruct MATCH as (cs' & cs'' & -> & MATCH & MATCH'). rewrite L.fold_left_app in RUN.
      exists (L.fold_left delta cs' q), cs''. splits; [ | exact MATCH' | exact RUN].
      rewrite IH by exact INSIDE. now exists q, cs'.
  - assert (NEXT : forall q : Q, forall q'' : Q, L.In q states -> (L.In q'' (post e [q]) <-> (exists cs, Re.in_regex eq cs e /\ L.fold_left delta cs q = q''))).
    { intros q q'' MEMBER. rewrite IH by now intros x [<- | []]. split.
      - intros (x & cs & [<- | []] & MATCH & RUN). now exists cs.
      - intros (cs & MATCH & RUN). exists q, cs. splits; [now left | exact MATCH | exact RUN].
    }
    rewrite finite_closure_spec. split.
    + intros (q & MEMBER & IN & PATH). rewrite _star_image with (e := e) in PATH by assumption.
      destruct PATH as (cs & MATCH & RUN). now exists q, cs.
    + intros (q & cs & IN & MATCH & RUN). assert (MEMBER : L.In q states) by now apply INSIDE.
      exists q. splits; [exact MEMBER | exact IN | ]. rewrite _star_image with (e := e) by assumption.
      now exists cs.
Qed.

End IMAGE.

End KleeneImage.

Module KleenePrefix.

Import KleeneAlgebra.
Import KleenePaths.

Section PREFIX.

Context {Sigma : Type} {Q : Type} {EQ_DEC : hasEqDec Q} (alphabet : list Sigma) (states : list Q) (delta : Q -> Sigma -> Q).
Context {A : Type} {SETOID : isSetoid A} {KA : operations A} {LAWS : Laws KA} (valuation : Sigma -> A).

#[local] Infix "⊑" := le (at level 70).
#[local] Infix "⊗" := times (at level 40, left associativity).

Definition weight (q : Q) (q' : Q) : A :=
  plus (if EQ_DEC q q' then one else zero) (sum (fun c => if EQ_DEC (delta q c) q' then valuation c else zero) alphabet).

Definition prefix (initial : Q) : list Q -> A :=
  sum (paths weight states initial).

Corollary prefix_mono (initial : Q) (qs : list Q) (qs' : list Q)
  (INCL : L.incl qs qs')
  : prefix initial qs ⊑ prefix initial qs'.
Proof.
  apply sum_le. intros q IN. apply le_sum. now apply INCL.
Qed.

Lemma prefix_initial (initial : Q)
  : one ⊑ prefix initial [initial].
Proof.
  etransitivity; [ | apply le_sum with (q := initial)].
  - etransitivity; [ | apply paths_base]. unfold weight.
    destruct (EQ_DEC initial initial); [apply le_plus_l | contradiction].
  - now left.
Qed.

Lemma prefix_letter (initial : Q) (qs : list Q) (qs' : list Q) (c : Sigma)
  (LETTER : L.In c alphabet)
  (VALID : L.incl qs states)
  (NEXT : forall q : Q, L.In q qs -> L.In (delta q c) qs')
  : prefix initial qs ⊗ valuation c ⊑ prefix initial qs'.
Proof.
  unfold prefix. rewrite sum_times. apply sum_le. intros q IN.
  assert (EDGE : valuation c ⊑ weight q (delta q c)).
  { unfold weight. etransitivity; [ | apply le_plus_r].
    pose proof (le_sum (fun c' => if EQ_DEC (delta q c') (delta q c) then valuation c' else zero) alphabet c LETTER) as LE.
    cbn beta in LE. destruct (EQ_DEC (delta q c) (delta q c)); [exact LE | contradiction].
  }
  etransitivity; [ | apply le_sum with (q := delta q c)].
  - etransitivity; [ | apply paths_via with (k := q)].
    + apply times_mono; [apply le_refl | ]. etransitivity; [exact EDGE | apply paths_base].
    + now apply VALID.
  - now apply NEXT.
Qed.

Context (COMPLETE : forall c : Sigma, L.In c alphabet).
Context (CLOSED : forall q : Q, forall c : Sigma, L.In q states -> L.In (delta q c) states).

(** Prefixes ending in qs, followed by a word of e, end in qs'.
    For star, the intermediate set consists of all endpoints after any number of iterations. *)
Lemma prefix_expression (initial : Q) (e : Re.t Sigma) (qs : list Q) (qs' : list Q)
  (VALID : L.incl qs states)
  (TARGET : forall q : Q, forall cs : list Sigma, L.In q qs -> Re.in_regex eq cs e -> L.In (L.fold_left delta cs q) qs')
  : prefix initial qs ⊗ KleeneDeduction.interpret valuation e ⊑ prefix initial qs'.
Proof.
  revert qs qs' VALID TARGET. induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; intros qs qs' VALID TARGET; simpl.
  - rewrite right_ann. apply zero_le.
  - rewrite right_id. apply prefix_mono. intros q IN. exact (TARGET q [] IN (Re.in_Empty eq)).
  - apply prefix_letter; [apply COMPLETE | exact VALID | ]. intros q IN. apply TARGET with (cs := [c]); [exact IN | now econs].
  - rewrite left_distr. apply plus_le.
    + apply IH; [exact VALID | ]. intros q cs IN MATCH. apply TARGET; [exact IN | now apply Re.in_Union_l].
    + apply IH'; [exact VALID | ]. intros q cs IN MATCH. apply TARGET; [exact IN | now apply Re.in_Union_r].
  - set (mid := KleeneImage.post states delta e qs). rewrite times_assoc.
    transitivity (prefix initial mid ⊗ KleeneDeduction.interpret valuation e').
    + apply times_mono; [ | apply le_refl]. apply IH; [exact VALID | ].
      intros q cs IN MATCH. unfold mid. rewrite KleeneImage.post_spec by assumption. now exists q, cs.
    + apply IH'; [now apply KleeneImage.post_valid | ]. intros q cs IN MATCH.
      unfold mid in IN. rewrite KleeneImage.post_spec in IN by assumption. destruct IN as (q' & cs' & IN & MATCH' & <-).
      rewrite <- L.fold_left_app. apply TARGET; [exact IN | now econs].
  - set (mid := KleeneImage.post states delta (Re.Star e) qs).
    transitivity (prefix initial mid).
    + apply star_induction_r.
      * apply prefix_mono. intros q IN. unfold mid. rewrite KleeneImage.post_spec by assumption.
        exists q, []. splits; [exact IN | econs | reflexivity].
      * apply IH; [now apply KleeneImage.post_valid | ]. intros q cs IN MATCH.
        unfold mid in *. rewrite KleeneImage.post_spec in IN |- * by assumption.
        destruct IN as (q' & cs' & IN & MATCH' & <-). exists q', (cs' ++ cs). rewrite L.fold_left_app. splits; auto.
        apply in_regex_star_append; [exact MATCH' | now apply star_intro1].
    + apply prefix_mono. intros q IN. unfold mid in IN. rewrite KleeneImage.post_spec in IN by assumption.
      destruct IN as (q' & cs & IN & MATCH & <-). now apply TARGET.
Qed.

End PREFIX.

End KleenePrefix.

Import KleeneAlgebra.
Import KleenePaths.
Import KleenePrefix.

Section COMPLETENESS.

Context {Sigma : Type} {EQ_DEC : hasEqDec Sigma} (alphabet : list Sigma) (COMPLETE : forall c : Sigma, L.In c alphabet).
Context (target : regex Sigma).

Let universe : list (regex Sigma) :=
  target :: KAPartial.support target.

(** Each state is a list of residuals in the fixed order of the universe. *)
Let states : list (list (regex Sigma)) :=
  [target] :: selections (L.nodup regex_hasEqDec universe).

Definition delta (q : list (regex Sigma)) (c : Sigma) : list (regex Sigma) :=
  FiniteClosure.normalize universe (L.flat_map (KAPartial.derivative c) q).

Corollary delta_valid (q : list (regex Sigma)) (c : Sigma)
  : L.In (delta q c) states.
Proof.
  right. apply selections_filter.
Qed.

Lemma universe_closed (e : regex Sigma) (e' : regex Sigma) (c : Sigma)
  (IN : L.In e universe)
  (STEP : L.In e' (KAPartial.derivative c e))
  : L.In e' universe.
Proof.
  right. destruct IN as [<- | IN].
  - now apply KAPartial.derivative_in_support with (c := c).
  - now apply KAPartial.support_closed with (e' := e) (c := c).
Qed.

Lemma run_accepts (cs : list Sigma) (e : regex Sigma) (q : list (regex Sigma))
  (IN : L.In e universe)
  (MEMBER : L.In e q)
  (MATCH : Re.in_regex eq cs e)
  : L.existsb nullable_regex (L.fold_left delta cs q) = true.
Proof.
  revert e q IN MEMBER MATCH. induction cs as [ | c cs IH]; intros e q IN MEMBER MATCH.
  - rewrite L.existsb_exists. exists e. split; [exact MEMBER | now rewrite nullable_regex_spec].
  - rewrite KAPartial.derivative_spec in MATCH. destruct MATCH as (e' & STEP & MATCH).
    assert (IN' : L.In e' universe) by exact (universe_closed e e' c IN STEP).
    apply IH with (e := e'); [exact IN' | | exact MATCH].
    unfold delta. rewrite FiniteClosure.normalize_spec, L.in_flat_map. split; [exact IN' | now exists e].
Qed.

Context {A : Type} {SETOID : isSetoid A} {KA : operations A} {LAWS : Laws KA} (valuation : Sigma -> A).

#[local] Infix "⊑" := le (at level 70).
#[local] Infix "⊗" := times (at level 40, left associativity).
#[local] Abbreviation denote := (KleeneDeduction.interpret valuation).

Definition residual : list (regex Sigma) -> A :=
  sum denote.

Lemma residual_step (q : list (regex Sigma)) (c : Sigma)
  : valuation c ⊗ residual (delta q c) ⊑ residual q.
Proof.
  unfold residual. rewrite times_sum. apply sum_le. intros e IN.
  unfold delta in IN. rewrite FiniteClosure.normalize_spec, L.in_flat_map in IN.
  destruct IN as (_ & e' & MEMBER & STEP).
  etransitivity; [ | apply le_sum with (q := e')].
  - exact (KAPartial.derivative_le valuation c e' e STEP).
  - exact MEMBER.
Qed.

Lemma residual_weight (q : list (regex Sigma)) (q' : list (regex Sigma))
  : weight alphabet delta valuation q q' ⊗ residual q' ⊑ residual q.
Proof.
  unfold weight. rewrite right_distr. apply plus_le.
  - destruct (Prelude.list_hasEqDec regex_hasEqDec q q') as [-> | NE].
    + rewrite left_id. apply le_refl.
    + rewrite left_ann. apply zero_le.
  - rewrite sum_times. apply sum_le. intros c IN. cbn beta.
    destruct (Prelude.list_hasEqDec regex_hasEqDec (delta q c) q') as [<- | NE]; [apply residual_step | ].
    rewrite left_ann. apply zero_le.
Qed.

Let final_states : list (list (regex Sigma)) :=
  L.filter (L.existsb nullable_regex) states.

Lemma final_bound
  : prefix alphabet states delta valuation [target] final_states ⊑ denote target.
Proof.
  unfold prefix. apply sum_le. intros q IN. unfold final_states in IN.
  rewrite L.filter_In, L.existsb_exists in IN. destruct IN as (_ & e & MEMBER & NULLABLE).
  assert (ACCEPT : one ⊑ residual q).
  { etransitivity; [ | apply le_sum with (q := e)].
    - now apply KAPartial.nullable_le.
    - exact MEMBER.
  }
  rewrite <- @right_id with (isIdentityElementOf := times_one) (x := paths _ _ _ _) at 1.
  etransitivity.
  - apply times_mono; [apply le_refl | exact ACCEPT].
  - eapply le_trans with (x' := residual [target]).
    + apply paths_col. apply residual_weight.
    + unfold residual. simpl. rewrite right_id. apply le_refl.
Qed.

Theorem interpret_inclusion (e : regex Sigma)
  (INCL : forall cs : list Sigma, Re.in_regex eq cs e -> Re.in_regex eq cs target)
  : denote e ⊑ denote target.
Proof.
  assert (CLOSED : forall q : list (regex Sigma), forall c : Sigma, L.In q states -> L.In (delta q c) states).
  { intros q c _. apply delta_valid. }
  etransitivity; [ | apply final_bound].
  rewrite <- @left_id with (isIdentityElementOf := times_one) (x := denote e) at 1.
  transitivity (prefix alphabet states delta valuation [target] [[target]] ⊗ denote e).
  { apply times_mono; [exact (prefix_initial alphabet states delta valuation [target]) | apply le_refl]. }
  eapply @prefix_expression with (LAWS := LAWS) (qs := [[target]]).
  - exact COMPLETE.
  - exact CLOSED.
  - intros q [<- | []]. now left.
  - intros q cs [<- | []] MATCH. unfold final_states. rewrite L.filter_In. split.
    + apply fold_left_closed; [exact CLOSED | now left].
    + apply run_accepts with (e := target); [now left | now left | now apply INCL].
Qed.

End COMPLETENESS.

Module KASyntax.

Section TERM_MODEL.

Import KleeneDeduction.

Context {Sigma : Type}.

#[local, refine]
Instance syn_setoid : isSetoid (regex Sigma) :=
  { eqProp := derivable }.
Proof.
  split; [exact refl | exact sym | exact trans].
Defined.

Lemma syn_laws
  : KleeneAlgebra.Laws (regex_kleene_operations Sigma).
Proof.
  split.
  - intros e e' e'' e''' EQ EQ'. now apply union_congr.
  - intros e e' e'' e''' EQ EQ'. now apply append_congr.
  - exact union_assoc.
  - exact union_comm.
  - exact union_idem.
  - split; [exact union_null_l | exact union_null_r].
  - exact append_assoc.
  - split; [exact append_empty_l | exact append_empty_r].
  - split; [exact append_null_l | exact append_null_r].
  - split; [exact append_union_l | ]. intros e e' e''. apply append_union_r.
  - exact one_le_star.
  - exact step_l.
  - exact step_r.
  - exact induct_l.
  - exact induct_r.
Qed.

End TERM_MODEL.

End KASyntax.

Section FINITE_ALPHABET.

Context {Sigma : Type} {EQ_DEC : hasEqDec Sigma} (alphabet : list Sigma) (COMPLETE : forall c : Sigma, L.In c alphabet).

#[local] Existing Instance KASyntax.syn_setoid.
#[local] Existing Instance KASyntax.syn_laws.

Lemma derivable_inclusion (e : regex Sigma) (e' : regex Sigma)
  (INCL : forall cs : list Sigma, Re.in_regex eq cs e -> Re.in_regex eq cs e')
  : KleeneDeduction.derivable (Re.Union e e') e'.
Proof.
  pose proof (@interpret_inclusion Sigma EQ_DEC alphabet COMPLETE e' (regex Sigma) KASyntax.syn_setoid (regex_kleene_operations Sigma) KASyntax.syn_laws Re.Char e INCL) as LE.
  now rewrite !KleeneDeduction.interpret_char in LE.
Qed.

Theorem regex_complete (e : regex Sigma) (e' : regex Sigma)
  (LANGUAGE : regex_equiv e e')
  : KleeneDeduction.derivable e e'.
Proof.
  change (@eqProp _ KASyntax.syn_setoid e e').
  apply @KleeneAlgebra.le_antisym with (KA := regex_kleene_operations Sigma) (LAWS := KASyntax.syn_laws).
  - apply derivable_inclusion. intros cs IN. now apply LANGUAGE.
  - apply derivable_inclusion. intros cs IN. now apply LANGUAGE.
Qed.

End FINITE_ALPHABET.

End FiniteKleeneCompleteness.

Module XReDFA.

Import XRe.

Section BOOLEAN_OPERATIONS.

Context {Sigma : Type}.

Definition test (M : DFA.t nat Sigma) (q : nat) : bool :=
  match DFA.output M q with Some 1 => true | _ => false end.

Lemma test_spec (M : DFA.t nat Sigma) (cs : list Sigma)
  (TOTAL : DFA.isTotalDFA M)
  : test M (DFA.run M cs M.(DFA.start_state)) = true <-> DFA.accepts M cs 1.
Proof.
  rewrite DFA.accepts_output by exact TOTAL. unfold test.
  destruct (DFA.output M (DFA.run M cs M.(DFA.start_state))) as [[ | [ | tag]] | ]; intuition congruence.
Qed.

(** Compile a Boolean combination by tabulating the predicate on pairs.
    All states, including the sink, participate in the truth table. *)
Definition product (op : bool -> bool -> bool) (M : DFA.t nat Sigma) (M' : DFA.t nat Sigma) : DFA.t (nat * nat) Sigma :=
  let qs := L.list_prod M.(DFA.states) M'.(DFA.states) in
  let finals := L.filter (fun p => op (test M (fst p)) (test M' (snd p))) qs in
  DFA.mk (pair_hasEqdec nat_hasEqDec nat_hasEqDec) qs (M.(DFA.start_state), M'.(DFA.start_state)) (fun p => fun c => (M.(DFA.transition) (fst p) c, M'.(DFA.transition) (snd p) c)) (L.map (fun p => (p, 1)) finals).

Lemma product_total (op : bool -> bool -> bool) (M : DFA.t nat Sigma) (M' : DFA.t nat Sigma)
  (TOTAL : DFA.isTotalDFA M)
  (TOTAL' : DFA.isTotalDFA M')
  : DFA.isTotalDFA (product op M M').
Proof.
  destruct TOTAL as [START STEP _ _], TOTAL' as [START' STEP' _ _]. econs; simpl.
  - now apply L.in_prod.
  - intros (q & q') c IN. rewrite L.in_prod_iff in IN. simpl. apply L.in_prod; [now apply STEP | now apply STEP'].
  - intros p tag IN. rewrite L.in_map_iff in IN. destruct IN as (p' & EQ & IN). inv EQ.
    rewrite L.filter_In in IN. tauto.
  - intros p tag tag' IN IN'. rewrite L.in_map_iff in IN, IN'.
    destruct IN as (q & EQ & _), IN' as (q' & EQ' & _). congruence.
Qed.

Corollary product_run (op : bool -> bool -> bool) (M : DFA.t nat Sigma) (M' : DFA.t nat Sigma) (cs : list Sigma) (q : nat) (q' : nat)
  : DFA.run (product op M M') cs (q, q') = (DFA.run M cs q, DFA.run M' cs q').
Proof.
  revert q q'. induction cs as [ | c cs IH]; intros q q'; [reflexivity | ]. apply IH.
Qed.

Lemma product_spec (op : bool -> bool -> bool) (M : DFA.t nat Sigma) (M' : DFA.t nat Sigma) (cs : list Sigma)
  (TOTAL : DFA.isTotalDFA M)
  (TOTAL' : DFA.isTotalDFA M')
  : DFA.accepts (product op M M') cs 1 <-> op (test M (DFA.run M cs M.(DFA.start_state))) (test M' (DFA.run M' cs M'.(DFA.start_state))) = true.
Proof.
  split.
  - intros [p PATH FINAL]. rewrite DFA.reaches_run in PATH. subst p. simpl in FINAL.
    rewrite L.in_map_iff in FINAL. destruct FINAL as (p & EQ & IN). injection EQ as EQ.
    rewrite product_run in EQ. subst p. rewrite L.filter_In in IN. exact (proj2 IN).
  - intros YES. exists (DFA.run M cs M.(DFA.start_state), DFA.run M' cs M'.(DFA.start_state)).
    + rewrite DFA.reaches_run. apply product_run.
    + simpl. rewrite L.in_map_iff. eexists. split; [reflexivity | ]. rewrite L.filter_In. split; [ | exact YES].
      apply L.in_prod; apply DFA.run_closed; try assumption; [now destruct TOTAL | now destruct TOTAL'].
Qed.

Context {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma).

Definition combine (op : bool -> bool -> bool) (e : regex Sigma) (e' : regex Sigma) : regex Sigma :=
  DFA.to_regex (product op (DFA.regex_dfa e) (DFA.regex_dfa e')) alphabet 1.

Definition acceptsb (e : regex Sigma) (cs : list Sigma) : bool :=
  let M := DFA.regex_dfa e in
  test M (DFA.run M cs M.(DFA.start_state)).

Corollary acceptsb_spec (e : regex Sigma) (cs : list Sigma)
  : acceptsb e cs = true <-> Re.in_regex eq cs e.
Proof.
  unfold acceptsb. rewrite test_spec by apply DFA.regex_dfa_isTotalDFA. apply DFA.regex_dfa_accepts.
Qed.

Lemma combine_spec (op : bool -> bool -> bool) (e : regex Sigma) (e' : regex Sigma) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : Re.in_regex eq cs (combine op e e') <-> op (acceptsb e cs) (acceptsb e' cs) = true.
Proof.
  unfold combine. pose proof (DFA.regex_dfa_isTotalDFA e) as TOTAL.
  pose proof (DFA.regex_dfa_isTotalDFA e') as TOTAL'.
  rewrite DFA.to_regex_total; [now apply product_spec | now apply product_total | exact COMPLETE].
Qed.

Fixpoint to_regex (e : t Sigma) {struct e} : regex Sigma :=
  match e with
  | Null => Re.Null
  | Empty => Re.Empty
  | Char c => Re.Char c
  | Union e' e'' => Re.Union (to_regex e') (to_regex e'')
  | Append e' e'' => Re.Append (to_regex e') (to_regex e'')
  | Star e' => Re.Star (to_regex e')
  | Class p => chars (L.filter p alphabet)
  | And e' e'' => combine andb (to_regex e') (to_regex e'')
  | Not e' => combine (fun b => fun _ => negb b) (to_regex e') Re.Null
  end.

Theorem compile_correct (e : t Sigma) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : Re.in_regex eq cs (to_regex e) <-> matches e cs.
Proof.
  revert cs. induction e; intros cs; simpl to_regex; simpl matches.
  - apply in_regex_null.
  - apply in_regex_empty.
  - apply in_regex_char.
  - now rewrite in_regex_union, IHe1, IHe2.
  - rewrite in_regex_append. now setoid_rewrite IHe1; setoid_rewrite IHe2.
  - rewrite in_regex_star. setoid_rewrite L.Forall_forall. now setoid_rewrite IHe.
  - rewrite chars_spec. setoid_rewrite L.filter_In. split.
    + intros (c & -> & _ & OK). now exists c.
    + intros (c & -> & OK). exists c. splits; [reflexivity | apply COMPLETE | exact OK].
  - rewrite combine_spec by exact COMPLETE. now rewrite Bool.andb_true_iff, !acceptsb_spec, IHe1, IHe2.
  - rewrite combine_spec by exact COMPLETE. rewrite <- IHe, <- acceptsb_spec.
    destruct (acceptsb (to_regex e) cs); intuition discriminate.
Qed.

End BOOLEAN_OPERATIONS.

End XReDFA.

(** A reachable accepting state gives a word. LabeledSearch runs backwards
    from a target, so the reverse transition graph stores reversed words. *)
Module DFAWitness.

Import DFA.

Section SEARCH.

Context {Sigma : Type} {Q : Type} (alphabet : list Sigma) (M : TaggedDFA Q Sigma) (tag : nat).

#[local]
Instance _state_hasEqDec : hasEqDec Q :=
  M.(state_hasEqDec).

Definition edges : list (Q * Sigma * Q) :=
  L.flat_map (fun q => L.map (fun c => (M.(transition) q c, c, q)) alphabet) M.(states).

Definition final (q : Q) : bool :=
  Prelude.eqb (output M q) (Some tag).

Definition find : option (list Sigma) :=
  fmap (fun row => L.rev (snd row)) (L.find (fun row => final (fst row)) (LabeledSearch.table edges M.(start_state))).

Lemma edge_spec (q : Q) (q' : Q) (c : Sigma)
  : L.In (q', c, q) edges <-> (L.In q M.(states) /\ L.In c alphabet /\ M.(transition) q c = q').
Proof.
  unfold edges. rewrite L.in_flat_map. split.
  - intros (q'' & IN & EDGE). rewrite L.in_map_iff in EDGE.
    destruct EDGE as (c' & EQ & CHAR). injection EQ as EQ -> ->. now splits.
  - intros (IN & CHAR & <-). exists q. split; [exact IN | ]. rewrite L.in_map_iff. now exists c.
Qed.

Lemma walk_run (q : Q) (q' : Q) (cs : list Sigma)
  (WALK : LabeledSearch.walk edges q cs q')
  : run M (L.rev cs) q' = q.
Proof.
  induction WALK as [q | q c q' cs q'' EDGE REST IH]; [reflexivity | ].
  rewrite edge_spec in EDGE. destruct EDGE as (_ & _ & <-).
  simpl. now rewrite run_app, IH.
Qed.

Context (COMPLETE : forall c, L.In c alphabet) (TOTAL : isTotalDFA M).

Lemma run_path (cs : list Sigma) (q : Q)
  (IN : L.In q M.(states))
  : rtc (LabeledSearch.edge edges) (run M cs q) q.
Proof.
  destruct TOTAL as [_ STEP _ _]. revert q IN. induction cs as [ | c cs IH]; intros q IN.
  - econs 1.
  - eapply rtc_step with (y := M.(transition) q c).
    + exact (IH (M.(transition) q c) (STEP q c IN)).
    + exists c. rewrite edge_spec. now splits; try apply COMPLETE.
Qed.

Theorem find_spec
  : match find with Some cs => accepts M cs tag | None => forall cs, ~ accepts M cs tag end.
Proof.
  destruct TOTAL as [ROOT STEP FINALS UNIQUE].
  assert (SOURCES : forall q, forall c, forall q', L.In (q, c, q') edges -> L.In q M.(states)).
  { intros q c q' EDGE. rewrite edge_spec in EDGE. destruct EDGE as (IN & _ & <-). now apply STEP. }
  pose proof (LabeledSearch.table_spec edges M.(start_state) M.(states) ROOT SOURCES) as (_ & _ & WORDS & REACH).
  unfold find. destruct (L.find _ _) as [[q cs] | ] eqn: FIND.
  - obtain [IN FINAL] with FIND by L.find_some. obtain [WALK _] with IN by WORDS.
    change (accepts M (L.rev cs) tag). rewrite accepts_output_functional by exact UNIQUE.
    rewrite walk_run with (WALK := WALK). unfold final in FINAL. now rewrite Prelude.eqb_eq in FINAL.
  - intros cs. pose proof (run_path cs M.(start_state) ROOT) as PATH.
    obtain MEMBER with PATH by REACH. rewrite L.in_map_iff in MEMBER.
    destruct MEMBER as (row & EQ & IN). rewrite accepts_output_functional by exact UNIQUE.
    rewrite <- EQ. obtain NO with FIND IN by L.find_none. unfold final in NO. now rewrite Prelude.eqb_neq in NO.
Qed.

End SEARCH.

End DFAWitness.

Module KleeneCompleteness.

Section FINITE_ALPHABET.

Context {Sigma : Type} {EQ_DEC : hasEqDec Sigma} (alphabet : list Sigma) (COMPLETE : forall c : Sigma, L.In c alphabet).

Definition counterexample (e : regex Sigma) (e' : regex Sigma) : option (list Sigma) :=
  DFAWitness.find alphabet (XReDFA.product xorb (DFA.regex_dfa e) (DFA.regex_dfa e')) 1.

Theorem counterexample_spec (e : regex Sigma) (e' : regex Sigma)
  : match counterexample e e' with Some cs => (Re.in_regex eq cs e /\ ~ Re.in_regex eq cs e') \/ (Re.in_regex eq cs e' /\ ~ Re.in_regex eq cs e) | None => regex_equiv e e' end.
Proof.
  pose proof (DFA.regex_dfa_isTotalDFA e) as TOTAL.
  pose proof (DFA.regex_dfa_isTotalDFA e') as TOTAL'.
  pose proof (DFAWitness.find_spec alphabet _ 1 COMPLETE (XReDFA.product_total xorb _ _ TOTAL TOTAL')) as SPEC.
  unfold counterexample. destruct (DFAWitness.find _ _ _) as [cs | ].
  - rewrite XReDFA.product_spec in SPEC by assumption.
    rewrite <- !XReDFA.acceptsb_spec. change (xorb (XReDFA.acceptsb e cs) (XReDFA.acceptsb e' cs) = true) in SPEC.
    destruct (XReDFA.acceptsb e cs), (XReDFA.acceptsb e' cs); intuition discriminate.
  - intros cs. pose proof (SPEC cs) as EQ. rewrite XReDFA.product_spec in EQ by assumption.
    rewrite <- !XReDFA.acceptsb_spec. change (~ xorb (XReDFA.acceptsb e cs) (XReDFA.acceptsb e' cs) = true) in EQ.
    destruct (XReDFA.acceptsb e cs), (XReDFA.acceptsb e' cs); intuition discriminate.
Qed.

End FINITE_ALPHABET.

Import Re.
Import KleeneDeduction.

(** The list keeps repetitions. Two occurrences of the same character
    receive distinct positions until a counterexample forces a merge. *)
Section OCCURRENCES.

Context {Sigma : Type}.

Fixpoint letters (e : regex Sigma) : list Sigma :=
  match e with
  | Null | Empty => []
  | Char c => [c]
  | Union e' e'' | Append e' e'' => letters e' ++ letters e''
  | Star e' => letters e'
  end.

#[local] Abbreviation Index := (fun cs : list Sigma => Fin.t (length cs)).

Definition prefix (cs' : list Sigma) : forall cs : list Sigma, Index cs -> Index (cs ++ cs') :=
  fix go (cs : list Sigma) {struct cs} : Index cs -> Index (cs ++ cs') :=
  match cs with
  | [] => Fin.case0
  | _ :: cs => Fin.caseS Fin.FZ (fun i => Fin.FS (go cs i))
  end.

Definition suffix (cs' : list Sigma) : forall cs : list Sigma, Index cs' -> Index (cs ++ cs') :=
  fix go (cs : list Sigma) {struct cs} : Index cs' -> Index (cs ++ cs') :=
  match cs with
  | [] => id
  | _ :: cs => fun i => Fin.FS (go cs i)
  end.

Lemma nth_prefix (cs : list Sigma) (cs' : list Sigma)
  : forall i, V.nth_list (cs ++ cs') (prefix cs' cs i) = V.nth_list cs i.
Proof.
  induction cs as [ | c cs IH]; [Fin.case0 | Fin.caseS i].
  - reflexivity.
  - exact (IH i).
Qed.

Corollary nth_suffix (cs : list Sigma) (cs' : list Sigma) (i : Index cs')
  : V.nth_list (cs ++ cs') (suffix cs' cs i) = V.nth_list cs' i.
Proof.
  induction cs; [reflexivity | assumption].
Qed.

Fixpoint number (e : regex Sigma) : regex (Index (letters e)) :=
  match e with
  | Null => Null
  | Empty => Empty
  | Char _ => Char Fin.FZ
  | Union e' e'' => Union (rename (prefix (letters e'') (letters e')) (number e')) (rename (suffix (letters e'') (letters e')) (number e''))
  | Append e' e'' => Append (rename (prefix (letters e'') (letters e')) (number e')) (rename (suffix (letters e'') (letters e')) (number e''))
  | Star e' => Star (number e')
  end.

Lemma number_spec (e : regex Sigma)
  : rename (V.nth_list (letters e)) (number e) = e.
Proof.
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; simpl; try reflexivity; try congruence.
  all: rewrite rename_compose with (COMP := nth_prefix (letters e) (letters e')), rename_compose with (COMP := nth_suffix (letters e) (letters e')); congruence.
Qed.

End OCCURRENCES.

Section IDENTIFICATIONS.

Context {Sigma : Type}.

Lemma different_indices (n : nat) (d : Fin.t n -> Sigma) (cs : list (Fin.t n)) (cs' : list (Fin.t n))
  (EQ : L.map d cs = L.map d cs')
  (NE : cs ≠ cs')
  : exists i, exists i', i ≠ i' /\ d i = d i'.
Proof.
  revert cs' EQ NE. induction cs as [ | i cs IH]; intros [ | i' cs'] EQ NE; try discriminate; [contradiction | ].
  injection EQ as SAME REST. destruct (Fin.Fin_hasEqDec i i') as [-> | DIFF].
  - apply IH with (cs' := cs'); [exact REST | congruence].
  - now exists i, i'.
Qed.

Lemma collision (n : nat) (d : Fin.t n -> Sigma) (e : regex (Fin.t n)) (e' : regex (Fin.t n)) (cs : list (Fin.t n))
  (EQ : regex_equiv (rename d e) (rename d e'))
  (IN : in_regex eq cs e)
  (OUT : ~ in_regex eq cs e')
  : exists i, exists i', i ≠ i' /\ d i = d i'.
Proof.
  assert (MATCH : in_regex eq (L.map d cs) (rename d e')).
  { unfold regex_equiv in EQ. rewrite <- EQ. now apply in_regex_map. }
  rewrite in_regex_rename in MATCH. destruct MATCH as (cs' & IN' & WORD).
  apply different_indices with (cs := cs') (cs' := cs); [exact WORD | congruence].
Qed.

(** Delete the earlier position. Each preceding position is preserved,
    and both identified positions decode to the same character. *)
Lemma merge (n : nat) (d : Fin.t n -> Sigma)
  : forall i, forall i', i ≠ i' -> d i = d i' -> exists f : Fin.t n -> Fin.t (pred n), exists d' : Fin.t (pred n) -> Sigma, f i = f i' /\ forall k, d' (f k) = d k.
Proof.
  revert d. induction n as [ | n IH]; intros d; [Fin.case0 | ].
  Fin.caseS i; Fin.caseS i'; intros NE EQ; [contradiction | | | ].
  - exists (Fin.caseS i' id), (fun k => d (Fin.FS k)).
    split; [reflexivity | ]. Fin.caseS k; [now symmetry | reflexivity].
  - exists (Fin.caseS i id), (fun k => d (Fin.FS k)).
    split; [reflexivity | ]. Fin.caseS k; [exact EQ | reflexivity].
  - assert (NE' : i ≠ i') by congruence.
    pose proof (IH (fun k => d (Fin.FS k)) i i' NE' EQ) as (f & d' & SAME & DEC).
    destruct n as [ | n].
    + revert i NE EQ NE' SAME. Fin.case0.
    + exists (Fin.caseS Fin.FZ (fun k => Fin.FS (f k))), (Fin.caseS (d Fin.FZ) d').
      split; [exact (f_equal Fin.FS SAME) | ]. Fin.caseS k; [reflexivity | exact (DEC k)].
Qed.

Lemma decoded_complete (n : nat) (d : Fin.t n -> Sigma) (e : regex (Fin.t n)) (e' : regex (Fin.t n))
  (EQ : regex_equiv (rename d e) (rename d e'))
  : derivable (rename d e) (rename d e').
Proof.
  revert d e e' EQ. induction n as [n IH] using lt_wf_ind. intros d e e' EQ.
  pose proof (counterexample_spec finite_enumeration finite_enumeration_complete e e') as SPEC.
  destruct (counterexample finite_enumeration e e') as [cs | ].
  - assert (COLLISION : exists i, exists i', i ≠ i' /\ d i = d i').
    { destruct SPEC as [[IN OUT] | [IN OUT]].
      - exact (collision n d e e' cs EQ IN OUT).
      - exact (collision n d e' e cs (symmetry EQ) IN OUT).
    }
    destruct COLLISION as (i & i' & NE & SAME).
    obtain (f & d' & _ & DEC) with NE SAME by merge.
    pose proof (Fin.Fin_evalFin_lt i) as BOUND. assert (LT : pred n < n) by lia.
    pose proof (IH (pred n) LT d' (rename f e) (rename f e')) as SMALLER.
    rewrite !rename_compose with (COMP := DEC) in SMALLER. now apply SMALLER.
  - apply rename_derivable. exact (FiniteKleeneCompleteness.regex_complete finite_enumeration finite_enumeration_complete e e' SPEC).
Qed.

Theorem regex_complete (e : regex Sigma) (e' : regex Sigma)
  (LANGUAGE : regex_equiv e e')
  : derivable e e'.
Proof.
  pose proof (number_spec (Union e e')) as NUMBER.
  destruct (number (Union e e')) as [ | | i | r r' | r r' | r]; simpl in NUMBER; try discriminate.
  injection NUMBER as EQ EQ'.
  pose proof (decoded_complete _ (V.nth_list (letters e ++ letters e')) r r') as PROVE.
  rewrite EQ, EQ' in PROVE. now apply PROVE.
Qed.

Corollary derivable_iff (e : regex Sigma) (e' : regex Sigma)
  : derivable e e' <-> regex_equiv e e'.
Proof.
  split; [apply regex_sound | apply regex_complete].
Qed.

End IDENTIFICATIONS.

End KleeneCompleteness.
