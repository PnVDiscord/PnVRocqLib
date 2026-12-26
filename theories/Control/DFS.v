Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.BinaryTrie.
Require Import PnV.Data.Graph.
Require Import PnV.Control.Monad.

Import BinaryTrie.

Module BinaryFiniteDigraph.
Section DFS.
#[local] Abbreviation A := (N * N)%type.
Variable domain : list A.
Variable next : A -> list A.
Let edge : A -> A -> Prop :=
  SuccessorDigraph.edge next.
Let member (x : A) (xs : HSet.t) : Prop :=
  L.In x (HSet.elements xs).

#[projections(primitive)]
Record state : Type :=
  mk_state
  { seen : HSet.t
  ; black : HSet.t
  ; active : list A
  ; pending : list (list A)
  } as st.

Definition step : state -> state + option A :=
  let allowed := HSet.from_list domain in
  fun st =>
    match st.(pending) with
    | [] => inr None
    | [] :: pending' =>
      match st.(active) with
      | [] => inr None
      | x :: active' => inl (mk_state st.(seen) (HSet.add x st.(black)) active' pending')
      end
    | (x :: xs) :: pending' =>
      if HSet.mem x st.(black) then
        inl (mk_state st.(seen) st.(black) st.(active) (xs :: pending'))
      else if HSet.mem x st.(seen) then
        inr (Some x)
      else if HSet.mem x allowed then
        inl (mk_state (HSet.add x st.(seen)) st.(black) (x :: st.(active)) (next x :: st.(pending)))
      else
        inr (Some x)
    end.

Definition tasks (pending : list (list A)) : list (option A) :=
  L.concat (L.map (fun xs => L.map (@Some A) xs ++ [None]) pending).

Definition progress (st : state) : (A -> Prop) * list (option A) :=
  (fun x => member x st.(seen), tasks st.(pending)).

Lemma step_progress (st : state) (st' : state)
  (STEP : step st = inl st')
  : SN.lexicographic (SN.finite_growth domain) (fun _ => @strict_suffix (option A)) (progress st) (progress st').
Proof.
  destruct st as [seen black active pending]. unfold step, B.dollar in STEP. simpl in STEP.
  destruct pending as [ | [ | x xs] pending]; [discriminate | | ].
  - destruct active as [ | x active]; [discriminate | ]. injection STEP as <-.
    eapply SN.lexicographic_second; [reflexivity | ].
    eapply strict_suffix_intro with (prefix := [None]); [discriminate | reflexivity].
  - destruct (HSet.mem x black) eqn: BLACK.
    + injection STEP as <-. eapply SN.lexicographic_second; [reflexivity | ].
      eapply strict_suffix_intro with (prefix := [Some x]); [discriminate | reflexivity].
    + destruct (HSet.mem x seen) eqn: SEEN; [discriminate | ].
      destruct (HSet.mem x (HSet.from_list domain)) eqn: INSIDE; [ | discriminate]. injection STEP as <-.
      eapply SN.lexicographic_first. eapply SN.finite_growth_intro with (x := x).
      * rewrite HSet.mem_eq_spec, HSet.from_list_spec in INSIDE. exact INSIDE.
      * rewrite HSet.mem_eq_spec in SEEN. exact SEEN.
      * simpl. unfold member. rewrite HSet.in_add_eq_iff. now left.
      * intros x' MEMBER. simpl. unfold member. rewrite HSet.in_add_eq_iff. now right.
Defined.

Lemma step_hasSN
  : SN.hasSN (SN.step_relation step).
Proof.
  eapply SN.inverse_image_hasSN with (f := progress).
  - eapply step_progress.
  - eapply SN.lexicographic_hasSN.
    + intros p. eapply SN.strict_suffix_hasSN.
    + eapply @SN.finite_growth_hasSN with (A_hasEqDec := pair_hasEqdec N.eq_dec N.eq_dec).
Defined.

Definition initial (roots : list A) : state :=
  mk_state HSet.empty HSet.empty [] [roots].

Definition cycle (roots : list A) : option A :=
  SN.run step (initial roots) (SN.sn_intro_generator 30 step_hasSN (initial roots)).

Variable roots : list A.
Hypothesis ROOTS : incl roots domain.
Hypothesis INSIDE : forall x, forall x', edge x x' -> L.In x' domain.

Inductive frames (black : HSet.t) : list A -> list (list A) -> Prop :=
  | frames_base (xs : list A)
    (PENDING : incl xs roots)
    (COVER : forall x, L.In x roots -> L.In x xs \/ member x black)
    : frames black [] [xs]
  | frames_cons (x : A) (active : list A) (xs : list A) (pending : list (list A))
    (PENDING : incl xs (next x))
    (COVER : forall x', edge x x' -> L.In x' xs \/ member x' black)
    (REST : frames black active pending)
    : frames black (x :: active) (xs :: pending).

Lemma frames_monotone (black : HSet.t) (black' : HSet.t) (active : list A) (pending : list (list A))
  (GROW : forall x, member x black -> member x black')
  (FRAMES : frames black active pending)
  : frames black' active pending.
Proof.
  induction FRAMES; econs; try exact PENDING; try exact IHFRAMES.
  - intros x MEMBER. obtain [PENDING' | BLACK] with MEMBER by COVER; [now left | ]. right. now eapply GROW.
  - intros x' STEP. obtain [PENDING' | BLACK] with STEP by COVER; [now left | ]. right. now eapply GROW.
Qed.

Lemma frames_skip (black : HSet.t) (active : list A) (x : A) (xs : list A) (pending : list (list A))
  (BLACK : member x black)
  (FRAMES : frames black active ((x :: xs) :: pending))
  : frames black active (xs :: pending).
Proof.
  inv FRAMES.
  - econs.
    + intros x' MEMBER. eapply PENDING. now right.
    + intros x' MEMBER. obtain [[<- | MEMBER'] | BLACK'] with MEMBER by COVER; [now right | now left | now right].
  - econs; [ | | exact REST].
    + intros x' MEMBER. eapply PENDING. now right.
    + intros x' STEP. obtain [[<- | MEMBER] | BLACK'] with STEP by COVER; [now right | now left | now right].
Qed.

Inductive path : list A -> Prop :=
  | path_nil : path []
  | path_root (x : A)
    (ROOT : L.In x roots)
    : path [x]
  | path_cons (x : A) (x' : A) (xs : list A)
    (EDGE : edge x' x)
    (PATH : path (x' :: xs))
    : path (x :: x' :: xs).

Lemma path_member (x : A) (xs : list A) (x' : A)
  (PATH : path (x :: xs))
  (MEMBER : L.In x' (x :: xs))
  : rtc edge x' x.
Proof.
  revert x PATH MEMBER. induction xs as [ | x'' xs IH]; intros x PATH MEMBER.
  - destruct MEMBER as [<- | []]. econs 1.
  - destruct MEMBER as [<- | MEMBER]; [econs 1 | ].
    inv PATH. econs 2; [ | exact EDGE]. eapply IH; [exact PATH0 | exact MEMBER].
Qed.

Lemma path_reachable (active : list A) (x : A)
  (PATH : path active)
  (MEMBER : L.In x active)
  : exists x', L.In x' roots /\ rtc edge x' x.
Proof.
  revert x MEMBER. induction PATH as [ | x ROOT | x x' xs EDGE PATH IH]; intros x'' MEMBER; simpl in MEMBER; [contradiction | | ].
  - destruct MEMBER as [<- | []]. exists x. split; [exact ROOT | econs 1].
  - destruct MEMBER as [<- | MEMBER].
    + assert (MEMBER : L.In x' (x' :: xs)) by now left.
      obtain (x'' & ROOT & REACHED) with MEMBER by IH.
      exists x''. split; [exact ROOT | ]. econs 2; [exact REACHED | exact EDGE].
    + eapply IH. exact MEMBER.
Qed.

Variant valid (st : state) : Prop :=
  | valid_intro
    (COLORS : forall x, member x st.(seen) <-> (member x st.(black) \/ L.In x st.(active)))
    (BLACK : forall x, member x st.(black) -> SN.sn edge x)
    (FRAMES : frames st.(black) st.(active) st.(pending))
    (PATH : path st.(active)).

Lemma initial_valid
  : valid (initial roots).
Proof.
  econs; simpl.
  - intros x. unfold member. rewrite !HSet.in_empty_eq_iff. simpl. tauto.
  - intros x MEMBER. unfold member in MEMBER. rewrite HSet.in_empty_eq_iff in MEMBER. contradiction.
  - econs.
    + intros x MEMBER. exact MEMBER.
    + intros x MEMBER. now left.
  - econs.
Qed.

Lemma valid_next (st : state) (st' : state)
  (VALID : valid st)
  (STEP : step st = inl st')
  : valid st'.
Proof.
  destruct st as [seen black active pending]. destruct VALID as [COLORS BLACK FRAMES PATH]. simpl in *.
  unfold step, B.dollar in STEP. simpl in STEP.
  destruct pending as [ | [ | x xs] pending]; [discriminate | | ].
  - destruct active as [ | x active]; [discriminate | ]. injection STEP as <-.
    inv FRAMES. econs; simpl.
    + intros x'. rewrite COLORS. unfold member at 2. rewrite HSet.in_add_eq_iff. simpl. tauto.
    + intros x' MEMBER. unfold member in MEMBER. rewrite HSet.in_add_eq_iff in MEMBER.
      destruct MEMBER as [<- | MEMBER]; [ | now eapply BLACK].
      econs. intros x' EDGE. obtain [EMPTY | MEMBER] with EDGE by COVER; [contradiction | ]. now eapply BLACK.
    + eapply frames_monotone; [ | exact REST]. intros x' MEMBER. unfold member. rewrite HSet.in_add_eq_iff. now right.
    + inv PATH; [econs | exact PATH0].
  - destruct (HSet.mem x black) eqn: MEMBER.
    + injection STEP as <-. econs; try exact COLORS; try exact BLACK; try exact PATH.
      eapply frames_skip; [ | exact FRAMES]. now rewrite HSet.mem_eq_spec in MEMBER.
    + destruct (HSet.mem x seen) eqn: SEEN; [discriminate | ].
      destruct (HSet.mem x (HSet.from_list domain)) eqn: DOMAIN; [ | discriminate]. injection STEP as <-.
      econs; simpl; [ | exact BLACK | | ].
      * intros x'. unfold member in COLORS |- *. rewrite HSet.in_add_eq_iff, COLORS. simpl. tauto.
      * econs; [ | | exact FRAMES].
        { intros x' MEMBER'. exact MEMBER'. }
        intros x' EDGE. now left.
      * inv FRAMES.
        { econs. eapply PENDING. now left. }
        econs; [ | exact PATH]. eapply PENDING. now left.
Qed.

Lemma path_last (x : A) (x' : A) (x'' : A)
  (PATH : rtc edge x x')
  (EDGE : edge x' x'')
  : positive_steps edge x x''.
Proof.
  revert x'' EDGE. induction PATH as [ | x' x'' PATH IH STEP]; intros x''' EDGE.
  - now eapply positive_steps_once.
  - eapply positive_steps_trans.
    + eapply IH. exact STEP.
    + eapply positive_steps_once. exact EDGE.
Qed.

Lemma valid_stop (st : state) (result : option A)
  (VALID : valid st)
  (STOP : step st = inr result)
  : match result with Some x => (exists x', L.In x' roots /\ rtc edge x' x) /\ positive_steps edge x x | None => forall x, L.In x roots -> SN.sn edge x end.
Proof.
  destruct st as [seen black active pending]. destruct VALID as [COLORS BLACK FRAMES PATH]. simpl in *.
  unfold step, B.dollar in STOP. simpl in STOP.
  destruct pending as [ | [ | x xs] pending].
  - inv FRAMES.
  - destruct active as [ | x active]; [ | discriminate]. injection STOP as <-. inv FRAMES.
    intros x MEMBER. obtain [EMPTY | MEMBER'] with MEMBER by COVER; [contradiction | ]. now eapply BLACK.
  - destruct (HSet.mem x black) eqn: MEMBER; [discriminate | ].
    destruct (HSet.mem x seen) eqn: SEEN.
    + injection STOP as <-. rewrite HSet.mem_eq_spec in MEMBER, SEEN. change (member x seen) in SEEN. rewrite COLORS in SEEN.
      destruct SEEN as [SEEN | ACTIVE]; [contradiction | ]. split.
      * eapply path_reachable; [exact PATH | exact ACTIVE].
      * destruct active as [ | x' active]; [contradiction | ]. inv FRAMES.
        assert (EDGE : edge x' x).
        { eapply PENDING. now left. }
        eapply path_last; [ | exact EDGE]. eapply path_member; [exact PATH | exact ACTIVE].
    + destruct (HSet.mem x (HSet.from_list domain)) eqn: DOMAIN; [discriminate | ].
      exfalso. rewrite HSet.mem_eq_spec, HSet.from_list_spec in DOMAIN. apply DOMAIN.
      inv FRAMES.
      * eapply ROOTS. eapply PENDING. now left.
      * eapply INSIDE. eapply PENDING. now left.
Qed.

Theorem cycle_spec
  : match cycle roots with Some x => RelationDigraph.reachable_from edge roots x /\ positive_steps edge x x | None => forall x, L.In x roots -> SN.sn edge x end.
Proof.
  unfold cycle. pose proof (SN.run_sound step (initial roots) (SN.sn_intro_generator 30 step_hasSN (initial roots))) as EVALUATES.
  assert (VALID : valid (initial roots)) by eapply initial_valid.
  revert VALID. induction EVALUATES as [st result STOP | st st' result STEP EVALUATES IH]; intros VALID.
  - obtain RESULT with VALID STOP by valid_stop. destruct result as [x | ]; [ | exact RESULT].
    destruct RESULT as [(x' & ROOT & PATH) LOOP]. split; [ | exact LOOP]. econs; [exact ROOT | exact PATH].
  - eapply IH. eapply valid_next; [exact VALID | exact STEP].
Qed.

End DFS.
Section REACH.
#[local] Abbreviation A := (N * N)%type.
Variable domain : list A.
Variable next : A -> list A.
Let edge : A -> A -> Prop :=
  SuccessorDigraph.edge next.
Let member (x : A) (xs : HSet.t) : Prop :=
  L.In x (HSet.elements xs).

Definition reach_step : HSet.t * list A -> (HSet.t * list A) + HSet.t :=
  let allowed := HSet.from_list domain in
  fun st =>
    match snd st with
    | [] => inr (fst st)
    | x :: todo =>
      if HSet.mem x (fst st) then
        inl (fst st, todo)
      else if HSet.mem x allowed then
        inl (HSet.add x (fst st), next x ++ todo)
      else
        inl (fst st, todo)
    end.

Definition reach_progress (st : HSet.t * list A) : (A -> Prop) * list A :=
  (fun x => member x (fst st), snd st).

Lemma reach_step_progress (st : HSet.t * list A) (st' : HSet.t * list A)
  (STEP : reach_step st = inl st')
  : SN.lexicographic (SN.finite_growth domain) (fun _ => @strict_suffix A) (reach_progress st) (reach_progress st').
Proof.
  destruct st as [seen [ | x todo]]; [discriminate | ]. unfold reach_step, B.dollar in STEP. simpl in STEP.
  destruct (HSet.mem x seen) eqn: SEEN.
  - injection STEP as <-. eapply SN.lexicographic_second; [reflexivity | ].
    eapply strict_suffix_intro with (prefix := [x]); [discriminate | reflexivity].
  - destruct (HSet.mem x (HSet.from_list domain)) eqn: INSIDE; injection STEP as <-.
    + eapply SN.lexicographic_first. eapply SN.finite_growth_intro with (x := x).
      * rewrite HSet.mem_eq_spec, HSet.from_list_spec in INSIDE. exact INSIDE.
      * rewrite HSet.mem_eq_spec in SEEN. exact SEEN.
      * simpl. unfold member. rewrite HSet.in_add_eq_iff. now left.
      * intros x' MEMBER. simpl. unfold member. rewrite HSet.in_add_eq_iff. now right.
    + eapply SN.lexicographic_second; [reflexivity | ].
      eapply strict_suffix_intro with (prefix := [x]); [discriminate | reflexivity].
Defined.

Lemma reach_step_hasSN
  : SN.hasSN (SN.step_relation reach_step).
Proof.
  eapply SN.inverse_image_hasSN with (f := reach_progress).
  - eapply reach_step_progress.
  - eapply SN.lexicographic_hasSN.
    + intros p. eapply SN.strict_suffix_hasSN.
    + eapply @SN.finite_growth_hasSN with (A_hasEqDec := pair_hasEqdec N.eq_dec N.eq_dec).
Defined.

Definition reachable (roots : list A) : HSet.t :=
  SN.run reach_step (HSet.empty, roots) (SN.sn_intro_generator 30 reach_step_hasSN (HSet.empty, roots)).

Variable roots : list A.
Hypothesis ROOTS : incl roots domain.
Hypothesis INSIDE : forall x, forall x', edge x x' -> L.In x' domain.

#[local] Abbreviation reaches := (RelationDigraph.reachable_from edge roots).

Corollary reaches_step (x : A) (x' : A)
  (REACHED : reaches x)
  (STEP : edge x x')
  : reaches x'.
Proof.
  destruct REACHED as [x'' ROOT PATH]. exists x''; [exact ROOT | ]. econs 2; [exact PATH | exact STEP].
Qed.

Lemma reaches_inside (x : A)
  (REACHED : reaches x)
  : L.In x domain.
Proof.
  destruct REACHED as [x' ROOT PATH]. destruct PATH.
  - eapply ROOTS. exact ROOT.
  - eapply INSIDE. exact STEP.
Qed.

Variant reach_valid (st : HSet.t * list A) : Prop :=
  | reach_valid_intro
    (SOUND : forall x, member x (fst st) \/ L.In x (snd st) -> reaches x)
    (ROOT : forall x, L.In x roots -> member x (fst st) \/ L.In x (snd st))
    (CLOSED : forall x, forall x', member x (fst st) -> edge x x' -> member x' (fst st) \/ L.In x' (snd st)).

Lemma reach_initial_valid
  : reach_valid (HSet.empty, roots).
Proof.
  econs; simpl.
  - intros x [MEMBER | MEMBER].
    + unfold member in MEMBER. rewrite HSet.in_empty_eq_iff in MEMBER. contradiction.
    + exists x; [exact MEMBER | econs 1].
  - intros x MEMBER. now right.
  - intros x x' MEMBER STEP. unfold member in MEMBER. rewrite HSet.in_empty_eq_iff in MEMBER. contradiction.
Qed.

Lemma reach_valid_next (st : HSet.t * list A) (st' : HSet.t * list A)
  (VALID : reach_valid st)
  (STEP : reach_step st = inl st')
  : reach_valid st'.
Proof.
  destruct st as [seen [ | x todo]]; [discriminate | ]. destruct VALID as [SOUND ROOT CLOSED]. simpl in *.
  unfold reach_step, B.dollar in STEP. simpl in STEP.
  destruct (HSet.mem x seen) eqn: SEEN.
  - injection STEP as <-. rewrite HSet.mem_eq_spec in SEEN. econs; simpl.
    + intros x' [MEMBER | MEMBER]; eapply SOUND.
      * now left.
      * right. now right.
    + intros x' MEMBER. obtain [MEMBER' | [<- | MEMBER']] with MEMBER by ROOT; [now left | now left | now right].
    + intros x' x'' MEMBER EDGE. obtain [MEMBER' | [<- | MEMBER']] with MEMBER EDGE by CLOSED; [now left | now left | now right].
  - assert (REACHED : reaches x).
    { eapply SOUND. right. now left. }
    assert (INSIDE' : L.In x domain) by now eapply reaches_inside.
    destruct (HSet.mem x (HSet.from_list domain)) eqn: DOMAIN.
    + injection STEP as <-. econs; simpl.
      * intros x' [MEMBER | MEMBER].
        { unfold member in MEMBER. rewrite HSet.in_add_eq_iff in MEMBER. destruct MEMBER as [<- | MEMBER]; [exact REACHED | ].
          eapply SOUND. now left.
        }
        rewrite L.in_app_iff in MEMBER. destruct MEMBER as [EDGE | MEMBER].
        { eapply reaches_step; [exact REACHED | exact EDGE]. }
        eapply SOUND. right. now right.
      * intros x' MEMBER. obtain [MEMBER' | [<- | MEMBER']] with MEMBER by ROOT.
        { left. unfold member. rewrite HSet.in_add_eq_iff. now right. }
        { left. unfold member. rewrite HSet.in_add_eq_iff. now left. }
        right. rewrite L.in_app_iff. now right.
      * intros x' x'' MEMBER EDGE. unfold member in MEMBER. rewrite HSet.in_add_eq_iff in MEMBER.
        destruct MEMBER as [<- | MEMBER].
        { right. rewrite L.in_app_iff. now left. }
        obtain [MEMBER' | [<- | MEMBER']] with MEMBER EDGE by CLOSED.
        { left. unfold member. rewrite HSet.in_add_eq_iff. now right. }
        { left. unfold member. rewrite HSet.in_add_eq_iff. now left. }
        right. rewrite L.in_app_iff. now right.
    + rewrite HSet.mem_eq_spec, HSet.from_list_spec in DOMAIN. contradiction.
Qed.

Lemma reach_valid_stop (st : HSet.t * list A) (result : HSet.t)
  (VALID : reach_valid st)
  (STOP : reach_step st = inr result)
  : forall x, member x result <-> reaches x.
Proof.
  destruct st as [seen [ | x todo]]; destruct VALID as [SOUND ROOT CLOSED]; simpl in *.
  - injection STOP as <-. intros x. split.
    + intros MEMBER. eapply SOUND. now left.
    + intros [x' MEMBER PATH]. induction PATH as [ | x'' x''' PATH IH STEP].
      * obtain [MEMBER' | EMPTY] with MEMBER by ROOT; [exact MEMBER' | contradiction].
      * obtain [MEMBER' | EMPTY] with IH STEP by CLOSED; [exact MEMBER' | contradiction].
  - unfold reach_step, B.dollar in STOP. simpl in STOP. des_ifs.
Qed.

Theorem reachable_spec (x : A)
  : member x (reachable roots) <-> reaches x.
Proof.
  unfold reachable. pose proof (SN.run_sound reach_step (HSet.empty, roots) (SN.sn_intro_generator 30 reach_step_hasSN (HSet.empty, roots))) as EVALUATES.
  assert (VALID : reach_valid (HSet.empty, roots)) by eapply reach_initial_valid.
  revert VALID. induction EVALUATES as [st result STOP | st st' result STEP EVALUATES IH]; intros VALID.
  - eapply reach_valid_stop; [exact VALID | exact STOP].
  - eapply IH. eapply reach_valid_next; [exact VALID | exact STEP].
Qed.
End REACH.
Section BAD.
#[local] Abbreviation A := (N * N)%type.
Variable domain : list A.
Variable next : A -> list A.
Variable initial : A.
Variable frozen : A -> bool.
Let edge : A -> A -> Prop :=
  SuccessorDigraph.edge next.
Hypothesis INITIAL : L.In initial domain.
Hypothesis INSIDE : forall x, forall x', edge x x' -> L.In x' domain.

Definition live_set : HSet.t :=
  HSet.filter frozen (reachable domain next [initial]).

Definition live_next_of (live : HSet.t) (x : A) : list A :=
  if HSet.mem x live then L.filter (fun x' => HSet.mem x' live) (next x) else [].

Definition live_next : A -> list A :=
  live_next_of live_set.

Definition bad : option A :=
  let live := live_set in
  let nodes := HSet.elements live in
  cycle nodes (live_next_of live) nodes.

Lemma live_set_spec (x : A)
  : L.In x (HSet.elements live_set) <-> (frozen x = true /\ rtc edge initial x).
Proof.
  unfold live_set. rewrite HSet.in_filter_eq_iff.
  rewrite reachable_spec.
  - split.
    + intros [REACHED FROZEN]. destruct REACHED as [x' [<- | []] PATH]. now split.
    + intros [FROZEN PATH]. split; [ | exact FROZEN]. exists initial; [now left | exact PATH].
  - intros x' [<- | []]. exact INITIAL.
  - exact INSIDE.
Qed.

Lemma live_next_spec (x : A) (x' : A)
  : L.In x' (live_next x) <-> (L.In x (HSet.elements live_set) /\ edge x x' /\ L.In x' (HSet.elements live_set)).
Proof.
  unfold live_next, live_next_of. destruct (HSet.mem x live_set) eqn: LIVE.
  - rewrite HSet.mem_eq_spec in LIVE. rewrite L.filter_In, HSet.mem_eq_spec. tauto.
  - rewrite HSet.mem_eq_spec in LIVE. simpl. tauto.
Qed.

Corollary live_next_inside (x : A) (x' : A)
  (STEP : L.In x' (live_next x))
  : L.In x' (HSet.elements live_set).
Proof.
  rewrite live_next_spec in STEP. destruct STEP as (_ & _ & MEMBER). exact MEMBER.
Qed.

Lemma bad_some (x : A)
  (FOUND : bad = Some x)
  : frozen x = true /\ rtc edge initial x /\ positive_steps edge x x.
Proof.
  assert (ROOTS : incl (HSet.elements live_set) (HSet.elements live_set)).
  { intros x' MEMBER. exact MEMBER. }
  assert (INSIDE' : forall x', forall x'', L.In x'' (live_next x') -> L.In x'' (HSet.elements live_set)) by eapply live_next_inside.
  obtain SPEC with ROOTS INSIDE' by cycle_spec. change (cycle (HSet.elements live_set) live_next (HSet.elements live_set) = Some x) in FOUND.
  rewrite FOUND in SPEC. destruct SPEC as [_ LOOP].
  destruct LOOP as [x' STEP PATH]. unfold SuccessorDigraph.edge in STEP. rewrite live_next_spec in STEP. destruct STEP as (LIVE & STEP & LIVE').
  rewrite live_set_spec in LIVE. destruct LIVE as [FROZEN REACHED]. splits; [exact FROZEN | exact REACHED | ].
  econs; [exact STEP | ]. eapply rtc_map with (f := id); [ | exact PATH].
  intros x'' x''' STEP'. unfold SuccessorDigraph.edge in STEP'. rewrite live_next_spec in STEP'. destruct STEP' as (_ & EDGE & _). exact EDGE.
Qed.

Lemma bad_none_acyclic
  (NONE : bad = None)
  : forall x, forall x', L.In x' (live_next x) -> ~ rtc (fun x => fun x' => L.In x' (live_next x)) x' x.
Proof.
  assert (ROOTS : incl (HSet.elements live_set) (HSet.elements live_set)).
  { intros x MEMBER. exact MEMBER. }
  assert (INSIDE' : forall x, forall x', L.In x' (live_next x) -> L.In x' (HSet.elements live_set)) by eapply live_next_inside.
  obtain SPEC with ROOTS INSIDE' by cycle_spec. change (cycle (HSet.elements live_set) live_next (HSet.elements live_set) = None) in NONE.
  rewrite NONE in SPEC. intros x x' STEP PATH.
  assert (LIVE : L.In x (HSet.elements live_set)).
  { rewrite live_next_spec in STEP. exact (proj1 STEP). }
  eapply SN.positive_steps_irrefl.
  - eapply SPEC. exact LIVE.
  - econs; [exact STEP | exact PATH].
Qed.

Lemma bad_none_sn
  (NONE : bad = None)
  : SN.hasSN (fun x => fun x' => L.In x' (live_next x)).
Proof.
  eapply RelationDigraph.finite_acyclic_hasSN with (domain := HSet.elements live_set).
  - eapply live_next_inside.
  - intros x x' STEP PATH. eapply bad_none_acyclic; [exact NONE | exact STEP | exact PATH].
Defined.

Hypothesis CLOSED : forall x, forall x', frozen x = true -> edge x x' -> frozen x' = true.

Lemma live_successor (x : A) (x' : A)
  (LIVE : L.In x (HSet.elements live_set))
  (STEP : edge x x')
  : L.In x' (HSet.elements live_set).
Proof.
  rewrite live_set_spec in LIVE |- *. destruct LIVE as [FROZEN REACHED]. split.
  - eapply CLOSED; [exact FROZEN | exact STEP].
  - econs 2; [exact REACHED | exact STEP].
Qed.

Lemma live_sn (x : A)
  (NORMAL : SN.sn (fun x => fun x' => L.In x' (live_next x)) x)
  (LIVE : L.In x (HSet.elements live_set))
  : SN.sn edge x.
Proof.
  eapply RelationDigraph.induced_sn with (P := fun x' : A => L.In x' (HSet.elements live_set)); [eapply live_successor | | exact LIVE].
  eapply SN.subrelation_sn; [ | exact NORMAL].
  intros x' x'' [SOURCE STEP TARGET]. rewrite live_next_spec. now splits.
Defined.

Theorem bad_none_reachable_sn (x : A)
  (NONE : bad = None)
  (REACHED : rtc edge initial x)
  (FROZEN : frozen x = true)
  : SN.sn edge x.
Proof.
  eapply live_sn.
  - eapply bad_none_sn. exact NONE.
  - rewrite live_set_spec. now split.
Defined.
End BAD.
End BinaryFiniteDigraph.

Module BinaryFiniteDigraphGlobal.
Section GLOBAL.
#[local] Abbreviation A := (N * N)%type.
Variable domain : list A.
Variable next : A -> list A.
Let edge : A -> A -> Prop :=
  SuccessorDigraph.edge next.
Hypothesis INSIDE : forall x, forall x', edge x x' -> L.In x' domain.

Corollary cycle_some (x : A)
  (FOUND : BinaryFiniteDigraph.cycle domain next domain = Some x)
  : positive_steps edge x x.
Proof.
  assert (ROOTS : incl domain domain).
  { intros x' MEMBER. exact MEMBER. }
  obtain SPEC with ROOTS INSIDE by BinaryFiniteDigraph.cycle_spec.
  rewrite FOUND in SPEC. exact (proj2 SPEC).
Qed.

Lemma cycle_none_acyclic
  (NONE : BinaryFiniteDigraph.cycle domain next domain = None)
  : forall x, forall x', edge x x' -> ~ rtc edge x' x.
Proof.
  assert (ROOTS : incl domain domain).
  { intros x MEMBER. exact MEMBER. }
  obtain SPEC with ROOTS INSIDE by BinaryFiniteDigraph.cycle_spec. rewrite NONE in SPEC.
  intros x x' STEP PATH.
  assert (MEMBER : L.In x domain).
  { destruct PATH as [ | x'' x''' PATH STEP'].
    - eapply INSIDE. exact STEP.
    - eapply INSIDE. exact STEP'.
  }
  eapply SN.positive_steps_irrefl.
  - eapply SPEC. exact MEMBER.
  - econs; [exact STEP | exact PATH].
Qed.

Theorem cycle_none_sn
  (NONE : BinaryFiniteDigraph.cycle domain next domain = None)
  : SN.hasSN edge.
Proof.
  eapply RelationDigraph.finite_acyclic_hasSN with (domain := domain); [exact INSIDE | ].
  intros x x' STEP PATH. eapply cycle_none_acyclic; [exact NONE | exact STEP | exact PATH].
Defined.

Theorem cycle_none_iff
  : BinaryFiniteDigraph.cycle domain next domain = None <-> SN.hasSN edge.
Proof.
  split; [eapply cycle_none_sn | ]. intros NORMAL.
  destruct (BinaryFiniteDigraph.cycle domain next domain) as [x | ] eqn: FOUND; [ | reflexivity].
  exfalso. eapply SN.positive_steps_irrefl.
  - eapply NORMAL.
  - eapply cycle_some. exact FOUND.
Qed.
End GLOBAL.
End BinaryFiniteDigraphGlobal.

Module LabeledSearch.

Import DoNotations.
#[local] Open Scope monad_scope.

Section SEARCH.

Context {V : Type} {Label : Type} {V_hasEqDec : hasEqDec V}.
#[local] Abbreviation Edge := ((V * Label) * V)%type.
#[local] Abbreviation Row := (V * list Label)%type.
Variable edges : list Edge.

Variant edge (v : V) (v' : V) : Prop :=
  | edge_intro (label : Label)
    (EDGE : L.In ((v, label), v') edges).

Inductive walk : V -> list Label -> V -> Prop :=
  | walk_nil (v : V)
    : walk v [] v
  | walk_cons (v : V) (label : Label) (v' : V) (labels : list Label) (v'' : V)
    (EDGE : L.In ((v, label), v') edges)
    (REST : walk v' labels v'')
    : walk v (label :: labels) v''.

Lemma lookup_member (rows : list Row) (v : V) (labels : list Label)
  (FOUND : L.lookup v rows = Some labels)
  : L.In (v, labels) rows.
Proof.
  induction rows as [ | [v' labels'] rows IH]; simpl in FOUND; [discriminate | ].
  destruct (B.decide (v = v')) as [-> | NE].
  - injection FOUND as <-. now left.
  - right. now eapply IH.
Qed.

Lemma lookup_absent (rows : list Row) (v : V)
  : L.lookup v rows = None <-> ~ L.In v (map fst rows).
Proof.
  induction rows as [ | [v' labels] rows IH]; simpl; [tauto | ].
  destruct (B.decide (v = v')) as [-> | NE]; [intuition discriminate | ].
  rewrite IH. intuition congruence.
Qed.

Definition add_incoming (e : Edge) : list (V * list Edge) -> list (V * list Edge) :=
  fix go (rows : list (V * list Edge)) {struct rows} : list (V * list Edge) :=
  match rows with
  | [] => [(snd e, [e])]
  | (v, es) :: rows' => if V_hasEqDec (snd e) v then (v, e :: es) :: rows' else (v, es) :: go rows'
  end.

Definition incoming : list (V * list Edge) :=
  L.fold_right add_incoming [] edges.

Definition predecessors (rows : list (V * list Edge)) : list Row -> list Edge :=
  L.flat_map (fun row : Row => maybe [] id (L.lookup (fst row) rows)).

Lemma incoming_add (e : Edge) (rows : list (V * list Edge)) (v : V) (e' : Edge)
  : L.In e' (maybe [] id (L.lookup v (add_incoming e rows))) <-> ((v = snd e /\ e' = e) \/ L.In e' (maybe [] id (L.lookup v rows))).
Proof.
  induction rows as [ | [w es] rows IH]; simpl.
  - destruct (B.decide (v = snd e)); simpl; intuition congruence.
  - destruct (V_hasEqDec (snd e) w) as [EQ | NE]; simpl.
    + destruct (B.decide (v = w)) as [-> | NE']; simpl; intuition congruence.
    + destruct (B.decide (v = w)) as [-> | NE']; [intuition congruence | apply IH].
Qed.

Lemma incoming_spec (v : V) (e : Edge)
  : L.In e (maybe [] id (L.lookup v incoming)) <-> (L.In e edges /\ snd e = v).
Proof.
  unfold incoming. induction edges as [ | e' edges' IH]; [simpl; tauto | ].
  cbn [L.fold_right]. rewrite incoming_add, IH. simpl. intuition congruence.
Qed.

Lemma predecessors_spec (front : list Row) (e : Edge)
  : L.In e (predecessors incoming front) <-> (L.In e edges /\ L.In (snd e) (map fst front)).
Proof.
  unfold predecessors. rewrite L.in_flat_map, L.in_map_iff. split.
  - intros ([v labels] & IN & EDGE). rewrite incoming_spec in EDGE. destruct EDGE as [EDGE ->].
    split; [exact EDGE | ]. now exists (v, labels).
  - intros (EDGE & [v labels] & EQ & IN). exists (v, labels). split; [exact IN | ].
    rewrite incoming_spec. split; [exact EDGE | now symmetry].
Qed.

(** Every new word shares its tail with the previous layer. Equal sources are
    inserted just once, even when several labeled edges lead to that layer. *)
Definition extend (front : list Row) : list Edge -> list Row -> list Row :=
  fix go (todo : list Edge) (seen : list Row) {struct todo} : list Row :=
  match todo with
  | [] => seen
  | ((v, label), v') :: todo' =>
    match L.lookup v' front with
    | None => go todo' seen
    | Some labels =>
      match L.lookup v seen with
      | Some _ => go todo' seen
      | None => go todo' ((v, label :: labels) :: seen)
      end
    end
  end.

Lemma extend_keys (front : list Row) (todo : list Edge) (seen : list Row) (v : V)
  : L.In v (map fst (extend front todo seen)) <-> (L.In v (map fst seen) \/ exists label, exists v', L.In ((v, label), v') todo /\ L.In v' (map fst front)).
Proof.
  revert seen. induction todo as [ | [[x label] y] todo IH]; intros seen; simpl.
  - split; [now left | ]. intros [IN | (? & ? & BAD & _)]; tauto.
  - destruct (L.lookup y front) as [labels | ] eqn: FOUND.
    + assert (MEM : L.In y (map fst front)).
      { obtain IN with FOUND by lookup_member. exact (in_map fst _ _ IN). }
      destruct (L.lookup x seen) as [labels' | ] eqn: FOUND'.
      * assert (MEM' : L.In x (map fst seen)).
        { obtain IN with FOUND' by lookup_member. exact (in_map fst _ _ IN). }
        rewrite IH. split.
        { intros [IN | (l & w & IN & IN')]; [now left | ]. right. exists l, w. now splits; try right. }
        { intros [IN | (l & w & [EQ | IN] & IN')]; [now left | | now right; exists l, w]. injection EQ as -> -> ->. now left. }
      * rewrite IH. simpl. split.
        { intros [[EQ | IN] | (l & w & IN & IN')].
          - subst v. right. exists label, y. now splits; try left.
          - now left.
          - right. exists l, w. now splits; try right.
        }
        { intros [IN | (l & w & [EQ | IN] & IN')]; [now left; right | | now right; exists l, w]. injection EQ as -> -> ->. now left; left. }
    + rewrite lookup_absent in FOUND. rewrite IH. split.
      * intros [IN | (l & w & IN & IN')]; [now left | ]. right. exists l, w. now splits; try right.
      * intros [IN | (l & w & [EQ | IN] & IN')]; [now left | | now right; exists l, w]. injection EQ as -> -> ->. contradiction.
Qed.

Lemma predecessor_keys (front : list Row) (seen : list Row) (v : V)
  : L.In v (map fst (extend front (predecessors incoming front) seen)) <-> (L.In v (map fst seen) \/ exists label, exists v', L.In ((v, label), v') edges /\ L.In v' (map fst front)).
Proof.
  rewrite extend_keys. split.
  - intros [IN | (label & v' & IN & FRONT)]; [now left | ]. right. exists label, v'.
    rewrite predecessors_spec in IN. tauto.
  - intros [IN | (label & v' & IN & FRONT)]; [now left | ]. right. exists label, v'.
    rewrite predecessors_spec. simpl. tauto.
Qed.

Lemma extend_suffix (front : list Row) (todo : list Edge) (seen : list Row)
  : exists added, extend front todo seen = added ++ seen /\ L.NoDup (map fst added) /\ (forall v, L.In v (map fst added) -> ~ L.In v (map fst seen)).
Proof.
  revert seen. induction todo as [ | [[v label] v'] todo IH]; intros seen; simpl.
  - exists []. simpl. splits; [reflexivity | econs | tauto].
  - destruct (L.lookup v' front) as [labels | ]; [ | apply IH].
    destruct (L.lookup v seen) as [labels' | ] eqn: FOUND; [apply IH | ].
    pose proof (IH ((v, label :: labels) :: seen)) as (added & EQ & UNIQUE & FRESH).
    rewrite lookup_absent in FOUND. exists (added ++ [(v, label :: labels)]).
    rewrite EQ, <- app_assoc, map_app. simpl. splits; [reflexivity | | ].
    + apply NoDup_app; repeat split; auto using NoDup_nil, NoDup_cons.
      intros w IN [EQ' | []]. subst w. eapply FRESH; [exact IN | now left].
    + intros w IN IN'. rewrite in_app_iff in IN. destruct IN as [IN | [<- | []]].
      * eapply FRESH; [exact IN | now right].
      * contradiction.
Qed.

(** Each frontier vertex is new. Its incoming row is therefore visited once
    throughout the search. The first word stored at a source is kept. *)
Definition step : (list Row * list Row) -> (list Row * list Row) + list Row :=
  let HACK go := go incoming in
  HACK $ fun rows => fun '(seen, front) =>
  let seen' := extend front (predecessors rows front) seen in
  match seen' with
  | [] => inr seen
  | (v, _) :: _ =>
    match L.lookup v seen with
    | Some _ => inr seen
    | None => inl (seen', firstn (length seen' - length seen) seen')
    end
  end.

Lemma step_view (seen : list Row) (front : list Row)
  : exists added, extend front (predecessors incoming front) seen = added ++ seen /\ L.NoDup (map fst added) /\ (forall v, L.In v (map fst added) -> ~ L.In v (map fst seen)) /\ step (seen, front) = match added with [] => inr seen | _ :: _ => inl (added ++ seen, added) end.
Proof.
  pose proof (extend_suffix front (predecessors incoming front) seen) as (added & EQ & UNIQUE & FRESH).
  exists added. splits; try assumption. unfold step, B.dollar. rewrite EQ.
  destruct added as [ | [v labels] added].
  - simpl. destruct seen as [ | [v labels] seen]; simpl; [reflexivity | ].
    destruct (B.decide (v = v)); congruence.
  - assert (NONE : L.lookup v seen = None).
    { rewrite lookup_absent. eapply FRESH. now left. }
    cbn [app]. rewrite NONE.
    assert (LEN : length ((v, labels) :: added ++ seen) - length seen = length ((v, labels) :: added)).
    { simpl length. rewrite length_app. lia. }
    rewrite LEN.
    f_equal. f_equal. change (firstn (length ((v, labels) :: added)) (((v, labels) :: added) ++ seen) = (v, labels) :: added).
    now rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r.
Qed.

Lemma step_hasSN
  : SN.hasSN (SN.step_relation step).
Proof.
  eapply SN.inverse_image_hasSN with (f := fun st : list Row * list Row => fun v => L.In v (map fst (fst st))) (R' := SN.finite_growth (map (fun e : Edge => fst (fst e)) edges)).
  - intros [seen front] st' NEXT. pose proof (step_view seen front) as (added & EQ & UNIQUE & FRESH & STEP).
    change (step (seen, front) = inl st') in NEXT. rewrite STEP in NEXT.
    destruct added as [ | [v labels] added]; [discriminate | ]. injection NEXT as <-.
    assert (IN : L.In v (map fst (extend front (predecessors incoming front) seen))) by now rewrite EQ; left.
    rewrite predecessor_keys in IN. assert (NEW : ~ L.In v (map fst seen)) by now eapply FRESH; left.
    destruct IN as [BAD | (label & v' & IN & _)]; [contradiction | ].
    eapply SN.finite_growth_intro with (x := v).
    + rewrite in_map_iff. now exists ((v, label), v').
    + exact NEW.
    + now left.
    + simpl. intros w MEMBER. right. rewrite map_app, in_app_iff. now right.
  - apply SN.finite_growth_hasSN.
Defined.

Definition table (target : V) : list Row :=
  let seed := [(target, [])] in
  SN.run step (seed, seed) (SN.sn_intro_generator 20 step_hasSN (seed, seed)).

Lemma extend_preserves (front : list Row) (todo : list Edge) (seen : list Row) (P : Row -> Prop)
  (KNOWN : forall row, L.In row seen -> P row)
  (NEW : forall v, forall label, forall v', forall labels, L.In ((v, label), v') todo -> L.In (v', labels) front -> P (v, label :: labels))
  : forall row, L.In row (extend front todo seen) -> P row.
Proof.
  revert seen KNOWN NEW. induction todo as [ | [[v label] v'] todo IH]; intros seen KNOWN NEW; simpl; [exact KNOWN | ].
  destruct (L.lookup v' front) as [labels | ] eqn: FOUND.
  - destruct (L.lookup v seen); eapply IH; try exact KNOWN; try now intros; eapply NEW; eauto using in_cons.
    intros row [<- | IN]; [ | now eapply KNOWN]. eapply NEW; [now left | now eapply lookup_member].
  - eapply IH; [exact KNOWN | ]. intros. eapply NEW; eauto using in_cons.
Qed.

Section PROPERTIES.

Variable target : V.
Variable domain : list V.
Hypothesis ROOT : L.In target domain.
Hypothesis SOURCES : forall v, forall label, forall v', L.In ((v, label), v') edges -> L.In v domain.

Variant invariant (seen : list Row) (front : list Row) : Prop :=
  | invariant_intro
    (SEED : L.In target (map fst seen))
    (UNIQUE : L.NoDup (map fst seen))
    (INSIDE : L.incl (map fst seen) domain)
    (WORDS : forall v, forall labels, L.In (v, labels) seen -> walk v labels target /\ length labels < length seen)
    (FRONT : L.incl front seen)
    (TODO : forall v, forall v', edge v v' -> L.In v' (map fst seen) -> L.In v (map fst seen) \/ L.In v' (map fst front)).

Lemma invariant_extend (seen : list Row) (front : list Row) (added : list Row)
  (VALID : invariant seen front)
  (EXT : extend front (predecessors incoming front) seen = added ++ seen)
  (UNIQUE' : L.NoDup (map fst added))
  (FRESH : forall v, L.In v (map fst added) -> ~ L.In v (map fst seen))
  (NEW : added ≠ [])
  : invariant (added ++ seen) added.
Proof.
  destruct VALID as [SEED UNIQUE INSIDE WORDS FRONT TODO]. econs.
  - rewrite map_app, in_app_iff. now right.
  - rewrite map_app. now apply NoDup_app.
  - intros v MEMBER. rewrite <- EXT, predecessor_keys in MEMBER.
    destruct MEMBER as [MEMBER | (label & v' & MEMBER & _)]; [now apply INSIDE | exact (SOURCES v label v' MEMBER)].
  - intros v labels MEMBER.
    assert (GROW : length seen < length (added ++ seen)).
    { rewrite length_app. destruct added; [contradiction | simpl; lia]. }
    rewrite <- EXT in MEMBER. eapply extend_preserves with (P := fun row => walk (fst row) (snd row) target /\ length (snd row) < length (added ++ seen)) in MEMBER.
    + exact MEMBER.
    + intros [v' labels'] IN. obtain [PATH LEN] with IN by WORDS. split; [exact PATH | simpl; lia].
    + intros v' label v'' labels' EDGE IN. obtain IN' with IN by FRONT. rewrite predecessors_spec in EDGE. destruct EDGE as [EDGE _].
      obtain [PATH LEN] with IN' by WORDS. split; [now econs 2; eauto | simpl; lia].
  - intros row IN. rewrite in_app_iff. now left.
  - intros v v' [label EDGE] IN. rewrite map_app, in_app_iff in IN. destruct IN as [IN | IN]; [now right | ].
    assert (STEP : edge v v') by now exists label.
    obtain [OLD | ACTIVE] with STEP IN by TODO; left.
    + rewrite map_app, in_app_iff. now right.
    + rewrite <- EXT, predecessor_keys. right. now exists label, v'.
Qed.

Theorem table_spec
  : L.NoDup (map fst (table target)) /\ L.incl (map fst (table target)) domain /\ (forall v, forall labels, L.In (v, labels) (table target) -> walk v labels target /\ length labels < length domain) /\ (forall v, rtc edge v target -> L.In v (map fst (table target))).
Proof.
  set (seed := [(target, @nil Label)]).
  pose proof (SN.run_sound step (seed, seed) (SN.sn_intro_generator 20 step_hasSN (seed, seed))) as RUN.
  change (SN.evaluates step (seed, seed) (table target)) in RUN.
  assert (VALID : invariant seed seed).
  { unfold seed. econs.
    - now left.
    - repeat econs. tauto.
    - intros v [<- | []]. exact ROOT.
    - intros v labels [EQ | []]. injection EQ as <- <-. split; [econs 1 | simpl; lia].
    - intros row IN. exact IN.
    - intros v v' EDGE IN. now right.
  }
  remember (seed, seed) as st. replace seed with (fst st) in VALID at 1 by now subst st.
  replace seed with (snd st) in VALID at 1 by now subst st. clear Heqst.
  induction RUN as [st result STOP | st st' result NEXT REST IH].
  - destruct st as [seen front]. simpl in VALID. destruct VALID as [SEED UNIQUE INSIDE WORDS FRONT TODO].
    pose proof (step_view seen front) as (added & EXT & _ & _ & STEP). rewrite STEP in STOP.
    destruct added as [ | row added]; [ | discriminate]. injection STOP as <-. simpl in EXT.
    assert (CLOSED : forall v, forall v', edge v v' -> L.In v' (map fst seen) -> L.In v (map fst seen)).
    { intros v v' EDGE IN. obtain [OLD | ACTIVE] with EDGE IN by TODO; [exact OLD | ].
      destruct EDGE as [label EDGE]. rewrite <- EXT at 1. rewrite predecessor_keys. right. now exists label, v'.
    }
    splits; try assumption.
    + intros v labels IN. obtain [PATH LEN] with IN by WORDS.
      split; [exact PATH | ]. obtain LE with UNIQUE INSIDE by NoDup_incl_length. now rewrite length_map in LE; lia.
    + intros v REACH.
      assert (BACK : forall x, forall y, rtc edge x y -> L.In y (map fst seen) -> L.In x (map fst seen)).
      { intros x y PATH. induction PATH; intros IN; [exact IN | ]. eapply IHPATH. eapply CLOSED; eassumption. }
      exact (BACK v target REACH SEED).
  - destruct st as [seen front]. simpl in VALID.
    pose proof (step_view seen front) as (added & EXT & UNIQUE & FRESH & STEP). rewrite STEP in NEXT.
    destruct added as [ | row added]; [discriminate | ]. injection NEXT as <-. eapply IH.
    eapply invariant_extend with (added := row :: added) (seen := seen); eauto. discriminate.
Qed.

End PROPERTIES.

Definition cycle_from (target : V) (rows : list Row) : list Edge -> option (list Label) :=
  fix go (todo : list Edge) {struct todo} : option (list Label) :=
  match todo with
  | [] => None
  | ((v, label), v') :: todo' =>
    if V_hasEqDec target v then
      match L.lookup v' rows with
      | Some labels => Some (label :: labels)
      | None => go todo'
      end
    else
      go todo'
  end.

Definition paths (initial : V) (target : V) : option (list Label * list Label) := do
  let rows := table target;
  'stem <- L.lookup initial rows;
  'loop <- cycle_from target rows edges;
  ret (stem, loop).

Lemma cycle_from_some (target : V) (rows : list Row) (todo : list Edge) (loop : list Label)
  (FOUND : cycle_from target rows todo = Some loop)
  : exists label, exists v, exists labels, L.In ((target, label), v) todo /\ L.lookup v rows = Some labels /\ loop = label :: labels.
Proof.
  induction todo as [ | [[v label] v'] todo IH]; simpl in FOUND; [discriminate | ].
  destruct (V_hasEqDec target v) as [<- | NE].
  - destruct (L.lookup v' rows) as [labels | ] eqn: LOOK.
    + injection FOUND as <-. exists label, v', labels. splits; [now left | exact LOOK | reflexivity].
    + obtain (label' & w & labels & IN & EQ & ->) with FOUND by IH. exists label', w, labels. now splits; try right.
  - obtain (label' & w & labels & IN & EQ & ->) with FOUND by IH. exists label', w, labels. now splits; try right.
Qed.

Lemma cycle_from_complete (target : V) (rows : list Row) (todo : list Edge) (label : Label) (v : V)
  (EDGE : L.In ((target, label), v) todo)
  (IN : L.In v (map fst rows))
  : exists loop, cycle_from target rows todo = Some loop.
Proof.
  induction todo as [ | [[w l] w'] todo IH]; simpl in *; [contradiction | ].
  destruct (V_hasEqDec target w) as [<- | NE].
  - destruct (L.lookup w' rows) as [labels | ] eqn: LOOK; [now exists (l :: labels) | ].
    destruct EDGE as [EQ | EDGE]; [ | now eapply IH]. injection EQ as -> ->. rewrite lookup_absent in LOOK. contradiction.
  - destruct EDGE as [EQ | EDGE]; [ | now eapply IH]. injection EQ as -> -> ->. contradiction.
Qed.

Theorem paths_bound (initial : V) (target : V) (stem : list Label) (loop : list Label) (domain : list V)
  (ROOT : L.In target domain)
  (SOURCES : forall v, forall label, forall v', L.In ((v, label), v') edges -> L.In v domain)
  (FOUND : paths initial target = Some (stem, loop))
  : walk initial stem target /\ walk target loop target /\ loop ≠ [] /\ length stem < length domain /\ length loop <= length domain.
Proof.
  unfold paths in FOUND. destruct (L.lookup initial (table target)) as [labels | ] eqn: STEM; [ | discriminate].
  destruct (cycle_from target (table target) edges) as [labels' | ] eqn: LOOP; [ | discriminate]. injection FOUND as <- <-.
  pose proof (table_spec target domain ROOT SOURCES) as (_ & _ & WORDS & _).
  obtain IN with STEM by lookup_member. obtain [PATH LEN] with IN by WORDS.
  obtain (label & v & rest & EDGE & LOOK & ->) with LOOP by cycle_from_some.
  obtain IN' with LOOK by lookup_member. obtain [PATH' LEN'] with IN' by WORDS.
  splits; try assumption; try discriminate. econs 2; eassumption.
Qed.

Theorem paths_complete (initial : V) (target : V)
  (REACH : rtc edge initial target)
  (CYCLE : positive_steps edge target target)
  : exists stem, exists loop, paths initial target = Some (stem, loop) /\ walk initial stem target /\ walk target loop target /\ loop ≠ [].
Proof.
  set (domain := target :: map (fun e : Edge => fst (fst e)) edges).
  assert (ROOT : L.In target domain) by now left.
  assert (SOURCES : forall v, forall label, forall v', L.In ((v, label), v') edges -> L.In v domain).
  { intros v label v' IN. right. rewrite in_map_iff. now exists ((v, label), v'). }
  pose proof (table_spec target domain ROOT SOURCES) as (_ & _ & _ & COMPLETE).
  destruct CYCLE as [v [label EDGE] REST]. obtain IN with REST by COMPLETE.
  obtain (loop & LOOP) with EDGE IN by cycle_from_complete. obtain IN' with REACH by COMPLETE.
  destruct (L.lookup initial (table target)) as [stem | ] eqn: STEM.
  - assert (FOUND : paths initial target = Some (stem, loop)) by now unfold paths; rewrite STEM, LOOP.
    obtain [PATH [PATH' [POS _]]] with ROOT SOURCES FOUND by paths_bound. exists stem, loop. now splits.
  - rewrite lookup_absent in STEM. contradiction.
Qed.

End SEARCH.

End LabeledSearch.
