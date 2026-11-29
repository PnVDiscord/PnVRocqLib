Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.BinaryTrie.
Require Import PnV.Data.Graph.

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
    (COLORS : forall x, member x st.(seen) <-> member x st.(black) \/ L.In x st.(active))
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
  : L.In x (HSet.elements live_set) <-> frozen x = true /\ rtc edge initial x.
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
  : L.In x' (live_next x) <-> L.In x (HSet.elements live_set) /\ edge x x' /\ L.In x' (HSet.elements live_set).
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
