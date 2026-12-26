Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.ClassicalFacts.
Require Import PnV.Prelude.X.

#[local] Infix "\in" := E.In : type_scope.
#[local] Infix "\subseteq" := E.isSubsetOf : type_scope.

(** Closed and clopen sets are defined relative to the ambient topology. *)
Definition isClosed {A : Type} {TOPOLOGY : topology A} (U : ensemble A) : Prop :=
  isOpen (E.complement U).

Variant isClopen {A : Type} {TOPOLOGY : topology A} (U : ensemble A) : Prop :=
  | isClopen_intro
    (OPEN : isOpen U)
    (CLOSED : isClosed U)
    : isClopen U.

#[global]
Add Parametric Morphism {A : Type} {TOPOLOGY : topology A}
  : (@isClosed A TOPOLOGY) with signature (eqProp ==> iff)
  as isClosed_compatWith_eqProp.
Proof.
  intros U V EQ. unfold isClosed. now rewrite EQ.
Qed.

#[global]
Add Parametric Morphism {A : Type} {TOPOLOGY : topology A}
  : (@isClopen A TOPOLOGY) with signature (eqProp ==> iff)
  as isClopen_compatWith_eqProp.
Proof.
  intros U V EQ. split.
  - intros [OPEN CLOSED]. split; [now rewrite <- EQ | now rewrite <- EQ].
  - intros [OPEN CLOSED]. split; [now rewrite EQ | now rewrite EQ].
Qed.

Lemma union_in_T {A : Type} {TOPOLOGY : topology A} (U : ensemble A) (V : ensemble A)
  (OPEN1 : isOpen U)
  (OPEN2 : isOpen V)
  : isOpen (E.union U V).
Proof.
  eapply isOpen_compatWith_ext_eq with (O1 := E.unions (fun O => O = U \/ O = V)).
  - apply unions_in_T. intros O [-> | ->]; assumption.
  - intros x. rewrite E.in_unions_iff, E.in_union_iff.
    split.
    + intros [O [IN [-> | ->]]]; auto.
    + intros [IN | IN].
      * exists U. split; [exact IN | left; reflexivity].
      * exists V. split; [exact IN | right; reflexivity].
Qed.

Lemma empty_isClosed {A : Type} {TOPOLOGY : topology A}
  : isClosed (@E.empty A).
Proof.
  unfold isClosed. eapply isOpen_compatWith_ext_eq with (O1 := E.full).
  - apply full_in_T.
  - intros x. rewrite E.in_full_iff, E.in_complement_iff, E.in_empty_iff. tauto.
Qed.

Lemma full_isClosed {A : Type} {TOPOLOGY : topology A}
  : isClosed (@E.full A).
Proof.
  unfold isClosed. eapply isOpen_compatWith_ext_eq with (O1 := E.empty).
  - apply empty_in_T.
  - intros x. rewrite E.in_empty_iff, E.in_complement_iff, E.in_full_iff. tauto.
Qed.

Lemma empty_isClopen {A : Type} {TOPOLOGY : topology A}
  : isClopen (@E.empty A).
Proof.
  split; [apply empty_in_T | apply empty_isClosed].
Qed.

Lemma full_isClopen {A : Type} {TOPOLOGY : topology A}
  : isClopen (@E.full A).
Proof.
  split; [apply full_in_T | apply full_isClosed].
Qed.

Lemma union_isClosed {A : Type} {TOPOLOGY : topology A} (U : ensemble A) (V : ensemble A)
  (CLOSED1 : isClosed U)
  (CLOSED2 : isClosed V)
  : isClosed (E.union U V).
Proof.
  unfold isClosed in *. eapply isOpen_compatWith_ext_eq with (O1 := E.intersection (E.complement U) (E.complement V)).
  - now apply intersection_in_T.
  - intros x. rewrite E.in_intersection_iff, !E.in_complement_iff, E.in_union_iff. tauto.
Qed.

Lemma union_isClopen {A : Type} {TOPOLOGY : topology A} (U : ensemble A) (V : ensemble A)
  (CLOPEN1 : isClopen U)
  (CLOPEN2 : isClopen V)
  : isClopen (E.union U V).
Proof.
  destruct CLOPEN1, CLOPEN2. split; [now apply union_in_T | now apply union_isClosed].
Qed.

Section CLASSICAL_CLOSED_SETS.

Context {A : Type} {TOPOLOGY : topology A}.

Lemma complement_isClosed (U : ensemble A)
  (OPEN : isOpen U)
  : isClosed (E.complement U).
Proof.
  unfold isClosed. eapply isOpen_compatWith_ext_eq with (O1 := U); [exact OPEN | ].
  intros x. rewrite !E.in_complement_iff.
  destruct (classic (x \in U)); tauto.
Qed.

Lemma complement_isClopen (U : ensemble A)
  (CLOPEN : isClopen U)
  : isClopen (E.complement U).
Proof.
  destruct CLOPEN as [OPEN CLOSED]. split; [exact CLOSED | now apply complement_isClosed].
Qed.

Lemma intersection_isClosed (U : ensemble A) (V : ensemble A)
  (CLOSED1 : isClosed U)
  (CLOSED2 : isClosed V)
  : isClosed (E.intersection U V).
Proof.
  unfold isClosed in *. eapply isOpen_compatWith_ext_eq with (O1 := E.union (E.complement U) (E.complement V)).
  - now apply union_in_T.
  - intros x. rewrite E.in_union_iff, !E.in_complement_iff, E.in_intersection_iff.
    destruct (classic (x \in U)); tauto.
Qed.

Lemma intersection_isClopen (U : ensemble A) (V : ensemble A)
  (CLOPEN1 : isClopen U)
  (CLOPEN2 : isClopen V)
  : isClopen (E.intersection U V).
Proof.
  destruct CLOPEN1, CLOPEN2. split; [now apply intersection_in_T | now apply intersection_isClosed].
Qed.

Lemma intersections_isClosed (Cs : ensemble (ensemble A))
  (CLOSEDs : forall C, C \in Cs -> isClosed C)
  : isClosed (E.intersections Cs).
Proof.
  unfold isClosed. eapply isOpen_compatWith_ext_eq with (O1 := E.unions (E.image E.complement Cs)).
  - apply unions_in_T. intros O [C -> IN]. now apply CLOSEDs.
  - intros x. rewrite E.in_unions_iff, E.in_complement_iff, E.in_intersections_iff.
    split.
    + intros [O [IN [C EQ IN_C]]] ALL. subst O. exact (IN (ALL C IN_C)).
    + intros NOT_ALL.
      destruct (classic (exists C, C \in Cs /\ ~ x \in C)) as [EX | NO_EX].
      * destruct EX as [C [IN_C NOT_IN]]. exists (E.complement C). split; [exact NOT_IN | ].
        econstructor; [reflexivity | exact IN_C].
      * exfalso. apply NOT_ALL. intros C IN_C.
        destruct (classic (x \in C)) as [IN | NOT_IN]; [exact IN | ].
        exfalso. apply NO_EX. exists C. auto.
Qed.

End CLASSICAL_CLOSED_SETS.

(** Continuity uses the topologies explicitly when the source and target differ. *)
Lemma identity_isContinuous {A : Type} {TOPOLOGY : topology A}
  : @isContinuous A A TOPOLOGY TOPOLOGY (fun x => x).
Proof.
  intros U OPEN. eapply isOpen_compatWith_ext_eq with (O1 := U); [exact OPEN | ].
  intros x. rewrite E.in_preimage_iff. split; [intros IN; exists x; auto | intros [y [-> IN]]; exact IN].
Qed.

Lemma compose_isContinuous {A : Type} {B : Type} {C : Type} {A_topology : topology A} {B_topology : topology B} {C_topology : topology C} (f : A -> B) (g : B -> C)
  (CONT_f : @isContinuous A B A_topology B_topology f)
  (CONT_g : @isContinuous B C B_topology C_topology g)
  : @isContinuous A C A_topology C_topology (fun x => g (f x)).
Proof.
  intros U OPEN. eapply isOpen_compatWith_ext_eq with (O1 := E.preimage f (E.preimage g U)).
  - exact (CONT_f _ (CONT_g _ OPEN)).
  - intros x. rewrite !E.in_preimage_iff. split.
    + intros [y [-> [z EQ IN]]]. exists z. auto.
    + intros [z [-> IN]]. exists (f x). split; [reflexivity | ].
      econstructor; [reflexivity | exact IN].
Qed.

Lemma preimage_isClosed {A : Type} {B : Type} {A_topology : topology A} {B_topology : topology B} (f : A -> B) (U : ensemble B)
  (CONT : @isContinuous A B A_topology B_topology f)
  (CLOSED : @isClosed B B_topology U)
  : @isClosed A A_topology (E.preimage f U).
Proof.
  unfold isClosed in *. eapply isOpen_compatWith_ext_eq with (O1 := E.preimage f (E.complement U)).
  - exact (CONT _ CLOSED).
  - intros x. rewrite E.in_preimage_iff, E.in_complement_iff, E.in_preimage_iff.
    split.
    + intros [y [-> NOT_IN]] [z [-> IN]]. exact (NOT_IN IN).
    + intros NOT_IN. exists (f x). split; [reflexivity | ].
      intros IN. apply NOT_IN. exists (f x). auto.
Qed.

Lemma preimage_isClopen {A : Type} {B : Type} {A_topology : topology A} {B_topology : topology B} (f : A -> B) (U : ensemble B)
  (CONT : @isContinuous A B A_topology B_topology f)
  (CLOPEN : @isClopen B B_topology U)
  : @isClopen A A_topology (E.preimage f U).
Proof.
  destruct CLOPEN as [OPEN CLOSED]. split.
  - exact (CONT _ OPEN).
  - exact (preimage_isClosed f U CONT CLOSED).
Qed.

(** A basis describes opens by local refinement, without choosing witnesses. *)
Definition basisOpen {A : Type} (B : ensemble (ensemble A)) (U : ensemble A) : Prop :=
  forall x, x \in U -> exists V, V \in B /\ x \in V /\ V \subseteq U.

Definition isBasis {A : Type} {TOPOLOGY : topology A} (B : ensemble (ensemble A)) : Prop :=
  forall U, isOpen U <-> basisOpen B U.

Lemma basisOpen_isOpen {A : Type} {TOPOLOGY : topology A} (B : ensemble (ensemble A)) (U : ensemble A)
  (OPEN : forall V, V \in B -> isOpen V)
  (COVER : basisOpen B U)
  : isOpen U.
Proof.
  eapply isOpen_compatWith_ext_eq with (O1 := E.unions (fun V => V \in B /\ V \subseteq U)).
  - apply unions_in_T. intros V [IN_B _]. now apply OPEN.
  - intros x. split.
    + intros [V IN [_ SUB]]. exact (SUB x IN).
    + intros IN. destruct (COVER x IN) as [V [IN_B [IN_V SUB]]].
      exists V; [exact IN_V | split; assumption].
Qed.

Class AxiomsForBasis {A : Type} (B : ensemble (ensemble A)) : Prop :=
  { basis_covers : forall x, exists V, V \in B /\ x \in V
  ; basis_intersection_refinement : forall U, forall V, forall x, U \in B -> V \in B -> x \in U -> x \in V -> exists W, W \in B /\ x \in W /\ W \subseteq E.intersection U V
  }.

Lemma basisOpen_axioms {A : Type} (B : ensemble (ensemble A))
  (AX : AxiomsForBasis B)
  : AxiomsForOpenSets A (basisOpen B).
Proof.
  destruct AX as [COVER REFINE]. constructor.
  - intros x _. destruct (COVER x) as [V [IN_B IN]]. exists V.
    split; [exact IN_B | ]. split; [exact IN | ]. intros y _. constructor.
  - intros Os OPENs x [U IN IN_Os].
    destruct (OPENs U IN_Os x IN) as [V [IN_B [IN_V SUB]]].
    exists V. split; [exact IN_B | ]. split; [exact IN_V | ].
    intros y IN_y. exists U; [exact (SUB y IN_y) | exact IN_Os].
  - intros U V OPEN_U OPEN_V x [IN_U IN_V].
    destruct (OPEN_U x IN_U) as [U' [B_U' [IN_U' SUB_U]]].
    destruct (OPEN_V x IN_V) as [V' [B_V' [IN_V' SUB_V]]].
    destruct (REFINE U' V' x B_U' B_V' IN_U' IN_V') as [W [B_W [IN_W SUB_W]]].
    exists W. split; [exact B_W | ]. split; [exact IN_W | ]. intros y IN_y.
    destruct (SUB_W y IN_y) as [IN1 IN2]. constructor; auto.
  - intros U V OPEN EQ x IN. destruct (OPEN x (proj2 (EQ x) IN)) as [W [B_W [IN_W SUB]]].
    exists W. split; [exact B_W | ]. split; [exact IN_W | ]. intros y IN_y. apply EQ, SUB, IN_y.
Qed.

Definition topologyFromBasis {A : Type} (B : ensemble (ensemble A)) (AX : AxiomsForBasis B) : topology A :=
  {| isOpen := basisOpen B; AxiomsForTopology := basisOpen_axioms B AX |}.

Lemma topologyFromBasis_isBasis {A : Type} (B : ensemble (ensemble A))
  (AX : AxiomsForBasis B)
  : @isBasis A (topologyFromBasis B AX) B.
Proof.
  intros U. reflexivity.
Qed.

Lemma basis_isOpen {A : Type} {TOPOLOGY : topology A} (B : ensemble (ensemble A)) (U : ensemble A)
  (BASIS : isBasis B)
  (IN_B : U \in B)
  : isOpen U.
Proof.
  apply BASIS. intros x IN. exists U. repeat split; assumption || reflexivity.
Qed.

Lemma basis_refinement {A : Type} {TOPOLOGY : topology A} (B : ensemble (ensemble A)) (U : ensemble A) (x : A)
  (BASIS : isBasis B)
  (OPEN : isOpen U)
  (IN : x \in U)
  : exists V, V \in B /\ x \in V /\ V \subseteq U.
Proof.
  exact (proj1 (BASIS U) OPEN x IN).
Qed.

Lemma open_eq_unions_basis {A : Type} {TOPOLOGY : topology A} (B : ensemble (ensemble A)) (U : ensemble A)
  (BASIS : isBasis B)
  (OPEN : isOpen U)
  : U == E.unions (fun V => V \in B /\ V \subseteq U).
Proof.
  intros x. split.
  - intros IN. destruct (basis_refinement B U x BASIS OPEN IN) as [V [B_V [IN_V SUB]]].
    exists V; [exact IN_V | split; assumption].
  - intros [V IN_V [_ SUB]]. exact (SUB x IN_V).
Qed.

Lemma isContinuous_iff_on_basis {A : Type} {C : Type} {A_topology : topology A} {C_topology : topology C} (B : ensemble (ensemble C)) (f : A -> C)
  (BASIS : @isBasis C C_topology B)
  : @isContinuous A C A_topology C_topology f <-> (forall V, V \in B -> @isOpen A A_topology (E.preimage f V)).
Proof.
  split.
  - intros CONT V IN. apply CONT. exact (basis_isOpen B V BASIS IN).
  - intros BASIC U OPEN. eapply isOpen_compatWith_ext_eq with (O1 := E.unions (E.image (E.preimage f) (fun V => V \in B /\ V \subseteq U))).
    + apply unions_in_T. intros W [V -> [IN_B _]]. now apply BASIC.
    + intros x. split.
      * intros [W IN_W [V EQ [_ SUB]]]. subst W.
        destruct IN_W as [y -> IN]. econstructor; [reflexivity | now apply SUB].
      * intros [y -> IN].
        destruct (basis_refinement B U (f x) BASIS OPEN IN) as [V [B_V [IN_V SUB]]].
        exists (E.preimage f V).
        { econstructor; [reflexivity | exact IN_V]. }
        { econstructor; [reflexivity | split; assumption]. }
Qed.

(** The empty list supplies the full set, so no covering condition is needed. *)
Definition finiteIntersections {A : Type} (S : ensemble (ensemble A)) (V : ensemble A) : Prop :=
  exists Us : list (ensemble A), L.is_finsubset_of Us S /\ V == E.intersections (E.fromList Us).

Lemma finiteIntersections_axioms {A : Type} (S : ensemble (ensemble A))
  : AxiomsForBasis (finiteIntersections S).
Proof.
  constructor.
  - intros x. exists (E.intersections (E.fromList [])). split.
    + exists []. split; [intros U [] | reflexivity].
    + intros U [].
  - intros U V x [Us [SUB_U EQ_U]] [Vs [SUB_V EQ_V]] IN_U IN_V.
    exists (E.intersections (E.fromList (Us ++ Vs))). split.
    + exists (Us ++ Vs). split; [ | reflexivity].
      intros W IN. rewrite in_app_iff in IN. destruct IN; auto.
    + split.
      * intros W IN. setoid_rewrite in_app_iff in IN. destruct IN as [IN | IN].
        { exact (proj1 (EQ_U x) IN_U W IN). }
        { exact (proj1 (EQ_V x) IN_V W IN). }
      * intros y IN. constructor.
        { apply EQ_U. intros W IN_W. apply IN. setoid_rewrite in_app_iff. now left. }
        { apply EQ_V. intros W IN_W. apply IN. setoid_rewrite in_app_iff. now right. }
Qed.

Definition topologyFromSubbasis {A : Type} (S : ensemble (ensemble A)) : topology A :=
  topologyFromBasis (finiteIntersections S) (finiteIntersections_axioms S).

Lemma topologyFromSubbasis_isBasis {A : Type} (S : ensemble (ensemble A))
  : @isBasis A (topologyFromSubbasis S) (finiteIntersections S).
Proof.
  apply topologyFromBasis_isBasis.
Qed.

Lemma subbasis_isOpen {A : Type} (S : ensemble (ensemble A)) (U : ensemble A)
  (IN_S : U \in S)
  : @isOpen A (topologyFromSubbasis S) U.
Proof.
  apply basis_isOpen with (BASIS := topologyFromSubbasis_isBasis S).
  exists [U]. split.
  - intros V [-> | []]. exact IN_S.
  - intros x. split.
    + intros IN V [-> | []]. exact IN.
    + intros IN. apply IN. now left.
Qed.

Lemma list_intersections_in_T {A : Type} {TOPOLOGY : topology A} (Us : list (ensemble A))
  (OPENs : forall U, L.In U Us -> isOpen U)
  : isOpen (E.intersections (E.fromList Us)).
Proof.
  induction Us as [ | U Us IH].
  - eapply isOpen_compatWith_ext_eq with (O1 := E.full); [apply full_in_T | ].
    intros x. split; [intros _ V [] | intros _; constructor].
  - eapply isOpen_compatWith_ext_eq with (O1 := E.intersection U (E.intersections (E.fromList Us))).
    + apply intersection_in_T; [apply OPENs; now left | apply IH; intros V IN; apply OPENs; now right].
    + intros x. split.
      * intros [IN_U IN_Us] V [-> | IN]; auto.
      * intros IN. constructor; [apply IN; now left | intros V IN_V; apply IN; now right].
Qed.

Lemma finiteIntersections_isOpen {A : Type} {TOPOLOGY : topology A} (S : ensemble (ensemble A)) (V : ensemble A)
  (OPENs : forall U, U \in S -> isOpen U)
  (IN : V \in finiteIntersections S)
  : isOpen V.
Proof.
  destruct IN as [Us [SUB EQ]]. rewrite EQ. apply list_intersections_in_T.
  intros U IN. apply OPENs, SUB, IN.
Qed.

Lemma topologyFromSubbasis_coarsest {A : Type} (S : ensemble (ensemble A)) (TOPOLOGY : topology A)
  (OPENs : forall V, V \in S -> @isOpen A TOPOLOGY V)
  : forall U, @isOpen A (topologyFromSubbasis S) U -> @isOpen A TOPOLOGY U.
Proof.
  intros U OPEN. pose proof (topologyFromSubbasis_isBasis S) as BASIS.
  rewrite @open_eq_unions_basis with (TOPOLOGY := topologyFromSubbasis S) (B := finiteIntersections S) (U := U) by assumption.
  apply unions_in_T. intros V [IN _]. exact (finiteIntersections_isOpen S V OPENs IN).
Qed.

Lemma topologyFromSubbasis_universal {A : Type} (S : ensemble (ensemble A)) (TOPOLOGY : topology A)
  : (forall U, @isOpen A (topologyFromSubbasis S) U -> @isOpen A TOPOLOGY U) <-> (forall V, V \in S -> @isOpen A TOPOLOGY V).
Proof.
  split.
  - intros FINER V IN. apply FINER. now apply subbasis_isOpen.
  - apply topologyFromSubbasis_coarsest.
Qed.

(** Compactness uses finite lists of members of an open cover. *)
Definition isCompact {A : Type} {TOPOLOGY : topology A} (K : ensemble A) : Prop :=
  forall Os : ensemble (ensemble A),
    (forall O, O \in Os -> isOpen O) -> K \subseteq E.unions Os ->
    exists Us : list (ensemble A),
      L.is_finsubset_of Us Os /\ K \subseteq E.unions (E.fromList Us).

Definition isCompactSpace {A : Type} {TOPOLOGY : topology A} : Prop :=
  isCompact (@E.full A).

#[global]
Add Parametric Morphism {A : Type} {TOPOLOGY : topology A}
  : (@isCompact A TOPOLOGY) with signature (eqProp ==> iff)
  as isCompact_compatWith_eqProp.
Proof.
  intros K1 K2 EQ. unfold isCompact. split; intros COMPACT Os OPEN COVER.
  - destruct (COMPACT Os OPEN) as [Us [SUB FINITE]].
    + intros x IN. apply COVER. now apply EQ.
    + exists Us. split; [exact SUB | ]. intros x IN. apply FINITE. now apply EQ.
  - destruct (COMPACT Os OPEN) as [Us [SUB FINITE]].
    + intros x IN. apply COVER. now apply EQ.
    + exists Us. split; [exact SUB | ]. intros x IN. apply FINITE. now apply EQ.
Qed.

Lemma empty_isCompact {A : Type} {TOPOLOGY : topology A}
  : isCompact (@E.empty A).
Proof.
  intros Os OPEN COVER. exists []. split; intros x IN; inversion IN.
Qed.

Lemma singleton_isCompact {A : Type} {TOPOLOGY : topology A} (x : A)
  : isCompact (E.singleton x).
Proof.
  intros Os OPEN COVER.
  destruct (COVER x (E.In_singleton x)) as [O IN MEMBER].
  exists [O]. split.
  - intros U [EQ | []]. now subst U.
  - intros y IN_SINGLE. inversion IN_SINGLE; subst.
    eapply E.In_unions with (X := O); [exact IN | now left].
Qed.

Lemma union_isCompact {A : Type} {TOPOLOGY : topology A} (K1 : ensemble A) (K2 : ensemble A)
  (COMPACT1 : isCompact K1)
  (COMPACT2 : isCompact K2)
  : isCompact (E.union K1 K2).
Proof.
  intros Os OPEN COVER.
  destruct (COMPACT1 Os OPEN) as [Us1 [SUB1 FINITE1]].
  { intros x IN. apply COVER. now left. }
  destruct (COMPACT2 Os OPEN) as [Us2 [SUB2 FINITE2]].
  { intros x IN. apply COVER. now right. }
  exists (Us1 ++ Us2). split.
  - intros U IN. rewrite L.in_app_iff in IN. destruct IN; auto.
  - intros x IN. destruct IN as [IN | IN].
    + destruct (FINITE1 x IN) as [U MEMBER SUB].
      eapply E.In_unions with (X := U); [exact MEMBER | ].
      setoid_rewrite L.in_app_iff. now left.
    + destruct (FINITE2 x IN) as [U MEMBER SUB].
      eapply E.In_unions with (X := U); [exact MEMBER | ].
      setoid_rewrite L.in_app_iff. now right.
Qed.

Lemma fromList_isCompact {A : Type} {TOPOLOGY : topology A} (xs : list A)
  : isCompact (E.fromList xs).
Proof.
  induction xs as [ | x xs IH].
  - assert (EQ : E.fromList ([] : list A) == E.empty).
    { intros y. rewrite E.in_empty_iff. reflexivity. }
    rewrite EQ. apply empty_isCompact.
  - assert (EQ : E.fromList (x :: xs) == E.union (E.singleton x) (E.fromList xs)).
    { intros y. rewrite E.in_union_iff, E.in_singleton_iff.
      change (x = y \/ L.In y xs <-> (y = x \/ L.In y xs)). intuition congruence. }
    rewrite EQ. apply union_isCompact; [apply singleton_isCompact | exact IH].
Qed.

Lemma image_isCompact {A : Type} {B : Type} {A_TOPOLOGY : topology A} {B_TOPOLOGY : topology B} (f : A -> B) (K : ensemble A)
  (CONTINUOUS : isContinuous f)
  (COMPACT : isCompact K)
  : isCompact (E.image f K).
Proof.
  intros Os OPEN COVER.
  destruct (COMPACT (E.image (E.preimage f) Os)) as [Vs [SUB FINITE]].
  - intros V IN. destruct IN as [U EQ IN]. subst V. apply CONTINUOUS, OPEN, IN.
  - intros x IN. destruct (COVER (f x)) as [U MEMBER IN_FAMILY].
    + econstructor; [reflexivity | exact IN].
    + eapply E.In_unions with (X := E.preimage f U).
      * econstructor; [reflexivity | exact MEMBER].
      * econstructor; [reflexivity | exact IN_FAMILY].
  - assert (LIFT : exists Us : list (ensemble B), L.is_finsubset_of Us Os /\ forall V, L.In V Vs -> exists U, L.In U Us /\ V = E.preimage f U).
    { clear FINITE. induction Vs as [ | V Vs IH].
      - exists []. split; [intros U [] | intros U []].
      - destruct (SUB V (or_introl eq_refl)) as [U EQ MEMBER].
        destruct IH as [Us [SUB_US LIFT]].
        { intros W IN. apply SUB. now right. }
        exists (U :: Us). split.
        + intros W [EQ_W | IN]; [now subst W | now apply SUB_US].
        + intros W [EQ_W | IN].
          * subst W. exists U. split; [now left | exact EQ].
          * destruct (LIFT W IN) as [U' [IN' EQ']].
            exists U'. split; [now right | exact EQ']. }
    destruct LIFT as [Us [SUB_US LIFT]]. exists Us. split; [exact SUB_US | ].
    intros y IN. destruct IN as [x EQ IN]. subst y.
    destruct (FINITE x IN) as [V MEMBER IN_VS].
    destruct (LIFT V IN_VS) as [U [IN_US EQ]]. subst V.
    destruct MEMBER as [y EQ MEMBER]. subst y.
    eapply E.In_unions with (X := U); [exact MEMBER | exact IN_US].
Qed.

Lemma surjective_continuous_isCompactSpace {A : Type} {B : Type} {A_TOPOLOGY : topology A} {B_TOPOLOGY : topology B} (f : A -> B)
  (SURJECTIVE : forall y, exists x, f x = y)
  (CONTINUOUS : isContinuous f)
  (COMPACT : @isCompactSpace A A_TOPOLOGY)
  : @isCompactSpace B B_TOPOLOGY.
Proof.
  unfold isCompactSpace in *. assert (EQ : E.image f E.full == E.full).
  { intros y. split; [intros _; constructor | intros _].
    destruct (SURJECTIVE y) as [x EQ]. econstructor; [symmetry; exact EQ | constructor]. }
  rewrite <- EQ. now apply image_isCompact.
Qed.

(** A closed subset of a compact set is compact. *)
Lemma closed_intersection_isCompact {A : Type} {TOPOLOGY : topology A} (K : ensemble A) (C : ensemble A)
  (COMPACT : isCompact K)
  (CLOSED : isClosed C)
  : isCompact (E.intersection K C).
Proof.
  intros Os OPEN COVER.
  destruct (COMPACT (E.insert (E.complement C) Os)) as [Vs [SUB FINITE]].
  - intros U [EQ | IN]; [now subst U | now apply OPEN].
  - intros x IN_K. destruct (classic (x \in C)) as [IN_C | OUT_C].
    + destruct (COVER x) as [U MEMBER IN_U].
      * now constructor.
      * eapply E.In_unions with (X := U); [exact MEMBER | now right].
    + eapply E.In_unions with (X := E.complement C); [exact OUT_C | now left].
  - assert (REMOVE : exists Us : list (ensemble A), L.is_finsubset_of Us Os /\ forall x, x \in C -> x \in E.unions (E.fromList Vs) -> x \in E.unions (E.fromList Us)).
    { clear FINITE. induction Vs as [ | V Vs IH].
      - exists []. split; [intros U [] | intros x IN_C IN; exact IN].
      - destruct IH as [Us [SUB_US COVER_US]].
        { intros U IN. apply SUB. now right. }
        destruct (SUB V (or_introl eq_refl)) as [EQ | IN_OS].
        + subst V. exists Us. split; [exact SUB_US | ].
          intros x IN_C IN. destruct IN as [U MEMBER [EQ | IN_US]].
          * subst U. exfalso. exact (MEMBER IN_C).
          * apply COVER_US; [exact IN_C | ].
            eapply E.In_unions with (X := U); assumption.
        + exists (V :: Us). split.
          * intros U [EQ | IN]; [now subst U | now apply SUB_US].
          * intros x IN_C IN. destruct IN as [U MEMBER [EQ | IN_VS]].
            { subst U. eapply E.In_unions with (X := V); [exact MEMBER | now left]. }
            assert (IN_US : x \in E.unions (E.fromList Us)).
            { apply COVER_US; [exact IN_C | ].
              eapply E.In_unions with (X := U); assumption. }
            destruct IN_US as [W MEMBER_W IN_W].
            eapply E.In_unions with (X := W); [exact MEMBER_W | now right]. }
    destruct REMOVE as [Us [SUB_US COVER_US]]. exists Us. split; [exact SUB_US | ].
    intros x [IN_K IN_C]. apply COVER_US; [exact IN_C | now apply FINITE].
Qed.

Lemma closed_isCompact {A : Type} {TOPOLOGY : topology A} (C : ensemble A)
  (COMPACT : @isCompactSpace A TOPOLOGY)
  (CLOSED : isClosed C)
  : isCompact C.
Proof.
  assert (EQ : E.intersection E.full C == C).
  { intros x. rewrite E.in_intersection_iff, E.in_full_iff. tauto. }
  rewrite <- EQ. now apply closed_intersection_isCompact.
Qed.

(** The empty finite subfamily is included, so this property also implies
    that the underlying space is inhabited. *)
Definition hasFiniteIntersectionProperty {A : Type} (Cs : ensemble (ensemble A)) : Prop :=
  forall Us : list (ensemble A), L.is_finsubset_of Us Cs ->
    exists x, x \in E.intersections (E.fromList Us).

#[global]
Add Parametric Morphism {A : Type}
  : (@hasFiniteIntersectionProperty A) with signature (eqProp ==> iff)
  as hasFiniteIntersectionProperty_compatWith_eqProp.
Proof.
  intros Cs1 Cs2 EQ. unfold hasFiniteIntersectionProperty. split; intros FIP Us SUB; apply FIP; intros C IN; apply EQ, SUB, IN.
Qed.

Lemma inhabited_intersection_hasFiniteIntersectionProperty {A : Type} (Cs : ensemble (ensemble A))
  (INHABITED : exists x, x \in E.intersections Cs)
  : hasFiniteIntersectionProperty Cs.
Proof.
  intros Us SUB. destruct INHABITED as [x IN]. exists x.
  intros U MEMBER. apply IN, SUB, MEMBER.
Qed.

(** Extracting witnesses from a finite list requires no choice axiom. *)
Lemma _finite_subfamily_of_image {A : Type} {B : Type} (f : A -> B) (X : ensemble A) (ys : list B)
  (SUB : L.is_finsubset_of ys (E.image f X))
  : exists xs : list A, L.is_finsubset_of xs X /\ ys = L.map f xs.
Proof.
  induction ys as [ | y ys IH].
  - exists []. split; [intros x [] | reflexivity].
  - destruct (SUB y (or_introl eq_refl)) as [x EQ MEMBER].
    destruct IH as [xs [SUB_XS EQ_XS]].
    { intros z IN. apply SUB. now right. }
    exists (x :: xs). split.
    + intros z [EQ_Z | IN]; [now subst z | now apply SUB_XS].
    + simpl. now rewrite <- EQ, <- EQ_XS.
Qed.

Lemma compact_finite_intersection_property {A : Type} {TOPOLOGY : topology A} (Cs : ensemble (ensemble A))
  (COMPACT : @isCompactSpace A TOPOLOGY)
  (CLOSED : forall C, C \in Cs -> isClosed C)
  (FIP : hasFiniteIntersectionProperty Cs)
  : exists x, x \in E.intersections Cs.
Proof.
  apply NNPP. intros EMPTY.
  destruct (COMPACT (E.image E.complement Cs)) as [Us [SUB FINITE]].
  - intros O [C EQ MEMBER]. subst O. now apply CLOSED.
  - intros x _. apply NNPP. intros OUT.
    apply EMPTY. exists x. intros C MEMBER. apply NNPP. intros OUT_C.
    apply OUT. eapply E.In_unions with (X := E.complement C); [exact OUT_C | ].
    econstructor; [reflexivity | exact MEMBER].
  - destruct (_finite_subfamily_of_image E.complement Cs Us SUB) as [Vs [SUB_VS EQ]].
    subst Us. destruct (FIP Vs SUB_VS) as [x IN].
    destruct (FINITE x (E.in_full x)) as [O MEMBER IN_US].
    setoid_rewrite L.in_map_iff in IN_US. destruct IN_US as [C [EQ IN_VS]]. subst O.
    apply MEMBER, IN, IN_VS.
Qed.

Lemma finite_intersection_property_compact {A : Type} {TOPOLOGY : topology A}
  (INTERSECT : forall Cs : ensemble (ensemble A), (forall C, C \in Cs -> isClosed C) -> hasFiniteIntersectionProperty Cs -> exists x, x \in E.intersections Cs)
  : @isCompactSpace A TOPOLOGY.
Proof.
  intros Os OPEN COVER. apply NNPP. intros NO_FINITE.
  destruct (INTERSECT (E.image E.complement Os)) as [x IN].
  - intros C [O EQ MEMBER]. subst C.
    eapply isOpen_compatWith_ext_eq with (O1 := O).
    + apply OPEN, MEMBER.
    + intros x. unfold E.complement, E.In. tauto.
  - intros Us SUB. apply NNPP. intros EMPTY.
    destruct (_finite_subfamily_of_image E.complement Os Us SUB) as [Vs [SUB_VS EQ]].
    subst Us. apply NO_FINITE. exists Vs. split; [exact SUB_VS | ].
    intros x _. apply NNPP. intros OUT.
    apply EMPTY. exists x. intros C MEMBER.
    setoid_rewrite L.in_map_iff in MEMBER. destruct MEMBER as [O [EQ IN_VS]]. subst C.
    intros IN_O. apply OUT.
    eapply E.In_unions with (X := O); assumption.
  - destruct (COVER x (E.in_full x)) as [O MEMBER IN_OS].
    pose proof (IN (E.complement O)) as IN_COMPLEMENT.
    apply IN_COMPLEMENT; [ | exact MEMBER].
    econstructor; [reflexivity | exact IN_OS].
Qed.

Theorem compact_iff_finite_intersection_property {A : Type} {TOPOLOGY : topology A}
  : @isCompactSpace A TOPOLOGY <-> (forall Cs : ensemble (ensemble A), (forall C, C \in Cs -> isClosed C) -> hasFiniteIntersectionProperty Cs -> exists x, x \in E.intersections Cs).
Proof.
  split.
  - intros COMPACT Cs CLOSED FIP. now apply compact_finite_intersection_property.
  - apply finite_intersection_property_compact.
Qed.

(** Separation and Stone spaces.  Zero-dimensional means that clopen sets
    form a basis; Hausdorffness is a separate requirement. *)
Definition isHausdorff {A : Type} {TOPOLOGY : topology A} : Prop :=
  forall x : A, forall y : A, x ≠ y -> exists U : ensemble A, exists V : ensemble A,
    isOpen U /\ isOpen V /\ x \in U /\ y \in V /\
    E.intersection U V \subseteq E.empty.

Definition isZeroDimensional {A : Type} {TOPOLOGY : topology A} : Prop :=
  forall U : ensemble A, isOpen U -> forall x, x \in U ->
    exists V, isClopen V /\ x \in V /\ V \subseteq U.

Definition isTotallySeparated {A : Type} {TOPOLOGY : topology A} : Prop :=
  forall x : A, forall y : A, x ≠ y ->
    exists U, isClopen U /\ x \in U /\ ~ y \in U.

Variant isStoneSpace {A : Type} {TOPOLOGY : topology A} : Prop :=
  | isStoneSpace_intro
    (COMPACT : isCompactSpace)
    (HAUSDORFF : isHausdorff)
    (ZERO_DIMENSIONAL : isZeroDimensional)
    : isStoneSpace.

Lemma totallySeparated_isHausdorff {A : Type} {TOPOLOGY : topology A}
  (SEPARATED : @isTotallySeparated A TOPOLOGY)
  : @isHausdorff A TOPOLOGY.
Proof.
  intros x y NE. destruct (SEPARATED x y NE) as [U [[OPEN CLOSED] [IN OUT]]].
  exists U, (E.complement U). repeat split; try assumption.
  intros z [IN_U OUT_U]. contradiction.
Qed.

Lemma zeroDimensional_Hausdorff_isTotallySeparated {A : Type} {TOPOLOGY : topology A}
  (ZERO : @isZeroDimensional A TOPOLOGY)
  (HAUSDORFF : @isHausdorff A TOPOLOGY)
  : @isTotallySeparated A TOPOLOGY.
Proof.
  intros x y NE.
  destruct (HAUSDORFF x y NE) as (U & V & OPEN_U & OPEN_V & IN_U & IN_V & DISJOINT).
  destruct (ZERO U OPEN_U x IN_U) as (C & CLOPEN & IN_C & SUB).
  exists C. split; [exact CLOPEN | ]. split; [exact IN_C | ].
  intros IN. rewrite <- E.in_empty_iff with (z := y). apply DISJOINT. constructor; auto.
Qed.

Lemma Stone_isTotallySeparated {A : Type} {TOPOLOGY : topology A}
  (STONE : @isStoneSpace A TOPOLOGY)
  : @isTotallySeparated A TOPOLOGY.
Proof.
  destruct STONE as [_ HAUSDORFF ZERO].
  now apply zeroDimensional_Hausdorff_isTotallySeparated.
Qed.

Lemma Hausdorff_singleton_isClosed {A : Type} {TOPOLOGY : topology A} (x : A)
  (HAUSDORFF : @isHausdorff A TOPOLOGY)
  : isClosed (E.singleton x).
Proof.
  unfold isClosed. eapply isOpen_compatWith_ext_eq with (O1 := E.unions (fun U => isOpen U /\ ~ x \in U)).
  - apply unions_in_T. intros U [OPEN _]. exact OPEN.
  - intros y. rewrite E.in_unions_iff, E.in_complement_iff, E.in_singleton_iff.
    split.
    + intros (U & IN & OPEN & OUT) EQ. subst y. contradiction.
    + intros NE.
      destruct (HAUSDORFF y x NE) as (U & V & OPEN_U & OPEN_V & IN_U & IN_V & DISJOINT).
      exists U. split; [exact IN_U | ]. split; [exact OPEN_U | ].
      intros IN. rewrite <- E.in_empty_iff with (z := x). apply DISJOINT. now constructor.
Qed.

Lemma finite_unions_isClopen {A : Type} {TOPOLOGY : topology A} (Us : list (ensemble A))
  (CLOPEN : forall U, L.In U Us -> isClopen U)
  : isClopen (E.unions (E.fromList Us)).
Proof.
  induction Us as [ | U Us IH].
  - assert (EQ : E.unions (E.fromList ([] : list (ensemble A))) == E.empty).
    { intros x. rewrite E.in_unions_iff, E.in_empty_iff.
      split; [intros [V [_ []]] | contradiction]. }
    rewrite EQ. apply empty_isClopen.
  - assert (EQ : E.unions (E.fromList (U :: Us)) == E.union U (E.unions (E.fromList Us))).
    { intros x. rewrite E.in_unions_iff, E.in_union_iff, E.in_unions_iff.
      split.
      - intros [V [IN [EQ | MEMBER]]]; [subst V; now left | right; exists V; auto].
      - intros [IN | [V [IN MEMBER]]].
        + exists U. split; [exact IN | now left].
        + exists V. split; [exact IN | now right]. }
    rewrite EQ. apply union_isClopen.
    + apply CLOPEN. now left.
    + apply IH. intros V IN. apply CLOPEN. now right.
Qed.

Lemma finite_intersections_isClopen {A : Type} {TOPOLOGY : topology A} (Us : list (ensemble A))
  (CLOPEN : forall U, L.In U Us -> isClopen U)
  : isClopen (E.intersections (E.fromList Us)).
Proof.
  induction Us as [ | U Us IH].
  - assert (EQ : E.intersections (E.fromList ([] : list (ensemble A))) == E.full).
    { intros x. rewrite E.in_intersections_iff, E.in_full_iff.
      split; [auto | intros _ V []]. }
    rewrite EQ. apply full_isClopen.
  - assert (EQ : E.intersections (E.fromList (U :: Us)) == E.intersection U (E.intersections (E.fromList Us))).
    { intros x. rewrite E.in_intersections_iff, E.in_intersection_iff, E.in_intersections_iff.
      change ((forall V, U = V \/ L.In V Us -> x \in V) <-> (x \in U /\ (forall V, L.In V Us -> x \in V))).
      split.
      - intros ALL. split; [apply ALL; now left | intros V IN; apply ALL; now right].
      - intros [IN ALL] V [<- | MEMBER]; auto. }
    rewrite EQ. apply intersection_isClopen.
    + apply CLOPEN. now left.
    + apply IH. intros V IN. apply CLOPEN. now right.
Qed.

(** Discrete spaces supply finite Stone spaces, including the empty space.
    This constructor is deliberately not a global topology instance. *)
Definition discreteTopology (A : Type) : topology A.
Proof.
  refine {| isOpen := fun _ => True |}. constructor; intros; exact I.
Defined.

Lemma discrete_isClopen {A : Type} (U : ensemble A)
  : @isClopen A (discreteTopology A) U.
Proof.
  split; exact I.
Qed.

Lemma discrete_isHausdorff {A : Type}
  : @isHausdorff A (discreteTopology A).
Proof.
  intros x y NE. exists (E.singleton x), (E.singleton y).
  split; [exact I | ]. split; [exact I | ].
  split; [constructor | ]. split; [constructor | ].
  intros z [IN_X IN_Y]. rewrite E.in_singleton_iff in IN_X, IN_Y.
  exfalso. apply NE. congruence.
Qed.

Lemma discrete_isZeroDimensional {A : Type}
  : @isZeroDimensional A (discreteTopology A).
Proof.
  intros U OPEN x IN. exists U. split; [apply discrete_isClopen | ].
  split; [exact IN | intros y IN_Y; exact IN_Y].
Qed.

Lemma finite_isCompactSpace {A : Type} {TOPOLOGY : topology A} (xs : list A)
  (ENUM : forall x, L.In x xs)
  : @isCompactSpace A TOPOLOGY.
Proof.
  unfold isCompactSpace. assert (EQ : E.full == E.fromList xs).
  { intros x. rewrite E.in_full_iff. split; [intros _; apply ENUM | auto]. }
  rewrite EQ. apply fromList_isCompact.
Qed.

Lemma finite_discrete_isStoneSpace {A : Type} (xs : list A)
  (ENUM : forall x, L.In x xs)
  : @isStoneSpace A (discreteTopology A).
Proof.
  split; [now apply finite_isCompactSpace with (xs := xs) | apply discrete_isHausdorff | apply discrete_isZeroDimensional].
Qed.

(** The local definition of dimension agrees with having a clopen basis. *)
Lemma zeroDimensional_iff_clopen_basis {A : Type} {TOPOLOGY : topology A}
  : @isZeroDimensional A TOPOLOGY <-> isBasis (@isClopen A TOPOLOGY).
Proof.
  split.
  - intros ZERO U. split.
    + intros OPEN x IN. exact (ZERO U OPEN x IN).
    + intros COVER. eapply basisOpen_isOpen; [ | exact COVER].
      intros V [OPEN _]. exact OPEN.
  - intros BASIS U OPEN x IN. exact (proj1 (BASIS U) OPEN x IN).
Qed.

Lemma clopen_basis_isZeroDimensional {A : Type} {TOPOLOGY : topology A} (B : ensemble (ensemble A))
  (BASIS : isBasis B)
  (CLOPEN : forall V, V \in B -> isClopen V)
  : @isZeroDimensional A TOPOLOGY.
Proof.
  intros U OPEN x IN. apply BASIS in OPEN.
  destruct (OPEN x IN) as (V & MEMBER & IN_V & SUB).
  exists V. split; [now apply CLOPEN | auto].
Qed.

(** A compact open set is a finite union of basis elements.  In a Stone
    space this applies, in particular, to every clopen set. *)
Lemma compact_open_finite_basis_cover {A : Type} {TOPOLOGY : topology A} (B : ensemble (ensemble A)) (K : ensemble A)
  (BASIS : isBasis B)
  (COMPACT : isCompact K)
  (OPEN : isOpen K)
  : exists Us : list (ensemble A), L.is_finsubset_of Us B /\ K == E.unions (E.fromList Us).
Proof.
  destruct (COMPACT (fun V => V \in B /\ V \subseteq K)) as [Us [SUB COVER]].
  - intros V [MEMBER _]. eapply basis_isOpen; eauto.
  - intros x IN. apply BASIS in OPEN.
    destruct (OPEN x IN) as (V & MEMBER & IN_V & SUB).
    eapply E.In_unions with (X := V); [exact IN_V | exact (conj MEMBER SUB)].
  - exists Us. split.
    + intros V IN. exact (proj1 (SUB V IN)).
    + intros x. split; [apply COVER | ].
      intros [V IN MEMBER]. exact (proj2 (SUB V MEMBER) x IN).
Qed.

Lemma Stone_clopen_finite_basis_cover {A : Type} {TOPOLOGY : topology A} (B : ensemble (ensemble A)) (K : ensemble A)
  (STONE : @isStoneSpace A TOPOLOGY)
  (BASIS : isBasis B)
  (CLOPEN : isClopen K)
  : exists Us : list (ensemble A), L.is_finsubset_of Us B /\ K == E.unions (E.fromList Us).
Proof.
  destruct STONE as [COMPACT _ _], CLOPEN as [OPEN CLOSED].
  apply compact_open_finite_basis_cover; [exact BASIS | | exact OPEN].
  now apply closed_isCompact.
Qed.

Lemma clopen_subbasis_isZeroDimensional {A : Type} (S : ensemble (ensemble A))
  (CLOPEN : forall U, U \in S -> @isClopen A (topologyFromSubbasis S) U)
  : @isZeroDimensional A (topologyFromSubbasis S).
Proof.
  intros U OPEN x IN.
  change (basisOpen (finiteIntersections S) U) in OPEN.
  destruct (OPEN x IN) as (V & [Us [SUB EQ]] & IN_V & INCL).
  exists V. split; [ | auto]. rewrite EQ.
  apply finite_intersections_isClopen. intros W MEMBER. apply CLOPEN, SUB, MEMBER.
Qed.

Lemma complement_closed_subbasis_isClopen {A : Type} (S : ensemble (ensemble A)) (U : ensemble A)
  (COMPLEMENTS : forall U, U \in S -> E.complement U \in S)
  (MEMBER : U \in S)
  : @isClopen A (topologyFromSubbasis S) U.
Proof.
  split; [apply subbasis_isOpen; exact MEMBER | ].
  unfold isClosed. apply subbasis_isOpen, COMPLEMENTS, MEMBER.
Qed.

(** A point-separating subbasis closed under complements generates a Stone
    topology whenever the generated topology is compact. *)
Theorem Stone_from_subbasis {A : Type} (S : ensemble (ensemble A))
  (COMPLEMENTS : forall U, U \in S -> E.complement U \in S)
  (SEPARATES : forall x : A, forall y : A, x ≠ y -> exists U, U \in S /\ x \in U /\ ~ y \in U)
  (COMPACT : @isCompactSpace A (topologyFromSubbasis S))
  : @isStoneSpace A (topologyFromSubbasis S).
Proof.
  split.
  - exact COMPACT.
  - apply totallySeparated_isHausdorff. intros x y NE.
    destruct (SEPARATES x y NE) as (U & MEMBER & IN & OUT).
    exists U. split; [ | auto]. now apply complement_closed_subbasis_isClopen.
  - apply clopen_subbasis_isZeroDimensional.
    intros U MEMBER. now apply complement_closed_subbasis_isClopen.
Qed.
