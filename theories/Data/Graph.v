Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.Control.Worklist.

#[local] Abbreviation In := L.In.
#[local] Infix "\in" := E.In : type_scope.
#[local] Infix "\subseteq" := E.isSubsetOf : type_scope.

Module Graph.

#[universes(template), projections(primitive)]
Class t (V : Type) : Type :=
  mk
  { E : ensemble (ensemble V)
  ; card_edge_eq_2 (e : ensemble V)
    (EDGE : e \in E)
    : exists v1, exists v2, v1 ≠ v2 /\ E.fromList [v1; v2] == e
  ; E_extensional (e : ensemble V) (e' : ensemble V)
    (e_in_E : e \in E)
    (e_eq_e' : e == e')
    : e' \in E
  } as G.

#[global] Arguments mk {V}.
#[global] Arguments Graph.E {V} G.

#[global]
Instance t_isSetoid {V : Type} : isSetoid (Graph.t V) :=
  { eqProp (lhs : Graph.t V) (rhs : Graph.t V) := lhs.(E) == rhs.(E)
  ; eqProp_Equivalence := relation_on_image_liftsEquivalence E.ensemble_isProset.(Proset_isSetoid).(eqProp_Equivalence) (fun G : Graph.t V => G.(E))
  }.

#[local] Abbreviation graph := Graph.t.

Section CYCLE.

Context {V : Type} (G : Graph.t V).

Definition adjacent : ensemble (V * V) :=
  fun e => E.fromList [fst e; snd e] \in G.(E).

Variant has_cycle : Prop :=
  | has_cycle_intro (v : V) (v' : V) (v'' : V) (vs : list V)
    (NO_DUP : NoDup (v :: v' :: v'' :: vs))
    (EDGES : L.Forall adjacent (L.mk_edge_seq v (v' :: v'' :: vs ++ [v])))
    : has_cycle.

End CYCLE.

Section CYCLE_SEARCH.

Context {V : Type} {V_hasEqDec : hasEqDec V} (G : Graph.t V).

Variable domain : list V.

Variable next : V -> list V.

Hypothesis next_spec : forall v, forall v', L.In v' (next v) <-> (v, v') \in adjacent G.

Definition closes (v : V) : nat -> V -> list V -> bool :=
  fix go (n : nat) (v' : V) (vs : list V) {struct n} : bool :=
  if L.in_dec V_hasEqDec v (next v') then
    true
  else
    match n with
    | O => false
    | S n' => L.existsb (fun v'' => if L.in_dec V_hasEqDec v'' vs then false else go n' v'' (v'' :: vs)) (next v')
    end.

Lemma closes_spec (v : V) (n : nat) (v' : V) (vs : list V)
  : closes v n v' vs = true <-> exists vs', length vs' <= n /\ NoDup vs' /\ (forall v'', L.In v'' vs' -> ~ L.In v'' vs) /\ L.Forall (adjacent G) (L.mk_edge_seq v' (vs' ++ [v])).
Proof.
  revert v' vs. induction n as [ | n IH]; intros v' vs; simpl.
  - destruct (L.in_dec V_hasEqDec v (next v')) as [CLOSE | OPEN]; split; [ | reflexivity | discriminate | ].
    + intros _. exists []. simpl. splits; [lia | econs | intros v'' [] | ].
      econs; [now eapply next_spec | econs].
    + intros ([ | v'' vs'] & LENGTH & _ & _ & EDGES); simpl in LENGTH; [ | lia].
      simpl in EDGES. rewrite L.Forall_cons_iff in EDGES. destruct EDGES as [EDGE _].
      apply next_spec in EDGE. contradiction.
  - destruct (L.in_dec V_hasEqDec v (next v')) as [CLOSE | OPEN].
    + split; [ | reflexivity].
      intros _. exists []. simpl. splits; [lia | econs | intros v'' [] | ].
      econs; [now eapply next_spec | econs].
    + rewrite L.existsb_exists. split.
      * intros (v'' & NEXT & FOUND).
        destruct (L.in_dec V_hasEqDec v'' vs) as [SEEN | FRESH]; [discriminate | ].
        rewrite IH in FOUND. destruct FOUND as (vs' & LENGTH & NO_DUP & DISJOINT & EDGES).
        exists (v'' :: vs'). simpl. splits.
        { lia. }
        { econs; [ | exact NO_DUP]. intros IN. eapply DISJOINT; [exact IN | now left]. }
        { intros v''' [<- | IN]; [exact FRESH | ]. intros SEEN. eapply DISJOINT; [exact IN | now right]. }
        { econs; [now eapply next_spec | exact EDGES]. }
      * intros ([ | v'' vs'] & LENGTH & NO_DUP & DISJOINT & EDGES); simpl in EDGES; rewrite L.Forall_cons_iff in EDGES; destruct EDGES as [EDGE EDGES]; apply next_spec in EDGE; [contradiction | ].
        exists v''. split; [exact EDGE | ].
        destruct (L.in_dec V_hasEqDec v'' vs) as [SEEN | FRESH].
        { exfalso. eapply DISJOINT; [now left | exact SEEN]. }
        rewrite IH. exists vs'. rewrite L.NoDup_cons_iff in NO_DUP. destruct NO_DUP as [ABSENT NO_DUP]. simpl in LENGTH. splits.
        { lia. }
        { exact NO_DUP. }
        { intros v''' IN [<- | SEEN]; [contradiction | ]. eapply DISJOINT; [ | exact SEEN]. now right. }
        { exact EDGES. }
Qed.

Definition cycleb : bool :=
  L.existsb (fun v => L.existsb (fun v' => if L.in_dec V_hasEqDec v' [v] then false else L.existsb (fun v'' => if L.in_dec V_hasEqDec v'' [v'; v] then false else closes v (length domain) v'' [v''; v'; v]) (next v')) (next v)) domain.

Hypothesis INSIDE : forall v, forall v', L.In v' (next v) -> L.In v' domain.

Lemma edge_seq_inside (v : V) (vs : list V) (v' : V)
  (EDGES : L.Forall (adjacent G) (L.mk_edge_seq v vs))
  (IN : L.In v' vs)
  : L.In v' domain.
Proof.
  revert v EDGES IN. induction vs as [ | v'' vs IH]; intros v EDGES IN; [contradiction | ].
  simpl in EDGES. rewrite L.Forall_cons_iff in EDGES. destruct EDGES as [EDGE EDGES].
  destruct IN as [<- | IN].
  - eapply INSIDE with (v := v). now eapply next_spec.
  - eapply IH; [exact EDGES | exact IN].
Qed.

Theorem cycleb_spec
  : cycleb = true <-> has_cycle G.
Proof.
  unfold cycleb. rewrite L.existsb_exists. split.
  - intros (v & _ & FOUND). rewrite L.existsb_exists in FOUND. destruct FOUND as (v' & NEXT & FOUND).
    destruct (L.in_dec V_hasEqDec v' [v]) as [SEEN | FRESH]; [discriminate | ].
    rewrite L.existsb_exists in FOUND. destruct FOUND as (v'' & NEXT' & FOUND).
    destruct (L.in_dec V_hasEqDec v'' [v'; v]) as [SEEN' | FRESH']; [discriminate | ].
    rewrite closes_spec in FOUND. destruct FOUND as (vs & _ & NO_DUP & DISJOINT & EDGES).
    eapply has_cycle_intro with (v := v) (v' := v') (v'' := v'') (vs := vs).
    + rewrite !L.NoDup_cons_iff. splits; [ | | | exact NO_DUP].
      * intros [<- | [<- | IN]].
        { eapply FRESH. now left. }
        { eapply FRESH'. right. now left. }
        { eapply DISJOINT; [exact IN | ]. right. right. now left. }
      * intros [<- | IN].
        { eapply FRESH'. now left. }
        { eapply DISJOINT; [exact IN | ]. right. now left. }
      * intros IN. eapply DISJOINT; [exact IN | now left].
    + simpl. econs; [now eapply next_spec | ]. econs; [now eapply next_spec | exact EDGES].
  - intros [v v' v'' vs NO_DUP EDGES]. simpl in EDGES.
    rewrite !L.Forall_cons_iff in EDGES. destruct EDGES as (EDGE & EDGE' & EDGES).
    apply next_spec in EDGE. apply next_spec in EDGE'.
    rewrite !L.NoDup_cons_iff in NO_DUP. destruct NO_DUP as (ABSENT & ABSENT' & ABSENT'' & NO_DUP).
    exists v. split.
    { eapply edge_seq_inside with (v := v'') (vs := vs ++ [v]); [exact EDGES | ]. rewrite L.in_app_iff. right. now left. }
    rewrite L.existsb_exists. exists v'. split; [exact EDGE | ].
    destruct (L.in_dec V_hasEqDec v' [v]) as [[EQ | []] | FRESH].
    { subst v'. exfalso. eapply ABSENT. now left. }
    rewrite L.existsb_exists. exists v''. split; [exact EDGE' | ].
    destruct (L.in_dec V_hasEqDec v'' [v'; v]) as [[EQ | [EQ | []]] | FRESH'].
    + subst v''. exfalso. eapply ABSENT'. now left.
    + subst v''. exfalso. eapply ABSENT. right. now left.
    + rewrite closes_spec. exists vs. splits.
      * eapply NoDup_incl_length; [exact NO_DUP | ]. intros v''' IN.
        eapply edge_seq_inside with (v := v'') (vs := vs ++ [v]); [exact EDGES | ]. rewrite L.in_app_iff. now left.
      * exact NO_DUP.
      * intros v''' IN [<- | [<- | [<- | []]]].
        { contradiction. }
        { eapply ABSENT'. now right. }
        { eapply ABSENT. right. now right. }
      * exact EDGES.
Qed.

Corollary cycleb_false_spec
  : cycleb = false <-> ~ has_cycle G.
Proof.
  rewrite <- cycleb_spec. now rewrite Bool.not_true_iff_false.
Qed.

End CYCLE_SEARCH.

End Graph.

#[global] Abbreviation graph := Graph.t.

Module RelationDigraph.

Section RELATION.

Context {A : Type} (R : A -> A -> Prop).

Definition acyclic : Prop :=
  forall x : A, forall x' : A, R x x' -> ~ rtc R x' x.

Variant reachable_cycle (initial : A) : Prop :=
  | reachable_cycle_intro (x : A)
    (REACHED : rtc R initial x)
    (LOOP : positive_steps R x x).

Variant reachable_from (roots : list A) (x : A) : Prop :=
  | reachable_from_intro (x' : A)
    (ROOT : L.In x' roots)
    (PATH : rtc R x' x).

Lemma reaches_sn (x : A) (x' : A)
  (NORMAL : SN.sn R x)
  (PATH : rtc R x x')
  : SN.sn R x'.
Proof.
  revert NORMAL. induction PATH as [ | x' x'' PATH IH STEP]; intros NORMAL.
  - exact NORMAL.
  - obtain NORMAL' with NORMAL by IH. eapply SN.sn_inv; [exact NORMAL' | exact STEP].
Defined.

Lemma positive_after_reaches (x : A) (x' : A) (x'' : A)
  (PATH : rtc R x x')
  (REST : positive_steps R x' x'')
  : positive_steps R x x''.
Proof.
  revert REST. induction PATH as [ | x' x''' PATH IH STEP]; intros REST.
  - exact REST.
  - eapply IH. eapply positive_steps_cons; [exact STEP | exact REST].
Qed.

Lemma forever_prefix (x : A) (x' : A)
  (PATH : rtc R x x')
  (INFINITE : SN.forever R x')
  : SN.forever R x.
Proof.
  revert INFINITE. induction PATH as [ | x' x'' PATH IH STEP]; intros INFINITE.
  - exact INFINITE.
  - eapply IH. eapply SN.forever_intro; [exact STEP | exact INFINITE].
Qed.

Variant progressing (P : A -> Prop) (x : A) : Prop :=
  | progressing_intro (x' : A)
    (PATH : positive_steps R x x')
    (NEXT : P x').

Lemma forever_of_positive_serial (P : A -> Prop) (x : A)
  (PROGRESS : forall x : A, P x -> exists x' : A, positive_steps R x x' /\ P x')
  (INVARIANT : P x)
  : SN.forever R x.
Proof.
  eapply SN.forever_of_serial with (invariant := progressing P).
  - intros x' [x'' [x''' STEP PATH] NEXT].
    obtain (x'''' & PATH' & NEXT') with NEXT by PROGRESS.
    exists x'''. split.
    + exact STEP.
    + econs; [eapply positive_after_reaches | exact NEXT']; eassumption.
  - obtain (x' & PATH & NEXT) with INVARIANT by PROGRESS. econs; [exact PATH | exact NEXT].
Qed.

Lemma cycle_forever (x : A)
  (LOOP : positive_steps R x x)
  : SN.forever R x.
Proof.
  eapply forever_of_positive_serial with (P := fun x' : A => x' = x).
  - intros x' EQ. subst x'. exists x. now split.
  - reflexivity.
Qed.

Lemma reachable_cycle_forever (initial : A)
  (CYCLE : reachable_cycle initial)
  : SN.forever R initial.
Proof.
  destruct CYCLE as [x REACHED LOOP]. eapply forever_prefix.
  - exact REACHED.
  - eapply cycle_forever. exact LOOP.
Qed.

Corollary reachable_cycle_not_sn (initial : A)
  (CYCLE : reachable_cycle initial)
  : ~ SN.sn R initial.
Proof.
  intros NORMAL. eapply SN.sn_not_forever; [exact NORMAL | now eapply reachable_cycle_forever].
Qed.

Variant induced (P : A -> Prop) (x : A) (x' : A) : Prop :=
  | induced_intro
    (SOURCE : P x)
    (STEP : R x x')
    (TARGET : P x').

Lemma induced_sn (P : A -> Prop) (x : A)
  (CLOSED : forall x : A, forall x' : A, P x -> R x x' -> P x')
  (NORMAL : SN.sn (induced P) x)
  (SOURCE : P x)
  : SN.sn R x.
Proof.
  revert x NORMAL SOURCE. fix IH 2. intros x [NEXT] SOURCE. econs. intros x' STEP.
  assert (TARGET : P x').
  { eapply CLOSED; [exact SOURCE | exact STEP]. }
  eapply IH; [eapply NEXT | exact TARGET]; now econs.
Defined.

Corollary sn_induced (P : A -> Prop) (x : A)
  (NORMAL : SN.sn R x)
  : SN.sn (induced P) x.
Proof.
  eapply SN.subrelation_sn; [intros x' x'' [SOURCE STEP TARGET] | exact NORMAL]. exact STEP.
Defined.

End RELATION.

Section FINITE.

Context {A : Type} {A_hasEqDec : hasEqDec A} (R : A -> A -> Prop).

Variable domain : list A.

Hypothesis INSIDE : forall x : A, forall x' : A, R x x' -> L.In x' domain.

Theorem finite_acyclic_hasSN
  (ACYCLIC : acyclic R)
  : SN.hasSN R.
Proof.
  intros x. eapply SN.inverse_image_sn with (R' := SN.finite_growth domain) (f := fun x : A => fun x' : A => rtc R x' x).
  - intros x' x'' STEP. eapply SN.finite_growth_intro with (x := x'').
    + eapply INSIDE. exact STEP.
    + eapply ACYCLIC. exact STEP.
    + econs 1.
    + intros x''' PATH. econs 2; [exact PATH | exact STEP].
  - eapply SN.finite_growth_hasSN.
Defined.

End FINITE.

Section REACHABLE_FINITE.

Context {A : Type} {A_hasEqDec : hasEqDec A} (R : A -> A -> Prop).

Variable domain : list A.

Hypothesis INSIDE : forall x : A, forall x' : A, R x x' -> L.In x' domain.

Theorem sn_iff_no_reachable_cycle (initial : A)
  : SN.sn R initial <-> ~ reachable_cycle R initial.
Proof.
  split.
  - intros NORMAL CYCLE. eapply reachable_cycle_not_sn; [exact CYCLE | exact NORMAL].
  - intros NONE.
    eapply induced_sn with (P := rtc R initial).
    + intros x x' PATH STEP. econs 2; [exact PATH | exact STEP].
    + eapply finite_acyclic_hasSN with (R := induced R (rtc R initial)) (domain := domain).
      * intros x x' [SOURCE STEP TARGET]. eapply INSIDE. exact STEP.
      * intros x x' [SOURCE STEP TARGET] PATH. eapply NONE.
        econs; [exact SOURCE | econs]; [exact STEP | eapply rtc_map with (f := id)]; [intros ? ? H | exact PATH].
        now destruct H.
    + econs 1.
Qed.

End REACHABLE_FINITE.

Section POSITIVE_MAP.

Context {A : Type} {A' : Type} (R : A -> A -> Prop).

Variable encode : A' -> A.

Variable next : A' -> A'.

Hypothesis PROGRESS : forall x : A', positive_steps R (encode x) (encode (next x)).

Lemma forever_of_positive_map (x : A')
  : SN.forever R (encode x).
Proof.
  eapply forever_of_positive_serial with (P := fun state : A => exists x' : A', state = encode x').
  - intros state [x' EQ]. subst state. exists (encode (next x')). split; [eapply PROGRESS | ]. now exists (next x').
  - now exists x.
Qed.

End POSITIVE_MAP.

End RelationDigraph.

Module LabeledTransition.

Section RUN.

Context {V : Type} {Sigma : Type}.
Variable edge : V -> Sigma -> V -> Prop.

Inductive run : V -> list Sigma -> V -> Prop :=
  | run_refl (v : V)
    : run v [] v
  | run_step (v : V) (label : Sigma) (v' : V) (word : list Sigma) (v'' : V)
    (EDGE : edge v label v')
    (REST : run v' word v'')
    : run v (label :: word) v''.

Lemma run_nil_iff (v : V) (v' : V)
  : run v [] v' <-> v = v'.
Proof.
  split; intros PATH.
  - now inv PATH.
  - subst v'. econs 1.
Qed.

Lemma run_cons_iff (v : V) (label : Sigma) (word : list Sigma) (v' : V)
  : run v (label :: word) v' <-> exists v'' : V, edge v label v'' /\ run v'' word v'.
Proof.
  split.
  - intros PATH. inv PATH. eexists. split; eassumption.
  - intros (v'' & EDGE & REST). econs 2; [exact EDGE | exact REST].
Qed.

Lemma run_app (v : V) (word : list Sigma) (v' : V) (word' : list Sigma) (v'' : V)
  (PATH : run v word v')
  (PATH' : run v' word' v'')
  : run v (word ++ word') v''.
Proof.
  induction PATH; simpl; [exact PATH' | ]. econs 2; [exact EDGE | ]. now eapply IHPATH.
Qed.

Lemma run_app_iff (v : V) (word : list Sigma) (word' : list Sigma) (v' : V)
  : run v (word ++ word') v' <-> exists v'' : V, run v word v'' /\ run v'' word' v'.
Proof.
  split.
  - revert v. induction word as [ | label word IH]; intros v PATH; simpl in PATH.
    + exists v. split; [econs 1 | exact PATH].
    + rewrite run_cons_iff in PATH. destruct PATH as (v'' & EDGE & REST).
      obtain (v''' & PATH & PATH') with REST by IH.
      exists v'''. split; [ | exact PATH']. econs 2; eassumption.
  - intros (v'' & PATH & PATH'). eapply run_app; eassumption.
Qed.

Definition isDeterministic : Prop :=
  forall v : V, forall label : Sigma, forall v' : V, forall v'' : V, edge v label v' -> edge v label v'' -> v' = v''.

Lemma run_deterministic (v : V) (word : list Sigma) (v' : V) (v'' : V)
  (DET : isDeterministic)
  (PATH : run v word v')
  (PATH' : run v word v'')
  : v' = v''.
Proof.
  revert v'' PATH'. induction PATH as [v | v label v' word v'' EDGE REST IH]; intros v''' PATH'.
  - now rewrite run_nil_iff in PATH'.
  - rewrite run_cons_iff in PATH'. destruct PATH' as (v'''' & EDGE' & REST').
    obtain EQ with EDGE EDGE' by DET. subst v''''. now eapply IH.
Qed.

Lemma run_invariant (P : V -> Prop) (v : V) (word : list Sigma) (v' : V)
  (CLOSED : forall v : V, forall label : Sigma, forall v' : V, P v -> edge v label v' -> P v')
  (START : P v)
  (PATH : run v word v')
  : P v'.
Proof.
  induction PATH; [exact START | ]. eapply IHPATH. eapply CLOSED; eassumption.
Qed.

End RUN.

Section MORPHISMS.

Context {V : Type} {V' : Type} {Sigma : Type}.
Variable edge : V -> Sigma -> V -> Prop.
Variable edge' : V' -> Sigma -> V' -> Prop.

Definition isSimulation (R : V -> V' -> Prop) : Prop :=
  forall v : V, forall u : V', forall label : Sigma, forall v' : V, R v u -> edge v label v' -> exists u' : V', edge' u label u' /\ R v' u'.

Lemma simulation_run (R : V -> V' -> Prop) (v : V) (u : V') (word : list Sigma) (v' : V)
  (SIM : isSimulation R)
  (REL : R v u)
  (PATH : run edge v word v')
  : exists u' : V', run edge' u word u' /\ R v' u'.
Proof.
  revert u REL. induction PATH as [v | v label v' word v'' EDGE REST IH]; intros u REL.
  - exists u. split; [econs 1 | exact REL].
  - obtain (u' & EDGE' & REL') with REL EDGE by SIM.
    obtain (u'' & PATH' & REL'') with REL' by IH.
    exists u''. split; [ | exact REL'']. econs 2; eassumption.
Qed.

Definition isHomomorphism (f : V -> V') : Prop :=
  forall v : V, forall label : Sigma, forall v' : V, edge v label v' -> edge' (f v) label (f v').

Lemma homomorphism_run (f : V -> V') (v : V) (word : list Sigma) (v' : V)
  (HOM : isHomomorphism f)
  (PATH : run edge v word v')
  : run edge' (f v) word (f v').
Proof.
  induction PATH; [econs 1 | ]. econs 2.
  - eapply HOM. exact EDGE.
  - exact IHPATH.
Qed.

End MORPHISMS.

Corollary run_mono {V : Type} {Sigma : Type} (edge : V -> Sigma -> V -> Prop) (edge' : V -> Sigma -> V -> Prop) (v : V) (word : list Sigma) (v' : V)
  (EDGES : forall v : V, forall label : Sigma, forall v' : V, edge v label v' -> edge' v label v')
  (PATH : run edge v word v')
  : run edge' v word v'.
Proof.
  exact (homomorphism_run edge edge' (fun v : V => v) v word v' EDGES PATH).
Qed.

Section ISOMORPHISM.

Context {V : Type} {V' : Type} {Sigma : Type}.
Variable edge : V -> Sigma -> V -> Prop.
Variable edge' : V' -> Sigma -> V' -> Prop.
Variable to : V -> V'.
Variable from : V' -> V.

Lemma isomorphism_run (v : V) (word : list Sigma) (v' : V)
  (HOM : isHomomorphism edge edge' to)
  (HOM' : isHomomorphism edge' edge from)
  (SOURCE : from (to v) = v)
  (TARGET : from (to v') = v')
  : run edge v word v' <-> run edge' (to v) word (to v').
Proof.
  split; intros PATH.
  - eapply homomorphism_run; eassumption.
  - obtain PATH' with HOM' PATH by homomorphism_run. now rewrite SOURCE, TARGET in PATH'.
Qed.

Variant isIsomorphism : Prop :=
  | isIsomorphism_intro
    (HOM : isHomomorphism edge edge' to)
    (HOM' : isHomomorphism edge' edge from)
    (LEFT_INV : forall v : V, from (to v) = v)
    (RIGHT_INV : forall u : V', to (from u) = u)
    : isIsomorphism.

Corollary isIsomorphism_run (v : V) (word : list Sigma) (v' : V)
  (ISO : isIsomorphism)
  : run edge v word v' <-> run edge' (to v) word (to v').
Proof.
  destruct ISO. eapply isomorphism_run; auto.
Qed.

End ISOMORPHISM.

Section FUNCTIONAL.

Context {V : Type} {Sigma : Type}.
Variable next : V -> Sigma -> V.

Lemma functional_run_iff (v : V) (word : list Sigma) (v' : V)
  : run (fun v : V => fun label : Sigma => fun v' : V => v' = next v label) v word v' <-> L.fold_left next word v = v'.
Proof.
  revert v. induction word as [ | label word IH]; intros v; simpl.
  - now rewrite run_nil_iff.
  - rewrite run_cons_iff. split.
    + intros (v'' & -> & PATH). now eapply IH.
    + intros PATH. exists (next v label). split; [reflexivity | now eapply IH].
Qed.

End FUNCTIONAL.

Lemma functional_run_homomorphism {V : Type} {V' : Type} {Sigma : Type} (next : V -> Sigma -> V) (next' : V' -> Sigma -> V') (f : V -> V') (P : V -> Prop) (v : V) (word : list Sigma)
  (CLOSED : forall v : V, forall label : Sigma, P v -> P (next v label))
  (COMMUTE : forall v : V, forall label : Sigma, P v -> next' (f v) label = f (next v label))
  (START : P v)
  : L.fold_left next' word (f v) = f (L.fold_left next word v).
Proof.
  revert v START. induction word as [ | label word IH]; intros v START; simpl; [reflexivity | ].
  rewrite COMMUTE by exact START. eapply IH. now eapply CLOSED.
Qed.

Section WEAK_RUN.

Context {V : Type} {Sigma : Type}.
Variable edge : V -> option Sigma -> V -> Prop.

Inductive weak_run : V -> list Sigma -> V -> Prop :=
  | weak_nil (v : V)
    : weak_run v [] v
  | weak_silent (v : V) (v' : V) (word : list Sigma) (v'' : V)
    (EDGE : edge v None v')
    (REST : weak_run v' word v'')
    : weak_run v word v''
  | weak_step (v : V) (label : Sigma) (v' : V) (word : list Sigma) (v'' : V)
    (EDGE : edge v (Some label) v')
    (REST : weak_run v' word v'')
    : weak_run v (label :: word) v''.

Lemma weak_run_app (v : V) (word : list Sigma) (v' : V) (word' : list Sigma) (v'' : V)
  (PATH : weak_run v word v')
  (PATH' : weak_run v' word' v'')
  : weak_run v (word ++ word') v''.
Proof.
  induction PATH; simpl.
  - exact PATH'.
  - eapply weak_silent; [exact EDGE | ]. now eapply IHPATH.
  - eapply weak_step; [exact EDGE | ]. now eapply IHPATH.
Qed.

Lemma weak_run_app_iff (v : V) (word : list Sigma) (word' : list Sigma) (v' : V)
  : weak_run v (word ++ word') v' <-> exists v'' : V, weak_run v word v'' /\ weak_run v'' word' v'.
Proof.
  split.
  - intros PATH. remember (word ++ word') as word'' eqn: WORD. revert word word' WORD.
    induction PATH as [v | v v' word'' v'' EDGE REST IH | v label v' word'' v'' EDGE REST IH]; intros word word' WORD.
    + destruct word; [ | discriminate]. simpl in WORD. subst word'. exists v. split; econs 1.
    + obtain (v''' & PREFIX & SUFFIX) with WORD by IH.
      exists v'''. split; [ | exact SUFFIX]. eapply weak_silent; eassumption.
    + destruct word as [ | label' word]; simpl in WORD.
      * subst word'. exists v. split; [econs 1 | ]. eapply weak_step; eassumption.
      * injection WORD as <- WORD. obtain (v''' & PREFIX & SUFFIX) with WORD by IH.
        exists v'''. split; [ | exact SUFFIX]. eapply weak_step; eassumption.
  - intros (v'' & PREFIX & SUFFIX). eapply weak_run_app; eassumption.
Qed.

End WEAK_RUN.

Section WEAK_MORPHISMS.

Context {V : Type} {V' : Type} {Sigma : Type}.
Variable edge : V -> option Sigma -> V -> Prop.
Variable edge' : V' -> option Sigma -> V' -> Prop.

Lemma weak_simulation_run (R : V -> V' -> Prop) (v : V) (u : V') (word : list Sigma) (v' : V)
  (SIM : isSimulation edge edge' R)
  (REL : R v u)
  (PATH : weak_run edge v word v')
  : exists u' : V', weak_run edge' u word u' /\ R v' u'.
Proof.
  revert u REL. induction PATH as [v | v v' word v'' EDGE REST IH | v label v' word v'' EDGE REST IH]; intros u REL.
  - exists u. split; [econs 1 | exact REL].
  - obtain (u' & EDGE' & REL') with REL EDGE by SIM.
    obtain (u'' & PATH' & REL'') with REL' by IH.
    exists u''. split; [ | exact REL'']. eapply weak_silent; eassumption.
  - obtain (u' & EDGE' & REL') with REL EDGE by SIM.
    obtain (u'' & PATH' & REL'') with REL' by IH.
    exists u''. split; [ | exact REL'']. eapply weak_step; eassumption.
Qed.

Lemma weak_homomorphism_run (f : V -> V') (v : V) (word : list Sigma) (v' : V)
  (HOM : isHomomorphism edge edge' f)
  (PATH : weak_run edge v word v')
  : weak_run edge' (f v) word (f v').
Proof.
  induction PATH.
  - econs 1.
  - eapply weak_silent.
    + eapply HOM. exact EDGE.
    + exact IHPATH.
  - eapply weak_step.
    + eapply HOM. exact EDGE.
    + exact IHPATH.
Qed.

End WEAK_MORPHISMS.

Lemma weak_isomorphism_run {V : Type} {V' : Type} {Sigma : Type} (edge : V -> option Sigma -> V -> Prop) (edge' : V' -> option Sigma -> V' -> Prop) (to : V -> V') (from : V' -> V) (v : V) (word : list Sigma) (v' : V)
  (HOM : isHomomorphism edge edge' to)
  (HOM' : isHomomorphism edge' edge from)
  (SOURCE : from (to v) = v)
  (TARGET : from (to v') = v')
  : weak_run edge v word v' <-> weak_run edge' (to v) word (to v').
Proof.
  split; intros PATH.
  - eapply weak_homomorphism_run; eassumption.
  - obtain PATH' with HOM' PATH by weak_homomorphism_run. now rewrite SOURCE, TARGET in PATH'.
Qed.

Section OBSERVATION.

Context {V : Type} {Sigma : Type} {Sigma' : Type}.
Variable edge : V -> Sigma -> V -> Prop.
Variable observe : Sigma -> option Sigma'.

Variant observed_edge (v : V) (label' : option Sigma') (v' : V) : Prop :=
  | observed_edge_intro (label : Sigma)
    (EDGE : edge v label v')
    (OBSERVE : observe label = label')
    : observed_edge v label' v'.

Lemma weak_run_iff_run (v : V) (word : list Sigma') (v' : V)
  : weak_run observed_edge v word v' <-> exists labels : list Sigma, run edge v labels v' /\ L.mapMaybe observe labels = word.
Proof.
  split.
  - intros PATH. induction PATH as [v | v v' word v'' EDGE REST IH | v label' v' word v'' EDGE REST IH].
    + exists []. split; [econs 1 | reflexivity].
    + destruct EDGE as [label EDGE OBSERVE]. destruct IH as (labels & PATH & WORD).
      exists (label :: labels). split.
      * econs 2; eassumption.
      * simpl. now rewrite OBSERVE.
    + destruct EDGE as [label EDGE OBSERVE]. destruct IH as (labels & PATH & WORD).
      exists (label :: labels). split.
      * econs 2; eassumption.
      * simpl. now rewrite OBSERVE, WORD.
  - intros (labels & PATH & WORD). subst word. induction PATH; simpl.
    + econs 1.
    + destruct (observe label) as [label' | ] eqn: OBSERVE.
      * eapply weak_step; [ | exact IHPATH]. econs; eassumption.
      * eapply weak_silent; [ | exact IHPATH]. econs; eassumption.
Qed.

End OBSERVATION.

End LabeledTransition.

Module Digraph.

#[local] Opaque Worklist.closure Worklist.closure_log.

Universe U_vertices.

Constraint U_vertices = Graph.t.u0.

Section Digraph.

Context {V : Type@{U_vertices}} (A : ensemble@{U_vertices} (V * V)).

Inductive walk (v : V) : V -> ensemble@{U_vertices} (list V) :=
  | walk_refl
    : v ~~~[ [] ]~~> v
  | walk_step (v0 : V) (v1 : V) (w : list V)
    (H_edge : (v0, v1) \in A)
    (H_walk : v1 ~~~[ w ]~~> v)
    : v0 ~~~[ v1 :: w ]~~> v
  where " src ~~~[ w ]~~> tgt " := (w \in walk tgt src) : type_scope.

#[local] Hint Constructors walk : core.

Inductive path (v : V) : V -> ensemble@{U_vertices} (list V) :=
  | path_refl
    : v ---[ [] ]--> v
  | path_step (v0 : V) (v1 : V) (p : list V)
    (H_edge : (v0, v1) \in A)
    (H_path : v1 ---[ p ]--> v)
    (NOT_IN : ~ In v0 (v1 :: p))
    : v0 ---[ v1 :: p ]--> v
  where " src ---[ p ]--> tgt " := (p \in path tgt src) : type_scope.

#[local] Hint Constructors path : core.

Definition trail (v : V) : V -> ensemble@{U_vertices} (list V) :=
  fun v0 : V => fun t : list V => v0 ~~~[ t ]~~> v /\ NoDup (L.mk_edge_seq v0 t).

#[local] Notation " src ===[ t ]==> tgt " := (t \in trail tgt src) : type_scope.

Variant Walks (v_s : V) (v_t : V) : ensemble@{U_vertices} (list V) :=
  | inWalks (w : list V)
    (H_walk : v_s ~~~[ w ]~~> v_t)
    : v_s :: w \in Walks v_s v_t.

Variant Paths (v_s : V) (v_t : V) : ensemble@{U_vertices} (list V) :=
  | inPaths (p : list V)
    (H_path : v_s ---[ p ]--> v_t)
    : v_s :: p \in Paths v_s v_t.

Variant Trails (v_s : V) (v_t : V) : ensemble@{U_vertices} (list V) :=
  | inTrails (t : list V)
    (H_path : v_s ===[ t ]==> v_t)
    : v_s :: t \in Trails v_s v_t.

Definition isAcyclic : Prop :=
  forall v : V, forall w : list V, v ~~~[ w ]~~> v -> w = [].

Lemma walk_last (v0 : V) (v : V) (w : list V)
  (WALK : v0 ~~~[ w ]~~> v)
  : v = last w v0.
Proof.
  induction WALK as [ | v0 v1 w H_edge WALK IH].
  - reflexivity.
  - rewrite -> L.last_cons. exact IH.
Qed.

Theorem walk_iff (v0 : V) (vs : list V)
  : v0 ~~~[ vs ]~~> last vs v0 <-> L.Forall A (L.mk_edge_seq v0 vs).
Proof.
  split.
  - intros WALK. revert v0 WALK. induction vs as [ | v1 vs IH]; i.
    + econs 1.
    + simpl. rewrite -> L.last_cons in WALK. inv WALK.
      econs 2; eauto.
  - intros H_Forall. revert v0 H_Forall. induction vs as [ | v1 vs IH]; i.
    + simpl. econs 1.
    + rewrite -> L.last_cons. simpl in H_Forall. inv H_Forall.
      econs 2; eauto.
Qed.

Lemma walk_app (v1 : V) (v2 : V) (v : V) (vs1 : list V) (vs2 : list V)
  (WALK1 : v1 ~~~[ vs1 ]~~> v2)
  (WALK2 : v2 ~~~[ vs2 ]~~> v)
  : v1 ~~~[ vs1 ++ vs2 ]~~> v.
Proof.
  revert v1 v2 v vs2 WALK1 WALK2. induction vs1 as [ | v vs1 IH]; simpl; i.
  - inv WALK1. exact WALK2.
  - inv WALK1. econs 2; eauto.
Qed.

Theorem walk_app_iff (v0 : V) (v' : V) (vs1 : list V) (vs2 : list V)
  : v0 ~~~[ vs1 ++ vs2 ]~~> v' <-> (exists v, v0 ~~~[ vs1 ]~~> v /\ v ~~~[ vs2 ]~~> v').
Proof.
  split.
  - intros WALK. revert v0 v' vs2 WALK. induction vs1 as [ | v1 vs1 IH]; simpl; i; eauto.
    inv WALK. apply IH in H_walk. des; eauto.
  - intros VIA. des. eapply walk_app; eauto.
Qed.

Lemma path_vertices_no_dup (v0 : V) (v : V) (p : list V)
  (H_path : v0 ---[ p ]--> v)
  : NoDup (v0 :: p).
Proof.
  induction H_path as [ | v0 v1 p H_edge H_path IH NOT_IN].
  - econs; [simpl; tauto | econs].
  - econs; [exact NOT_IN | exact IH].
Qed.

Lemma no_dup_walk_is_path (v0 : V) (v : V) (w : list V)
  (NO_DUP : NoDup (v0 :: w))
  (H_walk : v0 ~~~[ w ]~~> v)
  : v0 ---[ w ]--> v.
Proof.
  induction H_walk as [ | v0 v1 w H_edge H_walk IH]; i; econs.
  - exact H_edge.
  - eapply IH. now inv NO_DUP.
  - now inv NO_DUP.
Qed.

Theorem path_iff_no_dup_walk (v0 : V) (v : V) (vs : list V)
  : v0 ---[ vs ]--> v <-> (v0 ~~~[ vs ]~~> v /\ NoDup (v0 :: vs)).
Proof.
  split.
  - intros H_path. split.
    + induction H_path; simpl; eauto.
    + eapply path_vertices_no_dup; eauto.
  - intros [H_walk NO_DUP].
    eapply no_dup_walk_is_path; eauto.
Qed.

Lemma path_app_inv (v0 : V) (v' : V) (vs1 : list V) (vs2 : list V)
  (PATH : v0 ---[ vs1 ++ vs2 ]--> v')
  : exists v, v0 ---[ vs1 ]--> v /\ v ---[ vs2 ]--> v'.
Proof.
  revert v0 v' vs2 PATH. induction vs1 as [ | v1 vs1 IH]; simpl; i.
  - exists v0. split; eauto.
  - inv PATH. obtain (v & PATH1 & PATH2) with H_path by IH.
    exists v. split; eauto. econstructor 2; eauto. ii. contradiction NOT_IN. ss!.
Qed.

Section Walk_finds_Path.

Lemma mk_subpath (v0 : V) (v1 : V) (v : V) (p : list V)
  (PATH : v0 ---[ p ]--> v)
  (ELEM : In v1 p)
  : exists p', v0 ---[ p' ]--> v1 /\ (exists p'', v1 ---[ p'' ]--> v /\ p = p' ++ p'').
Proof.
  revert v1 ELEM. induction PATH as [ | v0 v1 p H_edge PATH IH NOT_IN]; i; inv ELEM.
  - exists [v2]. split; eauto. econstructor 2; eauto. ii. contradiction NOT_IN. ss!.
  - obtain (p' & PATH1 & p'' & PATH2 & EQ) with H by IH.
    exists (v1 :: p'). split.
    + econstructor 2; eauto. subst p. ii. contradiction NOT_IN. ss!.
    + exists p''. split; [exact PATH2 | now rewrite EQ].
Qed.

Hypothesis In_dec : forall v : V, forall vs : list V, In v vs \/ ~ In v vs.

Theorem walk_finds_path (v0 : V) (v : V) (w : list V)
  (WALK : v0 ~~~[ w ]~~> v)
  : exists p, v0 ---[ p ]--> v.
Proof.
  revert v0 v WALK. induction w as [ | v' w IH] using List.rev_ind; i.
  - inv WALK. exists []. econstructor 1.
  - rewrite -> walk_app_iff in WALK. destruct WALK as (v1 & WALK1 & WALK2).
    inv WALK2. inv H_walk. obtain [p PATH] with WALK1 by IH.
    obtain [ELEM | NOT_IN] with v' (v0 :: p) by In_dec.
    + inv ELEM.
      * exists []. econstructor 1.
      * find* (p' & PATH' & _) by mk_subpath. ss!.
    + exists (p ++ [v']). rewrite -> path_iff_no_dup_walk. split.
      * rewrite -> walk_app_iff. exists v1. split.
        { now rewrite path_iff_no_dup_walk in PATH. }
        { econstructor 2; eauto. }
      * change (NoDup ((v0 :: p) ++ [v'])).
        rewrite <- rev_involutive. eapply NoDup_rev.
        rewrite -> rev_unit. econstructor 2.
        { now rewrite <- In_rev. }
        { eapply NoDup_rev. now rewrite path_iff_no_dup_walk in PATH. }
Qed.

End Walk_finds_Path.

Lemma path_implies_trail (v0 : V) (v : V) (p : list V)
  (PATH : v0 ---[ p ]--> v)
  : v0 ===[ p ]==> v.
Proof.
  rewrite path_iff_no_dup_walk in PATH.
  destruct PATH as [WALK NO_DUP]. split.
  - exact WALK.
  - eapply L.no_dup_mk_edge_seq. now inv NO_DUP.
Qed.

Section deterministic_walk_to_sink_guarantees_sn.

Let beta (v : V) (v' : V) : Prop :=
  (v, v') \in A.

#[local] Infix "~>β" := beta.

Variable next : V -> V.

Lemma deterministic_walk_to_sink_guarantees_sn (v_s : V) (v_t : V)
  (H_beta : forall v : V, forall v' : V, forall E_v_v' : v ~>β v', next v = v' /\ v' ≠ v_s)
  (CLOSED : next v_t = v_s)
  : forall v : V, ⟪ walk_to_sink : exists w, v ~~~[ w ]~~> v_t ⟫ -> SN.sn beta v.
Proof.
  intros v [w H_walk]. induction H_walk as [ | v0 v1 w EDGE H_walk IH]; econs; intros v' EDGE'.
  - obtain [Hv' H_ne] with EDGE' by H_beta.
    congruence.
  - obtain [Hv1 _] with EDGE by H_beta.
    obtain [Hv' _] with EDGE' by H_beta.
    congruence.
Defined.

End deterministic_walk_to_sink_guarantees_sn.

Section REACHABILITY.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V_isPoset : isPoset V} {HsOrd_V : HsOrd V}.

Variable nodes : fset V.

Variable adjacency : V -> fin_ensemble@{U_vertices} V.

Hypothesis adjacency_correct : forall v, forall v', In v' (adjacency v) <-> (v, v') \in A.

Hypothesis nodes_closed : forall v, v ∈ nodes -> forall v', (v, v') \in A -> v' ∈ nodes.

Lemma reachables_domain_closed (x : V)
  (IN : x ∈ nodes)
  : forall y : V, In y (adjacency x) -> y ∈ nodes.
Proof.
  intros y EDGE. rewrite adjacency_correct in EDGE.
  eapply nodes_closed; [exact IN | exact EDGE].
Qed.

Lemma reachables_initial_in_domain (v : V)
  (IN : FS.mem v nodes = true)
  : forall x, x ∈ FS.add v FS.empty -> x ∈ nodes.
Proof.
  rewrite FS.mem_eq_spec in IN. intros x H_x.
  rewrite FS.in_add_eq_iff, FS.in_empty_eq_iff in H_x.
  pose proof H_x as [EQ | []]. subst x. exact IN.
Qed.

Definition reachables (v : V) : fset V.
Proof.
  destruct (B.decide (FS.mem v nodes = true)) as [IN | OUT].
  - exact (Worklist.closure adjacency { x : V | x ∈ nodes }%function reachables_domain_closed (Worklist.domain_finite_of_list (FSet.data nodes)) (FS.add v FS.empty) (reachables_initial_in_domain v IN)).
  - exact (FS.add v FS.empty).
Defined.

Lemma walk_in_nodes (v : V) (v' : V) (w : list V)
  (H_walk : v ~~~[ w ]~~> v')
  (IN : v ∈ nodes)
  : v' ∈ nodes.
Proof.
  induction H_walk as [ | v0 v1 w H_edge H_walk IH].
  - exact IN.
  - eapply IH. eapply nodes_closed; [exact IN | exact H_edge].
Qed.

Lemma reachables_closed (v : V)
  (IN : v ∈ nodes)
  : v ∈ reachables v /\ (forall x, x ∈ reachables v -> forall y, (x, y) \in A -> y ∈ reachables v).
Proof.
  assert (MEM : FS.mem v nodes = true) by now rewrite FS.mem_eq_spec.
  unfold reachables. destruct (B.decide (FS.mem v nodes = true)) as [OBS | OBS]; [ | contradiction].
  obtain [INIT STEP] with reachables_domain_closed (Worklist.domain_finite_of_list (FSet.data nodes)) (reachables_initial_in_domain v OBS) by Worklist.closure_complete.
  split.
  - eapply INIT. rewrite FS.in_add_eq_iff. auto.
  - i. eapply STEP; eauto. now rewrite adjacency_correct.
Qed.

Theorem reachables_correct (v : V)
  (IN : v ∈ nodes)
  : forall v' : V, v' ∈ reachables v <-> (exists w, w \in Walks v v').
Proof.
  intros v'. split.
  - intros REACHABLE. unfold reachables in REACHABLE.
    destruct (B.decide (FS.mem v nodes = true)) as [OBS | OBS].
    + enough (exists w, v ~~~[ w ]~~> v') as [w H_walk] by now exists (v :: w); econs.
      eapply Worklist.closure_sound with (P := fun v' => exists w, v ~~~[ w ]~~> v'); eauto.
      * intros x y [w WALK] EDGE. rewrite adjacency_correct in EDGE.
        exists (w ++ [y]). eapply walk_app; eauto.
      * intros x H_x. rewrite FS.in_add_eq_iff, FS.in_empty_eq_iff in H_x.
        pose proof H_x as [EQ | []]. subst x. exists []. econs.
    + contradiction OBS. now rewrite FS.mem_eq_spec.
  - intros [w WALK]. inv WALK.
    obtain [INIT STEP] with IN by reachables_closed.
    set (reached := reachables v) in *. clearbody reached. clear IN.
    induction H_walk; eauto.
Qed.

End REACHABILITY.

Section PROPAGATION.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {X : Type} {V_isPoset : isPoset V} {X_isPoset : isPoset X} {HsOrd_V : HsOrd V} {HsOrd_X : HsOrd X}.

Variable seed : fpmap V (fset X).

Inductive propagate_trace (x : X) (v : V) : ensemble@{U_vertices} (list V) :=
  | propagate_trace_init
    (H_in_seed : x ∈ FPM.lookup_set seed v)
    : [] \in propagate_trace x v
  | propagate_trace_step (v' : V) (w : list V)
    (H_edge : (v, v') \in A)
    (H_in_trace : w \in propagate_trace x v')
    : v' :: w \in propagate_trace x v.

#[local] Hint Constructors propagate_trace : core.

Lemma propagate_trace_iff (v : V) (x : X) (w : list V)
  : w \in propagate_trace x v <-> (exists v', v ~~~[ w ]~~> v' /\ x ∈ FPM.lookup_set seed v').
Proof.
  split.
  - intros H_trace. induction H_trace; des; eauto.
  - intros (v' & H_walk & H_in_seed). induction H_walk; eauto.
Qed.

Variable nodes : fset V.

Definition recursive_equation (F : V -> ensemble X) : Prop :=
  forall v : V, forall IN : v ∈ nodes, forall x : X, x \in F v <-> ⟪ UNFOLD : x ∈ FPM.lookup_set seed v \/ (exists v', x \in F v' /\ (v, v') \in A) ⟫.

Variable adjacency : V -> fin_ensemble@{U_vertices} V.

Definition reverse_adjacency : fpmap V (fset V) :=
  FS.fold_right (fun v => flip (L.fold_right (fun v' => FPM.add v' v)) (adjacency v)) nodes FPM.empty.

Lemma lookup_reverse_edges (v : V) (vs : list V) (table : fpmap V (fset V)) (x : V) (y : V)
  : FS.In x (FPM.lookup_set (L.fold_right (fun v' => FPM.add v' v) table vs) y) <-> (FS.In x (FPM.lookup_set table y) \/ (x = v /\ L.In y vs)).
Proof.
  induction vs as [ | v' vs IH]; cbn [L.fold_right].
  - simpl. tauto.
  - rewrite FPM.in_add_iff, !Poset_eqProp_spec, IH. simpl. intuition congruence.
Qed.

Lemma lookup_reverse_nodes (vs : list V) (table : fpmap V (fset V)) (x : V) (y : V)
  : FS.In x (FPM.lookup_set (L.fold_right (fun v => flip (L.fold_right (fun v' => FPM.add v' v)) (adjacency v)) table vs) y) <-> (FS.In x (FPM.lookup_set table y) \/ (L.In x vs /\ L.In y (adjacency x))).
Proof.
  induction vs as [ | v vs IH]; cbn [L.fold_right flip].
  - simpl. tauto.
  - unfold flip. rewrite lookup_reverse_edges, IH. simpl. intuition congruence.
Qed.

Lemma lookup_reverse_correct (v : V) (v' : V)
  : v ∈ FPM.lookup_set reverse_adjacency v' <-> (v ∈ nodes /\ L.In v' (adjacency v)).
Proof.
  unfold reverse_adjacency. rewrite FS.fold_right_spec, <- FS.In_eq_iff, lookup_reverse_nodes.
  unfold FPM.lookup_set. rewrite FPM.lookup_empty, FS.in_empty_iff. tauto.
Qed.

Let propagation_initial : fset (V * X) :=
  FPM.initial_facts nodes seed.

Corollary in_propagation_initial_iff (v : V) (x : X)
  : (v, x) ∈ propagation_initial <-> (v ∈ nodes /\ x ∈ FPM.lookup_set seed v).
Proof.
  now rewrite <- FPM.in_initial_facts_eq_iff.
Qed.

Let propagation_values : fset X :=
  FS.map snd propagation_initial.

Definition propagation_next (reversed : fpmap V (fset V)) : V * X -> fin_ensemble (V * X) :=
  fun '(v, x) => FS.fold_right (fun v => cons (v, x)) (FPM.lookup_set reversed v) [].

Lemma in_propagation_next_iff (v : V) (v' : V) (x : X) (x' : X)
  : L.In (v, x) (propagation_next reverse_adjacency (v', x')) <-> (v ∈ nodes /\ L.In v' (adjacency v) /\ x' = x).
Proof.
  unfold propagation_next. rewrite FS.fold_right_spec.
  change (L.In (v, x) (map (fun v0 => (v0, x')) (FSet.data (FPM.lookup_set reverse_adjacency v'))) <-> (v ∈ nodes /\ L.In v' (adjacency v) /\ x' = x)).
  rewrite in_map_iff. split.
  - intros (v0 & EQ & H_v0). inv EQ. rewrite lookup_reverse_correct in H_v0. tauto.
  - intros (H_v & H_edge & EQ). subst x'. exists v. split; auto.
    rewrite lookup_reverse_correct; auto.
Qed.

Let propagation_domain (p : V * X) : Prop :=
  fst p ∈ nodes /\ snd p ∈ propagation_values.

Lemma propagation_domain_closed (p : V * X)
  (H_domain : propagation_domain p)
  : forall q, L.In q (propagation_next reverse_adjacency p) -> propagation_domain q.
Proof.
  destruct p as [v' x']. intros [v x] H_next. rewrite in_propagation_next_iff in H_next.
  unfold propagation_domain in *. simpl in H_domain. des; subst; auto.
Qed.

Lemma propagation_domain_finite
  : exists bound : nat, forall facts : fset (V * X), (forall p, p ∈ facts -> propagation_domain p) -> length (FSet.data facts) <= bound.
Proof.
  exists (length (FSet.data nodes) * length (FSet.data propagation_values))%nat.
  intros facts H_facts. rewrite <- length_prod.
  eapply NoDup_incl_length; [eapply fset_NoDup | intros [v x] H_in].
  rewrite in_prod_iff. exact (H_facts (v, x) H_in).
Qed.

Lemma propagation_initial_in_domain
  : forall p, p ∈ propagation_initial -> propagation_domain p.
Proof.
  intros [v x] H_in. change (v ∈ nodes /\ x ∈ propagation_values). split.
  - rewrite in_propagation_initial_iff in H_in. tauto.
  - unfold propagation_values. rewrite FS.in_map_eq_iff. exists (v, x); auto.
Qed.

Definition propagation_facts : fset (V * X) :=
  Worklist.closure (propagation_next reverse_adjacency) propagation_domain propagation_domain_closed propagation_domain_finite propagation_initial propagation_initial_in_domain.

Definition least_solution : V -> fset X :=
  FPM.lookup_set (FPM.fromFSet propagation_facts).

Lemma propagation_facts_complete
  : (forall v, forall x, v ∈ nodes -> x ∈ FPM.lookup_set seed v -> (v, x) ∈ propagation_facts) /\ (forall v, forall v', forall x, v ∈ nodes -> L.In v' (adjacency v) -> (v', x) ∈ propagation_facts -> (v, x) ∈ propagation_facts).
Proof.
  assert (SPEC : (forall p, p ∈ propagation_initial -> p ∈ propagation_facts) /\ (forall p, forall q, p ∈ propagation_facts -> L.In q (propagation_next reverse_adjacency p) -> q ∈ propagation_facts)).
  { unfold propagation_facts. eapply Worklist.closure_complete. }
  pose proof SPEC as [INITIAL CLOSED]. split; i.
  - eapply INITIAL. rewrite in_propagation_initial_iff; auto.
  - eapply CLOSED; eauto. rewrite in_propagation_next_iff; auto.
Qed.

Hypothesis adjacency_correct : forall v, forall v', L.In v' (adjacency v) <-> (v, v') \in A.

Lemma propagation_facts_sound (v : V) (x : X)
  (H_fact : (v, x) ∈ propagation_facts)
  : v ∈ nodes /\ (exists w, w \in propagate_trace x v).
Proof.
  unfold propagation_facts in H_fact.
  apply Worklist.closure_sound with (P := fun p : V * X => fst p ∈ nodes /\ (exists w, w \in propagate_trace (snd p) (fst p))) in H_fact.
  - exact H_fact.
  - intros [v' x'] [v0 x0] H_trace H_next. rewrite in_propagation_next_iff in H_next.
    simpl in *. pose proof H_trace as (H_v' & w & H_trace'). pose proof H_next as (H_v0 & H_edge & EQ).
    subst x0. split; auto. exists (v' :: w). econs; eauto. now rewrite <- adjacency_correct.
  - intros [v0 x0] H_in. rewrite in_propagation_initial_iff in H_in. simpl. des; split; eauto.
Qed.

Hypothesis nodes_closed : forall v, v ∈ nodes -> forall v', (v, v') \in A -> v' ∈ nodes.

Lemma least_solution_correct (v : V)
  (IN : v ∈ nodes)
  : forall x : X, x ∈ least_solution v <-> (exists w, w \in propagate_trace x v).
Proof.
  intros x. unfold least_solution. rewrite FPM.fromFSet_correct_eq. split.
  - intros H_fact. obtain [_ H_trace] with H_fact by propagation_facts_sound. exact H_trace.
  - intros [w H_trace]. find* [INITIAL CLOSED] by propagation_facts_complete.
    induction H_trace; eauto. eapply CLOSED; eauto. now rewrite adjacency_correct.
Qed.

Theorem least_solution_of_recursive_equation
  : recursive_equation (fun v : V => { x : X | x ∈ least_solution v }%function) /\ ⟪ LEAST : forall F, recursive_equation F -> forall v, v ∈ nodes -> { x : X | x ∈ least_solution v }%function \subseteq F v ⟫.
Proof.
  split.
  - intros v IN x. unnw. unfold E.In at 1 2. rewrite least_solution_correct by eauto. split.
    + intros [w H_trace]. inv H_trace; auto. right. esplits; eauto. rewrite least_solution_correct; eauto.
    + intros [H_in_seed | (v' & H_in_solution & H_edge)]; eauto.
      rewrite least_solution_correct in H_in_solution by eauto.
      destruct H_in_solution as [w H_trace]. exists (v' :: w). econs; eauto.
  - intros F H_rec v IN x H_x. red in H_x. unfold least_solution in H_x. rewrite least_solution_correct in H_x by eauto.
    destruct H_x as [w H_trace]. induction H_trace; eapply H_rec; eauto. unnw. right; esplits; eauto.
Qed.

End PROPAGATION.

End Digraph.

Section PROPAGATION_SIMULATION.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V : Type@{U_vertices}} {X : Type} {V' : Type@{U_vertices}} {X' : Type}.
Context {V_isPoset : isPoset V} {X_isPoset : isPoset X} {V'_isPoset : isPoset V'} {X'_isPoset : isPoset X'}.
Context {HsOrd_V : HsOrd V} {HsOrd_X : HsOrd X} {HsOrd_V' : HsOrd V'} {HsOrd_X' : HsOrd X'}.

Variable encode_v : V -> V'.
Variable encode_x : X -> X'.
Variable seed : fpmap V (fset X).
Variable nodes : fset V.
Variable adjacency : V -> list V.

Variable seed' : fpmap V' (fset X').
Variable nodes' : fset V'.
Variable adjacency' : V' -> list V'.

Lemma propagation_facts_map (v : V) (x : X)
  (NODES : forall v, v ∈ nodes -> encode_v v ∈ nodes')
  (SEEDS : forall v, forall x, v ∈ nodes -> x ∈ FPM.lookup_set seed v -> encode_x x ∈ FPM.lookup_set seed' (encode_v v))
  (EDGES : forall v, forall v', v ∈ nodes -> L.In v' (adjacency v) -> L.In (encode_v v') (adjacency' (encode_v v)))
  (FACT : (v, x) ∈ propagation_facts seed nodes adjacency)
  : (encode_v v, encode_x x) ∈ propagation_facts seed' nodes' adjacency'.
Proof.
  pose proof (propagation_facts_complete seed' nodes' adjacency') as [INITIAL NEXT].
  assert (SOUND : forall p : V * X, p ∈ propagation_facts seed nodes adjacency -> (encode_v (fst p), encode_x (snd p)) ∈ propagation_facts seed' nodes' adjacency').
  { eapply Worklist.closure_sound.
    - intros [v' x'] [v'' x''] PREVIOUS EDGE. rewrite in_propagation_next_iff in EDGE.
      destruct EDGE as (NODE & EDGE & EQ). simpl in *. subst x''.
      eapply NEXT with (v' := encode_v v').
      + now eapply NODES.
      + eapply EDGES; [exact NODE | exact EDGE].
      + exact PREVIOUS.
    - intros [v' x'] IN. rewrite in_propagation_initial_iff in IN.
      destruct IN as [NODE SEED]. simpl. eapply INITIAL.
      + now eapply NODES.
      + now eapply SEEDS.
  }
  exact (SOUND (v, x) FACT).
Qed.

End PROPAGATION_SIMULATION.

Section PROPAGATION_SEED_EXTENSIONALITY.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V : Type@{U_vertices}} {X : Type}.
Context {V_isPoset : isPoset V} {X_isPoset : isPoset X} {HsOrd_V : HsOrd V} {HsOrd_X : HsOrd X}.

Variable seed : fpmap V (fset X).
Variable seed' : fpmap V (fset X).
Variable nodes : fset V.
Variable adjacency : V -> list V.

Hypothesis SEEDS : forall v, forall x, v ∈ nodes -> (x ∈ FPM.lookup_set seed v <-> x ∈ FPM.lookup_set seed' v).

Lemma propagation_facts_seed_ext (v : V) (x : X)
  : (v, x) ∈ propagation_facts seed nodes adjacency <-> (v, x) ∈ propagation_facts seed' nodes adjacency.
Proof.
  split; intros FACT.
  - eapply propagation_facts_map with (encode_v := id) (encode_x := id) (seed := seed) (nodes := nodes) (adjacency := adjacency).
    + intros v' IN. exact IN.
    + intros v' x' NODE IN. now rewrite <- SEEDS by exact NODE.
    + intros v' v'' NODE EDGE. exact EDGE.
    + exact FACT.
  - eapply propagation_facts_map with (encode_v := id) (encode_x := id) (seed := seed') (nodes := nodes) (adjacency := adjacency).
    + intros v' IN. exact IN.
    + intros v' x' NODE IN. now rewrite SEEDS by exact NODE.
    + intros v' v'' NODE EDGE. exact EDGE.
    + exact FACT.
Qed.

Corollary least_solution_seed_data (v : V)
  : FSet.data (least_solution seed nodes adjacency v) = FSet.data (least_solution seed' nodes adjacency v).
Proof.
  rewrite <- FS.data_eq_iff, FS.eq_spec. intros x. rewrite !FS.In_eq_iff.
  unfold least_solution. rewrite !FPM.fromFSet_correct_eq.
  now rewrite <- propagation_facts_seed_ext.
Qed.

End PROPAGATION_SEED_EXTENSIONALITY.

Section PROPAGATION_TABLE.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V : Type@{U_vertices}} {X : Type}.
Context {V_isPoset : isPoset V} {X_isPoset : isPoset X} {HsOrd_V : HsOrd V} {HsOrd_X : HsOrd X}.

Variable seed : fpmap V (fset X).
Variable nodes : fset V.
Variable adjacency : V -> list V.

Fixpoint edges_absent (vs : list V) {struct vs} : bool :=
  match vs with
  | [] => true
  | v :: vs' =>
    if L.null (adjacency v) then
      edges_absent vs'
    else
      false
  end.

Lemma edges_absent_spec (vs : list V)
  : edges_absent vs = true <-> (forall v, L.In v vs -> adjacency v = []).
Proof.
  induction vs as [ | v vs IH]; simpl.
  - split; [intros _ v [] | reflexivity].
  - destruct (adjacency v) as [ | v' vs'] eqn: EDGES.
    + rewrite IH. split.
      * intros NONE v' [<- | IN]; [exact EDGES | now eapply NONE].
      * intros NONE v' IN. eapply NONE. now right.
    + split; [discriminate | ]. intros NONE.
      assert (EMPTY : adjacency v = []).
      { eapply NONE. now left. }
      congruence.
Qed.

Lemma propagation_facts_no_edges (v : V) (x : X)
  (NO_EDGES : forall v', v' ∈ nodes -> adjacency v' = [])
  : (v, x) ∈ propagation_facts seed nodes adjacency <-> (v ∈ nodes /\ x ∈ FPM.lookup_set seed v).
Proof.
  split.
  - assert (INITIAL : forall p, p ∈ propagation_facts seed nodes adjacency -> p ∈ FPM.initial_facts nodes seed).
    { eapply Worklist.closure_sound.
      - intros [v' x'] [v'' x''] PREVIOUS EDGE. rewrite in_propagation_next_iff in EDGE.
        destruct EDGE as (NODE & EDGE & EQ). rewrite NO_EDGES in EDGE by exact NODE. contradiction.
      - intros p IN. exact IN.
    }
    intros FACT. obtain IN with FACT by INITIAL. now rewrite FPM.in_initial_facts_eq_iff in IN.
  - intros [NODE IN]. pose proof (propagation_facts_complete seed nodes adjacency) as [INITIAL NEXT].
    eapply INITIAL; [exact NODE | exact IN].
Qed.

Definition propagate_table : fpmap V (fset X) :=
  if edges_absent (FSet.data nodes) then FPM.tabulate (FPM.lookup_set seed) (FSet.data nodes) else FPM.fromFSet (propagation_facts seed nodes adjacency).

Lemma propagate_table_spec (v : V) (x : X)
  : x ∈ FPM.lookup_set propagate_table v <-> x ∈ least_solution seed nodes adjacency v.
Proof.
  unfold propagate_table, least_solution. destruct (edges_absent (FSet.data nodes)) eqn: EMPTY; [ | reflexivity].
  rewrite edges_absent_spec in EMPTY. rewrite FPM.fromFSet_correct_eq, propagation_facts_no_edges by exact EMPTY.
  unfold FPM.lookup_set at 1. rewrite FPM.lookup_tabulate.
  destruct (L.in_dec _ v (FSet.data nodes)) as [IN | ABSENT]; cbn beta iota.
  - tauto.
  - rewrite FS.in_empty_eq_iff. tauto.
Qed.

Corollary propagate_table_data (v : V)
  : FSet.data (FPM.lookup_set propagate_table v) = FSet.data (least_solution seed nodes adjacency v).
Proof.
  rewrite <- FS.data_eq_iff, FS.eq_spec. intros x. rewrite !FS.In_eq_iff.
  now rewrite <- propagate_table_spec.
Qed.

End PROPAGATION_TABLE.

Section KEY_TRANSPORT.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V : Type@{U_vertices}} {X : Type} {V' : Type@{U_vertices}} {X' : Type}.
Context {V_isPoset : isPoset V} {X_isPoset : isPoset X} {V'_isPoset : isPoset V'} {X'_isPoset : isPoset X'}.
Context {HsOrd_V : HsOrd V} {HsOrd_X : HsOrd X} {HsOrd_V' : HsOrd V'} {HsOrd_X' : HsOrd X'}.

Variable encode_v : V -> V'.
Variable encode_x : X -> X'.
Variable seed : fpmap V (fset X).
Variable nodes : fset V.
Variable adjacency : V -> list V.
Variable decode_v : V' -> V.
Variable decode_x : X' -> X.

Hypothesis decode_encode_v : forall v, decode_v (encode_v v) = v.
Hypothesis encode_decode_v : forall v', encode_v (decode_v v') = v'.
Hypothesis decode_encode_x : forall x, decode_x (encode_x x) = x.
Hypothesis encode_decode_x : forall x', encode_x (decode_x x') = x'.

Definition transported_nodes : fset V' :=
  FS.map encode_v nodes.

Definition transported_seed : fpmap V' (fset X') :=
  let HACK go := FPM.of_list (L.map go (FSet.data nodes)) in
  HACK $ fun v => (encode_v v, FS.map encode_x (FPM.lookup_set seed v)).

Definition transported_adjacency : V' -> list V' :=
  fun v' => L.map encode_v (adjacency (decode_v v')).

Definition transported_facts : fset (V' * X') :=
  propagation_facts transported_seed transported_nodes transported_adjacency.

Definition transported_table : fpmap V' (fset X') :=
  FPM.fromFSet transported_facts.

Definition encoded_solution (table : fpmap V' (fset X')) : V -> fset X' :=
  fun v => FPM.lookup_set table (encode_v v).

Definition decoded_solution (table : fpmap V' (fset X')) : V -> fset X :=
  let HACK go := go (FPM.map (FS.map decode_x) table) in
  HACK $ fun table' => fun v => FPM.lookup_set table' (encode_v v).

Definition transported_solution : V -> fset X :=
  decoded_solution transported_table.

Definition transported_table_from (seed' : fpmap V' (fset X')) : fpmap V' (fset X') :=
  FPM.fromFSet (propagation_facts seed' transported_nodes transported_adjacency).

Definition transported_solution_from (seed' : fpmap V' (fset X')) : V -> fset X :=
  decoded_solution (transported_table_from seed').

Lemma decoded_solution_spec (table : fpmap V' (fset X')) (v : V) (x : X)
  : x ∈ decoded_solution table v <-> (exists x', decode_x x' = x /\ x' ∈ FPM.lookup_set table (encode_v v)).
Proof.
  unfold decoded_solution, B.dollar, FPM.lookup_set. rewrite FPM.lookup_map.
  destruct (FPM.lookup (encode_v v) table) as [xs | ]; simpl.
  - now rewrite <- FS.in_map_eq_iff.
  - split; [contradiction | ]. intros (x' & EQ & IN). exact IN.
Qed.

Lemma decoded_solution_encoded_spec (table : fpmap V' (fset X')) (v : V) (x : X)
  : x ∈ decoded_solution table v <-> encode_x x ∈ encoded_solution table v.
Proof.
  unfold encoded_solution. rewrite decoded_solution_spec. split.
  - intros (x' & <- & IN). now rewrite encode_decode_x.
  - intros IN. exists (encode_x x). split; [eapply decode_encode_x | exact IN].
Qed.

Lemma transported_nodes_spec (v' : V')
  : v' ∈ transported_nodes <-> decode_v v' ∈ nodes.
Proof.
  unfold transported_nodes. rewrite FS.in_map_eq_iff. split.
  - intros (v & <- & IN). now rewrite decode_encode_v.
  - intros IN. exists (decode_v v'). split; [eapply encode_decode_v | exact IN].
Qed.

Lemma transported_seed_lookup (v' : V')
  : FPM.lookup v' transported_seed = if L.in_dec (HsOrd_implies_EqDec HsOrd_V) (decode_v v') (FSet.data nodes) then Some (FS.map encode_x (FPM.lookup_set seed (decode_v v'))) else None.
Proof.
  unfold transported_seed, B.dollar.
  assert (ENTRY : forall xs, L.In (v', xs) (L.map (fun v => (encode_v v, FS.map encode_x (FPM.lookup_set seed v))) (FSet.data nodes)) <-> (decode_v v' ∈ nodes /\ xs = FS.map encode_x (FPM.lookup_set seed (decode_v v')))).
  { intros xs. rewrite L.in_map_iff. split.
    - intros (v & EQ & NODE). injection EQ as KEY VALUE.
      assert (SAME : v = decode_v v').
      { rewrite <- KEY, decode_encode_v. reflexivity. }
      subst v. split; [exact NODE | now symmetry].
    - intros [NODE ->]. exists (decode_v v'). split; [ | exact NODE].
      now rewrite encode_decode_v.
  }
  destruct (L.in_dec (HsOrd_implies_EqDec HsOrd_V) (decode_v v') (FSet.data nodes)) as [NODE | ABSENT].
  - assert (MEMBER : L.In (v', FS.map encode_x (FPM.lookup_set seed (decode_v v'))) (L.map (fun v => (encode_v v, FS.map encode_x (FPM.lookup_set seed v))) (FSet.data nodes))) by now rewrite ENTRY.
    obtain (xs & LOOKUP) with MEMBER by FPM.lookup_of_list_complete.
    obtain FOUND with LOOKUP by FPM.lookup_of_list_sound. rewrite ENTRY in FOUND.
    destruct FOUND as [_ ->]. exact LOOKUP.
  - destruct (FPM.lookup _ _) as [xs | ] eqn: LOOKUP; [ | reflexivity].
    obtain FOUND with LOOKUP by FPM.lookup_of_list_sound. rewrite ENTRY in FOUND. tauto.
Qed.

Lemma transported_seed_spec (v' : V') (x' : X')
  : x' ∈ FPM.lookup_set transported_seed v' <-> (decode_v v' ∈ nodes /\ decode_x x' ∈ FPM.lookup_set seed (decode_v v')).
Proof.
  unfold FPM.lookup_set at 1. rewrite transported_seed_lookup.
  destruct (L.in_dec (HsOrd_implies_EqDec HsOrd_V) (decode_v v') (FSet.data nodes)) as [NODE | ABSENT]; cbn beta iota.
  - rewrite FS.in_map_eq_iff. split.
    + intros (x & <- & IN). rewrite decode_encode_x. now split.
    + intros [_ IN]. exists (decode_x x'). split; [eapply encode_decode_x | exact IN].
  - rewrite FS.in_empty_eq_iff. tauto.
Qed.

Lemma transported_adjacency_spec (v' : V') (v'' : V')
  : L.In v'' (transported_adjacency v') <-> L.In (decode_v v'') (adjacency (decode_v v')).
Proof.
  unfold transported_adjacency. rewrite L.in_map_iff. split.
  - intros (v & <- & IN). now rewrite decode_encode_v.
  - intros IN. exists (decode_v v''). split; [eapply encode_decode_v | exact IN].
Qed.

Lemma transported_facts_decode (v' : V') (x' : X')
  (FACT : (v', x') ∈ transported_facts)
  : (decode_v v', decode_x x') ∈ propagation_facts seed nodes adjacency.
Proof.
  eapply propagation_facts_map with (encode_v := decode_v) (encode_x := decode_x) (seed := transported_seed) (nodes := transported_nodes) (adjacency := transported_adjacency).
  - intros v'' IN. now rewrite transported_nodes_spec in IN.
  - intros v'' x'' NODE IN. now rewrite transported_seed_spec in IN.
  - intros v'' v''' NODE EDGE. now rewrite transported_adjacency_spec in EDGE.
  - exact FACT.
Qed.

Lemma transported_facts_spec (v : V) (x : X)
  : (encode_v v, encode_x x) ∈ transported_facts <-> (v, x) ∈ propagation_facts seed nodes adjacency.
Proof.
  split.
  - intros FACT. obtain DECODED with FACT by transported_facts_decode.
    now rewrite decode_encode_v, decode_encode_x in DECODED.
  - intros FACT. eapply propagation_facts_map with (seed := seed) (nodes := nodes) (adjacency := adjacency).
    + intros v' IN. now rewrite transported_nodes_spec, decode_encode_v.
    + intros v' x' NODE IN. rewrite transported_seed_spec, decode_encode_v, decode_encode_x. now split.
    + intros v' v'' NODE EDGE. now rewrite transported_adjacency_spec, !decode_encode_v.
    + exact FACT.
Qed.

Theorem transported_solution_spec (v : V) (x : X)
  : x ∈ transported_solution v <-> x ∈ least_solution seed nodes adjacency v.
Proof.
  unfold transported_solution. rewrite decoded_solution_spec.
  unfold transported_table, least_solution. rewrite FPM.fromFSet_correct_eq. split.
  - intros (x' & EQ & IN). rewrite FPM.fromFSet_correct_eq in IN.
    obtain DECODED with IN by transported_facts_decode. rewrite decode_encode_v, EQ in DECODED.
    exact DECODED.
  - intros IN. exists (encode_x x). split; [eapply decode_encode_x | ].
    rewrite FPM.fromFSet_correct_eq, transported_facts_spec. exact IN.
Qed.

Corollary transported_solution_data (v : V)
  : FSet.data (transported_solution v) = FSet.data (least_solution seed nodes adjacency v).
Proof.
  rewrite <- FS.data_eq_iff, FS.eq_spec. intros x. rewrite !FS.In_eq_iff.
  now rewrite <- transported_solution_spec.
Qed.

Lemma transported_solution_from_spec (seed' : fpmap V' (fset X')) (v : V) (x : X)
  (SEEDS : forall v', forall x', v' ∈ nodes -> (encode_x x' ∈ FPM.lookup_set seed' (encode_v v') <-> x' ∈ FPM.lookup_set seed v'))
  : x ∈ transported_solution_from seed' v <-> x ∈ least_solution seed nodes adjacency v.
Proof.
  assert (EXT : forall v', forall x', v' ∈ transported_nodes -> (x' ∈ FPM.lookup_set seed' v' <-> x' ∈ FPM.lookup_set transported_seed v')).
  { intros v' x' NODE. rewrite transported_nodes_spec in NODE.
    rewrite transported_seed_spec. pose proof (SEEDS (decode_v v') (decode_x x') NODE) as EQ.
    rewrite encode_decode_v, encode_decode_x in EQ. tauto.
  }
  assert (FACTS : forall v', forall x', (v', x') ∈ propagation_facts seed' transported_nodes transported_adjacency <-> (v', x') ∈ transported_facts).
  { intros v' x'. unfold transported_facts. eapply propagation_facts_seed_ext. exact EXT. }
  rewrite <- transported_solution_spec.
  unfold transported_solution_from, transported_solution. rewrite !decoded_solution_spec.
  unfold transported_table_from, transported_table. split.
  - intros (x' & EQ & IN). exists x'. split; [exact EQ | ].
    rewrite FPM.fromFSet_correct_eq in IN |- *. now rewrite <- FACTS.
  - intros (x' & EQ & IN). exists x'. split; [exact EQ | ].
    rewrite FPM.fromFSet_correct_eq in IN |- *. now rewrite FACTS.
Qed.

Corollary transported_solution_from_data (seed' : fpmap V' (fset X')) (v : V)
  (SEEDS : forall v', forall x', v' ∈ nodes -> (encode_x x' ∈ FPM.lookup_set seed' (encode_v v') <-> x' ∈ FPM.lookup_set seed v'))
  : FSet.data (transported_solution_from seed' v) = FSet.data (least_solution seed nodes adjacency v).
Proof.
  rewrite <- FS.data_eq_iff, FS.eq_spec. intros x. rewrite !FS.In_eq_iff.
  now eapply transported_solution_from_spec.
Qed.

Lemma encoded_solution_from_spec (seed' : fpmap V' (fset X')) (v : V) (x : X)
  (SEEDS : forall v', forall x', v' ∈ nodes -> (encode_x x' ∈ FPM.lookup_set seed' (encode_v v') <-> x' ∈ FPM.lookup_set seed v'))
  : encode_x x ∈ encoded_solution (transported_table_from seed') v <-> x ∈ least_solution seed nodes adjacency v.
Proof.
  rewrite <- decoded_solution_encoded_spec.
  change (x ∈ transported_solution_from seed' v <-> x ∈ least_solution seed nodes adjacency v).
  now eapply transported_solution_from_spec.
Qed.

End KEY_TRANSPORT.

#[global] Arguments isAcyclic : clear implicits.

Module FiniteLabeledDigraph.

#[universes(template), projections(primitive)]
Class t (V : Type) (L : Type) : Type :=
  mk
  { enum_vertices : list V
  ; labeled_edges : V -> V -> list L
  ; vertex_closed (v_tl : V) (label : L) (v_hd : V)
    (LABELED_EDGE : L.In label (labeled_edges v_tl v_hd))
    : L.In v_tl enum_vertices /\ L.In v_hd enum_vertices
  } as G.

#[global] Arguments mk {V} {L}.

End FiniteLabeledDigraph.

Section FiniteLabeledDigraphTheory.

Context {V : Type@{FiniteLabeledDigraph.t.u0}} {L : Type@{FiniteLabeledDigraph.t.u1}}.

Definition enum_vertices (G : FiniteLabeledDigraph.t V L) : fin_ensemble V :=
  G.(FiniteLabeledDigraph.enum_vertices).

Definition labeled_edges (G : FiniteLabeledDigraph.t V L) : V -> V -> fin_ensemble L :=
  G.(FiniteLabeledDigraph.labeled_edges).

Corollary tl_closed (G : FiniteLabeledDigraph.t V L) (v_tl : V) (label : L) (v_hd : V)
  (LABEL : L.In label (labeled_edges G v_tl v_hd))
  : L.In v_tl (enum_vertices G).
Proof.
  exact (proj1 (G.(FiniteLabeledDigraph.vertex_closed) v_tl label v_hd LABEL)).
Qed.

Corollary hd_closed (G : FiniteLabeledDigraph.t V L) (v_tl : V) (label : L) (v_hd : V)
  (LABEL : L.In label (labeled_edges G v_tl v_hd))
  : L.In v_hd (enum_vertices G).
Proof.
  exact (proj2 (G.(FiniteLabeledDigraph.vertex_closed) v_tl label v_hd LABEL)).
Qed.

Definition edge (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) (v' : V) : Prop :=
  L.In label (labeled_edges G v v').

Definition underlying (G : FiniteLabeledDigraph.t V L) : ensemble (V * V) :=
  fun '(v, v') => exists label : L, edge G v label v'.

Corollary in_underlying_iff (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V)
  : (v, v') \in underlying G <-> (exists label : L, edge G v label v').
Proof.
  reflexivity.
Qed.

#[global, refine]
Instance FiniteLabeledDigraph_isSetoid : isSetoid (FiniteLabeledDigraph.t V L) :=
  { eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) := ⟪ VERTICES : forall v : V, L.In v (enum_vertices G) <-> L.In v (enum_vertices G') ⟫ /\ ⟪ EDGES : forall v : V, forall label : L, forall v' : V, edge G v label v' <-> edge G' v label v' ⟫ }.
Proof.
  split.
  - intros G. unnw. split; i; reflexivity.
  - intros G G' [VERTICES EDGES]. unnw. split; i; symmetry; eauto.
  - intros G G' G'' [VERTICES EDGES] [VERTICES' EDGES']. unnw. split; i; etransitivity; eauto.
Defined.

Corollary FiniteLabeledDigraph_eqProp_iff (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L)
  : G == G' <-> ((forall v : V, L.In v (enum_vertices G) <-> L.In v (enum_vertices G')) /\ (forall v : V, forall label : L, forall v' : V, edge G v label v' <-> edge G' v label v')).
Proof.
  reflexivity.
Qed.

#[global]
Instance underlying_eqPropCompatible1
  : eqPropCompatible1 underlying.
Proof.
  intros G G' EQ. rewrite FiniteLabeledDigraph_eqProp_iff in EQ. destruct EQ as [VERTICES EDGES].
  intros [v v']. rewrite !in_underlying_iff. split; intros [label H_edge]; exists label; now eapply EDGES.
Qed.

Definition adjacency (G : FiniteLabeledDigraph.t V L) (v : V) : fin_ensemble V :=
  L.filter (fun v' : V => negb (L.null (labeled_edges G v v'))) (enum_vertices G).

Lemma adjacency_correct (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V)
  : L.In v' (adjacency G v) <-> (v, v') \in underlying G.
Proof.
  unfold adjacency. rewrite L.filter_In, in_underlying_iff, negb_true_iff, L.null_spec. unfold edge. split.
  - intros [IN NONEMPTY]. pose proof (L.exists_last NONEMPTY) as (labels & label & EQ).
    exists label. rewrite EQ, L.in_app_iff. right. now left.
  - intros [label LABEL]. split.
    + eapply hd_closed. exact LABEL.
    + intros H_nil. rewrite H_nil in LABEL. contradiction.
Qed.

Corollary adjacency_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) (v : V) (v' : V)
  (EQ : G == G')
  : L.In v' (adjacency G v) <-> L.In v' (adjacency G' v).
Proof.
  rewrite !adjacency_correct. exact (underlying_eqPropCompatible1 G G' EQ (v, v')).
Qed.

Section SUCCESSORS.

Context {L_hasEqDec : hasEqDec L}.

Definition successors (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) : fin_ensemble V :=
  L.filter (fun v' : V => L.existsb (Prelude.eqb label) (labeled_edges G v v')) (enum_vertices G).

Lemma successors_correct (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) (v' : V)
  : L.In v' (successors G v label) <-> edge G v label v'.
Proof.
  unfold successors. rewrite L.filter_In, L.existsb_exists. unfold edge. split.
  - intros (IN & label' & LABEL & EQ). rewrite eqb_eq in EQ. now subst label'.
  - intros LABEL. split.
    + eapply hd_closed. exact LABEL.
    + exists label. split; [exact LABEL | now rewrite eqb_eq].
Qed.

Corollary successors_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) (v : V) (label : L) (v' : V)
  (EQ : G == G')
  : L.In v' (successors G v label) <-> L.In v' (successors G' v label).
Proof.
  rewrite !successors_correct. eapply EQ.
Qed.

End SUCCESSORS.

#[projections(primitive)]
Record OutEdges {G : FiniteLabeledDigraph.t V L} : Type :=
  mkOutEdges
  { out_edges : V -> list (L * V)
  ; out_edges_spec (v : V) (label : L) (v' : V)
    : L.In (label, v') (out_edges v) <-> edge G v label v'
  } as out.

#[local] Arguments OutEdges : clear implicits.
#[local] Arguments mkOutEdges {G}.

Section GRAPH_OPERATIONS.

Lemma reverse_vertex_closed (G : FiniteLabeledDigraph.t V L) (v_tl : V) (label : L) (v_hd : V)
  (LABEL : L.In label (labeled_edges G v_hd v_tl))
  : L.In v_tl (enum_vertices G) /\ L.In v_hd (enum_vertices G).
Proof.
  split.
  - eapply hd_closed. exact LABEL.
  - eapply tl_closed. exact LABEL.
Qed.

Definition reverse (G : FiniteLabeledDigraph.t V L) : FiniteLabeledDigraph.t V L :=
  {|
    FiniteLabeledDigraph.enum_vertices := enum_vertices G;
    FiniteLabeledDigraph.labeled_edges := fun v_tl : V => fun v_hd : V => labeled_edges G v_hd v_tl;
    FiniteLabeledDigraph.vertex_closed := reverse_vertex_closed G;
  |}.

Corollary in_enum_vertices_reverse_iff (G : FiniteLabeledDigraph.t V L) (v : V)
  : L.In v (enum_vertices (reverse G)) <-> L.In v (enum_vertices G).
Proof.
  reflexivity.
Qed.

Corollary edge_reverse_iff (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) (v' : V)
  : edge (reverse G) v label v' <-> edge G v' label v.
Proof.
  reflexivity.
Qed.

Lemma restrict_labels_vertex_closed (p : L -> bool) (G : FiniteLabeledDigraph.t V L) (v_tl : V) (label : L) (v_hd : V)
  (LABEL : L.In label (L.filter p (labeled_edges G v_tl v_hd)))
  : L.In v_tl (enum_vertices G) /\ L.In v_hd (enum_vertices G).
Proof.
  rewrite L.filter_In in LABEL. destruct LABEL as [LABEL _].
  split; [eapply tl_closed | eapply hd_closed]; exact LABEL.
Qed.

Definition restrict_labels (p : L -> bool) (G : FiniteLabeledDigraph.t V L) : FiniteLabeledDigraph.t V L :=
  {|
    FiniteLabeledDigraph.enum_vertices := enum_vertices G;
    FiniteLabeledDigraph.labeled_edges := fun v_tl : V => fun v_hd : V => L.filter p (labeled_edges G v_tl v_hd);
    FiniteLabeledDigraph.vertex_closed := restrict_labels_vertex_closed p G;
  |}.

Corollary in_enum_vertices_restrict_labels_iff (p : L -> bool) (G : FiniteLabeledDigraph.t V L) (v : V)
  : L.In v (enum_vertices (restrict_labels p G)) <-> L.In v (enum_vertices G).
Proof.
  reflexivity.
Qed.

Corollary edge_restrict_labels_iff (p : L -> bool) (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) (v' : V)
  : edge (restrict_labels p G) v label v' <-> (edge G v label v' /\ p label = true).
Proof.
  now setoid_rewrite <- L.filter_In.
Qed.

Lemma induced_vertex_closed (p : V -> bool) (G : FiniteLabeledDigraph.t V L) (v_tl : V) (label : L) (v_hd : V)
  (LABEL : L.In label (if p v_tl && p v_hd then labeled_edges G v_tl v_hd else []))
  : L.In v_tl (L.filter p (enum_vertices G)) /\ L.In v_hd (L.filter p (enum_vertices G)).
Proof.
  destruct (p v_tl) eqn: H_tl, (p v_hd) eqn: H_hd; simpl in LABEL; try contradiction.
  rewrite !L.filter_In. split; split; eauto using tl_closed, hd_closed.
Qed.

Definition induced (p : V -> bool) (G : FiniteLabeledDigraph.t V L) : FiniteLabeledDigraph.t V L :=
  {|
    FiniteLabeledDigraph.enum_vertices := L.filter p (enum_vertices G);
    FiniteLabeledDigraph.labeled_edges := fun v_tl : V => fun v_hd : V => if p v_tl && p v_hd then labeled_edges G v_tl v_hd else [];
    FiniteLabeledDigraph.vertex_closed := induced_vertex_closed p G;
  |}.

Corollary in_enum_vertices_induced_iff (p : V -> bool) (G : FiniteLabeledDigraph.t V L) (v : V)
  : L.In v (enum_vertices (induced p G)) <-> (L.In v (enum_vertices G) /\ p v = true).
Proof.
  now rewrite <- L.filter_In.
Qed.

Lemma edge_induced_iff (p : V -> bool) (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) (v' : V)
  : edge (induced p G) v label v' <-> (edge G v label v' /\ p v = true /\ p v' = true).
Proof.
  unfold edge, induced, labeled_edges; cbn.
  destruct (p v), (p v'); simpl; intuition congruence.
Qed.

#[global]
Instance reverse_eqPropCompatible1
  : eqPropCompatible1 reverse.
Proof.
  intros G G' EQ. rewrite FiniteLabeledDigraph_eqProp_iff in *. destruct EQ as [VERTICES EDGES]. split; i.
  - rewrite !in_enum_vertices_reverse_iff. eapply VERTICES.
  - rewrite !edge_reverse_iff. eapply EDGES.
Qed.

#[global]
Instance restrict_labels_eqPropCompatible1 (p : L -> bool)
  : eqPropCompatible1 (restrict_labels p).
Proof.
  intros G G' EQ. rewrite FiniteLabeledDigraph_eqProp_iff in *. destruct EQ as [VERTICES EDGES]. split; i.
  - rewrite !in_enum_vertices_restrict_labels_iff. eapply VERTICES.
  - rewrite !edge_restrict_labels_iff. now rewrite EDGES.
Qed.

#[global]
Instance induced_eqPropCompatible1 (p : V -> bool)
  : eqPropCompatible1 (induced p).
Proof.
  intros G G' EQ. rewrite FiniteLabeledDigraph_eqProp_iff in *. destruct EQ as [VERTICES EDGES]. split; i.
  - rewrite !in_enum_vertices_induced_iff. now rewrite VERTICES.
  - rewrite !edge_induced_iff. now rewrite EDGES.
Qed.

Lemma reverse_involutive (G : FiniteLabeledDigraph.t V L)
  : reverse (reverse G) == G.
Proof.
  rewrite FiniteLabeledDigraph_eqProp_iff. split.
  - intros v. rewrite !in_enum_vertices_reverse_iff. reflexivity.
  - intros v label v'. rewrite !edge_reverse_iff. reflexivity.
Qed.

End GRAPH_OPERATIONS.

Section LABELED_WALK.

Variable G : FiniteLabeledDigraph.t V L.

#[local] Notation "v ⟿[  label  ] v'" := (edge G v label v').

Inductive lwalk (v : V) : V -> ensemble (list (L * V)) :=
  | lwalk_refl
    : v ~~~[ [] ]~~> v
  | lwalk_step (v0 : V) (v1 : V) (label : L) (tr : list (L * V))
    (H_edge : v0 ⟿[ label ] v1)
    (H_lwalk : v1 ~~~[ tr ]~~> v)
    : v0 ~~~[ (label, v1) :: tr ]~~> v
  where " src ~~~[ tr ]~~> tgt " := (tr \in lwalk tgt src) : type_scope.

#[local] Hint Constructors lwalk : core.

Lemma lwalk_last (v0 : V) (v : V) (tr : list (L * V))
  (WALK : v0 ~~~[ tr ]~~> v)
  : v = last (map snd tr) v0.
Proof.
  induction WALK as [ | v0 v1 label tr H_edge WALK IH].
  - reflexivity.
  - cbn [map snd]. rewrite -> L.last_cons. exact IH.
Qed.

Lemma lwalk_app (v1 : V) (v2 : V) (v : V) (tr1 : list (L * V)) (tr2 : list (L * V))
  (WALK1 : v1 ~~~[ tr1 ]~~> v2)
  (WALK2 : v2 ~~~[ tr2 ]~~> v)
  : v1 ~~~[ tr1 ++ tr2 ]~~> v.
Proof.
  induction WALK1 as [ | v0 v1 label tr1 H_edge WALK1 IH]; simpl.
  - exact WALK2.
  - econs 2; [exact H_edge | exact IH].
Qed.

Theorem lwalk_app_iff (v0 : V) (v' : V) (tr1 : list (L * V)) (tr2 : list (L * V))
  : v0 ~~~[ tr1 ++ tr2 ]~~> v' <-> (exists v, v0 ~~~[ tr1 ]~~> v /\ v ~~~[ tr2 ]~~> v').
Proof.
  split.
  - intros WALK. revert v0 WALK. induction tr1 as [ | [label v1] tr1 IH]; simpl; i; eauto.
    inv WALK. apply IH in H_lwalk. des; eauto.
  - intros (v & WALK1 & WALK2). eapply lwalk_app; eauto.
Qed.

Corollary lwalk_snoc (v0 : V) (v1 : V) (v : V) (label : L) (tr : list (L * V))
  (WALK : v0 ~~~[ tr ]~~> v1)
  (H_edge : v1 ⟿[ label ] v)
  : v0 ~~~[ tr ++ [(label, v)] ]~~> v.
Proof.
  eapply lwalk_app; eauto.
Qed.

Lemma lwalk_forget (v0 : V) (v : V) (tr : list (L * V))
  (WALK : v0 ~~~[ tr ]~~> v)
  : map snd tr \in walk (underlying G) v v0.
Proof.
  induction WALK as [ | v0 v1 label tr H_edge WALK IH]; simpl.
  - econs 1.
  - econs 2; [rewrite in_underlying_iff; eauto | exact IH].
Qed.

Lemma lwalk_of_walk (v0 : V) (v : V) (w : list V)
  (WALK : w \in walk (underlying G) v v0)
  : exists tr, v0 ~~~[ tr ]~~> v /\ map snd tr = w.
Proof.
  induction WALK as [ | v0 v1 w H_edge WALK IH].
  - exists []. eauto.
  - rewrite in_underlying_iff in H_edge. destruct H_edge as [label H_edge]. destruct IH as (tr & WALK' & EQ).
    exists ((label, v1) :: tr). split; [eauto | simpl; congruence].
Qed.

Theorem walk_iff_lwalk (v0 : V) (v : V) (w : list V)
  : w \in walk (underlying G) v v0 <-> (exists tr, v0 ~~~[ tr ]~~> v /\ map snd tr = w).
Proof.
  split.
  - eapply lwalk_of_walk.
  - intros (tr & WALK & EQ). subst w. eapply lwalk_forget; exact WALK.
Qed.

Lemma lwalk_vertices_closed (v0 : V) (v : V) (tr : list (L * V))
  (WALK : v0 ~~~[ tr ]~~> v)
  : forall x : V, L.In x (map snd tr) -> L.In x (enum_vertices G).
Proof.
  induction WALK as [ | v0 v1 label tr H_edge WALK IH]; simpl; intros x IN.
  - contradiction.
  - destruct IN as [EQ | IN]; [subst x; eapply hd_closed; exact H_edge | eauto].
Qed.

Lemma lwalk_source_closed (v0 : V) (v : V) (tr : list (L * V))
  (WALK : v0 ~~~[ tr ]~~> v)
  (NONEMPTY : tr ≠ [])
  : L.In v0 (enum_vertices G).
Proof.
  destruct WALK as [ | v0 v1 label tr H_edge WALK].
  - contradiction.
  - eapply tl_closed. exact H_edge.
Qed.

Lemma lwalk_target_closed (v0 : V) (v : V) (tr : list (L * V))
  (WALK : v0 ~~~[ tr ]~~> v)
  (IN : L.In v0 (enum_vertices G))
  : L.In v (enum_vertices G).
Proof.
  induction WALK as [ | v0 v1 label tr H_edge WALK IH].
  - exact IN.
  - eapply IH. eapply hd_closed. exact H_edge.
Qed.

Definition reachable (v : V) (v' : V) : Prop :=
  exists tr, v ~~~[ tr ]~~> v'.

#[global]
Instance reachable_PreOrder
  : PreOrder reachable.
Proof.
  split.
  - intros v. exists []. econs 1.
  - intros v v' v'' [tr WALK] [tr' WALK']. exists (tr ++ tr'). eapply lwalk_app; [exact WALK | exact WALK'].
Qed.

Lemma reachable_step (v : V) (label : L) (v' : V)
  (H_edge : v ⟿[ label ] v')
  : reachable v v'.
Proof.
  exists [(label, v')]. econs 2.
  - exact H_edge.
  - econs 1.
Qed.

Theorem reachable_iff_walk (v : V) (v' : V)
  : reachable v v' <-> (exists w, w \in walk (underlying G) v' v).
Proof.
  split.
  - intros [tr WALK]. exists (map snd tr). eapply lwalk_forget; exact WALK.
  - intros [w WALK]. apply lwalk_of_walk in WALK. destruct WALK as (tr & WALK & EQ). now exists tr.
Qed.

Lemma reachable_iff_rtc (v : V) (v' : V)
  : reachable v v' <-> rtc (fun v : V => fun v' : V => (v, v') \in underlying G) v v'.
Proof.
  split.
  - intros [tr WALK]. induction WALK as [ | source source' label tr EDGE REST IH].
    + econs 1.
    + eapply rtc_cons with (y := source'); [ | exact IH].
      rewrite in_underlying_iff. now exists label.
  - intros PATH. induction PATH as [ | middle target PATH IH EDGE]; [reflexivity | ].
    rewrite in_underlying_iff in EDGE. destruct EDGE as [label EDGE].
    etransitivity; [exact IH | ]. eapply reachable_step. exact EDGE.
Qed.

Corollary reachable_target_closed (v : V) (v' : V)
  (REACHABLE : reachable v v')
  (IN : L.In v (enum_vertices G))
  : L.In v' (enum_vertices G).
Proof.
  destruct REACHABLE as [tr WALK]. eapply lwalk_target_closed; eauto.
Qed.

Lemma reachable_inv (v : V) (v' : V)
  (REACHABLE : reachable v v')
  : v = v' \/ (L.In v (enum_vertices G) /\ L.In v' (enum_vertices G)).
Proof.
  destruct REACHABLE as [tr WALK]. destruct WALK as [ | v v1 label tr H_edge WALK]; [left; reflexivity | right].
  split; [eapply tl_closed; exact H_edge | eapply lwalk_target_closed; [exact WALK | eapply hd_closed; exact H_edge]].
Qed.

Definition run (v : V) (w : list L) (v' : V) : Prop :=
  exists tr, v ~~~[ tr ]~~> v' /\ map fst tr = w.

Lemma run_iff_relational (v : V) (w : list L) (v' : V)
  : run v w v' <-> LabeledTransition.run (edge G) v w v'.
Proof.
  split.
  - intros (tr & WALK & EQ). subst w. induction WALK; simpl.
    + econs 1.
    + econs 2; eassumption.
  - intros RUN. induction RUN as [v | v label v' w v'' EDGE REST IH].
    + exists []. split; [econs 1 | reflexivity].
    + destruct IH as (tr & WALK & EQ). exists ((label, v') :: tr). split.
      * econs 2; eassumption.
      * simpl. now rewrite EQ.
Qed.

#[local] Notation "v ⟿*[  w  ] v'" := (run v w v').

Lemma run_nil_iff (v : V) (v' : V)
  : v ⟿*[ [] ] v' <-> v = v'.
Proof.
  rewrite run_iff_relational. now rewrite LabeledTransition.run_nil_iff.
Qed.

Lemma run_cons_iff (v : V) (label : L) (w : list L) (v' : V)
  : v ⟿*[ label :: w ] v' <-> (exists v1, v ⟿[ label ] v1 /\ v1 ⟿*[ w ] v').
Proof.
  rewrite run_iff_relational, LabeledTransition.run_cons_iff.
  setoid_rewrite run_iff_relational. reflexivity.
Qed.

Theorem run_app_iff (v : V) (w1 : list L) (w2 : list L) (v' : V)
  : v ⟿*[ w1 ++ w2 ] v' <-> (exists v1, v ⟿*[ w1 ] v1 /\ v1 ⟿*[ w2 ] v').
Proof.
  rewrite run_iff_relational, LabeledTransition.run_app_iff.
  setoid_rewrite run_iff_relational. reflexivity.
Qed.

Corollary run_snoc_iff (v : V) (w : list L) (label : L) (v' : V)
  : v ⟿*[ w ++ [label] ] v' <-> (exists v1, v ⟿*[ w ] v1 /\ v1 ⟿[ label ] v').
Proof.
  rewrite run_app_iff. split; intros (v1 & RUN & STEP); exists v1; split; trivial.
  - rewrite run_cons_iff in STEP. destruct STEP as (v2 & H_edge & RUN'). rewrite run_nil_iff in RUN'. now subst v2.
  - rewrite run_cons_iff. exists v'. split; [exact STEP | now rewrite run_nil_iff].
Qed.

Theorem reachable_iff_run (v : V) (v' : V)
  : reachable v v' <-> (exists w, v ⟿*[ w ] v').
Proof.
  split.
  - intros [tr WALK]. exists (map fst tr). now exists tr.
  - intros (w & tr & WALK & EQ). now exists tr.
Qed.

End LABELED_WALK.

Lemma lwalk_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) (v : V) (v' : V) (tr : list (L * V))
  (EQ : G == G')
  : tr \in lwalk G v' v <-> tr \in lwalk G' v' v.
Proof.
  rewrite FiniteLabeledDigraph_eqProp_iff in EQ. destruct EQ as [VERTICES EDGES].
  split; intros WALK; induction WALK; econs; eauto; now eapply EDGES.
Qed.

Lemma reachable_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) (v : V) (v' : V)
  (EQ : G == G')
  : reachable G v v' <-> reachable G' v v'.
Proof.
  unfold reachable. split; intros [tr WALK]; exists tr.
  - now rewrite <- lwalk_compatWith_eqProp with (G := G) (G' := G').
  - now rewrite lwalk_compatWith_eqProp with (G := G) (G' := G').
Qed.

Lemma run_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) (v : V) (w : list L) (v' : V)
  (EQ : G == G')
  : run G v w v' <-> run G' v w v'.
Proof.
  unfold run. split; intros (tr & WALK & H_w); exists tr; (split; [ | exact H_w]).
  - now rewrite <- lwalk_compatWith_eqProp with (G := G) (G' := G').
  - now rewrite lwalk_compatWith_eqProp with (G := G) (G' := G').
Qed.

Lemma lwalk_reverse (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V) (tr : list (L * V))
  (WALK : tr \in lwalk G v' v)
  : exists tr', tr' \in lwalk (reverse G) v v' /\ length tr' = length tr.
Proof.
  induction WALK as [ | v0 v1 label tr H_edge WALK IH].
  - exists []. split; [econs 1 | reflexivity].
  - destruct IH as (tr' & WALK' & LEN). exists (tr' ++ [(label, v0)]). split.
    + eapply lwalk_snoc; [exact WALK' | now rewrite edge_reverse_iff].
    + rewrite length_app. simpl. lia.
Qed.

Theorem reachable_reverse_iff (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V)
  : reachable (reverse G) v v' <-> reachable G v' v.
Proof.
  split; intros [tr WALK]; apply lwalk_reverse in WALK; destruct WALK as (tr' & WALK' & _).
  - exists tr'. now rewrite lwalk_compatWith_eqProp with (G' := reverse (reverse G)) by now rewrite reverse_involutive.
  - now exists tr'.
Qed.

Lemma lwalk_restrict_labels_iff (p : L -> bool) (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V) (tr : list (L * V))
  : tr \in lwalk (restrict_labels p G) v' v <-> (tr \in lwalk G v' v /\ L.Forall (fun x : L * V => p (fst x) = true) tr).
Proof.
  split.
  - intros WALK. induction WALK as [ | v0 v1 label tr H_edge WALK IH].
    + split; econs.
    + rewrite edge_restrict_labels_iff in H_edge. destruct H_edge as [H_edge H_label], IH as [WALK' H_Forall].
      split; econs; eauto.
  - intros [WALK H_Forall]. induction WALK as [ | v0 v1 label tr H_edge WALK IH].
    + econs 1.
    + inv H_Forall. econs 2; [rewrite edge_restrict_labels_iff; eauto | eauto].
Qed.

Lemma lwalk_induced_iff (p : V -> bool) (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V) (tr : list (L * V))
  : tr \in lwalk (induced p G) v' v <-> (tr \in lwalk G v' v /\ (tr ≠ [] -> p v = true) /\ L.Forall (fun x : L * V => p (snd x) = true) tr).
Proof.
  split.
  - intros WALK. induction WALK as [ | v0 v1 label tr H_edge WALK IH].
    + split; [econs 1 | split; [congruence | econs]].
    + rewrite edge_induced_iff in H_edge. destruct H_edge as (H_edge & H_v0 & H_v1), IH as (WALK' & _ & H_Forall).
      split; [econs 2; eauto | split; [eauto | econs; eauto]].
  - intros (WALK & H_src & H_Forall). induction WALK as [ | v0 v1 label tr H_edge WALK IH].
    + econs 1.
    + inv H_Forall. econs 2.
      * rewrite edge_induced_iff. split; [exact H_edge | split; [eapply H_src; congruence | assumption]].
      * eapply IH; eauto.
Qed.

Lemma lwalk_induced_of_forward_closed (p : V -> bool) (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V) (tr : list (L * V))
  (CLOSED : forall v : V, forall label : L, forall v' : V, p v = true -> edge G v label v' -> p v' = true)
  (H_v : p v = true)
  : tr \in lwalk (induced p G) v' v <-> tr \in lwalk G v' v.
Proof.
  rewrite lwalk_induced_iff. split; [tauto | intros WALK]. split; [exact WALK | split; [eauto | ]].
  induction WALK as [ | v0 v1 label tr H_edge WALK IH]; [econs | ].
  assert (H_v1 : p v1 = true) by now eapply CLOSED; eauto.
  econs; [exact H_v1 | eapply IH; exact H_v1].
Qed.

Lemma lwalk_induced_of_backward_closed (p : V -> bool) (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V) (tr : list (L * V))
  (CLOSED : forall v : V, forall label : L, forall v' : V, p v' = true -> edge G v label v' -> p v = true)
  (H_v' : p v' = true)
  : tr \in lwalk (induced p G) v' v <-> tr \in lwalk G v' v.
Proof.
  rewrite lwalk_induced_iff. split; [tauto | intros WALK].
  enough (WTS : p v = true /\ L.Forall (fun x : L * V => p (snd x) = true) tr) by tauto.
  induction WALK as [ | v0 v1 label tr H_edge WALK IH]; [split; [exact H_v' | econs] | ].
  destruct IH as [H_v1 H_Forall]. split; [eapply CLOSED; eauto | econs; eauto].
Qed.

Theorem run_induced_of_forward_closed (p : V -> bool) (G : FiniteLabeledDigraph.t V L) (v : V) (w : list L) (v' : V)
  (CLOSED : forall v : V, forall label : L, forall v' : V, p v = true -> edge G v label v' -> p v' = true)
  (H_v : p v = true)
  : run (induced p G) v w v' <-> run G v w v'.
Proof.
  unfold run. split; intros (tr & WALK & H_w); exists tr; (split; [ | exact H_w]).
  - rewrite lwalk_induced_of_forward_closed in WALK; eauto.
  - rewrite lwalk_induced_of_forward_closed; eauto.
Qed.

Theorem run_induced_of_backward_closed (p : V -> bool) (G : FiniteLabeledDigraph.t V L) (v : V) (w : list L) (v' : V)
  (CLOSED : forall v : V, forall label : L, forall v' : V, p v' = true -> edge G v label v' -> p v = true)
  (H_v' : p v' = true)
  : run (induced p G) v w v' <-> run G v w v'.
Proof.
  unfold run. split; intros (tr & WALK & H_w); exists tr; (split; [ | exact H_w]).
  - rewrite lwalk_induced_of_backward_closed in WALK; eauto.
  - rewrite lwalk_induced_of_backward_closed; eauto.
Qed.

Section PATH_SHORTENING.

Context {V_hasEqDec : hasEqDec V}.

Variable G : FiniteLabeledDigraph.t V L.

#[local] Notation " src ~~~[ tr ]~~> tgt " := (tr \in lwalk G tgt src) : type_scope.

Theorem lwalk_shortening (v : V) (v' : V) (tr : list (L * V))
  (WALK : v ~~~[ tr ]~~> v')
  : exists tr', v ~~~[ tr' ]~~> v' /\ NoDup (v :: map snd tr').
Proof.
  apply lwalk_forget in WALK. apply walk_finds_path in WALK; [ | exact (@L.in_or_not_in V V_hasEqDec)].
  destruct WALK as [p PATH]. rewrite path_iff_no_dup_walk in PATH. destruct PATH as [WALK NO_DUP].
  apply lwalk_of_walk in WALK. destruct WALK as (tr' & WALK & EQ).
  exists tr'. split; [exact WALK | now rewrite EQ].
Qed.

Corollary lwalk_shortening_bound (v : V) (v' : V) (tr : list (L * V))
  (WALK : v ~~~[ tr ]~~> v')
  (IN : L.In v (enum_vertices G))
  : exists tr', v ~~~[ tr' ]~~> v' /\ NoDup (v :: map snd tr') /\ length tr' < length (enum_vertices G).
Proof.
  apply lwalk_shortening in WALK. destruct WALK as (tr' & WALK & NO_DUP).
  exists tr'. split; [exact WALK | split; [exact NO_DUP | ]].
  enough (LE : length (v :: map snd tr') <= length (enum_vertices G)) by now simpl in LE; rewrite length_map in LE; lia.
  eapply NoDup_incl_length; [exact NO_DUP | ].
  intros x [EQ | IN']; [now subst x | eapply lwalk_vertices_closed; eauto].
Qed.

Lemma lwalk_split_at (v : V) (v' : V) (v'' : V) (xs : list V) (ys : list V) (tr : list (L * V))
  (WALK : v ~~~[ tr ]~~> v'')
  (EQ : v :: map snd tr = xs ++ v' :: ys)
  : exists tr1, exists tr2, tr = tr1 ++ tr2 /\ v ~~~[ tr1 ]~~> v' /\ v' ~~~[ tr2 ]~~> v'' /\ length tr1 = length xs /\ map snd tr2 = ys.
Proof.
  revert v tr WALK EQ. induction xs as [ | x xs IH]; simpl; i.
  - inv EQ. exists [], tr. split; [reflexivity | split; [econs 1 | split; [exact WALK | split; reflexivity]]].
  - inv EQ. destruct WALK as [ | v v1 label tr H_edge WALK].
    + destruct xs; discriminate.
    + simpl in H1. obtain (tr1 & tr2 & EQ & WALK1 & WALK2 & LEN & EQ') with WALK H1 by IH.
      exists ((label, v1) :: tr1), tr2. split; [simpl; congruence | split; [econs 2; eauto | split; [exact WALK2 | split; [simpl; congruence | exact EQ']]]].
Qed.

Theorem lwalk_pumping (v : V) (v'' : V) (tr : list (L * V))
  (WALK : v ~~~[ tr ]~~> v'')
  (DUP : ~ NoDup (v :: map snd tr))
  : exists v', exists tr1, exists tr2, exists tr3, tr = tr1 ++ tr2 ++ tr3 /\ tr2 ≠ [] /\ v ~~~[ tr1 ]~~> v' /\ v' ~~~[ tr2 ]~~> v' /\ v' ~~~[ tr3 ]~~> v''.
Proof.
  apply L.not_no_dup_inv in DUP. destruct DUP as (v' & xs1 & xs2 & xs3 & EQ).
  pose proof (lwalk_split_at v v' v'' xs1 (xs2 ++ v' :: xs3) tr WALK EQ) as (tr1 & tr' & EQ1 & WALK1 & WALK' & LEN1 & EQ').
  assert (EQ2 : v' :: map snd tr' = (v' :: xs2) ++ v' :: xs3) by now simpl; congruence.
  pose proof (lwalk_split_at v' v' v'' (v' :: xs2) xs3 tr' WALK' EQ2) as (tr2 & tr3 & EQ3 & WALK2 & WALK3 & LEN2 & _).
  exists v', tr1, tr2, tr3. split; [congruence | split; [ | split; [exact WALK1 | split; [exact WALK2 | exact WALK3]]]].
  intros H_nil. subst tr2. discriminate.
Qed.

Lemma lwalk_pump (v : V) (v' : V) (v'' : V) (tr1 : list (L * V)) (tr2 : list (L * V)) (tr3 : list (L * V))
  (WALK1 : v ~~~[ tr1 ]~~> v')
  (WALK2 : v' ~~~[ tr2 ]~~> v')
  (WALK3 : v' ~~~[ tr3 ]~~> v'')
  : forall n : nat, v ~~~[ tr1 ++ L.concat (L.repeat tr2 n) ++ tr3 ]~~> v''.
Proof.
  intros n. eapply lwalk_app; [exact WALK1 | eapply lwalk_app; [ | exact WALK3]].
  induction n as [ | n IH]; simpl; [econs 1 | eapply lwalk_app; eauto].
Qed.

Lemma long_lwalk_has_dup (v : V) (v' : V) (tr : list (L * V))
  (WALK : v ~~~[ tr ]~~> v')
  (NONEMPTY : tr ≠ [])
  (LONG : length (enum_vertices G) <= length tr)
  : ~ NoDup (v :: map snd tr).
Proof.
  intros NO_DUP.
  enough (LE : length (v :: map snd tr) <= length (enum_vertices G)) by now simpl in LE; rewrite length_map in LE; lia.
  eapply NoDup_incl_length; [exact NO_DUP | ].
  intros x [EQ | IN]; [subst x; eapply lwalk_source_closed; eauto | eapply lwalk_vertices_closed; eauto].
Qed.

Corollary lwalk_pumping_bounded (v : V) (v' : V) (tr : list (L * V))
  (WALK : v ~~~[ tr ]~~> v')
  (NONEMPTY : tr ≠ [])
  (LONG : length (enum_vertices G) <= length tr)
  : exists tr1, exists tr2, exists tr3, tr = tr1 ++ tr2 ++ tr3 /\ tr2 ≠ [] /\ length (tr1 ++ tr2) <= length (enum_vertices G) /\ (forall n : nat, v ~~~[ tr1 ++ L.concat (L.repeat tr2 n) ++ tr3 ]~~> v').
Proof.
  set (bound := length (enum_vertices G)) in *.
  assert (IN : L.In v (enum_vertices G)) by now eapply lwalk_source_closed; eauto.
  assert (POS : 0 < bound).
  { enough (NE : bound ≠ 0) by lia. unfold bound. rewrite L.length_zero_iff_nil. intros H_nil. rewrite H_nil in IN. contradiction. }
  rewrite <- L.firstn_skipn with (n := bound) (l := tr) in WALK. rewrite lwalk_app_iff in WALK. destruct WALK as (v1 & WALK & WALK').
  assert (LEN : length (L.firstn bound tr) = bound) by now rewrite L.firstn_length_le; lia.
  assert (NONEMPTY' : L.firstn bound tr ≠ []) by now intros H_nil; rewrite H_nil in LEN; simpl in LEN; lia.
  assert (DUP : ~ NoDup (v :: map snd (L.firstn bound tr))) by now eapply long_lwalk_has_dup; eauto; fold bound; lia.
  pose proof (lwalk_pumping v v1 (L.firstn bound tr) WALK DUP) as (v2 & tr1 & tr2 & tr3 & EQ & NE & WALK1 & WALK2 & WALK3).
  exists tr1, tr2, (tr3 ++ L.skipn bound tr). split; [ | split; [exact NE | split]].
  - rewrite <- L.firstn_skipn with (n := bound) (l := tr) at 1. rewrite EQ. now rewrite <- !app_assoc.
  - rewrite <- LEN, EQ, !length_app. lia.
  - eapply lwalk_pump; [exact WALK1 | exact WALK2 | eapply lwalk_app; eauto].
Qed.

End PATH_SHORTENING.

Section COMPUTED_REACHABILITY.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V_isPoset : isPoset V} {HsOrd_V : HsOrd V}.

Section REACHABLES_FROM.

Variable G : FiniteLabeledDigraph.t V L.

Definition vertex_set : fset V :=
  FS.fromList (enum_vertices G).

Corollary in_vertex_set_iff (v : V)
  : v ∈ vertex_set <-> L.In v (enum_vertices G).
Proof.
  now setoid_rewrite FS.in_fromList_eq_iff.
Qed.

Lemma reachables_from_domain_closed (v : V)
  (IN : L.In v (enum_vertices G))
  : forall v' : V, L.In v' (adjacency G v) -> L.In v' (enum_vertices G).
Proof.
  intros v' EDGE. rewrite adjacency_correct, in_underlying_iff in EDGE.
  destruct EDGE as [label H_edge]. eapply hd_closed; exact H_edge.
Qed.

Lemma reachables_from_initial_in_domain (S : fset V)
  : forall x, x ∈ FS.filter (fun v : V => FS.mem v vertex_set) S -> L.In x (enum_vertices G).
Proof.
  intros x IN. rewrite FS.in_filter_eq_iff, FS.mem_eq_spec in IN. destruct IN as [_ IN].
  rewrite <- in_vertex_set_iff. exact IN.
Qed.

Definition reachables_from (S : fset V) : fset V :=
  FS.union S (Worklist.closure (adjacency G) { v : V | L.In v (enum_vertices G) }%function reachables_from_domain_closed (Worklist.domain_finite_of_list (enum_vertices G)) (FS.filter (fun v : V => FS.mem v vertex_set) S) (reachables_from_initial_in_domain S)).

Theorem reachables_from_correct (S : fset V) (v' : V)
  : v' ∈ reachables_from S <-> (exists v, v ∈ S /\ reachable G v v').
Proof.
  unfold reachables_from. rewrite FS.in_union_eq_iff. split.
  - intros [IN | IN].
    + exists v'. split; [exact IN | reflexivity].
    + eapply Worklist.closure_sound with (P := fun v' : V => exists v, v ∈ S /\ reachable G v v') in IN; [exact IN | | ].
      * intros x y (v & H_v & REACHABLE) EDGE. rewrite adjacency_correct, in_underlying_iff in EDGE. destruct EDGE as [label H_edge].
        exists v. split; [exact H_v | etransitivity; [exact REACHABLE | eapply reachable_step; exact H_edge]].
      * intros x H_x. rewrite FS.in_filter_eq_iff in H_x. exists x. split; [tauto | reflexivity].
  - intros (v & H_v & [tr WALK]). destruct WALK as [ | v v1 label tr H_edge WALK]; [left; exact H_v | right].
    obtain [INIT STEP] with reachables_from_domain_closed (Worklist.domain_finite_of_list (enum_vertices G)) (reachables_from_initial_in_domain S) by Worklist.closure_complete.
    set (reached := Worklist.closure _ _ _ _ _ _) in *. clearbody reached.
    assert (IN : v1 ∈ reached).
    { eapply STEP with (x := v).
      - eapply INIT. rewrite FS.in_filter_eq_iff, FS.mem_eq_spec. split; [exact H_v | ].
        rewrite in_vertex_set_iff. eapply tl_closed; exact H_edge.
      - rewrite adjacency_correct, in_underlying_iff. now exists label.
    }
    clear H_edge H_v. induction WALK as [ | v0 v1 label' tr H_edge WALK IH]; [exact IN | eapply IH].
    eapply STEP; [exact IN | rewrite adjacency_correct, in_underlying_iff; now exists label'].
Qed.

Corollary reachables_from_closed (S : fset V)
  (SUBSET : forall v, v ∈ S -> L.In v (enum_vertices G))
  : forall v', v' ∈ reachables_from S -> L.In v' (enum_vertices G).
Proof.
  intros v' IN. rewrite reachables_from_correct in IN. destruct IN as (v & H_v & REACHABLE).
  eapply reachable_target_closed; eauto.
Qed.

Definition descendants (v : V) : fset V :=
  reachables_from (FS.add v FS.empty).

Lemma in_descendants_iff (v : V) (v' : V)
  : v' ∈ descendants v <-> reachable G v v'.
Proof.
  unfold descendants. rewrite reachables_from_correct. split.
  - intros (x & H_x & REACHABLE). rewrite FS.in_add_eq_iff, FS.in_empty_eq_iff in H_x.
    destruct H_x as [EQ | []]. now subst x.
  - intros REACHABLE. exists v. split; [rewrite FS.in_add_eq_iff; now left | exact REACHABLE].
Qed.

#[global]
Instance reachable_dec (v : V) (v' : V)
  : B.Decision (reachable G v v').
Proof.
  destruct (FS.mem v' (descendants v)) as [ | ] eqn: H_OBS.
  - left. rewrite <- in_descendants_iff. now rewrite FS.mem_eq_spec in H_OBS.
  - right. rewrite <- in_descendants_iff. now rewrite FS.mem_eq_spec in H_OBS.
Defined.

End REACHABLES_FROM.

Section REACHABLES_BY.

Variable G : FiniteLabeledDigraph.t V L.

Variable next : V -> list V.

Hypothesis next_spec : forall v, forall v', L.In v' (next v) <-> (v, v') \in underlying G.

Lemma reachables_by_domain_closed (S : fset V)
  : forall v, L.In v (enum_vertices G ++ FSet.data S) -> forall v', L.In v' (next v) -> L.In v' (enum_vertices G ++ FSet.data S).
Proof.
  intros v _ v' NEXT. rewrite next_spec, in_underlying_iff in NEXT. destruct NEXT as [label H_edge].
  rewrite L.in_app_iff. left. eapply hd_closed. exact H_edge.
Qed.

Lemma reachables_by_initial (S : fset V)
  : forall v, v ∈ S -> L.In v (enum_vertices G ++ FSet.data S).
Proof.
  intros v IN. rewrite L.in_app_iff. now right.
Qed.

Definition reachables_by (S : fset V) : fset V :=
  FS.union S (Worklist.closure next { v : V | L.In v (enum_vertices G ++ FSet.data S) }%function (reachables_by_domain_closed S) (Worklist.domain_finite_of_list (enum_vertices G ++ FSet.data S)) S (reachables_by_initial S)).

Theorem reachables_by_correct (S : fset V) (v' : V)
  : v' ∈ reachables_by S <-> (exists v, v ∈ S /\ reachable G v v').
Proof.
  unfold reachables_by. rewrite FS.in_union_eq_iff. split.
  - intros [IN | IN].
    + exists v'. split; [exact IN | reflexivity].
    + eapply Worklist.closure_sound with (P := fun v' : V => exists v, v ∈ S /\ reachable G v v') in IN; [exact IN | | ].
      * intros x y (v & H_v & REACHABLE) NEXT. rewrite next_spec, in_underlying_iff in NEXT. destruct NEXT as [label H_edge].
        exists v. split; [exact H_v | ]. etransitivity; [exact REACHABLE | ]. eapply reachable_step. exact H_edge.
      * intros x H_x. exists x. split; [exact H_x | reflexivity].
  - intros (v & H_v & [tr WALK]). right.
    pose proof (Worklist.closure_complete next { v : V | L.In v (enum_vertices G ++ FSet.data S) }%function (reachables_by_domain_closed S) (Worklist.domain_finite_of_list (enum_vertices G ++ FSet.data S)) S (reachables_by_initial S)) as [INIT STEP].
    set (reached := Worklist.closure _ _ _ _ _ _) in *. clearbody reached.
    obtain IN with H_v by INIT. clear H_v.
    induction WALK as [ | v0 v1 label tr H_edge WALK IH]; [exact IN | ].
    eapply IH. eapply STEP; [exact IN | ]. rewrite next_spec, in_underlying_iff. now exists label.
Qed.

End REACHABLES_BY.

Theorem ordered_reachables_correct {V_hasEqDec : hasEqDec V} (G : FiniteLabeledDigraph.t V L) (next : V -> list V) (seeds : list V) (v' : V)
  (NEXT : forall v : V, forall v' : V, L.In v (enum_vertices G) -> (L.In v' (next v) <-> (v, v') \in underlying G))
  (SEEDS : forall v : V, L.In v seeds -> L.In v (enum_vertices G))
  : L.In v' (Worklist.ordered_finite_closure (enum_vertices G) next seeds) <-> exists v : V, L.In v seeds /\ reachable G v v'.
Proof.
  rewrite Worklist.ordered_finite_closure_eq. split.
  - eapply finite_closure_least with (P := fun v' : V => exists v : V, L.In v seeds /\ reachable G v v').
    + intros v IN SEED. exists v. split; [exact SEED | reflexivity].
    + intros v'' v''' IN (v & SEED & PATH) STEP IN'.
      rewrite NEXT in STEP by exact IN. rewrite in_underlying_iff in STEP. destruct STEP as [label STEP].
      exists v. split; [exact SEED | ]. etransitivity; [exact PATH | ]. eapply reachable_step. exact STEP.
  - intros (v & SEED & tr & WALK).
    assert (INIT : L.In v (finite_closure (enum_vertices G) next seeds)).
    { eapply finite_closure_contains; [now eapply SEEDS | exact SEED]. }
    clear SEED. revert INIT. induction WALK as [ | v v'' label tr STEP WALK IH]; intros INIT.
    + exact INIT.
    + eapply IH. eapply finite_closure_closed with (x := v).
      * exact INIT.
      * rewrite NEXT by now eapply tl_closed; exact STEP. rewrite in_underlying_iff. now exists label.
      * eapply hd_closed. exact STEP.
Qed.

Corollary ordered_reachables_from {V_hasEqDec : hasEqDec V} (G : FiniteLabeledDigraph.t V L) (next : V -> list V) (seeds : list V) (v : V)
  (NEXT : forall v : V, forall v' : V, L.In v (enum_vertices G) -> (L.In v' (next v) <-> (v, v') \in underlying G))
  (SEEDS : forall v : V, L.In v seeds -> L.In v (enum_vertices G))
  : L.In v (Worklist.ordered_finite_closure (enum_vertices G) next seeds) <-> v ∈ reachables_from G (FS.fromList seeds).
Proof.
  rewrite ordered_reachables_correct by assumption. rewrite reachables_from_correct.
  split; intros (v' & SEED & PATH); exists v'; split.
  - now rewrite FS.in_fromList_eq_iff.
  - exact PATH.
  - now rewrite FS.in_fromList_eq_iff in SEED.
  - exact PATH.
Qed.

Lemma reachables_from_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) (S : fset V) (v : V)
  (EQ : G == G')
  : v ∈ reachables_from G S <-> v ∈ reachables_from G' S.
Proof.
  rewrite !reachables_from_correct. split; intros (v0 & H_v0 & REACHABLE); exists v0; (split; [exact H_v0 | ]).
  - now rewrite <- reachable_compatWith_eqProp with (G := G) (G' := G').
  - now rewrite reachable_compatWith_eqProp with (G := G) (G' := G').
Qed.

Definition coreachables_from (G : FiniteLabeledDigraph.t V L) : fset V -> fset V :=
  reachables_from (reverse G).

Corollary coreachables_from_correct (G : FiniteLabeledDigraph.t V L) (S : fset V) (v : V)
  : v ∈ coreachables_from G S <-> (exists v', v' ∈ S /\ reachable G v v').
Proof.
  unfold coreachables_from. rewrite reachables_from_correct. split; intros (v' & H_v' & REACHABLE); exists v'; (split; [exact H_v' | ]).
  - now rewrite <- reachable_reverse_iff.
  - now rewrite reachable_reverse_iff.
Qed.

Section ACYCLICITY.

Variable G : FiniteLabeledDigraph.t V L.

Definition rank (v : V) : nat :=
  length (FSet.data (descendants G v)).

Definition isValidRank (rank : V -> nat) : Prop :=
  forall v : V, forall v' : V, (v, v') \in underlying G -> rank v' < rank v.

Definition hasNoBackEdge : Prop :=
  forall v : V, forall v' : V, (v, v') \in underlying G -> ~ reachable G v' v.

Lemma valid_rank_monotone (rank : V -> nat) (v : V) (v' : V)
  (VALID : isValidRank rank)
  (REACHABLE : reachable G v v')
  : rank v' <= rank v.
Proof.
  destruct REACHABLE as [tr WALK]. induction WALK as [ | v0 v1 label tr H_edge WALK IH]; [lia | ].
  enough (rank v1 < rank v0) by lia. eapply VALID. rewrite in_underlying_iff. now exists label.
Qed.

Lemma acyclic_implies_no_back_edge
  (ACYCLIC : isAcyclic V (underlying G))
  : hasNoBackEdge.
Proof.
  intros v v' EDGE REACHABLE. rewrite reachable_iff_walk in REACHABLE. destruct REACHABLE as [w WALK].
  assert (CYCLE : v' :: w \in walk (underlying G) v v) by now econs 2.
  apply ACYCLIC in CYCLE. discriminate.
Qed.

Lemma no_back_edge_implies_rank_valid
  (NO_BACK_EDGE : hasNoBackEdge)
  : isValidRank rank.
Proof.
  intros v v' EDGE. unfold rank. eapply L.no_dup_cons_incl_length_lt with (x := v).
  - rewrite in_descendants_iff. eapply NO_BACK_EDGE. exact EDGE.
  - eapply fset_NoDup.
  - rewrite in_descendants_iff. reflexivity.
  - rewrite in_underlying_iff in EDGE. destruct EDGE as [label H_edge].
    intros x IN. rewrite in_descendants_iff in *. etransitivity; [eapply reachable_step; exact H_edge | exact IN].
Qed.

Lemma valid_rank_implies_acyclic (rank : V -> nat)
  (VALID : isValidRank rank)
  : isAcyclic V (underlying G).
Proof.
  intros v w WALK. inv WALK; [reflexivity | exfalso].
  assert (REACHABLE : reachable G v1 v) by now rewrite reachable_iff_walk; eauto.
  obtain LE with VALID REACHABLE by valid_rank_monotone.
  obtain LT with H_edge by VALID. lia.
Qed.

Theorem acyclic_iff_no_back_edge
  : isAcyclic V (underlying G) <-> hasNoBackEdge.
Proof.
  split; [exact acyclic_implies_no_back_edge | intros NO_BACK_EDGE].
  eapply valid_rank_implies_acyclic. eapply no_back_edge_implies_rank_valid. exact NO_BACK_EDGE.
Qed.

Theorem acyclic_iff_rank_valid
  : isAcyclic V (underlying G) <-> isValidRank rank.
Proof.
  split; [intros ACYCLIC | eapply valid_rank_implies_acyclic].
  eapply no_back_edge_implies_rank_valid. eapply acyclic_implies_no_back_edge. exact ACYCLIC.
Qed.

Theorem acyclic_iff_exists_valid_rank
  : isAcyclic V (underlying G) <-> (exists rank : V -> nat, isValidRank rank).
Proof.
  split.
  - intros ACYCLIC. exists rank. now rewrite <- acyclic_iff_rank_valid.
  - intros [rank' VALID]. eapply valid_rank_implies_acyclic. exact VALID.
Qed.

Definition isAcyclicb : bool :=
  L.forallb (fun v : V => L.forallb (fun v' : V => negb (FS.mem v (descendants G v'))) (adjacency G v)) (enum_vertices G).

Theorem isAcyclicb_spec
  : isAcyclicb = true <-> isAcyclic V (underlying G).
Proof.
  rewrite acyclic_iff_no_back_edge. unfold isAcyclicb, hasNoBackEdge. rewrite L.forallb_forall. split.
  - intros NO_BACK_EDGE v v' EDGE.
    assert (IN : L.In v (enum_vertices G)).
    { rewrite in_underlying_iff in EDGE. destruct EDGE as [label H_edge]. eapply tl_closed; exact H_edge. }
    apply NO_BACK_EDGE in IN. rewrite L.forallb_forall in IN. rewrite <- adjacency_correct in EDGE.
    apply IN in EDGE. rewrite negb_true_iff, FS.mem_eq_spec, in_descendants_iff in EDGE. exact EDGE.
  - intros NO_BACK_EDGE v IN. rewrite L.forallb_forall. intros v' EDGE.
    rewrite negb_true_iff, FS.mem_eq_spec, in_descendants_iff. eapply NO_BACK_EDGE. now rewrite <- adjacency_correct.
Qed.

Theorem acyclic_implies_sn
  (ACYCLIC : isAcyclic V (underlying G))
  : SN.hasSN (fun v : V => fun v' : V => (v, v') \in underlying G).
Proof.
  eapply RelationDigraph.finite_acyclic_hasSN with (domain := enum_vertices G).
  - intros v v' EDGE. rewrite in_underlying_iff in EDGE. destruct EDGE as [label EDGE].
    eapply hd_closed. exact EDGE.
  - intros v v' EDGE PATH. rewrite <- reachable_iff_rtc in PATH.
    eapply acyclic_implies_no_back_edge; [exact ACYCLIC | exact EDGE | exact PATH].
Qed.

End ACYCLICITY.

End COMPUTED_REACHABILITY.

Section DETERMINISM.

Import DoNotations.
#[local] Open Scope monad_scope.

Definition isDeterministic (G : FiniteLabeledDigraph.t V L) : Prop :=
  forall v : V, forall label : L, forall v1 : V, forall v2 : V, edge G v label v1 -> edge G v label v2 -> v1 = v2.

Definition isTotalOn (G : FiniteLabeledDigraph.t V L) (alphabet : fin_ensemble L) : Prop :=
  forall v : V, L.In v (enum_vertices G) -> forall label : L, L.In label alphabet -> (exists v' : V, edge G v label v').

Lemma isDeterministic_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L)
  (EQ : G == G')
  : isDeterministic G <-> isDeterministic G'.
Proof.
  rewrite FiniteLabeledDigraph_eqProp_iff in EQ. destruct EQ as [VERTICES EDGES].
  unfold isDeterministic. split; intros DET v label v1 v2 H_edge1 H_edge2; eapply DET with (v := v) (label := label); now eapply EDGES.
Qed.

Lemma isTotalOn_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) (alphabet : fin_ensemble L)
  (EQ : G == G')
  : isTotalOn G alphabet <-> isTotalOn G' alphabet.
Proof.
  rewrite FiniteLabeledDigraph_eqProp_iff in EQ. destruct EQ as [VERTICES EDGES].
  unfold isTotalOn. split; intros TOTAL v IN label H_label.
  - rewrite <- VERTICES in IN. pose proof (TOTAL v IN label H_label) as [v' H_edge]. exists v'. now rewrite <- EDGES.
  - rewrite VERTICES in IN. pose proof (TOTAL v IN label H_label) as [v' H_edge]. exists v'. now rewrite EDGES.
Qed.

Theorem run_deterministic (G : FiniteLabeledDigraph.t V L) (v : V) (w : list L) (v1 : V) (v2 : V)
  (DET : isDeterministic G)
  (RUN1 : run G v w v1)
  (RUN2 : run G v w v2)
  : v1 = v2.
Proof.
  rewrite run_iff_relational in RUN1, RUN2.
  eapply LabeledTransition.run_deterministic; eassumption.
Qed.

Theorem lwalk_deterministic (G : FiniteLabeledDigraph.t V L) (v : V) (v1 : V) (v2 : V) (tr1 : list (L * V)) (tr2 : list (L * V))
  (DET : isDeterministic G)
  (WALK1 : tr1 \in lwalk G v1 v)
  (WALK2 : tr2 \in lwalk G v2 v)
  (EQ : map fst tr1 = map fst tr2)
  : tr1 = tr2.
Proof.
  revert v2 tr2 WALK2 EQ. induction WALK1 as [ | v0 v1' label tr1 H_edge1 WALK1 IH]; i.
  - destruct tr2; [reflexivity | discriminate].
  - destruct WALK2 as [ | v0 v2' label' tr2 H_edge2 WALK2]; [discriminate | ].
    simpl in EQ. inv EQ. obtain EQ with H_edge1 H_edge2 by DET. subst v2'.
    f_equal. eapply IH; eauto.
Qed.

Context {L_hasEqDec : hasEqDec L}.

Definition step (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) : option V :=
  match successors G v label with
  | [] => None
  | v' :: _ => Some v'
  end.

Lemma step_sound (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) (v' : V)
  (STEP : step G v label = Some v')
  : edge G v label v'.
Proof.
  unfold step in STEP. destruct (successors G v label) as [ | v1 vs] eqn: H_OBS; inv STEP.
  rewrite <- successors_correct, H_OBS. now left.
Qed.

Lemma step_None_iff (G : FiniteLabeledDigraph.t V L) (v : V) (label : L)
  : step G v label = None <-> (forall v' : V, ~ edge G v label v').
Proof.
  unfold step. destruct (successors G v label) as [ | v1 vs] eqn: H_OBS; split; try congruence.
  - intros _ v' H_edge. rewrite <- successors_correct, H_OBS in H_edge. contradiction.
  - intros NO_EDGE. contradiction (NO_EDGE v1). rewrite <- successors_correct, H_OBS. now left.
Qed.

Theorem step_spec (G : FiniteLabeledDigraph.t V L) (v : V) (label : L) (v' : V)
  (DET : isDeterministic G)
  : step G v label = Some v' <-> edge G v label v'.
Proof.
  split; [eapply step_sound | intros H_edge].
  destruct (step G v label) as [v1 | ] eqn: H_OBS.
  - apply step_sound in H_OBS. f_equal. eapply DET; eauto.
  - rewrite step_None_iff in H_OBS. contradiction (H_OBS v').
Qed.

Fixpoint steps (G : FiniteLabeledDigraph.t V L) (v : V) (w : list L) {struct w} : option V :=
  match w with
  | [] => Some v
  | label :: w' => do
    'v' <- step G v label;
    steps G v' w'
  end.

Lemma steps_sound (G : FiniteLabeledDigraph.t V L) (v : V) (w : list L) (v' : V)
  (STEPS : steps G v w = Some v')
  : run G v w v'.
Proof.
  revert v STEPS. induction w as [ | label w IH]; simpl; i.
  - rewrite run_nil_iff. congruence.
  - destruct (step G v label) as [v1 | ] eqn: H_OBS; [ | discriminate].
    rewrite run_cons_iff. exists v1. split; [eapply step_sound; exact H_OBS | eapply IH; exact STEPS].
Qed.

Theorem steps_spec (G : FiniteLabeledDigraph.t V L) (v : V) (w : list L) (v' : V)
  (DET : isDeterministic G)
  : steps G v w = Some v' <-> run G v w v'.
Proof.
  split; [eapply steps_sound | ].
  revert v. induction w as [ | label w IH]; simpl; i.
  - rewrite run_nil_iff in H. congruence.
  - rewrite run_cons_iff in H. destruct H as (v1 & H_edge & RUN).
    rewrite <- step_spec in H_edge by exact DET. rewrite H_edge. eapply IH; exact RUN.
Qed.

Lemma steps_app (G : FiniteLabeledDigraph.t V L) (v : V) (w1 : list L) (w2 : list L)
  : steps G v (w1 ++ w2) = match steps G v w1 with None => None | Some v1 => steps G v1 w2 end.
Proof.
  revert v. induction w1 as [ | label w1 IH]; simpl; i; [reflexivity | ].
  destruct (step G v label) as [v1 | ]; [eapply IH | reflexivity].
Qed.

Theorem steps_total (G : FiniteLabeledDigraph.t V L) (alphabet : fin_ensemble L) (v : V) (w : list L)
  (TOTAL : isTotalOn G alphabet)
  (IN : L.In v (enum_vertices G))
  (LETTERS : forall label : L, L.In label w -> L.In label alphabet)
  : exists v' : V, steps G v w = Some v' /\ L.In v' (enum_vertices G).
Proof.
  revert v IN. induction w as [ | label w IH]; simpl; i.
  - exists v. split; [reflexivity | exact IN].
  - destruct (step G v label) as [v1 | ] eqn: H_OBS.
    + eapply IH; [intros label' H_in; eapply LETTERS; now right | ].
      apply step_sound in H_OBS. eapply hd_closed; exact H_OBS.
    + rewrite step_None_iff in H_OBS. obtain [v' H_edge] with IN (LETTERS label (or_introl eq_refl)) by TOTAL.
      contradiction (H_OBS v').
Qed.

End DETERMINISM.

Section DATAFLOW.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {X : Type} {V_isPoset : isPoset V} {X_isPoset : isPoset X} {HsOrd_V : HsOrd V} {HsOrd_X : HsOrd X}.

Lemma vertex_set_closed (G : FiniteLabeledDigraph.t V L) (v : V)
  (IN : v ∈ vertex_set G)
  : forall v' : V, (v, v') \in underlying G -> v' ∈ vertex_set G.
Proof.
  intros v' EDGE. rewrite in_underlying_iff in EDGE. destruct EDGE as [label H_edge].
  rewrite in_vertex_set_iff. eapply hd_closed; exact H_edge.
Qed.

Definition dataflow (G : FiniteLabeledDigraph.t V L) (seed : fpmap V (fset X)) : V -> fset X :=
  least_solution seed (vertex_set G) (adjacency G).

Theorem dataflow_correct (G : FiniteLabeledDigraph.t V L) (seed : fpmap V (fset X)) (v : V) (x : X)
  (IN : L.In v (enum_vertices G))
  : x ∈ dataflow G seed v <-> (exists v' : V, reachable G v v' /\ x ∈ FPM.lookup_set seed v').
Proof.
  unfold dataflow. rewrite least_solution_correct with (A := underlying G).
  - split.
    + intros [w H_trace]. rewrite propagate_trace_iff in H_trace. destruct H_trace as (v' & WALK & H_x).
      exists v'. split; [rewrite reachable_iff_walk; now exists w | exact H_x].
    + intros (v' & REACHABLE & H_x). rewrite reachable_iff_walk in REACHABLE. destruct REACHABLE as [w WALK].
      exists w. rewrite propagate_trace_iff. exists v'. split; [exact WALK | exact H_x].
  - exact (adjacency_correct G).
  - exact (vertex_set_closed G).
  - now rewrite in_vertex_set_iff.
Qed.

Corollary dataflow_is_least_solution (G : FiniteLabeledDigraph.t V L) (seed : fpmap V (fset X))
  : recursive_equation (underlying G) seed (vertex_set G) (fun v : V => { x : X | x ∈ dataflow G seed v }%function) /\ ⟪ LEAST : forall F : V -> ensemble X, recursive_equation (underlying G) seed (vertex_set G) F -> forall v : V, v ∈ vertex_set G -> { x : X | x ∈ dataflow G seed v }%function \subseteq F v ⟫.
Proof.
  exact (least_solution_of_recursive_equation (underlying G) seed (vertex_set G) (adjacency G) (adjacency_correct G) (vertex_set_closed G)).
Qed.

Lemma dataflow_compatWith_eqProp (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L) (seed : fpmap V (fset X)) (v : V) (x : X)
  (EQ : G == G')
  (IN : L.In v (enum_vertices G))
  : x ∈ dataflow G seed v <-> x ∈ dataflow G' seed v.
Proof.
  assert (IN' : L.In v (enum_vertices G')) by now eapply EQ.
  rewrite !dataflow_correct by assumption. split; intros (v' & REACHABLE & H_x); exists v'; (split; [ | exact H_x]).
  - now rewrite <- reachable_compatWith_eqProp with (G := G) (G' := G').
  - now rewrite reachable_compatWith_eqProp with (G := G) (G' := G').
Qed.

End DATAFLOW.

Section WEAK_RUN.

Context {A : Type}.

Variable observe : L -> option A.

Definition spell : list L -> list A :=
  L.mapMaybe observe.

Corollary spell_nil
  : spell [] = [].
Proof.
  reflexivity.
Defined.

Corollary spell_cons (label : L) (w : list L)
  : spell (label :: w) =
    match observe label with
    | None => spell w
    | Some a => a :: spell w
    end.
Proof.
  reflexivity.
Defined.

Corollary spell_app (w1 : list L) (w2 : list L)
  : spell (w1 ++ w2) = spell w1 ++ spell w2.
Proof.
  eapply L.mapMaybe_app.
Qed.

Definition isSilent (label : L) : bool :=
  match observe label with
  | None => true
  | Some _ => false
  end.

Lemma spell_silent (w : list L)
  (SILENT : L.Forall (fun label : L => isSilent label = true) w)
  : spell w = [].
Proof.
  eapply L.mapMaybe_eq_nil. eapply L.Forall_impl; [ | exact SILENT].
  intros label H_label. unfold isSilent in H_label. destruct (observe label); [discriminate | reflexivity].
Qed.

Definition silent (G : FiniteLabeledDigraph.t V L) : FiniteLabeledDigraph.t V L :=
  restrict_labels isSilent G.

Variable G : FiniteLabeledDigraph.t V L.

Lemma silent_reachable_inv (v : V) (v' : V)
  (SILENT : reachable (silent G) v v')
  : exists tr, tr \in lwalk G v' v /\ spell (map fst tr) = [].
Proof.
  destruct SILENT as [tr WALK]. unfold silent in WALK. rewrite lwalk_restrict_labels_iff in WALK. destruct WALK as [WALK H_Forall].
  exists tr. split; [exact WALK | eapply spell_silent]. rewrite L.Forall_map. exact H_Forall.
Qed.

Corollary silent_reachable_implies_reachable (v : V) (v' : V)
  (SILENT : reachable (silent G) v v')
  : reachable G v v'.
Proof.
  apply silent_reachable_inv in SILENT. destruct SILENT as (tr & WALK & _). now exists tr.
Qed.

Definition weak_step (v : V) (a : A) (v' : V) : Prop :=
  exists r : V, exists label : L, exists r' : V, reachable (silent G) v r /\ edge G r label r' /\ observe label = Some a /\ reachable (silent G) r' v'.

Fixpoint weak_run (v : V) (w : list A) (v' : V) {struct w} : Prop :=
  match w with
  | [] => reachable (silent G) v v'
  | a :: w' => exists v1 : V, weak_step v a v1 /\ weak_run v1 w' v'
  end.

Lemma weak_run_silent_l (v : V) (v1 : V) (v' : V) (w : list A)
  (SILENT : reachable (silent G) v v1)
  (RUN : weak_run v1 w v')
  : weak_run v w v'.
Proof.
  destruct w as [ | a w]; simpl in RUN |- *.
  - etransitivity; eauto.
  - destruct RUN as (v2 & STEP & RUN). exists v2. split; [ | exact RUN].
    destruct STEP as (r & label & r' & SILENT1 & H_edge & H_OBS & SILENT2).
    exists r, label, r'. split; [etransitivity; eauto | eauto].
Qed.

Lemma weak_run_silent_r (v : V) (v1 : V) (v' : V) (w : list A)
  (RUN : weak_run v w v1)
  (SILENT : reachable (silent G) v1 v')
  : weak_run v w v'.
Proof.
  revert v RUN. induction w as [ | a w IH]; simpl; intros v RUN.
  - etransitivity; eauto.
  - destruct RUN as (v2 & STEP & RUN). exists v2. split; [exact STEP | eapply IH; exact RUN].
Qed.

Theorem weak_run_iff (v : V) (w : list A) (v' : V)
  : weak_run v w v' <-> (exists tr, tr \in lwalk G v' v /\ spell (map fst tr) = w).
Proof.
  split.
  - revert v. induction w as [ | a w IH]; simpl; intros v RUN.
    + eapply silent_reachable_inv; exact RUN.
    + destruct RUN as (v1 & STEP & RUN). apply IH in RUN.
      destruct STEP as (r & label & r' & SILENT1 & H_edge & H_OBS & SILENT2), RUN as (tr & WALK & EQ).
      apply silent_reachable_inv in SILENT1, SILENT2. destruct SILENT1 as (tr1 & WALK1 & EQ1), SILENT2 as (tr2 & WALK2 & EQ2).
      exists (tr1 ++ (label, r') :: tr2 ++ tr). split.
      * eapply lwalk_app; [exact WALK1 | econs 2; [exact H_edge | eapply lwalk_app; eauto]].
      * rewrite map_app, spell_app, EQ1. cbn [map fst app]. rewrite spell_cons, H_OBS, map_app, spell_app, EQ2. cbn [app]. congruence.
  - intros (tr & WALK & EQ). subst w. induction WALK as [ | v0 v1 label tr H_edge WALK IH]; cbn [map fst].
    + rewrite spell_nil. simpl. reflexivity.
    + rewrite spell_cons. destruct (observe label) as [a | ] eqn: H_OBS.
      * simpl. exists v1. split; [ | exact IH]. exists v0, label, v1. split; [reflexivity | split; [exact H_edge | split; [exact H_OBS | reflexivity]]].
      * eapply weak_run_silent_l; [ | exact IH]. eapply reachable_step with (label := label).
        unfold silent. rewrite edge_restrict_labels_iff. split; [exact H_edge | unfold isSilent; now rewrite H_OBS].
Qed.

Lemma weak_run_iff_relational (v : V) (w : list A) (v' : V)
  : weak_run v w v' <-> LabeledTransition.weak_run (LabeledTransition.observed_edge (edge G) observe) v w v'.
Proof.
  rewrite weak_run_iff, LabeledTransition.weak_run_iff_run. split.
  - intros (tr & WALK & WORD). exists (map fst tr). split; [ | exact WORD].
    rewrite <- run_iff_relational. exists tr. split; [exact WALK | reflexivity].
  - intros (labels & RUN & WORD). rewrite <- run_iff_relational in RUN.
    destruct RUN as (tr & WALK & LABELS). exists tr. split; [exact WALK | ].
    unfold spell. now rewrite LABELS.
Qed.

Section COMPUTED_WEAK_STEP.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V_isPoset : isPoset V} {HsOrd_V : HsOrd V} {A_hasEqDec : hasEqDec A}.

Definition eclosure : fset V -> fset V :=
  reachables_from (silent G).

Corollary eclosure_correct (S : fset V) (v' : V)
  : v' ∈ eclosure S <-> (exists v, v ∈ S /\ reachable (silent G) v v').
Proof.
  now rewrite <- reachables_from_correct.
Qed.

Corollary eclosure_extensive (S : fset V) (v : V)
  (IN : v ∈ S)
  : v ∈ eclosure S.
Proof.
  rewrite eclosure_correct. exists v. split; [exact IN | reflexivity].
Qed.

Lemma eclosure_closed (S : fset V) (v : V) (v' : V)
  (IN : v ∈ eclosure S)
  (SILENT : reachable (silent G) v v')
  : v' ∈ eclosure S.
Proof.
  rewrite eclosure_correct in *. destruct IN as (v0 & H_v0 & SILENT0).
  exists v0. split; [exact H_v0 | etransitivity; eauto].
Qed.

Definition observes (a : A) (label : L) : bool :=
  Prelude.eqb (observe label) (Some a).

Definition move (a : A) (S : fset V) : fset V :=
  FS.fromList (L.flat_map (adjacency (restrict_labels (observes a) G)) (FSet.data S)).

Lemma move_correct (a : A) (S : fset V) (v' : V)
  : v' ∈ move a S <-> (exists v, v ∈ S /\ (exists label, edge G v label v' /\ observe label = Some a)).
Proof.
  unfold move. rewrite FS.in_fromList_eq_iff, L.in_flat_map. split.
  - intros (v & H_v & EDGE). rewrite adjacency_correct, in_underlying_iff in EDGE. destruct EDGE as [label H_edge].
    rewrite edge_restrict_labels_iff in H_edge. destruct H_edge as [H_edge H_OBS].
    unfold observes in H_OBS. rewrite eqb_eq in H_OBS. eauto.
  - intros (v & H_v & label & H_edge & H_OBS). exists v. split; [exact H_v | ].
    rewrite adjacency_correct, in_underlying_iff. exists label. rewrite edge_restrict_labels_iff.
    split; [exact H_edge | unfold observes; now rewrite eqb_eq].
Qed.

Corollary move_closed (a : A) (S : fset V) (v' : V)
  (IN : v' ∈ move a S)
  : L.In v' (enum_vertices G).
Proof.
  rewrite move_correct in IN. destruct IN as (v & H_v & label & H_edge & H_OBS). eapply hd_closed; exact H_edge.
Qed.

Theorem eclosure_move_correct (a : A) (S : fset V) (v' : V)
  : v' ∈ eclosure (move a (eclosure S)) <-> (exists v, v ∈ S /\ weak_step v a v').
Proof.
  rewrite eclosure_correct. split.
  - intros (r' & IN & SILENT2). rewrite move_correct in IN. destruct IN as (r & IN & label & H_edge & H_OBS).
    rewrite eclosure_correct in IN. destruct IN as (v & H_v & SILENT1).
    exists v. split; [exact H_v | exists r, label, r'; eauto].
  - intros (v & H_v & r & label & r' & SILENT1 & H_edge & H_OBS & SILENT2).
    exists r'. split; [ | exact SILENT2]. rewrite move_correct. exists r. split; [ | eauto].
    rewrite eclosure_correct. eauto.
Qed.

Corollary observes_true_iff (a : A) (label : L)
  : observes a label = true <-> observe label = Some a.
Proof.
  unfold observes. now rewrite eqb_eq.
Qed.

Section OUT_EDGES.

Variable out : OutEdges G.

Corollary in_out_edges_iff (v : V) (label : L) (v' : V)
  : L.In (label, v') (out.(out_edges) v) <-> edge G v label v'.
Proof.
  exact (out.(out_edges_spec) v label v').
Qed.

Definition silent_next (v : V) : list V :=
  L.mapMaybe (fun edge => if isSilent (fst edge) then Some (snd edge) else None) (out.(out_edges) v).

Lemma silent_next_spec (v : V) (v' : V)
  : L.In v' (silent_next v) <-> (v, v') \in underlying (silent G).
Proof.
  unfold silent_next. rewrite L.in_mapMaybe_iff, in_underlying_iff. split.
  - intros ([label w] & IN & OBS). cbn [fst snd] in OBS.
    destruct (isSilent label) eqn: SILENT; [ | discriminate]. inv OBS.
    exists label. unfold silent. rewrite edge_restrict_labels_iff, <- in_out_edges_iff. split; [exact IN | exact SILENT].
  - intros [label H_edge]. unfold silent in H_edge. rewrite edge_restrict_labels_iff, <- in_out_edges_iff in H_edge. destruct H_edge as [IN SILENT].
    exists (label, v'). split; [exact IN | ]. cbn [fst snd]. now rewrite SILENT.
Qed.

Definition eclosure_by : fset V -> fset V :=
  reachables_by (silent G) silent_next silent_next_spec.

Corollary eclosure_by_correct (S : fset V) (v' : V)
  : v' ∈ eclosure_by S <-> (exists v, v ∈ S /\ reachable (silent G) v v').
Proof.
  now setoid_rewrite reachables_by_correct.
Qed.

Corollary eclosure_by_extensive (S : fset V) (v : V)
  (IN : v ∈ S)
  : v ∈ eclosure_by S.
Proof.
  rewrite eclosure_by_correct. exists v. split; [exact IN | reflexivity].
Qed.

Lemma eclosure_by_closed (S : fset V) (v : V) (v' : V)
  (IN : v ∈ eclosure_by S)
  (SILENT : reachable (silent G) v v')
  : v' ∈ eclosure_by S.
Proof.
  rewrite eclosure_by_correct in *. destruct IN as (v0 & H_v0 & SILENT0).
  exists v0. split; [exact H_v0 | ]. etransitivity; [exact SILENT0 | exact SILENT].
Qed.

Definition move_by (a : A) (S : fset V) : fset V :=
  FS.fromList (L.flat_map (fun v => L.mapMaybe (fun edge => if observes a (fst edge) then Some (snd edge) else None) (out.(out_edges) v)) (FSet.data S)).

Lemma move_by_correct (a : A) (S : fset V) (v' : V)
  : v' ∈ move_by a S <-> (exists v, v ∈ S /\ (exists label, edge G v label v' /\ observe label = Some a)).
Proof.
  unfold move_by. rewrite FS.in_fromList_eq_iff, L.in_flat_map. split.
  - intros (v & H_v & IN). rewrite L.in_mapMaybe_iff in IN. destruct IN as ([label w] & IN & OBS). cbn [fst snd] in OBS.
    destruct (observes a label) eqn: OBSERVES; [ | discriminate]. inv OBS.
    rewrite observes_true_iff in OBSERVES. rewrite in_out_edges_iff in IN. eauto.
  - intros (v & H_v & label & H_edge & H_OBS). exists v. split; [exact H_v | ].
    assert (OBSERVES : observes a label = true) by now rewrite observes_true_iff.
    rewrite L.in_mapMaybe_iff. exists (label, v'). rewrite in_out_edges_iff. split; [exact H_edge | ].
    cbn [fst snd]. now rewrite OBSERVES.
Qed.

Corollary move_by_closed (a : A) (S : fset V) (v' : V)
  (IN : v' ∈ move_by a S)
  : L.In v' (enum_vertices G).
Proof.
  rewrite move_by_correct in IN. destruct IN as (v & H_v & label & H_edge & H_OBS). eapply hd_closed. exact H_edge.
Qed.

Definition move_list (a : A) : list V -> list V :=
  L.flat_map (fun v => L.mapMaybe (fun edge => if observes a (fst edge) then Some (snd edge) else None) (out.(out_edges) v)).

Lemma move_list_correct (a : A) (xs : list V) (v' : V)
  : L.In v' (move_list a xs) <-> (exists v, L.In v xs /\ (exists label, edge G v label v' /\ observe label = Some a)).
Proof.
  unfold move_list. rewrite L.in_flat_map. split.
  - intros (v & H_v & IN). rewrite L.in_mapMaybe_iff in IN. destruct IN as ([label w] & IN & OBS). cbn [fst snd] in OBS.
    destruct (observes a label) eqn: OBSERVES; [ | discriminate]. inv OBS.
    rewrite observes_true_iff in OBSERVES. rewrite in_out_edges_iff in IN. eauto.
  - intros (v & H_v & label & H_edge & H_OBS). exists v. split; [exact H_v | ].
    assert (OBSERVES : observes a label = true) by now rewrite observes_true_iff.
    rewrite L.in_mapMaybe_iff. exists (label, v'). rewrite in_out_edges_iff. split; [exact H_edge | ].
    cbn [fst snd]. now rewrite OBSERVES.
Qed.

Corollary move_list_closed (a : A) (xs : list V) (v' : V)
  (IN : L.In v' (move_list a xs))
  : L.In v' (enum_vertices G).
Proof.
  rewrite move_list_correct in IN. destruct IN as (v & H_v & label & H_edge & H_OBS). eapply hd_closed. exact H_edge.
Qed.

Definition eclosure_of (v : V) : list V :=
  FSet.data (eclosure_by (FS.add v FS.empty)).

Lemma eclosure_of_spec (v : V) (w : V)
  : L.In w (eclosure_of v) <-> reachable (silent G) v w.
Proof.
  unfold eclosure_of. rewrite eclosure_by_correct. split.
  - intros (u & IN & SILENT). rewrite FS.in_add_eq_iff, FS.in_empty_eq_iff in IN. destruct IN as [<- | []]. exact SILENT.
  - intros SILENT. exists v. split; [ | exact SILENT]. rewrite FS.in_add_eq_iff. now left.
Qed.

End OUT_EDGES.

End COMPUTED_WEAK_STEP.

End WEAK_RUN.

#[projections(primitive)]
Record ClosureTable {A : Type} (observe : L -> option A) (G : FiniteLabeledDigraph.t V L) : Type :=
  mkClosureTable
  { closure_of : V -> list V
  ; closure_of_spec (v : V) (w : V)
    : L.In w (closure_of v) <-> reachable (silent observe G) v w
  } as cl.

#[global] Arguments closure_of {A} {observe} {G}.
#[global] Arguments closure_of_spec {A} {observe} {G}.

Section CLOSURE_TABLE.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {A : Type} {V_isPoset : isPoset V} {HsOrd_V : HsOrd V}.

Variable observe : L -> option A.

Variable G : FiniteLabeledDigraph.t V L.

Variable cl : ClosureTable observe G.

Definition eclosure_tab (S : fset V) : fset V :=
  FS.fromList (L.flat_map cl.(closure_of) (FSet.data S)).

Lemma eclosure_tab_correct (S : fset V) (v' : V)
  : v' ∈ eclosure_tab S <-> (exists v, v ∈ S /\ reachable (silent observe G) v v').
Proof.
  unfold eclosure_tab. rewrite FS.in_fromList_eq_iff, L.in_flat_map. split.
  - intros (v & IN & CLOSURE). rewrite closure_of_spec in CLOSURE. now exists v.
  - intros (v & IN & SILENT). exists v. split; [exact IN | ]. now rewrite closure_of_spec.
Qed.

Corollary eclosure_tab_extensive (S : fset V) (v : V)
  (IN : v ∈ S)
  : v ∈ eclosure_tab S.
Proof.
  rewrite eclosure_tab_correct. exists v. split; [exact IN | reflexivity].
Qed.

Lemma eclosure_tab_closed (S : fset V) (v : V) (v' : V)
  (IN : v ∈ eclosure_tab S)
  (SILENT : reachable (silent observe G) v v')
  : v' ∈ eclosure_tab S.
Proof.
  rewrite eclosure_tab_correct in *. destruct IN as (v0 & H_v0 & SILENT0).
  exists v0. split; [exact H_v0 | ]. etransitivity; [exact SILENT0 | exact SILENT].
Qed.

End CLOSURE_TABLE.

Section GENERATION.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V_isPoset : isPoset V} {HsOrd_V : HsOrd V}.

Variable next : V -> fin_ensemble (L * V).

Variable domain : ensemble V.

Hypothesis domain_closed : forall v : V, v \in domain -> forall label : L, forall v' : V, L.In (label, v') (next v) -> v' \in domain.

Hypothesis domain_finite : exists bound : nat, forall xs : fset V, (forall x, x ∈ xs -> x \in domain) -> length (FSet.data xs) <= bound.

Variable seeds : fset V.

Hypothesis seeds_in_domain : forall v : V, v ∈ seeds -> v \in domain.

Lemma discover_domain_closed (v : V)
  (IN : v \in domain)
  : forall v' : V, L.In v' (map snd (next v)) -> v' \in domain.
Proof.
  intros v' H_in. rewrite L.in_map_iff in H_in. destruct H_in as ([label v''] & EQ & H_in).
  simpl in EQ. subst v''. eapply domain_closed; eauto.
Qed.

Definition discovered : fset V :=
  Worklist.closure (fun v : V => map snd (next v)) domain discover_domain_closed domain_finite seeds seeds_in_domain.

Lemma discovered_sound (P : V -> Prop)
  (INITIAL : forall v : V, v ∈ seeds -> P v)
  (CLOSED : forall v : V, forall label : L, forall v' : V, P v -> L.In (label, v') (next v) -> P v')
  : forall v : V, v ∈ discovered -> P v.
Proof.
  intros v IN. unfold discovered in IN.
  eapply Worklist.closure_sound with (P := P) in IN; [exact IN | | exact INITIAL].
  intros x y H_x H_in. rewrite L.in_map_iff in H_in. destruct H_in as ([label v'] & EQ & H_in).
  simpl in EQ. subst v'. eapply CLOSED; eauto.
Qed.

Lemma discovered_complete
  : (forall v : V, v ∈ seeds -> v ∈ discovered) /\ (forall v : V, forall label : L, forall v' : V, v ∈ discovered -> L.In (label, v') (next v) -> v' ∈ discovered).
Proof.
  unfold discovered.
  obtain [INIT STEP] with discover_domain_closed domain_finite seeds_in_domain by Worklist.closure_complete.
  split; [exact INIT | intros v label v' IN H_in].
  eapply STEP; [exact IN | rewrite L.in_map_iff; now exists (label, v')].
Qed.

Corollary discovered_in_domain (v : V)
  (IN : v ∈ discovered)
  : v \in domain.
Proof.
  unfold discovered in IN. eapply Worklist.closure_in_domain. exact IN.
Qed.

Definition discovery : fset V * list (V * fin_ensemble V) :=
  Worklist.closure_log (fun v : V => map snd (next v)) domain discover_domain_closed domain_finite seeds seeds_in_domain.

Corollary discovery_fst
  : fst discovery = discovered.
Proof.
  eapply Worklist.closure_log_fst.
Qed.

Corollary discovery_log_sound
  : forall v : V, forall ys : list V, L.In (v, ys) (snd discovery) -> ys = map snd (next v).
Proof.
  eapply Worklist.closure_log_sound.
Qed.

Corollary discovery_log_complete (v : V)
  (IN : v ∈ discovered)
  : L.In (v, map snd (next v)) (snd discovery).
Proof.
  unfold discovered in IN. revert v IN. eapply Worklist.closure_log_complete.
Qed.

Lemma generate_vertex_closed (v_tl : V) (label : L) (v_hd : V)
  (LABEL : L.In label (if FS.mem v_tl discovered then map fst (L.filter (fun p : L * V => Prelude.eqb (snd p) v_hd) (next v_tl)) else []))
  : L.In v_tl (FSet.data discovered) /\ L.In v_hd (FSet.data discovered).
Proof.
  destruct (FS.mem v_tl discovered) eqn: H_OBS; [ | contradiction].
  rewrite FS.mem_eq_spec in H_OBS. split; [exact H_OBS | ].
  rewrite L.in_map_iff in LABEL. destruct LABEL as ([label' v_hd'] & EQ & H_in). simpl in EQ. subst label'.
  rewrite L.filter_In in H_in. destruct H_in as [H_in EQ]. simpl in EQ. rewrite eqb_eq in EQ. subst v_hd'.
  exact (proj2 discovered_complete v_tl label v_hd H_OBS H_in).
Qed.

Definition generate : FiniteLabeledDigraph.t V L :=
  {|
    FiniteLabeledDigraph.enum_vertices := FSet.data discovered;
    FiniteLabeledDigraph.labeled_edges := fun v_tl : V => fun v_hd : V => if FS.mem v_tl discovered then map fst (L.filter (fun p : L * V => Prelude.eqb (snd p) v_hd) (next v_tl)) else [];
    FiniteLabeledDigraph.vertex_closed := generate_vertex_closed;
  |}.

Corollary in_enum_vertices_generate_iff (v : V)
  : L.In v (enum_vertices generate) <-> v ∈ discovered.
Proof.
  reflexivity.
Qed.

Lemma edge_generate_iff (v : V) (label : L) (v' : V)
  : edge generate v label v' <-> (v ∈ discovered /\ L.In (label, v') (next v)).
Proof.
  unfold edge, generate, labeled_edges; cbn. destruct (FS.mem v discovered) eqn: H_OBS; rewrite FS.mem_eq_spec in H_OBS.
  - rewrite L.in_map_iff. split.
    + intros ([label' v''] & EQ & H_in). simpl in EQ. subst label'.
      rewrite L.filter_In in H_in. destruct H_in as [H_in EQ]. simpl in EQ. rewrite eqb_eq in EQ. subst v''. tauto.
    + intros [_ H_in]. exists (label, v'). split; [reflexivity | ].
      rewrite L.filter_In. split; [exact H_in | simpl; now rewrite eqb_eq].
  - simpl. tauto.
Qed.

Theorem generate_reachable_from_seeds (v : V)
  : v ∈ discovered <-> (exists s : V, s ∈ seeds /\ reachable generate s v).
Proof.
  split.
  - intros IN. enough (WTS : v ∈ discovered /\ (exists s : V, s ∈ seeds /\ reachable generate s v)) by exact (proj2 WTS).
    revert v IN. eapply discovered_sound.
    + intros s H_s. split; [exact (proj1 discovered_complete s H_s) | exists s; split; [exact H_s | reflexivity]].
    + intros v label v' [IN (s & H_s & REACHABLE)] H_in. split; [exact (proj2 discovered_complete v label v' IN H_in) | ].
      exists s. split; [exact H_s | etransitivity; [exact REACHABLE | ]].
      eapply reachable_step with (label := label). rewrite edge_generate_iff. tauto.
  - intros (s & H_s & REACHABLE). rewrite <- in_enum_vertices_generate_iff.
    eapply reachable_target_closed; [exact REACHABLE | ]. rewrite in_enum_vertices_generate_iff. exact (proj1 discovered_complete s H_s).
Qed.

Theorem generate_isDeterministic
  (FUNCTIONAL : forall v : V, forall label : L, forall v1 : V, forall v2 : V, L.In (label, v1) (next v) -> L.In (label, v2) (next v) -> v1 = v2)
  : isDeterministic generate.
Proof.
  intros v label v1 v2 H_edge1 H_edge2. rewrite edge_generate_iff in H_edge1, H_edge2.
  eapply FUNCTIONAL with (v := v) (label := label); tauto.
Qed.

End GENERATION.

End FiniteLabeledDigraphTheory.

#[global] Arguments OutEdges {V} {L} G.
#[global] Arguments mkOutEdges {V} {L} {G}.

#[global] Hint Constructors lwalk : simplication_hints.

#[global] Hint Rewrite @in_underlying_iff @adjacency_correct @successors_correct : simplication_hints.

#[global] Hint Rewrite @in_enum_vertices_reverse_iff @edge_reverse_iff @in_enum_vertices_restrict_labels_iff @edge_restrict_labels_iff @in_enum_vertices_induced_iff @edge_induced_iff : simplication_hints.

#[global] Hint Rewrite @run_nil_iff @run_cons_iff @run_app_iff @reachable_reverse_iff @lwalk_restrict_labels_iff @lwalk_induced_iff : simplication_hints.

#[global] Hint Rewrite @in_vertex_set_iff @in_descendants_iff @reachables_from_correct @coreachables_from_correct @step_None_iff : simplication_hints.

#[global] Hint Rewrite @spell_nil @spell_cons @spell_app @eclosure_move_correct @eclosure_correct @move_correct : simplication_hints.

#[global] Hint Rewrite @in_enum_vertices_generate_iff @edge_generate_iff : simplication_hints.

Section DETERMINIZATION.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Context {V : Type} {L : Type} {A : Type} {V_isPoset : isPoset V} {HsOrd_V : HsOrd V} {A_hasEqDec : hasEqDec A}.

Variable observe : L -> option A.

Variable G : FiniteLabeledDigraph.t V L.

Variable out : OutEdges G.

Variable cl : ClosureTable observe G.

Variable alphabet : fin_ensemble A.

Variable S0 : fset V.

Definition subset_carrier : fset V :=
  FS.union (vertex_set G) S0.

Corollary in_subset_carrier_iff (q : V)
  : q ∈ subset_carrier <-> (L.In q (enum_vertices G) \/ q ∈ S0).
Proof.
  unfold subset_carrier. rewrite FS.in_union_eq_iff, in_vertex_set_iff. reflexivity.
Qed.

Definition isSubsetState (xs : list V) : Prop :=
  exists S : fset V, FSet.data S = xs /\ (forall q : V, q ∈ S -> q ∈ subset_carrier).

Definition subset_step (a : A) (xs : list V) : list V :=
  FSet.data (eclosure_tab observe G cl (FS.fromList (move_list observe G out a xs))).

Definition subset_next (xs : list V) : fin_ensemble (A * list V) :=
  map (fun a : A => (a, subset_step a xs)) alphabet.

Definition subset_start : list V :=
  FSet.data (eclosure_tab observe G cl S0).

Lemma in_subset_next_iff (xs : list V) (a : A) (ys : list V)
  : L.In (a, ys) (subset_next xs) <-> (L.In a alphabet /\ ys = subset_step a xs).
Proof.
  unfold subset_next. rewrite L.in_map_iff. split.
  - intros (a' & EQ & H_a). rewrite pair_equal_spec in EQ. destruct EQ as [EQ1 EQ2]. subst a'. split; [exact H_a | now symmetry].
  - intros [H_a EQ]. subst ys. exists a. split; [reflexivity | exact H_a].
Qed.

Lemma subset_step_closed (a : A) (xs : list V) (q : V)
  (IN : L.In q (subset_step a xs))
  : L.In q (enum_vertices G).
Proof.
  unfold subset_step in IN. rewrite eclosure_tab_correct in IN. destruct IN as (p & H_p & SILENT).
  rewrite FS.in_fromList_eq_iff in H_p. apply move_list_closed in H_p. exact (reachable_target_closed (silent observe G) p q SILENT H_p).
Qed.

Lemma subset_domain_closed (xs : list V)
  (H_xs : isSubsetState xs)
  : forall a : A, forall ys : list V, L.In (a, ys) (subset_next xs) -> isSubsetState ys.
Proof.
  intros a ys H_in. rewrite in_subset_next_iff in H_in. destruct H_in as [H_a EQ]. subst ys.
  exists (eclosure_tab observe G cl (FS.fromList (move_list observe G out a xs))). split; [reflexivity | intros q H_q].
  rewrite in_subset_carrier_iff. left. eapply subset_step_closed with (a := a) (xs := xs). exact H_q.
Qed.

Corollary subset_domain_bound (xss : fset (list V))
  (H_xss : forall xs : list V, xs ∈ xss -> isSubsetState xs)
  : length (FSet.data xss) <= pow2 (length (FSet.data subset_carrier)).
Proof.
  eapply fset_length_le_pow2. exact H_xss.
Qed.

Corollary subset_domain_finite
  : exists bound : nat, forall xss : fset (list V), (forall xs : list V, xs ∈ xss -> isSubsetState xs) -> length (FSet.data xss) <= bound.
Proof.
  exists (pow2 (length (FSet.data subset_carrier))). exact subset_domain_bound.
Qed.

Lemma subset_start_in_carrier (q : V)
  (IN : L.In q subset_start)
  : q ∈ subset_carrier.
Proof.
  unfold subset_start in IN. rewrite eclosure_tab_correct in IN. destruct IN as (p & H_p & SILENT).
  rewrite in_subset_carrier_iff. apply reachable_inv in SILENT.
  destruct SILENT as [EQ | [_ IN]]; [subst q; now right | now left].
Qed.

Definition subset_seeds : fset (list V) :=
  FS.add subset_start FS.empty.

Lemma in_subset_seeds_iff (xs : list V)
  : xs ∈ subset_seeds <-> xs = subset_start.
Proof.
  unfold subset_seeds. rewrite FS.in_add_eq_iff, FS.in_empty_eq_iff. split.
  - intros [EQ | []]. now symmetry.
  - intros EQ. subst xs. now left.
Qed.

Lemma subset_seeds_in_domain
  : forall xs : list V, xs ∈ subset_seeds -> isSubsetState xs.
Proof.
  intros xs IN. rewrite in_subset_seeds_iff in IN. subst xs.
  exists (eclosure_tab observe G cl S0). split; [reflexivity | exact subset_start_in_carrier].
Qed.

Definition determinize : FiniteLabeledDigraph.t (list V) A :=
  generate subset_next isSubsetState subset_domain_closed subset_domain_finite subset_seeds subset_seeds_in_domain.

Definition determinize_discovery : fset (list V) * list (list V * fin_ensemble (list V)) :=
  discovery subset_next isSubsetState subset_domain_closed subset_domain_finite subset_seeds subset_seeds_in_domain.

Corollary determinize_discovery_fst
  : FSet.data (fst determinize_discovery) = enum_vertices determinize.
Proof.
  unfold determinize_discovery. now rewrite discovery_fst.
Qed.

Lemma determinize_discovery_log (xs : list V) (ys : list (list V))
  (IN : L.In (xs, ys) (snd determinize_discovery))
  : ys = map (fun a : A => subset_step a xs) alphabet.
Proof.
  obtain EQ with IN by discovery_log_sound. rewrite EQ. unfold subset_next. now rewrite L.map_map.
Qed.

Lemma determinize_discovery_complete (xs : list V)
  (IN : L.In xs (enum_vertices determinize))
  : L.In (xs, map (fun a : A => subset_step a xs) alphabet) (snd determinize_discovery).
Proof.
  unfold determinize in IN. rewrite in_enum_vertices_generate_iff in IN.
  obtain LOGGED with IN by discovery_log_complete. unfold subset_next in LOGGED. rewrite L.map_map in LOGGED. exact LOGGED.
Qed.

Lemma in_enum_vertices_determinize_start
  : L.In subset_start (enum_vertices determinize).
Proof.
  unfold determinize. rewrite in_enum_vertices_generate_iff.
  obtain [SEEDS _] with subset_domain_closed subset_domain_finite subset_seeds_in_domain by discovered_complete.
  eapply SEEDS. now rewrite in_subset_seeds_iff.
Qed.

Corollary edge_determinize_iff (xs : list V) (a : A) (ys : list V)
  : edge determinize xs a ys <-> (L.In xs (enum_vertices determinize) /\ L.In a alphabet /\ ys = subset_step a xs).
Proof.
  unfold determinize. rewrite edge_generate_iff, in_enum_vertices_generate_iff, in_subset_next_iff. reflexivity.
Qed.

Theorem determinize_isDeterministic
  : isDeterministic determinize.
Proof.
  intros xs a ys1 ys2 H_edge1 H_edge2. rewrite edge_determinize_iff in H_edge1, H_edge2.
  destruct H_edge1 as (_ & _ & EQ1), H_edge2 as (_ & _ & EQ2). congruence.
Qed.

Theorem determinize_isTotalOn
  : isTotalOn determinize alphabet.
Proof.
  intros xs IN a H_a. exists (subset_step a xs).
  rewrite edge_determinize_iff. split; [exact IN | split; [exact H_a | reflexivity]].
Qed.

Definition isSilentClosed (xs : list V) : Prop :=
  forall p : V, forall q : V, L.In p xs -> reachable (silent observe G) p q -> L.In q xs.

Lemma determinize_vertices_silent_closed (xs : list V)
  (IN : L.In xs (enum_vertices determinize))
  : isSilentClosed xs.
Proof.
  unfold determinize in IN. rewrite in_enum_vertices_generate_iff in IN. revert xs IN. eapply discovered_sound.
  - intros xs IN. rewrite in_subset_seeds_iff in IN. subst xs.
    intros p q H_p SILENT. unfold subset_start in *. eapply eclosure_tab_closed; eauto.
  - intros xs a ys _ H_in. rewrite in_subset_next_iff in H_in. destruct H_in as [H_a EQ]. subst ys.
    intros p q H_p SILENT. unfold subset_step in *. eapply eclosure_tab_closed; eauto.
Qed.

Lemma subset_step_correct (a : A) (xs : list V) (q : V)
  (CLOSED : isSilentClosed xs)
  : L.In q (subset_step a xs) <-> (exists p : V, L.In p xs /\ weak_step observe G p a q).
Proof.
  unfold subset_step. rewrite eclosure_tab_correct. split.
  - intros (r' & IN & SILENT). rewrite FS.in_fromList_eq_iff, move_list_correct in IN. destruct IN as (r & H_r & label & H_edge & H_OBS).
    exists r. split; [exact H_r | ].
    exists r, label, r'. split; [reflexivity | eauto].
  - intros (p & H_p & r & label & r' & SILENT1 & H_edge & H_OBS & SILENT2).
    exists r'. split; [ | exact SILENT2]. rewrite FS.in_fromList_eq_iff, move_list_correct. exists r. split; [ | eauto].
    eapply CLOSED; eauto.
Qed.

Lemma determinize_run_correct (w : list A) (xs : list V) (ys : list V)
  (IN : L.In xs (enum_vertices determinize))
  (RUN : run determinize xs w ys)
  : forall q : V, L.In q ys <-> (exists p : V, L.In p xs /\ weak_run observe G p w q).
Proof.
  revert xs IN RUN. induction w as [ | a w IH]; intros xs IN RUN q.
  - rewrite run_nil_iff in RUN. subst ys. obtain CLOSED with IN by determinize_vertices_silent_closed. split.
    + intros H_q. exists q. split; [exact H_q | simpl; reflexivity].
    + intros (p & H_p & RUN). simpl in RUN. eapply CLOSED; eauto.
  - rewrite run_cons_iff in RUN. destruct RUN as (zs & H_edge & RUN).
    assert (IN' : L.In zs (enum_vertices determinize)) by now eapply hd_closed; exact H_edge.
    rewrite edge_determinize_iff in H_edge. destruct H_edge as (_ & H_a & EQ).
    rewrite IH with (xs := zs) by assumption. obtain CLOSED with IN by determinize_vertices_silent_closed. subst zs. split.
    + intros (p' & H_p' & RUN'). rewrite subset_step_correct in H_p' by exact CLOSED. destruct H_p' as (p & H_p & STEP).
      exists p. split; [exact H_p | exists p'; split; [exact STEP | exact RUN']].
    + intros (p & H_p & RUN'). simpl in RUN'. destruct RUN' as (p' & STEP & RUN').
      exists p'. split; [rewrite subset_step_correct by exact CLOSED; eauto | exact RUN'].
Qed.

Theorem determinize_correct (w : list A) (ys : list V)
  (RUN : run determinize subset_start w ys)
  : forall q : V, L.In q ys <-> (exists p : V, p ∈ S0 /\ weak_run observe G p w q).
Proof.
  intros q. rewrite determinize_run_correct with (xs := subset_start) (w := w) by first [exact in_enum_vertices_determinize_start | exact RUN].
  unfold subset_start. split.
  - intros (p' & H_p' & RUN'). rewrite eclosure_tab_correct in H_p'. destruct H_p' as (p & H_p & SILENT).
    exists p. split; [exact H_p | eapply weak_run_silent_l; eauto].
  - intros (p & H_p & RUN'). exists p. split; [eapply eclosure_tab_extensive; exact H_p | exact RUN'].
Qed.

Corollary determinize_steps_correct (w : list A) (ys : list V)
  (STEPS : steps determinize subset_start w = Some ys)
  : forall q : V, L.In q ys <-> (exists p : V, p ∈ S0 /\ weak_run observe G p w q).
Proof.
  eapply determinize_correct. eapply steps_sound. exact STEPS.
Qed.

Theorem determinize_size_bound
  : length (enum_vertices determinize) <= pow2 (length (FSet.data subset_carrier)).
Proof.
  eapply subset_domain_bound with (xss := discovered subset_next isSubsetState subset_domain_closed subset_domain_finite subset_seeds subset_seeds_in_domain).
  intros xs IN. eapply discovered_in_domain with (domain := isSubsetState); exact IN.
Qed.

End DETERMINIZATION.

#[global] Hint Rewrite @in_subset_carrier_iff @in_subset_next_iff @in_subset_seeds_iff @edge_determinize_iff : simplication_hints.

Section SIMULATION.

Context {V : Type} {V' : Type} {L : Type}.

Definition isSimulation (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (R : V -> V' -> Prop) : Prop :=
  forall v1 : V, forall v1' : V', forall label : L, forall v2 : V, R v1 v1' -> edge G v1 label v2 -> (exists v2' : V', edge G' v1' label v2' /\ R v2 v2').

Theorem simulation_lwalk (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (R : V -> V' -> Prop) (v1 : V) (v1' : V') (v2 : V) (tr : list (L * V))
  (SIM : isSimulation G G' R)
  (REL : R v1 v1')
  (WALK : tr \in lwalk G v2 v1)
  : exists v2' : V', exists tr' : list (L * V'), tr' \in lwalk G' v2' v1' /\ map fst tr' = map fst tr /\ R v2 v2'.
Proof.
  assert (RUN : LabeledTransition.run (edge G) v1 (map fst tr) v2).
  { rewrite <- run_iff_relational. exists tr. now split. }
  obtain (v2' & RUN' & REL') with SIM REL RUN by LabeledTransition.simulation_run.
  rewrite <- run_iff_relational in RUN'. destruct RUN' as (tr' & WALK' & EQ).
  exists v2', tr'. now splits.
Qed.

Theorem simulation_run (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (R : V -> V' -> Prop) (v1 : V) (v1' : V') (w : list L) (v2 : V)
  (SIM : isSimulation G G' R)
  (REL : R v1 v1')
  (RUN : run G v1 w v2)
  : exists v2' : V', run G' v1' w v2' /\ R v2 v2'.
Proof.
  rewrite run_iff_relational in RUN.
  obtain (v2' & RUN' & REL') with SIM REL RUN by LabeledTransition.simulation_run.
  exists v2'. split; [now rewrite run_iff_relational | exact REL'].
Qed.

End SIMULATION.

Section HOMOMORPHISM.

Context {V : Type} {V' : Type} {L : Type}.

Definition isHomomorphism (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (f : V -> V') : Prop :=
  (forall v : V, L.In v (enum_vertices G) -> L.In (f v) (enum_vertices G')) /\ (forall v : V, forall label : L, forall v' : V, edge G v label v' -> edge G' (f v) label (f v')).

Lemma homomorphism_isSimulation (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (f : V -> V')
  (HOM : isHomomorphism G G' f)
  : isSimulation G G' (fun v : V => fun v' : V' => f v = v').
Proof.
  destruct HOM as [VERTICES EDGES]. intros v1 v1' label v2 EQ H_edge. subst v1'.
  exists (f v2). split; [eapply EDGES; exact H_edge | reflexivity].
Qed.

Theorem homomorphism_lwalk (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (f : V -> V') (v : V) (v' : V) (tr : list (L * V))
  (HOM : isHomomorphism G G' f)
  (WALK : tr \in lwalk G v' v)
  : map (fun x : L * V => (fst x, f (snd x))) tr \in lwalk G' (f v') (f v).
Proof.
  destruct HOM as [VERTICES EDGES]. induction WALK as [ | v0 v1 label tr H_edge WALK IH]; simpl.
  - econs 1.
  - econs 2; [eapply EDGES; exact H_edge | exact IH].
Qed.

Theorem homomorphism_run (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (f : V -> V') (v : V) (w : list L) (v' : V)
  (HOM : isHomomorphism G G' f)
  (RUN : run G v w v')
  : run G' (f v) w (f v').
Proof.
  rewrite run_iff_relational in RUN. rewrite run_iff_relational. destruct HOM as [_ EDGES].
  eapply LabeledTransition.homomorphism_run; eassumption.
Qed.

Corollary homomorphism_reachable (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (f : V -> V') (v : V) (v' : V)
  (HOM : isHomomorphism G G' f)
  (REACHABLE : reachable G v v')
  : reachable G' (f v) (f v').
Proof.
  destruct REACHABLE as [tr WALK]. eexists. eapply homomorphism_lwalk; eauto.
Qed.

End HOMOMORPHISM.

Lemma id_isHomomorphism {V : Type} {L : Type} (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L)
  (EQ : G == G')
  : isHomomorphism G G' (fun v : V => v).
Proof.
  rewrite FiniteLabeledDigraph_eqProp_iff in EQ. destruct EQ as [VERTICES EDGES].
  split; i; [now eapply VERTICES | now eapply EDGES].
Qed.

Lemma compose_isHomomorphism {V : Type} {V' : Type} {V'' : Type} {L : Type} (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (G'' : FiniteLabeledDigraph.t V'' L) (f : V -> V') (f' : V' -> V'')
  (HOM : isHomomorphism G G' f)
  (HOM' : isHomomorphism G' G'' f')
  : isHomomorphism G G'' (fun v : V => f' (f v)).
Proof.
  destruct HOM as [VERTICES EDGES], HOM' as [VERTICES' EDGES']. split.
  - intros v IN. eapply VERTICES'. eapply VERTICES. exact IN.
  - intros v label v' H_edge. eapply EDGES'. eapply EDGES. exact H_edge.
Qed.

Section BISIMULATION.

Context {V : Type} {V' : Type} {L : Type}.

Definition isBisimulation (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (R : V -> V' -> Prop) : Prop :=
  isSimulation G G' R /\ isSimulation G' G (fun v' : V' => fun v : V => R v v').

Theorem bisimulation_run (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (R : V -> V' -> Prop) (v1 : V) (v1' : V') (w : list L)
  (BISIM : isBisimulation G G' R)
  (REL : R v1 v1')
  : (forall v2 : V, run G v1 w v2 -> (exists v2' : V', run G' v1' w v2' /\ R v2 v2')) /\ (forall v2' : V', run G' v1' w v2' -> (exists v2 : V, run G v1 w v2 /\ R v2 v2')).
Proof.
  destruct BISIM as [SIM SIM']. split.
  - intros v2 RUN. eapply simulation_run; eauto.
  - intros v2' RUN. eapply simulation_run with (R := fun v' : V' => fun v : V => R v v'); eauto.
Qed.

Section IMAGE.

Context {V'_hasEqDec : hasEqDec V'}.

Variable f : V -> V'.

Definition image_labels (G : FiniteLabeledDigraph.t V L) (v_tl' : V') (v_hd' : V') : fin_ensemble L :=
  L.flat_map (fun v_tl : V => if Prelude.eqb (f v_tl) v_tl' then L.flat_map (fun v_hd : V => if Prelude.eqb (f v_hd) v_hd' then labeled_edges G v_tl v_hd else []) (enum_vertices G) else []) (enum_vertices G).

Lemma in_image_labels_iff (G : FiniteLabeledDigraph.t V L) (v_tl' : V') (label : L) (v_hd' : V')
  : L.In label (image_labels G v_tl' v_hd') <-> (exists v_tl : V, exists v_hd : V, f v_tl = v_tl' /\ f v_hd = v_hd' /\ edge G v_tl label v_hd).
Proof.
  unfold image_labels. rewrite L.in_flat_map. split.
  - intros (v_tl & H_tl & H_in). destruct (Prelude.eqb (f v_tl) v_tl') eqn: H_OBS1; [ | contradiction].
    rewrite eqb_eq in H_OBS1. rewrite L.in_flat_map in H_in. destruct H_in as (v_hd & H_hd & H_in).
    destruct (Prelude.eqb (f v_hd) v_hd') eqn: H_OBS2; [ | contradiction].
    rewrite eqb_eq in H_OBS2. exists v_tl, v_hd. split; [exact H_OBS1 | split; [exact H_OBS2 | exact H_in]].
  - intros (v_tl & v_hd & EQ1 & EQ2 & H_edge). exists v_tl. split; [eapply tl_closed; exact H_edge | ].
    rewrite <- eqb_eq in EQ1. rewrite EQ1. rewrite L.in_flat_map. exists v_hd. split; [eapply hd_closed; exact H_edge | ].
    rewrite <- eqb_eq in EQ2. rewrite EQ2. exact H_edge.
Qed.

Lemma image_vertex_closed (G : FiniteLabeledDigraph.t V L) (v_tl' : V') (label : L) (v_hd' : V')
  (LABEL : L.In label (image_labels G v_tl' v_hd'))
  : L.In v_tl' (map f (enum_vertices G)) /\ L.In v_hd' (map f (enum_vertices G)).
Proof.
  rewrite in_image_labels_iff in LABEL. destruct LABEL as (v_tl & v_hd & EQ1 & EQ2 & H_edge).
  rewrite !L.in_map_iff. split; [exists v_tl | exists v_hd]; split; eauto using tl_closed, hd_closed.
Qed.

Definition image (G : FiniteLabeledDigraph.t V L) : FiniteLabeledDigraph.t V' L :=
  {|
    FiniteLabeledDigraph.enum_vertices := map f (enum_vertices G);
    FiniteLabeledDigraph.labeled_edges := image_labels G;
    FiniteLabeledDigraph.vertex_closed := image_vertex_closed G;
  |}.

Corollary in_enum_vertices_image_iff (G : FiniteLabeledDigraph.t V L) (v' : V')
  : L.In v' (enum_vertices (image G)) <-> (exists v : V, f v = v' /\ L.In v (enum_vertices G)).
Proof.
  now rewrite <- L.in_map_iff.
Qed.

Corollary edge_image_iff (G : FiniteLabeledDigraph.t V L) (v1' : V') (label : L) (v2' : V')
  : edge (image G) v1' label v2' <-> (exists v1 : V, exists v2 : V, f v1 = v1' /\ f v2 = v2' /\ edge G v1 label v2).
Proof.
  now rewrite <- in_image_labels_iff.
Qed.

#[global]
Instance image_eqPropCompatible1
  : eqPropCompatible1 image.
Proof.
  intros G G' EQ. rewrite FiniteLabeledDigraph_eqProp_iff in EQ. destruct EQ as [VERTICES EDGES]. rewrite FiniteLabeledDigraph_eqProp_iff. split; i.
  - rewrite !in_enum_vertices_image_iff. split; intros (v0 & EQ & IN); exists v0; (split; [exact EQ | now eapply VERTICES]).
  - rewrite !edge_image_iff. split; intros (v0 & v0' & EQ & EQ' & H_edge); exists v0, v0'; (split; [exact EQ | split; [exact EQ' | now eapply EDGES]]).
Qed.

Theorem image_isHomomorphism (G : FiniteLabeledDigraph.t V L)
  : isHomomorphism G (image G) f.
Proof.
  split.
  - intros v IN. rewrite in_enum_vertices_image_iff. now exists v.
  - intros v label v' H_edge. rewrite edge_image_iff. exists v, v'. split; [reflexivity | split; [reflexivity | exact H_edge]].
Qed.

Theorem image_simulation (G : FiniteLabeledDigraph.t V L)
  : isSimulation G (image G) (fun v : V => fun v' : V' => f v = v').
Proof.
  intros v1 v1' label v2 EQ H_edge. subst v1'. exists (f v2). split; [ | reflexivity].
  rewrite edge_image_iff. exists v1, v2. split; [reflexivity | split; [reflexivity | exact H_edge]].
Qed.

Definition isStable (G : FiniteLabeledDigraph.t V L) : Prop :=
  forall v1 : V, forall v2 : V, forall label : L, forall v1' : V, L.In v2 (enum_vertices G) -> f v1 = f v2 -> edge G v1 label v1' -> (exists v2' : V, edge G v2 label v2' /\ f v1' = f v2').

Theorem image_bisimulation (G : FiniteLabeledDigraph.t V L)
  (STABLE : isStable G)
  : isBisimulation G (image G) (fun v : V => fun v' : V' => L.In v (enum_vertices G) /\ f v = v').
Proof.
  split.
  - intros v1 v1' label v2 [IN EQ] H_edge. subst v1'. exists (f v2). split.
    + rewrite edge_image_iff. exists v1, v2. split; [reflexivity | split; [reflexivity | exact H_edge]].
    + split; [eapply hd_closed; exact H_edge | reflexivity].
  - intros v1' v1 label v2' [IN EQ] H_edge. subst v1'. rewrite edge_image_iff in H_edge.
    destruct H_edge as (v0 & v0' & EQ1 & EQ2 & H_edge). subst v2'.
    obtain (v2 & H_edge' & EQ') with IN EQ1 H_edge by STABLE.
    exists v2. split; [exact H_edge' | split; [eapply hd_closed; exact H_edge' | now symmetry]].
Qed.

Theorem image_run (G : FiniteLabeledDigraph.t V L) (v1 : V) (w : list L) (v2' : V')
  (STABLE : isStable G)
  (IN : L.In v1 (enum_vertices G))
  : run (image G) (f v1) w v2' <-> (exists v2 : V, run G v1 w v2 /\ f v2 = v2').
Proof.
  pose proof (bisimulation_run G (image G) (fun v : V => fun v' : V' => L.In v (enum_vertices G) /\ f v = v') v1 (f v1) w (image_bisimulation G STABLE) (conj IN eq_refl)) as [FORWARD BACKWARD].
  split.
  - intros RUN. apply BACKWARD in RUN. destruct RUN as (v2 & RUN & _ & EQ). now exists v2.
  - intros (v2 & RUN & EQ). subst v2'. apply FORWARD in RUN. destruct RUN as (v2' & RUN & _ & EQ). subst v2'. exact RUN.
Qed.

Lemma injective_isStable (G : FiniteLabeledDigraph.t V L)
  (INJECTIVE : forall v : V, forall v' : V, L.In v (enum_vertices G) -> L.In v' (enum_vertices G) -> f v = f v' -> v = v')
  : isStable G.
Proof.
  intros v1 v2 label v1' IN EQ H_edge.
  assert (EQ' : v1 = v2) by now eapply INJECTIVE; [eapply tl_closed; exact H_edge | exact IN | exact EQ].
  subst v2. now exists v1'.
Qed.

Corollary image_run_of_injective (G : FiniteLabeledDigraph.t V L) (v1 : V) (w : list L) (v2' : V')
  (INJECTIVE : forall v : V, forall v' : V, L.In v (enum_vertices G) -> L.In v' (enum_vertices G) -> f v = f v' -> v = v')
  (IN : L.In v1 (enum_vertices G))
  : run (image G) (f v1) w v2' <-> (exists v2 : V, run G v1 w v2 /\ f v2 = v2').
Proof.
  eapply image_run; [eapply injective_isStable; exact INJECTIVE | exact IN].
Qed.

End IMAGE.

End BISIMULATION.

#[global] Hint Rewrite @in_enum_vertices_image_iff @edge_image_iff : simplication_hints.

Section ISOMORPHISM.

Context {V : Type} {V' : Type} {L : Type}.

Variant isIsomorphism (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (to : V -> V') (from : V' -> V) : Prop :=
  | isIsomorphism_intro
    (HOM : isHomomorphism G G' to)
    (HOM' : isHomomorphism G' G from)
    (LEFT_INV : forall v : V, L.In v (enum_vertices G) -> from (to v) = v)
    (RIGHT_INV : forall v' : V', L.In v' (enum_vertices G') -> to (from v') = v')
    : isIsomorphism G G' to from.

Definition isomorphic (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) : Prop :=
  exists to : V -> V', exists from : V' -> V, isIsomorphism G G' to from.

Variable G : FiniteLabeledDigraph.t V L.

Variable G' : FiniteLabeledDigraph.t V' L.

Variable to : V -> V'.

Variable from : V' -> V.

Hypothesis ISO : isIsomorphism G G' to from.

Lemma isomorphism_injective (v1 : V) (v2 : V)
  (IN1 : L.In v1 (enum_vertices G))
  (IN2 : L.In v2 (enum_vertices G))
  (EQ : to v1 = to v2)
  : v1 = v2.
Proof.
  destruct ISO as [_ _ LEFT_INV _].
  obtain EQ1 with IN1 by LEFT_INV. obtain EQ2 with IN2 by LEFT_INV. congruence.
Qed.

Lemma isomorphism_surjective (v' : V')
  (IN : L.In v' (enum_vertices G'))
  : exists v : V, L.In v (enum_vertices G) /\ to v = v'.
Proof.
  destruct ISO as [_ [VERTICES' _] _ RIGHT_INV].
  exists (from v'). split; [eapply VERTICES'; exact IN | eapply RIGHT_INV; exact IN].
Qed.

Lemma isomorphism_edge_iff (v : V) (label : L) (v' : V)
  (IN : L.In v (enum_vertices G))
  (IN' : L.In v' (enum_vertices G))
  : edge G v label v' <-> edge G' (to v) label (to v').
Proof.
  destruct ISO as [[VERTICES EDGES] [VERTICES' EDGES'] LEFT_INV RIGHT_INV]. split.
  - eapply EDGES.
  - intros H_edge. apply EDGES' in H_edge. rewrite !LEFT_INV in H_edge by assumption. exact H_edge.
Qed.

Theorem isomorphism_isBisimulation
  : isBisimulation G G' (fun v : V => fun v' : V' => L.In v (enum_vertices G) /\ to v = v').
Proof.
  destruct ISO as [[VERTICES EDGES] [VERTICES' EDGES'] LEFT_INV RIGHT_INV]. split.
  - intros v1 v1' label v2 [IN EQ] H_edge. subst v1'. exists (to v2).
    split; [eapply EDGES; exact H_edge | split; [eapply hd_closed; exact H_edge | reflexivity]].
  - intros v1' v1 label v2' [IN EQ] H_edge. subst v1'.
    assert (IN' : L.In v2' (enum_vertices G')) by now eapply hd_closed; exact H_edge.
    exists (from v2'). split.
    + apply EDGES' in H_edge. rewrite LEFT_INV in H_edge by exact IN. exact H_edge.
    + split; [eapply VERTICES'; exact IN' | eapply RIGHT_INV; exact IN'].
Qed.

Theorem isomorphism_run (v : V) (w : list L) (v' : V)
  (IN : L.In v (enum_vertices G))
  (IN' : L.In v' (enum_vertices G))
  : run G v w v' <-> run G' (to v) w (to v').
Proof.
  rewrite !run_iff_relational. destruct ISO as [[_ EDGES] [_ EDGES'] LEFT_INV RIGHT_INV].
  eapply LabeledTransition.isomorphism_run with (from := from).
  - exact EDGES.
  - exact EDGES'.
  - now eapply LEFT_INV.
  - now eapply LEFT_INV.
Qed.

Corollary isomorphism_reachable (v : V) (v' : V)
  (IN : L.In v (enum_vertices G))
  (IN' : L.In v' (enum_vertices G))
  : reachable G v v' <-> reachable G' (to v) (to v').
Proof.
  rewrite !reachable_iff_run. split; intros [w RUN]; exists w; now eapply isomorphism_run.
Qed.

Theorem isomorphism_isDeterministic
  (DET : isDeterministic G)
  : isDeterministic G'.
Proof.
  destruct ISO as [[VERTICES EDGES] [VERTICES' EDGES'] LEFT_INV RIGHT_INV].
  intros v' label v1' v2' H_edge1 H_edge2.
  assert (IN1 : L.In v1' (enum_vertices G')) by now eapply hd_closed; exact H_edge1.
  assert (IN2 : L.In v2' (enum_vertices G')) by now eapply hd_closed; exact H_edge2.
  apply EDGES' in H_edge1, H_edge2. obtain EQ with H_edge1 H_edge2 by DET.
  obtain EQ1 with IN1 by RIGHT_INV. obtain EQ2 with IN2 by RIGHT_INV. congruence.
Qed.

End ISOMORPHISM.

Lemma isIsomorphism_sym {V : Type} {V' : Type} {L : Type} (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (to : V -> V') (from : V' -> V)
  (ISO : isIsomorphism G G' to from)
  : isIsomorphism G' G from to.
Proof.
  destruct ISO as [HOM HOM' LEFT_INV RIGHT_INV]. econs.
  - exact HOM'.
  - exact HOM.
  - exact RIGHT_INV.
  - exact LEFT_INV.
Qed.

Lemma isomorphic_refl {V : Type} {L : Type} (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V L)
  (EQ : G == G')
  : isomorphic G G'.
Proof.
  exists (fun v : V => v), (fun v : V => v).
  econs; [eapply id_isHomomorphism; exact EQ | eapply id_isHomomorphism; now symmetry | i; reflexivity | i; reflexivity].
Qed.

Corollary isomorphic_sym {V : Type} {V' : Type} {L : Type} (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L)
  (ISO : isomorphic G G')
  : isomorphic G' G.
Proof.
  destruct ISO as (to & from & ISO). exists from, to. eapply isIsomorphism_sym; exact ISO.
Qed.

Lemma isomorphic_trans {V : Type} {V' : Type} {V'' : Type} {L : Type} (G : FiniteLabeledDigraph.t V L) (G' : FiniteLabeledDigraph.t V' L) (G'' : FiniteLabeledDigraph.t V'' L)
  (ISO : isomorphic G G')
  (ISO' : isomorphic G' G'')
  : isomorphic G G''.
Proof.
  destruct ISO as (to & from & [HOM_to HOM_from LEFT_INV RIGHT_INV]), ISO' as (to' & from' & [HOM_to' HOM_from' LEFT_INV' RIGHT_INV']).
  exists (fun v : V => to' (to v)), (fun v'' : V'' => from (from' v'')).
  econs; [eapply compose_isHomomorphism; eauto | eapply compose_isHomomorphism; eauto | | ].
  - intros v IN. rewrite LEFT_INV'; [eapply LEFT_INV; exact IN | exact (proj1 HOM_to v IN)].
  - intros v'' IN. rewrite RIGHT_INV; [eapply RIGHT_INV'; exact IN | exact (proj1 HOM_from' v'' IN)].
Qed.

#[global]
Instance isomorphic_Equivalence {V : Type} {L : Type}
  : Equivalence (@isomorphic V V L).
Proof.
  split.
  - intros G. eapply isomorphic_refl. reflexivity.
  - intros G G'. eapply isomorphic_sym.
  - intros G G' G''. eapply isomorphic_trans.
Qed.

Theorem image_isIsomorphism {V : Type} {V' : Type} {L : Type} {V'_hasEqDec : hasEqDec V'} (G : FiniteLabeledDigraph.t V L) (to : V -> V') (from : V' -> V)
  (LEFT_INV : forall v : V, L.In v (enum_vertices G) -> from (to v) = v)
  : isIsomorphism G (image to G) to from.
Proof.
  econs; [eapply image_isHomomorphism | split | exact LEFT_INV | ].
  - intros v' IN. rewrite in_enum_vertices_image_iff in IN. destruct IN as (v & EQ & IN). subst v'.
    rewrite LEFT_INV by exact IN. exact IN.
  - intros v1' label v2' H_edge. rewrite edge_image_iff in H_edge. destruct H_edge as (v1 & v2 & EQ & EQ' & H_edge). subst v1' v2'.
    assert (IN : L.In v1 (enum_vertices G)) by now eapply tl_closed; exact H_edge.
    assert (IN' : L.In v2 (enum_vertices G)) by now eapply hd_closed; exact H_edge.
    rewrite !LEFT_INV by assumption. exact H_edge.
  - intros v' IN. rewrite in_enum_vertices_image_iff in IN. destruct IN as (v & EQ & IN). subst v'.
    rewrite LEFT_INV by exact IN. reflexivity.
Qed.

Section MAP_LABELS.

Context {V : Type} {L : Type} {L' : Type}.

Variable f : L -> L'.

Lemma map_labels_vertex_closed (G : FiniteLabeledDigraph.t V L) (v_tl : V) (label' : L') (v_hd : V)
  (LABEL : L.In label' (map f (labeled_edges G v_tl v_hd)))
  : L.In v_tl (enum_vertices G) /\ L.In v_hd (enum_vertices G).
Proof.
  rewrite L.in_map_iff in LABEL. destruct LABEL as (label & EQ & LABEL).
  split; [eapply tl_closed | eapply hd_closed]; exact LABEL.
Qed.

Definition map_labels (G : FiniteLabeledDigraph.t V L) : FiniteLabeledDigraph.t V L' :=
  {|
    FiniteLabeledDigraph.enum_vertices := enum_vertices G;
    FiniteLabeledDigraph.labeled_edges := fun v_tl : V => fun v_hd : V => map f (labeled_edges G v_tl v_hd);
    FiniteLabeledDigraph.vertex_closed := map_labels_vertex_closed G;
  |}.

Corollary in_enum_vertices_map_labels_iff (G : FiniteLabeledDigraph.t V L) (v : V)
  : L.In v (enum_vertices (map_labels G)) <-> L.In v (enum_vertices G).
Proof.
  reflexivity.
Qed.

Corollary edge_map_labels_iff (G : FiniteLabeledDigraph.t V L) (v : V) (label' : L') (v' : V)
  : edge (map_labels G) v label' v' <-> (exists label : L, f label = label' /\ edge G v label v').
Proof.
  now setoid_rewrite <- L.in_map_iff.
Qed.

#[global]
Instance map_labels_eqPropCompatible1
  : eqPropCompatible1 map_labels.
Proof.
  intros G G' EQ. rewrite FiniteLabeledDigraph_eqProp_iff in EQ. destruct EQ as [VERTICES EDGES]. rewrite FiniteLabeledDigraph_eqProp_iff. split; i.
  - rewrite !in_enum_vertices_map_labels_iff. eapply VERTICES.
  - rewrite !edge_map_labels_iff. split; intros (label0 & EQ & H_edge); exists label0; (split; [exact EQ | now eapply EDGES]).
Qed.

Lemma lwalk_map_labels (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V) (tr : list (L * V))
  (WALK : tr \in lwalk G v' v)
  : map (fun x : L * V => (f (fst x), snd x)) tr \in lwalk (map_labels G) v' v.
Proof.
  induction WALK as [ | v0 v1 label tr H_edge WALK IH]; simpl; [econs 1 | econs 2; [ | exact IH]].
  rewrite edge_map_labels_iff. now exists label.
Qed.

Theorem run_map_labels (G : FiniteLabeledDigraph.t V L) (v : V) (w : list L) (v' : V)
  (RUN : run G v w v')
  : run (map_labels G) v (map f w) v'.
Proof.
  destruct RUN as (tr & WALK & EQ). subst w. exists (map (fun x : L * V => (f (fst x), snd x)) tr).
  split; [eapply lwalk_map_labels; exact WALK | now rewrite !map_map].
Qed.

Theorem reachable_map_labels_iff (G : FiniteLabeledDigraph.t V L) (v : V) (v' : V)
  : reachable (map_labels G) v v' <-> reachable G v v'.
Proof.
  split.
  - intros [tr WALK]. induction WALK as [ | v0 v1 label' tr H_edge WALK IH]; [reflexivity | ].
    rewrite edge_map_labels_iff in H_edge. destruct H_edge as (label & EQ & H_edge).
    etransitivity; [eapply reachable_step; exact H_edge | exact IH].
  - intros [tr WALK]. eexists. eapply lwalk_map_labels; exact WALK.
Qed.

End MAP_LABELS.

#[global] Hint Rewrite @in_enum_vertices_map_labels_iff @edge_map_labels_iff @reachable_map_labels_iff : simplication_hints.

End Digraph.

Module SuccessorDigraph.

Section GRAPH.

Context {A : Type} {A_hasEqDec : hasEqDec A}.
Variable domain : list A.
Variable next : A -> list A.

Definition edge (x : A) (x' : A) : Prop :=
  L.In x' (next x).

Definition expand (seen : list A) : list A :=
  L.concat (L.map next seen).

Definition closure (x : A) : list A :=
  FiniteSaturation.run domain expand [x].

Lemma expand_spec (seen : list A) (x : A)
  : L.In x (expand seen) <-> exists x', L.In x' seen /\ edge x' x.
Proof.
  unfold expand, edge. rewrite L.in_concat. split.
  - intros (xs & MEMBER & EDGE). rewrite L.in_map_iff in MEMBER.
    destruct MEMBER as (x' & <- & MEMBER). now exists x'.
  - intros (x' & MEMBER & EDGE). exists (next x'). split; [now eapply L.in_map | exact EDGE].
Qed.

Lemma closure_sound (x : A) (x' : A)
  (MEMBER : L.In x' (closure x))
  : rtc edge x x'.
Proof.
  eapply FiniteSaturation.run_least with (P := rtc edge x); [ | | exact MEMBER].
  - intros x'' [<- | []]. econs 1.
  - intros seen PATH x'' INSIDE ENABLED. rewrite expand_spec in ENABLED.
    destruct ENABLED as (x''' & MEMBER' & STEP). econs 2; [ | exact STEP].
    eapply PATH. exact MEMBER'.
Qed.

Hypothesis INSIDE : forall x, forall x', edge x x' -> L.In x' domain.

Lemma closure_complete (x : A) (x' : A)
  (PATH : rtc edge x x')
  : L.In x' (closure x).
Proof.
  induction PATH as [ | x' x'' PATH IH STEP].
  - eapply FiniteSaturation.run_contains. now left.
  - eapply FiniteSaturation.run_closed.
    + eapply INSIDE. exact STEP.
    + rewrite expand_spec. now exists x'.
Qed.

Corollary closure_spec (x : A) (x' : A)
  : L.In x' (closure x) <-> rtc edge x x'.
Proof.
  split; [eapply closure_sound | eapply closure_complete].
Qed.

Lemma closure_inside (x : A) (x' : A)
  (INITIAL : L.In x domain)
  (MEMBER : L.In x' (closure x))
  : L.In x' domain.
Proof.
  eapply FiniteSaturation.run_in_universe; [ | exact MEMBER].
  intros x'' [<- | []]. exact INITIAL.
Qed.

Definition returns (x : A) : bool :=
  L.existsb (fun x' => L.existsb (Prelude.eqb x) (closure x')) (next x).

Definition cycle_node : option A :=
  L.find returns domain.

Lemma returns_spec (x : A)
  : returns x = true <-> positive_steps edge x x.
Proof.
  unfold returns. rewrite L.existsb_exists. split.
  - intros (x' & FIRST & REST). rewrite L.existsb_exists in REST.
    destruct REST as (x'' & MEMBER & EQ). rewrite eqb_eq in EQ. subst x''.
    econs; [exact FIRST | now eapply closure_sound].
  - intros [x' FIRST REST]. exists x'. split; [exact FIRST | ].
    rewrite L.existsb_exists. exists x. split; [now eapply closure_complete | now rewrite eqb_eq].
Qed.

Lemma cycle_node_some (x : A)
  (FOUND : cycle_node = Some x)
  : positive_steps edge x x.
Proof.
  unfold cycle_node in FOUND. obtain [_ LOOP] with FOUND by L.find_some.
  now rewrite returns_spec in LOOP.
Qed.

Lemma cycle_node_none_acyclic
  (NONE : cycle_node = None)
  : forall x, forall x', edge x x' -> ~ rtc edge x' x.
Proof.
  intros x x' STEP PATH.
  assert (TARGET : L.In x' domain).
  { eapply INSIDE. exact STEP. }
  assert (MEMBER : L.In x domain).
  { eapply closure_inside; [exact TARGET | now eapply closure_complete]. }
  unfold cycle_node in NONE. obtain ABSENT with NONE MEMBER by L.find_none.
  assert (LOOP : returns x = true).
  { rewrite returns_spec. econs; [exact STEP | exact PATH]. }
  congruence.
Qed.

Lemma cycle_node_complete (x : A)
  (LOOP : positive_steps edge x x)
  : exists x', cycle_node = Some x'.
Proof.
  destruct cycle_node as [x' | ] eqn: FOUND; [now exists x' | ].
  destruct LOOP as [x' STEP PATH]. exfalso.
  eapply cycle_node_none_acyclic; [exact FOUND | exact STEP | exact PATH].
Qed.

Theorem cycle_node_none_sn
  (NONE : cycle_node = None)
  : SN.hasSN edge.
Proof.
  eapply RelationDigraph.finite_acyclic_hasSN with (domain := domain); [exact INSIDE | ].
  intros x x' STEP PATH. eapply cycle_node_none_acyclic; [exact NONE | exact STEP | exact PATH].
Defined.

End GRAPH.

Section REACHABLE_SUBGRAPH.

Context {A : Type} {A_hasEqDec : hasEqDec A}.
Variable domain : list A.
Variable next : A -> list A.
Variable initial : A.
Variable frozen : A -> bool.
Hypothesis INSIDE : forall x, forall x', L.In x' (next x) -> L.In x' domain.

Definition live : A -> bool :=
  let HACK go := go (closure domain next initial) in
  HACK $ fun reached => fun x => if frozen x then L.existsb (Prelude.eqb x) reached else false.

Definition live_next : A -> list A :=
  let HACK go := go live in
  HACK $ fun live => fun x => if live x then L.filter live (next x) else [].

Definition bad : option A :=
  cycle_node domain live_next.

Lemma live_spec (x : A)
  : live x = true <-> frozen x = true /\ rtc (edge next) initial x.
Proof.
  unfold live, B.dollar. destruct (frozen x) eqn: FROZEN; simpl.
  - rewrite L.existsb_exists. split.
    + intros (x' & MEMBER & EQ). rewrite eqb_eq in EQ. subst x'.
      split; [reflexivity | ]. eapply closure_sound. exact MEMBER.
    + intros [_ PATH]. exists x. split; [ | now rewrite eqb_eq].
      eapply closure_complete; [exact INSIDE | exact PATH].
  - split; [discriminate | ]. intros [EQ _]. discriminate.
Qed.

Lemma live_next_spec (x : A) (x' : A)
  : L.In x' (live_next x) <-> live x = true /\ L.In x' (next x) /\ live x' = true.
Proof.
  unfold live_next, B.dollar. destruct (live x); simpl.
  - rewrite L.filter_In. tauto.
  - split; [contradiction | ]. intros [EQ _]. discriminate.
Qed.

Lemma live_next_inside (x : A) (x' : A)
  (MEMBER : L.In x' (live_next x))
  : L.In x' domain.
Proof.
  rewrite live_next_spec in MEMBER. destruct MEMBER as (_ & STEP & _). eapply INSIDE. exact STEP.
Qed.

Lemma bad_some (x : A)
  (FOUND : bad = Some x)
  : frozen x = true /\ rtc (edge next) initial x /\ positive_steps (edge live_next) x x.
Proof.
  unfold bad in FOUND.
  obtain LOOP with FOUND by cycle_node_some.
  - intros x' x'' STEP. eapply live_next_inside. exact STEP.
  - destruct LOOP as [x' STEP PATH].
    obtain [LIVE _] with STEP by live_next_spec. rewrite live_spec in LIVE.
    destruct LIVE as [FROZEN REACHED]. splits; [exact FROZEN | exact REACHED | ].
    econs; [exact STEP | exact PATH].
Qed.

Theorem bad_exists_iff
  : (exists x, bad = Some x) <-> exists x, frozen x = true /\ rtc (edge next) initial x /\ positive_steps (edge live_next) x x.
Proof.
  split.
  - intros (x & FOUND). exists x. now eapply bad_some.
  - intros (x & FROZEN & REACHED & LOOP). unfold bad.
    eapply cycle_node_complete; [eapply live_next_inside | exact LOOP].
Qed.

Corollary bad_none_sn
  (NONE : bad = None)
  : SN.hasSN (edge live_next).
Proof.
  eapply cycle_node_none_sn; [eapply live_next_inside | exact NONE].
Defined.

Hypothesis FROZEN_CLOSED : forall x, forall x', frozen x = true -> L.In x' (next x) -> frozen x' = true.

Lemma live_successor (x : A) (x' : A)
  (LIVE : live x = true)
  (STEP : L.In x' (next x))
  : live x' = true.
Proof.
  rewrite live_spec in LIVE |- *. destruct LIVE as [FROZEN REACHED]. split.
  - eapply FROZEN_CLOSED; [exact FROZEN | exact STEP].
  - econs 2; [exact REACHED | exact STEP].
Qed.

Lemma live_sn (x : A)
  (NORMAL : SN.sn (edge live_next) x)
  (LIVE : live x = true)
  : SN.sn (edge next) x.
Proof.
  eapply RelationDigraph.induced_sn with (P := fun x' : A => live x' = true); [eapply live_successor | | exact LIVE].
  eapply SN.subrelation_sn; [ | exact NORMAL].
  intros x' x'' [SOURCE STEP TARGET]. unfold edge. rewrite live_next_spec. now splits.
Defined.

Lemma bad_none_reachable_sn (x : A)
  (NONE : bad = None)
  (REACHED : rtc (edge next) initial x)
  (FROZEN : frozen x = true)
  : SN.sn (edge next) x.
Proof.
  eapply live_sn.
  - eapply bad_none_sn. exact NONE.
  - rewrite live_spec. now split.
Defined.

End REACHABLE_SUBGRAPH.

Section GRAPH_VIEW.

Context {A : Type} {A_hasEqDec : hasEqDec A}.
Variable domain : list A.
Variable next : A -> list A.
Hypothesis INSIDE : forall x : A, forall x' : A, L.In x' (next x) -> L.In x' domain.

Definition labels (x : A) (x' : A) : list unit :=
  if L.in_dec A_hasEqDec x domain then if L.in_dec A_hasEqDec x' (next x) then [tt] else [] else [].

Lemma labels_closed (x : A) (label : unit) (x' : A)
  (EDGE : L.In label (labels x x'))
  : L.In x domain /\ L.In x' domain.
Proof.
  unfold labels in EDGE. destruct (L.in_dec A_hasEqDec x domain) as [SOURCE | SOURCE]; [ | contradiction].
  destruct (L.in_dec A_hasEqDec x' (next x)) as [TARGET | TARGET]; [ | contradiction].
  split; [exact SOURCE | ]. eapply INSIDE. exact TARGET.
Qed.

Definition graph : Digraph.FiniteLabeledDigraph.t A unit :=
  {| Digraph.FiniteLabeledDigraph.enum_vertices := domain; Digraph.FiniteLabeledDigraph.labeled_edges := labels; Digraph.FiniteLabeledDigraph.vertex_closed := labels_closed |}.

Lemma graph_edge (x : A) (label : unit) (x' : A)
  : Digraph.edge graph x label x' <-> L.In x domain /\ edge next x x'.
Proof.
  unfold Digraph.edge, Digraph.labeled_edges, graph, labels. simpl.
  destruct (L.in_dec A_hasEqDec x domain) as [SOURCE | SOURCE].
  - destruct (L.in_dec A_hasEqDec x' (next x)) as [TARGET | TARGET]; destruct label; simpl; intuition.
  - simpl. tauto.
Qed.

Lemma graph_reachable (x : A) (x' : A)
  (SOURCE : L.In x domain)
  : Digraph.reachable graph x x' <-> rtc (edge next) x x'.
Proof.
  rewrite Digraph.reachable_iff_rtc. split.
  - intros PATH. eapply rtc_map with (f := id); [ | exact PATH].
    intros x'' x''' EDGE. rewrite Digraph.in_underlying_iff in EDGE. destruct EDGE as [label EDGE].
    rewrite graph_edge in EDGE. exact (proj2 EDGE).
  - intros PATH. induction PATH as [ | x' x'' PATH IH STEP]; [econs 1 | ].
    econs 2; [exact IH | ]. rewrite Digraph.in_underlying_iff. exists tt. rewrite graph_edge. split; [ | exact STEP].
    destruct PATH as [ | x''' x'''' PATH STEP']; [exact SOURCE | ]. eapply INSIDE. exact STEP'.
Qed.

Theorem bad_none_initial_sn_iff (initial : A)
  : bad domain next initial (fun _ : A => true) = None <-> SN.sn (edge next) initial.
Proof.
  split.
  - intros NONE. eapply bad_none_reachable_sn with (domain := domain) (initial := initial) (frozen := fun _ : A => true).
    + exact INSIDE.
    + intros x x' KEPT STEP. reflexivity.
    + exact NONE.
    + econs 1.
    + reflexivity.
  - intros NORMAL. destruct (bad domain next initial (fun _ : A => true)) as [x | ] eqn: FOUND; [ | reflexivity].
    exfalso. obtain (KEPT & REACHED & LOOP) with INSIDE FOUND by bad_some.
    eapply RelationDigraph.reachable_cycle_not_sn; [ | exact NORMAL]. econs; [exact REACHED | ].
    eapply positive_steps_map with (f := id); [ | exact LOOP].
    intros x' x'' STEP. unfold edge in STEP. rewrite live_next_spec in STEP. exact (proj1 (proj2 STEP)).
Qed.

Theorem not_sn_iff_reachable_cycle (initial : A)
  : ~ SN.sn (edge next) initial <-> RelationDigraph.reachable_cycle (edge next) initial.
Proof.
  split.
  - intros NONTERMINATING. destruct (bad domain next initial (fun _ : A => true)) as [x | ] eqn: FOUND.
    + obtain (KEPT & REACHED & LOOP) with INSIDE FOUND by bad_some. econs; [exact REACHED | ].
      eapply positive_steps_map with (f := id); [ | exact LOOP].
      intros x' x'' STEP. unfold edge in STEP. rewrite live_next_spec in STEP. exact (proj1 (proj2 STEP)).
    + exfalso. eapply NONTERMINATING. now rewrite <- bad_none_initial_sn_iff.
  - eapply RelationDigraph.reachable_cycle_not_sn.
Qed.

Theorem forever_iff_reachable_cycle (initial : A)
  : SN.forever (edge next) initial <-> RelationDigraph.reachable_cycle (edge next) initial.
Proof.
  split.
  - intros INFINITE. rewrite <- not_sn_iff_reachable_cycle. intros NORMAL. eapply SN.sn_not_forever; [exact NORMAL | exact INFINITE].
  - eapply RelationDigraph.reachable_cycle_forever.
Qed.

End GRAPH_VIEW.

End SuccessorDigraph.

Module RelationSinks.
Section SINKS.
Context {A : Type}.
Variable R : A -> A -> Prop.
Variable keep : A -> bool.
Hypothesis SOURCES : forall x, forall x', R x x' -> keep x = true.

Variant restricted (x : A) (x' : A) : Prop :=
  | restricted_intro
    (STEP : R x x')
    (KEPT : keep x' = true).

Lemma reaches_source (x : A) (x' : A)
  (PATH : rtc R x x')
  (KEPT : keep x' = true)
  : keep x = true.
Proof.
  revert KEPT. induction PATH as [ | x' x'' PATH IH STEP]; intros KEPT; [exact KEPT | ].
  eapply IH. eapply SOURCES. exact STEP.
Qed.

Lemma reaches_restricted (x : A) (x' : A)
  (PATH : rtc R x x')
  (KEPT : keep x' = true)
  : rtc restricted x x'.
Proof.
  revert KEPT. induction PATH as [ | x' x'' PATH IH STEP]; intros KEPT; [econs 1 | ].
  econs 2.
  - eapply IH. eapply SOURCES. exact STEP.
  - econs; [exact STEP | exact KEPT].
Qed.

Corollary reaches_original (x : A) (x' : A)
  (PATH : rtc restricted x x')
  : rtc R x x'.
Proof.
  eapply rtc_map with (f := id); [ | exact PATH]. intros x'' x''' [STEP KEPT]. exact STEP.
Qed.

Lemma positive_restricted (x : A) (x' : A)
  (PATH : positive_steps R x x')
  (KEPT : keep x' = true)
  : positive_steps restricted x x'.
Proof.
  destruct PATH as [x'' STEP REST]. econs.
  - econs; [exact STEP | ]. eapply reaches_source; [exact REST | exact KEPT].
  - eapply reaches_restricted; [exact REST | exact KEPT].
Qed.

Corollary positive_original (x : A) (x' : A)
  (PATH : positive_steps restricted x x')
  : positive_steps R x x'.
Proof.
  eapply positive_steps_map with (f := id); [ | exact PATH]. intros x'' x''' [STEP KEPT]. exact STEP.
Qed.

Lemma sn_original (x : A)
  (NORMAL : SN.sn restricted x)
  : SN.sn R x.
Proof.
  revert x NORMAL. fix IH 2. intros x [NEXT]. econs. intros x' STEP.
  destruct (keep x') eqn: KEPT.
  - eapply IH. eapply NEXT. econs; [exact STEP | exact KEPT].
  - econs. intros x'' STEP'. obtain INSIDE with STEP' by SOURCES. congruence.
Defined.

Corollary sn_restricted (x : A)
  (NORMAL : SN.sn R x)
  : SN.sn restricted x.
Proof.
  eapply SN.subrelation_sn; [ | exact NORMAL]. intros x' x'' [STEP KEPT]. exact STEP.
Defined.

Corollary sn_iff (x : A)
  : SN.sn restricted x <-> SN.sn R x.
Proof.
  split; [eapply sn_original | eapply sn_restricted].
Qed.

Lemma reachable_cycle_iff (initial : A) (x : A)
  : rtc restricted initial x /\ positive_steps restricted x x <-> rtc R initial x /\ positive_steps R x x.
Proof.
  split.
  - intros [REACHED LOOP]. split; [now eapply reaches_original | now eapply positive_original].
  - intros [REACHED LOOP].
    assert (KEPT : keep x = true).
    { destruct LOOP as [x' STEP REST]. eapply SOURCES. exact STEP. }
    split.
    + eapply reaches_restricted; [exact REACHED | exact KEPT].
    + eapply positive_restricted; [exact LOOP | exact KEPT].
Qed.
End SINKS.
End RelationSinks.
