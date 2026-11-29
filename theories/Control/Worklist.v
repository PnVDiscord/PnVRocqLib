Require Import PnV.Prelude.Prelude.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.Prelude.X.

#[local] Infix "\in" := E.In : type_scope.

Module Worklist.

Section Worklist.

Context {A : Type} {A_isPoset : isPoset A} {HsOrd_A : HsOrd A}.

#[local] Notation "x ∈ xs" := (L.In x (FSet.data xs)).

Fixpoint schedule (next : fin_ensemble A) (seen : fset A) (todo : list A) {struct next} : fset A * list A :=
  match next with
  | [] => (seen, todo)
  | x :: next' => if FS.mem x seen then schedule next' seen todo else schedule next' (FS.add x seen) (x :: todo)
  end.

Theorem schedule_spec (next : fin_ensemble A) (seen : fset A) (todo : list A) seen' todo'
  (H_OBS : schedule next seen todo = (seen', todo'))
  : (forall x, x ∈ seen' <-> (x ∈ seen \/ L.In x next)) /\ (forall x, L.In x todo' <-> (L.In x todo \/ (L.In x next /\ ~ x ∈ seen))).
Proof.
  revert_until next. induction next as [ | v next IH]; simpl; i.
  - splits; intuition congruence.
  - des_ifs.
    + rewrite FS.mem_eq_spec in Heq.
      obtain [H_seen H_todo] with H_OBS by IH.
      splits; i.
      * rewrite H_seen. intuition congruence.
      * rewrite H_todo. intuition congruence.
    + rewrite FS.mem_eq_spec in Heq.
      obtain [H_seen H_todo] with H_OBS by IH.
      splits; i.
      * rewrite H_seen, FS.in_add_eq_iff. intuition congruence.
      * rewrite H_todo, FS.in_add_eq_iff. simpl.
        destruct (B.decide (v = x)); intuition congruence.
Qed.

Lemma schedule_no_dup (next : fin_ensemble A) (seen : fset A) (todo : list A)
  (H_todo : forall x, L.In x todo -> x ∈ seen)
  (NO_DUP : NoDup todo)
  : NoDup (snd (schedule next seen todo)).
Proof.
  revert_until next. induction next as [ | v next IH]; simpl; i; auto; des_ifs; eapply IH; auto.
  - intros x [EQ | IN]; rewrite FS.in_add_eq_iff; eauto.
  - econs; auto. rewrite FS.mem_eq_spec in Heq. ii. eauto.
Qed.

Lemma schedule_progress (next : fin_ensemble A) (seen : fset A) (todo : list A) seen' todo'
  (H_OBS : schedule next seen todo = (seen', todo'))
  : (seen' = seen /\ todo' = todo) \/ length (FSet.data seen) < length (FSet.data seen').
Proof.
  revert_until next. induction next as [ | v next IH]; simpl; i; des_ifs.
  - left. split; congruence.
  - eapply IH. exact H_OBS.
  - right. rewrite FS.mem_eq_spec in Heq.
    obtain [SEEN _] with H_OBS by schedule_spec.
    assert (FRESH : ~ FS.In v seen) by now rewrite FS.In_eq_iff.
    assert (INCL : incl (FSet.data (FS.add v seen)) (FSet.data seen')) by (intros y IN; rewrite SEEN; auto).
    pose proof (fset_NoDup (FS.add v seen)) as NO_DUP. obtain LE with NO_DUP INCL by NoDup_incl_length.
    rewrite FS.length_add in LE by exact FRESH. lia.
Qed.

Lemma schedule_seen (next : fin_ensemble A) (seen : fset A) (todo : list A) (x : A)
  : x ∈ fst (schedule next seen todo) <-> (x ∈ seen \/ L.In x next).
Proof.
  destruct (schedule next seen todo) as [seen' todo'] eqn: H_OBS; simpl.
  now obtain [? _] with H_OBS by schedule_spec.
Qed.

Lemma schedule_pending (next : fin_ensemble A) (seen : fset A) (todo : list A) (x : A)
  : L.In x (snd (schedule next seen todo)) <-> (L.In x todo \/ (L.In x next /\ ~ x ∈ seen)).
Proof.
  destruct (schedule next seen todo) as [seen' todo'] eqn: H_OBS; simpl.
  now obtain [? ?] with H_OBS by schedule_spec.
Qed.

Lemma domain_finite_of_list (enum : list A)
  : exists bound : nat, forall xs : fset A, forall INCL : forall x, x ∈ xs -> L.In x enum, length (FSet.data xs) <= bound.
Proof.
  exists (length enum). intros xs INCL.
  eapply NoDup_incl_length; [eapply fset_NoDup | exact INCL].
Qed.

Variable next : A -> fin_ensemble A.

Variable domain : ensemble A.

Hypothesis domain_closed : forall x, x \in domain -> forall y, L.In y (next x) -> y \in domain.

Hypothesis domain_finite : exists bound : nat, forall xs : fset A, forall INCL : forall x, x ∈ xs -> x \in domain, length (FSet.data xs) <= bound.

Let State : Type :=
  fset A * list A.

Definition valid (st : State) : Prop :=
  (forall x, x ∈ fst st -> x \in domain) /\ (forall x, L.In x (snd st) -> x ∈ fst st).

Lemma schedule_valid (seen : fset A) (x : A) (todo : list A)
  (VALID : valid (seen, x :: todo))
  : valid (schedule (next x) seen todo).
Proof.
  destruct VALID as [DOMAIN TODO]. cbn in DOMAIN, TODO.
  destruct (schedule (next x) seen todo) as [seen' todo'] eqn: H_OBS; simpl.
  obtain [SEEN PENDING] with H_OBS by schedule_spec.
  split; cbn; i.
  - rewrite SEEN in H. destruct H; eauto.
  - rewrite PENDING in H. rewrite SEEN. intuition eauto.
Qed.

Inductive beta : State -> State -> Prop :=
  | beta_intro (seen : fset A) (x : A) (todo : list A)
    (VALID : valid (seen, x :: todo))
    : (seen, x :: todo) ~>β schedule (next x) seen todo
  where "st ~>β st'" := (beta st st').

Lemma beta_hasSN
  : SN.hasSN beta.
Proof.
  destruct domain_finite as [bound BOUND].
  enough (SLACK : forall n : nat, forall seen : fset A, bound <= n + length (FSet.data seen) -> forall todo : list A, SN.sn beta (seen, todo)).
  { intros [seen todo]. eapply SLACK with (n := bound). lia. }
  induction n as [ | n IH]; intros seen ROOM todo; induction todo as [ | x todo IH_todo]; econs; intros st' STEP; inv STEP.
  - destruct (schedule (next x) seen todo) as [seen' todo'] eqn: H_OBS.
    obtain [[? ?] | GROW] with H_OBS by schedule_progress; intuition try congruence.
    obtain [DOMAIN' _] with VALID by schedule_valid; rewrite H_OBS in DOMAIN'; cbn [fst] in DOMAIN'.
    obtain LE with DOMAIN' by BOUND. lia.
  - destruct (schedule (next x) seen todo) as [seen' todo'] eqn: H_OBS.
    obtain [[? ?] | GROW] with H_OBS by schedule_progress; intuition try congruence.
    obtain [DOMAIN' _] with VALID by schedule_valid; rewrite H_OBS in DOMAIN'; cbn [fst] in DOMAIN'.
    obtain LE with DOMAIN' by BOUND. eapply IH. lia.
Qed.

Fixpoint run (st : State) (VALID : valid st) (NORMAL : SN.sn beta st) {struct NORMAL} : fset A.
Proof.
  destruct st as [seen [ | x todo]].
  - exact seen.
  - exact (
      let st' := schedule (next x) seen todo in
      run st' (schedule_valid seen x todo VALID) (SN.sn_inv (seen, x :: todo) NORMAL st' (beta_intro seen x todo VALID))
    ).
Defined.

Fixpoint run_pirrel (st : State) (VALID : valid st) (VALID' : valid st) (NORMAL : SN.sn beta st) (NORMAL' : SN.sn beta st) {struct NORMAL} : run st VALID NORMAL = run st VALID' NORMAL'.
Proof.
  destruct NORMAL as [sn_inv], NORMAL' as [sn_inv']. destruct st as [seen [ | x todo]]; simpl.
  - reflexivity.
  - eapply run_pirrel.
Qed.

Fixpoint run_sound (P : A -> Prop) (st : State) (CLOSED : forall x, P x -> forall y, L.In y (next x) -> P y) (sn_st : SN.sn beta st) (H_valid : valid st) (INITIAL : forall x, x ∈ fst st -> P x)
  : forall x, x ∈ run st H_valid sn_st -> P x.
Proof.
  destruct sn_st as [sn_st_inv]. destruct st as [seen [ | x todo]]; simpl.
  - exact INITIAL.
  - set (st' := schedule (next x) seen todo).
    assert (PRESERVED : forall y, y ∈ fst st' -> P y).
    { subst st'. intros y H_y. rewrite schedule_seen in H_y. destruct H_y; eauto.
      eapply CLOSED; eauto. eapply INITIAL. eapply H_valid. cbn; auto.
    }
    exact (run_sound P st' CLOSED (sn_st_inv st' (beta_intro seen x todo H_valid)) (schedule_valid seen x todo H_valid) PRESERVED).
Qed.

Fixpoint run_complete (st : State) (sn_st : SN.sn beta st) (VALID : valid st) (CLOSED : forall x, x ∈ fst st -> forall y, L.In y (next x) -> (y ∈ fst st \/ L.In x (snd st)))
  : (forall x, x ∈ fst st -> x ∈ run st VALID sn_st) /\ (forall x, forall y, x ∈ run st VALID sn_st -> L.In y (next x) -> y ∈ run st VALID sn_st).
Proof.
  destruct sn_st as [sn_st_inv]. destruct st as [seen [ | v todo]]; cbn [run].
  - split; i; auto. obtain [IN | []] with H H0 by CLOSED. exact IN.
  - enough (NEXT_CLOSED : forall x, x ∈ fst (schedule (next v) seen todo) -> forall y, L.In y (next x) -> (y ∈ fst (schedule (next v) seen todo) \/ L.In x (snd (schedule (next v) seen todo)))).
    { pose proof (run_complete _ (sn_st_inv _ (beta_intro seen v todo VALID)) (schedule_valid seen v todo VALID) NEXT_CLOSED) as [MONOTONE CLOSED_out].
      split; auto. i. eapply MONOTONE. rewrite schedule_seen. auto.
    }
    intros x IN y EDGE. rewrite schedule_seen in IN. simpl in *. destruct IN as [IN | IN].
    + obtain [IN' | [EQ | IN_todo]] with IN EDGE by CLOSED.
      * left. rewrite schedule_seen. auto.
      * subst x. left. rewrite schedule_seen. auto.
      * right. rewrite schedule_pending. auto.
    + destruct (FS.mem x seen) eqn: OBS.
      * rewrite FS.mem_eq_spec in OBS. obtain [IN_y | [EQ | IN_todo]] with OBS EDGE by CLOSED.
        { left. rewrite schedule_seen. auto. }
        { subst x. left. rewrite schedule_seen. auto. }
        { right. rewrite schedule_pending. auto. }
      * rewrite FS.mem_eq_spec in OBS. right. rewrite schedule_pending. auto.
Qed.

Definition closure (initial : fset A) (H_initial : forall x : A, forall IN : x ∈ initial, x \in domain) : fset A :=
  run (initial, FSet.data initial) (conj H_initial (fun x : A => fun IN : x ∈ initial => IN)) (SN.sn_intro_generator 50 beta_hasSN (initial, FSet.data initial)).

Corollary closure_unfold (initial : fset A)
  (H_initial : forall x : A, forall IN : x ∈ initial, x \in domain)
  : closure initial H_initial = run (initial, FSet.data initial) (conj H_initial (fun x : A => fun IN : x ∈ initial => IN)) (beta_hasSN (initial, FSet.data initial)).
Proof.
  unfold closure. eapply run_pirrel.
Qed.

Corollary closure_sound (P : A -> Prop) (initial : fset A)
  (H_initial : forall x, x ∈ initial -> x \in domain)
  (CLOSED_P : forall x, forall y, P x -> L.In y (next x) -> P y)
  (INITIAL_P : forall x, x ∈ initial -> P x)
  : forall x, x ∈ closure initial H_initial -> P x.
Proof.
  eapply run_sound; i; eauto.
Qed.

Corollary closure_complete (initial : fset A)
  (H_initial : forall x, x ∈ initial -> x \in domain)
  : (forall x, x ∈ initial -> x ∈ closure initial H_initial) /\ (forall x, forall y, x ∈ closure initial H_initial -> L.In y (next x) -> y ∈ closure initial H_initial).
Proof.
  eapply run_complete with (st := (initial, FSet.data initial)); cbn; i; auto.
Qed.

Corollary closure_in_domain (initial : fset A)
  (H_initial : forall x, x ∈ initial -> x \in domain)
  : forall x, x ∈ closure initial H_initial -> x \in domain.
Proof.
  eapply closure_sound with (P := domain); [intros x y H_x H_in; eapply domain_closed; eauto | exact H_initial].
Qed.

Fixpoint run_log (st : State) (VALID : valid st) (NORMAL : SN.sn beta st) (log : list (A * fin_ensemble A)) {struct NORMAL} : fset A * list (A * fin_ensemble A).
Proof.
  destruct st as [seen [ | x todo]].
  - exact (seen, log).
  - exact (
      let nx := next x in
      let st' := schedule nx seen todo in
      run_log st' (schedule_valid seen x todo VALID) (SN.sn_inv (seen, x :: todo) NORMAL st' (beta_intro seen x todo VALID)) ((x, nx) :: log)
    ).
Defined.

Fixpoint run_log_fst (st : State) (VALID : valid st) (NORMAL : SN.sn beta st) (log : list (A * fin_ensemble A)) {struct NORMAL} : fst (run_log st VALID NORMAL log) = run st VALID NORMAL.
Proof.
  destruct NORMAL as [sn_inv]. destruct st as [seen [ | x todo]]; simpl.
  - reflexivity.
  - eapply run_log_fst.
Qed.

Fixpoint run_log_sound (st : State) (VALID : valid st) (NORMAL : SN.sn beta st) (log : list (A * fin_ensemble A)) (LOG : forall x, forall ys, L.In (x, ys) log -> ys = next x) {struct NORMAL}
  : forall x, forall ys, L.In (x, ys) (snd (run_log st VALID NORMAL log)) -> ys = next x.
Proof.
  destruct NORMAL as [sn_inv]. destruct st as [seen [ | y todo]]; simpl.
  - exact LOG.
  - eapply run_log_sound. intros x ys [EQ | IN].
    + now inv EQ.
    + exact (LOG x ys IN).
Qed.

Fixpoint run_log_complete (st : State) (VALID : valid st) (NORMAL : SN.sn beta st) (log : list (A * fin_ensemble A)) (COVER : forall x, x ∈ fst st -> L.In x (snd st) \/ L.In (x, next x) log) {struct NORMAL}
  : forall x, x ∈ fst (run_log st VALID NORMAL log) -> L.In (x, next x) (snd (run_log st VALID NORMAL log)).
Proof.
  destruct NORMAL as [sn_inv]. destruct st as [seen [ | y todo]]; simpl in *.
  - intros x IN. destruct (COVER x IN) as [[] | LOGGED]. exact LOGGED.
  - eapply run_log_complete. intros x IN. rewrite schedule_seen in IN. rewrite schedule_pending.
    destruct (FS.mem x seen) eqn: MEM; rewrite FS.mem_eq_spec in MEM.
    + destruct (COVER x MEM) as [[<- | TODO] | LOGGED].
      * right. now left.
      * left. now left.
      * right. now right.
    + destruct IN as [IN | IN]; [contradiction | left; right]; now split.
Qed.

Definition closure_log (initial : fset A) (H_initial : forall x : A, forall IN : x ∈ initial, x \in domain) : fset A * list (A * fin_ensemble A) :=
  run_log (initial, FSet.data initial) (conj H_initial (fun x : A => fun IN : x ∈ initial => IN)) (SN.sn_intro_generator 50 beta_hasSN (initial, FSet.data initial)) [].

Corollary closure_log_fst (initial : fset A)
  (H_initial : forall x, x ∈ initial -> x \in domain)
  : fst (closure_log initial H_initial) = closure initial H_initial.
Proof.
  eapply run_log_fst.
Qed.

Corollary closure_log_sound (initial : fset A)
  (H_initial : forall x, x ∈ initial -> x \in domain)
  : forall x, forall ys, L.In (x, ys) (snd (closure_log initial H_initial)) -> ys = next x.
Proof.
  eapply run_log_sound. intros x ys [].
Qed.

Corollary closure_log_complete (initial : fset A)
  (H_initial : forall x, x ∈ initial -> x \in domain)
  : forall x, x ∈ closure initial H_initial -> L.In (x, next x) (snd (closure_log initial H_initial)).
Proof.
  intros x IN. rewrite <- closure_log_fst in IN. revert x IN.
  eapply run_log_complete. intros x IN. now left.
Qed.

End Worklist.

Module NumberedClosure.

Section FINITE_CLOSURE.

Context {A : Type} {EQ_DEC : hasEqDec A}.

Variable universe : list A.

Variable next : A -> list A.

Variable number : A -> option nat.

Hypothesis NUMBER_SPEC : forall x : A, number x = list_index x universe.

Definition successors (i : nat) : list nat :=
  maybe [] (fun x => L.mapMaybe number (next x)) (L.nth_error universe i).

Lemma successors_spec (i : nat) (j : nat)
  : L.In j (successors i) <-> (exists x, exists y, L.nth_error universe i = Some x /\ L.In y (next x) /\ list_index y universe = Some j).
Proof.
  unfold successors. destruct (L.nth_error universe i) as [x | ] eqn: INDEX; simpl.
  - rewrite L.in_mapMaybe_iff. split.
    + intros (y & EDGE & NUMBER). rewrite NUMBER_SPEC in NUMBER. now exists x, y.
    + intros (x' & y & EQ & EDGE & NUMBER). inv EQ. exists y. split; [exact EDGE | now rewrite NUMBER_SPEC].
  - split.
    + intros [].
    + intros (x & y & EQ & _). discriminate.
Qed.

Lemma successors_bound (i : nat) (j : nat)
  (EDGE : L.In j (successors i))
  : j < length universe.
Proof.
  rewrite successors_spec in EDGE. destruct EDGE as (x & y & INDEX & EDGE & NUMBER).
  eapply list_index_bound. exact NUMBER.
Qed.

Definition initial (seeds : list A) : fset nat :=
  FS.fromList (L.mapMaybe number seeds).

Lemma initial_bound (seeds : list A) (i : nat)
  (IN : L.In i (FSet.data (initial seeds)))
  : i < length universe.
Proof.
  unfold initial in IN. rewrite FS.in_fromList_eq_iff, L.in_mapMaybe_iff in IN.
  destruct IN as (x & IN & INDEX). rewrite NUMBER_SPEC in INDEX. eapply list_index_bound. exact INDEX.
Qed.

Lemma domain_finite
  : exists bound : nat, forall xs : fset nat, forall INCL : forall i, L.In i (FSet.data xs) -> i < length universe, length (FSet.data xs) <= bound.
Proof.
  exists (length universe). intros xs INCL.
  rewrite <- L.length_seq with (start := 0).
  eapply L.NoDup_incl_length; [eapply fset_NoDup | ].
  intros i IN. rewrite L.in_seq. split; [lia | eauto].
Qed.

Definition seen (seeds : list A) : fset nat :=
  closure successors (fun i => i < length universe) (fun i => fun _ => successors_bound i) domain_finite (initial seeds) (initial_bound seeds).

Lemma seen_sound (seeds : list A) (i : nat)
  (IN : L.In i (FSet.data (seen seeds)))
  : exists x, L.nth_error universe i = Some x /\ L.In x (X.finite_closure universe next seeds).
Proof.
  unfold seen in IN. revert i IN. eapply closure_sound.
  - intros j k (x & INDEX & REACH) EDGE. rewrite successors_spec in EDGE.
    destruct EDGE as (x' & y & INDEX' & STEP & NUMBER). rewrite INDEX in INDEX'. inv INDEX'.
    obtain DECODE with NUMBER by list_index_sound.
    exists y. split; [exact DECODE | ].
    eapply finite_closure_closed; eauto using L.nth_error_In.
  - intros j INIT. unfold initial in INIT. rewrite FS.in_fromList_eq_iff, L.in_mapMaybe_iff in INIT.
    destruct INIT as (x & SEED & INDEX). rewrite NUMBER_SPEC in INDEX. obtain DECODE with INDEX by list_index_sound.
    exists x. split; [exact DECODE | ].
    eapply finite_closure_contains; eauto using L.nth_error_In.
Qed.

Lemma seen_complete (seeds : list A) (x : A)
  (IN : L.In x (X.finite_closure universe next seeds))
  : exists i, list_index x universe = Some i /\ L.In i (FSet.data (seen seeds)).
Proof.
  pose proof (closure_complete successors (fun i => i < length universe) (fun i => fun _ => fun j => successors_bound i j) domain_finite (initial seeds) (initial_bound seeds)) as [CONTAINS CLOSED].
  revert x IN. eapply finite_closure_least; unfold seen.
  - intros y IN_U SEED. obtain (i & INDEX) with IN_U by list_index_complete.
    exists i. split; [exact INDEX | ]. eapply CONTAINS.
    unfold initial. rewrite FS.in_fromList_eq_iff, L.in_mapMaybe_iff. exists y. split; [exact SEED | now rewrite NUMBER_SPEC].
  - intros y z IN_U (i & INDEX & REACH) EDGE IN_Z. obtain (j & NUMBER) with IN_Z by list_index_complete.
    exists j. split; [exact NUMBER | ]. eapply CLOSED; [exact REACH | ].
    rewrite successors_spec. exists y, z. splits; eauto using list_index_sound.
Qed.

Definition selected (seeds : list A) : A -> bool :=
  let HACK go := go (seen seeds) in
  HACK $ fun reached => fun x => maybe false (fun i => FS.mem i reached) (number x).

Lemma selected_spec (seeds : list A) (x : A)
  : selected seeds x = true <-> L.In x (X.finite_closure universe next seeds).
Proof.
  unfold selected, B.dollar. rewrite NUMBER_SPEC.
  destruct (list_index x universe) as [i | ] eqn: INDEX; cbn [maybe B.maybe].
  - rewrite FS.mem_eq_spec. split.
    + intros REACH. obtain (x' & INDEX' & IN) with REACH by seen_sound.
      obtain DECODE with INDEX by list_index_sound. congruence.
    + intros IN. obtain (i' & INDEX' & REACH) with IN by seen_complete.
      rewrite INDEX in INDEX'. injection INDEX' as <-. exact REACH.
  - split; [discriminate | ].
    intros IN. obtain (i & INDEX' & REACH) with IN by seen_complete. congruence.
Qed.

Definition select_nodes (reached : fset nat) : list A -> list A * fset nat :=
  let HACK step := L.fold_right step ([], FS.empty) in
  HACK $ fun x : A => fun state : list A * fset nat =>
  match number x with
  | None => state
  | Some i =>
    if FS.mem i (snd state) then
      state
    else
      (if FS.mem i reached then x :: fst state else fst state, FS.add i (snd state))
  end.

Corollary select_nodes_cons (reached : fset nat) (x : A) (xs : list A) :
  select_nodes reached (x :: xs) =
  match number x with
  | None => select_nodes reached xs
  | Some i =>
    if FS.mem i (snd (select_nodes reached xs)) then
      select_nodes reached xs
    else
      (if FS.mem i reached then x :: fst (select_nodes reached xs) else fst (select_nodes reached xs), FS.add i (snd (select_nodes reached xs)))
    end.
Proof.
  reflexivity.
Qed.

Lemma select_nodes_seen (reached : fset nat) (xs : list A) (i : nat)
  : L.In i (FSet.data (snd (select_nodes reached xs))) <-> exists x, L.In x xs /\ number x = Some i.
Proof.
  revert i. induction xs as [ | x xs IH]; intros i.
  - simpl. split; [contradiction | intros (x & [] & _)].
  - rewrite select_nodes_cons.
    destruct (number x) as [i' | ] eqn: INDEX; cbn [snd fst].
    + destruct (FS.mem i' (snd (select_nodes reached xs))) eqn: PRESENT; cbn [snd fst].
      * rewrite FS.mem_eq_spec, IH in PRESENT. rewrite IH.
        split.
        { intros (x' & IN & NUMBER). exists x'. split; [now right | exact NUMBER]. }
        { intros (x' & [<- | IN] & NUMBER); [ | now exists x'].
          rewrite INDEX in NUMBER. injection NUMBER as <-. exact PRESENT.
        }
      * rewrite FS.in_add_eq_iff, IH. split.
        { intros [<- | (x' & IN & NUMBER)].
          - exists x. split; [now left | exact INDEX].
          - exists x'. split; [now right | exact NUMBER].
        }
        { intros (x' & [<- | IN] & NUMBER).
          - left. congruence.
          - right. now exists x'.
        }
    + rewrite IH. split.
      * intros (x' & IN & NUMBER). exists x'. split; [now right | exact NUMBER].
      * intros (x' & [<- | IN] & NUMBER); [congruence | now exists x'].
Qed.

Lemma select_nodes_spec (reached : fset nat) (xs : list A)
  (INSIDE : forall x : A, L.In x xs -> L.In x universe)
  : fst (select_nodes reached xs) = L.filter (fun x : A => maybe false (fun i : nat => FS.mem i reached) (number x)) (L.nodup EQ_DEC xs).
Proof.
  induction xs as [ | x xs IH]; [reflexivity | ].
  assert (IN : L.In x universe) by now eapply INSIDE; left.
  obtain (i & INDEX) with IN by list_index_complete.
  assert (NUMBER : number x = Some i) by now rewrite NUMBER_SPEC.
  assert (MEMBER : FS.mem i (snd (select_nodes reached xs)) = true <-> L.In x xs).
  { rewrite FS.mem_eq_spec, select_nodes_seen. split.
    - intros (x' & IN' & NUMBER'). rewrite NUMBER_SPEC in NUMBER'.
      obtain DECODE with INDEX by list_index_sound.
      obtain DECODE' with NUMBER' by list_index_sound. congruence.
    - intros IN'. now exists x.
  }
  rewrite select_nodes_cons, NUMBER. cbn [L.nodup].
  destruct (L.in_dec EQ_DEC x xs) as [IN' | NOT_IN].
  - rewrite <- MEMBER in IN'. rewrite IN'. eapply IH.
    intros x' IN''. eapply INSIDE. now right.
  - assert (ABSENT : FS.mem i (snd (select_nodes reached xs)) = false).
    { destruct (FS.mem i (snd (select_nodes reached xs))) eqn: PRESENT; [exfalso | reflexivity].
      eapply NOT_IN. eapply MEMBER. reflexivity.
    }
    rewrite ABSENT. cbn [fst L.filter]. rewrite NUMBER. cbn [maybe B.maybe].
    rewrite IH by now intros x' IN'; eapply INSIDE; right.
    now destruct (FS.mem i reached).
Qed.

Definition normalized (seeds : list A) : list A :=
  fst (select_nodes (seen seeds) universe).

Lemma normalized_eq (seeds : list A)
  : normalized seeds = X.finite_closure universe next seeds.
Proof.
  rewrite <- finite_closure_normalized with (universe := universe) (next := next) (seeds := seeds).
  unfold normalized. rewrite select_nodes_spec by now intros x IN.
  fold (selected seeds). unfold FiniteClosure.normalize. eapply L.filter_ext. intros x.
  destruct (L.in_dec EQ_DEC x (X.finite_closure universe next seeds)) as [IN | NOT_IN].
  - change (selected seeds x = true). now rewrite selected_spec.
  - change (selected seeds x = false). destruct (selected seeds x) eqn: MEMBER; [ | reflexivity].
    rewrite selected_spec in MEMBER. contradiction.
Qed.

End FINITE_CLOSURE.

End NumberedClosure.

Definition finite_closure_by {A : Type} {EQ_DEC : hasEqDec A} (universe : list A) (next : A -> list A) (number : A -> option nat) : (forall x : A, number x = list_index x universe) -> list A -> list A :=
  NumberedClosure.normalized universe next number.

Corollary finite_closure_by_eq {A : Type} {EQ_DEC : hasEqDec A} (universe : list A) (next : A -> list A) (number : A -> option nat) (seeds : list A)
  (NUMBER : forall x : A, number x = list_index x universe)
  : finite_closure_by universe next number NUMBER seeds = X.finite_closure universe next seeds.
Proof.
  now rewrite NumberedClosure.normalized_eq.
Qed.

Definition finite_closure {A : Type} {EQ_DEC : hasEqDec A} (universe : list A) (next : A -> list A) : list A -> list A :=
  finite_closure_by universe next (fun x : A => list_index x universe) (fun x : A => eq_refl).

Corollary finite_closure_eq {A : Type} {EQ_DEC : hasEqDec A} (universe : list A) (next : A -> list A) (seeds : list A)
  : finite_closure universe next seeds = X.finite_closure universe next seeds.
Proof.
  eapply finite_closure_by_eq.
Qed.

Definition indexed_number {A : Type} {A_isPoset : isPoset A} {A_hasOrd : HsOrd A} (universe : list A) : A -> option nat :=
  let HACK go := go (FPM.index_map 0 universe) in
  HACK $ fun index : fpmap A nat => fun x : A => FPM.lookup x index.

Corollary indexed_number_spec {A : Type} {EQ_DEC : hasEqDec A} {A_isPoset : isPoset A} {A_hasOrd : HsOrd A} (universe : list A) (x : A)
  : indexed_number universe x = list_index x universe.
Proof.
  unfold indexed_number, B.dollar. rewrite FPM.lookup_index_map. now destruct (list_index x universe).
Qed.

Definition ordered_finite_closure {A : Type} {EQ_DEC : hasEqDec A} {A_isPoset : isPoset A} {A_hasOrd : HsOrd A} (universe : list A) (next : A -> list A) : list A -> list A :=
  finite_closure_by universe next (indexed_number universe) (indexed_number_spec universe).

Corollary ordered_finite_closure_eq {A : Type} {EQ_DEC : hasEqDec A} {A_isPoset : isPoset A} {A_hasOrd : HsOrd A} (universe : list A) (next : A -> list A) (seeds : list A)
  : ordered_finite_closure universe next seeds = X.finite_closure universe next seeds.
Proof.
  eapply finite_closure_by_eq.
Qed.

End Worklist.
