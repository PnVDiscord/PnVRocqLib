Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.

(** The copy relation of Miller and Nadathur on named terms: substitution as a
    hereditary Harrop relation. This file is the specification layer; the
    kernel that runs it is in CopySolver.v.

    Copies are closed under alpha equivalence, and an eigenvariable is fresh
    for both the context and the output abstraction. *)

Module Copy.

Import ChurchStyleStlc.

Section COPY.

Context {L : language}.

#[local] Infix "≡ₐ" := alpha_equiv : type_scope.

(** Assumptions [copy x N] introduced by [pi x\ copy x N =>]; the first match wins. *)
Definition assumptions : Type :=
  list (name * trm L).

(** [copy Gamma Delta M M'] says that [M'] is a copy of [M] under the eigenvariable
    context [Gamma] and the assumptions [Delta]. The binder rule is the textbook's
    [pi x\ copy x x => copy (M x) (N x)] with a name [x'] that is new for [Gamma]. *)
Inductive copy : ctx L -> assumptions -> trm L -> trm L -> Prop :=
  | copy_hyp (Gamma : ctx L) (Delta : assumptions) (x : name) (N : trm L) (N' : trm L)
    (HYP : L.lookup x Delta = Some N)
    (ALPHA : N ≡ₐ N')
    : copy Gamma Delta (Var_trm x) N'
  | copy_con (Gamma : ctx L) (Delta : assumptions) (c : L.(constants))
    : copy Gamma Delta (Con_trm c) (Con_trm c)
  | copy_app (Gamma : ctx L) (Delta : assumptions) (M : trm L) (N : trm L) (M' : trm L) (N' : trm L)
    (FUNCTION : copy Gamma Delta M M')
    (ARGUMENT : copy Gamma Delta N N')
    : copy Gamma Delta (App_trm M N) (App_trm M' N')
  | copy_lam (Gamma : ctx L) (Delta : assumptions) (x : name) (y : name) (A : typ L) (M : trm L) (M' : trm L) (x' : name)
    (FRESH : ~ In x' (map fst Gamma))
    (FRESH' : ~ In x' (FVs (Lam_trm y A M')))
    (BODY : copy ((x', A) :: Gamma) ((x', Var_trm x') :: Delta) (subst1 x (Var_trm x') M) (subst1 y (Var_trm x') M'))
    : copy Gamma Delta (Lam_trm x A M) (Lam_trm y A M').

Lemma copy_apps (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L) (Ms : list (trm L)) (Ms' : list (trm L))
  (HEAD : copy Gamma Delta M M')
  (ARGUMENTS : Forall2 (copy Gamma Delta) Ms Ms')
  : copy Gamma Delta (HOPU.apps M Ms) (HOPU.apps M' Ms').
Proof.
  revert M M' HEAD. induction ARGUMENTS; intros M M' HEAD; simpl; [exact HEAD | ].
  apply IHARGUMENTS. now apply copy_app.
Qed.

Lemma copy_apps_inv (Gamma : ctx L) (Delta : assumptions) (M : trm L) (Ms : list (trm L)) (M' : trm L)
  (COPY : copy Gamma Delta (HOPU.apps M Ms) M')
  : exists M'' : trm L, exists Ms' : list (trm L), M' = HOPU.apps M'' Ms' /\ copy Gamma Delta M M'' /\ Forall2 (copy Gamma Delta) Ms Ms'.
Proof.
  revert M M' COPY. induction Ms as [ | N Ms IH]; intros M M' COPY; simpl in COPY.
  - exists M', []. splits; [reflexivity | exact COPY | econs].
  - obtain (M'' & Ms' & EQ & HEAD & ARGUMENTS) with COPY by IH.
    inv HEAD. exists M'0, (N' :: Ms'). splits; [reflexivity | assumption | now econs].
Qed.

Definition scoped (Gamma : ctx L) (M : trm L) : Prop :=
  incl (FVs M) (map fst Gamma).

Definition assumptions_scoped (Gamma : ctx L) : assumptions -> Prop :=
  Forall (fun p : name * trm L => In (fst p) (map fst Gamma) /\ scoped Gamma (snd p)).

Definition assumptions_typed (Gamma : ctx L) : assumptions -> Prop :=
  Forall (fun p : name * trm L => exists A : typ L, inhabited (Lookup (fst p) A Gamma) /\ inhabited (Typing Gamma (snd p) A)).

(** The simultaneous substitution that the assumptions describe. *)
Definition assumption_subst (Delta : assumptions) : subst L :=
  fun x : name => maybe (Var_trm x) id (L.lookup x Delta).

Definition identity_assumptions : list name -> assumptions :=
  map (fun x : name => (x, Var_trm x)).

Definition rename_name (z : name) (z' : name) (x : name) : name :=
  if name_hasEqDec x z then z' else x.

Definition rename_ctx (z : name) (z' : name) : ctx L -> ctx L :=
  map (fun p : name * typ L => (rename_name z z' (fst p), snd p)).

Definition rename_assumptions (z : name) (z' : name) : assumptions -> assumptions :=
  map (fun p : name * trm L => (rename_name z z' (fst p), subst1 z (Var_trm z') (snd p))).

Lemma _copy_lookup_total (Delta : assumptions) (x : name)
  (COVERED : In x (map fst Delta))
  : exists M : trm L, L.lookup x Delta = Some M.
Proof.
  induction Delta as [ | [x' M] Delta IH]; simpl in COVERED; [contradiction | ].
  simpl. destruct (B.decide (x = x')) as [EQ | NE].
  - now exists M.
  - destruct COVERED as [EQ | COVERED]; [congruence | ]. now apply IH.
Qed.

Lemma _copy_covered_open (Delta : assumptions) (x : name) (x' : name) (A : typ L) (M : trm L)
  (COVERED : incl (FVs (Lam_trm x A M)) (map fst Delta))
  : incl (FVs (subst1 x (Var_trm x') M)) (x' :: map fst Delta).
Proof.
  intros z FREE. rewrite <- is_free_in_iff in FREE.
  pose proof (subst1_nice x (Var_trm x') M) as ALPHA.
  rewrite alpha_equiv_is_free_in with (M' := subst_trm (one_subst x (Var_trm x')) M) in FREE by exact ALPHA.
  rewrite <- free_in_wrt_iff in FREE. destruct FREE as (z' & FREE & FREE').
  unfold one_subst, cons_subst, nil_subst in FREE'.
  destruct (B.decide (z' = x)) as [EQ | NE].
  - simpl in FREE'. rewrite eqb_spec in FREE'. subst z. now left.
  - simpl in FREE'. rewrite eqb_spec in FREE'. subst z. right. apply COVERED.
    simpl. apply in_in_remove; [congruence | now rewrite <- is_free_in_iff].
Qed.

Lemma _copy_total (Gamma : ctx L) (Delta : assumptions) (M : trm L)
  (COVERED : incl (FVs M) (map fst Delta))
  : exists M' : trm L, copy Gamma Delta M M'.
Proof.
  revert Gamma Delta COVERED. pattern M. revert M. eapply trm_height_lt_ind.
  intros M IH Gamma Delta COVERED. destruct M as [x | M M' | x A M | c].
  - assert (IN : In x (map fst Delta)) by now apply COVERED; left.
    obtain (M' & LOOKUP) with IN by _copy_lookup_total.
    exists M'. eapply copy_hyp; [exact LOOKUP | reflexivity].
  - assert (LT : trm_height M < trm_height (App_trm M M')) by now simpl; lia.
    assert (LT' : trm_height M' < trm_height (App_trm M M')) by now simpl; lia.
    assert (COVERED' : incl (FVs M) (map fst Delta)).
    { intros z IN. apply COVERED. simpl. apply in_or_app. now left. }
    assert (COVERED'' : incl (FVs M') (map fst Delta)).
    { intros z IN. apply COVERED. simpl. apply in_or_app. now right. }
    pose proof (IH M LT Gamma Delta COVERED') as (N & COPY).
    pose proof (IH M' LT' Gamma Delta COVERED'') as (N' & COPY').
    exists (App_trm N N'). now apply copy_app.
  - set (x' := Name.fresh_nm_variant1 (map fst Gamma)).
    assert (FRESH : ~ In x' (map fst Gamma)) by apply Name.fresh_nm_variant1_notin.
    assert (LT : trm_height (subst1 x (Var_trm x') M) < trm_height (Lam_trm x A M)).
    { rewrite subst1_preserves_height. simpl. lia. }
    assert (COVERED' : incl (FVs (subst1 x (Var_trm x') M)) (map fst ((x', Var_trm x') :: Delta))) by now apply _copy_covered_open with (A := A).
    pose proof (IH (subst1 x (Var_trm x') M) LT ((x', A) :: Gamma) ((x', Var_trm x') :: Delta) COVERED') as (M' & COPY).
    exists (Lam_trm x' A M'). eapply copy_lam with (x' := x').
    + exact FRESH.
    + simpl. apply remove_In.
    + rewrite subst1_nil. exact COPY.
  - exists (Con_trm c). apply copy_con.
Qed.

Lemma _copy_scoped_alpha (Gamma : ctx L) (M : trm L) (M' : trm L)
  (SCOPED : scoped Gamma M)
  (ALPHA : M ≡ₐ M')
  : scoped Gamma M'.
Proof.
  intros x FREE. apply SCOPED. rewrite <- is_free_in_iff in FREE |- *.
  rewrite alpha_equiv_is_free_in with (M' := M') by exact ALPHA. exact FREE.
Qed.

Lemma _copy_lookup_in (Delta : assumptions) (x : name) (M : trm L)
  (LOOKUP : L.lookup x Delta = Some M)
  : In (x, M) Delta.
Proof.
  induction Delta as [ | [x' M'] Delta IH]; simpl in LOOKUP; [discriminate | ].
  destruct (B.decide (x = x')) as [EQ | NE].
  - injection LOOKUP as <-. subst x'. now left.
  - right. now apply IH.
Qed.

Lemma _copy_subst_scoped (Gamma : ctx L) (Delta : assumptions) (x : name)
  (SCOPED : assumptions_scoped Gamma Delta)
  (IN : In x (map fst Gamma))
  : scoped Gamma (assumption_subst Delta x).
Proof.
  unfold assumption_subst. destruct (L.lookup x Delta) as [M | ] eqn: LOOKUP; simpl.
  - obtain IN' with LOOKUP by _copy_lookup_in.
    unfold assumptions_scoped in SCOPED. rewrite Forall_forall in SCOPED. obtain [_ SCOPED'] with IN' by SCOPED. exact SCOPED'.
  - intros z [EQ | CONTRA]; [now subst z | contradiction].
Qed.

Lemma _copy_assumptions_open_scoped (Gamma : ctx L) (Delta : assumptions) (x : name) (A : typ L)
  (SCOPED : assumptions_scoped Gamma Delta)
  : assumptions_scoped ((x, A) :: Gamma) ((x, Var_trm x) :: Delta).
Proof.
  econs.
  - split; [now left | ]. intros z [<- | CONTRA]; [now left | contradiction].
  - unfold assumptions_scoped in SCOPED. rewrite Forall_forall in SCOPED |- *. intros [z M] IN.
    obtain [IN' SCOPED'] with IN by SCOPED. split; [now right | ].
    intros z' FREE. right. now apply SCOPED'.
Qed.

Lemma _copy_scoped_open (Gamma : ctx L) (x : name) (x' : name) (A : typ L) (M : trm L)
  (SCOPED : scoped Gamma (Lam_trm x A M))
  : scoped ((x', A) :: Gamma) (subst1 x (Var_trm x') M).
Proof.
  intros z FREE. rewrite <- is_free_in_iff in FREE.
  pose proof (subst1_nice x (Var_trm x') M) as ALPHA.
  rewrite alpha_equiv_is_free_in with (M' := subst_trm (one_subst x (Var_trm x')) M) in FREE by exact ALPHA.
  rewrite <- free_in_wrt_iff in FREE. destruct FREE as (z' & FREE & FREE').
  unfold one_subst, cons_subst, nil_subst in FREE'.
  destruct (B.decide (z' = x)) as [EQ | NE].
  - simpl in FREE'. rewrite eqb_spec in FREE'. subst z. now left.
  - simpl in FREE'. rewrite eqb_spec in FREE'. subst z. right. apply SCOPED.
    simpl. apply in_in_remove; [congruence | now rewrite <- is_free_in_iff].
Qed.

Lemma _copy_subst_open (Gamma : ctx L) (Delta : assumptions) (x : name) (x' : name) (A : typ L) (M : trm L)
  (FRESH : ~ In x' (map fst Gamma))
  (SCOPED : scoped Gamma (Lam_trm x A M))
  : subst_trm (assumption_subst ((x', Var_trm x') :: Delta)) (subst1 x (Var_trm x') M) ≡ₐ subst_trm (cons_subst x (Var_trm x') (assumption_subst Delta)) M.
Proof.
  transitivity (subst_trm (assumption_subst ((x', Var_trm x') :: Delta)) (subst_trm (one_subst x (Var_trm x')) M)).
  - apply alpha_equiv_subst_same. apply subst1_nice.
  - symmetry. transitivity (subst_trm (cons_subst x (subst_trm (assumption_subst ((x', Var_trm x') :: Delta)) (Var_trm x')) (assumption_subst ((x', Var_trm x') :: Delta))) M).
    + apply alpha_equiv_subst_ext. intros z FREE. unfold cons_subst, assumption_subst. simpl.
      destruct (B.decide (x' = x')) as [EQ | NE]; [ | contradiction]. simpl.
      destruct (B.decide (z = x)) as [EQ' | NE']; [reflexivity | ].
      destruct (B.decide (z = x')) as [EQ'' | NE'']; [ | reflexivity].
      subst z. exfalso. apply FRESH. apply SCOPED. simpl.
      apply in_in_remove; [congruence | now rewrite <- is_free_in_iff].
    + apply alpha_equiv_subst_cons_compose.
Qed.

Lemma _copy_subst_lam (Gamma : ctx L) (Delta : assumptions) (x : name) (x' : name) (A : typ L) (M : trm L)
  (FRESH : ~ In x' (map fst Gamma))
  (SCOPED : scoped Gamma (Lam_trm x A M))
  (SCOPED' : assumptions_scoped Gamma Delta)
  : Lam_trm x' A (subst_trm (assumption_subst ((x', Var_trm x') :: Delta)) (subst1 x (Var_trm x') M)) ≡ₐ subst_trm (assumption_subst Delta) (Lam_trm x A M).
Proof.
  transitivity (Lam_trm x' A (subst_trm (cons_subst x (Var_trm x') (assumption_subst Delta)) M)).
  - apply alpha_equiv_Lam_same. now apply _copy_subst_open with (Gamma := Gamma) (A := A).
  - symmetry. apply alpha_equiv_subst_lam_fresh. unfold is_fresh_in_subst.
    rewrite forallb_forall. intros z FREE. unfold compose. rewrite negb_true_iff, <- not_true_iff_false, is_free_in_iff.
    intros FREE'. apply FRESH. eapply _copy_subst_scoped with (x := z); [exact SCOPED' | now apply SCOPED | exact FREE'].
Qed.

Lemma _copy_alpha_right (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L) (N : trm L)
  (COPY : copy Gamma Delta M M')
  (ALPHA : M' ≡ₐ N)
  : copy Gamma Delta M N.
Proof.
  revert N ALPHA. induction COPY; intros M''' ALPHA'.
  - eapply copy_hyp; [exact HYP | now transitivity N'].
  - obtain EQ with ALPHA' by alpha_equiv_Con_inv. subst M'''. apply copy_con.
  - obtain (N'' & N''' & EQ & ALPHA1 & ALPHA2) with ALPHA' by alpha_equiv_App_inv.
    subst M'''. eapply copy_app; [now apply IHCOPY1 | now apply IHCOPY2].
  - obtain (y' & M'' & z & EQ & OPEN) with ALPHA' by alpha_equiv_Lam_inv. subst M'''.
    eapply copy_lam with (x' := x'); [exact FRESH | | ].
    + rewrite <- is_free_in_iff in FRESH'.
      rewrite <- is_free_in_iff.
      rewrite <- alpha_equiv_is_free_in with (M := Lam_trm y A M') by exact ALPHA'. exact FRESH'.
    + apply IHCOPY. transitivity (subst_trm (one_subst y (Var_trm x')) M').
      * apply subst1_nice.
      * transitivity (subst_trm (one_subst y' (Var_trm x')) M'').
        { eapply alpha_equiv_beta_contract; [exact ALPHA' | reflexivity]. }
        { symmetry. apply subst1_nice. }
Qed.

Lemma _copy_subst_sound (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L)
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (COPY : copy Gamma Delta M M')
  : M' ≡ₐ subst_trm (assumption_subst Delta) M.
Proof.
  revert SCOPED SCOPED'. induction COPY; intros SCOPED SCOPED'.
  - simpl. unfold assumption_subst. rewrite HYP. simpl. now symmetry.
  - reflexivity.
  - simpl. apply alpha_equiv_App.
    + apply IHCOPY1; [ | exact SCOPED']. intros z FREE. apply SCOPED. simpl. apply in_or_app. now left.
    + apply IHCOPY2; [ | exact SCOPED']. intros z FREE. apply SCOPED. simpl. apply in_or_app. now right.
  - transitivity (Lam_trm x' A (subst_trm (one_subst y (Var_trm x')) M')).
    + apply alpha_equiv_lam_rename. rewrite <- not_true_iff_false, is_free_in_iff. exact FRESH'.
    + transitivity (Lam_trm x' A (subst1 y (Var_trm x') M')).
      * apply alpha_equiv_Lam_same. symmetry. apply subst1_nice.
      * transitivity (Lam_trm x' A (subst_trm (assumption_subst ((x', Var_trm x') :: Delta)) (subst1 x (Var_trm x') M))).
        { apply alpha_equiv_Lam_same. apply IHCOPY.
          - now apply _copy_scoped_open.
          - now apply _copy_assumptions_open_scoped.
        }
        { now apply _copy_subst_lam with (Gamma := Gamma). }
Qed.

Lemma copy_covered (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L)
  (SCOPED : scoped Gamma M)
  (COPY : copy Gamma Delta M M')
  : incl (FVs M) (map fst Delta).
Proof.
  revert SCOPED. induction COPY; intros SCOPED z FREE.
  - simpl in FREE. destruct FREE as [EQ | CONTRA]; [subst z | contradiction].
    obtain IN with HYP by _copy_lookup_in. change (In (fst (x, N)) (map fst Delta)). now apply in_map.
  - contradiction.
  - simpl in FREE. rewrite in_app_iff in FREE. destruct FREE as [FREE | FREE].
    + apply IHCOPY1; [ | exact FREE]. intros z' FREE'. apply SCOPED. simpl. apply in_or_app. now left.
    + apply IHCOPY2; [ | exact FREE]. intros z' FREE'. apply SCOPED. simpl. apply in_or_app. now right.
  - assert (NE : ~ z = x').
    { intros EQ. subst z. apply FRESH. now apply SCOPED. }
    assert (FREE' : In z (FVs (subst1 x (Var_trm x') M))).
    { rewrite <- is_free_in_iff. pose proof (subst1_nice x (Var_trm x') M) as ALPHA.
      rewrite alpha_equiv_is_free_in with (M' := subst_trm (one_subst x (Var_trm x')) M) by exact ALPHA.
      rewrite <- free_in_wrt_iff. exists z. simpl in FREE. obtain [IN NE'] with FREE by in_remove.
      split; [now rewrite is_free_in_iff | ]. unfold one_subst, cons_subst, nil_subst.
      destruct (B.decide (z = x)) as [EQ | NE'']; [contradiction | ]. simpl. now rewrite eqb_spec.
    }
    assert (SCOPED'' : scoped ((x', A) :: Gamma) (subst1 x (Var_trm x') M)) by now apply _copy_scoped_open.
    pose proof (IHCOPY SCOPED'' z FREE') as [EQ | IN].
    + exfalso. apply NE. symmetry. exact EQ.
    + exact IN.
Qed.

(** The copy relation is the simultaneous substitution of the assumptions, up to alpha. *)
Theorem copy_subst_trm (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L)
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (COVERED : incl (FVs M) (map fst Delta))
  : copy Gamma Delta M M' <-> M' ≡ₐ subst_trm (assumption_subst Delta) M.
Proof.
  split.
  - intros COPY. now apply _copy_subst_sound with (Gamma := Gamma).
  - intros ALPHA. obtain (M'' & COPY) with COVERED by _copy_total.
    eapply _copy_alpha_right; [exact COPY | ].
    transitivity (subst_trm (assumption_subst Delta) M).
    + now apply _copy_subst_sound with (Gamma := Gamma).
    + now symmetry.
Qed.

Lemma copy_scoped (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L)
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (COPY : copy Gamma Delta M M')
  : scoped Gamma M'.
Proof.
  obtain ALPHA with SCOPED SCOPED' COPY by _copy_subst_sound.
  assert (ALPHA' : subst_trm (assumption_subst Delta) M ≡ₐ M') by now symmetry.
  eapply _copy_scoped_alpha; [ | exact ALPHA'].
  intros x FREE. rewrite <- is_free_in_iff, <- free_in_wrt_iff in FREE.
  destruct FREE as (x' & FREE & FREE'). rewrite is_free_in_iff in FREE, FREE'.
  eapply _copy_subst_scoped with (x := x'); [exact SCOPED' | now apply SCOPED | exact FREE'].
Qed.

Corollary _identity_assumptions_names (xs : list name)
  : map fst (identity_assumptions xs) = xs.
Proof.
  unfold identity_assumptions. rewrite map_map. apply map_id.
Qed.

Lemma _identity_assumptions_subst (xs : list name) (x : name)
  : assumption_subst (identity_assumptions xs) x = Var_trm x.
Proof.
  induction xs as [ | x' xs IH]; [reflexivity | ].
  unfold assumption_subst, identity_assumptions in *. simpl.
  destruct (B.decide (x = x')) as [EQ | NE]; [now subst x' | exact IH].
Qed.

Lemma _identity_assumptions_scoped (Gamma : ctx L)
  : assumptions_scoped Gamma (identity_assumptions (map fst Gamma)).
Proof.
  unfold assumptions_scoped, identity_assumptions. rewrite Forall_forall.
  intros [x M] IN. rewrite in_map_iff in IN. destruct IN as (x' & EQ & IN). injection EQ as <- <-.
  split; [exact IN | ]. intros z [EQ | CONTRA]; [now subst z | contradiction].
Qed.

Lemma _copy_assumptions_typed_scoped (Gamma : ctx L) (Delta : assumptions)
  (TYPED : assumptions_typed Gamma Delta)
  : assumptions_scoped Gamma Delta.
Proof.
  unfold assumptions_typed, assumptions_scoped in *. rewrite Forall_forall in TYPED |- *.
  intros [x M] IN. obtain (A & [LOOKUP] & [TYPING]) with IN by TYPED. simpl in LOOKUP, TYPING.
  split; [now apply HOPU.lookup_name_in with (A := A) | ].
  intros z FREE. rewrite <- is_free_in_iff in FREE. now apply HOPU.typing_free_names with (M := M) (A := A).
Qed.

Lemma _copy_assumptions_typed_subst (Gamma : ctx L) (Delta : assumptions)
  (TYPED : assumptions_typed Gamma Delta)
  : inhabited (TypingSubst Gamma (assumption_subst Delta) Gamma).
Proof.
  econs. intros x A LOOKUP. apply Typing_retraction. unfold assumption_subst. destruct (L.lookup x Delta) as [M | ] eqn: FOUND; simpl.
  - obtain IN with FOUND by _copy_lookup_in.
    unfold assumptions_typed in TYPED. rewrite Forall_forall in TYPED.
    obtain (A' & [LOOKUP'] & [TYPING]) with IN by TYPED. simpl in LOOKUP', TYPING.
    obtain EQ with LOOKUP LOOKUP' by Lookup_unique. subst A'. now econs.
  - econs. now apply Var_typ.
Qed.

Corollary _copy_rename_variable (z : name) (z' : name) (x : name)
  : one_subst z (Var_trm z') x = Var_trm (rename_name z z' x).
Proof.
  unfold one_subst, cons_subst, nil_subst, rename_name. des_ifs; congruence.
Qed.

Lemma _copy_rename_free (xs : list name) (M : trm L) (z : name) (z' : name)
  (COVERED : incl (FVs M) xs)
  : incl (FVs (subst1 z (Var_trm z') M)) (map (rename_name z z') xs).
Proof.
  intros x FREE. rewrite <- is_free_in_iff in FREE.
  pose proof (subst1_nice z (Var_trm z') M) as ALPHA.
  rewrite alpha_equiv_is_free_in with (M' := subst_trm (one_subst z (Var_trm z')) M) in FREE by exact ALPHA.
  rewrite <- free_in_wrt_iff in FREE. destruct FREE as (x' & FREE & FREE').
  rewrite _copy_rename_variable in FREE'. simpl in FREE'. rewrite eqb_spec in FREE'. subst x.
  apply in_map. apply COVERED. now rewrite <- is_free_in_iff.
Qed.

Corollary _copy_rename_ctx_names (Gamma : ctx L) (z : name) (z' : name)
  : map fst (rename_ctx z z' Gamma) = map (rename_name z z') (map fst Gamma).
Proof.
  unfold rename_ctx. now rewrite !map_map.
Qed.

Corollary _copy_rename_assumptions_names (Delta : assumptions) (z : name) (z' : name)
  : map fst (rename_assumptions z z' Delta) = map (rename_name z z') (map fst Delta).
Proof.
  unfold rename_assumptions. now rewrite !map_map.
Qed.

Corollary _copy_rename_scoped (Gamma : ctx L) (M : trm L) (z : name) (z' : name)
  (SCOPED : scoped Gamma M)
  : scoped (rename_ctx z z' Gamma) (subst1 z (Var_trm z') M).
Proof.
  unfold scoped. rewrite _copy_rename_ctx_names. now apply _copy_rename_free.
Qed.

Lemma _copy_rename_assumptions_scoped (Gamma : ctx L) (Delta : assumptions) (z : name) (z' : name)
  (SCOPED : assumptions_scoped Gamma Delta)
  : assumptions_scoped (rename_ctx z z' Gamma) (rename_assumptions z z' Delta).
Proof.
  unfold assumptions_scoped, rename_assumptions in *. rewrite Forall_forall in SCOPED |- *.
  intros [x M] IN. rewrite in_map_iff in IN. destruct IN as ([x' M'] & EQ & IN).
  injection EQ as <- <-. obtain [IN' SCOPED'] with IN by SCOPED. simpl in IN', SCOPED'.
  split.
  - simpl. rewrite _copy_rename_ctx_names. now apply in_map.
  - now apply _copy_rename_scoped.
Qed.

Corollary _copy_rename_name_injective (z : name) (z' : name) (x : name) (x' : name)
  (FRESH : ~ x = z')
  (FRESH' : ~ x' = z')
  (EQ : rename_name z z' x = rename_name z z' x')
  : x = x'.
Proof.
  unfold rename_name in EQ. des_ifs; congruence.
Qed.

Lemma _copy_rename_lookup (Gamma : ctx L) (Delta : assumptions) (z : name) (z' : name) (x : name)
  (FRESH : ~ In z' (map fst Gamma))
  (SCOPED : assumptions_scoped Gamma Delta)
  (IN : In x (map fst Gamma))
  : L.lookup (rename_name z z' x) (rename_assumptions z z' Delta) = option_map (subst1 z (Var_trm z')) (L.lookup x Delta).
Proof.
  unfold assumptions_scoped in SCOPED.
  induction SCOPED as [ | [x' M] Delta [IN' SCOPED'] SCOPED IH]; [reflexivity | ].
  change ((if B.decide (rename_name z z' x = rename_name z z' x') then Some (subst1 z (Var_trm z') M) else L.lookup (rename_name z z' x) (rename_assumptions z z' Delta)) = option_map (subst1 z (Var_trm z')) (if B.decide (x = x') then Some M else L.lookup x Delta)).
  destruct (B.decide (x = x')) as [EQ | NE].
  - subst x'. destruct (B.decide (rename_name z z' x = rename_name z z' x)); [reflexivity | contradiction].
  - destruct (B.decide (rename_name z z' x = rename_name z z' x')) as [EQ | NE']; [ | exact IH].
    exfalso. apply NE. eapply _copy_rename_name_injective; [ | | exact EQ].
    + intros EQ'. subst x. contradiction.
    + intros EQ'. subst x'. contradiction.
Qed.

Lemma _copy_rename_subst (Gamma : ctx L) (Delta : assumptions) (z : name) (z' : name) (x : name)
  (FRESH : ~ In z' (map fst Gamma))
  (SCOPED : assumptions_scoped Gamma Delta)
  (IN : In x (map fst Gamma))
  : subst_trm (assumption_subst (rename_assumptions z z' Delta)) (one_subst z (Var_trm z') x) ≡ₐ subst_trm (one_subst z (Var_trm z')) (assumption_subst Delta x).
Proof.
  rewrite _copy_rename_variable. simpl. unfold assumption_subst.
  rewrite _copy_rename_lookup with (Gamma := Gamma) by assumption.
  destruct (L.lookup x Delta) as [M | ]; simpl.
  - apply subst1_nice.
  - symmetry. rewrite _copy_rename_variable. reflexivity.
Qed.

Lemma _copy_rename_substitution (Gamma : ctx L) (Delta : assumptions) (M : trm L) (z : name) (z' : name)
  (FRESH : ~ In z' (map fst Gamma))
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  : subst_trm (assumption_subst (rename_assumptions z z' Delta)) (subst1 z (Var_trm z') M) ≡ₐ subst1 z (Var_trm z') (subst_trm (assumption_subst Delta) M).
Proof.
  transitivity (subst_trm (assumption_subst (rename_assumptions z z' Delta)) (subst_trm (one_subst z (Var_trm z')) M)).
  - apply alpha_equiv_subst_same. apply subst1_nice.
  - transitivity (subst_trm (one_subst z (Var_trm z')) (subst_trm (assumption_subst Delta) M)).
    + rewrite <- !subst_compose_spec. apply alpha_equiv_subst_ext. intros x FREE.
      unfold subst_compose. apply _copy_rename_subst with (Gamma := Gamma); [exact FRESH | exact SCOPED' | ].
      apply SCOPED. now rewrite <- is_free_in_iff.
    + symmetry. apply subst1_nice.
Qed.

(** Equivariance: renaming an eigenvariable to a name that is new for the context. *)
Lemma copy_rename (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L) (z : name) (z' : name)
  (FRESH : ~ In z' (map fst Gamma))
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (COPY : copy Gamma Delta M M')
  : copy (rename_ctx z z' Gamma) (rename_assumptions z z' Delta) (subst1 z (Var_trm z') M) (subst1 z (Var_trm z') M').
Proof.
  assert (COVERED : incl (FVs M) (map fst Delta)) by now apply copy_covered with (Gamma := Gamma) (M' := M').
  assert (SCOPED'' : scoped (rename_ctx z z' Gamma) (subst1 z (Var_trm z') M)) by now apply _copy_rename_scoped.
  assert (ASSUMPTIONS : assumptions_scoped (rename_ctx z z' Gamma) (rename_assumptions z z' Delta)) by now apply _copy_rename_assumptions_scoped.
  assert (COVERED' : incl (FVs (subst1 z (Var_trm z') M)) (map fst (rename_assumptions z z' Delta))).
  { rewrite _copy_rename_assumptions_names. now apply _copy_rename_free. }
  rewrite copy_subst_trm by assumption.
  transitivity (subst1 z (Var_trm z') (subst_trm (assumption_subst Delta) M)).
  - transitivity (subst_trm (one_subst z (Var_trm z')) M'); [apply subst1_nice | ].
    transitivity (subst_trm (one_subst z (Var_trm z')) (subst_trm (assumption_subst Delta) M)).
    + apply alpha_equiv_subst_same. now apply _copy_subst_sound with (Gamma := Gamma).
    + symmetry. apply subst1_nice.
  - symmetry. now apply _copy_rename_substitution with (Gamma := Gamma).
Qed.

(** The binder rule holds for every new name once it holds for one. *)
Corollary copy_lam_inv (Gamma : ctx L) (Delta : assumptions) (x : name) (y : name) (A : typ L) (M : trm L) (M' : trm L) (x' : name)
  (FRESH : ~ In x' (map fst Gamma))
  (SCOPED : scoped Gamma (Lam_trm x A M))
  (SCOPED' : assumptions_scoped Gamma Delta)
  (COPY : copy Gamma Delta (Lam_trm x A M) (Lam_trm y A M'))
  : copy ((x', A) :: Gamma) ((x', Var_trm x') :: Delta) (subst1 x (Var_trm x') M) (subst1 y (Var_trm x') M').
Proof.
  assert (COVERED : incl (FVs (Lam_trm x A M)) (map fst Delta)) by now apply copy_covered with (Gamma := Gamma) (M' := Lam_trm y A M').
  assert (SCOPED'' : scoped ((x', A) :: Gamma) (subst1 x (Var_trm x') M)) by now apply _copy_scoped_open.
  assert (ASSUMPTIONS : assumptions_scoped ((x', A) :: Gamma) ((x', Var_trm x') :: Delta)) by now apply _copy_assumptions_open_scoped.
  assert (COVERED' : incl (FVs (subst1 x (Var_trm x') M)) (map fst ((x', Var_trm x') :: Delta))) by now apply _copy_covered_open with (A := A).
  rewrite copy_subst_trm by assumption.
  assert (ALPHA : Lam_trm y A M' ≡ₐ Lam_trm x' A (subst_trm (assumption_subst ((x', Var_trm x') :: Delta)) (subst1 x (Var_trm x') M))).
  { transitivity (subst_trm (assumption_subst Delta) (Lam_trm x A M)).
    - now apply _copy_subst_sound with (Gamma := Gamma).
    - symmetry. now apply _copy_subst_lam with (Gamma := Gamma).
  }
  transitivity (subst_trm (one_subst y (Var_trm x')) M'); [apply subst1_nice | ].
  transitivity (subst_trm (one_subst x' (Var_trm x')) (subst_trm (assumption_subst ((x', Var_trm x') :: Delta)) (subst1 x (Var_trm x') M))).
  - eapply alpha_equiv_beta_contract; [exact ALPHA | reflexivity].
  - apply ChurchStyleStlc1.alpha_equiv_one_subst_self.
Qed.

Lemma copy_typing (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L) (A : typ L)
  (TYPED : assumptions_typed Gamma Delta)
  (COPY : copy Gamma Delta M M')
  (TYPING : Typing Gamma M A)
  : inhabited (Typing Gamma M' A).
Proof.
  assert (SCOPED : scoped Gamma M).
  { intros z FREE. rewrite <- is_free_in_iff in FREE. now apply HOPU.typing_free_names with (M := M) (A := A). }
  obtain SCOPED' with TYPED by _copy_assumptions_typed_scoped.
  obtain ALPHA with SCOPED SCOPED' COPY by _copy_subst_sound.
  obtain [TYPED'] with TYPED by _copy_assumptions_typed_subst.
  assert (ALPHA' : subst_trm (assumption_subst Delta) M ≡ₐ M') by now symmetry.
  econs. eapply ChurchStyleStlc1.Typing_alpha; [ | exact ALPHA'].
  now apply TypingSubst_preserves_Typing with (Delta := Gamma).
Qed.

Lemma copy_alpha (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L) (N : trm L) (N' : trm L)
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (ALPHA : M ≡ₐ N)
  (ALPHA' : M' ≡ₐ N')
  (COPY : copy Gamma Delta M M')
  : copy Gamma Delta N N'.
Proof.
  assert (SCOPED'' : scoped Gamma N) by now apply _copy_scoped_alpha with (M := M).
  assert (COVERED : incl (FVs M) (map fst Delta)) by now apply copy_covered with (Gamma := Gamma) (M' := M').
  assert (COVERED' : incl (FVs N) (map fst Delta)).
  { intros x FREE. apply COVERED. rewrite <- is_free_in_iff in FREE |- *.
    rewrite alpha_equiv_is_free_in with (M' := N) by exact ALPHA. exact FREE.
  }
  rewrite copy_subst_trm by assumption.
  transitivity M'; [now symmetry | ]. transitivity (subst_trm (assumption_subst Delta) M).
  - now apply _copy_subst_sound with (Gamma := Gamma).
  - now apply alpha_equiv_subst_same.
Qed.

Lemma copy_functional (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L) (M'' : trm L)
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (COPY : copy Gamma Delta M M')
  (COPY' : copy Gamma Delta M M'')
  : M' ≡ₐ M''.
Proof.
  transitivity (subst_trm (assumption_subst Delta) M).
  - now apply _copy_subst_sound with (Gamma := Gamma).
  - symmetry. now apply _copy_subst_sound with (Gamma := Gamma).
Qed.

Corollary copy_identity (Gamma : ctx L) (M : trm L) (M' : trm L)
  (SCOPED : scoped Gamma M)
  : copy Gamma (identity_assumptions (map fst Gamma)) M M' <-> M ≡ₐ M'.
Proof.
  rewrite copy_subst_trm.
  - assert (ALPHA : subst_trm (assumption_subst (identity_assumptions (map fst Gamma))) M ≡ₐ M).
    { transitivity (subst_trm nil_subst M).
      - apply alpha_equiv_subst_ext. intros x FREE. rewrite _identity_assumptions_subst. reflexivity.
      - symmetry. apply alpha_equiv_nil_subst.
    }
    split; intros ALPHA'.
    + symmetry. now transitivity (subst_trm (assumption_subst (identity_assumptions (map fst Gamma))) M).
    + transitivity M; now symmetry.
  - exact SCOPED.
  - apply _identity_assumptions_scoped.
  - rewrite _identity_assumptions_names. exact SCOPED.
Qed.

(** The textbook's [subst]: one assumption [copy x N] on a new eigenvariable [x]. *)
Corollary copy_subst1 (Gamma : ctx L) (x : name) (A : typ L) (N : trm L) (M : trm L) (M' : trm L)
  (FRESH : ~ In x (map fst Gamma))
  (SCOPED : scoped Gamma N)
  (SCOPED' : scoped ((x, A) :: Gamma) M)
  : copy ((x, A) :: Gamma) ((x, N) :: identity_assumptions (map fst Gamma)) M M' <-> M' ≡ₐ subst1 x N M.
Proof.
  assert (SCOPED'' : assumptions_scoped ((x, A) :: Gamma) ((x, N) :: identity_assumptions (map fst Gamma))).
  { econs.
    - split; [now left | ]. intros z FREE. right. now apply SCOPED.
    - pose proof (_identity_assumptions_scoped Gamma) as ID.
      unfold assumptions_scoped in ID |- *. rewrite Forall_forall in ID |- *.
      intros [z M''] IN. obtain [IN' SCOPED'''] with IN by ID. split; [now right | ].
      intros z' FREE. right. now apply SCOPED'''.
  }
  assert (COVERED : incl (FVs M) (map fst ((x, N) :: identity_assumptions (map fst Gamma)))).
  { simpl. rewrite _identity_assumptions_names. exact SCOPED'. }
  rewrite copy_subst_trm by assumption.
  assert (ALPHA : subst_trm (assumption_subst ((x, N) :: identity_assumptions (map fst Gamma))) M ≡ₐ subst1 x N M).
  { transitivity (subst_trm (one_subst x N) M).
    - apply alpha_equiv_subst_ext. intros z FREE. unfold one_subst, cons_subst.
      change (maybe (Var_trm z) id (if B.decide (z = x) then Some N else L.lookup z (identity_assumptions (map fst Gamma))) ≡ₐ (if B.decide (z = x) then N else nil_subst z)).
      destruct (B.decide (z = x)) as [EQ | NE]; [reflexivity | ].
      change (assumption_subst (identity_assumptions (map fst Gamma)) z ≡ₐ Var_trm z).
      rewrite _identity_assumptions_subst. reflexivity.
    - symmetry. apply subst1_nice.
  }
  split; intros ALPHA'.
  - now transitivity (subst_trm (assumption_subst ((x, N) :: identity_assumptions (map fst Gamma))) M).
  - transitivity (subst1 x N M); [exact ALPHA' | now symmetry].
Qed.

Corollary copy_total (Gamma : ctx L) (Delta : assumptions) (M : trm L)
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (COVERED : incl (FVs M) (map fst Delta))
  : exists M' : trm L, copy Gamma Delta M M'.
Proof.
  now apply _copy_total.
Qed.

Corollary copy_dec (Gamma : ctx L) (Delta : assumptions) (M : trm L) (M' : trm L)
  (SCOPED : scoped Gamma M)
  (SCOPED' : assumptions_scoped Gamma Delta)
  (COVERED : incl (FVs M) (map fst Delta))
  : {copy Gamma Delta M M'} + {~ copy Gamma Delta M M'}.
Proof.
  destruct (alpha_equiv_dec M' (subst_trm (assumption_subst Delta) M)) as [ALPHA | ALPHA].
  - left. now apply copy_subst_trm.
  - right. intros COPY. apply ALPHA. now apply _copy_subst_sound with (Gamma := Gamma).
Defined.

End COPY.

End Copy.
