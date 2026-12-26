Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import Stdlib.Wellfounded.Inclusion.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.Data.Vector.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.

Module HOPU.

Import ChurchStyleStlc1.
Import DoNotations.

#[local] Open Scope monad_scope.

Section CONVERSION.

Context `{L : !language}.

Definition conversionb (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L) (TYPING : Typing Gamma M A) (TYPING' : Typing Gamma M' A) : bool :=
  if alpha_equiv_dec (semantic_normalise Gamma M A TYPING) (semantic_normalise Gamma M' A TYPING') then true else false.

Lemma conversionb_spec (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  : conversionb Gamma M M' A TYPING TYPING' = true <-> Gamma ⊢ M = M' ⦂ A.
Proof.
  unfold conversionb. rewrite equality_iff_semantic_normalise_alpha with (TYPING := TYPING) (TYPING' := TYPING').
  destruct (alpha_equiv_dec (semantic_normalise Gamma M A TYPING) (semantic_normalise Gamma M' A TYPING')); intuition discriminate.
Qed.

Definition conversion_dec (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  : {Gamma ⊢ M = M' ⦂ A} + {~ Gamma ⊢ M = M' ⦂ A}.
Proof.
  destruct (conversionb Gamma M M' A TYPING TYPING') eqn: EQ.
  - left. now rewrite conversionb_spec in EQ.
  - right. intros EQUAL. rewrite <- conversionb_spec with (TYPING := TYPING) (TYPING' := TYPING') in EQUAL. congruence.
Defined.

#[projections(primitive)]
Record equation : Type :=
  mk_equation
  { equation_context : ctx L
  ; equation_type : typ L
  ; equation_lhs : trm L
  ; equation_rhs : trm L
  ; equation_lhs_typing : Typing equation_context equation_lhs equation_type
  ; equation_rhs_typing : Typing equation_context equation_rhs equation_type
  } as E.

Definition equation_holds (E : equation) : Prop :=
  E.(equation_context) ⊢ E.(equation_lhs) = E.(equation_rhs) ⦂ E.(equation_type).

Definition equation_equalb (E : equation) : bool :=
  conversionb E.(equation_context) E.(equation_lhs) E.(equation_rhs) E.(equation_type) E.(equation_lhs_typing) E.(equation_rhs_typing).

Corollary equation_equalb_spec (E : equation)
  : equation_equalb E = true <-> equation_holds E.
Proof.
  now setoid_rewrite conversionb_spec.
Qed.

Definition normalise_equation (E : equation) : equation :=
  let M := semantic_normalise E.(equation_context) E.(equation_lhs) E.(equation_type) E.(equation_lhs_typing) in
  let M' := semantic_normalise E.(equation_context) E.(equation_rhs) E.(equation_type) E.(equation_rhs_typing) in
  {|
    equation_context := E.(equation_context);
    equation_type := E.(equation_type);
    equation_lhs := M;
    equation_rhs := M';
    equation_lhs_typing := Typing_retraction _ M _ (semantic_normalise_typing_inhabited _ _ _ E.(equation_lhs_typing));
    equation_rhs_typing := Typing_retraction _ M' _ (semantic_normalise_typing_inhabited _ _ _ E.(equation_rhs_typing));
  |}.

Variant equation_normal (E : equation) : Prop :=
  | equation_normal_intro
    (LHS_NORMAL : typNf E.(equation_context) E.(equation_lhs) E.(equation_type))
    (RHS_NORMAL : typNf E.(equation_context) E.(equation_rhs) E.(equation_type)).

Corollary normalise_equation_normal (E : equation)
  : equation_normal (normalise_equation E).
Proof.
  econs; apply semantic_normalise_normal.
Qed.

Lemma normalise_equation_holds (E : equation)
  : equation_holds (normalise_equation E) <-> equation_holds E.
Proof.
  unfold equation_holds, normalise_equation. simpl.
  rewrite typNf_equality_iff_alpha by apply semantic_normalise_normal.
  symmetry. now rewrite <- equality_iff_semantic_normalise_alpha.
Qed.

End CONVERSION.

Definition name_member (x : name) (xs : list name) : bool :=
  if in_dec name_hasEqDec x xs then true else false.

Fixpoint distinct_names (xs : list name) : bool :=
  match xs with
  | [] => true
  | x :: xs => negb (name_member x xs) && distinct_names xs
  end.

Corollary name_member_spec (x : name) (xs : list name)
  : name_member x xs = true <-> In x xs.
Proof.
  unfold name_member. destruct (in_dec name_hasEqDec x xs); intuition discriminate.
Qed.

Lemma distinct_names_iff (xs : list name)
  : distinct_names xs = true <-> NoDup xs.
Proof.
  induction xs as [ | x xs IH]; simpl.
  - split; intros; [econs | reflexivity].
  - rewrite andb_true_iff, negb_true_iff, <- not_true_iff_false, name_member_spec, IH.
    split.
    + intros (NOT_IN & DISTINCT). now econs.
    + intros DISTINCT. inv DISTINCT. now split.
Qed.

Section META_CONTEXT.

Context {L : language}.

Definition meta_context_data : Set :=
  { Psi : ctx L | distinct_names (map fst Psi) = true }.

#[global]
Instance meta_context_data_hasEqDec : hasEqDec meta_context_data.
Proof.
  intros [Psi DISTINCT] [Psi' DISTINCT'].
  destruct (list_hasEqDec (pair_hasEqdec name_hasEqDec typ_hasEqDec) Psi Psi') as [EQ | NE].
  - left. apply exist_eq_bool. exact EQ.
  - right. intros EQ. apply NE. exact (f_equal (@proj1_sig _ _) EQ).
Defined.

Definition check_meta_context (Psi : ctx L) : option meta_context_data.
Proof.
  destruct (Bool.bool_dec (distinct_names (map fst Psi)) true) as [DISTINCT | NOT_DISTINCT].
  - exact (Some (@exist _ _ Psi DISTINCT)).
  - exact None.
Defined.

Definition empty_meta_context : meta_context_data :=
  @exist _ _ [] eq_refl.

Definition meta_context_of_nodup (Psi : ctx L) (NO_DUP : NoDup (map fst Psi)) : meta_context_data :=
  @exist _ _ Psi (proj2 (distinct_names_iff (map fst Psi)) NO_DUP).

Corollary meta_context_data_nodup (Psi : meta_context_data)
  : NoDup (map fst (proj1_sig Psi)).
Proof.
  rewrite <- distinct_names_iff. exact (proj2_sig Psi).
Qed.

Lemma check_meta_context_sound (Psi : ctx L) (Psi' : meta_context_data)
  (CHECK : check_meta_context Psi = Some Psi')
  : proj1_sig Psi' = Psi.
Proof.
  unfold check_meta_context in CHECK.
  destruct (Bool.bool_dec (distinct_names (map fst Psi)) true); inv CHECK. reflexivity.
Qed.

Lemma check_meta_context_complete (Psi : ctx L)
  (NO_DUP : NoDup (map fst Psi))
  : exists Psi' : meta_context_data, check_meta_context Psi = Some Psi'.
Proof.
  unfold check_meta_context.
  destruct (Bool.bool_dec (distinct_names (map fst Psi)) true) as [DISTINCT | NOT_DISTINCT].
  - eexists. reflexivity.
  - rewrite <- distinct_names_iff in NO_DUP. congruence.
Qed.

Lemma check_meta_context_reject (Psi : ctx L)
  : check_meta_context Psi = None <-> ~ NoDup (map fst Psi).
Proof.
  unfold check_meta_context.
  destruct (Bool.bool_dec (distinct_names (map fst Psi)) true) as [DISTINCT | NOT_DISTINCT].
  - split; [discriminate | ]. intros NOT. contradiction NOT. now rewrite <- distinct_names_iff.
  - split; [ | reflexivity]. intros _ NO_DUP. apply NOT_DISTINCT. now rewrite distinct_names_iff.
Qed.

End META_CONTEXT.

#[global] Arguments meta_context_data {L}.
#[global] Arguments check_meta_context {L} (Psi).
#[global] Arguments empty_meta_context {L}.
#[global] Arguments meta_context_of_nodup {L} (Psi) (NO_DUP).

Section SPINE_APPLICATION.

Context {L : language}.

Fixpoint lookup_context (Gamma : ctx L) (xs : list name) : option (ctx L) :=
  match xs with
  | [] => Some []
  | x :: xs =>
    liftM2 (fun A => fun Psi => (x, A) :: Psi) (L.lookup x Gamma) (lookup_context Gamma xs)
  end.

Lemma lookup_context_names (Gamma : ctx L) (xs : list name) (Psi : ctx L)
  (FOUND : lookup_context Gamma xs = Some Psi)
  : map fst Psi = xs.
Proof.
  revert Psi FOUND. induction xs as [ | x xs IH]; intros Psi FOUND; simpl in FOUND.
  - now injection FOUND as <-.
  - destruct (L.lookup x Gamma) as [A | ]; [ | discriminate].
    destruct (lookup_context Gamma xs) as [Psi' | ] eqn: TAIL; [ | discriminate].
    injection FOUND as <-. simpl. f_equal. now apply IH.
Qed.

Lemma lookup_context_lookup (Gamma : ctx L) (xs : list name) (Psi : ctx L)
  (FOUND : lookup_context Gamma xs = Some Psi)
  : forall x : name, forall A : typ L, In (x, A) Psi -> L.lookup x Gamma = Some A.
Proof.
  revert Psi FOUND. induction xs as [ | x xs IH]; intros Psi FOUND x' A IN; simpl in FOUND.
  - injection FOUND as <-. contradiction.
  - destruct (L.lookup x Gamma) as [A' | ] eqn: LOOKUP; [ | discriminate].
    destruct (lookup_context Gamma xs) as [Psi' | ] eqn: TAIL; [ | discriminate].
    injection FOUND as <-. destruct IN as [EQ | IN].
    + inv EQ. exact LOOKUP.
    + eapply IH; [reflexivity | exact IN].
Qed.

Lemma lookup_context_lookups (Gamma : ctx L) (xs : list name) (Psi : ctx L)
  (FOUND : lookup_context Gamma xs = Some Psi)
  : forall x : name, forall A : typ L, In (x, A) Psi -> Lookup x A Gamma.
Proof.
  intros x A IN. apply Lookup_from_lookup_eq. symmetry.
  exact (lookup_context_lookup Gamma xs Psi FOUND x A IN).
Defined.

Fixpoint apps (M : trm L) (Ms : list (trm L)) : trm L :=
  match Ms with
  | [] => M
  | M' :: Ms' => apps (App_trm M M') Ms'
  end.

Inductive spine_typing (Gamma : ctx L) : typ L -> list (trm L) -> typ L -> Type :=
  | spine_typing_nil (A : typ L)
    : spine_typing Gamma A [] A
  | spine_typing_cons (A : typ L) (A' : typ L) (A'' : typ L) (M : trm L) (Ms : list (trm L))
    (ARGUMENT : Typing Gamma M A)
    (ARGUMENTS : spine_typing Gamma A' Ms A'')
    : spine_typing Gamma (A -> A')%typ (M :: Ms) A''.

Lemma spine_typing_apps (Gamma : ctx L) (A : typ L) (Ms : list (trm L)) (A' : typ L)
  (ARGUMENTS : spine_typing Gamma A Ms A')
  : forall M : trm L, Typing Gamma M A -> Typing Gamma (apps M Ms) A'.
Proof.
  induction ARGUMENTS; intros M' HEAD; simpl.
  - exact HEAD.
  - apply IHARGUMENTS. econs 2; [exact HEAD | exact ARGUMENT].
Defined.

Lemma spine_typing_variables (Gamma : ctx L) (Psi : ctx L) (A : typ L)
  (LOOKUP : forall x : name, forall A' : typ L, In (x, A') Psi -> Lookup x A' Gamma)
  : spine_typing Gamma (arrows (map snd Psi) A) (map Var_trm (map fst Psi)) A.
Proof.
  induction Psi as [ | [x A'] Psi IH]; simpl.
  - econs.
  - econs.
    + econs 1. apply LOOKUP. now left.
    + apply IH. intros x' A'' IN. apply LOOKUP. now right.
Defined.

Lemma lams_equality_rev (Gamma : ctx L) (Psi : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (EQ : rev Psi ++ Gamma ⊢ M = M' ⦂ A)
  : Gamma ⊢ lams Psi M = lams Psi M' ⦂ arrows (map snd Psi) A.
Proof.
  revert Gamma EQ. induction Psi as [ | [x A'] Psi IH]; intros Gamma EQ; simpl in *.
  - exact EQ.
  - apply equality_Lam_same. apply IH. rewrite <- app_assoc in EQ. exact EQ.
Qed.

Lemma lams_equality (Gamma : ctx L) (Psi : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (NO_DUP : NoDup (map fst Psi))
  (EQ : Psi ++ Gamma ⊢ M = M' ⦂ A)
  : Gamma ⊢ lams Psi M = lams Psi M' ⦂ arrows (map snd Psi) A.
Proof.
  apply lams_equality_rev.
  eapply equality_weakening; [exact EQ | ]. intros x A' LOOKUP.
  eapply Lookup_permutation_prefix; [exact NO_DUP | apply Permutation_rev | exact LOOKUP].
Qed.

Corollary lams_closed_equality (Psi : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (NO_DUP : NoDup (map fst Psi))
  (EQ : Psi ⊢ M = M' ⦂ A)
  : [] ⊢ lams Psi M = lams Psi M' ⦂ arrows (map snd Psi) A.
Proof.
  apply lams_equality; [exact NO_DUP | now rewrite app_nil_r].
Qed.

Lemma lams_eta (Gamma : ctx L) (Psi : ctx L) (M : trm L) (A : typ L)
  (NO_DUP : NoDup (map fst Psi))
  (FRESH : forall x : name, In x (map fst Psi) -> is_free_in x M = false)
  (TYPING : Typing Gamma M (arrows (map snd Psi) A))
  : Gamma ⊢ lams Psi (apps M (map Var_trm (map fst Psi))) = M ⦂ arrows (map snd Psi) A.
Proof.
  revert Gamma M NO_DUP FRESH TYPING.
  induction Psi as [ | [x A'] Psi IH]; intros Gamma M NO_DUP FRESH TYPING; simpl in *.
  - apply equality_refl. exact TYPING.
  - rewrite NoDup_cons_iff in NO_DUP. destruct NO_DUP as (NOT_IN & NO_DUP).
    eapply equality_transitive with (M' := Lam_trm x A' (App_trm M (Var_trm x))).
    + apply equality_Lam_same. eapply IH.
      * exact NO_DUP.
      * intros x' IN. simpl. rewrite orb_false_iff. split.
        { eapply FRESH. now right. }
        rewrite <- not_true_iff_false, eqb_spec. intros EQ. subst x'. contradiction.
      * econs 2.
        { eapply Typing_shadowing; [exact TYPING | ]. eapply FRESH. now left. }
        econs 1. econs 1; reflexivity.
    + apply equality_eta; [ | exact TYPING]. eapply FRESH. now left.
Qed.

Lemma lookup_name_in (Gamma : ctx L) (x : name) (A : typ L)
  (LOOKUP : Lookup x A Gamma)
  : In x (map fst Gamma).
Proof.
  induction LOOKUP; simpl.
  - left. symmetry. exact x_eq.
  - right. exact IHLOOKUP.
Qed.

Lemma typing_free_lookup (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : forall x : name, is_free_in x M = true -> exists A' : typ L, inhabited (Lookup x A' Gamma).
Proof.
  induction TYPING; intros x' FREE; simpl in FREE.
  - rewrite eqb_spec in FREE. subst x'. exists ty. econs. exact LOOKUP.
  - rewrite orb_true_iff in FREE. destruct FREE as [FREE | FREE].
    + now apply IHTYPING1.
    + now apply IHTYPING2.
  - rewrite andb_true_iff, negb_true_iff, eqb_spec in FREE. destruct FREE as (NE & FREE).
    obtain (A' & [LOOKUP]) with FREE by IHTYPING.
    exists A'. econs. inv LOOKUP; [contradiction | assumption].
  - discriminate.
Qed.

Lemma spine_typing_head_congr (Gamma : ctx L) (A : typ L) (Ms : list (trm L)) (A' : typ L)
  (ARGUMENTS : spine_typing Gamma A Ms A')
  : forall M : trm L, forall M' : trm L, Gamma ⊢ M = M' ⦂ A -> Gamma ⊢ apps M Ms = apps M' Ms ⦂ A'.
Proof.
  induction ARGUMENTS; intros M' M'' EQUAL; simpl.
  - exact EQUAL.
  - apply IHARGUMENTS. eapply equality_App; [exact EQUAL | ]. econs 1. exact ARGUMENT.
Qed.

Lemma sem_equality_complete (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (REL : sem_rel A (sem_denote T (sem_reflected_env Gamma (fun x => x))) (sem_denote T' (sem_reflected_env Gamma (fun x => x))))
  : Gamma ⊢ M = M' ⦂ A.
Proof.
  rewrite equality_iff_NbE_alpha with (M_TYPING := T) (M_TYPING' := T').
  eapply sem_normal_injective with (T := NbE_preservesTyping Gamma M A T) (T' := NbE_preservesTyping Gamma M' A T').
  - apply NbE_typNf.
  - apply NbE_typNf.
  - eapply sem_rel_trans.
    + apply sem_rel_sym. eapply sem_equality; [apply NbE_sound | apply sem_reflected_env_related].
    + eapply sem_rel_trans; [exact REL | ].
      eapply sem_equality; [apply NbE_sound | apply sem_reflected_env_related].
Qed.

Lemma equality_subst_free (Gamma : ctx L) (Gamma' : ctx L) (s : subst L) (M : trm L) (M' : trm L) (A : typ L)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  (TYPED : forall x : name, forall A' : typ L, (is_free_in x M = true \/ is_free_in x M' = true) -> Lookup x A' Gamma -> Typing Gamma' (s x) A')
  : Gamma' ⊢ subst_trm s M = subst_trm s M' ⦂ A.
Proof.
  obtain ([T] & [T']) with EQUAL by equality_typing.
  assert (TS : forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Typing Gamma' (s x) A').
  { intros x A' FREE LOOKUP. apply TYPED; [now left | exact LOOKUP]. }
  assert (TS' : forall x : name, forall A' : typ L, is_free_in x M' = true -> Lookup x A' Gamma -> Typing Gamma' (s x) A').
  { intros x A' FREE LOOKUP. apply TYPED; [now right | exact LOOKUP]. }
  obtain U with TS T by TypingSubst_preserves_Typing'.
  obtain U' with TS' T' by TypingSubst_preserves_Typing'.
  set (sigma := sem_reflected_env Gamma' (fun x : name => x)).
  assert (SIGMA : sem_env_rel sigma sigma) by now apply sem_reflected_env_related.
  set (rho := fun x : name => fun A' : typ L => fun LOOKUP : Lookup x A' Gamma => match Bool.bool_dec (is_free_in x M || is_free_in x M') true with left FREE => sem_denote (TYPED x A' (proj1 (orb_true_iff _ _) FREE) LOOKUP) sigma | right _ => sem_reflect A' (fun _ : nat => Var_trm x) end).
  assert (ENV : sem_env_rel rho rho).
  { intros x A' LOOKUP LOOKUP'. unfold rho. destruct (Bool.bool_dec (is_free_in x M || is_free_in x M') true) as [FREE | NOT_FREE].
    - rewrite sem_denote_proof with (T := TYPED x A' (proj1 (orb_true_iff _ _) FREE) LOOKUP') (T' := TYPED x A' (proj1 (orb_true_iff _ _) FREE) LOOKUP).
      apply sem_denote_related. exact SIGMA.
    - apply sem_reflect_rel. reflexivity.
  }
  assert (MATCH : forall x : name, forall A' : typ L, forall LOOKUP : Lookup x A' Gamma, forall TX : Typing Gamma' (s x) A', (is_free_in x M = true \/ is_free_in x M' = true) -> sem_rel A' (rho x A' LOOKUP) (sem_denote TX sigma)).
  { intros x A' LOOKUP TX FREE. unfold rho. destruct (Bool.bool_dec (is_free_in x M || is_free_in x M') true) as [FREE' | NOT_FREE].
    - rewrite sem_denote_proof with (T := TX) (T' := TYPED x A' (proj1 (orb_true_iff _ _) FREE') LOOKUP).
      apply sem_denote_related. exact SIGMA.
    - exfalso. apply NOT_FREE. now rewrite orb_true_iff.
  }
  apply sem_equality_complete with (T := U) (T' := U').
  eapply sem_rel_trans with (v' := sem_denote T rho).
  - apply sem_rel_sym. apply sem_denote_subst with (TS := TS); [exact SIGMA | ].
    intros x A' FREE LOOKUP TX. apply MATCH. now left.
  - eapply sem_rel_trans with (v' := sem_denote T' rho).
    + eapply sem_equality; [exact EQUAL | exact ENV].
    + apply sem_denote_subst with (TS := TS'); [exact SIGMA | ].
      intros x A' FREE LOOKUP TX. apply MATCH. now right.
Qed.

Corollary equality_subst (Gamma : ctx L) (Gamma' : ctx L) (s : subst L) (M : trm L) (M' : trm L) (A : typ L)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  (TYPED : TypingSubst Gamma' s Gamma)
  : Gamma' ⊢ subst_trm s M = subst_trm s M' ⦂ A.
Proof.
  eapply equality_subst_free; [exact EQUAL | ]. intros x A' FREE LOOKUP. now apply TYPED.
Qed.

Definition context_subst (Psi : ctx L) (us : list (trm L)) : subst L :=
  let bindings := combine (map fst Psi) us in
  fun x : name => maybe (Var_trm x) id (L.lookup x bindings).

Corollary context_subst_cons (Psi : ctx L) (us : list (trm L)) (x : name) (A : typ L) (u : trm L) (x' : name)
  : context_subst ((x, A) :: Psi) (u :: us) x' = cons_subst x u (context_subst Psi us) x'.
Proof.
  unfold context_subst, cons_subst. simpl. destruct (B.decide (x' = x)); reflexivity.
Qed.

Corollary context_subst_head (Psi : ctx L) (us : list (trm L)) (x : name) (A : typ L) (u : trm L)
  : context_subst ((x, A) :: Psi) (u :: us) x = u.
Proof.
  rewrite context_subst_cons. unfold cons_subst. destruct (B.decide (x = x)); congruence.
Qed.

Lemma context_subst_variables (Psi : ctx L) (us : list (trm L))
  (NO_DUP : NoDup (map fst Psi))
  (LEN : length Psi = length us)
  : map (context_subst Psi us) (map fst Psi) = us.
Proof.
  revert us NO_DUP LEN. induction Psi as [ | [x A] Psi IH]; intros [ | u us] NO_DUP LEN; simpl in LEN; try discriminate.
  - reflexivity.
  - simpl in NO_DUP. rewrite NoDup_cons_iff in NO_DUP. destruct NO_DUP as (NOT_IN & NO_DUP).
    change (context_subst ((x, A) :: Psi) (u :: us) x :: map (context_subst ((x, A) :: Psi) (u :: us)) (map fst Psi) = u :: us).
    rewrite context_subst_head. f_equal.
    transitivity (map (context_subst Psi us) (map fst Psi)).
    + apply map_ext_in. intros x' IN. rewrite context_subst_cons. unfold cons_subst.
      destruct (B.decide (x' = x)) as [EQ | NE]; [ | reflexivity]. subst x'. contradiction.
    + apply IH; [exact NO_DUP | lia].
Qed.

Lemma context_subst_typed (Gamma : ctx L) (Psi : ctx L) (us : list (trm L))
  (ARGUMENTS : Forall2 (fun p : name * typ L => fun u : trm L => inhabited (Typing Gamma u (snd p))) Psi us)
  : TypingSubst Gamma (context_subst Psi us) Psi.
Proof.
  intros x A LOOKUP. apply Typing_retraction.
  revert x A LOOKUP. induction ARGUMENTS as [ | [x' A'] u Psi us ARGUMENT ARGUMENTS IH]; intros x A LOOKUP.
  - inv LOOKUP.
  - obtain SOURCE with LOOKUP by Lookup_to_LookupProp. simpl in SOURCE.
    rewrite context_subst_cons. unfold cons_subst.
    destruct (B.decide (x = x')) as [EQ | NE].
    + subst x'. subst A'. exact ARGUMENT.
    + apply IH. now apply LookupProp_to_Lookup.
Defined.

Lemma _lams_lookup_shadow (Gamma : ctx L) (x : name) (A : typ L)
  (LOOKUP : Lookup x A Gamma)
  : le_ctx Gamma ((x, A) :: Gamma).
Proof.
  intros x' A' LOOKUP'. destruct (B.decide (x' = x)) as [EQ | NE].
  - subst x'. obtain EQ with LOOKUP LOOKUP' by Lookup_unique. subst A'. econs 1; reflexivity.
  - econs 2; [now apply Name.ne_iff | exact LOOKUP'].
Defined.

Lemma lams_typing_lookups (Gamma : ctx L) (Psi : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (LOOKUPS : forall x : name, forall A' : typ L, In (x, A') Psi -> Lookup x A' Gamma)
  : Typing Gamma (lams Psi M) (arrows (map snd Psi) A).
Proof.
  revert LOOKUPS. induction Psi as [ | [x A'] Psi IH]; intros LOOKUPS; simpl.
  - exact TYPING.
  - econs 3. eapply Typing_weakening.
    + apply IH. intros x' A'' IN. apply LOOKUPS. now right.
    + apply _lams_lookup_shadow. apply LOOKUPS. now left.
Defined.

Lemma lams_beta_variables (Gamma : ctx L) (Psi : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (LOOKUPS : forall x : name, forall A' : typ L, In (x, A') Psi -> Lookup x A' Gamma)
  : Gamma ⊢ apps (lams Psi M) (map Var_trm (map fst Psi)) = M ⦂ A.
Proof.
  revert LOOKUPS. induction Psi as [ | [x A'] Psi IH]; intros LOOKUPS; simpl.
  - econs 1. exact TYPING.
  - assert (LOOKUPS' : forall x' : name, forall A'' : typ L, In (x', A'') Psi -> Lookup x' A'' Gamma).
    { intros x' A'' IN. apply LOOKUPS. now right. }
    assert (LOOKUP : Lookup x A' Gamma).
    { apply LOOKUPS. now left. }
    obtain BODY with TYPING LOOKUPS' by lams_typing_lookups.
    assert (BETA : Gamma ⊢ App_trm (Lam_trm x A' (lams Psi M)) (Var_trm x) = lams Psi M ⦂ arrows (map snd Psi) A).
    { eapply equality_transitive.
      - eapply equality_beta.
        + eapply Typing_weakening; [exact BODY | ]. now apply _lams_lookup_shadow.
        + econs 1. exact LOOKUP.
      - apply equality_symmetric. eapply alpha_equiv_equality; [exact BODY | ].
        symmetry. apply alpha_equiv_one_subst_self.
    }
    eapply equality_transitive.
    + eapply spine_typing_head_congr; [ | exact BETA]. now apply spine_typing_variables.
    + now apply IH.
Qed.

Corollary subst_apps (s : subst L) (M : trm L) (us : list (trm L))
  : subst_trm s (apps M us) = apps (subst_trm s M) (map (subst_trm s) us).
Proof.
  revert M. induction us as [ | u us IH]; intros M; simpl; [reflexivity | now rewrite IH].
Qed.

Lemma typing_free_names (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : forall x : name, is_free_in x M = true -> In x (map fst Gamma).
Proof.
  intros x FREE. obtain (A' & [LOOKUP]) with TYPING FREE by typing_free_lookup.
  now apply lookup_name_in with (A := A').
Qed.

Lemma context_arguments_spine (Gamma : ctx L) (Psi : ctx L) (us : list (trm L)) (A : typ L)
  (ARGUMENTS : Forall2 (fun p : name * typ L => fun u : trm L => inhabited (Typing Gamma u (snd p))) Psi us)
  : inhabited (spine_typing Gamma (arrows (map snd Psi) A) us A).
Proof.
  induction ARGUMENTS as [ | [x A'] u Psi us [ARGUMENT] ARGUMENTS [IH]]; simpl.
  - econs. econs.
  - econs. econs; [exact ARGUMENT | exact IH].
Qed.

Lemma lams_beta (Gamma : ctx L) (Psi : ctx L) (M : trm L) (A : typ L) (us : list (trm L))
  (NO_DUP : NoDup (map fst Psi))
  (TYPING : Typing Psi M A)
  (ARGUMENTS : Forall2 (fun p : name * typ L => fun u : trm L => inhabited (Typing Gamma u (snd p))) Psi us)
  : Gamma ⊢ apps (lams Psi M) us = subst_trm (context_subst Psi us) M ⦂ A.
Proof.
  assert (LEN : length Psi = length us).
  { eapply Forall2_length. exact ARGUMENTS. }
  assert (LOOKUPS : forall x : name, forall A' : typ L, In (x, A') Psi -> Lookup x A' Psi).
  { intros x A' IN. apply LookupProp_to_Lookup.
    rewrite LookupProp_nodup by exact NO_DUP. exact IN.
  }
  obtain FORMAL with TYPING LOOKUPS by lams_beta_variables.
  obtain SUBST_TYPED with ARGUMENTS by context_subst_typed.
  obtain EQUAL with FORMAL SUBST_TYPED by equality_subst.
  rewrite subst_apps, map_map in EQUAL.
  change (Gamma ⊢ apps (subst_trm (context_subst Psi us) (lams Psi M)) (map (context_subst Psi us) (map fst Psi)) = subst_trm (context_subst Psi us) M ⦂ A) in EQUAL.
  rewrite context_subst_variables in EQUAL by assumption.
  obtain CLOSED_TYPED with NO_DUP TYPING by lams_closed_typing.
  assert (HEAD_TYPED : Typing Gamma (lams Psi M) (arrows (map snd Psi) A)).
  { eapply Typing_weakening; [exact CLOSED_TYPED | ]. intros x A' LOOKUP. inv LOOKUP. }
  assert (CLOSED : forall x : name, is_free_in x (lams Psi M) = false).
  { apply lams_closed. now apply typing_free_names with (A := A). }
  assert (SUBST_CLOSED : subst_trm (context_subst Psi us) (lams Psi M) = subst_trm nil_subst (lams Psi M)).
  { apply equiv_subst_implies_subst_same. intros x FREE. rewrite CLOSED in FREE. discriminate. }
  obtain [SPINE] with ARGUMENTS by context_arguments_spine.
  eapply equality_transitive; [ | exact EQUAL].
  eapply spine_typing_head_congr; [exact SPINE | ].
  eapply alpha_equiv_equality; [exact HEAD_TYPED | ].
  rewrite SUBST_CLOSED. apply alpha_equiv_nil_subst.
Qed.

Variant apps_typing (Gamma : ctx L) (M : trm L) (Ms : list (trm L)) (A : typ L) : Prop :=
  | apps_typing_intro (A' : typ L)
    (HEAD : Typing Gamma M A')
    (ARGUMENTS : spine_typing Gamma A' Ms A).

Lemma typing_apps (Gamma : ctx L) (M : trm L) (Ms : list (trm L)) (A : typ L)
  (TYPING : Typing Gamma (apps M Ms) A)
  : apps_typing Gamma M Ms A.
Proof.
  revert M TYPING. induction Ms as [ | M' Ms IH]; intros M TYPING; simpl in TYPING.
  - econs; [exact TYPING | econs].
  - obtain [A' HEAD ARGUMENTS] with TYPING by IH.
    obtain (A'' & FUNCTION & ARGUMENT) with HEAD by Typing_encode.
    econs; [exact FUNCTION | ]. now econs.
Qed.

Lemma lams_equality_iff (Psi : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (NO_DUP : NoDup (map fst Psi))
  (TYPING : Typing Psi M A)
  (TYPING' : Typing Psi M' A)
  : ([] ⊢ lams Psi M = lams Psi M' ⦂ arrows (map snd Psi) A) <-> (Psi ⊢ M = M' ⦂ A).
Proof.
  split.
  - intros EQUAL.
    assert (LOOKUPS : forall x : name, forall A' : typ L, In (x, A') Psi -> Lookup x A' Psi).
    { intros x A' IN. apply LookupProp_to_Lookup.
      rewrite LookupProp_nodup by exact NO_DUP. exact IN.
    }
    obtain BETA with TYPING LOOKUPS by lams_beta_variables.
    obtain BETA' with TYPING' LOOKUPS by lams_beta_variables.
    eapply equality_transitive.
    + apply equality_symmetric. exact BETA.
    + eapply equality_transitive; [ | exact BETA'].
      eapply spine_typing_head_congr.
      * now apply spine_typing_variables.
      * eapply equality_weakening; [exact EQUAL | ]. intros x A' LOOKUP. inv LOOKUP.
  - intros EQUAL. now apply lams_closed_equality.
Qed.

End SPINE_APPLICATION.

Section META_LANGUAGE.

Context {L : language}.

#[local] Abbreviation meta_context_data := (meta_context_data (L := L)).

Definition meta : Set :=
  nat * (meta_context_data * typ L).

Definition meta_context (X : meta) : ctx L :=
  proj1_sig (fst (snd X)).

Definition meta_index : meta -> nat :=
  fst.

Definition reindex_meta (n : nat) (X : meta) : meta :=
  (n, snd X).

Definition meta_type (X : meta) : typ L :=
  snd (snd X).

Definition meta_signature (X : meta) : typ L :=
  arrows (map snd (meta_context X)) (meta_type X).

Definition closed_meta (n : nat) (A : typ L) : meta :=
  (n, (empty_meta_context, A)).

Corollary meta_context_nodup (X : meta)
  : NoDup (map fst (meta_context X)).
Proof.
  apply meta_context_data_nodup.
Qed.

Variant symbol : Type@{Set_u} :=
  | external (c : L.(constants))
  | flexible (X : meta).

Lemma _meta_index_false (X : meta) (X' : meta)
  (DIFFERENT : Nat.eqb (fst X) (fst X') = false)
  : X ≠ X'.
Proof.
  intros ->. rewrite Nat.eqb_refl in DIFFERENT. discriminate.
Qed.

#[global]
Instance meta_hasEqDec
  : hasEqDec meta.
Proof.
  intros X X'. destruct (Nat.eqb (fst X) (fst X')) eqn: INDEX.
  - exact (pair_hasEqdec nat_hasEqDec (pair_hasEqdec meta_context_data_hasEqDec typ_hasEqDec) X X').
  - right. now apply _meta_index_false.
Defined.

#[global]
Instance symbol_hasEqDec : hasEqDec symbol.
Proof.
  pose proof (StlcLang.constants_hasEqDec (language := L)) as EQ_CON. red in EQ_CON.
  pose proof meta_hasEqDec as EQ_META. red in EQ_META.
  red. decide equality.
Defined.

Definition extended_language : language :=
  {|
    StlcLang.basic_types := L.(basic_types);
    StlcLang.constants := symbol;
    StlcLang.signature := fun c =>
      match c with
      | external c => L.(signature) c
      | flexible X => meta_signature X
      end;
    StlcLang.basic_types_hasEqDec := L.(StlcLang.basic_types_hasEqDec);
    StlcLang.constants_hasEqDec := symbol_hasEqDec;
  |}.

Fixpoint embed (M : trm L) : trm extended_language :=
  match M with
  | Var_trm x => Var_trm x
  | App_trm M M' => App_trm (embed M) (embed M')
  | Lam_trm x A M => @Lam_trm extended_language x A (embed M)
  | Con_trm c => @Con_trm extended_language (external c)
  end.

Definition assignment : Type@{Set_u} :=
  meta -> trm extended_language.

Definition identity_assignment : assignment :=
  fun X => apps (@Con_trm extended_language (flexible X)) (map Var_trm (map fst (meta_context X))).

(** Internal insertion of closed images for the solver and assignment algebra.
    The public instantiate operation below implements contextual substitution. *)

Fixpoint _instantiate_closed (sigma : assignment) (M : trm extended_language) : trm extended_language :=
  match M with
  | Var_trm x => Var_trm x
  | App_trm M M' => App_trm (_instantiate_closed sigma M) (_instantiate_closed sigma M')
  | Lam_trm x A M => Lam_trm x A (_instantiate_closed sigma M)
  | Con_trm (external c) => @Con_trm extended_language (external c)
  | Con_trm (flexible X) => @lams extended_language (meta_context X) (sigma X)
  end.

Definition assignment_compose (sigma : assignment) (sigma' : assignment) : assignment :=
  fun X => _instantiate_closed sigma (sigma' X).

Definition assignment_typed (sigma : assignment) : Type :=
  forall X : meta, @Typing extended_language (meta_context X) (sigma X) (meta_type X).

Fixpoint metas (M : trm extended_language) : list meta :=
  match M with
  | Var_trm _ => []
  | App_trm M M' => metas M ++ metas M'
  | Lam_trm _ _ M => metas M
  | Con_trm (external _) => []
  | Con_trm (flexible X) => [X]
  end.

Corollary _instantiate_closed_lams (sigma : assignment) (Psi : ctx extended_language) (M : trm extended_language)
  : _instantiate_closed sigma (lams Psi M) = lams Psi (_instantiate_closed sigma M).
Proof.
  induction Psi as [ | [x A] Psi IH]; simpl; congruence.
Qed.

Corollary _instantiate_closed_compose (sigma : assignment) (sigma' : assignment) (M : trm extended_language)
  : _instantiate_closed (assignment_compose sigma sigma') M = _instantiate_closed sigma (_instantiate_closed sigma' M).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl; try congruence.
  rewrite _instantiate_closed_lams. reflexivity.
Qed.

Lemma _instantiate_closed_ext (sigma : assignment) (sigma' : assignment) (M : trm extended_language)
  (AGREE : forall X : meta, In X (metas M) -> sigma X = sigma' X)
  : _instantiate_closed sigma M = _instantiate_closed sigma' M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl in *.
  - reflexivity.
  - f_equal.
    + apply IH. intros X IN. apply AGREE. apply in_or_app. now left.
    + apply IH'. intros X IN. apply AGREE. apply in_or_app. now right.
  - f_equal. apply IH. exact AGREE.
  - reflexivity.
  - f_equal. apply AGREE. now left.
Qed.

Corollary _instantiate_closed_embed (sigma : assignment) (M : trm L)
  : _instantiate_closed sigma (embed M) = embed M.
Proof.
  induction M; simpl; try reflexivity; congruence.
Qed.

Lemma embed_lookup (Gamma : ctx L) (x : name) (A : typ L)
  (LOOKUP : Lookup x A Gamma)
  : @Lookup extended_language x A Gamma.
Proof.
  induction LOOKUP.
  - exact (@Lookup_Z extended_language x A Gamma x' ty' x_eq ty_eq).
  - exact (@Lookup_S extended_language x A Gamma x' ty' x_ne IHLOOKUP).
Defined.

Lemma embed_typing (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : @Typing extended_language Gamma (embed M) A.
Proof.
  induction TYPING; simpl.
  - econs 1. apply embed_lookup. exact LOOKUP.
  - econs 2; eassumption.
  - exact (@Lam_typ extended_language Gamma y (embed e1) ty1 ty2 IHTYPING).
  - exact (@Con_typ extended_language Gamma (external c)).
Defined.

Lemma _instantiate_closed_typing (sigma : assignment) (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  : Typing Gamma (_instantiate_closed sigma M) A.
Proof.
  induction TYPING; simpl.
  - econs 1. exact LOOKUP.
  - econs 2; eassumption.
  - exact (@Lam_typ extended_language Gamma y (_instantiate_closed sigma e1) ty1 ty2 IHTYPING).
  - destruct c as [c | X]; simpl.
    + exact (@Con_typ extended_language Gamma (external c)).
    + eapply Typing_weakening.
      * exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)).
      * intros x A LOOKUP. inv LOOKUP.
Defined.

Corollary identity_assignment_typed
  : assignment_typed identity_assignment.
Proof.
  intros X. unfold identity_assignment.
  eapply spine_typing_apps.
  - eapply @spine_typing_variables with (L := extended_language) (Psi := meta_context X). intros x A IN.
    apply LookupProp_to_Lookup. exact (proj2 (@LookupProp_nodup extended_language (meta_context X) x A (meta_context_nodup X)) IN).
  - exact (@Con_typ extended_language (meta_context X) (flexible X)).
Defined.

Corollary assignment_compose_typed (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  : assignment_typed (assignment_compose sigma sigma').
Proof.
  intros X. apply _instantiate_closed_typing; [exact TYPED | apply TYPED'].
Defined.

Lemma assignment_typed_closed (sigma : assignment)
  (TYPED : assignment_typed sigma)
  : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false.
Proof.
  intros X x. rewrite <- not_true_iff_false. intros FREE.
  assert (TYPING : Typing [] (@lams extended_language (meta_context X) (sigma X)) (meta_signature X)).
  { exact (@lams_closed_typing extended_language (meta_context X) (sigma X) (meta_type X) (meta_context_nodup X) (TYPED X)). }
  obtain (A & [LOOKUP]) with TYPING FREE by typing_free_lookup. inv LOOKUP.
Qed.

Lemma _instantiate_closed_free (sigma : assignment) (M : trm extended_language)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : forall x : name, is_free_in x (_instantiate_closed sigma M) = is_free_in x M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros x'; simpl.
  - reflexivity.
  - rewrite IH, IH'. reflexivity.
  - rewrite IH. reflexivity.
  - reflexivity.
  - apply CLOSED.
Qed.

Lemma closed_FVs (M : trm extended_language)
  (CLOSED : forall x : name, is_free_in x M = false)
  : FVs M = [].
Proof.
  destruct (FVs M) as [ | x xs] eqn: FREE; [reflexivity | ].
  assert (IN : In x (FVs M)) by now rewrite FREE; left.
  rewrite <- is_free_in_iff in IN. rewrite CLOSED in IN. discriminate.
Qed.

Lemma _instantiate_closed_FVs (sigma : assignment) (M : trm extended_language)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : FVs (_instantiate_closed sigma M) = FVs M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl.
  - reflexivity.
  - rewrite IH, IH'. reflexivity.
  - rewrite IH. reflexivity.
  - reflexivity.
  - apply closed_FVs. apply CLOSED.
Qed.

Lemma _instantiate_closed_chi (sigma : assignment) (s : subst extended_language) (M : trm extended_language)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : chi (fun x => _instantiate_closed sigma (s x)) (_instantiate_closed sigma M) = chi s M.
Proof.
  unfold chi. rewrite _instantiate_closed_FVs by exact CLOSED.
  f_equal. f_equal. apply f_equal with (f := @concat name). apply map_ext. intros x. apply _instantiate_closed_FVs. exact CLOSED.
Qed.

Corollary subst_closed (s : subst extended_language) (M : trm extended_language)
  (CLOSED : forall x : name, is_free_in x M = false)
  : subst_trm s M = subst_trm nil_subst M.
Proof.
  apply equiv_subst_implies_subst_same. intros x FREE. rewrite CLOSED in FREE. discriminate.
Qed.

Lemma _instantiate_closed_subst (sigma : assignment) (s : subst extended_language) (M : trm extended_language)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : alpha_equiv (_instantiate_closed sigma (subst_trm s M)) (subst_trm (fun x => _instantiate_closed sigma (s x)) (_instantiate_closed sigma M)).
Proof.
  revert s. induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros s.
  - reflexivity.
  - simpl. apply alpha_equiv_App; [apply IH | apply IH'].
  - simpl. rewrite _instantiate_closed_chi with (M := Lam_trm x A M) by exact CLOSED.
    apply alpha_equiv_Lam_same.
    transitivity (subst_trm (fun x' => _instantiate_closed sigma (cons_subst x (Var_trm (chi s (Lam_trm x A M))) s x')) (_instantiate_closed sigma M)).
    + apply IH.
    + apply alpha_equiv_subst_ext. intros x' FREE. unfold cons_subst.
      destruct (B.decide (x' = x)); reflexivity.
  - reflexivity.
  - simpl. rewrite subst_closed by apply CLOSED. apply alpha_equiv_nil_subst.
Qed.

Lemma _instantiate_closed_one_subst (sigma : assignment) (x : name) (M : trm extended_language) (M' : trm extended_language)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : alpha_equiv (_instantiate_closed sigma (subst_trm (one_subst x M) M')) (subst_trm (one_subst x (_instantiate_closed sigma M)) (_instantiate_closed sigma M')).
Proof.
  transitivity (subst_trm (fun x' => _instantiate_closed sigma (one_subst x M x')) (_instantiate_closed sigma M')).
  - apply _instantiate_closed_subst. exact CLOSED.
  - apply alpha_equiv_subst_ext. intros x' FREE. unfold one_subst, cons_subst, nil_subst.
    destruct (B.decide (x' = x)); reflexivity.
Qed.

Lemma _instantiate_closed_alpha (sigma : assignment) (M : trm extended_language) (M' : trm extended_language)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (ALPHA : alpha_equiv M M')
  : alpha_equiv (_instantiate_closed sigma M) (_instantiate_closed sigma M').
Proof.
  transitivity (_instantiate_closed sigma (subst_trm nil_subst M)).
  - transitivity (subst_trm nil_subst (_instantiate_closed sigma M)).
    + apply alpha_equiv_nil_subst.
    + symmetry. apply _instantiate_closed_subst. exact CLOSED.
  - unfold alpha_equiv in ALPHA. rewrite ALPHA.
    transitivity (subst_trm nil_subst (_instantiate_closed sigma M')).
    + apply _instantiate_closed_subst. exact CLOSED.
    + symmetry. apply alpha_equiv_nil_subst.
Qed.

Lemma equality_alpha_endpoints (Gamma : ctx extended_language) (M : trm extended_language) (M' : trm extended_language) (M'' : trm extended_language) (M''' : trm extended_language) (A : typ extended_language)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  (ALPHA : alpha_equiv M M'')
  (ALPHA' : alpha_equiv M' M''')
  : Gamma ⊢ M'' = M''' ⦂ A.
Proof.
  obtain ([TYPING] & [TYPING']) with EQUAL by equality_typing.
  eapply equality_transitive.
  - apply equality_symmetric. apply alpha_equiv_equality; [exact TYPING | exact ALPHA].
  - eapply equality_transitive; [exact EQUAL | ].
    apply alpha_equiv_equality; [exact TYPING' | exact ALPHA'].
Qed.

Lemma _instantiate_closed_equality (sigma : assignment) (Gamma : ctx extended_language) (M : trm extended_language) (M' : trm extended_language) (A : typ extended_language)
  (TYPED : assignment_typed sigma)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma M' ⦂ A.
Proof.
  pose proof (assignment_typed_closed sigma TYPED) as CLOSED.
  induction EQUAL.
  - apply equality_refl. apply _instantiate_closed_typing; assumption.
  - apply equality_symmetric. exact IHEQUAL.
  - eapply equality_transitive; eassumption.
  - simpl. eapply equality_App; eassumption.
  - simpl. eapply @equality_Lam with (L := extended_language) (x := x).
    + change (is_free_in x (_instantiate_closed sigma (Lam_trm y A M)) = false).
      rewrite _instantiate_closed_free by exact CLOSED. exact NOT_FV1.
    + change (is_free_in x (_instantiate_closed sigma (Lam_trm y' A M')) = false).
      rewrite _instantiate_closed_free by exact CLOSED. exact NOT_FV2.
    + eapply equality_alpha_endpoints; [exact IHEQUAL | | ].
      * apply _instantiate_closed_one_subst. exact CLOSED.
      * apply _instantiate_closed_one_subst. exact CLOSED.
  - simpl. eapply equality_alpha_endpoints.
    + eapply @equality_beta with (L := extended_language); apply _instantiate_closed_typing; eassumption.
    + reflexivity.
    + symmetry. apply _instantiate_closed_one_subst. exact CLOSED.
  - simpl. apply @equality_eta with (L := extended_language).
    + rewrite _instantiate_closed_free by exact CLOSED. exact NOT_FV.
    + apply _instantiate_closed_typing; assumption.
Qed.

Corollary _instantiate_closed_apps (sigma : assignment) (M : trm extended_language) (Ms : list (trm extended_language))
  : _instantiate_closed sigma (apps M Ms) = apps (_instantiate_closed sigma M) (map (_instantiate_closed sigma) Ms).
Proof.
  revert M. induction Ms as [ | M' Ms IH]; intros M; simpl; [reflexivity | now rewrite IH].
Qed.

Lemma _instantiate_closed_identity (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ _instantiate_closed identity_assignment M = M ⦂ A.
Proof.
  induction TYPING; simpl.
  - apply equality_refl. now econs 1.
  - eapply equality_App; eassumption.
  - eapply @equality_Lam_same with (L := extended_language). exact IHTYPING.
  - destruct c as [c | X]; simpl.
    + apply equality_refl. exact (@Con_typ extended_language Gamma (external c)).
    + unfold identity_assignment. eapply @lams_eta with (L := extended_language).
      * apply meta_context_nodup.
      * reflexivity.
      * exact (@Con_typ extended_language Gamma (flexible X)).
Qed.

Fixpoint unembed (M : trm extended_language) : option (trm L) :=
  match M with
  | Var_trm x => Some (Var_trm x)
  | App_trm M M' =>
    liftM2 (@App_trm L) (unembed M) (unembed M')
  | Lam_trm x A M => option_map (@Lam_trm L x A) (unembed M)
  | Con_trm (external c) => Some (Con_trm c)
  | Con_trm (flexible _) => None
  end.

Lemma unembed_embed (M : trm L)
  : unembed (embed M) = Some M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | c]; simpl.
  - reflexivity.
  - rewrite IH, IH'. reflexivity.
  - rewrite IH. reflexivity.
  - reflexivity.
Qed.

Lemma embed_unembed (M : trm extended_language)
  : forall M' : trm L, unembed M = Some M' -> embed M' = M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros M'' OBS; simpl in OBS.
  - inv OBS. reflexivity.
  - destruct (unembed M) as [M''' | ] eqn: OBS1; [ | discriminate].
    destruct (unembed M') as [M'''' | ] eqn: OBS2; [ | discriminate].
    inv OBS. simpl. f_equal; [now apply IH | now apply IH'].
  - destruct (unembed M) as [M''' | ] eqn: OBS1; [ | discriminate].
    inv OBS. simpl. f_equal. now apply IH.
  - inv OBS. reflexivity.
  - discriminate.
Qed.

Lemma unembed_complete (M : trm extended_language)
  (GROUND : metas M = [])
  : exists M' : trm L, unembed M = Some M'.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl in *.
  - now exists (Var_trm x).
  - obtain (GROUND1 & GROUND2) with GROUND by app_eq_nil.
    obtain (M'' & OBS) with GROUND1 by IH.
    obtain (M''' & OBS') with GROUND2 by IH'.
    rewrite OBS, OBS'. now exists (App_trm M'' M''').
  - obtain (M' & OBS) with GROUND by IH. rewrite OBS. now exists (@Lam_trm L x A M').
  - now exists (Con_trm c).
  - discriminate.
Qed.

Lemma embed_metas (M : trm L)
  : metas (embed M) = [].
Proof.
  induction M as [x | M IH M' IH' | x A M IH | c]; simpl.
  - reflexivity.
  - rewrite IH, IH'. reflexivity.
  - exact IH.
  - reflexivity.
Qed.

Corollary unembed_ground (M : trm extended_language) (M' : trm L)
  (OBS : unembed M = Some M')
  : metas M = [].
Proof.
  obtain EQ with OBS by embed_unembed. rewrite <- EQ. apply embed_metas.
Qed.

Lemma unembed_lookup (Gamma : ctx extended_language) (x : name) (A : typ extended_language)
  (LOOKUP : Lookup x A Gamma)
  : @Lookup L x A Gamma.
Proof.
  induction LOOKUP.
  - exact (@Lookup_Z L x A Gamma x' ty' x_eq ty_eq).
  - exact (@Lookup_S L x A Gamma x' ty' x_ne IHLOOKUP).
Defined.

Lemma unembed_typing (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPING : Typing Gamma M A)
  : forall M' : trm L, unembed M = Some M' -> @Typing L Gamma M' A.
Proof.
  induction TYPING; intros M' OBS; simpl in OBS.
  - inv OBS. econs 1. apply unembed_lookup. exact LOOKUP.
  - destruct (unembed e1) as [M | ] eqn: OBS1; [ | discriminate].
    destruct (unembed e2) as [M'' | ] eqn: OBS2; [ | discriminate].
    inv OBS. econs 2; [now apply IHTYPING1 | now apply IHTYPING2].
  - destruct (unembed e1) as [M | ] eqn: OBS1; [ | discriminate].
    inv OBS. eapply @Lam_typ with (L := L). now apply IHTYPING.
  - destruct c as [c | X]; [ | discriminate]. inv OBS. exact (@Con_typ L Gamma c).
Defined.

Corollary embed_injective (M : trm L) (M' : trm L)
  (EQ : embed M = embed M')
  : M = M'.
Proof.
  apply f_equal with (f := unembed) in EQ. rewrite unembed_embed, unembed_embed in EQ. congruence.
Qed.

Corollary embed_FVs (M : trm L)
  : FVs (embed M) = FVs M.
Proof.
  induction M; simpl; congruence.
Qed.

Corollary embed_free (M : trm L) (x : name)
  : is_free_in x (embed M) = is_free_in x M.
Proof.
  induction M; simpl; congruence.
Qed.

Lemma embed_chi (s : subst L) (M : trm L)
  : chi (fun x => embed (s x)) (embed M) = chi s M.
Proof.
  unfold chi. rewrite embed_FVs.
  f_equal. f_equal. apply f_equal with (f := @concat name). apply map_ext. intros x. apply embed_FVs.
Qed.

Lemma embed_subst (s : subst L) (M : trm L)
  : embed (subst_trm s M) = subst_trm (fun x => embed (s x)) (embed M).
Proof.
  revert s. induction M as [x | M IH M' IH' | x A M IH | c]; intros s.
  - reflexivity.
  - simpl. rewrite IH, IH'. reflexivity.
  - simpl. rewrite embed_chi with (M := Lam_trm x A M).
    f_equal. rewrite IH. apply equiv_subst_implies_subst_same. intros x' FREE. unfold cons_subst.
    destruct (B.decide (x' = x)); reflexivity.
  - reflexivity.
Qed.

Corollary embed_subst_nil (M : trm L)
  : embed (subst_trm nil_subst M) = subst_trm nil_subst (embed M).
Proof.
  apply embed_subst.
Qed.

Lemma embed_alpha_iff (M : trm L) (M' : trm L)
  : alpha_equiv (embed M) (embed M') <-> alpha_equiv M M'.
Proof.
  unfold alpha_equiv. rewrite <- embed_subst_nil, <- embed_subst_nil. split.
  - intros EQ. now apply embed_injective.
  - intros EQ. now rewrite EQ.
Qed.

Lemma metas_subst_vars (M : trm extended_language) (s : subst extended_language)
  (VARS : forall x : name, exists x' : name, s x = Var_trm x')
  : metas (subst_trm s M) = metas M.
Proof.
  revert s VARS. induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros s VARS; simpl.
  - pose proof (VARS x) as (x' & EQ). rewrite EQ. reflexivity.
  - rewrite IH, IH' by exact VARS. reflexivity.
  - apply IH. intros x'. unfold cons_subst. destruct (B.decide (x' = x)).
    + eexists. reflexivity.
    + apply VARS.
  - reflexivity.
  - reflexivity.
Qed.

Corollary metas_subst_nil (M : trm extended_language)
  : metas (subst_trm nil_subst M) = metas M.
Proof.
  apply metas_subst_vars. intros x. now exists x.
Qed.

Corollary metas_alpha (M : trm extended_language) (M' : trm extended_language)
  (ALPHA : alpha_equiv M M')
  : metas M = metas M'.
Proof.
  unfold alpha_equiv in ALPHA. rewrite <- metas_subst_nil with (M := M), <- metas_subst_nil with (M := M'). now rewrite ALPHA.
Qed.

Lemma unembed_alpha (M : trm extended_language) (M' : trm extended_language) (M'' : trm L)
  (OBS : unembed M = Some M'')
  (ALPHA : alpha_equiv M M')
  : exists M''' : trm L, unembed M' = Some M''' /\ alpha_equiv M'' M'''.
Proof.
  obtain GROUND with OBS by unembed_ground.
  rewrite metas_alpha with (M' := M') in GROUND by exact ALPHA.
  obtain (M''' & OBS') with GROUND by unembed_complete.
  exists M'''. split; [exact OBS' | ].
  rewrite <- embed_alpha_iff. rewrite embed_unembed with (M := M) by exact OBS.
  rewrite embed_unembed with (M := M') by exact OBS'. exact ALPHA.
Qed.

Lemma embed_typNe (Gamma : ctx L) (M : trm L) (A : typ L)
  (NORMAL : typNe Gamma M A)
  : @typNe extended_language Gamma (embed M) A
with embed_typNf (Gamma : ctx L) (M : trm L) (A : typ L)
  (NORMAL : typNf Gamma M A)
  : @typNf extended_language Gamma (embed M) A.
Proof.
  - destruct NORMAL as [x A LOOKUP | M M' A A' NORMAL NORMAL' | c A EQ]; simpl.
    + eapply typNe_Var. apply embed_lookup. exact LOOKUP.
    + eapply typNe_App.
      * eapply embed_typNe. exact NORMAL.
      * eapply embed_typNf. exact NORMAL'.
    + eapply typNe_Con. exact EQ.
  - destruct NORMAL as [M A NORMAL ZERO | x M A A' NORMAL]; simpl.
    + eapply typNf_of_typNe.
      * eapply embed_typNe. exact NORMAL.
      * exact ZERO.
    + eapply @typNf_Lam with (L := extended_language). eapply embed_typNf. exact NORMAL.
Qed.

Lemma NbE_embed_normal_alpha (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (NORMAL : typNf Gamma M A)
  : alpha_equiv (NbE (embed M) (embed_typing Gamma M A TYPING)) (embed M).
Proof.
  rewrite <- @typNf_equality_iff_alpha with (L := extended_language) (Gamma := Gamma) (A := A).
  - apply equality_symmetric. apply NbE_sound.
  - apply NbE_typNf.
  - apply embed_typNf. exact NORMAL.
Qed.

Lemma unembed_NbE_normal (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (NORMAL : typNf Gamma M A)
  : exists M' : trm L, unembed (NbE (embed M) (embed_typing Gamma M A TYPING)) = Some M' /\ alpha_equiv M' M.
Proof.
  pose proof (unembed_embed M) as OBS.
  obtain ALPHA with TYPING NORMAL by NbE_embed_normal_alpha.
  symmetry in ALPHA. obtain (M' & OBS' & ALPHA') with OBS ALPHA by unembed_alpha.
  exists M'. split; [exact OBS' | now symmetry].
Qed.

End META_LANGUAGE.

Scheme All for Forall2.

Section INSTANTIATION_SPEC.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Inductive Instantiates (sigma : assignment) : term -> term -> Prop :=
  | Instantiates_var (x : name)
    : Instantiates sigma (Var_trm x) (Var_trm x)
  | Instantiates_app (M : term) (M' : term) (N : term) (N' : term)
    (FUNCTION : Instantiates sigma M M')
    (ARGUMENT : Instantiates sigma N N')
    : Instantiates sigma (App_trm M N) (App_trm M' N')
  | Instantiates_lam (x : name) (A : term_type) (M : term) (M' : term)
    (BODY : Instantiates sigma M M')
    : Instantiates sigma (Lam_trm x A M) (Lam_trm x A M')
  | Instantiates_external (c : L.(constants))
    : Instantiates sigma (@Con_trm extended_language (external c)) (@Con_trm extended_language (external c))
  | Instantiates_flexible (X : meta)
    : Instantiates sigma (@Con_trm extended_language (flexible X)) (@lams extended_language (meta_context X) (sigma X))
  | Instantiates_spine (X : meta) (us : list term) (us' : list term)
    (LEN : length (meta_context X) = length us)
    (ARGUMENTS : Forall2 (Instantiates sigma) us us')
    : Instantiates sigma (apps (@Con_trm extended_language (flexible X)) us) (subst_trm (@context_subst extended_language (meta_context X) us') (sigma X)).

Lemma _Instantiates_closed_total (sigma : assignment) (M : term)
  : Instantiates sigma M (_instantiate_closed sigma M).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl.
  - apply Instantiates_var.
  - now apply Instantiates_app.
  - now apply Instantiates_lam.
  - apply Instantiates_external.
  - apply Instantiates_flexible.
Qed.

Lemma spine_typing_context (Gamma : context) (Psi : context) (us : list term) (A : term_type) (A' : term_type)
  (ARGUMENTS : spine_typing Gamma (arrows (map snd Psi) A) us A')
  (LEN : length Psi = length us)
  : A' = A /\ Forall2 (fun p : name * term_type => fun u : term => inhabited (Typing Gamma u (snd p))) Psi us.
Proof.
  revert us A' ARGUMENTS LEN. induction Psi as [ | [x A''] Psi IH]; intros [ | u us] A' ARGUMENTS LEN; simpl in LEN; try discriminate.
  - inv ARGUMENTS. split; [reflexivity | econs].
  - simpl in ARGUMENTS. inv ARGUMENTS.
    assert (LEN' : length Psi = length us) by lia.
    obtain (EQ & TYPED) with ARGUMENTS0 LEN' by IH.
    split; [exact EQ | ]. econs; [now econs | exact TYPED].
Qed.

Lemma _closed_context_arguments_equal (sigma : assignment) (Gamma : context) (Psi : context) (us : list term) (us' : list term) (A : term_type) (M : term) (M' : term)
  (ARGUMENTS : Forall2 (fun p : name * term_type => fun u : term => inhabited (Typing Gamma u (snd p))) Psi us)
  (RELATED : Forall2 (fun u : term => fun u' : term => forall A' : term_type, Typing Gamma u A' -> Gamma ⊢ _instantiate_closed sigma u = u' ⦂ A') us us')
  (HEAD : Gamma ⊢ M = M' ⦂ arrows (map snd Psi) A)
  : Forall2 (fun p : name * term_type => fun u : term => inhabited (Typing Gamma u (snd p))) Psi us' /\ (Gamma ⊢ apps M (map (_instantiate_closed sigma) us) = apps M' us' ⦂ A).
Proof.
  revert us' M M' RELATED HEAD.
  induction ARGUMENTS as [ | [x A'] u Psi us [ARGUMENT] ARGUMENTS IH]; intros us' M M' RELATED HEAD; inv RELATED; simpl in *.
  - split; [econs | exact HEAD].
  - obtain EQUAL with ARGUMENT by H1.
    obtain (_ & [TYPING']) with EQUAL by equality_typing.
    assert (HEAD' : Gamma ⊢ App_trm M (_instantiate_closed sigma u) = App_trm M' y ⦂ arrows (map snd Psi) A).
    { eapply equality_App; [exact HEAD | exact EQUAL]. }
    obtain (TYPED & EQUAL') with H3 HEAD' by IH.
    split; [ | exact EQUAL']. econs; [now econs | exact TYPED].
Qed.

Lemma _Instantiates_closed_adequate (sigma : assignment) (Gamma : context) (M : term) (N : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (INSTANTIATES : Instantiates sigma M N)
  : Gamma ⊢ _instantiate_closed sigma M = N ⦂ A.
Proof.
  revert Gamma A TYPING.
  induction INSTANTIATES as [x | M M' N N' FUNCTION IHF ARGUMENT IHA | x A' M M' BODY IHB | c | X | X us us' LEN ARGUMENTS IHARGS]; intros Gamma A TYPING; simpl.
  - econs 1. exact TYPING.
  - obtain (A' & FUNCTION_TYPED & ARGUMENT_TYPED) with TYPING by Typing_encode.
    eapply equality_App.
    + exact (IHF Gamma _ FUNCTION_TYPED).
    + exact (IHA Gamma _ ARGUMENT_TYPED).
  - obtain (A'' & BODY_TYPED & EQ) with TYPING by Typing_encode. red in EQ. subst A.
    apply equality_Lam_same. now apply IHB.
  - econs 1. exact TYPING.
  - econs 1. exact (_instantiate_closed_typing sigma Gamma (@Con_trm extended_language (flexible X)) A TYPED TYPING).
  - obtain [A' HEAD SPINE] with TYPING by typing_apps.
    obtain HEAD_TYPE with HEAD by Typing_encode. red in HEAD_TYPE.
    change (A' = meta_signature X) in HEAD_TYPE. subst A'.
    unfold meta_signature in SPINE.
    obtain (EQ & INPUT_TYPED) with SPINE LEN by spine_typing_context. subst A.
    assert (RELATED : Forall2 (fun u : term => fun u' : term => forall A' : term_type, Typing Gamma u A' -> Gamma ⊢ _instantiate_closed sigma u = u' ⦂ A') us us').
    { clear - IHARGS.
      induction IHARGS as [ | u u' us us' REL IHU RELS IHUS IH].
      - econs.
      - econs.
        + intros A' T. now apply IHU.
        + exact IH.
    }
    assert (HEAD_EQUAL : Gamma ⊢ @lams extended_language (meta_context X) (sigma X) = @lams extended_language (meta_context X) (sigma X) ⦂ meta_signature X).
    { econs 1. exact (_instantiate_closed_typing sigma Gamma (@Con_trm extended_language (flexible X)) (meta_signature X) TYPED HEAD). }
    obtain (OUTPUT_TYPED & EQUAL) with INPUT_TYPED RELATED HEAD_EQUAL by _closed_context_arguments_equal.
    rewrite _instantiate_closed_apps. simpl.
    eapply equality_transitive; [exact EQUAL | ].
    eapply lams_beta; [exact (meta_context_nodup X) | exact (TYPED X) | exact OUTPUT_TYPED].
Qed.

Lemma Instantiates_typing (sigma : assignment) (Gamma : context) (M : term) (N : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (INSTANTIATES : Instantiates sigma M N)
  : Typing Gamma N A.
Proof.
  apply Typing_retraction.
  obtain EQUAL with TYPED TYPING INSTANTIATES by _Instantiates_closed_adequate.
  obtain (_ & RESULT) with EQUAL by equality_typing. exact RESULT.
Defined.

Lemma Instantiates_unique (sigma : assignment) (Gamma : context) (M : term) (N : term) (N' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (INSTANTIATES : Instantiates sigma M N)
  (INSTANTIATES' : Instantiates sigma M N')
  : Gamma ⊢ N = N' ⦂ A.
Proof.
  eapply equality_transitive.
  - apply equality_symmetric. exact (_Instantiates_closed_adequate sigma Gamma M N A TYPED TYPING INSTANTIATES).
  - exact (_Instantiates_closed_adequate sigma Gamma M N' A TYPED TYPING INSTANTIATES').
Qed.

Corollary Instantiates_NbE_unique (sigma : assignment) (Gamma : context) (M : term) (N : term) (N' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (INSTANTIATES : Instantiates sigma M N)
  (INSTANTIATES' : Instantiates sigma M N')
  (RESULT_TYPING : Typing Gamma N A)
  (RESULT_TYPING' : Typing Gamma N' A)
  : alpha_equiv (NbE N RESULT_TYPING) (NbE N' RESULT_TYPING').
Proof.
  apply NbE_complete. exact (Instantiates_unique sigma Gamma M N N' A TYPED TYPING INSTANTIATES INSTANTIATES').
Qed.

Lemma Instantiates_equality (sigma : assignment) (Gamma : context) (M : term) (M' : term) (N : term) (N' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  (INSTANTIATES : Instantiates sigma M N)
  (INSTANTIATES' : Instantiates sigma M' N')
  : Gamma ⊢ N = N' ⦂ A.
Proof.
  obtain ([TYPING] & [TYPING']) with EQUAL by equality_typing.
  eapply equality_transitive.
  - apply equality_symmetric. exact (_Instantiates_closed_adequate sigma Gamma M N A TYPED TYPING INSTANTIATES).
  - eapply equality_transitive.
    + apply _instantiate_closed_equality; [exact TYPED | exact EQUAL].
    + exact (_Instantiates_closed_adequate sigma Gamma M' N' A TYPED TYPING' INSTANTIATES').
Qed.

Lemma Instantiates_alpha (sigma : assignment) (Gamma : context) (M : term) (M' : term) (N : term) (N' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (ALPHA : alpha_equiv M M')
  (INSTANTIATES : Instantiates sigma M N)
  (INSTANTIATES' : Instantiates sigma M' N')
  : Gamma ⊢ N = N' ⦂ A.
Proof.
  eapply Instantiates_equality; [exact TYPED | | exact INSTANTIATES | exact INSTANTIATES'].
  apply alpha_equiv_equality; [exact TYPING | exact ALPHA].
Qed.

Lemma Instantiates_compose (sigma : assignment) (sigma' : assignment) (Gamma : context) (M : term) (N : term) (N' : term) (N'' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (TYPING : Typing Gamma M A)
  (FIRST : Instantiates sigma' M N)
  (SECOND : Instantiates sigma N N')
  (COMPOSITE : Instantiates (assignment_compose sigma sigma') M N'')
  : Gamma ⊢ N' = N'' ⦂ A.
Proof.
  obtain FIRST_EQUAL with TYPED' TYPING FIRST by _Instantiates_closed_adequate.
  obtain FIRST_LIFT with TYPED FIRST_EQUAL by _instantiate_closed_equality.
  assert (TYPING' : Typing Gamma N A).
  { exact (Instantiates_typing sigma' Gamma M N A TYPED' TYPING FIRST). }
  eapply equality_transitive.
  - apply equality_symmetric. exact (_Instantiates_closed_adequate sigma Gamma N N' A TYPED TYPING' SECOND).
  - eapply equality_transitive.
    + apply equality_symmetric. exact FIRST_LIFT.
    + rewrite <- _instantiate_closed_compose.
      eapply _Instantiates_closed_adequate; [ | exact TYPING | exact COMPOSITE].
      apply assignment_compose_typed; assumption.
Qed.

Lemma Instantiates_compose_exists (sigma : assignment) (sigma' : assignment) (Gamma : context) (M : term) (N : term) (N' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (TYPING : Typing Gamma M A)
  (FIRST : Instantiates sigma' M N)
  (SECOND : Instantiates sigma N N')
  : exists N'' : term, Instantiates (assignment_compose sigma sigma') M N'' /\ (Gamma ⊢ N' = N'' ⦂ A).
Proof.
  exists (_instantiate_closed (assignment_compose sigma sigma') M).
  pose proof (_Instantiates_closed_total (assignment_compose sigma sigma') M) as COMPOSITE.
  split; [exact COMPOSITE | ].
  exact (Instantiates_compose sigma sigma' Gamma M N N' (_instantiate_closed (assignment_compose sigma sigma') M) A TYPED TYPED' TYPING FIRST SECOND COMPOSITE).
Qed.

Lemma _Instantiates_closed_spine_canonical (sigma : assignment) (X : meta) (us : list term)
  (LEN : length (meta_context X) = length us)
  : Instantiates sigma (apps (@Con_trm extended_language (flexible X)) us) (subst_trm (@context_subst extended_language (meta_context X) (map (_instantiate_closed sigma) us)) (sigma X)).
Proof.
  apply Instantiates_spine; [exact LEN | ].
  clear LEN. induction us as [ | u us IH]; simpl; [econs | ].
  econs; [apply _Instantiates_closed_total | exact IH].
Qed.

Corollary _instantiate_closed_spine (sigma : assignment) (Gamma : context) (X : meta) (us : list term)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma (apps (@Con_trm extended_language (flexible X)) us) (meta_type X))
  (LEN : length (meta_context X) = length us)
  : Gamma ⊢ _instantiate_closed sigma (apps (@Con_trm extended_language (flexible X)) us) = subst_trm (@context_subst extended_language (meta_context X) (map (_instantiate_closed sigma) us)) (sigma X) ⦂ meta_type X.
Proof.
  apply _Instantiates_closed_adequate; [exact TYPED | exact TYPING | now apply _Instantiates_closed_spine_canonical].
Qed.

Corollary _instantiate_closed_empty_context (sigma : assignment) (X : meta)
  (EMPTY : meta_context X = [])
  : _instantiate_closed sigma (@Con_trm extended_language (flexible X)) = sigma X.
Proof.
  simpl. rewrite EMPTY. reflexivity.
Qed.

Lemma Instantiates_empty_context (sigma : assignment) (X : meta)
  (EMPTY : meta_context X = [])
  : Instantiates sigma (@Con_trm extended_language (flexible X)) (sigma X).
Proof.
  rewrite <- _instantiate_closed_empty_context with (sigma := sigma) (X := X) by exact EMPTY.
  apply _Instantiates_closed_total.
Qed.

End INSTANTIATION_SPEC.

Section SOLUTIONS.

Context {L : language}.

#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation extended_language := (extended_language (L := L)).

Definition assignment_update (X : meta) (M : trm extended_language) (sigma : assignment) : assignment :=
  fun X' => if meta_hasEqDec X' X then M else sigma X'.

Definition single_assignment (X : meta) (M : trm extended_language) : assignment :=
  assignment_update X M identity_assignment.

Corollary assignment_update_same (X : meta) (M : trm extended_language) (sigma : assignment)
  : assignment_update X M sigma X = M.
Proof.
  unfold assignment_update. destruct (meta_hasEqDec X X); congruence.
Qed.

Corollary assignment_update_other (X : meta) (X' : meta) (M : trm extended_language) (sigma : assignment)
  (NE : X' ≠ X)
  : assignment_update X M sigma X' = sigma X'.
Proof.
  unfold assignment_update. destruct (meta_hasEqDec X' X); congruence.
Qed.

Lemma assignment_update_typed (X : meta) (M : trm extended_language) (sigma : assignment)
  (TYPING : @Typing extended_language (meta_context X) M (meta_type X))
  (TYPED : assignment_typed sigma)
  : assignment_typed (assignment_update X M sigma).
Proof.
  intros X'. unfold assignment_update. destruct (meta_hasEqDec X' X) as [EQ | NE].
  - subst X'. exact TYPING.
  - apply TYPED.
Defined.

Corollary single_assignment_typed (X : meta) (M : trm extended_language)
  (TYPING : @Typing extended_language (meta_context X) M (meta_type X))
  : assignment_typed (single_assignment X M).
Proof.
  apply assignment_update_typed; [exact TYPING | apply identity_assignment_typed].
Defined.

Definition finite_assignment : Type :=
  list (meta * trm extended_language).

Fixpoint assignment_of_list (sigma : finite_assignment) (X : meta) : trm extended_language :=
  match sigma with
  | [] => identity_assignment X
  | (X', M) :: sigma' => if meta_hasEqDec X X' then M else assignment_of_list sigma' X
  end.

Definition finite_assignment_typed (sigma : finite_assignment) : Type :=
  forall X : meta, forall M : trm extended_language, In (X, M) sigma -> @Typing extended_language (meta_context X) M (meta_type X).

Lemma assignment_of_list_typed (sigma : finite_assignment)
  (TYPED : finite_assignment_typed sigma)
  : assignment_typed (assignment_of_list sigma).
Proof.
  induction sigma as [ | [X M] sigma IH]; simpl.
  - apply identity_assignment_typed.
  - apply assignment_update_typed.
    + apply TYPED. now left.
    + apply IH. intros X' M' IN. apply TYPED. now right.
Defined.

Corollary metas_lams (Psi : ctx extended_language) (M : trm extended_language)
  : metas (lams Psi M) = metas M.
Proof.
  induction Psi as [ | [x A] Psi IH]; simpl; congruence.
Qed.

Lemma _metas_instantiate_closed (sigma : assignment) (M : trm extended_language)
  : forall X : meta, In X (metas (_instantiate_closed sigma M)) <-> (exists X' : meta, In X' (metas M) /\ In X (metas (sigma X'))).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X']]; intros X; simpl.
  - firstorder.
  - rewrite in_app_iff, IH, IH'. split.
    + intros [(X' & IN & IN') | (X' & IN & IN')].
      * exists X'. rewrite in_app_iff. tauto.
      * exists X'. rewrite in_app_iff. tauto.
    + intros (X' & IN & IN'). rewrite in_app_iff in IN. destruct IN as [IN | IN].
      * left. now exists X'.
      * right. now exists X'.
  - apply IH.
  - firstorder.
  - rewrite metas_lams. split.
    + intros IN. exists X'. split; [now left | exact IN].
    + intros (X'' & [EQ | IN] & IN'); [now subst X'' | contradiction].
Qed.

Definition problem : Type :=
  list (equation (L := extended_language)).

Definition problem_metas : problem -> list meta :=
  flat_map (fun E => metas E.(equation_lhs) ++ metas E.(equation_rhs)).

Definition solves (sigma : assignment) (Es : problem) : Prop :=
  forall E : equation (L := extended_language), In E Es -> E.(equation_context) ⊢ _instantiate_closed sigma E.(equation_lhs) = _instantiate_closed sigma E.(equation_rhs) ⦂ E.(equation_type).

Definition assignment_equiv_on (Xs : list meta) (sigma : assignment) (sigma' : assignment) : Prop :=
  forall X : meta, In X Xs -> @equality extended_language (meta_context X) (sigma X) (sigma' X) (meta_type X).

(** Generality is compared on the input metavariables; the residual assignment may
    also instantiate fresh metavariables introduced by pruning. *)

Variant factors_through (Xs : list meta) (sigma : assignment) (sigma' : assignment) : Prop :=
  | factors_through_intro (rho : assignment)
    (TYPED : assignment_typed rho)
    (FACTOR : assignment_equiv_on Xs sigma (assignment_compose rho sigma')).

Variant most_general (Es : problem) (sigma : assignment) : Prop :=
  | most_general_intro
    (TYPED : assignment_typed sigma)
    (SOUND : solves sigma Es)
    (GENERAL : forall sigma' : assignment, assignment_typed sigma' -> solves sigma' Es -> factors_through (problem_metas Es) sigma' sigma).

Definition _instantiate_closed_equation (sigma : assignment) (TYPED : assignment_typed sigma) (E : equation (L := extended_language)) : equation (L := extended_language) :=
  {|
    equation_context := E.(equation_context);
    equation_type := E.(equation_type);
    equation_lhs := _instantiate_closed sigma E.(equation_lhs);
    equation_rhs := _instantiate_closed sigma E.(equation_rhs);
    equation_lhs_typing := _instantiate_closed_typing sigma _ _ _ TYPED E.(equation_lhs_typing);
    equation_rhs_typing := _instantiate_closed_typing sigma _ _ _ TYPED E.(equation_rhs_typing);
  |}.

Definition _instantiate_closed_problem (sigma : assignment) (TYPED : assignment_typed sigma) : problem -> problem :=
  map (fun E => normalise_equation (_instantiate_closed_equation sigma TYPED E)).

Corollary solves_nil (sigma : assignment)
  : solves sigma [].
Proof.
  intros E IN. contradiction.
Qed.

Lemma _solves_closed_cons (sigma : assignment) (E : equation (L := extended_language)) (Es : problem)
  : solves sigma (E :: Es) <-> ((E.(equation_context) ⊢ _instantiate_closed sigma E.(equation_lhs) = _instantiate_closed sigma E.(equation_rhs) ⦂ E.(equation_type)) /\ solves sigma Es).
Proof.
  unfold solves. simpl. split.
  - intros SOLVES. split.
    + apply SOLVES. now left.
    + intros E' IN. apply SOLVES. now right.
  - intros (EQ & SOLVES) E' [EQ' | IN].
    + now subst E'.
    + now apply SOLVES.
Qed.

Corollary solves_app (sigma : assignment) (Es : problem) (Es' : problem)
  : solves sigma (Es ++ Es') <-> (solves sigma Es /\ solves sigma Es').
Proof.
  unfold solves. split.
  - intros SOLVES. split.
    + intros E IN. apply SOLVES. rewrite in_app_iff. now left.
    + intros E IN. apply SOLVES. rewrite in_app_iff. now right.
  - intros [SOLVES SOLVES'] E IN. rewrite in_app_iff in IN. destruct IN as [IN | IN].
    + now apply SOLVES.
    + now apply SOLVES'.
Qed.

Lemma solves_identity (Es : problem)
  : solves identity_assignment Es <-> Forall equation_holds Es.
Proof.
  unfold solves. rewrite Forall_forall. split.
  - intros SOLVES E IN. eapply equality_transitive.
    + apply equality_symmetric. apply _instantiate_closed_identity. exact E.(equation_lhs_typing).
    + eapply equality_transitive; [now apply SOLVES | ].
      apply _instantiate_closed_identity. exact E.(equation_rhs_typing).
  - intros HOLDS E IN. eapply equality_transitive.
    + apply _instantiate_closed_identity. exact E.(equation_lhs_typing).
    + eapply equality_transitive; [now apply HOLDS | ].
      apply equality_symmetric. apply _instantiate_closed_identity. exact E.(equation_rhs_typing).
Qed.

Lemma most_general_nil
  : most_general [] identity_assignment.
Proof.
  econs.
  - apply identity_assignment_typed.
  - apply solves_nil.
  - intros sigma TYPED SOLVES. eapply factors_through_intro with (rho := identity_assignment).
    + apply identity_assignment_typed.
    + intros X IN. contradiction.
Qed.

Lemma _instantiate_closed_equiv_on (sigma : assignment) (sigma' : assignment) (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (TYPING : Typing Gamma M A)
  (AGREE : assignment_equiv_on (metas M) sigma sigma')
  : Gamma ⊢ _instantiate_closed sigma M = _instantiate_closed sigma' M ⦂ A.
Proof.
  induction TYPING; simpl in *.
  - eapply equality_refl. econs 1. exact LOOKUP.
  - eapply equality_App.
    + apply IHTYPING1. intros X IN. apply AGREE. apply in_or_app. now left.
    + apply IHTYPING2. intros X IN. apply AGREE. apply in_or_app. now right.
  - apply @equality_Lam_same with (L := extended_language). now apply IHTYPING.
  - destruct c as [c | X]; simpl in *.
    + apply equality_refl. exact (@Con_typ extended_language Gamma (external c)).
    + eapply equality_weakening with (Gamma := []).
      * assert (EQ : @equality extended_language (meta_context X) (sigma X) (sigma' X) (meta_type X)) by now apply AGREE; left.
        exact (@lams_closed_equality extended_language (meta_context X) (sigma X) (sigma' X) (meta_type X) (meta_context_nodup X) EQ).
      * intros x A LOOKUP. inv LOOKUP.
Qed.

Lemma solves_equiv_on (Es : problem) (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (AGREE : assignment_equiv_on (problem_metas Es) sigma sigma')
  (SOLVES : solves sigma Es)
  : solves sigma' Es.
Proof.
  intros E IN. eapply equality_transitive.
  - apply equality_symmetric. apply _instantiate_closed_equiv_on; [exact TYPED | exact TYPED' | exact E.(equation_lhs_typing) | ].
    intros X IN'. apply AGREE. unfold problem_metas. rewrite in_flat_map.
    exists E. split; [exact IN | ]. apply in_or_app. now left.
  - eapply equality_transitive; [now apply SOLVES | ].
    apply _instantiate_closed_equiv_on; [exact TYPED | exact TYPED' | exact E.(equation_rhs_typing) | ].
    intros X IN'. apply AGREE. unfold problem_metas. rewrite in_flat_map.
    exists E. split; [exact IN | ]. apply in_or_app. now right.
Qed.

Lemma solves_compose (Es : problem) (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (SOLVES : solves sigma' Es)
  : solves (assignment_compose sigma sigma') Es.
Proof.
  intros E IN. rewrite !_instantiate_closed_compose.
  apply _instantiate_closed_equality; [exact TYPED | now apply SOLVES].
Qed.

Lemma _instantiate_closed_normalise_holds (sigma : assignment) (E : equation (L := extended_language))
  (TYPED : assignment_typed sigma)
  : equation_holds (_instantiate_closed_equation sigma TYPED (normalise_equation E)) <-> equation_holds (_instantiate_closed_equation sigma TYPED E).
Proof.
  unfold equation_holds, _instantiate_closed_equation, normalise_equation. simpl. split; intros EQ.
  - eapply equality_transitive.
    + apply _instantiate_closed_equality; [exact TYPED | apply semantic_normalise_sound].
    + eapply equality_transitive; [exact EQ | ].
      apply equality_symmetric. apply _instantiate_closed_equality; [exact TYPED | apply semantic_normalise_sound].
  - eapply equality_transitive.
    + apply equality_symmetric. apply _instantiate_closed_equality; [exact TYPED | apply semantic_normalise_sound].
    + eapply equality_transitive; [exact EQ | ].
      apply _instantiate_closed_equality; [exact TYPED | apply semantic_normalise_sound].
Qed.

Lemma solves_normalise (Es : problem) (sigma : assignment)
  (TYPED : assignment_typed sigma)
  : solves sigma (map normalise_equation Es) <-> solves sigma Es.
Proof.
  split; intros SOLVES E IN.
  - change (equation_holds (_instantiate_closed_equation sigma TYPED E)).
    rewrite <- _instantiate_closed_normalise_holds. apply SOLVES with (E := normalise_equation E). now apply in_map.
  - rewrite in_map_iff in IN. destruct IN as (E' & <- & IN).
    change (equation_holds (_instantiate_closed_equation sigma TYPED (normalise_equation E'))).
    rewrite _instantiate_closed_normalise_holds. now apply SOLVES with (E := E').
Qed.

Lemma _solves_instantiate_closed_problem (Es : problem) (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  : solves sigma (_instantiate_closed_problem sigma' TYPED' Es) <-> solves (assignment_compose sigma sigma') Es.
Proof.
  unfold _instantiate_closed_problem. rewrite <- map_map. rewrite solves_normalise with (TYPED := TYPED).
  unfold solves. split; intros SOLVES E IN.
  - rewrite !_instantiate_closed_compose.
    apply SOLVES with (E := _instantiate_closed_equation sigma' TYPED' E). now apply in_map.
  - rewrite in_map_iff in IN. destruct IN as (E' & <- & IN). simpl.
    rewrite <- !_instantiate_closed_compose. now apply SOLVES.
Qed.

End SOLUTIONS.

Section ALGEBRA.

Context {L : language}.

#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).

Lemma assignment_equiv_on_closed_iff (Xs : list meta) (sigma : assignment) (sigma' : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  : assignment_equiv_on Xs sigma sigma' <-> (forall X : meta, In X Xs -> [] ⊢ @lams extended_language (meta_context X) (sigma X) = @lams extended_language (meta_context X) (sigma' X) ⦂ meta_signature X).
Proof.
  split; intros AGREE X IN.
  - assert (EQ : @equality extended_language (meta_context X) (sigma X) (sigma' X) (meta_type X)) by now apply AGREE.
    exact (@lams_closed_equality extended_language (meta_context X) (sigma X) (sigma' X) (meta_type X) (meta_context_nodup X) EQ).
  - rewrite <- @lams_equality_iff with (L := extended_language) (NO_DUP := meta_context_nodup X) (TYPING := TYPED X) (TYPING' := TYPED' X).
    now apply AGREE.
Qed.

Corollary assignment_compose_associative (sigma : assignment) (sigma' : assignment) (sigma'' : assignment) (X : meta)
  : assignment_compose sigma (assignment_compose sigma' sigma'') X = assignment_compose (assignment_compose sigma sigma') sigma'' X.
Proof.
  symmetry. exact (_instantiate_closed_compose sigma sigma' (sigma'' X)).
Qed.

Corollary assignment_compose_identity_left (sigma : assignment) (X : meta)
  (TYPED : assignment_typed sigma)
  : @equality extended_language (meta_context X) (assignment_compose identity_assignment sigma X) (sigma X) (meta_type X).
Proof.
  unfold assignment_compose. apply _instantiate_closed_identity. apply TYPED.
Qed.

Lemma assignment_compose_identity_right (sigma : assignment) (X : meta)
  (TYPED : assignment_typed sigma)
  : @equality extended_language (meta_context X) (assignment_compose sigma identity_assignment X) (sigma X) (meta_type X).
Proof.
  unfold assignment_compose, identity_assignment. rewrite _instantiate_closed_apps, map_map. simpl.
  eapply @lams_beta_variables with (L := extended_language) (Psi := meta_context X).
  - apply TYPED.
  - intros x A IN. apply LookupProp_to_Lookup.
    exact (proj2 (@LookupProp_nodup extended_language (meta_context X) x A (meta_context_nodup X)) IN).
Qed.

Corollary assignment_equiv_on_refl (Xs : list meta) (sigma : assignment)
  (TYPED : assignment_typed sigma)
  : assignment_equiv_on Xs sigma sigma.
Proof.
  intros X IN. apply equality_refl. apply TYPED.
Qed.

Corollary assignment_equiv_on_sym (Xs : list meta) (sigma : assignment) (sigma' : assignment)
  (AGREE : assignment_equiv_on Xs sigma sigma')
  : assignment_equiv_on Xs sigma' sigma.
Proof.
  intros X IN. apply equality_symmetric. now apply AGREE.
Qed.

Corollary assignment_equiv_on_trans (Xs : list meta) (sigma : assignment) (sigma' : assignment) (sigma'' : assignment)
  (AGREE : assignment_equiv_on Xs sigma sigma')
  (AGREE' : assignment_equiv_on Xs sigma' sigma'')
  : assignment_equiv_on Xs sigma sigma''.
Proof.
  intros X IN. eapply equality_transitive; [now apply AGREE | now apply AGREE'].
Qed.

Lemma assignment_compose_equiv_on (Xs : list meta) (Xs' : list meta) (sigma : assignment) (sigma' : assignment) (rho : assignment) (rho' : assignment)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (RHO_TYPED : assignment_typed rho)
  (RHO_TYPED' : assignment_typed rho')
  (AGREE : assignment_equiv_on Xs sigma sigma')
  (AGREE' : assignment_equiv_on Xs' rho rho')
  (SUPPORT : forall X : meta, In X Xs -> incl (metas (sigma X)) Xs')
  : assignment_equiv_on Xs (assignment_compose rho sigma) (assignment_compose rho' sigma').
Proof.
  intros X IN. unfold assignment_compose. eapply equality_transitive.
  - apply _instantiate_closed_equiv_on; [exact RHO_TYPED | exact RHO_TYPED' | apply TYPED | ].
    intros X' IN'. apply AGREE'. eapply SUPPORT; [exact IN | exact IN'].
  - apply _instantiate_closed_equality; [exact RHO_TYPED' | ]. now apply AGREE.
Qed.

Corollary _instantiate_closed_identity_normal (Gamma : ctx extended_language) (M : trm extended_language) (A : typ extended_language)
  (TYPING : Typing Gamma M A)
  : alpha_equiv (NbE (_instantiate_closed identity_assignment M) (_instantiate_closed_typing identity_assignment Gamma M A identity_assignment_typed TYPING)) (NbE M TYPING).
Proof.
  rewrite <- equality_iff_NbE_alpha. now apply _instantiate_closed_identity.
Qed.

End ALGEBRA.

Section PATTERN_VIEWS.

Context {L : language}.

Fixpoint spine (M : trm L) : trm L * list (trm L) :=
  match M with
  | App_trm M M' => let '(M'', Ms) := spine M in (M'', Ms ++ [M'])
  | _ => (M, [])
  end.

Corollary apps_app (M : trm L) (Ms : list (trm L)) (Ms' : list (trm L))
  : apps M (Ms ++ Ms') = apps (apps M Ms) Ms'.
Proof.
  revert M. induction Ms as [ | M' Ms IH]; intros M; simpl; [reflexivity | apply IH].
Qed.

Lemma spine_reconstruct (M : trm L)
  : apps (fst (spine M)) (snd (spine M)) = M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | c]; simpl; try reflexivity.
  destruct (spine M) as [M'' Ms] eqn: SPINE. simpl in *.
  rewrite apps_app. simpl. now rewrite IH.
Qed.

Lemma spine_head (M : trm L)
  : forall M' : trm L, forall M'' : trm L, fst (spine M) = App_trm M' M'' -> False.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | c]; simpl; intros M'' M''' EQ; try discriminate.
  destruct (spine M) as [M'''' Ms] eqn: SPINE. simpl in *.
  exact (IH M'' M''' EQ).
Qed.

Variant convertible (Gamma : ctx L) (M : trm L) (M' : trm L) : Prop :=
  | convertible_intro (A : typ L)
    (TYPING : Typing Gamma M A)
    (TYPING' : Typing Gamma M' A)
    (EQUAL : Gamma ⊢ M = M' ⦂ A).

Definition convertible_dec (Gamma : ctx L) (M : trm L) (M' : trm L) : {convertible Gamma M M'} + {~ convertible Gamma M M'}.
Proof.
  destruct (TypeInfer Gamma M) as [A | ] eqn: INFER.
  - destruct (TypeInfer Gamma M') as [A' | ] eqn: INFER'.
    + destruct (typ_hasEqDec A A') as [EQ | NE].
      * subst A'.
        assert (T : Typing Gamma M A) by now apply TypeInfer_eq_Some_elim.
        assert (T' : Typing Gamma M' A) by now apply TypeInfer_eq_Some_elim.
        destruct (alpha_equiv_dec (semantic_normalise Gamma M A T) (semantic_normalise Gamma M' A T')) as [ALPHA | NOT_ALPHA].
        { left. econs; [exact T | exact T' | ].
          rewrite equality_iff_semantic_normalise_alpha with (TYPING := T) (TYPING' := T'). exact ALPHA.
        }
        { right. intros [A' U U' EQUAL].
          pose proof (TypeInfer_eq_Some_intro Gamma M A' U) as INFER''.
          rewrite INFER in INFER''. injection INFER'' as <-.
          apply NOT_ALPHA. now apply semantic_normalise_complete.
        }
      * right. intros [A'' T T' EQUAL].
        pose proof (TypeInfer_eq_Some_intro Gamma M A'' T) as INFER''.
        pose proof (TypeInfer_eq_Some_intro Gamma M' A'' T') as INFER'''. congruence.
    + right. intros [A' T T' EQUAL].
      pose proof (TypeInfer_eq_Some_intro Gamma M' A' T') as INFER''. congruence.
  - right. intros [A T T' EQUAL].
    pose proof (TypeInfer_eq_Some_intro Gamma M A T) as INFER'. congruence.
Defined.

Definition convertibleb (Gamma : ctx L) (M : trm L) (M' : trm L) : bool :=
  if convertible_dec Gamma M M' then true else false.

Corollary convertibleb_spec (Gamma : ctx L) (M : trm L) (M' : trm L)
  : convertibleb Gamma M M' = true <-> convertible Gamma M M'.
Proof.
  unfold convertibleb. destruct (convertible_dec Gamma M M'); intuition discriminate.
Qed.

Lemma convertible_alpha_left (Gamma : ctx L) (M : trm L) (M' : trm L) (M'' : trm L)
  (ALPHA : alpha_equiv M M')
  (EQUAL : convertible Gamma M M'')
  : convertible Gamma M' M''.
Proof.
  destruct EQUAL as [A T T' EQUAL].
  obtain T'' with T ALPHA by Typing_alpha.
  eapply convertible_intro with (A := A); [exact T'' | exact T' | ].
  eapply equality_transitive; [ | exact EQUAL].
  apply equality_symmetric. now apply alpha_equiv_equality.
Qed.

Lemma convertibleb_alpha_left (Gamma : ctx L) (M : trm L) (M' : trm L) (M'' : trm L)
  (ALPHA : alpha_equiv M M')
  : convertibleb Gamma M M'' = convertibleb Gamma M' M''.
Proof.
  apply Bool.eq_true_iff_eq. rewrite !convertibleb_spec. split; intros EQUAL.
  - eapply convertible_alpha_left with (M := M); [exact ALPHA | exact EQUAL].
  - symmetry in ALPHA. eapply convertible_alpha_left with (M := M'); [exact ALPHA | exact EQUAL].
Qed.

Fixpoint rigid_head (M : trm L) : trm L :=
  match M with
  | App_trm M _ => rigid_head M
  | Lam_trm _ _ M => rigid_head M
  | _ => M
  end.

Lemma sem_reflect_rigid_head (A : typ L)
  : forall e : nat -> trm L, forall M : trm L, (forall k : nat, rigid_head (e k) = M) -> forall k : nat, rigid_head (sem_quote A (sem_reflect A e) k) = M.
Proof.
  induction A as [b | A IH A' IH']; intros e M HEAD k; simpl.
  - apply HEAD.
  - apply IH'. intros k'. simpl. apply HEAD.
Qed.

Lemma equality_Var_injective (Gamma : ctx L) (x : name) (x' : name) (A : typ L)
  (T : Typing Gamma (Var_trm x) A)
  (T' : Typing Gamma (Var_trm x') A)
  (EQUAL : Gamma ⊢ Var_trm x = Var_trm x' ⦂ A)
  : x = x'.
Proof.
  pose (rho := sem_reflected_env Gamma (fun x'' : name => x'')).
  assert (ENV : sem_env_rel rho rho) by now apply sem_reflected_env_related.
  obtain REL with EQUAL T T' ENV by sem_equality.
  rewrite Typing_proof_unique with (TYPING := T) (TYPING' := Var_typ Gamma x A (Typing_encode T)) in REL.
  rewrite Typing_proof_unique with (TYPING := T') (TYPING' := Var_typ Gamma x' A (Typing_encode T')) in REL.
  simpl in REL. unfold rho, sem_reflected_env in REL.
  pose proof (sem_quote_rel A _ _ REL 0) as EQ.
  apply f_equal with (f := rigid_head) in EQ.
  rewrite sem_reflect_rigid_head with (M := Var_trm x) in EQ by reflexivity.
  rewrite sem_reflect_rigid_head with (M := Var_trm x') in EQ by reflexivity.
  congruence.
Qed.

Lemma convertible_variable_unique (Gamma : ctx L) (M : trm L) (x : name) (x' : name)
  (EQUAL : convertible Gamma M (Var_trm x))
  (EQUAL' : convertible Gamma M (Var_trm x'))
  : x = x'.
Proof.
  destruct EQUAL as [A T T' EQUAL]. destruct EQUAL' as [A' U U' EQUAL'].
  pose proof (Typing_unique Gamma M A' A U T) as EQ.
  subst A'. eapply equality_Var_injective; [exact T' | exact U' | ].
  eapply equality_transitive; [ | exact EQUAL']. now apply equality_symmetric.
Qed.

Lemma _eta_variable_find_spec (Gamma : ctx L) (xs : list name) (M : trm L) (x : name)
  : L.find (fun x' : name => convertibleb Gamma M (Var_trm x')) xs = Some x <-> (L.In x xs /\ convertible Gamma M (Var_trm x)).
Proof.
  split.
  - intros FOUND. obtain (IN & EQUAL) with FOUND by find_some.
    rewrite convertibleb_spec in EQUAL. now split.
  - intros (IN & EQUAL).
    destruct (L.find (fun x' : name => convertibleb Gamma M (Var_trm x')) xs) as [x' | ] eqn: FOUND.
    + obtain (IN' & EQUAL') with FOUND by find_some.
      rewrite convertibleb_spec in EQUAL'.
      obtain EQ with EQUAL' EQUAL by convertible_variable_unique. now subst x'.
    + obtain NONE with FOUND IN by find_none.
      rewrite <- convertibleb_spec in EQUAL. congruence.
Qed.

Lemma _eta_variable_find_var_none (Gamma : ctx L) (xs : list name) (x : name)
  (MISSING : ~ (L.In x xs /\ exists A : typ L, L.lookup x Gamma = Some A))
  : L.find (fun x' : name => convertibleb Gamma (Var_trm x) (Var_trm x')) xs = None.
Proof.
  destruct (L.find (fun x' : name => convertibleb Gamma (Var_trm x) (Var_trm x')) xs) as [x' | ] eqn: FOUND; [ | reflexivity].
  rewrite _eta_variable_find_spec in FOUND. destruct FOUND as (IN & [A T T' EQUAL]).
  obtain EQ with T T' EQUAL by equality_Var_injective. subst x'.
  exfalso. apply MISSING. split; [exact IN | ].
  exists A. rewrite <- TypeInfer_Var. now apply TypeInfer_eq_Some_intro.
Qed.

(** Variables need only membership and lookup checks. For other terms, try the
    syntactic head once before searching; conversion validates that candidate. *)
Definition eta_variable (Gamma : ctx L) (xs : list name) (M : trm L) : option name :=
  match M with
  | Var_trm x => if name_member x xs then option_map (fun _ : typ L => x) (L.lookup x Gamma) else None
  | _ =>
    let fallback := fun _ : unit => L.find (fun x : name => convertibleb Gamma M (Var_trm x)) xs in
    match rigid_head M with
    | Var_trm x =>
      if name_member x xs then
        if convertibleb Gamma M (Var_trm x) then Some x else fallback tt
      else
        fallback tt
    | _ => fallback tt
    end
  end.

Lemma _eta_variable_find (Gamma : ctx L) (xs : list name) (M : trm L)
  : eta_variable Gamma xs M = L.find (fun x : name => convertibleb Gamma M (Var_trm x)) xs.
Proof.
  destruct M as [x | M M' | x A M | c].
  - unfold eta_variable. destruct (name_member x xs) eqn: MEMBER.
    + destruct (L.lookup x Gamma) as [A | ] eqn: LOOKUP; simpl.
      * symmetry. rewrite _eta_variable_find_spec. split.
        { now rewrite <- name_member_spec. }
        { assert (T : Typing Gamma (Var_trm x) A).
          { apply TypeInfer_eq_Some_elim. rewrite TypeInfer_Var. now symmetry. }
          econs; [exact T | exact T | now apply equality_refl].
        }
      * symmetry. apply _eta_variable_find_var_none. intros (_ & A & EQ). congruence.
    + symmetry. apply _eta_variable_find_var_none. intros (IN & _).
      rewrite <- name_member_spec in IN. congruence.
  - unfold eta_variable. destruct (rigid_head (App_trm M M')) as [x | N N' | x A N | c]; try reflexivity.
    destruct (name_member x xs) eqn: MEMBER; [ | reflexivity].
    destruct (convertibleb Gamma (App_trm M M') (Var_trm x)) eqn: CONVERTIBLE; [ | reflexivity].
    symmetry. rewrite _eta_variable_find_spec. split; [now rewrite <- name_member_spec | now rewrite <- convertibleb_spec].
  - unfold eta_variable. destruct (rigid_head (Lam_trm x A M)) as [x' | N N' | x' A' N | c]; try reflexivity.
    destruct (name_member x' xs) eqn: MEMBER; [ | reflexivity].
    destruct (convertibleb Gamma (Lam_trm x A M) (Var_trm x')) eqn: CONVERTIBLE; [ | reflexivity].
    symmetry. rewrite _eta_variable_find_spec. split; [now rewrite <- name_member_spec | now rewrite <- convertibleb_spec].
  - reflexivity.
Qed.

Lemma eta_variable_sound (Gamma : ctx L) (xs : list name) (M : trm L) (x : name)
  (FOUND : eta_variable Gamma xs M = Some x)
  : L.In x xs /\ convertible Gamma M (Var_trm x).
Proof.
  rewrite _eta_variable_find in FOUND.
  now rewrite <- _eta_variable_find_spec.
Qed.

Lemma eta_variable_complete (Gamma : ctx L) (xs : list name) (M : trm L) (x : name)
  (IN : L.In x xs)
  (EQUAL : convertible Gamma M (Var_trm x))
  : exists x' : name, eta_variable Gamma xs M = Some x'.
Proof.
  exists x. rewrite _eta_variable_find.
  rewrite _eta_variable_find_spec. now split.
Qed.

Lemma eta_variable_spec (Gamma : ctx L) (xs : list name) (M : trm L) (x : name)
  : eta_variable Gamma xs M = Some x <-> (L.In x xs /\ convertible Gamma M (Var_trm x)).
Proof.
  rewrite _eta_variable_find.
  now rewrite <- _eta_variable_find_spec.
Qed.

Lemma eta_variable_alpha (Gamma : ctx L) (xs : list name) (M : trm L) (M' : trm L)
  (ALPHA : alpha_equiv M M')
  : eta_variable Gamma xs M = eta_variable Gamma xs M'.
Proof.
  rewrite !_eta_variable_find. induction xs as [ | x xs IH]; simpl; [reflexivity | ].
  rewrite convertibleb_alpha_left with (M' := M') by exact ALPHA.
  destruct (convertibleb Gamma M' (Var_trm x)); [reflexivity | exact IH].
Qed.

Fixpoint eta_variables (Gamma : ctx L) (xs : list name) (Ms : list (trm L)) : option (list name) :=
  match Ms with
  | [] => Some []
  | M :: Ms' =>
    liftM2 (@L.cons name) (eta_variable Gamma xs M) (eta_variables Gamma xs Ms')
  end.

Lemma eta_variables_spec (Gamma : ctx L) (xs : list name) (Ms : list (trm L)) (xs' : list name)
  : eta_variables Gamma xs Ms = Some xs' <-> Forall2 (fun M : trm L => fun x : name => L.In x xs /\ convertible Gamma M (Var_trm x)) Ms xs'.
Proof.
  revert xs'. induction Ms as [ | M Ms IH]; intros xs'; simpl.
  - split; intros OBS; [inv OBS | inv OBS]; econs.
  - destruct (eta_variable Gamma xs M) as [x | ] eqn: FIRST.
    + destruct (eta_variables Gamma xs Ms) as [xs'' | ] eqn: REST.
      * split.
        { intros EQ. inv EQ. econs.
          - now rewrite <- eta_variable_spec.
          - now apply IH.
        }
        { intros ALL. inv ALL. rewrite <- eta_variable_spec in H1.
          rewrite FIRST in H1. injection H1 as <-.
          rewrite <- IH in H3. now injection H3 as <-.
        }
      * split; [discriminate | ]. intros ALL. inv ALL.
        rewrite <- IH in H3. congruence.
    + split; [discriminate | ]. intros ALL. inv ALL.
      rewrite <- eta_variable_spec in H1. congruence.
Qed.

Context (is_flexible : L.(constants) -> bool).

(** The local names are separate from the full typing context. The caller supplies
    beta-normal, eta-long input; is_flexible arguments are recognized modulo beta-eta. *)

Variant pattern_view : Type :=
  | rigid_view
  | flexible_pattern_view (xs : list name)
  | abstraction_view.

Fixpoint inspect_pattern (Gamma : ctx L) (xs : list name) (M : trm L) : option pattern_view :=
  match M with
  | Var_trm _ => Some rigid_view
  | Con_trm c => Some (if is_flexible c then flexible_pattern_view [] else rigid_view)
  | App_trm M M' =>
    match inspect_pattern Gamma xs M with
    | Some rigid_view =>
      fmap (fun _ => rigid_view) (inspect_pattern Gamma xs M')
    | Some (flexible_pattern_view xs') => do
      'x <- eta_variable Gamma xs M';
      if in_dec name_hasEqDec x xs' then None else ret (flexible_pattern_view (xs' ++ [x]))
    | _ => None
    end
  | Lam_trm x A M =>
    fmap (fun _ => abstraction_view) (inspect_pattern ((x, A) :: Gamma) (x :: xs) M)
  end.

Inductive pattern_shape : ctx L -> list name -> trm L -> pattern_view -> Prop :=
  | pattern_shape_Var (Gamma : ctx L) (xs : list name) (x : name)
    : pattern_shape Gamma xs (Var_trm x) rigid_view
  | pattern_shape_Con (Gamma : ctx L) (xs : list name) (c : L.(constants))
    (RIGID : is_flexible c = false)
    : pattern_shape Gamma xs (Con_trm c) rigid_view
  | pattern_shape_Flex (Gamma : ctx L) (xs : list name) (c : L.(constants))
    (FLEXIBLE : is_flexible c = true)
    : pattern_shape Gamma xs (Con_trm c) (flexible_pattern_view [])
  | pattern_shape_RigidApp (Gamma : ctx L) (xs : list name) (M : trm L) (M' : trm L) (v : pattern_view)
    (FUNCTION : pattern_shape Gamma xs M rigid_view)
    (ARGUMENT : pattern_shape Gamma xs M' v)
    : pattern_shape Gamma xs (App_trm M M') rigid_view
  | pattern_shape_FlexApp (Gamma : ctx L) (xs : list name) (M : trm L) (M' : trm L) (xs' : list name) (x : name)
    (FUNCTION : pattern_shape Gamma xs M (flexible_pattern_view xs'))
    (IN_SCOPE : L.In x xs)
    (ARGUMENT : convertible Gamma M' (Var_trm x))
    (DISTINCT : ~ L.In x xs')
    : pattern_shape Gamma xs (App_trm M M') (flexible_pattern_view (xs' ++ [x]))
  | pattern_shape_Lam (Gamma : ctx L) (xs : list name) (x : name) (A : typ L) (M : trm L) (v : pattern_view)
    (BODY : pattern_shape ((x, A) :: Gamma) (x :: xs) M v)
    : pattern_shape Gamma xs (Lam_trm x A M) abstraction_view.

Lemma inspect_pattern_sound (Gamma : ctx L) (xs : list name) (M : trm L) (v : pattern_view)
  (VIEW : inspect_pattern Gamma xs M = Some v)
  : pattern_shape Gamma xs M v.
Proof.
  revert Gamma xs v VIEW. induction M as [x | M IH M' IH' | x A M IH | c]; intros Gamma xs v VIEW; simpl in VIEW.
  - inv VIEW. econs.
  - destruct (inspect_pattern Gamma xs M) as [[ | xs' | ] | ] eqn: FUNCTION; try discriminate.
    + destruct (inspect_pattern Gamma xs M') as [v' | ] eqn: ARGUMENT; [ | discriminate].
      inv VIEW. eapply pattern_shape_RigidApp with (v := v').
      * now apply IH.
      * now apply IH'.
    + destruct (eta_variable Gamma xs M') as [x | ] eqn: ARGUMENT; [ | discriminate].
      simpl in VIEW.
      destruct (in_dec name_hasEqDec x xs') as [IN | NOT_IN]; [discriminate | ].
      inv VIEW. obtain (IN_SCOPE & EQUAL) with ARGUMENT by eta_variable_sound.
      eapply pattern_shape_FlexApp; [now apply IH | exact IN_SCOPE | exact EQUAL | exact NOT_IN].
  - destruct (inspect_pattern ((x, A) :: Gamma) (x :: xs) M) as [v' | ] eqn: BODY; [ | discriminate].
    inv VIEW. eapply pattern_shape_Lam with (v := v'). now apply IH.
  - destruct (is_flexible c) eqn: FLEXIBLE; inv VIEW.
    + now eapply pattern_shape_Flex.
    + now eapply pattern_shape_Con.
Qed.

Lemma inspect_pattern_complete (Gamma : ctx L) (xs : list name) (M : trm L) (v : pattern_view)
  (SHAPE : pattern_shape Gamma xs M v)
  : inspect_pattern Gamma xs M = Some v.
Proof.
  induction SHAPE; simpl.
  - reflexivity.
  - now rewrite RIGID.
  - now rewrite FLEXIBLE.
  - now rewrite IHSHAPE1, IHSHAPE2.
  - rewrite IHSHAPE.
    assert (ARGUMENT' : eta_variable Gamma xs M' = Some x) by now rewrite eta_variable_spec.
    rewrite ARGUMENT'. simpl. destruct (in_dec name_hasEqDec x xs') as [IN | NOT_IN]; [contradiction | reflexivity].
  - now rewrite IHSHAPE.
Qed.

Corollary inspect_pattern_spec (Gamma : ctx L) (xs : list name) (M : trm L) (v : pattern_view)
  : inspect_pattern Gamma xs M = Some v <-> pattern_shape Gamma xs M v.
Proof.
  split; [apply inspect_pattern_sound | apply inspect_pattern_complete].
Qed.

Variant flexible_spine_spec (Gamma : ctx L) (xs : list name) (M : trm L) (xs' : list name) : Prop :=
  | flexible_spine_spec_intro (c : L.(constants)) (Ms : list (trm L))
    (FLEXIBLE : is_flexible c = true)
    (SPINE : spine M = (Con_trm c, Ms))
    (ARGUMENTS : eta_variables Gamma xs Ms = Some xs')
    (DISTINCT : NoDup xs').

Lemma pattern_shape_flexible_spine (Gamma : ctx L) (xs : list name) (M : trm L) (v : pattern_view)
  (SHAPE : pattern_shape Gamma xs M v)
  : match v with flexible_pattern_view xs' => flexible_spine_spec Gamma xs M xs' | _ => True end.
Proof.
  induction SHAPE; simpl; try exact I.
  - eapply flexible_spine_spec_intro with (c := c) (Ms := []).
    + exact FLEXIBLE.
    + reflexivity.
    + reflexivity.
    + econs.
  - destruct IHSHAPE as [c Ms FLEXIBLE SPINE ARGUMENTS DISTINCT'].
    eapply flexible_spine_spec_intro with (c := c) (Ms := Ms ++ [M']).
    + exact FLEXIBLE.
    + simpl. now rewrite SPINE.
    + rewrite eta_variables_spec. apply Forall2_app.
      * now rewrite <- eta_variables_spec.
      * econs; [now split | econs].
    + apply NoDup_app.
      * exact DISTINCT'.
      * econs; [now simpl | econs].
      * intros x' IN. simpl. intros [EQ | FALSE]; [now subst x' | exact FALSE].
Qed.

Corollary inspect_pattern_flexible_spine (Gamma : ctx L) (xs : list name) (M : trm L) (xs' : list name)
  (VIEW : inspect_pattern Gamma xs M = Some (flexible_pattern_view xs'))
  : flexible_spine_spec Gamma xs M xs'.
Proof.
  obtain SHAPE with VIEW by inspect_pattern_sound. exact (pattern_shape_flexible_spine Gamma xs M (flexible_pattern_view xs') SHAPE).
Qed.

Variant pattern (Gamma : ctx L) (xs : list name) (M : trm L) : Prop :=
  | pattern_intro (v : pattern_view)
    (SHAPE : pattern_shape Gamma xs M v).

Definition patternb (Gamma : ctx L) (xs : list name) (M : trm L) : bool :=
  match inspect_pattern Gamma xs M with
  | Some _ => true
  | None => false
  end.

Lemma patternb_spec (Gamma : ctx L) (xs : list name) (M : trm L)
  : patternb Gamma xs M = true <-> pattern Gamma xs M.
Proof.
  unfold patternb. destruct (inspect_pattern Gamma xs M) as [v | ] eqn: VIEW.
  - split.
    + intros _. eapply pattern_intro with (v := v). now apply inspect_pattern_sound.
    + intros _. reflexivity.
  - split; [discriminate | ]. intros [v SHAPE].
    rewrite <- inspect_pattern_spec in SHAPE. congruence.
Qed.

End PATTERN_VIEWS.

Section EARLY_PATTERN_INPUT.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation symbol := (symbol (L := L)).

Definition context_names : ctx extended_language -> list name :=
  map fst.

Definition is_flexible_symbol (c : symbol) : bool :=
  match c with
  | external _ => false
  | flexible _ => true
  end.

Definition equation_patternb (E : equation (L := extended_language)) : bool :=
  patternb (L := extended_language) is_flexible_symbol E.(equation_context) (context_names E.(equation_context)) E.(equation_lhs) && patternb (L := extended_language) is_flexible_symbol E.(equation_context) (context_names E.(equation_context)) E.(equation_rhs).

Variant equation_pattern (E : equation (L := extended_language)) : Prop :=
  | equation_pattern_intro
    (LHS_PATTERN : pattern (L := extended_language) is_flexible_symbol E.(equation_context) (context_names E.(equation_context)) E.(equation_lhs))
    (RHS_PATTERN : pattern (L := extended_language) is_flexible_symbol E.(equation_context) (context_names E.(equation_context)) E.(equation_rhs)).

Lemma equation_patternb_spec (E : equation (L := extended_language))
  : equation_patternb E = true <-> equation_pattern E.
Proof.
  unfold equation_patternb. rewrite andb_true_iff, !patternb_spec.
  split; intros H; destruct H; now econs.
Qed.

End EARLY_PATTERN_INPUT.

Section KERNEL.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation check_meta_context := (check_meta_context (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).

Fixpoint type_arity (A : typ L) : nat :=
  match A with
  | bty _ _ => 0
  | (A -> A')%typ => S (type_arity A')
  end.

Fixpoint type_result (A : typ L) : typ L :=
  match A with
  | bty _ _ => A
  | (_ -> A')%typ => type_result A'
  end.

Definition term_nodes : term -> nat :=
  trm_size.

(** Membership stops at the first match. [in_dec] passes its recursive call
    as an argument, so [vm_compute] would compare against the whole list. *)
Fixpoint meta_member (X : meta) (Xs : list meta) : bool :=
  match Xs with
  | [] => false
  | X' :: Xs' => if meta_hasEqDec X X' then true else meta_member X Xs'
  end.

Definition flexible_view (Gamma : context) (M : term) : option (meta * list name) :=
  let '(M', Ms) := spine M in
  match M' with
  | Con_trm (flexible X) => do
    'xs <- eta_variables Gamma (context_names Gamma) Ms;
    if distinct_names xs && Nat.eqb (length xs) (type_arity (meta_signature X)) then ret (X, xs) else None
  | _ => None
  end.

Definition abstract_names (Gamma : context) (xs : list name) (M : term) : option term :=
  option_map (fun Psi => lams Psi M) (lookup_context Gamma xs).

Definition abstract_type (Gamma : context) (xs : list name) (A : typ L) : option (typ L) :=
  option_map (fun Psi => arrows (map snd Psi) A) (lookup_context Gamma xs).

Corollary abstract_names_cons (Gamma : context) (x : name) (xs : list name) (M : term)
  : abstract_names Gamma (x :: xs) M = liftM2 (@Lam_trm _ x) (L.lookup x Gamma) (abstract_names Gamma xs M).
Proof.
  unfold abstract_names. simpl. destruct (L.lookup x Gamma), (lookup_context Gamma xs); reflexivity.
Qed.

Corollary abstract_type_cons (Gamma : context) (x : name) (xs : list name) (A : typ L)
  : abstract_type Gamma (x :: xs) A = liftM2 (fun A' => fun A'' => (A' -> A'')%typ) (L.lookup x Gamma) (abstract_type Gamma xs A).
Proof.
  unfold abstract_type. simpl. destruct (L.lookup x Gamma), (lookup_context Gamma xs); reflexivity.
Qed.

Variant equation_fields (Gamma : context) (M : term) (M' : term) (E : equation (L := extended_language)) : Prop :=
  | equation_fields_intro
    (CONTEXT : E.(equation_context) = Gamma)
    (LHS : E.(equation_lhs) = M)
    (RHS : E.(equation_rhs) = M').

Definition check_equation_certified (Gamma : context) (M : term) (M' : term) : option (B.sig (equation (L := extended_language)) (equation_fields Gamma M M')).
Proof.
  destruct (infer_typing Gamma M) as [[A T] | ].
  - destruct (infer_typing Gamma M') as [[A' T'] | ].
    + destruct (typ_hasEqDec A A') as [EQ | NE].
      * subst A'.
        refine (Some {| B.proj1_sig := {| equation_context := Gamma; equation_type := A; equation_lhs := M; equation_rhs := M'; equation_lhs_typing := T tt; equation_rhs_typing := T' tt |}; B.proj2_sig := _ |}).
        econs; reflexivity.
      * exact None.
    + exact None.
  - exact None.
Defined.

Definition checked_equation (Gamma : context) (M : term) (M' : term) : option (equation (L := extended_language)) :=
  option_map B.proj1_sig (check_equation_certified Gamma M M').

Corollary checked_equation_fields (Gamma : context) (M : term) (M' : term) (E : equation (L := extended_language))
  (CHECK : checked_equation Gamma M M' = Some E)
  : equation_fields Gamma M M' E.
Proof.
  unfold checked_equation in CHECK. destruct (check_equation_certified Gamma M M') as [[E' FIELDS] | ]; inv CHECK. exact FIELDS.
Qed.

Definition _instantiate_closed_equation_checked (sigma : assignment) (E : equation (L := extended_language)) : option (equation (L := extended_language)) :=
  option_map normalise_equation (checked_equation E.(equation_context) (_instantiate_closed sigma E.(equation_lhs)) (_instantiate_closed sigma E.(equation_rhs))).

Fixpoint _instantiate_closed_problem_checked (sigma : assignment) (Es : problem) : option problem :=
  match Es with
  | [] => Some []
  | E :: Es =>
    liftM2 (@L.cons _) (_instantiate_closed_equation_checked sigma E) (_instantiate_closed_problem_checked sigma Es)
  end.

Fixpoint pair_equations (Gamma : context) (Ms : list term) (Ms' : list term) : option problem :=
  match Ms, Ms' with
  | [], [] => Some []
  | M :: Ms, M' :: Ms' =>
    liftM2 (@L.cons _) (checked_equation Gamma M M') (pair_equations Gamma Ms Ms')
  | _, _ => None
  end.

Variant kernel_failure : Type :=
  | invalid_problem
  | rigid_clash
  | occurs_cycle (X : meta)
  | scope_escape (x : name).

Variant pruning : Type :=
  | pruning_done
  | pruning_restrict (Gamma : context) (X : meta) (xs : list name) (xs' : list name)
  | pruning_failure (reason : kernel_failure).

Fixpoint prune_scan (M : term) (Gamma : context) (xs : list name) : pruning :=
  match fst (spine M) with
  | Con_trm (flexible _) =>
    match flexible_view Gamma M with
    | Some (X, xs') =>
      let xs'' := filter (fun x : name => name_member x xs) xs' in
      if Nat.eqb (length xs'') (length xs') then pruning_done else pruning_restrict Gamma X xs' xs''
    | None => pruning_failure invalid_problem
    end
  | _ =>
    match M with
    | Var_trm x => if name_member x xs then pruning_done else pruning_failure (scope_escape x)
    | Con_trm _ => pruning_done
    | App_trm M M' =>
      match prune_scan M Gamma xs with
      | pruning_done => prune_scan M' Gamma xs
      | result => result
      end
    | Lam_trm x A M => prune_scan M ((x, A) :: Gamma) (x :: xs)
    end
  end.

Fixpoint common_positions (xs : list name) (xs' : list name) : list name :=
  match xs, xs' with
  | x :: xs, x' :: xs' => if name_hasEqDec x x' then x :: common_positions xs xs' else common_positions xs xs'
  | _, _ => []
  end.

#[projections(primitive)]
Record kernel_state : Type :=
  mk_kernel_state
  { active_metas : list meta
  ; pending_equations : problem
  ; postponed_equations : problem
  ; accumulated_assignment : assignment
  ; next_meta : nat
  } as s.

Variant kernel_result : Type :=
  | kernel_next (s : kernel_state)
  | kernel_solved (sigma : assignment)
  | kernel_failed (reason : kernel_failure).

Definition replace_pending (s : kernel_state) (Es : problem) : kernel_state :=
  {|
    active_metas := s.(active_metas);
    pending_equations := Es;
    postponed_equations := s.(postponed_equations);
    accumulated_assignment := s.(accumulated_assignment);
    next_meta := s.(next_meta);
  |}.

Definition apply_assignment (s : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es : problem) : kernel_result :=
  match _instantiate_closed_problem_checked sigma (Es ++ s.(postponed_equations)) with
  | Some Es' => kernel_next {| active_metas := Xs; pending_equations := Es'; postponed_equations := []; accumulated_assignment := assignment_compose sigma s.(accumulated_assignment); next_meta := n |}
  | None => kernel_failed invalid_problem
  end.

Corollary type_arity_arrows (As : list (typ L)) (A : typ L)
  : type_arity (arrows As A) = length As + type_arity A.
Proof.
  induction As; simpl; lia.
Qed.

Corollary meta_signature_arity (X : meta)
  : type_arity (meta_signature X) = length (meta_context X) + type_arity (meta_type X).
Proof.
  unfold meta_signature. now rewrite type_arity_arrows, length_map.
Qed.

Definition _binding_image (X : meta) (M : term) : term :=
  apps M (map Var_trm (map fst (meta_context X))).

Definition _restriction_meta (n : nat) (Gamma : context) (xs : list name) (A : typ L) : option meta := do
  'Psi <- lookup_context Gamma xs;
  option_map (fun Psi' : meta_context_data => (n, (Psi', A))) (check_meta_context Psi).

Lemma _restriction_meta_fields (n : nat) (Gamma : context) (xs : list name) (A : typ L) (X : meta)
  (OBS : _restriction_meta n Gamma xs A = Some X)
  : meta_index X = n /\ meta_type X = A /\ map fst (meta_context X) = xs.
Proof.
  unfold _restriction_meta in OBS.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  simpl in OBS.
  destruct (check_meta_context Psi) as [Psi' | ] eqn: CHECK; [ | discriminate].
  injection OBS as <-. simpl. obtain EQ with CHECK by check_meta_context_sound.
  unfold meta_index, meta_type, meta_context. simpl. rewrite EQ.
  splits; [reflexivity | reflexivity | ]. now apply lookup_context_names with (Gamma := Gamma).
Qed.

Lemma _restriction_meta_signature (n : nat) (Gamma : context) (xs : list name) (A : typ L) (A' : typ L) (X : meta)
  (OBS : _restriction_meta n Gamma xs A = Some X)
  (TYPE : abstract_type Gamma xs A = Some A')
  : meta_signature X = A'.
Proof.
  unfold _restriction_meta in OBS. unfold abstract_type in TYPE.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  simpl in OBS.
  destruct (check_meta_context Psi) as [Psi' | ] eqn: CHECK; [ | discriminate].
  injection OBS as <-. injection TYPE as <-.
  unfold meta_signature, meta_context, meta_type. simpl.
  obtain EQ with CHECK by check_meta_context_sound. now rewrite EQ.
Qed.

Lemma _restriction_meta_arity (n : nat) (Gamma : context) (xs : list name) (A : typ L) (X : meta)
  (OBS : _restriction_meta n Gamma xs A = Some X)
  : type_arity (meta_signature X) = length xs + type_arity A.
Proof.
  obtain (INDEX & TYPE & NAMES) with OBS by _restriction_meta_fields.
  rewrite meta_signature_arity, TYPE. rewrite <- NAMES, length_map. reflexivity.
Qed.

Lemma _restriction_meta_complete (n : nat) (Gamma : context) (xs : list name) (A : typ L) (Psi : context)
  (FOUND : lookup_context Gamma xs = Some Psi)
  (NO_DUP : NoDup xs)
  : exists X : meta, _restriction_meta n Gamma xs A = Some X.
Proof.
  obtain NAMES with FOUND by lookup_context_names.
  assert (DISTINCT : NoDup (map fst Psi)) by now rewrite NAMES.
  pose proof (@check_meta_context_complete L Psi DISTINCT) as (Psi' & CHECK).
  unfold _restriction_meta. rewrite FOUND. simpl. rewrite CHECK. eexists. reflexivity.
Qed.

Definition bind_meta (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (M : term) (Es : problem) : kernel_result :=
  if meta_member X s.(active_metas) then
    match abstract_names Gamma xs M with
    | Some M' => apply_assignment s (single_assignment X (_binding_image X M')) (remove meta_hasEqDec X s.(active_metas)) s.(next_meta) Es
    | None => kernel_failed invalid_problem
    end
  else
    kernel_failed invalid_problem.

Definition restrict_meta (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (Es : problem) : kernel_result :=
  if meta_member X s.(active_metas) then
    match _restriction_meta s.(next_meta) Gamma xs' (type_result (meta_signature X)) with
    | Some X' =>
      match abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs')) with
      | Some M => apply_assignment s (single_assignment X (_binding_image X M)) (X' :: remove meta_hasEqDec X s.(active_metas)) (S s.(next_meta)) Es
      | None => kernel_failed invalid_problem
      end
    | None => kernel_failed invalid_problem
    end
  else
    kernel_failed invalid_problem.

Definition solve_flexible (s : kernel_state) (E : equation (L := extended_language)) (Es : problem) (X : meta) (xs : list name) (M : term) : kernel_result :=
  match flexible_view E.(equation_context) M with
  | Some (X', xs') =>
    if meta_hasEqDec X X' then
      if list_eq_dec name_hasEqDec xs xs' then
        kernel_next (replace_pending s Es)
      else
        restrict_meta s E.(equation_context) X xs (common_positions xs xs') Es
    else
      match prune_scan M E.(equation_context) xs with
      | pruning_done => bind_meta s E.(equation_context) X xs M Es
      | pruning_restrict Gamma X'' xs'' xs''' => restrict_meta s Gamma X'' xs'' xs''' (E :: Es)
      | pruning_failure reason => kernel_failed reason
      end
  | None =>
    if meta_member X (metas M) then
      kernel_failed (occurs_cycle X)
    else
      match prune_scan M E.(equation_context) xs with
      | pruning_done => bind_meta s E.(equation_context) X xs M Es
      | pruning_restrict Gamma X' xs' xs'' => restrict_meta s Gamma X' xs' xs'' (E :: Es)
      | pruning_failure reason => kernel_failed reason
      end
  end.

Definition rigid_head_equal (M : term) (M' : term) : bool :=
  match M, M' with
  | Var_trm x, Var_trm x' => if name_hasEqDec x x' then true else false
  | Con_trm (external c), Con_trm (external c') => if L.(StlcLang.constants_hasEqDec) c c' then true else false
  | _, _ => false
  end.

Definition solve_rigid (s : kernel_state) (E : equation (L := extended_language)) (Es : problem) : kernel_result :=
  let '(M, Ms) := spine E.(equation_lhs) in
  let '(M', Ms') := spine E.(equation_rhs) in
  if rigid_head_equal M M' then
    match pair_equations E.(equation_context) Ms Ms' with
    | Some Es' => kernel_next (replace_pending s (Es' ++ Es))
    | None => kernel_failed invalid_problem
    end
  else
    kernel_failed rigid_clash.

Definition solve_heads (s : kernel_state) (E : equation (L := extended_language)) (Es : problem) : kernel_result :=
  match flexible_view E.(equation_context) E.(equation_lhs) with
  | Some (X, xs) => solve_flexible s E Es X xs E.(equation_rhs)
  | None =>
    match flexible_view E.(equation_context) E.(equation_rhs) with
    | Some (X, xs) => solve_flexible s E Es X xs E.(equation_lhs)
    | None => solve_rigid s E Es
    end
  end.

Definition rigid_atomb (M : term) : bool :=
  match fst (spine M) with
  | Var_trm _ => true
  | Con_trm (external _) => true
  | _ => false
  end.

Definition equation_readyb (E : equation (L := extended_language)) : bool :=
  match E.(equation_lhs), E.(equation_rhs) with
  | Lam_trm _ _ _, Lam_trm _ _ _ => true
  | _, _ => equation_patternb E || (rigid_atomb E.(equation_lhs) && rigid_atomb E.(equation_rhs))
  end.

Definition postpone_equation (s : kernel_state) (E : equation (L := extended_language)) (Es : problem) : kernel_state :=
  {|
    active_metas := s.(active_metas);
    pending_equations := Es;
    postponed_equations := E :: s.(postponed_equations);
    accumulated_assignment := s.(accumulated_assignment);
    next_meta := s.(next_meta);
  |}.

Definition kernel_step (s : kernel_state) : kernel_result :=
  match s.(pending_equations) with
  | [] => if L.null s.(postponed_equations) then kernel_solved s.(accumulated_assignment) else kernel_failed invalid_problem
  | E :: Es =>
    if equation_equalb E then
      kernel_next (replace_pending s Es)
    else if equation_readyb E then
      match E.(equation_lhs), E.(equation_rhs) with
      | Lam_trm x A M, Lam_trm x' A' M' =>
        if typ_hasEqDec A A' then
          let x'' := Name.fresh_nm_variant1 (context_names E.(equation_context) ++ FVs M ++ FVs M' ++ [x; x']) in
          match checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M') with
          | Some E' => kernel_next (replace_pending s (E' :: Es))
          | None => kernel_failed invalid_problem
          end
        else
          kernel_failed invalid_problem
      | Lam_trm _ _ _, _ => kernel_failed invalid_problem
      | _, Lam_trm _ _ _ => kernel_failed invalid_problem
      | _, _ => solve_heads s E Es
      end
    else
      kernel_next (postpone_equation s E Es)
  end.

Fixpoint active_weight (Xs : list meta) : nat :=
  match Xs with
  | [] => 0
  | X :: Xs => S (type_arity (meta_signature X) + active_weight Xs)
  end.

Fixpoint problem_nodes (Es : problem) : nat :=
  match Es with
  | [] => 0
  | E :: Es => term_nodes E.(equation_lhs) + term_nodes E.(equation_rhs) + problem_nodes Es
  end.

Definition kernel_measure (s : kernel_state) : nat * nat :=
  (active_weight s.(active_metas), problem_nodes s.(pending_equations)).

Lemma meta_member_spec (X : meta) (Xs : list meta)
  : meta_member X Xs = true <-> In X Xs.
Proof.
  induction Xs as [ | X' Xs IH]; simpl.
  - split; [discriminate | contradiction].
  - destruct (meta_hasEqDec X X') as [EQ | NE].
    + subst X'. split; [intros _; now left | reflexivity].
    + rewrite IH. split; [now right | ].
      intros [EQ | IN]; [congruence | exact IN].
Qed.

Lemma active_weight_remove_le (X : meta) (Xs : list meta)
  : active_weight (remove meta_hasEqDec X Xs) <= active_weight Xs.
Proof.
  induction Xs as [ | X' Xs IH]; simpl; [lia | ].
  destruct (meta_hasEqDec X X'); simpl; lia.
Qed.

Lemma active_weight_remove_lt (X : meta) (Xs : list meta)
  (IN : In X Xs)
  : S (type_arity (meta_signature X)) + active_weight (remove meta_hasEqDec X Xs) <= active_weight Xs.
Proof.
  induction Xs as [ | X' Xs IH]; simpl in *; [contradiction | ].
  destruct (meta_hasEqDec X X') as [EQ | NE].
  - subst X'. pose proof (active_weight_remove_le X Xs) as LE. lia.
  - destruct IN as [EQ | IN]; [congruence | ]. simpl. obtain LE with IN by IH. lia.
Qed.

Lemma abstract_type_arity (Gamma : context) (xs : list name) (A : typ L) (A' : typ L)
  (OBS : abstract_type Gamma xs A = Some A')
  : type_arity A' = length xs + type_arity A.
Proof.
  unfold abstract_type in OBS.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection OBS as <-. obtain NAMES with FOUND by lookup_context_names.
  rewrite <- NAMES, length_map. clear NAMES FOUND.
  induction Psi as [ | [x A'] Psi IH]; simpl; lia.
Qed.

Corollary type_result_arity (A : typ L)
  : type_arity (type_result A) = 0.
Proof.
  induction A; simpl; assumption || reflexivity.
Qed.

Corollary term_nodes_positive (M : term)
  : 0 < term_nodes M.
Proof.
  destruct M; simpl; lia.
Qed.

Corollary subst1_spec_preserves_nodes (x : name) (M : term) (M' : term) (M'' : term)
  (SUBST : subst1_spec x M M' M'')
  : term_nodes M = 1 -> term_nodes M'' = term_nodes M'.
Proof.
  eapply subst1_spec_preserves_size. exact SUBST.
Qed.

Corollary subst1_preserves_nodes (x : name) (x' : name) (M : term)
  : term_nodes (subst1 x (Var_trm x') M) = term_nodes M.
Proof.
  apply subst1_preserves_size.
Qed.

Lemma flexible_view_arity (Gamma : context) (M : term) (X : meta) (xs : list name)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  : length xs = type_arity (meta_signature X).
Proof.
  unfold flexible_view in VIEW. destruct (spine M) as [M' Ms].
  destruct M' as [x | M' M'' | x A M' | [c | X']]; try discriminate.
  destruct (eta_variables Gamma (context_names Gamma) Ms) as [xs' | ] eqn: ARGS; [ | discriminate].
  simpl in VIEW.
  destruct (distinct_names xs' && Nat.eqb (length xs') (type_arity (meta_signature X'))) eqn: GOOD; [ | discriminate].
  inv VIEW. rewrite andb_true_iff in GOOD. destruct GOOD as (DISTINCT & ARITY).
  now rewrite <- Nat.eqb_eq.
Qed.

Lemma common_positions_le (xs : list name) (xs' : list name)
  : length (common_positions xs xs') <= length xs.
Proof.
  revert xs'. induction xs as [ | x xs IH]; intros [ | x' xs']; simpl; try lia.
  destruct (name_hasEqDec x x'); simpl; pose proof (IH xs') as LE; lia.
Qed.

Lemma common_positions_lt (xs : list name) (xs' : list name)
  (LENGTH : length xs = length xs')
  (NE : xs ≠ xs')
  : length (common_positions xs xs') < length xs.
Proof.
  revert xs' LENGTH NE. induction xs as [ | x xs IH]; intros [ | x' xs'] LENGTH NE; simpl in *; try congruence.
  destruct (name_hasEqDec x x') as [EQ | NE']; simpl.
  - subst x'. assert (TAIL_NE : xs ≠ xs') by now intros EQ; subst xs'.
    assert (TAIL_LENGTH : length xs = length xs') by lia.
    obtain LT with TAIL_LENGTH TAIL_NE by IH. lia.
  - pose proof (common_positions_le xs xs') as LE. lia.
Qed.

Lemma prune_scan_restrict_arity (M : term) (Gamma : context) (xs : list name) (Gamma' : context) (X : meta) (xs' : list name) (xs'' : list name)
  (SCAN : prune_scan M Gamma xs = pruning_restrict Gamma' X xs' xs'')
  : length xs'' < type_arity (meta_signature X).
Proof.
  revert Gamma xs Gamma' X xs' xs'' SCAN. induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros Gamma xs Gamma' X' xs' xs'' SCAN; simpl in SCAN.
  - destruct (name_member x xs); discriminate.
  - destruct (spine M) as [M'' Ms] eqn: SPINE. simpl in SCAN.
    destruct M'' as [x | M'' M''' | x A M'' | [c | X'']]; simpl in SCAN.
    + destruct (prune_scan M Gamma xs) as [ | Gamma'' X''' xs''' xs'''' | reason] eqn: FIRST.
      * eapply IH'. exact SCAN.
      * inv SCAN. eapply IH. exact FIRST.
      * discriminate.
    + destruct (prune_scan M Gamma xs) as [ | Gamma'' X''' xs''' xs'''' | reason] eqn: FIRST.
      * eapply IH'. exact SCAN.
      * inv SCAN. eapply IH. exact FIRST.
      * discriminate.
    + destruct (prune_scan M Gamma xs) as [ | Gamma'' X''' xs''' xs'''' | reason] eqn: FIRST.
      * eapply IH'. exact SCAN.
      * inv SCAN. eapply IH. exact FIRST.
      * discriminate.
    + destruct (prune_scan M Gamma xs) as [ | Gamma'' X''' xs''' xs'''' | reason] eqn: FIRST.
      * eapply IH'. exact SCAN.
      * inv SCAN. eapply IH. exact FIRST.
      * discriminate.
    + unfold flexible_view in SCAN. simpl in SCAN. rewrite SPINE in SCAN. simpl in SCAN.
      destruct (eta_variables Gamma (context_names Gamma) (Ms ++ [M'])) as [ys | ] eqn: ARGS; [ | discriminate].
      simpl in SCAN.
      destruct (distinct_names ys && Nat.eqb (length ys) (type_arity (meta_signature X''))) eqn: GOOD; [ | discriminate].
      destruct (Nat.eqb (length (filter (fun x' : name => name_member x' xs) ys)) (length ys)) eqn: SAME; [discriminate | ].
      rewrite andb_true_iff in GOOD. destruct GOOD as (DISTINCT & ARITY).
      rewrite Nat.eqb_eq in ARITY. rewrite Nat.eqb_neq in SAME.
      pose proof (filter_length (fun x' : name => name_member x' xs) ys) as LE. inv SCAN. lia.
  - eapply IH. exact SCAN.
  - discriminate.
  - unfold flexible_view in SCAN. simpl in SCAN.
    destruct (type_arity (meta_signature X)); discriminate.
Qed.

Corollary apply_assignment_weight (s : kernel_state) (sigma : assignment) (Xs : list meta) (n : nat) (Es : problem) (s' : kernel_state)
  (STEP : apply_assignment s sigma Xs n Es = kernel_next s')
  : active_weight s'.(active_metas) = active_weight Xs.
Proof.
  unfold apply_assignment in STEP. destruct (_instantiate_closed_problem_checked sigma (Es ++ s.(postponed_equations))); inv STEP. reflexivity.
Qed.

Lemma bind_meta_decreases (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (M : term) (Es : problem) (s' : kernel_state)
  (STEP : bind_meta s Gamma X xs M Es = kernel_next s')
  : active_weight s'.(active_metas) < active_weight s.(active_metas).
Proof.
  unfold bind_meta in STEP. destruct (meta_member X s.(active_metas)) eqn: ACTIVE; [ | discriminate].
  destruct (abstract_names Gamma xs M) as [M' | ] eqn: ABSTRACT; [ | discriminate].
  obtain WEIGHT with STEP by apply_assignment_weight. rewrite WEIGHT.
  rewrite meta_member_spec in ACTIVE. obtain LE with ACTIVE by active_weight_remove_lt. lia.
Qed.

Lemma restrict_meta_decreases (s : kernel_state) (Gamma : context) (X : meta) (xs : list name) (xs' : list name) (Es : problem) (s' : kernel_state)
  (ARITY : length xs' < type_arity (meta_signature X))
  (STEP : restrict_meta s Gamma X xs xs' Es = kernel_next s')
  : active_weight s'.(active_metas) < active_weight s.(active_metas).
Proof.
  unfold restrict_meta in STEP. destruct (meta_member X s.(active_metas)) eqn: ACTIVE; [ | discriminate].
  destruct (_restriction_meta s.(next_meta) Gamma xs' (type_result (meta_signature X))) as [X' | ] eqn: FRESH; [ | discriminate].
  destruct (abstract_names Gamma xs (apps (@Con_trm extended_language (flexible X')) (map (@Var_trm extended_language) xs'))) as [M | ] eqn: ABSTRACT; [ | discriminate].
  obtain WEIGHT with STEP by apply_assignment_weight. rewrite WEIGHT. simpl.
  obtain ARITY' with FRESH by _restriction_meta_arity. rewrite type_result_arity in ARITY'.
  rewrite meta_member_spec in ACTIVE. obtain LE with ACTIVE by active_weight_remove_lt. lia.
Qed.

Lemma discard_equation_decreases (s : kernel_state) (E : equation (L := extended_language)) (Es : problem)
  (PENDING : s.(pending_equations) = E :: Es)
  : lexlt (kernel_measure (replace_pending s Es)) (kernel_measure s).
Proof.
  apply lexlt_snd; [reflexivity | ]. unfold kernel_measure. simpl.
  rewrite PENDING. simpl. pose proof (term_nodes_positive E.(equation_lhs)) as POSITIVE. lia.
Qed.

Lemma solve_flexible_decreases (s : kernel_state) (E : equation (L := extended_language)) (Es : problem) (X : meta) (xs : list name) (M : term) (s' : kernel_state)
  (PENDING : s.(pending_equations) = E :: Es)
  (ARITY : length xs = type_arity (meta_signature X))
  (STEP : solve_flexible s E Es X xs M = kernel_next s')
  : lexlt (kernel_measure s') (kernel_measure s).
Proof.
  unfold solve_flexible in STEP. destruct (flexible_view E.(equation_context) M) as [[X' xs'] | ] eqn: VIEW.
  - destruct (meta_hasEqDec X X') as [EQ | NE].
    + subst X'. destruct (list_eq_dec name_hasEqDec xs xs') as [EQ | NE].
      * inv STEP. now apply discard_equation_decreases with (E := E).
      * apply lexlt_fst. unfold kernel_measure. simpl. eapply restrict_meta_decreases; [ | exact STEP].
        obtain ARITY' with VIEW by flexible_view_arity.
        assert (LENGTH : length xs = length xs') by lia.
        obtain LT with LENGTH NE by common_positions_lt. lia.
    + destruct (prune_scan M E.(equation_context) xs) as [ | Gamma X'' xs'' xs''' | reason] eqn: SCAN; [ | | discriminate].
      * apply lexlt_fst. unfold kernel_measure. simpl. eapply bind_meta_decreases. exact STEP.
      * apply lexlt_fst. unfold kernel_measure. simpl. eapply restrict_meta_decreases; [ | exact STEP].
        eapply prune_scan_restrict_arity. exact SCAN.
  - destruct (meta_member X (metas M)); [discriminate | ].
    destruct (prune_scan M E.(equation_context) xs) as [ | Gamma X' xs' xs'' | reason] eqn: SCAN; [ | | discriminate].
    + apply lexlt_fst. unfold kernel_measure. simpl. eapply bind_meta_decreases. exact STEP.
    + apply lexlt_fst. unfold kernel_measure. simpl. eapply restrict_meta_decreases; [ | exact STEP].
      eapply prune_scan_restrict_arity. exact SCAN.
Qed.

Fixpoint terms_nodes (Ms : list term) : nat :=
  match Ms with
  | [] => 0
  | M :: Ms => term_nodes M + terms_nodes Ms
  end.

Corollary checked_equation_nodes (Gamma : context) (M : term) (M' : term) (E : equation (L := extended_language))
  (CHECK : checked_equation Gamma M M' = Some E)
  : term_nodes E.(equation_lhs) + term_nodes E.(equation_rhs) = term_nodes M + term_nodes M'.
Proof.
  obtain [CONTEXT LHS RHS] with CHECK by checked_equation_fields. now rewrite LHS, RHS.
Qed.

Lemma pair_equations_nodes (Gamma : context) (Ms : list term) (Ms' : list term) (Es : problem)
  (PAIRS : pair_equations Gamma Ms Ms' = Some Es)
  : problem_nodes Es = terms_nodes Ms + terms_nodes Ms'.
Proof.
  revert Ms' Es PAIRS. induction Ms as [ | M Ms IH]; intros [ | M' Ms'] Es PAIRS; simpl in PAIRS; try discriminate.
  - inv PAIRS. reflexivity.
  - destruct (checked_equation Gamma M M') as [E | ] eqn: CHECK; [ | discriminate].
    destruct (pair_equations Gamma Ms Ms') as [Es' | ] eqn: REST; [ | discriminate].
    inv PAIRS. simpl. rewrite checked_equation_nodes with (Gamma := Gamma) (M := M) (M' := M') by exact CHECK.
    assert (NODES : problem_nodes Es' = terms_nodes Ms + terms_nodes Ms') by now apply IH.
    lia.
Qed.

Lemma apps_nodes (M : term) (Ms : list term)
  : term_nodes (apps M Ms) = term_nodes M + length Ms + terms_nodes Ms.
Proof.
  revert M. induction Ms as [ | M' Ms IH]; intros M; simpl; [lia | ].
  rewrite IH. simpl. lia.
Qed.

Lemma spine_nodes (M : term)
  : term_nodes M = term_nodes (fst (spine M)) + length (snd (spine M)) + terms_nodes (snd (spine M)).
Proof.
  pose proof (apps_nodes (fst (spine M)) (snd (spine M))) as NODES.
  now rewrite spine_reconstruct in NODES.
Qed.

Corollary problem_nodes_app (Es : problem) (Es' : problem)
  : problem_nodes (Es ++ Es') = problem_nodes Es + problem_nodes Es'.
Proof.
  induction Es; simpl; lia.
Qed.

Lemma solve_rigid_decreases (s : kernel_state) (E : equation (L := extended_language)) (Es : problem) (s' : kernel_state)
  (PENDING : s.(pending_equations) = E :: Es)
  (STEP : solve_rigid s E Es = kernel_next s')
  : lexlt (kernel_measure s') (kernel_measure s).
Proof.
  unfold solve_rigid in STEP.
  destruct (spine E.(equation_lhs)) as [M Ms] eqn: SPINE.
  destruct (spine E.(equation_rhs)) as [M' Ms'] eqn: SPINE'.
  destruct (rigid_head_equal M M'); [ | discriminate].
  destruct (pair_equations E.(equation_context) Ms Ms') as [Es' | ] eqn: PAIRS; [ | discriminate].
  inv STEP. apply lexlt_snd; [reflexivity | ]. unfold kernel_measure. simpl. rewrite PENDING. simpl.
  rewrite problem_nodes_app. rewrite pair_equations_nodes with (Gamma := E.(equation_context)) (Ms := Ms) (Ms' := Ms') by exact PAIRS.
  pose proof (spine_nodes E.(equation_lhs)) as NODES. rewrite SPINE in NODES. simpl in NODES.
  pose proof (spine_nodes E.(equation_rhs)) as NODES'. rewrite SPINE' in NODES'. simpl in NODES'.
  pose proof (term_nodes_positive M) as POSITIVE. lia.
Qed.

Lemma solve_heads_decreases (s : kernel_state) (E : equation (L := extended_language)) (Es : problem) (s' : kernel_state)
  (PENDING : s.(pending_equations) = E :: Es)
  (STEP : solve_heads s E Es = kernel_next s')
  : lexlt (kernel_measure s') (kernel_measure s).
Proof.
  unfold solve_heads in STEP.
  destruct (flexible_view E.(equation_context) E.(equation_lhs)) as [[X xs] | ] eqn: VIEW.
  - eapply solve_flexible_decreases; [exact PENDING | | exact STEP].
    eapply flexible_view_arity. exact VIEW.
  - destruct (flexible_view E.(equation_context) E.(equation_rhs)) as [[X xs] | ] eqn: VIEW'.
    + eapply solve_flexible_decreases; [exact PENDING | | exact STEP].
      eapply flexible_view_arity. exact VIEW'.
    + eapply solve_rigid_decreases; [exact PENDING | exact STEP].
Qed.

Lemma kernel_step_decreases (s : kernel_state) (s' : kernel_state)
  (STEP : kernel_step s = kernel_next s')
  : lexlt (kernel_measure s') (kernel_measure s).
Proof.
  unfold kernel_step in STEP. destruct s.(pending_equations) as [ | E Es] eqn: PENDING.
  - destruct (L.null s.(postponed_equations)); discriminate.
  - destruct (equation_equalb E).
    + inv STEP. now apply discard_equation_decreases with (E := E).
    + destruct (equation_readyb E).
      * destruct E.(equation_lhs) as [x | M M' | x A M | c] eqn: LHS; destruct E.(equation_rhs) as [x' | M'' M''' | x' A' M'''' | c'] eqn: RHS; try discriminate; try (eapply solve_heads_decreases; [exact PENDING | exact STEP]).
        destruct (typ_hasEqDec A A'); [ | discriminate].
        set (x'' := Name.fresh_nm_variant1 (context_names E.(equation_context) ++ FVs M ++ FVs M'''' ++ [x; x'])) in STEP.
        destruct (checked_equation ((x'', A) :: E.(equation_context)) (subst1 x (Var_trm x'') M) (subst1 x' (Var_trm x'') M'''')) as [E' | ] eqn: CHECK; [ | discriminate].
        inv STEP. apply lexlt_snd; [reflexivity | ]. unfold kernel_measure. simpl. rewrite PENDING. simpl.
        obtain NODES with CHECK by checked_equation_nodes. rewrite !subst1_preserves_nodes in NODES.
        rewrite LHS, RHS. simpl. lia.
      * inv STEP. change (lexlt (kernel_measure (replace_pending s Es)) (kernel_measure s)).
        now apply discard_equation_decreases with (E := E).
Qed.

Definition kernel_relation (s : kernel_state) (s' : kernel_state) : Prop :=
  kernel_step s = kernel_next s'.

Lemma kernel_relation_well_founded
  : well_founded (fun s' : kernel_state => fun s : kernel_state => kernel_relation s s').
Proof.
  eapply wf_incl.
  - intros s' s STEP. eapply kernel_step_decreases. exact STEP.
  - exact (relation_on_image_liftsWellFounded lexlt kernel_measure lexlt_wf).
Defined.

Variant kernel_answer : Type :=
  | answer_solved (sigma : assignment)
  | answer_failed (reason : kernel_failure).

Definition answer_is_solved (answer : kernel_answer) : bool :=
  match answer with
  | answer_solved _ => true
  | answer_failed _ => false
  end.

Definition answer_assignment (answer : kernel_answer)
  (SUCCESS : answer_is_solved answer = true)
  : assignment.
Proof.
  destruct answer as [sigma | reason].
  - exact sigma.
  - discriminate SUCCESS.
Defined.

Lemma answer_assignment_spec (answer : kernel_answer)
  (SUCCESS : answer_is_solved answer = true)
  : answer = answer_solved (answer_assignment answer SUCCESS).
Proof.
  destruct answer as [sigma | reason].
  - reflexivity.
  - discriminate SUCCESS.
Qed.

Definition kernel_transition (s : kernel_state) : kernel_state + kernel_answer :=
  match kernel_step s with
  | kernel_next s' => inl s'
  | kernel_solved sigma => inr (answer_solved sigma)
  | kernel_failed reason => inr (answer_failed reason)
  end.

Lemma kernel_transition_normal (s : kernel_state)
  : SN.sn (SN.step_relation kernel_transition) s.
Proof.
  eapply SN.inverse_image_sn with (R' := fun p : nat * nat => fun p' : nat * nat => lexlt p' p) (f := kernel_measure).
  - intros s' s'' NEXT. unfold SN.step_relation, kernel_transition in NEXT.
    destruct (kernel_step s') as [s''' | sigma | reason] eqn: STEP; inv NEXT.
    eapply kernel_step_decreases. exact STEP.
  - exact (SN.sn_of_wf lexlt_wf (kernel_measure s)).
Defined.

Definition run_kernel (s : kernel_state) : kernel_answer :=
  SN.run kernel_transition s (SN.sn_intro_deferred 50 (fun _ : unit => kernel_transition_normal s)).

Corollary run_kernel_deferred (s : kernel_state)
  : run_kernel s = SN.run kernel_transition s (kernel_transition_normal s).
Proof.
  apply SN.run_pirrel.
Qed.

Corollary run_kernel_evaluates (s : kernel_state)
  : SN.evaluates kernel_transition s (run_kernel s).
Proof.
  apply SN.run_sound.
Qed.

Corollary run_kernel_spec (s : kernel_state) (answer : kernel_answer)
  : run_kernel s = answer <-> SN.evaluates kernel_transition s answer.
Proof.
  now setoid_rewrite SN.run_spec.
Qed.

End KERNEL.

Section LAMS_EQUALITY_LOOKUPS.

Context {L : language}.

Lemma lams_equality_lookups (Gamma : ctx L) (Psi : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  (LOOKUPS : forall x : name, forall A' : typ L, In (x, A') Psi -> Lookup x A' Gamma)
  : Gamma ⊢ lams Psi M = lams Psi M' ⦂ arrows (map snd Psi) A.
Proof.
  revert LOOKUPS. induction Psi as [ | [x A'] Psi IH]; intros LOOKUPS; simpl.
  - exact EQUAL.
  - apply equality_Lam_same. eapply equality_weakening.
    + apply IH. intros x' A'' IN. apply LOOKUPS. now right.
    + apply _lams_lookup_shadow. apply LOOKUPS. now left.
Qed.

End LAMS_EQUALITY_LOOKUPS.

Section CONTEXTUAL_BINDING.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).

Lemma _binding_image_spine (X : meta)
  : @spine_typing extended_language (meta_context X) (meta_signature X) (map Var_trm (map fst (meta_context X))) (meta_type X).
Proof.
  apply @spine_typing_variables with (L := extended_language).
  intros x A IN. apply LookupProp_to_Lookup.
  apply LookupProp_nodup; [exact (meta_context_nodup X) | exact IN].
Defined.

Lemma _binding_image_typing (X : meta) (C : term)
  (TYPING : Typing [] C (meta_signature X))
  : @Typing extended_language (meta_context X) (_binding_image X C) (meta_type X).
Proof.
  unfold _binding_image. eapply spine_typing_apps; [exact (_binding_image_spine X) | ].
  eapply Typing_weakening; [exact TYPING | ]. intros x A LOOKUP. inv LOOKUP.
Defined.

Lemma _binding_image_close (X : meta) (C : term)
  (TYPING : Typing [] C (meta_signature X))
  : [] ⊢ @lams extended_language (meta_context X) (_binding_image X C) = C ⦂ meta_signature X.
Proof.
  unfold _binding_image. apply @lams_eta with (L := extended_language).
  - exact (meta_context_nodup X).
  - intros x IN. rewrite <- not_true_iff_false. intros FREE.
    obtain (A & [LOOKUP]) with TYPING FREE by typing_free_lookup. inv LOOKUP.
  - exact TYPING.
Qed.

Lemma _binding_image_open (X : meta) (M : term)
  (TYPING : @Typing extended_language (meta_context X) M (meta_type X))
  : @equality extended_language (meta_context X) (_binding_image X (@lams extended_language (meta_context X) M)) M (meta_type X).
Proof.
  unfold _binding_image. apply @lams_beta_variables with (L := extended_language); [exact TYPING | ].
  intros x A IN. apply LookupProp_to_Lookup.
  rewrite LookupProp_nodup; [exact IN | exact (meta_context_nodup X)].
Qed.

Corollary _binding_image_instantiate (sigma : assignment) (X : meta) (C : term)
  : _instantiate_closed sigma (_binding_image X C) = _binding_image X (_instantiate_closed sigma C).
Proof.
  unfold _binding_image. rewrite _instantiate_closed_apps, map_map. reflexivity.
Qed.

Lemma _binding_image_congr (X : meta) (C : term) (C' : term)
  (EQUAL : [] ⊢ C = C' ⦂ meta_signature X)
  : @equality extended_language (meta_context X) (_binding_image X C) (_binding_image X C') (meta_type X).
Proof.
  unfold _binding_image. eapply spine_typing_head_congr; [exact (_binding_image_spine X) | ].
  eapply equality_weakening; [exact EQUAL | ]. intros x A LOOKUP. inv LOOKUP.
Qed.

Lemma _binding_image_congr_iff (X : meta) (C : term) (C' : term)
  (TYPING : Typing [] C (meta_signature X))
  (TYPING' : Typing [] C' (meta_signature X))
  : ([] ⊢ C = C' ⦂ meta_signature X) <-> @equality extended_language (meta_context X) (_binding_image X C) (_binding_image X C') (meta_type X).
Proof.
  split; [apply _binding_image_congr | intros EQUAL].
  eapply equality_transitive.
  - apply equality_symmetric. exact (_binding_image_close X C TYPING).
  - eapply equality_transitive.
    + apply @lams_closed_equality with (L := extended_language); [exact (meta_context_nodup X) | exact EQUAL].
    + exact (_binding_image_close X C' TYPING').
Qed.

Lemma _binding_image_factor (sigma : assignment) (X : meta) (C : term)
  (TYPED : assignment_typed sigma)
  (BINDING : [] ⊢ @lams extended_language (meta_context X) (sigma X) = _instantiate_closed sigma C ⦂ meta_signature X)
  : @equality extended_language (meta_context X) (sigma X) (_instantiate_closed sigma (_binding_image X C)) (meta_type X).
Proof.
  rewrite _binding_image_instantiate. eapply equality_transitive.
  - apply equality_symmetric. exact (_binding_image_open X (sigma X) (TYPED X)).
  - apply _binding_image_congr. exact BINDING.
Qed.

Corollary _binding_image_single_typed (X : meta) (C : term)
  (TYPING : Typing [] C (meta_signature X))
  : assignment_typed (single_assignment X (_binding_image X C)).
Proof.
  apply single_assignment_typed. exact (_binding_image_typing X C TYPING).
Defined.

Lemma _binding_image_apply (X : meta) (C : term) (Gamma : context) (us : list term) (A : term_type)
  (TYPING : Typing [] C (meta_signature X))
  (ARGUMENTS : spine_typing Gamma (meta_signature X) us A)
  : Gamma ⊢ apps (@lams extended_language (meta_context X) (_binding_image X C)) us = apps C us ⦂ A.
Proof.
  eapply spine_typing_head_congr; [exact ARGUMENTS | ].
  eapply equality_weakening.
  - exact (_binding_image_close X C TYPING).
  - intros x A' LOOKUP. inv LOOKUP.
Qed.

Lemma _binding_image_evaluate (X : meta) (C : term) (Gamma : context) (us : list term) (M : term) (A : term_type)
  (TYPING : Typing [] C (meta_signature X))
  (EQUAL : Gamma ⊢ apps C us = M ⦂ A)
  : Gamma ⊢ apps (@lams extended_language (meta_context X) (_binding_image X C)) us = M ⦂ A.
Proof.
  obtain ([TYPING_APP] & _) with EQUAL by equality_typing.
  obtain [A' HEAD ARGUMENTS] with TYPING_APP by typing_apps.
  assert (TYPING' : Typing Gamma C (meta_signature X)).
  { eapply Typing_weakening; [exact TYPING | ]. intros x A'' LOOKUP. inv LOOKUP. }
  obtain EQ with HEAD TYPING' by Typing_unique. subst A'.
  eapply equality_transitive; [ | exact EQUAL].
  exact (_binding_image_apply X C Gamma us A TYPING ARGUMENTS).
Qed.

Lemma _binding_image_single_solves (X : meta) (C : term) (Gamma : context) (xs : list name) (M : term) (A : term_type)
  (TYPING : Typing [] C (meta_signature X))
  (EQUAL : Gamma ⊢ apps C (map (@Var_trm extended_language) xs) = M ⦂ A)
  (NOT_IN : ~ In X (metas M))
  : Gamma ⊢ _instantiate_closed (single_assignment X (_binding_image X C)) (apps (@Con_trm extended_language (flexible X)) (map Var_trm xs)) = _instantiate_closed (single_assignment X (_binding_image X C)) M ⦂ A.
Proof.
  assert (UNCHANGED : _instantiate_closed (single_assignment X (_binding_image X C)) M = _instantiate_closed identity_assignment M).
  { apply _instantiate_closed_ext. intros X' IN. unfold single_assignment. apply assignment_update_other.
    intros EQ. subst X'. contradiction.
  }
  rewrite UNCHANGED, _instantiate_closed_apps, map_map. simpl.
  unfold single_assignment. rewrite assignment_update_same.
  eapply equality_transitive.
  - exact (_binding_image_evaluate X C Gamma (map Var_trm xs) M A TYPING EQUAL).
  - apply equality_symmetric. apply _instantiate_closed_identity.
    apply Typing_retraction. obtain (_ & RESULT) with EQUAL by equality_typing. exact RESULT.
Qed.

End CONTEXTUAL_BINDING.

Section CONTEXT_TRANSPORT.
Context {L : language}.

Lemma sem_denote_context_reflected (Gamma : ctx L) (Gamma' : ctx L) (M : trm L) (A : typ L)
  (T : Typing Gamma M A)
  (T' : Typing Gamma' M A)
  (AGREE : forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Lookup x A' Gamma')
  : sem_rel A (sem_denote T (sem_reflected_env Gamma (fun x => x))) (sem_denote T' (sem_reflected_env Gamma' (fun x => x))).
Proof.
  apply sem_denote_context with (AGREE := AGREE).
  intros x A' LOOKUP LOOKUP' FREE. apply sem_reflect_rel. reflexivity.
Qed.

Lemma equality_context_invariance (Gamma : ctx L) (Gamma' : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  (AGREE : forall x : name, forall A' : typ L, (is_free_in x M = true \/ is_free_in x M' = true) -> Lookup x A' Gamma -> Lookup x A' Gamma')
  : Gamma' ⊢ M = M' ⦂ A.
Proof.
  obtain ([T] & [T']) with EQUAL by equality_typing.
  assert (AGREE1 : forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Lookup x A' Gamma').
  { intros x A' FREE LOOKUP. apply AGREE; [now left | exact LOOKUP]. }
  assert (AGREE2 : forall x : name, forall A' : typ L, is_free_in x M' = true -> Lookup x A' Gamma -> Lookup x A' Gamma').
  { intros x A' FREE LOOKUP. apply AGREE; [now right | exact LOOKUP]. }
  obtain U with T AGREE1 by Typing_context_invariance.
  obtain U' with T' AGREE2 by Typing_context_invariance.
  apply sem_equality_complete with (T := U) (T' := U').
  eapply sem_rel_trans with (v' := sem_denote T (sem_reflected_env Gamma (fun x => x))).
  - apply sem_rel_sym. apply sem_denote_context_reflected. exact AGREE1.
  - eapply sem_rel_trans with (v' := sem_denote T' (sem_reflected_env Gamma (fun x => x))).
    + eapply sem_equality; [exact EQUAL | apply sem_reflected_env_related].
    + apply sem_denote_context_reflected. exact AGREE2.
Qed.

End CONTEXT_TRANSPORT.

Section DECOMPOSITION.

Context {L : language}.

Lemma le_ctx_fresh_cons (Gamma : ctx L) (x : name) (A : typ L)
  (FRESH : ~ In x (map fst Gamma))
  : le_ctx Gamma ((x, A) :: Gamma).
Proof.
  intros x' A' LOOKUP. econs 2; [ | exact LOOKUP].
  rewrite Name.ne_iff. intros EQ. subst x'.
  apply FRESH. exact (lookup_name_in Gamma x A' LOOKUP).
Qed.

Lemma equality_alpha_transport (Gamma : ctx L) (M : trm L) (M' : trm L) (M'' : trm L) (M''' : trm L) (A : typ L)
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (ALPHA : alpha_equiv M M'')
  (ALPHA' : alpha_equiv M' M''')
  : Gamma ⊢ M = M' ⦂ A <-> Gamma ⊢ M'' = M''' ⦂ A.
Proof.
  assert (EQ : Gamma ⊢ M = M'' ⦂ A) by now apply alpha_equiv_equality.
  assert (EQ' : Gamma ⊢ M' = M''' ⦂ A) by now apply alpha_equiv_equality.
  split; intros EQUAL.
  - eapply equality_transitive.
    + apply equality_symmetric. exact EQ.
    + eapply equality_transitive; [exact EQUAL | exact EQ'].
  - eapply equality_transitive; [exact EQ | ].
    eapply equality_transitive; [exact EQUAL | ]. apply equality_symmetric. exact EQ'.
Qed.

Lemma equality_lambda_rename (Gamma : ctx L) (x : name) (x' : name) (x'' : name) (A : typ L) (A' : typ L) (M : trm L) (M' : trm L)
  (T : Typing ((x, A) :: Gamma) M A')
  (T' : Typing ((x', A) :: Gamma) M' A')
  (FRESH_CONTEXT : ~ In x'' (map fst Gamma))
  (FRESH : is_free_in x'' (Lam_trm x A M) = false)
  (FRESH' : is_free_in x'' (Lam_trm x' A M') = false)
  : Gamma ⊢ Lam_trm x A M = Lam_trm x' A M' ⦂ (A -> A')%typ <-> (x'', A) :: Gamma ⊢ subst_trm (one_subst x (Var_trm x'')) M = subst_trm (one_subst x' (Var_trm x'')) M' ⦂ A'.
Proof.
  split.
  - intros EQUAL.
    assert (LE : le_ctx Gamma ((x'', A) :: Gamma)) by now apply le_ctx_fresh_cons.
    assert (T_VAR : Typing ((x'', A) :: Gamma) (Var_trm x'') A) by now econs 1; econs 1.
    assert (T_BODY : Typing ((x, A) :: (x'', A) :: Gamma) M A').
    { eapply Typing_weakening; [exact T | ]. now apply le_ctx_cons. }
    assert (T_BODY' : Typing ((x', A) :: (x'', A) :: Gamma) M' A').
    { eapply Typing_weakening; [exact T' | ]. now apply le_ctx_cons. }
    eapply equality_transitive.
    + apply equality_symmetric. eapply equality_beta; [exact T_BODY | exact T_VAR].
    + eapply equality_transitive.
      * eapply equality_App.
        { eapply equality_weakening; [exact EQUAL | exact LE]. }
        { econs 1. exact T_VAR. }
      * eapply equality_beta; [exact T_BODY' | exact T_VAR].
  - intros EQUAL. eapply equality_Lam; [exact FRESH | exact FRESH' | exact EQUAL].
Qed.

Lemma equality_lambda_subst1 (Gamma : ctx L) (x : name) (x' : name) (x'' : name) (A : typ L) (A' : typ L) (M : trm L) (M' : trm L)
  (T : Typing ((x, A) :: Gamma) M A')
  (T' : Typing ((x', A) :: Gamma) M' A')
  (FRESH_CONTEXT : ~ In x'' (map fst Gamma))
  (FRESH : is_free_in x'' (Lam_trm x A M) = false)
  (FRESH' : is_free_in x'' (Lam_trm x' A M') = false)
  : Gamma ⊢ Lam_trm x A M = Lam_trm x' A M' ⦂ (A -> A')%typ <-> (x'', A) :: Gamma ⊢ subst1 x (Var_trm x'') M = subst1 x' (Var_trm x'') M' ⦂ A'.
Proof.
  rewrite equality_lambda_rename with (x'' := x'') by assumption.
  apply equality_alpha_transport.
  - now apply Typing_rename_body.
  - now apply Typing_rename_body.
  - symmetry. apply subst1_nice.
  - symmetry. apply subst1_nice.
Qed.

Lemma spine_apps (M : trm L) (Ms : list (trm L))
  : spine (apps M Ms) = (fst (spine M), snd (spine M) ++ Ms).
Proof.
  revert M. induction Ms as [ | M' Ms IH]; intros M; simpl.
  - destruct (spine M) as [M'' Ms']. simpl. now rewrite app_nil_r.
  - rewrite IH. simpl. destruct (spine M) as [M'' Ms']. simpl.
    rewrite <- app_assoc. reflexivity.
Qed.

Lemma alpha_equiv_spine (M : trm L) (M' : trm L)
  (ALPHA : alpha_equiv M M')
  : alpha_equiv (fst (spine M)) (fst (spine M')) /\ Forall2 alpha_equiv (snd (spine M)) (snd (spine M')).
Proof.
  revert M' ALPHA. induction M as [x | M IH M' IH' | x A M IH | c]; intros M'' ALPHA.
  - obtain EQ with ALPHA by alpha_equiv_Var_inv. subst M''. simpl. split; [reflexivity | econs].
  - obtain (M''' & M'''' & EQ & ALPHA' & ALPHA'') with ALPHA by alpha_equiv_App_inv.
    subst M''. obtain (HEAD & ARGS) with ALPHA' by IH.
    simpl. destruct (spine M) as [M'' Ms]. destruct (spine M''') as [M''''' Ms']. simpl in *.
    split; [exact HEAD | ]. apply Forall2_app; [exact ARGS | ]. now econs.
  - obtain (x' & M' & x'' & EQ & BODY) with ALPHA by alpha_equiv_Lam_inv.
    subst M''. simpl. split; [exact ALPHA | econs].
  - obtain EQ with ALPHA by alpha_equiv_Con_inv. subst M''. simpl. split; [reflexivity | econs].
Qed.

Lemma spine_typing_convertible_congr (Gamma : ctx L) (A : typ L) (Ms : list (trm L)) (A' : typ L)
  (ARGUMENTS : spine_typing Gamma A Ms A')
  : forall Ms' : list (trm L), Forall2 (convertible Gamma) Ms Ms' -> forall M : trm L, forall M' : trm L, Gamma ⊢ M = M' ⦂ A -> Gamma ⊢ apps M Ms = apps M' Ms' ⦂ A'.
Proof.
  induction ARGUMENTS; intros Ms' EQUALS M' M'' EQUAL; inv EQUALS; simpl.
  - exact EQUAL.
  - destruct H1 as [A''' T T' EQUAL'].
    obtain EQ with ARGUMENT T by Typing_unique. subst A'''.
    eapply IHARGUMENTS; [exact H3 | ]. eapply equality_App; [exact EQUAL | exact EQUAL'].
Qed.

Lemma spine_typing_alpha_convertible (Gamma : ctx L) (A : typ L) (Ms : list (trm L)) (A' : typ L)
  (ARGUMENTS : spine_typing Gamma A Ms A')
  : forall Ms' : list (trm L), Forall2 alpha_equiv Ms Ms' -> Forall2 (convertible Gamma) Ms Ms'.
Proof.
  induction ARGUMENTS; intros Ms' ALPHA; inv ALPHA; econs.
  - eapply convertible_intro with (A := A); [exact ARGUMENT | | ].
    + eapply Typing_alpha with (M := M); [exact ARGUMENT | exact H1].
    + now apply alpha_equiv_equality.
  - now apply IHARGUMENTS.
Qed.

Lemma normal_spine_decomposition (Gamma : ctx L) (M : trm L) (Ms : list (trm L)) (Ms' : list (trm L)) (A : typ L)
  (HEAD : snd (spine M) = [])
  (NORMAL : typNf Gamma (apps M Ms) A)
  (NORMAL' : typNf Gamma (apps M Ms') A)
  : Gamma ⊢ apps M Ms = apps M Ms' ⦂ A <-> Forall2 (convertible Gamma) Ms Ms'.
Proof.
  obtain [T] with NORMAL by typNf_Typing.
  obtain [A' T_HEAD ARGUMENTS] with T by typing_apps.
  split.
  - intros EQUAL. rewrite typNf_equality_iff_alpha with (M_NF := NORMAL) (M_NF' := NORMAL') in EQUAL.
    obtain (_ & ALPHA) with EQUAL by alpha_equiv_spine.
    rewrite !spine_apps, HEAD in ALPHA. simpl in ALPHA.
    eapply spine_typing_alpha_convertible; [exact ARGUMENTS | exact ALPHA].
  - intros EQUALS. eapply spine_typing_convertible_congr; [exact ARGUMENTS | exact EQUALS | ].
    econs 1. exact T_HEAD.
Qed.

Corollary convertible_symmetric (Gamma : ctx L) (M : trm L) (M' : trm L)
  (EQUAL : convertible Gamma M M')
  : convertible Gamma M' M.
Proof.
  destruct EQUAL as [A T T' EQUAL]. econs; [exact T' | exact T | ]. now apply equality_symmetric.
Qed.

Lemma convertible_transitive (Gamma : ctx L) (M : trm L) (M' : trm L) (M'' : trm L)
  (EQUAL : convertible Gamma M M')
  (EQUAL' : convertible Gamma M' M'')
  : convertible Gamma M M''.
Proof.
  destruct EQUAL as [A T T' EQUAL]. destruct EQUAL' as [A' U U' EQUAL'].
  pose proof (Typing_unique Gamma M' A A' T' U) as EQ. subst A'.
  econs; [exact T | exact U' | ]. eapply equality_transitive; [exact EQUAL | exact EQUAL'].
Qed.

Corollary arguments_convertible_symmetric (Gamma : ctx L) (Ms : list (trm L)) (Ms' : list (trm L))
  (EQUALS : Forall2 (convertible Gamma) Ms Ms')
  : Forall2 (convertible Gamma) Ms' Ms.
Proof.
  induction EQUALS; econs; [now apply convertible_symmetric | exact IHEQUALS].
Qed.

Lemma arguments_convertible_transitive (Gamma : ctx L) (Ms : list (trm L)) (Ms' : list (trm L)) (Ms'' : list (trm L))
  (EQUALS : Forall2 (convertible Gamma) Ms Ms')
  (EQUALS' : Forall2 (convertible Gamma) Ms' Ms'')
  : Forall2 (convertible Gamma) Ms Ms''.
Proof.
  revert Ms'' EQUALS'. induction EQUALS; intros Ms'' EQUALS'; inv EQUALS'; econs.
  - eapply convertible_transitive; [exact H | exact H2].
  - now apply IHEQUALS.
Qed.

Inductive spine_normal (Gamma : ctx L) : typ L -> list (trm L) -> typ L -> Type :=
  | spine_normal_nil (A : typ L)
    : spine_normal Gamma A [] A
  | spine_normal_cons (A : typ L) (A' : typ L) (A'' : typ L) (M : trm L) (Ms : list (trm L))
    (ARGUMENT : typNf Gamma M A)
    (ARGUMENTS : spine_normal Gamma A' Ms A'')
    : spine_normal Gamma (A -> A')%typ (M :: Ms) A''.

Lemma spine_normal_neutral (Gamma : ctx L) (A : typ L) (Ms : list (trm L)) (A' : typ L)
  (ARGUMENTS : spine_normal Gamma A Ms A')
  : forall M : trm L, typNe Gamma M A -> typNe Gamma (apps M Ms) A'.
Proof.
  induction ARGUMENTS; intros M' HEAD; simpl.
  - exact HEAD.
  - apply IHARGUMENTS. eapply typNe_App; [exact HEAD | exact ARGUMENT].
Qed.

Variant normalised_arguments (Gamma : ctx L) (A : typ L) (Ms : list (trm L)) (A' : typ L) : Prop :=
  | normalised_arguments_intro (Ms' : list (trm L))
    (NORMAL : spine_normal Gamma A Ms' A')
    (EQUALS : Forall2 (convertible Gamma) Ms Ms').

Lemma normalise_arguments (Gamma : ctx L) (A : typ L) (Ms : list (trm L)) (A' : typ L)
  (ARGUMENTS : spine_typing Gamma A Ms A')
  : normalised_arguments Gamma A Ms A'.
Proof.
  induction ARGUMENTS.
  - eapply normalised_arguments_intro with (Ms' := []); econs.
  - destruct IHARGUMENTS as [Ms' NORMAL EQUALS].
    eapply normalised_arguments_intro with (Ms' := NbE M ARGUMENT :: Ms').
    + econs; [apply NbE_typNf | exact NORMAL].
    + econs; [ | exact EQUALS].
      econs; [exact ARGUMENT | apply NbE_preservesTyping | apply NbE_sound].
Qed.

Lemma rigid_spine_decomposition (Gamma : ctx L) (M : trm L) (Ms : list (trm L)) (Ms' : list (trm L)) (A : typ L) (A' : typ L)
  (HEAD : snd (spine M) = [])
  (NEUTRAL : typNe Gamma M A)
  (T : Typing Gamma (apps M Ms) A')
  (T' : Typing Gamma (apps M Ms') A')
  (BASIC : typ_ord A' = 0)
  : Gamma ⊢ apps M Ms = apps M Ms' ⦂ A' <-> Forall2 (convertible Gamma) Ms Ms'.
Proof.
  obtain [T_HEAD] with NEUTRAL by typNe_Typing.
  obtain [A'' T_HEAD' ARGUMENTS] with T by typing_apps.
  obtain EQ with T_HEAD' T_HEAD by Typing_unique. subst A''.
  obtain [A'' T_HEAD'' ARGUMENTS'] with T' by typing_apps.
  obtain EQ with T_HEAD'' T_HEAD by Typing_unique. subst A''.
  split.
  - intros EQUAL.
    obtain [Ms'' NORMAL EQUALS] with ARGUMENTS by normalise_arguments.
    obtain [Ms''' NORMAL' EQUALS'] with ARGUMENTS' by normalise_arguments.
    assert (NF : typNf Gamma (apps M Ms'') A').
    { econs 1; [ | exact BASIC]. eapply spine_normal_neutral; [exact NORMAL | exact NEUTRAL]. }
    assert (NF' : typNf Gamma (apps M Ms''') A').
    { econs 1; [ | exact BASIC]. eapply spine_normal_neutral; [exact NORMAL' | exact NEUTRAL]. }
    assert (EQ_NF : Gamma ⊢ apps M Ms'' = apps M Ms''' ⦂ A').
    { eapply equality_transitive.
      - apply equality_symmetric. eapply spine_typing_convertible_congr; [exact ARGUMENTS | exact EQUALS | ]. econs 1. exact T_HEAD.
      - eapply equality_transitive; [exact EQUAL | ].
        eapply spine_typing_convertible_congr; [exact ARGUMENTS' | exact EQUALS' | ]. econs 1. exact T_HEAD.
    }
    rewrite normal_spine_decomposition with (HEAD := HEAD) (NORMAL := NF) (NORMAL' := NF') in EQ_NF.
    eapply arguments_convertible_transitive; [exact EQUALS | ].
    eapply arguments_convertible_transitive; [exact EQ_NF | ]. now apply arguments_convertible_symmetric.
  - intros EQUALS. eapply spine_typing_convertible_congr; [exact ARGUMENTS | exact EQUALS | ]. econs 1. exact T_HEAD.
Qed.

End DECOMPOSITION.

Section INSTANTIATED_DECOMPOSITION.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).

Lemma _instantiate_closed_subst1 (sigma : assignment) (x : name) (M : term) (M' : term)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : alpha_equiv (_instantiate_closed sigma (subst1 x M M')) (subst1 x (_instantiate_closed sigma M) (_instantiate_closed sigma M')).
Proof.
  transitivity (_instantiate_closed sigma (subst_trm (one_subst x M) M')).
  - apply _instantiate_closed_alpha; [exact CLOSED | apply subst1_nice].
  - transitivity (subst_trm (one_subst x (_instantiate_closed sigma M)) (_instantiate_closed sigma M')).
    + apply _instantiate_closed_one_subst. exact CLOSED.
    + symmetry. apply subst1_nice.
Qed.

Lemma typing_rename_subst1 (Gamma : context) (x : name) (x' : name) (A : typ extended_language) (A' : typ extended_language) (M : term)
  (TYPING : Typing ((x, A) :: Gamma) M A')
  (FRESH : is_free_in x' (Lam_trm x A M) = false)
  : Typing ((x', A) :: Gamma) (subst1 x (Var_trm x') M) A'.
Proof.
  eapply Typing_alpha with (M := subst_trm (one_subst x (Var_trm x')) M).
  - now apply Typing_rename_body.
  - symmetry. apply subst1_nice.
Qed.

Lemma _closed_instantiated_lambda_decomposition (sigma : assignment) (Gamma : context) (x : name) (x' : name) (x'' : name) (A : typ extended_language) (A' : typ extended_language) (M : term) (M' : term)
  (TYPED : assignment_typed sigma)
  (T : Typing ((x, A) :: Gamma) M A')
  (T' : Typing ((x', A) :: Gamma) M' A')
  (FRESH_CONTEXT : ~ In x'' (map fst Gamma))
  (FRESH : is_free_in x'' (Lam_trm x A M) = false)
  (FRESH' : is_free_in x'' (Lam_trm x' A M') = false)
  : Gamma ⊢ _instantiate_closed sigma (Lam_trm x A M) = _instantiate_closed sigma (Lam_trm x' A M') ⦂ (A -> A')%typ <-> (x'', A) :: Gamma ⊢ _instantiate_closed sigma (subst1 x (Var_trm x'') M) = _instantiate_closed sigma (subst1 x' (Var_trm x'') M') ⦂ A'.
Proof.
  pose proof (assignment_typed_closed sigma TYPED) as CLOSED.
  obtain T_I with TYPED T by _instantiate_closed_typing.
  obtain T_I' with TYPED T' by _instantiate_closed_typing.
  assert (FRESH_I : is_free_in x'' (Lam_trm x A (_instantiate_closed sigma M)) = false).
  { change (is_free_in x'' (_instantiate_closed sigma (Lam_trm x A M)) = false).
    rewrite _instantiate_closed_free by exact CLOSED. exact FRESH.
  }
  assert (FRESH_I' : is_free_in x'' (Lam_trm x' A (_instantiate_closed sigma M')) = false).
  { change (is_free_in x'' (_instantiate_closed sigma (Lam_trm x' A M')) = false).
    rewrite _instantiate_closed_free by exact CLOSED. exact FRESH'.
  }
  simpl. rewrite equality_lambda_subst1 with (x'' := x'') (T := T_I) (T' := T_I') by assumption.
  apply equality_alpha_transport.
  - now apply typing_rename_subst1.
  - now apply typing_rename_subst1.
  - symmetry. apply _instantiate_closed_subst1. exact CLOSED.
  - symmetry. apply _instantiate_closed_subst1. exact CLOSED.
Qed.

Lemma _closed_instantiated_rigid_decomposition (sigma : assignment) (Gamma : context) (M : term) (Ms : list term) (Ms' : list term) (A : typ extended_language) (A' : typ extended_language)
  (TYPED : assignment_typed sigma)
  (HEAD : snd (spine M) = [])
  (RIGID : _instantiate_closed sigma M = M)
  (NEUTRAL : typNe Gamma M A)
  (T : Typing Gamma (apps M Ms) A')
  (T' : Typing Gamma (apps M Ms') A')
  (BASIC : typ_ord A' = 0)
  : Gamma ⊢ _instantiate_closed sigma (apps M Ms) = _instantiate_closed sigma (apps M Ms') ⦂ A' <-> Forall2 (fun M : term => fun M' : term => convertible Gamma (_instantiate_closed sigma M) (_instantiate_closed sigma M')) Ms Ms'.
Proof.
  obtain T_I with TYPED T by _instantiate_closed_typing.
  obtain T_I' with TYPED T' by _instantiate_closed_typing.
  rewrite _instantiate_closed_apps in T_I. rewrite _instantiate_closed_apps in T_I'.
  rewrite _instantiate_closed_apps with (Ms := Ms). rewrite _instantiate_closed_apps with (Ms := Ms').
  rewrite RIGID in T_I, T_I' |- *.
  rewrite rigid_spine_decomposition with (A := A) (HEAD := HEAD) (NEUTRAL := NEUTRAL) (T := T_I) (T' := T_I') (BASIC := BASIC).
  clear T T' T_I T_I'. revert Ms'. induction Ms as [ | M' Ms IH]; intros Ms'; destruct Ms' as [ | M'' Ms']; simpl.
  - split; intros ALL; econs.
  - split; intros ALL; inv ALL.
  - split; intros ALL; inv ALL.
  - rewrite !Forall2_cons_iff, IH. reflexivity.
Qed.

Lemma _instantiate_closed_convertible (sigma : assignment) (Gamma : context) (M : term) (M' : term)
  (TYPED : assignment_typed sigma)
  (EQUAL : convertible Gamma M M')
  : convertible Gamma (_instantiate_closed sigma M) (_instantiate_closed sigma M').
Proof.
  destruct EQUAL as [A T T' EQUAL]. econs.
  - eapply _instantiate_closed_typing; [exact TYPED | exact T].
  - eapply _instantiate_closed_typing; [exact TYPED | exact T'].
  - eapply _instantiate_closed_equality; [exact TYPED | exact EQUAL].
Qed.

Lemma _closed_eta_variables_instantiated (sigma : assignment) (Gamma : context) (xs : list name) (Ms : list term) (xs' : list name)
  (TYPED : assignment_typed sigma)
  (ARGUMENTS : eta_variables Gamma xs Ms = Some xs')
  : Forall2 (convertible Gamma) (map (_instantiate_closed sigma) Ms) (map (@Var_trm extended_language) xs').
Proof.
  rewrite eta_variables_spec in ARGUMENTS. induction ARGUMENTS; simpl; econs.
  - destruct H as (IN & EQUAL).
    obtain EQUAL' with TYPED EQUAL by _instantiate_closed_convertible. exact EQUAL'.
  - exact IHARGUMENTS.
Qed.

Variant flexible_view_result (Gamma : context) (M : term) (X : meta) (xs : list name) : Prop :=
  | flexible_view_result_intro (Ms : list term)
    (SPINE : spine M = (@Con_trm extended_language (flexible X), Ms))
    (ARGUMENTS : eta_variables Gamma (context_names Gamma) Ms = Some xs)
    (DISTINCT : NoDup xs)
    (ARITY : length xs = type_arity (meta_signature X)).

Lemma flexible_view_sound (Gamma : context) (M : term) (X : meta) (xs : list name)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  : flexible_view_result Gamma M X xs.
Proof.
  unfold flexible_view in VIEW. destruct (spine M) as [M' Ms] eqn: SPINE.
  destruct M' as [x | M' M'' | x A M' | [c | X']]; try discriminate.
  destruct (eta_variables Gamma (context_names Gamma) Ms) as [xs' | ] eqn: ARGUMENTS; [ | discriminate].
  simpl in VIEW.
  destruct (distinct_names xs' && Nat.eqb (length xs') (type_arity (meta_signature X'))) eqn: CHECK; [ | discriminate].
  inv VIEW. rewrite andb_true_iff, distinct_names_iff, Nat.eqb_eq in CHECK.
  destruct CHECK as (DISTINCT & ARITY). eapply flexible_view_result_intro with (Ms := Ms); assumption.
Qed.

Lemma _closed_instantiated_flexible_spine (sigma : assignment) (Gamma : context) (M : term) (X : meta) (xs : list name) (A : typ extended_language)
  (TYPED : assignment_typed sigma)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (T : Typing Gamma M A)
  : Gamma ⊢ _instantiate_closed sigma M = apps (@lams extended_language (meta_context X) (sigma X)) (map (@Var_trm extended_language) xs) ⦂ A.
Proof.
  obtain [Ms SPINE ARGUMENTS DISTINCT ARITY] with VIEW by flexible_view_sound.
  pose proof (spine_reconstruct M) as RECONSTRUCT. rewrite SPINE in RECONSTRUCT. simpl in RECONSTRUCT.
  rewrite <- RECONSTRUCT in T |- *. rewrite _instantiate_closed_apps. simpl.
  obtain T_I with TYPED T by _instantiate_closed_typing.
  rewrite _instantiate_closed_apps in T_I. simpl in T_I.
  obtain [A' HEAD ARGUMENTS'] with T_I by typing_apps.
  eapply spine_typing_convertible_congr; [exact ARGUMENTS' | | ].
  - eapply _closed_eta_variables_instantiated; [exact TYPED | exact ARGUMENTS].
  - econs 1. exact HEAD.
Qed.

Lemma spine_variables_abstract_type (Gamma : context) (xs : list name) (A : typ extended_language) (A' : typ extended_language)
  (ARGUMENTS : spine_typing Gamma A (map (@Var_trm extended_language) xs) A')
  : abstract_type Gamma xs A' = Some A.
Proof.
  revert A ARGUMENTS. induction xs as [ | x xs IH]; intros A ARGUMENTS; inv ARGUMENTS.
  - reflexivity.
  - rewrite abstract_type_cons. obtain LOOKUP with ARGUMENT by TypeInfer_eq_Some_intro. rewrite TypeInfer_Var in LOOKUP.
    rewrite LOOKUP. rewrite IH with (A := A'0) by exact ARGUMENTS0. reflexivity.
Qed.

Lemma flexible_view_type (Gamma : context) (M : term) (X : meta) (xs : list name) (A : typ extended_language)
  (VIEW : flexible_view Gamma M = Some (X, xs))
  (T : Typing Gamma M A)
  : abstract_type Gamma xs A = Some (meta_signature X).
Proof.
  pose proof identity_assignment_typed as TYPED.
  obtain EQUAL with TYPED VIEW T by _closed_instantiated_flexible_spine.
  obtain (_ & [T']) with EQUAL by equality_typing.
  obtain [A' HEAD ARGUMENTS] with T' by typing_apps.
  assert (HEAD' : Typing Gamma (@lams extended_language (meta_context X) (identity_assignment X)) (meta_signature X)).
  { eapply Typing_weakening.
    - exact (@lams_closed_typing extended_language (meta_context X) (identity_assignment X) (meta_type X) (meta_context_nodup X) (identity_assignment_typed X)).
    - intros x A'' LOOKUP. inv LOOKUP.
  }
  obtain EQ with HEAD HEAD' by Typing_unique. subst A'.
  now apply spine_variables_abstract_type.
Qed.

End INSTANTIATED_DECOMPOSITION.

Section BINDING_ALGEBRA.

Context {L : language}.

#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).

Definition binding_equation (X : meta) (M : trm extended_language) : Typing [] M (meta_signature X) -> equation (L := extended_language) :=
  @mk_equation extended_language [] (meta_signature X) (@Con_trm extended_language (flexible X)) M (@Con_typ extended_language [] (flexible X)).

Lemma single_assignment_factor (Xs : list meta) (sigma : assignment) (X : meta) (M : trm extended_language)
  (TYPED : assignment_typed sigma)
  (BINDING : @equality extended_language (meta_context X) (sigma X) (_instantiate_closed sigma M) (meta_type X))
  : assignment_equiv_on Xs sigma (assignment_compose sigma (single_assignment X M)).
Proof.
  intros X' IN. unfold assignment_compose, single_assignment, assignment_update.
  destruct (meta_hasEqDec X' X) as [EQ | NE].
  - subst X'. exact BINDING.
  - apply equality_symmetric. exact (assignment_compose_identity_right sigma X' TYPED).
Qed.

Lemma single_assignment_unchanged (X : meta) (M : trm extended_language) (M' : trm extended_language)
  (NOT_IN : ~ In X (metas M'))
  : _instantiate_closed (single_assignment X M) M' = _instantiate_closed identity_assignment M'.
Proof.
  apply _instantiate_closed_ext. intros X' IN. unfold single_assignment. apply assignment_update_other.
  intros EQ. subst X'. contradiction.
Qed.

Lemma single_assignment_solves_binding (X : meta) (M : trm extended_language)
  (TYPING : Typing [] M (meta_signature X))
  (NOT_IN : ~ In X (metas M))
  : solves (single_assignment X (_binding_image X M)) [binding_equation X M TYPING].
Proof.
  intros E [EQ | IN]; [subst E | contradiction]. simpl.
  unfold single_assignment at 1. rewrite assignment_update_same.
  rewrite single_assignment_unchanged by exact NOT_IN.
  eapply equality_transitive; [exact (_binding_image_close X M TYPING) | ].
  apply equality_symmetric. exact (_instantiate_closed_identity [] M (meta_signature X) TYPING).
Qed.

Lemma binding_problem_factor (Xs : list meta) (sigma : assignment) (X : meta) (M : trm extended_language) (Es : problem)
  (TYPING : Typing [] M (meta_signature X))
  (TYPED : assignment_typed sigma)
  (SOLVES : solves sigma (binding_equation X M TYPING :: Es))
  : factors_through Xs sigma (single_assignment X (_binding_image X M)).
Proof.
  eapply factors_through_intro with (rho := sigma); [exact TYPED | ].
  apply single_assignment_factor; [exact TYPED | ].
  apply _binding_image_factor; [exact TYPED | ].
  exact (SOLVES (binding_equation X M TYPING) (or_introl eq_refl)).
Qed.

Lemma binding_residual_solution (sigma : assignment) (X : meta) (M : trm extended_language) (Es : problem)
  (TYPING : Typing [] M (meta_signature X))
  (TYPED : assignment_typed sigma)
  (SOLVES : solves sigma (binding_equation X M TYPING :: Es))
  : solves sigma (_instantiate_closed_problem (single_assignment X (_binding_image X M)) (_binding_image_single_typed X M TYPING) Es).
Proof.
  rewrite _solves_instantiate_closed_problem with (TYPED := TYPED).
  rewrite _solves_closed_cons in SOLVES. destruct SOLVES as (BINDING & REST).
  eapply solves_equiv_on; [exact TYPED | | | exact REST].
  - apply assignment_compose_typed; [exact TYPED | ]. now apply _binding_image_single_typed.
  - apply single_assignment_factor; [exact TYPED | ].
    now apply _binding_image_factor.
Qed.

Lemma binding_composition_solves (sigma : assignment) (X : meta) (M : trm extended_language) (Es : problem)
  (TYPING : Typing [] M (meta_signature X))
  (TYPED : assignment_typed sigma)
  (NOT_IN : ~ In X (metas M))
  (SOLVES : solves sigma (_instantiate_closed_problem (single_assignment X (_binding_image X M)) (_binding_image_single_typed X M TYPING) Es))
  : solves (assignment_compose sigma (single_assignment X (_binding_image X M))) (binding_equation X M TYPING :: Es).
Proof.
  rewrite _solves_closed_cons. split.
  - assert (BINDING : solves (single_assignment X (_binding_image X M)) [binding_equation X M TYPING]) by now apply single_assignment_solves_binding.
    obtain BINDING' with TYPED BINDING by solves_compose.
    exact (BINDING' (binding_equation X M TYPING) (or_introl eq_refl)).
  - now rewrite <- _solves_instantiate_closed_problem with (TYPED := TYPED) (TYPED' := _binding_image_single_typed X M TYPING).
Qed.

Lemma _instantiate_closed_support (sigma : assignment) (M : trm extended_language) (Xs : list meta)
  (SUPPORT : forall X : meta, In X (metas M) -> forall X' : meta, In X' (metas (sigma X)) -> In X' Xs)
  : incl (metas (_instantiate_closed sigma M)) Xs.
Proof.
  intros X IN. rewrite _metas_instantiate_closed in IN. destruct IN as (X' & IN' & IN'').
  eapply SUPPORT; [exact IN' | exact IN''].
Qed.

Lemma assignment_factor_compose (Xs : list meta) (Xs' : list meta) (sigma : assignment) (sigma' : assignment) (sigma'' : assignment) (rho : assignment)
  (TYPED : assignment_typed sigma')
  (TYPED' : assignment_typed sigma'')
  (TYPED_RHO : assignment_typed rho)
  (FACTOR : assignment_equiv_on Xs sigma (assignment_compose sigma' rho))
  (AGREE : assignment_equiv_on Xs' sigma' sigma'')
  (SUPPORT : forall X : meta, In X Xs -> incl (metas (rho X)) Xs')
  : assignment_equiv_on Xs sigma (assignment_compose sigma'' rho).
Proof.
  intros X IN. eapply equality_transitive; [now apply FACTOR | ].
  unfold assignment_compose. apply _instantiate_closed_equiv_on; [exact TYPED | exact TYPED' | apply TYPED_RHO | ].
  intros X' IN'. apply AGREE. exact (SUPPORT X IN X' IN').
Qed.

End BINDING_ALGEBRA.

Section TELESCOPE.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).

Corollary Typing_shadow_lookup (Gamma : ctx extended_language) (x : name) (A : typ L) (M : trm extended_language) (A' : typ L)
  (TYPING : @Typing extended_language Gamma M A')
  (LOOKUP : @Lookup extended_language x A Gamma)
  : @Typing extended_language ((x, A) :: Gamma) M A'.
Proof.
  eapply Typing_weakening; [exact TYPING | ]. exact (@_lams_lookup_shadow extended_language Gamma x A LOOKUP).
Defined.

Lemma abstract_names_typing (Gamma : ctx extended_language) (xs : list name) (M : trm extended_language) (M' : trm extended_language) (A : typ L) (A' : typ L)
  (TYPING : @Typing extended_language Gamma M A)
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  (TYPE : abstract_type Gamma xs A = Some A')
  : @Typing extended_language Gamma M' A'.
Proof.
  unfold abstract_names in ABSTRACT. unfold abstract_type in TYPE.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. injection TYPE as <-.
  apply @lams_typing_lookups with (L := extended_language); [exact TYPING | ].
  exact (@lookup_context_lookups extended_language Gamma xs Psi FOUND).
Defined.

Lemma abstract_names_free (Gamma : ctx extended_language) (xs : list name) (M : trm extended_language) (M' : trm extended_language)
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  : forall x : name, is_free_in x M' = true <-> (~ In x xs /\ is_free_in x M = true).
Proof.
  unfold abstract_names in ABSTRACT.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. obtain NAMES with FOUND by lookup_context_names.
  intros x. rewrite lams_free, NAMES. reflexivity.
Qed.

Lemma abstract_names_closed_typing (Gamma : ctx extended_language) (xs : list name) (M : trm extended_language) (M' : trm extended_language) (A : typ L) (A' : typ L)
  (TYPING : @Typing extended_language Gamma M A)
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  (TYPE : abstract_type Gamma xs A = Some A')
  (SCOPE : forall x : name, is_free_in x M = true -> In x xs)
  : @Typing extended_language [] M' A'.
Proof.
  eapply @Typing_context_invariance with (Gamma := Gamma).
  - eapply abstract_names_typing; eassumption.
  - intros x A'' FREE LOOKUP.
    rewrite abstract_names_free with (Gamma := Gamma) (xs := xs) (M := M) in FREE by exact ABSTRACT.
    destruct FREE as (NOT_IN & FREE). exfalso. apply NOT_IN. now apply SCOPE.
Defined.

Lemma _abstract_names_instantiate_closed (sigma : assignment) (Gamma : ctx extended_language) (xs : list name) (M : trm extended_language) (M' : trm extended_language)
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  : abstract_names Gamma xs (_instantiate_closed sigma M) = Some (_instantiate_closed sigma M').
Proof.
  unfold abstract_names in ABSTRACT |- *.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. simpl. now rewrite _instantiate_closed_lams.
Qed.

Lemma abstract_names_metas (Gamma : ctx extended_language) (xs : list name) (M : trm extended_language) (M' : trm extended_language)
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  : metas M' = metas M.
Proof.
  unfold abstract_names in ABSTRACT.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. apply metas_lams.
Qed.

End TELESCOPE.

Section META_IDENTITIES.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).

Lemma metas_apps_variables (M : term) (xs : list name)
  : metas (apps M (map (@Var_trm extended_language) xs)) = metas M.
Proof.
  revert M. induction xs as [ | x xs IH]; intros M; simpl; [reflexivity | ].
  rewrite IH. simpl. now rewrite app_nil_r.
Qed.

Corollary metas_identity_assignment (X : meta)
  : metas (identity_assignment X) = [X].
Proof.
  unfold identity_assignment. rewrite metas_apps_variables. reflexivity.
Qed.

End META_IDENTITIES.

(** Inputs carry typing derivations. Pattern validation is performed after NbE. *)

Section SOLVER_INPUT.

Context {L : language}.

#[local] Abbreviation problem := (problem (L := L)).
#[local] Abbreviation meta := (meta (L := L)).

Definition initial_state (Es : problem) : kernel_state :=
  let Es' := map normalise_equation Es in
  let Xs := nodup meta_hasEqDec (problem_metas Es ++ problem_metas Es') in
  {|
    active_metas := Xs;
    pending_equations := Es';
    postponed_equations := [];
    accumulated_assignment := identity_assignment;
    next_meta := S (maxs (map fst Xs));
  |}.

Definition solve (Es : problem) : kernel_answer :=
  run_kernel (initial_state Es).

Lemma initial_state_normal (Es : problem)
  : Forall equation_normal (initial_state Es).(pending_equations).
Proof.
  unfold initial_state. simpl. rewrite Forall_forall.
  intros E IN. rewrite in_map_iff in IN. destruct IN as (E' & <- & IN).
  apply normalise_equation_normal.
Qed.

Corollary initial_state_nodup (Es : problem)
  : NoDup (initial_state Es).(active_metas).
Proof.
  apply NoDup_nodup.
Qed.

Lemma initial_state_fresh (Es : problem) (X : meta)
  (IN : In X (initial_state Es).(active_metas))
  : fst X < (initial_state Es).(next_meta).
Proof.
  unfold initial_state in *. simpl in *.
  assert (IN' : In (fst X) (map fst (nodup meta_hasEqDec (problem_metas Es ++ problem_metas (map normalise_equation Es))))) by now apply in_map.
  obtain LE with IN' by in_maxs_ge. lia.
Qed.

Corollary initial_state_support (Es : problem) (X : meta)
  : In X (initial_state Es).(active_metas) <-> (In X (problem_metas Es) \/ In X (problem_metas (initial_state Es).(pending_equations))).
Proof.
  unfold initial_state. simpl. rewrite nodup_In, in_app_iff. reflexivity.
Qed.

Corollary solve_valid_input (Es : problem)
  : solve Es = run_kernel (initial_state Es).
Proof.
  reflexivity.
Qed.

Corollary solve_evaluates (Es : problem)
  : SN.evaluates kernel_transition (initial_state Es) (solve Es).
Proof.
  apply run_kernel_evaluates.
Qed.

End SOLVER_INPUT.

Section SPINE_SUPPORT.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).

Inductive rigid_atom : term -> Prop :=
  | rigid_atom_Var (x : name)
    : rigid_atom (Var_trm x)
  | rigid_atom_Con (c : L.(constants))
    : rigid_atom (@Con_trm extended_language (external c)).

Corollary rigid_atom_spine_head (M : term)
  (ATOM : rigid_atom M)
  : fst (spine M) = M.
Proof.
  now destruct ATOM.
Qed.

Lemma apps_free (M : trm L) (Ms : list (trm L)) (x : name)
  : is_free_in x (apps M Ms) = true <-> (is_free_in x M = true \/ exists M' : trm L, In M' Ms /\ is_free_in x M' = true).
Proof.
  revert M. induction Ms as [ | M' Ms IH]; intros M; simpl.
  - firstorder.
  - rewrite IH. simpl. rewrite orb_true_iff. firstorder congruence.
Qed.

Lemma metas_subst_incl (M : term) (s : subst extended_language) (Xs : list meta)
  (SUPPORT : incl (metas M) Xs)
  (IMAGES : forall x : name, incl (metas (s x)) Xs)
  : incl (metas (subst_trm s M)) Xs.
Proof.
  revert s SUPPORT IMAGES. induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros s SUPPORT IMAGES; simpl in *.
  - apply IMAGES.
  - apply incl_app.
    + apply IH; [ | exact IMAGES]. intros X IN. apply SUPPORT. apply in_or_app. now left.
    + apply IH'; [ | exact IMAGES]. intros X IN. apply SUPPORT. apply in_or_app. now right.
  - apply IH; [exact SUPPORT | ]. intros x'. unfold cons_subst. destruct (B.decide (x' = x)); [apply incl_nil_l | apply IMAGES].
  - exact SUPPORT.
  - exact SUPPORT.
Qed.

Lemma metas_apps_head (M : term) (Ms : list term)
  : incl (metas M) (metas (apps M Ms)).
Proof.
  revert M. induction Ms as [ | M' Ms IH]; intros M X IN; simpl; [exact IN | ].
  apply IH. simpl. apply in_or_app. now left.
Qed.

End SPINE_SUPPORT.

(** A pending view records an original flexible head until its formal arguments
    are complete. Inserted images stay plain and are never visited again. *)

Variant _instantiation_view (L : language) : Type :=
  | _instantiation_plain (M : trm (@extended_language L))
  | _instantiation_pending (X : @meta L) (us : list (trm (@extended_language L))).

#[global] Arguments _instantiation_plain {L} (M).
#[global] Arguments _instantiation_pending {L} (X) (us).

Section DIRECT_INSTANTIATION.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).

Definition _instantiation_flush (sigma : assignment) (v : _instantiation_view L) : term :=
  match v with
  | _instantiation_plain M => M
  | _instantiation_pending X us => apps (@lams extended_language (meta_context X) (sigma X)) us
  end.

Definition _instantiation_apply (sigma : assignment) (v : _instantiation_view L) (u : term) : _instantiation_view L :=
  match v with
  | _instantiation_plain M => _instantiation_plain (App_trm M u)
  | _instantiation_pending X us =>
    if Nat.eqb (S (length us)) (length (meta_context X)) then
      _instantiation_plain (subst_trm (@context_subst extended_language (meta_context X) (us ++ [u])) (sigma X))
    else
      _instantiation_pending X (us ++ [u])
  end.

Fixpoint _instantiation_worker (sigma : assignment) (M : term) : _instantiation_view L :=
  match M with
  | Var_trm x => _instantiation_plain (Var_trm x)
  | App_trm M M' => _instantiation_apply sigma (_instantiation_worker sigma M) (_instantiation_flush sigma (_instantiation_worker sigma M'))
  | Lam_trm x A M => _instantiation_plain (Lam_trm x A (_instantiation_flush sigma (_instantiation_worker sigma M)))
  | Con_trm (external c) => _instantiation_plain (@Con_trm extended_language (external c))
  | Con_trm (flexible X) => if L.null (meta_context X) then _instantiation_plain (sigma X) else _instantiation_pending X []
  end.

Definition instantiate (sigma : assignment) (M : term) : term :=
  _instantiation_flush sigma (_instantiation_worker sigma M).

Variant _instantiation_spec (sigma : assignment) (M : term) : _instantiation_view L -> Prop :=
  | _instantiation_spec_plain (N : term)
    (RESULT : Instantiates sigma M N)
    : _instantiation_spec sigma M (_instantiation_plain N)
  | _instantiation_spec_pending (X : meta) (us : list term) (us' : list term)
    (SOURCE : M = apps (@Con_trm extended_language (flexible X)) us)
    (ARGUMENTS : Forall2 (Instantiates sigma) us us')
    (PARTIAL : length us' < length (meta_context X))
    : _instantiation_spec sigma M (_instantiation_pending X us').

Lemma _Instantiates_apps (sigma : assignment) (M : term) (M' : term) (us : list term) (us' : list term)
  (FUNCTION : Instantiates sigma M M')
  (ARGUMENTS : Forall2 (Instantiates sigma) us us')
  : Instantiates sigma (apps M us) (apps M' us').
Proof.
  revert M M' FUNCTION. induction ARGUMENTS; intros M M' FUNCTION; simpl.
  - exact FUNCTION.
  - apply IHARGUMENTS. now apply Instantiates_app.
Qed.

Lemma _instantiation_flush_spec (sigma : assignment) (M : term) (v : _instantiation_view L)
  (SPEC : _instantiation_spec sigma M v)
  : Instantiates sigma M (_instantiation_flush sigma v).
Proof.
  destruct SPEC as [N RESULT | X us us' SOURCE ARGUMENTS PARTIAL]; simpl.
  - exact RESULT.
  - subst M. apply _Instantiates_apps; [apply Instantiates_flexible | exact ARGUMENTS].
Qed.

Lemma _instantiation_apply_spec (sigma : assignment) (M : term) (v : _instantiation_view L) (N : term) (N' : term)
  (FUNCTION : _instantiation_spec sigma M v)
  (ARGUMENT : Instantiates sigma N N')
  : _instantiation_spec sigma (App_trm M N) (_instantiation_apply sigma v N').
Proof.
  destruct FUNCTION as [M' RESULT | X us us' SOURCE ARGUMENTS PARTIAL]; unfold _instantiation_apply.
  - econs 1. now apply Instantiates_app.
  - subst M. assert (ARGUMENTS' : Forall2 (Instantiates sigma) (us ++ [N]) (us' ++ [N'])).
    { apply Forall2_app; [exact ARGUMENTS | ]. econs; [exact ARGUMENT | econs]. }
    obtain LEN with ARGUMENTS by Forall2_length.
    destruct (Nat.eqb (S (length us')) (length (meta_context X))) eqn: FULL.
    + rewrite Nat.eqb_eq in FULL. econs 1.
      change (Instantiates sigma (apps (apps (@Con_trm extended_language (flexible X)) us) [N]) (subst_trm (@context_subst extended_language (meta_context X) (us' ++ [N'])) (sigma X))).
      rewrite <- apps_app with (M := @Con_trm extended_language (flexible X)) (Ms := us) (Ms' := [N]).
      apply Instantiates_spine; [ | exact ARGUMENTS'].
      rewrite length_app. simpl. lia.
    + rewrite Nat.eqb_neq in FULL. eapply _instantiation_spec_pending with (us := us ++ [N]); [ | exact ARGUMENTS' | ].
      * now rewrite apps_app.
      * rewrite length_app. simpl. lia.
Qed.

Lemma _instantiation_worker_spec (sigma : assignment) (M : term)
  : _instantiation_spec sigma M (_instantiation_worker sigma M).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl.
  - econs 1. econs.
  - apply _instantiation_apply_spec; [exact IH | now apply _instantiation_flush_spec].
  - econs 1. apply Instantiates_lam. now apply _instantiation_flush_spec.
  - econs 1. econs.
  - destruct (meta_context X) as [ | [x A] Psi] eqn: CONTEXT; simpl.
    + econs 1. apply Instantiates_empty_context. exact CONTEXT.
    + eapply _instantiation_spec_pending with (us := []); [reflexivity | econs | ].
      simpl. rewrite CONTEXT. simpl. lia.
Qed.

Corollary Instantiates_total (sigma : assignment) (M : term)
  : Instantiates sigma M (instantiate sigma M).
Proof.
  apply _instantiation_flush_spec. apply _instantiation_worker_spec.
Qed.

Corollary instantiate_var (sigma : assignment) (x : name)
  : instantiate sigma (Var_trm x) = Var_trm x.
Proof.
  reflexivity.
Qed.

Corollary instantiate_external (sigma : assignment) (c : L.(constants))
  : instantiate sigma (@Con_trm extended_language (external c)) = @Con_trm extended_language (external c).
Proof.
  reflexivity.
Qed.

Corollary instantiate_lam (sigma : assignment) (x : name) (A : typ extended_language) (M : term)
  : instantiate sigma (Lam_trm x A M) = Lam_trm x A (instantiate sigma M).
Proof.
  reflexivity.
Qed.

Corollary instantiate_bare (sigma : assignment) (X : meta)
  : instantiate sigma (@Con_trm extended_language (flexible X)) = @lams extended_language (meta_context X) (sigma X).
Proof.
  unfold instantiate. simpl. destruct (meta_context X) eqn: CONTEXT; simpl; now rewrite ?CONTEXT.
Qed.

Corollary instantiate_empty_context (sigma : assignment) (X : meta)
  (EMPTY : meta_context X = [])
  : instantiate sigma (@Con_trm extended_language (flexible X)) = sigma X.
Proof.
  rewrite instantiate_bare, EMPTY. reflexivity.
Qed.

Lemma _instantiation_worker_partial (sigma : assignment) (X : meta) (us : list term)
  (PARTIAL : length us < length (meta_context X))
  : _instantiation_worker sigma (apps (@Con_trm extended_language (flexible X)) us) = _instantiation_pending X (map (instantiate sigma) us).
Proof.
  revert PARTIAL. induction us using rev_ind; intros PARTIAL.
  - simpl. destruct (meta_context X); [ | reflexivity]. simpl in PARTIAL. lia.
  - rewrite length_app in PARTIAL. simpl in PARTIAL.
    assert (PARTIAL' : length us < length (meta_context X)) by lia.
    rewrite apps_app. simpl apps. unfold _instantiation_worker at 1. fold _instantiation_worker.
    rewrite IHus by exact PARTIAL'. unfold _instantiation_apply.
    assert (FULL : Nat.eqb (S (length (map (instantiate sigma) us))) (length (meta_context X)) = false).
    { rewrite Nat.eqb_neq. rewrite length_map. lia. }
    rewrite FULL, map_app. reflexivity.
Qed.

Corollary instantiate_partial (sigma : assignment) (X : meta) (us : list term)
  (PARTIAL : length us < length (meta_context X))
  : instantiate sigma (apps (@Con_trm extended_language (flexible X)) us) = apps (@lams extended_language (meta_context X) (sigma X)) (map (instantiate sigma) us).
Proof.
  unfold instantiate at 1. rewrite _instantiation_worker_partial by exact PARTIAL. reflexivity.
Qed.

Lemma _instantiation_worker_full (sigma : assignment) (X : meta) (us : list term)
  (NONEMPTY : 0 < length (meta_context X))
  (FULL : length us = length (meta_context X))
  : _instantiation_worker sigma (apps (@Con_trm extended_language (flexible X)) us) = _instantiation_plain (subst_trm (@context_subst extended_language (meta_context X) (map (instantiate sigma) us)) (sigma X)).
Proof.
  induction us using rev_ind.
  - simpl in FULL. lia.
  - assert (PARTIAL : length us < length (meta_context X)).
    { rewrite length_app in FULL. simpl in FULL. lia. }
    rewrite apps_app. simpl apps. unfold _instantiation_worker at 1. fold _instantiation_worker.
    rewrite _instantiation_worker_partial by exact PARTIAL. unfold _instantiation_apply.
    assert (FULL' : Nat.eqb (S (length (map (instantiate sigma) us))) (length (meta_context X)) = true).
    { rewrite Nat.eqb_eq. rewrite length_map, length_app in *. simpl in FULL. lia. }
    rewrite FULL', map_app. reflexivity.
Qed.

Corollary instantiate_full_contextual_spine (sigma : assignment) (X : meta) (us : list term)
  (NONEMPTY : 0 < length (meta_context X))
  (FULL : length us = length (meta_context X))
  : instantiate sigma (apps (@Con_trm extended_language (flexible X)) us) = subst_trm (@context_subst extended_language (meta_context X) (map (instantiate sigma) us)) (sigma X).
Proof.
  unfold instantiate at 1. rewrite _instantiation_worker_full; [reflexivity | exact NONEMPTY | exact FULL].
Qed.

Lemma _instantiation_worker_plain_apps (sigma : assignment) (M : term) (M' : term) (us : list term)
  (PLAIN : _instantiation_worker sigma M = _instantiation_plain M')
  : _instantiation_worker sigma (apps M us) = _instantiation_plain (apps M' (map (instantiate sigma) us)).
Proof.
  revert M M' PLAIN. induction us as [ | u us IH]; intros M M' PLAIN; simpl.
  - exact PLAIN.
  - apply IH. change (_instantiation_apply sigma (_instantiation_worker sigma M) (instantiate sigma u) = _instantiation_plain (App_trm M' (instantiate sigma u))).
    now rewrite PLAIN.
Qed.

Corollary instantiate_extra_applications (sigma : assignment) (X : meta) (us : list term) (us' : list term)
  (NONEMPTY : 0 < length (meta_context X))
  (FULL : length us = length (meta_context X))
  : instantiate sigma (apps (@Con_trm extended_language (flexible X)) (us ++ us')) = apps (subst_trm (@context_subst extended_language (meta_context X) (map (instantiate sigma) us)) (sigma X)) (map (instantiate sigma) us').
Proof.
  unfold instantiate at 1. rewrite apps_app. rewrite _instantiation_worker_plain_apps with (M' := subst_trm (@context_subst extended_language (meta_context X) (map (instantiate sigma) us)) (sigma X)); [reflexivity | ].
  now apply _instantiation_worker_full.
Qed.

Corollary instantiate_empty_context_apps (sigma : assignment) (X : meta) (us : list term)
  (EMPTY : meta_context X = [])
  : instantiate sigma (apps (@Con_trm extended_language (flexible X)) us) = apps (sigma X) (map (instantiate sigma) us).
Proof.
  unfold instantiate at 1. rewrite _instantiation_worker_plain_apps with (M' := sigma X); [reflexivity | ].
  simpl. now rewrite EMPTY.
Qed.

Corollary instantiate_beta_redex (sigma : assignment) (x : name) (A : typ extended_language) (M : term) (N : term)
  : instantiate sigma (App_trm (Lam_trm x A M) N) = App_trm (Lam_trm x A (instantiate sigma M)) (instantiate sigma N).
Proof.
  reflexivity.
Qed.

Lemma _instantiation_worker_pending_meta (sigma : assignment) (M : term) (X : meta) (us : list term)
  (PENDING : _instantiation_worker sigma M = _instantiation_pending X us)
  : In X (metas M).
Proof.
  pose proof (_instantiation_worker_spec sigma M) as SPEC. rewrite PENDING in SPEC. inv SPEC.
  apply metas_apps_head. simpl. now left.
Qed.

Lemma _instantiation_worker_plain_rigid (sigma : assignment) (M : term)
  (RIGID : rigid_atom (fst (spine M)))
  : _instantiation_worker sigma M = _instantiation_plain (instantiate sigma M).
Proof.
  unfold instantiate. destruct (_instantiation_worker sigma M) as [N | X us] eqn: RUN; [reflexivity | ].
  pose proof (_instantiation_worker_spec sigma M) as SPEC. rewrite RUN in SPEC. inv SPEC.
  rewrite spine_apps in RIGID. simpl in RIGID. inv RIGID.
Qed.

Corollary instantiate_rigid_apps (sigma : assignment) (M : term) (us : list term)
  (RIGID : rigid_atom (fst (spine M)))
  : instantiate sigma (apps M us) = apps (instantiate sigma M) (map (instantiate sigma) us).
Proof.
  unfold instantiate at 1. rewrite _instantiation_worker_plain_apps with (M' := instantiate sigma M); [reflexivity | ].
  now apply _instantiation_worker_plain_rigid.
Qed.

Lemma _instantiation_worker_ext (sigma : assignment) (sigma' : assignment) (M : term)
  (AGREE : forall X : meta, In X (metas M) -> sigma X = sigma' X)
  : _instantiation_worker sigma M = _instantiation_worker sigma' M.
Proof.
  revert AGREE. induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros AGREE; simpl; try reflexivity.
  - assert (AGREE_L : forall X : meta, In X (metas M) -> sigma X = sigma' X).
    { intros X IN. apply AGREE. simpl. apply in_or_app. now left. }
    assert (AGREE_R : forall X : meta, In X (metas M') -> sigma X = sigma' X).
    { intros X IN. apply AGREE. simpl. apply in_or_app. now right. }
    rewrite IH by exact AGREE_L. rewrite IH' by exact AGREE_R.
    destruct (_instantiation_worker sigma' M) as [N | X us] eqn: RUN; destruct (_instantiation_worker sigma' M') as [N' | X' us'] eqn: RUN'; unfold _instantiation_apply, _instantiation_flush.
    + reflexivity.
    + obtain IN with RUN' by _instantiation_worker_pending_meta. now rewrite AGREE_R by exact IN.
    + obtain IN with RUN by _instantiation_worker_pending_meta. now rewrite AGREE_L by exact IN.
    + obtain IN with RUN by _instantiation_worker_pending_meta. obtain IN' with RUN' by _instantiation_worker_pending_meta.
      now rewrite AGREE_L with (X := X), AGREE_R with (X := X') by assumption.
  - rewrite IH by exact AGREE. destruct (_instantiation_worker sigma' M) as [N | X us] eqn: RUN; unfold _instantiation_flush; [reflexivity | ].
    obtain IN with RUN by _instantiation_worker_pending_meta. now rewrite AGREE by exact IN.
  - destruct (L.null (meta_context X)); [ | reflexivity]. f_equal. apply AGREE. simpl. now left.
Qed.

Lemma instantiate_ext (sigma : assignment) (sigma' : assignment) (M : term)
  (AGREE : forall X : meta, In X (metas M) -> sigma X = sigma' X)
  : instantiate sigma M = instantiate sigma' M.
Proof.
  unfold instantiate. rewrite _instantiation_worker_ext with (sigma' := sigma') by exact AGREE.
  destruct (_instantiation_worker sigma' M) as [N | X us] eqn: RUN; simpl; [reflexivity | ].
  obtain IN with RUN by _instantiation_worker_pending_meta. now rewrite AGREE by exact IN.
Qed.

Lemma _instantiation_worker_embed (sigma : assignment) (M : trm L)
  : _instantiation_worker sigma (embed M) = _instantiation_plain (embed M).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | c]; simpl; try reflexivity.
  - now rewrite IH, IH'.
  - now rewrite IH.
Qed.

Corollary instantiate_embed (sigma : assignment) (M : trm L)
  : instantiate sigma (embed M) = embed M.
Proof.
  unfold instantiate. now rewrite _instantiation_worker_embed.
Qed.

Lemma instantiate_ground (sigma : assignment) (M : term)
  (GROUND : metas M = [])
  : instantiate sigma M = M.
Proof.
  obtain (M' & OBS) with GROUND by unembed_complete.
  obtain EQ with OBS by embed_unembed. rewrite <- EQ. apply instantiate_embed.
Qed.

End DIRECT_INSTANTIATION.

Section SUBSTITUTION_EQUALITY.

Context {L : language}.

Lemma equality_subst_images (Gamma : ctx L) (Gamma' : ctx L) (s : subst L) (s' : subst L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (TYPED : TypingSubst Gamma' s Gamma)
  (TYPED' : TypingSubst Gamma' s' Gamma)
  (AGREE : forall x : name, forall A' : typ L, Lookup x A' Gamma -> Gamma' ⊢ s x = s' x ⦂ A')
  : Gamma' ⊢ subst_trm s M = subst_trm s' M ⦂ A.
Proof.
  obtain T with TYPED TYPING by TypingSubst_preserves_Typing.
  obtain T' with TYPED' TYPING by TypingSubst_preserves_Typing.
  set (rho := sem_reflected_env Gamma' (fun x : name => x)).
  assert (ENV : sem_env_rel rho rho) by now apply sem_reflected_env_related.
  set (rho' := fun x : name => fun A' : typ L => fun LOOKUP : Lookup x A' Gamma => sem_denote (TYPED x A' LOOKUP) rho).
  set (rho'' := fun x : name => fun A' : typ L => fun LOOKUP : Lookup x A' Gamma => sem_denote (TYPED' x A' LOOKUP) rho).
  assert (RELATED : sem_env_rel rho' rho'').
  { intros x A' LOOKUP LOOKUP'. unfold rho', rho''.
    eapply sem_equality; [now apply AGREE | exact ENV].
  }
  apply sem_equality_complete with (T := T) (T' := T').
  eapply sem_rel_trans with (v' := sem_denote TYPING rho').
  - apply sem_rel_sym. eapply sem_denote_subst.
    + intros x A' FREE LOOKUP. exact (TYPED x A' LOOKUP).
    + exact ENV.
    + intros x A' FREE LOOKUP TX. unfold rho'.
      rewrite sem_denote_proof with (T := TX) (T' := TYPED x A' LOOKUP).
      now apply sem_denote_related.
  - eapply sem_rel_trans with (v' := sem_denote TYPING rho'').
    + now apply sem_denote_related.
    + eapply sem_denote_subst.
      * intros x A' FREE LOOKUP. exact (TYPED' x A' LOOKUP).
      * exact ENV.
      * intros x A' FREE LOOKUP TX. unfold rho''.
        rewrite sem_denote_proof with (T := TX) (T' := TYPED' x A' LOOKUP).
        now apply sem_denote_related.
Qed.

End SUBSTITUTION_EQUALITY.

Section DIRECT_LAWS.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).
#[local] Abbreviation term_type := (typ extended_language).
#[local] Abbreviation eqn := (equation (L := extended_language)).

Corollary instantiate_closed_equality (sigma : assignment) (Gamma : context) (M : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ instantiate sigma M = _instantiate_closed sigma M ⦂ A.
Proof.
  apply equality_symmetric. apply _Instantiates_closed_adequate; [exact TYPED | exact TYPING | apply Instantiates_total].
Qed.

Corollary instantiate_typing (sigma : assignment) (Gamma : context) (M : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  : Typing Gamma (instantiate sigma M) A.
Proof.
  exact (Instantiates_typing sigma Gamma M (instantiate sigma M) A TYPED TYPING (Instantiates_total sigma M)).
Defined.

Corollary Instantiates_adequate (sigma : assignment) (Gamma : context) (M : term) (N : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (INSTANCE : Instantiates sigma M N)
  : Gamma ⊢ instantiate sigma M = N ⦂ A.
Proof.
  eapply Instantiates_unique; [exact TYPED | exact TYPING | apply Instantiates_total | exact INSTANCE].
Qed.

Corollary instantiate_equality (sigma : assignment) (Gamma : context) (M : term) (M' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : Gamma ⊢ instantiate sigma M = instantiate sigma M' ⦂ A.
Proof.
  eapply Instantiates_equality; [exact TYPED | exact EQUAL | apply Instantiates_total | apply Instantiates_total].
Qed.

Lemma instantiate_equiv_on (sigma : assignment) (sigma' : assignment) (Gamma : context) (M : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (TYPING : Typing Gamma M A)
  (AGREE : assignment_equiv_on (metas M) sigma sigma')
  : Gamma ⊢ instantiate sigma M = instantiate sigma' M ⦂ A.
Proof.
  eapply equality_transitive; [now apply instantiate_closed_equality | ].
  eapply equality_transitive.
  - apply _instantiate_closed_equiv_on; [exact TYPED | exact TYPED' | exact TYPING | exact AGREE].
  - apply equality_symmetric. now apply instantiate_closed_equality.
Qed.

Lemma instantiate_identity (Gamma : context) (M : term) (A : term_type)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ instantiate identity_assignment M = M ⦂ A.
Proof.
  eapply equality_transitive.
  - apply instantiate_closed_equality; [apply identity_assignment_typed | exact TYPING].
  - now apply _instantiate_closed_identity.
Qed.

Corollary instantiate_compose (sigma : assignment) (sigma' : assignment) (Gamma : context) (M : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ instantiate (assignment_compose sigma sigma') M = instantiate sigma (instantiate sigma' M) ⦂ A.
Proof.
  apply equality_symmetric. eapply Instantiates_compose; [exact TYPED | exact TYPED' | exact TYPING | apply Instantiates_total | apply Instantiates_total | apply Instantiates_total].
Qed.

Corollary assignment_compose_instantiate (sigma : assignment) (sigma' : assignment) (X : meta)
  (TYPED : assignment_typed sigma)
  (TYPED' : assignment_typed sigma')
  : @equality extended_language (meta_context X) (assignment_compose sigma sigma' X) (instantiate sigma (sigma' X)) (meta_type X).
Proof.
  apply equality_symmetric. apply instantiate_closed_equality; [exact TYPED | apply TYPED'].
Qed.

Lemma _instantiate_apps_spec (sigma : assignment) (M : term) (Ms : list term)
  : Instantiates sigma (apps M Ms) (apps (instantiate sigma M) (map (instantiate sigma) Ms)).
Proof.
  assert (ARGS : Forall2 (Instantiates sigma) Ms (map (instantiate sigma) Ms)).
  { induction Ms as [ | M' Ms IH]; simpl; [econs | ]. econs; [apply Instantiates_total | exact IH]. }
  apply _Instantiates_apps; [apply Instantiates_total | exact ARGS].
Qed.

Corollary instantiate_apps (sigma : assignment) (Gamma : context) (M : term) (Ms : list term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma (apps M Ms) A)
  : Gamma ⊢ instantiate sigma (apps M Ms) = apps (instantiate sigma M) (map (instantiate sigma) Ms) ⦂ A.
Proof.
  apply Instantiates_adequate; [exact TYPED | exact TYPING | apply _instantiate_apps_spec].
Qed.

Lemma instantiate_subst (sigma : assignment) (Gamma : context) (Gamma' : context) (s : subst extended_language) (M : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (SUBST_TYPED : TypingSubst Gamma' s Gamma)
  : Gamma' ⊢ instantiate sigma (subst_trm s M) = subst_trm (fun x : name => instantiate sigma (s x)) (instantiate sigma M) ⦂ A.
Proof.
  assert (T : Typing Gamma' (subst_trm s M) A).
  { now apply TypingSubst_preserves_Typing with (Delta := Gamma). }
  assert (TS : TypingSubst Gamma' (fun x : name => _instantiate_closed sigma (s x)) Gamma).
  { intros x A' LOOKUP. apply _instantiate_closed_typing; [exact TYPED | now apply SUBST_TYPED]. }
  assert (TS' : TypingSubst Gamma' (fun x : name => instantiate sigma (s x)) Gamma).
  { intros x A' LOOKUP. apply instantiate_typing; [exact TYPED | now apply SUBST_TYPED]. }
  eapply equality_transitive; [now apply instantiate_closed_equality | ].
  eapply equality_transitive.
  - apply alpha_equiv_equality.
    + apply _instantiate_closed_typing; [exact TYPED | exact T].
    + apply _instantiate_closed_subst. now apply assignment_typed_closed.
  - eapply equality_transitive.
    + apply equality_subst with (Gamma := Gamma); [ | exact TS]. apply equality_symmetric. now apply instantiate_closed_equality.
    + apply equality_subst_images with (Gamma := Gamma).
      * now apply instantiate_typing.
      * exact TS.
      * exact TS'.
      * intros x A' LOOKUP. apply equality_symmetric. apply instantiate_closed_equality; [exact TYPED | now apply SUBST_TYPED].
Qed.

Lemma instantiate_one_subst (sigma : assignment) (Gamma : context) (x : name) (M : term) (M' : term) (A : term_type) (A' : term_type)
  (TYPED : assignment_typed sigma)
  (ARGUMENT : Typing Gamma M A)
  (BODY : Typing ((x, A) :: Gamma) M' A')
  : Gamma ⊢ instantiate sigma (subst_trm (one_subst x M) M') = subst_trm (one_subst x (instantiate sigma M)) (instantiate sigma M') ⦂ A'.
Proof.
  assert (TS : TypingSubst Gamma (one_subst x M) ((x, A) :: Gamma)) by now apply TypingSubst_one.
  assert (TS' : TypingSubst Gamma (fun x' : name => instantiate sigma (one_subst x M x')) ((x, A) :: Gamma)).
  { intros x' A'' LOOKUP. apply instantiate_typing; [exact TYPED | now apply TS]. }
  eapply equality_transitive.
  - apply instantiate_subst with (Gamma := (x, A) :: Gamma); [exact TYPED | exact BODY | exact TS].
  - apply equality_subst_images with (Gamma := (x, A) :: Gamma).
    + now apply instantiate_typing.
    + exact TS'.
    + apply TypingSubst_one. now apply instantiate_typing.
    + intros x' A'' LOOKUP.
      obtain T with LOOKUP by TS.
      obtain T' with LOOKUP by TS'.
      unfold one_subst, cons_subst, nil_subst in T, T' |- *.
      destruct (B.decide (x' = x)); [now apply equality_refl | ].
      change (Gamma ⊢ instantiate sigma (Var_trm x') = _instantiate_closed sigma (Var_trm x') ⦂ A'').
      now apply instantiate_closed_equality.
Qed.

Lemma instantiate_subst1 (sigma : assignment) (Gamma : context) (x : name) (M : term) (M' : term) (A : term_type) (A' : term_type)
  (TYPED : assignment_typed sigma)
  (ARGUMENT : Typing Gamma M A)
  (BODY : Typing ((x, A) :: Gamma) M' A')
  : Gamma ⊢ instantiate sigma (subst1 x M M') = subst1 x (instantiate sigma M) (instantiate sigma M') ⦂ A'.
Proof.
  eapply equality_transitive with (M' := instantiate sigma (subst_trm (one_subst x M) M')).
  - apply instantiate_equality; [exact TYPED | ]. apply equality_symmetric. apply alpha_equiv_equality.
    + now apply Typing_one with (A := A).
    + symmetry. apply subst1_nice.
  - eapply equality_transitive with (M' := subst_trm (one_subst x (instantiate sigma M)) (instantiate sigma M')); [now apply instantiate_one_subst with (A := A) | ].
    apply alpha_equiv_equality.
    + apply Typing_one with (A := A); now apply instantiate_typing.
    + symmetry. apply subst1_nice.
Qed.

Corollary instantiate_alpha_equality (sigma : assignment) (Gamma : context) (M : term) (M' : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (ALPHA : alpha_equiv M M')
  : Gamma ⊢ instantiate sigma M = instantiate sigma M' ⦂ A.
Proof.
  apply instantiate_equality; [exact TYPED | now apply alpha_equiv_equality].
Qed.

Corollary instantiate_NbE_closed (sigma : assignment) (Gamma : context) (M : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (RESULT_TYPING : Typing Gamma (instantiate sigma M) A)
  (CLOSED_TYPING : Typing Gamma (_instantiate_closed sigma M) A)
  : alpha_equiv (NbE (instantiate sigma M) RESULT_TYPING) (NbE (_instantiate_closed sigma M) CLOSED_TYPING).
Proof.
  apply NbE_complete. now apply instantiate_closed_equality.
Qed.

Corollary instantiate_NbE_adequate (sigma : assignment) (Gamma : context) (M : term) (N : term) (A : term_type)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  (INSTANCE : Instantiates sigma M N)
  (RESULT_TYPING : Typing Gamma (instantiate sigma M) A)
  (RESULT_TYPING' : Typing Gamma N A)
  : alpha_equiv (NbE (instantiate sigma M) RESULT_TYPING) (NbE N RESULT_TYPING').
Proof.
  apply NbE_complete. now apply Instantiates_adequate.
Qed.

Corollary instantiate_identity_normal (Gamma : context) (M : term) (A : term_type)
  (TYPING : Typing Gamma M A)
  : alpha_equiv (NbE (instantiate identity_assignment M) (instantiate_typing identity_assignment Gamma M A identity_assignment_typed TYPING)) (NbE M TYPING).
Proof.
  apply NbE_complete. now apply instantiate_identity.
Qed.

Lemma solves_iff_instantiate (sigma : assignment) (Es : problem)
  (TYPED : assignment_typed sigma)
  : solves sigma Es <-> (forall E : eqn, In E Es -> E.(equation_context) ⊢ instantiate sigma E.(equation_lhs) = instantiate sigma E.(equation_rhs) ⦂ E.(equation_type)).
Proof.
  split; intros SOLVES E IN.
  - eapply equality_transitive.
    + apply instantiate_closed_equality; [exact TYPED | exact E.(equation_lhs_typing)].
    + eapply equality_transitive; [now apply SOLVES | ].
      apply equality_symmetric. apply instantiate_closed_equality; [exact TYPED | exact E.(equation_rhs_typing)].
  - eapply equality_transitive.
    + apply equality_symmetric. apply instantiate_closed_equality; [exact TYPED | exact E.(equation_lhs_typing)].
    + eapply equality_transitive; [now apply SOLVES | ].
      apply instantiate_closed_equality; [exact TYPED | exact E.(equation_rhs_typing)].
Qed.

Lemma solves_cons (sigma : assignment) (E : eqn) (Es : problem)
  (TYPED : assignment_typed sigma)
  : solves sigma (E :: Es) <-> ((E.(equation_context) ⊢ instantiate sigma E.(equation_lhs) = instantiate sigma E.(equation_rhs) ⦂ E.(equation_type)) /\ solves sigma Es).
Proof.
  rewrite solves_iff_instantiate with (TYPED := TYPED). split.
  - intros SOLVES. split.
    + apply SOLVES. now left.
    + rewrite solves_iff_instantiate; [ | exact TYPED]. intros E' IN. apply SOLVES. now right.
  - intros (EQUAL & SOLVES) E' [<- | IN]; [exact EQUAL | ].
    apply solves_iff_instantiate with (Es := Es); [exact TYPED | exact SOLVES | exact IN].
Qed.

End DIRECT_LAWS.

Section DIRECT_SPINES.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).
#[local] Abbreviation context := (ctx extended_language).

Lemma Instantiates_spine_canonical (sigma : assignment) (X : meta) (us : list term)
  (LEN : length (meta_context X) = length us)
  : Instantiates sigma (apps (@Con_trm extended_language (flexible X)) us) (subst_trm (@context_subst extended_language (meta_context X) (map (instantiate sigma) us)) (sigma X)).
Proof.
  apply Instantiates_spine; [exact LEN | ].
  clear LEN. induction us as [ | u us IH]; simpl; [econs | ].
  econs; [apply Instantiates_total | exact IH].
Qed.

Corollary instantiate_spine (sigma : assignment) (Gamma : context) (X : meta) (us : list term)
  (TYPED : assignment_typed sigma)
  (TYPING : Typing Gamma (apps (@Con_trm extended_language (flexible X)) us) (meta_type X))
  (LEN : length (meta_context X) = length us)
  : Gamma ⊢ instantiate sigma (apps (@Con_trm extended_language (flexible X)) us) = subst_trm (@context_subst extended_language (meta_context X) (map (instantiate sigma) us)) (sigma X) ⦂ meta_type X.
Proof.
  apply Instantiates_adequate; [exact TYPED | exact TYPING | now apply Instantiates_spine_canonical].
Qed.

End DIRECT_SPINES.

Section DIRECT_SUPPORT.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation term := (trm extended_language).

Lemma metas_apps (M : term) (Ms : list term)
  : metas (apps M Ms) = metas M ++ flat_map metas Ms.
Proof.
  revert M. induction Ms as [ | M' Ms IH]; intros M; simpl.
  - now rewrite app_nil_r.
  - rewrite IH. simpl. now rewrite app_assoc.
Qed.

Lemma _context_subst_metas (Psi : ctx extended_language) (us : list term) (Xs : list meta)
  (IMAGES : forall u : term, In u us -> incl (metas u) Xs)
  : forall x : name, incl (metas (context_subst Psi us x)) Xs.
Proof.
  revert us IMAGES. induction Psi as [ | [x A] Psi IH]; intros [ | u us] IMAGES x'; try apply incl_nil_l.
  rewrite context_subst_cons. unfold cons_subst.
  destruct (B.decide (x' = x)).
  - apply IMAGES. now left.
  - apply IH. intros u' IN. apply IMAGES. now right.
Qed.

Lemma Instantiates_support (sigma : assignment) (M : term) (N : term)
  (INSTANCE : Instantiates sigma M N)
  : forall Xs : list meta, (forall X : meta, In X (metas M) -> incl (metas (sigma X)) Xs) -> incl (metas N) Xs.
Proof.
  induction INSTANCE as [x | M M' N N' FUNCTION IHF ARGUMENT IHA | x A M M' BODY IH | c | X | X us us' LEN ARGUMENTS IHARGS]; intros Xs SUPPORT; simpl in *.
  - apply incl_nil_l.
  - apply incl_app.
    + apply IHF. intros X IN. apply SUPPORT. apply in_or_app. now left.
    + apply IHA. intros X IN. apply SUPPORT. apply in_or_app. now right.
  - now apply IH.
  - apply incl_nil_l.
  - rewrite metas_lams. apply SUPPORT. now left.
  - rewrite metas_apps in SUPPORT. simpl in SUPPORT.
    apply metas_subst_incl.
    + apply SUPPORT. now left.
    + apply _context_subst_metas. intros u' IN.
      assert (SUPPORT' : forall u : term, In u us -> forall X' : meta, In X' (metas u) -> incl (metas (sigma X')) Xs).
      { intros u IN' X' IN''. apply SUPPORT. right. rewrite in_flat_map. now exists u. }
      clear SUPPORT LEN. revert u' IN SUPPORT'.
      induction IHARGS as [ | u u' us us' REL IHU RELS IHUS IH]; intros u'' IN SUPPORT'; simpl in IN.
      * contradiction.
      * destruct IN as [<- | IN].
        { apply IHU. intros X' IN'. apply SUPPORT' with (u := u); [now left | exact IN']. }
        apply IH; [exact IN | ]. intros u''' IN' X' IN''.
        apply SUPPORT' with (u := u'''); [now right | exact IN''].
Qed.

Corollary Instantiates_metas_incl (sigma : assignment) (M : term) (N : term)
  (INSTANCE : Instantiates sigma M N)
  : incl (metas N) (flat_map (fun X : meta => metas (sigma X)) (metas M)).
Proof.
  eapply Instantiates_support; [exact INSTANCE | ].
  intros X IN X' IN'. rewrite in_flat_map. now exists X.
Qed.

Lemma _context_subst_member (Psi : ctx extended_language) (us : list term) (x : name)
  (LEN : length Psi = length us)
  (IN : In x (map fst Psi))
  : In (context_subst Psi us x) us.
Proof.
  revert us LEN. induction Psi as [ | [x' A] Psi IH]; intros [ | u us] LEN; simpl in LEN, IN; try discriminate; try contradiction.
  rewrite context_subst_cons. unfold cons_subst.
  destruct (B.decide (x = x')) as [EQ | NE].
  - now left.
  - right. apply IH; [intuition congruence | lia].
Qed.

Lemma Instantiates_free (sigma : assignment) (M : term) (N : term)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (INSTANCE : Instantiates sigma M N)
  : forall x : name, is_free_in x N = true -> is_free_in x M = true.
Proof.
  induction INSTANCE as [x | M M' N N' FUNCTION IHF ARGUMENT IHA | x A M M' BODY IH | c | X | X us us' LEN ARGUMENTS IHARGS]; intros x' FREE; simpl in *.
  - exact FREE.
  - rewrite orb_true_iff in FREE |- *. destruct FREE as [FREE | FREE].
    + left. now apply IHF.
    + right. now apply IHA.
  - rewrite andb_true_iff in FREE |- *. destruct FREE as (FRESH & FREE).
    split; [exact FRESH | now apply IH].
  - discriminate.
  - rewrite CLOSED in FREE. discriminate.
  - rewrite <- free_in_wrt_iff in FREE. destruct FREE as (x'' & FREE & FREE').
    assert (IN : In x'' (map fst (meta_context X))).
    { destruct (in_dec name_hasEqDec x'' (map fst (meta_context X))) as [IN | NOT_IN]; [exact IN | ].
      assert (FREE'' : is_free_in x'' (@lams extended_language (meta_context X) (sigma X)) = true).
      { rewrite lams_free. now split. }
      rewrite CLOSED in FREE''. discriminate.
    }
    assert (IN' : In (@context_subst extended_language (meta_context X) us' x'') us').
    { apply _context_subst_member; [ | exact IN].
      obtain LENGTH with ARGUMENTS by Forall2_length.
      change (length (@meta_context L X) = length us'). now rewrite LEN.
    }
    rewrite apps_free. right.
    remember (@context_subst extended_language (meta_context X) us' x'') as u'' eqn: EQ in IN', FREE'.
    clear EQ IN FREE LEN. revert u'' IN' FREE'.
    induction IHARGS as [ | u u' us us' REL IHU RELS IHUS IH]; intros u'' IN' FREE'.
    + contradiction.
    + simpl in IN'. destruct IN' as [EQ | IN'].
      * exists u. split; [now left | ]. apply IHU. now rewrite EQ.
      * obtain (u''' & IN'' & FREE'') with IN' FREE' by IH.
        exists u'''. split; [now right | exact FREE''].
Qed.

Corollary metas_instantiate_incl (sigma : assignment) (M : term)
  : incl (metas (instantiate sigma M)) (flat_map (fun X : meta => metas (sigma X)) (metas M)).
Proof.
  apply Instantiates_metas_incl. apply Instantiates_total.
Qed.

Corollary instantiate_support (sigma : assignment) (M : term) (Xs : list meta)
  (SUPPORT : forall X : meta, In X (metas M) -> forall X' : meta, In X' (metas (sigma X)) -> In X' Xs)
  : incl (metas (instantiate sigma M)) Xs.
Proof.
  eapply Instantiates_support; [apply Instantiates_total | exact SUPPORT].
Qed.

Corollary instantiate_free_incl (sigma : assignment) (M : term)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : forall x : name, is_free_in x (instantiate sigma M) = true -> is_free_in x M = true.
Proof.
  eapply Instantiates_free; [exact CLOSED | apply Instantiates_total].
Qed.

Corollary instantiate_FVs_incl (sigma : assignment) (M : term)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : incl (FVs (instantiate sigma M)) (FVs M).
Proof.
  intros x IN. rewrite <- is_free_in_iff in IN |- *.
  eapply instantiate_free_incl; [exact CLOSED | exact IN].
Qed.

Lemma instantiate_fresh (sigma : assignment) (M : term) (x : name)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (FRESH : is_free_in x M = false)
  : is_free_in x (instantiate sigma M) = false.
Proof.
  rewrite <- not_true_iff_false. intros FREE.
  obtain FREE' with CLOSED FREE by instantiate_free_incl. congruence.
Qed.

Corollary instantiate_lams (sigma : assignment) (Psi : ctx extended_language) (M : term)
  : instantiate sigma (lams Psi M) = lams Psi (instantiate sigma M).
Proof.
  induction Psi as [ | [x A] Psi IH]; simpl; [reflexivity | ]. now rewrite instantiate_lam, IH.
Qed.

Corollary rigid_atom_instantiate (sigma : assignment) (M : term)
  (ATOM : rigid_atom M)
  : instantiate sigma M = M.
Proof.
  now destruct ATOM.
Qed.

Lemma instantiate_rigid_spine (sigma : assignment) (M : term)
  (RIGID : rigid_atomb M = true)
  : instantiate sigma M = apps (fst (spine M)) (map (instantiate sigma) (snd (spine M))).
Proof.
  pose proof (spine_reconstruct M) as RECONSTRUCT.
  rewrite <- RECONSTRUCT at 1.
  change (instantiate sigma (apps (fst (spine M)) (snd (spine M))) = apps (fst (spine M)) (map (instantiate sigma) (snd (spine M)))).
  unfold rigid_atomb in RIGID.
  destruct (fst (spine M)) as [x | M' M'' | x A M' | [c | X]]; try discriminate.
  - rewrite instantiate_rigid_apps; [reflexivity | econs].
  - rewrite instantiate_rigid_apps; [reflexivity | econs].
Qed.

Lemma instantiated_rigid_head (sigma : assignment) (M : term)
  (ATOM : rigid_atom (fst (spine M)))
  : fst (spine (instantiate sigma M)) = fst (spine M).
Proof.
  pose proof (spine_reconstruct M) as RECONSTRUCT.
  rewrite <- RECONSTRUCT at 1. rewrite instantiate_rigid_apps.
  - rewrite rigid_atom_instantiate by exact ATOM.
    rewrite spine_apps. simpl. now apply rigid_atom_spine_head.
  - rewrite rigid_atom_spine_head by exact ATOM. exact ATOM.
Qed.

Lemma instantiate_convertible (sigma : assignment) (Gamma : ctx extended_language) (M : term) (M' : term)
  (TYPED : assignment_typed sigma)
  (EQUAL : convertible Gamma M M')
  : convertible Gamma (instantiate sigma M) (instantiate sigma M').
Proof.
  destruct EQUAL as [A T T' EQUAL]. econs.
  - eapply instantiate_typing; [exact TYPED | exact T].
  - eapply instantiate_typing; [exact TYPED | exact T'].
  - eapply instantiate_equality; [exact TYPED | exact EQUAL].
Qed.

Lemma abstract_names_instantiate (sigma : assignment) (Gamma : ctx extended_language) (xs : list name) (M : term) (M' : term)
  (ABSTRACT : abstract_names Gamma xs M = Some M')
  : abstract_names Gamma xs (instantiate sigma M) = Some (instantiate sigma M').
Proof.
  unfold abstract_names in ABSTRACT |- *.
  destruct (lookup_context Gamma xs) as [Psi | ] eqn: FOUND; [ | discriminate].
  injection ABSTRACT as <-. simpl. now rewrite instantiate_lams.
Qed.

End DIRECT_SUPPORT.

Section DIRECT_ALPHA.

Context {L : language}.

#[local] Abbreviation extended_language := (extended_language (L := L)).
#[local] Abbreviation assignment := (assignment (L := L)).
#[local] Abbreviation meta := (meta (L := L)).
#[local] Abbreviation term := (trm extended_language).

Lemma _alpha_apps (M : term) (M' : term) (us : list term) (us' : list term)
  (HEAD : alpha_equiv M M')
  (ARGS : Forall2 alpha_equiv us us')
  : alpha_equiv (apps M us) (apps M' us').
Proof.
  revert M M' HEAD. induction ARGS; intros M M' HEAD; simpl.
  - exact HEAD.
  - apply IHARGS. now apply alpha_equiv_App.
Qed.

Lemma _context_subst_alpha_renaming (Psi : ctx extended_language) (us : list term) (us' : list term) (s : subst extended_language) (x : name)
  (LEN : length Psi = length us)
  (ARGS : Forall2 (fun u => fun u' => alpha_equiv u' (subst_trm s u)) us us')
  (IN : In x (map fst Psi))
  : alpha_equiv (context_subst Psi us' x) (subst_trm s (context_subst Psi us x)).
Proof.
  revert us us' LEN ARGS. induction Psi as [ | [x' A] Psi IH]; intros us us' LEN ARGS; simpl in IN.
  - contradiction.
  - destruct us as [ | u us]; [discriminate | ]. inv ARGS.
    rewrite !context_subst_cons. unfold cons_subst. destruct (B.decide (x = x')) as [EQ | NE].
    + assumption.
    + apply IH; [intuition congruence | now injection LEN | assumption].
Qed.

Lemma _closed_image_free_context (sigma : assignment) (X : meta) (x : name)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (FREE : is_free_in x (sigma X) = true)
  : In x (map fst (meta_context X)).
Proof.
  destruct (in_dec name_hasEqDec x (map fst (meta_context X))) as [IN | NOT_IN]; [exact IN | ].
  assert (FREE' : is_free_in x (@lams extended_language (meta_context X) (sigma X)) = true).
  { rewrite lams_free. now split. }
  rewrite CLOSED in FREE'. discriminate.
Qed.

Lemma _context_subst_image_alpha_renaming (sigma : assignment) (X : meta) (us : list term) (us' : list term) (s : subst extended_language)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (LEN : length (meta_context X) = length us)
  (ARGS : Forall2 (fun u => fun u' => alpha_equiv u' (subst_trm s u)) us us')
  : alpha_equiv (subst_trm (@context_subst extended_language (meta_context X) us') (sigma X)) (subst_trm s (subst_trm (@context_subst extended_language (meta_context X) us) (sigma X))).
Proof.
  rewrite <- subst_compose_spec. apply alpha_equiv_subst_ext. intros x FREE.
  unfold subst_compose. apply _context_subst_alpha_renaming; [exact LEN | exact ARGS | ].
  now eapply _closed_image_free_context.
Qed.

Variant _instantiation_view_renaming (s : subst extended_language) : _instantiation_view L -> _instantiation_view L -> Prop :=
  | _instantiation_view_renaming_plain (M : term) (M' : term)
    (ALPHA : alpha_equiv M' (subst_trm s M))
    : _instantiation_view_renaming s (_instantiation_plain M) (_instantiation_plain M')
  | _instantiation_view_renaming_pending (X : meta) (us : list term) (us' : list term)
    (ARGS : Forall2 (fun u => fun u' => alpha_equiv u' (subst_trm s u)) us us')
    : _instantiation_view_renaming s (_instantiation_pending X us) (_instantiation_pending X us').

Lemma _instantiation_flush_renaming (sigma : assignment) (s : subst extended_language) (v : _instantiation_view L) (v' : _instantiation_view L)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (RELATED : _instantiation_view_renaming s v v')
  : alpha_equiv (_instantiation_flush sigma v') (subst_trm s (_instantiation_flush sigma v)).
Proof.
  destruct RELATED as [M M' ALPHA | X us us' ARGS]; simpl; [exact ALPHA | ].
  rewrite subst_apps. apply _alpha_apps.
  - rewrite subst_closed by apply CLOSED. apply alpha_equiv_nil_subst.
  - induction ARGS; simpl; econs; eauto.
Qed.

Lemma _instantiation_apply_renaming (sigma : assignment) (s : subst extended_language) (v : _instantiation_view L) (v' : _instantiation_view L) (u : term) (u' : term)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (FUNCTION : _instantiation_view_renaming s v v')
  (ARGUMENT : alpha_equiv u' (subst_trm s u))
  : _instantiation_view_renaming s (_instantiation_apply sigma v u) (_instantiation_apply sigma v' u').
Proof.
  destruct FUNCTION as [M M' ALPHA | X us us' ARGS]; unfold _instantiation_apply.
  - econs 1. simpl. now apply alpha_equiv_App.
  - obtain LEN with ARGS by Forall2_length. rewrite <- LEN.
    assert (ARGS' : Forall2 (fun u => fun u' => alpha_equiv u' (subst_trm s u)) (us ++ [u]) (us' ++ [u'])).
    { apply Forall2_app; [exact ARGS | ]. econs; [exact ARGUMENT | econs]. }
    destruct (Nat.eqb (S (length us)) (length (meta_context X))) eqn: FULL.
    + econs 1. apply _context_subst_image_alpha_renaming; [exact CLOSED | | exact ARGS'].
      rewrite Nat.eqb_eq in FULL. rewrite length_app. simpl. lia.
    + econs 2. exact ARGS'.
Qed.

Lemma _instantiate_fresh (sigma : assignment) (s : subst extended_language) (M : term) (z : name)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (FRESH : is_fresh_in_subst z s M = true)
  : is_fresh_in_subst z s (instantiate sigma M) = true.
Proof.
  unfold is_fresh_in_subst in *. rewrite forallb_forall in *. intros x IN.
  apply FRESH. rewrite <- is_free_in_iff in *.
  eapply Instantiates_free; [exact CLOSED | apply Instantiates_total | exact IN].
Qed.

Lemma _instantiation_worker_renaming (sigma : assignment) (M : term)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  : forall s : subst extended_language, (forall x : name, exists x' : name, s x = Var_trm x') -> _instantiation_view_renaming s (_instantiation_worker sigma M) (_instantiation_worker sigma (subst_trm s M)).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros s VARS.
  - simpl. pose proof (VARS x) as (x' & VAR). rewrite VAR. simpl. econs 1. simpl. now rewrite VAR.
  - simpl. apply _instantiation_apply_renaming; [exact CLOSED | now apply IH | ].
    apply _instantiation_flush_renaming; [exact CLOSED | now apply IH'].
  - simpl. econs 1. change (alpha_equiv (Lam_trm (chi s (Lam_trm x A M)) A (instantiate sigma (subst_trm (cons_subst x (Var_trm (chi s (Lam_trm x A M))) s) M))) (subst_trm s (Lam_trm x A (instantiate sigma M)))).
    set (z := chi s (Lam_trm x A M)).
    transitivity (Lam_trm z A (subst_trm (cons_subst x (Var_trm z) s) (instantiate sigma M))).
    + apply alpha_equiv_Lam_same. unfold instantiate. apply _instantiation_flush_renaming; [exact CLOSED | ].
      apply IH. intros x'. unfold cons_subst. destruct (B.decide (x' = x)); [now exists z | apply VARS].
    + symmetry. apply alpha_equiv_subst_lam_fresh.
      change (is_fresh_in_subst z s (instantiate sigma (Lam_trm x A M)) = true).
      apply _instantiate_fresh; [exact CLOSED | apply chi_is_fresh_in_subst].
  - simpl. econs 1. reflexivity.
  - simpl. destruct (meta_context X) as [ | [x A] Psi] eqn: CONTEXT; simpl.
    + econs 1. rewrite subst_closed; [apply alpha_equiv_nil_subst | ].
      intros x. pose proof (CLOSED X x) as FREE. rewrite CONTEXT in FREE. exact FREE.
    + econs 2. econs.
Qed.

Corollary instantiate_renaming (sigma : assignment) (M : term) (s : subst extended_language)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (VARS : forall x : name, exists x' : name, s x = Var_trm x')
  : alpha_equiv (instantiate sigma (subst_trm s M)) (subst_trm s (instantiate sigma M)).
Proof.
  unfold instantiate. apply _instantiation_flush_renaming; [exact CLOSED | now apply _instantiation_worker_renaming].
Qed.

Lemma instantiate_alpha (sigma : assignment) (M : term) (M' : term)
  (CLOSED : forall X : meta, forall x : name, is_free_in x (@lams extended_language (meta_context X) (sigma X)) = false)
  (ALPHA : alpha_equiv M M')
  : alpha_equiv (instantiate sigma M) (instantiate sigma M').
Proof.
  assert (VARS : forall x : name, exists x' : name, @nil_subst extended_language x = Var_trm x').
  { intros x. now exists x. }
  transitivity (instantiate sigma (subst_trm nil_subst M)).
  - transitivity (subst_trm nil_subst (instantiate sigma M)).
    + apply alpha_equiv_nil_subst.
    + symmetry. now apply instantiate_renaming.
  - unfold alpha_equiv in ALPHA. rewrite ALPHA.
    transitivity (subst_trm nil_subst (instantiate sigma M')).
    + now apply instantiate_renaming.
    + symmetry. apply alpha_equiv_nil_subst.
Qed.

End DIRECT_ALPHA.

End HOPU.
