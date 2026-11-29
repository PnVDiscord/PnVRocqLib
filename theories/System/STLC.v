(** The normalisation by evaluation in the section WEAK_NORMALISATION follows
    the construction with Kripke logical relations in
    stlc/src/Full/Semantics.agda of Logos (https://github.com/damhiya/Logos)
    by Soonwon Moon. *)

Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.Data.Vector.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.System.Lambda1.

Module ChurchStyleStlc1.

Export ChurchStyleStlc.

Notation "Gamma '∋' x '⦂' A" := (Lookup x A Gamma) : type_scope.
Notation "Gamma '⊢' M '=' N '⦂' A" := (equality Gamma M N A) : type_scope.

Section AUX1.

Context {L : language}.

Definition is_lambda (e : trm L) : Prop :=
  match e with
  | Lam_trm _ _ _ => True
  | _ => False
  end.

Fixpoint typ_ord (ty : typ L) : nat :=
  match ty with
  | bty _ b => 0
  | (ty1 -> ty2)%typ => Nat.max (typ_ord ty1 + 1) (typ_ord ty2)
  end.

Inductive typNe (Gamma : ctx L) : trm L -> typ L -> Prop :=
  | typNe_Var x ty
    (LOOKUP : Lookup x ty Gamma)
    : typNe Gamma (Var_trm x) ty
  | typNe_App u v ty ty'
    (u_typNe : typNe Gamma u (ty -> ty')%typ)
    (v_typNf : typNf Gamma v ty)
    : typNe Gamma (App_trm u v) ty'
  | typNe_Con c ty
    (ty_eq : ty = signature c)
    : typNe Gamma (Con_trm c) ty
  where "Gamma '⊢' M '⇉' A" := (typNe Gamma M A)
with typNf (Gamma : ctx L) : trm L -> typ L -> Prop :=
  | typNf_of_typNe u ty
    (u_typNe : typNe Gamma u ty)
    (ty_basic : typ_ord ty = 0)
    : typNf Gamma u ty
  | typNf_Lam x v ty ty'
    (v_typNf : typNf ((x, ty) :: Gamma) v ty')
    : typNf Gamma (Lam_trm x ty v) (ty -> ty')%typ
  where "Gamma '⊢' M '⇇' A" := (typNf Gamma M A).

Lemma typNe_Typing Gamma u ty
  (u_typNe : typNe Gamma u ty)
  : inhabited (Typing Gamma u ty)
with typNf_Typing Gamma v ty
  (v_typNf : typNf Gamma v ty)
  : inhabited (Typing Gamma v ty).
Proof.
  - destruct u_typNe.
    + split. econs 1. exact LOOKUP.
    + pose proof (typNe_Typing _ _ _ u_typNe) as [H_M].
      pose proof (typNf_Typing _ _ _ v_typNf) as [H_N].
      split. econs 2; [exact H_M | exact H_N].
    + subst ty. split. econs 4.
  - destruct v_typNf.
    + pose proof (typNe_Typing _ _ _ u_typNe) as [H_M].
      split. exact H_M.
    + pose proof (typNf_Typing _ _ _ v_typNf) as [H_N].
      split. econs 3. exact H_N.
Defined.

Lemma typNe_betaNf Gamma u ty
  (u_typNe : typNe Gamma u ty)
  : (~ is_lambda u) /\ (forall e, ~ fullBetaOnce u e)
with typNf_betaNf Gamma v ty
  (v_typNf : typNf Gamma v ty)
  : (forall e, ~ fullBetaOnce v e).
Proof.
  - destruct u_typNe; simpl.
    + split; [tauto | eapply Var_stuck].
    + pose proof (typNe_betaNf Gamma u (ty -> ty')%typ u_typNe) as [claim1 claim2].
      pose proof (typNf_betaNf Gamma v ty v_typNf) as claim3.
      split; [tauto | eapply App_stuck].
      * ii. subst u. contradiction claim1. red. tauto.
      * exact claim2.
      * exact claim3.
    + split; [tauto | eapply Con_stuck].
  - destruct v_typNf; simpl.
    + intros e BETA.
      pose proof (typNe_betaNf Gamma u ty u_typNe) as [claim1 claim2].
      contradiction (claim2 e BETA).
    + pose proof (typNf_betaNf ((x, ty) :: Gamma) v ty' v_typNf) as claim1.
      eapply Lam_stuck. exact claim1.
Qed.

Lemma le_ctx_cons Gamma Delta x ty
  (LE : le_ctx Gamma Delta)
  : le_ctx ((x, ty) :: Gamma) ((x, ty) :: Delta).
Proof.
  red in LE |- *. intros x1 ty1 LOOKUP1. pattern LOOKUP1. revert LOOKUP1. eapply Lookup_cons.
  - intros. econs 1; try eassumption.
  - intros. econs 2; try eassumption. eapply LE; try eassumption.
Defined.

Lemma le_ctx_preserves_typNe (Gamma : ctx L) (u : trm L) (ty : typ L)
  (u_typNe : typNe Gamma u ty)
  : forall Delta, le_ctx Gamma Delta -> typNe Delta u ty
with le_ctx_preserves_typNf (Gamma : ctx L) (v : trm L) (ty : typ L)
  (v_typNf : typNf Gamma v ty)
  : forall Delta, le_ctx Gamma Delta -> typNf Delta v ty.
Proof.
  - destruct u_typNe; intros Delta LE.
    + econs 1. eapply LE; eassumption.
    + econs 2.
      * eapply le_ctx_preserves_typNe; eassumption.
      * eapply le_ctx_preserves_typNf; eassumption.
    + econs 3; eassumption.
  - destruct v_typNf; intros Delta LE.
    + econs 1; try eassumption. eapply le_ctx_preserves_typNe; eassumption.
    + econs 2. eapply le_ctx_preserves_typNf; try eassumption. eapply le_ctx_cons; eassumption.
Defined.

Inductive TypingProp (Gamma : ctx L) : trm L -> typ L -> Prop :=
  | TypingProp_Var x ty
    (LOOKUP : Gamma ∋ x ⦂ ty)
    : Gamma ⊢ Var_trm x ⦂ ty
  | TypingProp_App M N ty1 ty2
    (TYPING1 : Gamma ⊢ M ⦂ (ty1 -> ty2)%typ)
    (TYPING2 : Gamma ⊢ N ⦂ ty1)
    : Gamma ⊢ App_trm M N ⦂ ty2
  | TypingProp_Lam y M ty1 ty2
    (TYPING : (y, ty1) :: Gamma ⊢ M ⦂ ty2)
    : Gamma ⊢ Lam_trm y ty1 M ⦂ (ty1 -> ty2)%typ
  | TypingProp_Con c
    : Gamma ⊢ Con_trm c ⦂ signature c
  where "Gamma '⊢' M '⦂' A" := (TypingProp Gamma M A).

#[local] Hint Constructors TypingProp : core.

Lemma TypingProp_iff Gamma e ty
  : Gamma ⊢ e ⦂ ty <-> inhabited (Typing Gamma e ty).
Proof.
  split; intros TYPING.
  - induction TYPING; simpl.
    + econs. econs 1; eassumption.
    + destruct IHTYPING1, IHTYPING2. econs. econs 2; eassumption.
    + destruct IHTYPING. econs. econs 3; eassumption.
    + econs. econs 4.
  - destruct TYPING as [TYPING]. induction TYPING; simpl; eauto.
Qed.

End AUX1.

Section STLC_META.

Let powerset (A : Type@{Set_u}) : Type@{Set_V} :=
  A -> Type@{Set_u}.

Context {L : language}.

Lemma le_ctx_cons_intro_var1 (Gamma : ctx L) (e : trm L) (ty' : typ L)
  (y := Name.fresh_nm_variant1 (map fst Gamma ++ FVs e))
  : le_ctx Gamma ((y, ty') :: Gamma).
Proof.
  intros x ty LOOKUP. econs 2.
  - assert (H_IN : L.In x (map fst Gamma)).
    { apply Lookup_to_LookupProp in LOOKUP.
      subst y. induction Gamma as [ | [x1 ty1] Gamma IH]; simpl in *.
      - exact LOOKUP.
      - destruct (B.decide (x = x1)) as [EQ | NE].
        + left. symmetry. exact EQ.
        + right. eapply IH. exact LOOKUP. 
    }
    pose proof (Name.fresh_nm_variant1_notin (map fst Gamma ++ FVs e)) as claim1.
    rewrite L.in_app_iff in claim1. fold y in claim1.
    rewrite Name.ne_iff. intros EQ. subst y. contradiction claim1.
    left. congruence.
  - exact LOOKUP.
Qed.

#[local] Infix "≡" := alpha_equiv : type_scope.

Inductive whBeta : trm L -> trm L -> Prop :=
  | whBeta_Beta y ty M N
    : App_trm (Lam_trm y ty M) N ~>β subst_trm (one_subst y N) M
  | whBeta_AppL M M' N
    (WHBETA : M ~>β M')
    : App_trm M N ~>β App_trm M' N
  | whBeta_alpha M N N'
    (WHBETA : M ~>β N)
    (ALPHA : N ≡ N')
    : M ~>β N'
  where "M ~>β N" := (whBeta M N).

Inductive whBetaStar (M : trm L) (N : trm L) : Type@{Set_u} :=
  | whBetaStar_alpha
    (ALPHA : M ≡ N)
    : M ~>β* N
  | whBetaStar_beta
    (WHBETA : M ~>β N)
    : M ~>β* N
  | whBetaStar_trans M'
    (WHBETAs1 : M ~>β* M')
    (WHBETAs2 : M' ~>β* N)
    : M ~>β* N
  where "M ~>β* N" := (whBetaStar M N).

Inductive whEta (N : trm L) : trm L -> Prop :=
  | whEta_intro y ty
    (FRESH : ~ L.In y (FVs N))
    : Lam_trm y ty (App_trm N (Var_trm y)) ~>η N
  where "M ~>η N" := (whEta N M).

Lemma whEta_intro_var1 (Gamma : ctx L) (e : trm L) (ty : typ L)
  (y := Name.fresh_nm_variant1 (map fst Gamma ++ FVs e))
  : Lam_trm y ty (App_trm e (Var_trm y)) ~>η e.
Proof.
  econs 1. pose proof (Name.fresh_nm_variant1_notin (map fst Gamma ++ FVs e)) as claim1.
  rewrite L.in_app_iff in claim1. fold y in claim1. intros H_contra.
  contradiction claim1. right. exact H_contra.
Defined.

Section WEAK_NORMALISATION.

Inductive wnNe (Gamma : ctx L) : typ L -> powerset (trm L) :=
  | wnNe_Var x ty
    (LOOKUP : Gamma ∋ x ⦂ ty)
    : Gamma ⊢ Var_trm x ⇉ ty
  | wnNe_App u v ty ty'
    (u_wnNe : Gamma ⊢ u ⇉ (ty -> ty')%typ)
    (v_wnNf : Gamma ⊢ v ⇇ ty)
    : Gamma ⊢ App_trm u v ⇉ ty'
  | wnNe_Con c ty
    (ty_EQ : ty = signature c)
    : Gamma ⊢ Con_trm c ⇉ ty
  where "Gamma '⊢' M '⇉' A" := (wnNe Gamma A M)
with wnNf (Gamma : ctx L) : typ L -> powerset (trm L) :=
  | wnNf_of_wnNe u ty
    (u_wnNe : Gamma ⊢ u ⇉ ty)
    (ty_basic : typ_ord ty = 0)
    : Gamma ⊢ u ⇇ ty
  | wnNf_Lam x v ty ty'
    (v_wnNf : (x, ty) :: Gamma ⊢ v ⇇ ty')
    : Gamma ⊢ Lam_trm x ty v ⇇ (ty -> ty')%typ
  | wnNf_whBetaReduce_wnNf v v' ty
    (WHBETA : v ~>β v')
    (v_wnNf : Gamma ⊢ v' ⇇ ty)
    : Gamma ⊢ v ⇇ ty
  | wnNf_whEtaExpand_wnNf v v' ty
    (WHETA : v' ~>η v)
    (ty_arrow : typ_ord ty > 0)
    (v_wnNf : Gamma ⊢ v' ⇇ ty)
    : Gamma ⊢ v ⇇ ty
  | wnNf_alphaConvert_wnNf v v' ty
    (ALPHA : v ≡ v')
    (v_wnNf : Gamma ⊢ v' ⇇ ty)
    : Gamma ⊢ v ⇇ ty
  where "Gamma '⊢' M '⇇' A" := (wnNf Gamma A M).

Fixpoint le_ctx_wnNe (Gamma : ctx L) (ty : typ L) (u : trm L) (u_wnNe : Gamma ⊢ u ⇉ ty) {struct u_wnNe} : forall Gamma', le_ctx Gamma Gamma' -> Gamma' ⊢ u ⇉ ty
with le_ctx_wnNf (Gamma : ctx L) (ty : typ L) (v : trm L) (v_wnNf : Gamma ⊢ v ⇇ ty) {struct v_wnNf} : forall Gamma', le_ctx Gamma Gamma' -> Gamma' ⊢ v ⇇ ty.
Proof.
  - destruct u_wnNe; simpl; intros Gamma' LE.
    + econs 1. eapply LE; eassumption.
    + econs 2.
      * eapply le_ctx_wnNe; eassumption.
      * eapply le_ctx_wnNf; eassumption.
    + econs 3; eassumption.
  - destruct v_wnNf; simpl; intros Gamma' LE.
    + econs 1; [eapply le_ctx_wnNe; eassumption | exact ty_basic].
    + econs 2. eapply le_ctx_wnNf.
      * eassumption.
      * red in LE |- *. intros x1 ty1 LOOKUP1. pattern LOOKUP1. revert LOOKUP1. eapply Lookup_cons.
        { intros. econs 1; eassumption. }
        { intros. econs 2.
          - eassumption.
          - eapply LE; eassumption.
        }
    + econs 3.
      * eassumption.
      * eapply le_ctx_wnNf; eassumption.
    + econs 4.
      * eassumption.
      * eassumption.
      * eapply le_ctx_wnNf; eassumption.
    + econs 5.
      * eassumption.
      * eapply le_ctx_wnNf; eassumption.
Defined.

Lemma wnNf_whBetaStar_wnNf Gamma M N ty
  (v_wnNf : Gamma ⊢ N ⇇ ty)
  (WHBETA' : M ~>β* N)
  : Gamma ⊢ M ⇇ ty.
Proof.
  revert Gamma v_wnNf; induction WHBETA'; i; simpl in *.
  - econs 5; eauto.
  - econs 3; eauto.
  - eauto.
Defined.

Lemma App_Var_wnNf_inv Gamma ty ty' v
  (y := Name.fresh_nm_variant1 (map fst Gamma ++ FVs v))
  (v_wnNf : (y, ty) :: Gamma ⊢ App_trm v (Var_trm y) ⇇ ty')
  : Gamma ⊢ v ⇇ (ty -> ty')%typ.
Proof.
  econs 4.
  - eapply whEta_intro_var1 with (Gamma := Gamma) (ty := ty).
  - simpl. eapply le_transitivity; [eapply le_intro_plus_r | eapply n1_le_max_n1_n2].
  - econs 2. fold y. exact v_wnNf.
Defined.

Fixpoint eval_typ (Gamma : ctx L) (ty : typ L) {struct ty} : powerset (trm L) :=
  match ty with
  | bty _ b => fun M => B.sigT (trm L) (fun N => (Gamma ⊢ N ⇉ bty _ b) * (M ~>β* N))%type
  | (ty1 -> ty2)%typ => fun M => forall Gamma', le_ctx Gamma Gamma' -> forall N, eval_typ Gamma' ty1 N -> eval_typ Gamma' ty2 (App_trm M N)
  end.

Lemma eval_typ_alpha (e : trm L) (e' : trm L)
  (ALPHA : alpha_equiv e e')
  : forall Gamma, forall ty, eval_typ Gamma ty e -> eval_typ Gamma ty e'.
Proof.
  intros Gamma ty; revert e e' ALPHA Gamma. induction ty as [b | ty1 IH1 ty2 IH2]; simpl; intros ? ? ? ? H_e.
  - exists H_e.(B.projT1). split.
    + exact (fst H_e.(B.projT2)).
    + econs 3.
      * econs 1. red in ALPHA |- *. symmetry. exact ALPHA.
      * exact (snd H_e.(B.projT2)).
  - intros Gamma' LE N H_N. eapply IH2 with (e := App_trm e N).
    + red in ALPHA |- *. simpl. congruence.
    + eapply H_e; eauto.
Defined.

Fixpoint eval_typ_le_ctx Gamma ty {struct ty} : forall M, eval_typ Gamma ty M -> forall Gamma', le_ctx Gamma Gamma' -> eval_typ Gamma' ty M.
Proof.
  destruct ty as [b | ty1 ty2]; simpl; intros M H_M Gamma' LE.
  - exists H_M.(B.projT1). split.
    + eapply le_ctx_wnNe. exact (fst H_M.(B.projT2)). exact LE.
    + exact (snd H_M.(B.projT2)).
  - intros Delta LE' N H_N. eapply eval_typ_le_ctx.
    + eapply H_M with (Gamma' := Delta).
      * intros x ty LOOKUP. eapply LE'. eapply LE. exact LOOKUP.
      * exact H_N.
    + intros x ty LOOKUP. exact LOOKUP.
Defined.

Fixpoint reflect (Gamma : ctx L) (ty : typ L) {struct ty} : forall e, wnNe Gamma ty e -> eval_typ Gamma ty e
with reify (Gamma : ctx L) (ty : typ L) {struct ty} : forall e, eval_typ Gamma ty e -> wnNf Gamma ty e.
Proof.
  - destruct ty as [b | ty1 ty2]; simpl; intros M H_M.
    + exists M. split.
      * eassumption.
      * econs 1. red; reflexivity.
    + intros Gamma' LE N H_N. eapply reflect. econs 2.
      * eapply le_ctx_wnNe; [exact H_M | exact LE].
      * eapply reify. exact H_N.
  - destruct ty as [b | ty1 ty2]; simpl; intros M H_M.
    + eapply wnNf_whBetaStar_wnNf with (N := H_M.(B.projT1)).
      * econs 1; [exact (fst (B.projT2 H_M)) | reflexivity].
      * exact (snd (B.projT2 H_M)).
    + eapply App_Var_wnNf_inv. eapply reify. eapply H_M.
      * eapply le_ctx_cons_intro_var1.
      * eapply reflect. econs 1. econs 1; reflexivity.
Defined.

Fixpoint head_expand (Gamma : ctx L) M M' (ty : typ L) (WHBETA : M ~>β M') {struct ty} : eval_typ Gamma ty M' -> eval_typ Gamma ty M.
Proof.
  destruct ty as [b | ty1 ty2]; simpl; intros H_M.
  - exists H_M.(B.projT1). split.
    + exact (fst H_M.(B.projT2)).
    + econs 3.
      * econs 2. eassumption.
      * exact (snd H_M.(B.projT2)).
  - intros N Gamma' LE H_N. eapply head_expand.
    + econs 2. eassumption.
    + eapply H_M; eassumption.
Defined.

Definition eval_ctx (Gamma : ctx L) (Delta : ctx L) : powerset (subst L) :=
  fun gamma => forall x, forall ty, Lookup x ty Delta -> eval_typ Gamma ty (gamma x).

Lemma eval_ctx_nil_subst {Gamma : ctx L}
  : eval_ctx Gamma Gamma nil_subst.
Proof.
  intros x ty LOOKUP. eapply reflect. econs 1. exact LOOKUP.
Defined.

Definition eval_ctx_cons_subst {Gamma : ctx L} {Gamma' : ctx L} y ty N gamma
  (H_N : eval_typ Gamma' ty N)
  (H_gamma : eval_ctx Gamma' Gamma gamma)
  : eval_ctx Gamma' ((y, ty) :: Gamma) (cons_subst y N gamma).
Proof.
  intros x1 ty1. unfold cons_subst. eapply Lookup_cons.
  - intros x_EQ ty_EQ. destruct (B.decide (x1 = y)) as [EQ | NE].
    + rewrite -> ty_EQ. eapply H_N.
    + contradiction.
  - intros x_NE. destruct (B.decide (x1 = y)) as [EQ | NE].
    + rewrite Name.ne_iff in x_NE. contradiction.
    + intros LOOKUP. eapply H_gamma. exact LOOKUP.
Defined.

Lemma eval_ctx_le_ctx {Delta} {Gamma} {Gamma'} {gamma}
  (H_gamma : eval_ctx Delta Gamma gamma)
  (LE : le_ctx Delta Gamma')
  : eval_ctx Gamma' Gamma gamma.
Proof.
  intros x ty LOOKUP. eapply eval_typ_le_ctx.
  - eapply H_gamma. exact LOOKUP.
  - exact LE.
Defined.

Definition semanticTyping (Gamma : ctx L) (e : trm L) (ty : typ L) : Type@{Set_u} :=
  forall Delta, forall gamma, eval_ctx Delta Gamma gamma -> eval_typ Delta ty (subst_trm gamma e).

#[local] Notation "Gamma ⊢ M ⦂ A" := (Typing Gamma M A) : type_scope.
#[local] Notation "Gamma ⊧ M ⦂ A" := (semanticTyping Gamma M A) : type_scope.

Theorem semanticTyping_sound Gamma e ty
  (TYPING : Gamma ⊢ e ⦂ ty)
  : Gamma ⊧ e ⦂ ty.
Proof.
  red; induction TYPING; simpl in *; intros Delta gamma rho.
  - eapply rho. exact LOOKUP.
  - eapply IHTYPING1.
    { eassumption. }
    { intros x ty LOOKUP. exact LOOKUP. }
    eapply IHTYPING2.
    { eassumption. }
  - intros Gamma' LE N a. eapply head_expand.
    { econs 1. }
    set (x := chi gamma (Lam_trm y ty1 e1)).
    eapply eval_typ_alpha.
    { red. symmetry. eapply subst_cons_lemma_aux1 with (ty := ty1); reflexivity. }
    eapply IHTYPING. eapply eval_ctx_cons_subst; [exact a | eapply eval_ctx_le_ctx]; eassumption.
  - eapply reflect. econs 3. reflexivity.
Defined.

Inductive wnStep (Gamma : ctx L) : trm L -> trm L -> typ L -> Prop :=
  | wnStep_Var x ty
    (LOOKUP : Gamma ∋ x ⦂ ty)
    : Gamma ⊢ Var_trm x ~~> Var_trm x ⦂ ty
  | wnStep_App M M' N N' ty ty'
    (H_M : Gamma ⊢ M ~~> M' ⦂ (ty -> ty')%typ)
    (H_N : Gamma ⊢ N ~~> N' ⦂ ty)
    : Gamma ⊢ App_trm M N ~~> App_trm M' N' ⦂ ty'
  | wnStep_Lam x M M' ty ty'
    (H_M : (x, ty) :: Gamma ⊢ M ~~> M' ⦂ ty')
    : Gamma ⊢ Lam_trm x ty M ~~> Lam_trm x ty M' ⦂ (ty -> ty')%typ
  | wnStep_Con c
    : Gamma ⊢ Con_trm c ~~> Con_trm c ⦂ signature c
  | wnStep_whBetaReduce v v' e ty
    (H_M : Gamma ⊢ v' ~~> e ⦂ ty)
    (WHBETA : v ~>β v')
    : Gamma ⊢ v ~~> e ⦂ ty
  | wnStep_whEtaExpand v v' e ty
    (H_M : Gamma ⊢ v' ~~> e ⦂ ty)
    (WHETA : v' ~>η v)
    (ty_arrow : typ_ord ty > 0)
    : Gamma ⊢ v ~~> e ⦂ ty
  | wnStep_alpha v v' e ty
    (H_M : Gamma ⊢ v' ~~> e ⦂ ty)
    (ALPHA : v ≡ v')
    : Gamma ⊢ v ~~> e ⦂ ty
  where "Gamma ⊢ M ~~> N ⦂ A" := (wnStep Gamma M N A).

Theorem wnNe_wnStep_typNe Gamma u ty
  (u_wnNe : Gamma ⊢ u ⇉ ty)
  : B.sig (trm L) (fun e => wnStep Gamma u e ty /\ typNe Gamma e ty)
with wnNf_wnStep_typNf Gamma v ty
  (v_wnNf : Gamma ⊢ v ⇇ ty)
  : B.sig (trm L) (fun e => wnStep Gamma v e ty /\ typNf Gamma e ty).
Proof.
  - destruct u_wnNe.
    + exists (Var_trm x). split.
      * eapply wnStep_Var. eapply LOOKUP.
      * econs 1. exact LOOKUP.
    + pose proof (wnNe_wnStep_typNe Gamma u (ty -> ty')%typ u_wnNe) as H_M.
      pose proof (wnNf_wnStep_typNf Gamma v ty v_wnNf) as H_N.
      exists (App_trm H_M.(B.proj1_sig) H_N.(B.proj1_sig)). split.
      * eapply wnStep_App; [exact (proj1 H_M.(B.proj2_sig)) | exact (proj1 H_N.(B.proj2_sig))].
      * econs 2; [exact (proj2 H_M.(B.proj2_sig)) | exact (proj2 H_N.(B.proj2_sig))].
    + exists (Con_trm c). split.
      * subst ty. eapply wnStep_Con.
      * econs 3. exact ty_EQ.
  - destruct v_wnNf.
    + pose proof (wnNe_wnStep_typNe Gamma u ty u_wnNe) as H_e.
      exists H_e.(B.proj1_sig). split.
      * exact (proj1 H_e.(B.proj2_sig)).
      * econs 1; [exact (proj2 H_e.(B.proj2_sig)) | exact ty_basic].
    + pose proof (wnNf_wnStep_typNf ((x, ty) :: Gamma) v ty' v_wnNf) as H_M.
      exists (Lam_trm x ty H_M.(B.proj1_sig)). split.
      * eapply wnStep_Lam. exact (proj1 H_M.(B.proj2_sig)).
      * econs 2. exact (proj2 H_M.(B.proj2_sig)).
    + pose proof (wnNf_wnStep_typNf Gamma v' ty v_wnNf) as H_e.
      exists H_e.(B.proj1_sig). split.
      * eapply wnStep_whBetaReduce; [exact (proj1 H_e.(B.proj2_sig)) | exact WHBETA].
      * exact (proj2 H_e.(B.proj2_sig)).
    + pose proof (wnNf_wnStep_typNf Gamma v' ty v_wnNf) as H_e.
      exists H_e.(B.proj1_sig). split.
      * eapply wnStep_whEtaExpand; [exact (proj1 H_e.(B.proj2_sig)) | exact WHETA | exact ty_arrow].
      * exact (proj2 H_e.(B.proj2_sig)).
    + pose proof (wnNf_wnStep_typNf Gamma v' ty v_wnNf) as H_e.
      exists H_e.(B.proj1_sig). split.
      * eapply wnStep_alpha; [exact (proj1 H_e.(B.proj2_sig)) | exact ALPHA].
      * exact (proj2 H_e.(B.proj2_sig)).
Defined.

Corollary Normalisation_by_Evaluation (Gamma : ctx L) (M : trm L) (ty : typ L)
  (TYPING : Gamma ⊢ M ⦂ ty)
  : B.sig (trm L) (fun e => wnStep Gamma (subst_trm nil_subst M) e ty /\ typNf Gamma e ty).
Proof.
  exact (wnNf_wnStep_typNf Gamma (subst_trm nil_subst M) ty (reify Gamma ty (subst_trm nil_subst M) (semanticTyping_sound Gamma M ty (Typing_rebuild Gamma M ty TYPING) Gamma nil_subst eval_ctx_nil_subst))).
Defined.

Definition NbE {Gamma} {ty} (M : trm L) (TYPING : Typing Gamma M ty) : trm L :=
  (Normalisation_by_Evaluation Gamma M ty TYPING).(B.proj1_sig).

Lemma NbE_wnStep (Gamma : ctx L) (M : trm L) (ty : typ L)
  (TYPING : Gamma ⊢ M ⦂ ty)
  : Gamma ⊢ M ~~> NbE M TYPING ⦂ ty.
Proof.
  eapply wnStep_alpha.
  - exact (proj1 (Normalisation_by_Evaluation Gamma M ty TYPING).(B.proj2_sig)).
  - red. rewrite <- subst_compose_spec. eapply equiv_subst_implies_subst_same. ii. reflexivity.
Qed.

Lemma NbE_typNf (Gamma : ctx L) (M : trm L) (ty : typ L)
  (TYPING : Gamma ⊢ M ⦂ ty)
  : typNf Gamma (NbE M TYPING) ty.
Proof.
  exact (proj2 (Normalisation_by_Evaluation Gamma M ty TYPING).(B.proj2_sig)).
Qed.

Lemma NbE_preservesTyping (Gamma : ctx L) (M : trm L) (ty : typ L)
  (TYPING : Gamma ⊢ M ⦂ ty)
  : Gamma ⊢ NbE M TYPING ⦂ ty.
Proof.
  eapply Typing_retraction. eapply typNf_Typing. eapply NbE_typNf.
Defined.

End WEAK_NORMALISATION.

Section STLC_SN.

#[local] Opaque chi.

#[local] Abbreviation bty := (bty _).
#[local] Infix "≡ₐ" := alpha_equiv : type_scope.
#[local] Infix "~>β₁" := fullBetaOnce : type_scope.
#[local] Infix "~>β*" := fullBetaMany : type_scope.
#[local] Notation "Gamma ⊢ e ⦂ ty" := (Typing Gamma e ty).

Inductive jmSN : trm L -> Prop :=
  | jmSN_ne M
    (NE : jmSNe M)
    : jmSN M
  | jmSN_lam x ty M
    (BODY : jmSN M)
    : jmSN (Lam_trm x ty M)
  | jmSN_exp M N
    (STEP : jmStep M N)
    (N_SN : jmSN N)
    : jmSN M
with jmSNe : trm L -> Prop :=
  | jmSNe_var x
    : jmSNe (Var_trm x)
  | jmSNe_con c
    : jmSNe (Con_trm c)
  | jmSNe_app M N
    (M_NE : jmSNe M)
    (N_SN : jmSN N)
    : jmSNe (App_trm M N)
with jmStep : trm L -> trm L -> Prop :=
  | jmStep_beta x ty M N e
    (N_SN : jmSN N)
    (ALPHA : subst_trm (one_subst x N) M ≡ₐ e)
    : jmStep (App_trm (Lam_trm x ty M) N) e
  | jmStep_appl M M' N
    (STEP : jmStep M M')
    : jmStep (App_trm M N) (App_trm M' N).

Fixpoint jmRed (ty : typ L) {struct ty} : trm L -> Prop :=
  match ty with
  | bty b => jmSN
  | (ty1 -> ty2)%typ => fun M => jmSN M /\ (forall N, jmRed ty1 N -> jmRed ty2 (App_trm M N))
  end.

Fixpoint jmRed_jmSN (ty : typ L) {struct ty} : forall M, jmRed ty M -> jmSN M.
Proof.
  destruct ty as [b | ty1 ty2]; simpl; intros M H.
  - exact H.
  - exact (proj1 H).
Defined.

Fixpoint jmRed_ne (ty : typ L) : forall M, jmSNe M -> jmRed ty M.
Proof.
  destruct ty as [b | ty1 ty2]; simpl; intros M NE.
  - eapply jmSN_ne. exact NE.
  - split.
    + eapply jmSN_ne. exact NE.
    + intros N HN. eapply jmRed_ne. eapply jmSNe_app.
      * exact NE.
      * eapply jmRed_jmSN. exact HN.
Defined.

Fixpoint jmRed_exp (ty : typ L) {struct ty} : forall M, forall N, jmStep M N -> jmRed ty N -> jmRed ty M.
Proof.
  destruct ty as [b | ty1 ty2]; simpl; intros M N STEP HN.
  - eapply jmSN_exp; eassumption.
  - split.
    + eapply jmSN_exp.
      * exact STEP.
      * exact (proj1 HN).
    + intros e1 HP. eapply jmRed_exp.
      * eapply jmStep_appl. exact STEP.
      * exact (proj2 HN e1 HP).
Defined.

Definition jmRedSubst (Gamma : ctx L) (gamma : subst L) : Prop :=
  forall x, forall ty, Lookup x ty Gamma -> jmRed ty (gamma x).

Lemma jmRedSubst_cons Gamma gamma x ty N
  (N_RED : jmRed ty N)
  (GAMMA_RED : jmRedSubst Gamma gamma)
  : jmRedSubst ((x, ty) :: Gamma) (cons_subst x N gamma).
Proof.
  intros y ty'. unfold cons_subst. eapply Lookup_cons.
  - intros y_eq ty_eq. subst y ty'. destruct (B.decide (x = x)) as [_ | NE].
    + exact N_RED.
    + contradiction.
  - intros y_ne LOOKUP. destruct (B.decide (y = x)) as [EQ | NE].
    + subst y. rewrite -> Name.ne_iff in y_ne. contradiction.
    + eapply GAMMA_RED. exact LOOKUP.
Defined.

Lemma jmRedSubst_nil Gamma
  : jmRedSubst Gamma nil_subst.
Proof.
  intros x ty LOOKUP. eapply jmRed_ne. eapply jmSNe_var.
Defined.

Theorem Typing_implies_jmRed Gamma e ty
  (TYPING : Gamma ⊢ e ⦂ ty)
  : forall gamma, jmRedSubst Gamma gamma -> jmRed ty (subst_trm gamma e).
Proof.
  induction TYPING; simpl; intros gamma GAMMA_RED.
  - eapply GAMMA_RED. exact LOOKUP.
  - eapply IHTYPING1.
    + exact GAMMA_RED.
    + eapply IHTYPING2. exact GAMMA_RED.
  - set (z := chi gamma (Lam_trm y ty1 e1)).
    split.
    + eapply jmSN_lam. eapply jmRed_jmSN.
      eapply IHTYPING. eapply jmRedSubst_cons.
      * eapply jmRed_ne. eapply jmSNe_var.
      * exact GAMMA_RED.
    + intros N N_RED. eapply jmRed_exp.
      * eapply jmStep_beta.
        { eapply jmRed_jmSN. exact N_RED. }
        { red. eapply subst_cons_lemma_aux1 with (ty := ty1). reflexivity. }
      * eapply IHTYPING. eapply jmRedSubst_cons.
        { exact N_RED. }
        { exact GAMMA_RED. }
  - eapply jmRed_ne. eapply jmSNe_con.
Defined.

Lemma fullBetaOnce_is_free_in M N z
  (BETA : M ~>β₁ N)
  (FREE : is_free_in z N = true)
  : is_free_in z M = true.
Proof.
  induction BETA; simpl in *.
  - rewrite <- free_in_wrt_iff in FREE.
    destruct FREE as (y & FREE_M & FREE_s).
    unfold one_subst, cons_subst, nil_subst in FREE_s.
    destruct (B.decide (y = x)) as [y_eq_x | y_ne_x].
    + subst y. rewrite orb_true_iff. right. exact FREE_s.
    + simpl in FREE_s. rewrite eqb_spec in FREE_s. subst z.
      rewrite orb_true_iff. left. rewrite andb_true_iff. split.
      * rewrite negb_true_iff. rewrite eqb_spec. exact y_ne_x.
      * exact FREE_M.
  - rewrite orb_true_iff in FREE |- *. destruct FREE as [FREE | FREE].
    + left. eapply IHBETA. exact FREE.
    + right. exact FREE.
  - rewrite orb_true_iff in FREE |- *. destruct FREE as [FREE | FREE].
    + left. exact FREE.
    + right. eapply IHBETA. exact FREE.
  - rewrite andb_true_iff in FREE |- *. destruct FREE as [FREE1 FREE2]. split.
    + exact FREE1.
    + eapply IHBETA. exact FREE2.
  - eapply IHBETA.
    rewrite alpha_equiv_is_free_in with (M := N) (M' := N'); eassumption.
Qed.

Lemma fullBetaOnce_preserves_is_fresh_in_subst s M N z
  (BETA : M ~>β₁ N)
  (FRESH : is_fresh_in_subst z s M = true)
  : is_fresh_in_subst z s N = true.
Proof.
  unfold is_fresh_in_subst in *. rewrite forallb_forall in FRESH |- *.
  intros x x_in. eapply FRESH.
  rewrite <- is_free_in_iff in x_in. rewrite <- is_free_in_iff.
  eapply fullBetaOnce_is_free_in; eassumption.
Qed.

Inductive rawBetaOnce : trm L -> trm L -> Prop :=
  | rawBetaOnce_beta x ty M N
    : App_trm (Lam_trm x ty M) N ~>β₀ subst_trm (one_subst x N) M
  | rawBetaOnce_appl M M' N
    (BETA : M ~>β₀ M')
    : App_trm M N ~>β₀ App_trm M' N
  | rawBetaOnce_appr M N N'
    (BETA : N ~>β₀ N')
    : App_trm M N ~>β₀ App_trm M N'
  | rawBetaOnce_lam x ty M M'
    (BETA : M ~>β₀ M')
    : Lam_trm x ty M ~>β₀ Lam_trm x ty M'
  where "M ~>β₀ N" := (rawBetaOnce M N).

Inductive rawBetaMany (M : trm L) (N : trm L) : Prop :=
  | rawBetaMany_alpha
    (ALPHA : M ≡ₐ N)
    : M ~>β₀* N
  | rawBetaMany_beta
    (STEP : M ~>β₀ N)
    : M ~>β₀* N
  | rawBetaMany_trans M'
    (STEPS1 : M ~>β₀* M')
    (STEPS2 : M' ~>β₀* N)
    : M ~>β₀* N
  where "M ~>β₀* N" := (rawBetaMany M N).

Inductive raw_sn (M : trm L) : Prop :=
  | raw_sn_intro
    (raw_sn_inv : forall N, M ~>β₀ N -> raw_sn N).

Definition raw_sn_inv {M : trm L} (H_sn : raw_sn M) : forall N, M ~>β₀ N -> raw_sn N :=
  match H_sn with
  | @raw_sn_intro _ raw_sn_inv => raw_sn_inv
  end.

Lemma rawBetaOnce_fullBetaOnce M N
  (BETA : M ~>β₀ N)
  : M ~>β₁ N.
Proof.
  induction BETA; eauto using fullBetaOnce.
Qed.

Lemma fullBetaOnce_rawBetaOnce M N
  (BETA : M ~>β₁ N)
  : exists e, M ~>β₀ e /\ e ≡ₐ N.
Proof.
  induction BETA.
  - exists (subst_trm (one_subst x N) M). split; [econs 1 | reflexivity].
  - destruct IHBETA as (e1 & STEP & ALPHA).
    exists (App_trm e1 N). split; [econs 2; exact STEP | ].
    eapply alpha_equiv_App; [exact ALPHA | reflexivity].
  - destruct IHBETA as (e1 & STEP & ALPHA).
    exists (App_trm M e1). split; [econs 3; exact STEP | ].
    eapply alpha_equiv_App; [reflexivity | exact ALPHA].
  - destruct IHBETA as (e1 & STEP & ALPHA).
    exists (Lam_trm x ty e1). split; [econs 4; exact STEP | ].
    eapply alpha_equiv_Lam_same. exact ALPHA.
  - destruct IHBETA as (e1 & STEP & ALPHA').
    exists e1. split; [exact STEP | ].
    transitivity N; eassumption.
Qed.

Lemma rawBetaOnce_preserves_is_fresh_in_subst s M N z
  (BETA : M ~>β₀ N)
  (FRESH : is_fresh_in_subst z s M = true)
  : is_fresh_in_subst z s N = true.
Proof.
  eapply fullBetaOnce_preserves_is_fresh_in_subst.
  - eapply rawBetaOnce_fullBetaOnce. exact BETA.
  - exact FRESH.
Qed.

Lemma rawBetaOnce_subst_compat s M N
  (BETA : M ~>β₀ N)
  : exists e1, subst_trm s M ~>β₀ e1 /\ e1 ≡ₐ subst_trm s N.
Proof.
  revert s. induction BETA; intros s; simpl.
  - set (z := chi s (Lam_trm x ty M)).
    exists (subst_trm (one_subst z (subst_trm s N)) (subst_trm (cons_subst x (Var_trm z) s) M)). split.
    + econs 1.
    + transitivity (subst_trm (cons_subst x (subst_trm s N) s) M).
      * red. unfold z. eapply subst_cons_lemma_aux1 with (ty := ty). reflexivity.
      * eapply alpha_equiv_subst_cons_compose.
  - pose proof (IHBETA s) as (e1 & STEP & ALPHA).
    exists (App_trm e1 (subst_trm s N)). split.
    + econs 2. exact STEP.
    + eapply alpha_equiv_App; [exact ALPHA | reflexivity].
  - pose proof (IHBETA s) as (e1 & STEP & ALPHA).
    exists (App_trm (subst_trm s M) e1). split.
    + econs 3. exact STEP.
    + eapply alpha_equiv_App; [reflexivity | exact ALPHA].
  - set (z := chi s (Lam_trm x ty M)).
    destruct IHBETA with (s := cons_subst x (Var_trm z) s) as (e1 & STEP & ALPHA).
    exists (Lam_trm z ty e1). split.
    + econs 4. exact STEP.
    + transitivity (Lam_trm z ty (subst_trm (cons_subst x (Var_trm z) s) M')).
      * eapply alpha_equiv_Lam_same. exact ALPHA.
      * symmetry. eapply alpha_equiv_subst_lam_fresh.
        unfold z. eapply rawBetaOnce_preserves_is_fresh_in_subst.
        { econs 4. exact BETA. }
        { eapply chi_is_fresh_in_subst. }
Qed.

Lemma alpha_equiv_one_subst_self x M
  : subst_trm (one_subst x (Var_trm x)) M ≡ₐ M.
Proof.
  transitivity (subst_trm nil_subst M).
  - eapply alpha_equiv_subst_ext. intros z FREE.
    unfold one_subst, cons_subst, nil_subst.
    destruct (B.decide (z = x)) as [z_eq_x | z_ne_x]; done!.
  - symmetry. eapply alpha_equiv_nil_subst.
Qed.

Lemma alpha_equiv_Lam_inv_body_left x y ty M N
  (ALPHA : Lam_trm x ty M ≡ₐ Lam_trm y ty N)
  : M ≡ₐ subst_trm (one_subst y (Var_trm x)) N.
Proof.
  transitivity (subst_trm (one_subst x (Var_trm x)) M).
  - symmetry. eapply alpha_equiv_one_subst_self.
  - eapply alpha_equiv_beta_contract.
    + exact ALPHA.
    + reflexivity.
Qed.

Lemma alpha_rawBetaOnce_comm M N e1
  (ALPHA : M ≡ₐ N)
  (BETA : N ~>β₀ e1)
  : exists e2, M ~>β₀ e2 /\ e2 ≡ₐ e1.
Proof.
  revert N e1 ALPHA BETA; induction M as [x | M1 IH1 M2 IH2 | x ty M IH | c]; intros N e1 ALPHA BETA.
  - pose proof (alpha_equiv_Var_inv x N ALPHA) as N_eq.
    subst N. inversion BETA.
  - pose proof (alpha_equiv_App_inv M1 M2 N ALPHA) as (N1 & N2 & N_eq & ALPHA1 & ALPHA2).
    subst N. inversion BETA; subst.
    + assert (ALPHA1' : Lam_trm x ty M ≡ₐ M1) by now symmetry.
      pose proof (alpha_equiv_Lam_inv x ty M M1 ALPHA1') as (x' & M' & z & M1_eq & BODY_ALPHA).
      subst M1. exists (subst_trm (one_subst x' M2) M'). split.
      * econs 1.
      * assert (ALPHA_ARG : N2 ≡ₐ M2) by now symmetry.
        symmetry. exact (alpha_equiv_beta_contract x x' ty M M' N2 M2 ALPHA1' ALPHA_ARG).
    + pose proof (IH1 N1 M' ALPHA1 BETA0) as (e2 & STEP & e2_ALPHA).
      exists (App_trm e2 M2). split.
      * econs 2. exact STEP.
      * eapply alpha_equiv_App; [exact e2_ALPHA | exact ALPHA2].
    + pose proof (IH2 N2 N' ALPHA2 BETA0) as (e2 & STEP & e2_ALPHA).
      exists (App_trm M1 e2). split.
      * econs 3. exact STEP.
      * eapply alpha_equiv_App; [exact ALPHA1 | exact e2_ALPHA].
  - pose proof (alpha_equiv_Lam_inv x ty M N ALPHA) as (y & N' & z & N_eq & BODY_ALPHA).
    subst N. inversion BETA; subst.
    pose proof (rawBetaOnce_subst_compat (one_subst y (Var_trm x)) _ _ BETA0) as (e' & STEP & e'_ALPHA).
    pose proof (alpha_equiv_Lam_inv_body_left x y ty M N' ALPHA) as BODY_ALPHA'.
    pose proof (IH _ _ BODY_ALPHA' STEP) as (e2 & e2_STEP & e2_ALPHA).
    exists (Lam_trm x ty e2). split.
    + econs 4. exact e2_STEP.
    + transitivity (Lam_trm x ty e').
      { eapply alpha_equiv_Lam_same. exact e2_ALPHA. }
      transitivity (Lam_trm x ty (subst_trm (one_subst y (Var_trm x)) M')).
      { eapply alpha_equiv_Lam_same. exact e'_ALPHA. }
      assert (NOT_FREE_SOURCE : is_free_in x (Lam_trm x ty M) = false).
      { simpl. unfold eqb. destruct (B.decide (x = x)) as [_ | NE]; ss!. }
      assert (NOT_FREE_N : is_free_in x (Lam_trm y ty N') = false).
      { rewrite <- alpha_equiv_is_free_in with (M := Lam_trm x ty M) (M' := Lam_trm y ty N'); eassumption. }
      symmetry. eapply alpha_equiv_lam_rename.
      destruct (is_free_in x (Lam_trm y ty M')) eqn: FREE; [ | reflexivity].
      pose proof (fullBetaOnce_is_free_in _ _ x (rawBetaOnce_fullBetaOnce _ _ (rawBetaOnce_lam y ty N' M' BETA0)) FREE) as FREE_N.
      congruence.
  - pose proof (alpha_equiv_Con_inv c N ALPHA) as N_eq. subst N. inversion BETA.
Qed.

Fixpoint raw_sn_alpha (M : trm L) (M_SN : raw_sn M) {struct M_SN} : forall N, M ≡ₐ N -> raw_sn N.
Proof.
  destruct M_SN as [M_SN_inv]. intros N ALPHA. econs. intros e1 BETA.
  pose proof (alpha_rawBetaOnce_comm M N e1 ALPHA BETA) as (e2 & STEP & e2_ALPHA).
  eapply raw_sn_alpha.
  - eapply M_SN_inv. exact STEP.
  - exact e2_ALPHA.
Defined.

Lemma rawBetaMany_preserves_raw_sn M N
  (STEPS : M ~>β₀* N)
  (M_SN : raw_sn M)
  : raw_sn N.
Proof.
  induction STEPS.
  - eapply raw_sn_alpha; eassumption.
  - eapply raw_sn_inv; eassumption.
  - eapply IHSTEPS2. eapply IHSTEPS1. exact M_SN.
Qed.

Lemma rawBetaMany_app_l M M' N
  (STEPS : M ~>β₀* M')
  : App_trm M N ~>β₀* App_trm M' N.
Proof.
  induction STEPS.
  - econs 1. eapply alpha_equiv_App; [exact ALPHA | reflexivity].
  - econs 2. econs 2. exact STEP.
  - econs 3; eassumption.
Qed.

Lemma rawBetaMany_app_r M N N'
  (STEPS : N ~>β₀* N')
  : App_trm M N ~>β₀* App_trm M N'.
Proof.
  induction STEPS.
  - econs 1. eapply alpha_equiv_App; [reflexivity | exact ALPHA].
  - econs 2. econs 3. exact STEP.
  - econs 3; eassumption.
Qed.

Lemma rawBetaMany_lam x ty M M'
  (STEPS : M ~>β₀* M')
  : Lam_trm x ty M ~>β₀* Lam_trm x ty M'.
Proof.
  induction STEPS.
  - econs 1. eapply alpha_equiv_Lam_same. exact ALPHA.
  - econs 2. econs 4. exact STEP.
  - econs 3; eassumption.
Qed.

Lemma rawBetaOnce_preserves_is_fresh_in_subst_update gamma x N N' z M
  (BETA : N ~>β₀ N')
  (FRESH : is_fresh_in_subst z (cons_subst x N gamma) M = true)
  : is_fresh_in_subst z (cons_subst x N' gamma) M = true.
Proof.
  unfold is_fresh_in_subst in *. rewrite forallb_forall in FRESH |- *. intros y y_in.
  pose proof (FRESH y y_in) as H. unfold "∘" in H |- *. unfold cons_subst in H |- *.
  destruct (B.decide (y = x)) as [y_eq_x | y_ne_x]; [rewrite negb_true_iff in H |- * | exact H].
  destruct (is_free_in z N') eqn: FREE; [ | trivial].
  enough (is_free_in z N = true) by congruence.
  exact (fullBetaOnce_is_free_in _ _ z (rawBetaOnce_fullBetaOnce _ _ BETA) FREE).
Qed.

Lemma rawBetaMany_subst_update gamma x N N' M
  (BETA : N ~>β₀ N')
  : subst_trm (cons_subst x N gamma) M ~>β₀* subst_trm (cons_subst x N' gamma) M.
Proof.
  revert gamma x N N' BETA. induction M; intros gamma x0 N N' BETA; simpl.
  - unfold cons_subst. destruct (B.decide (x = x0)) as [x_eq | x_ne].
    + subst x. econs 2. exact BETA.
    + econs 1. reflexivity.
  - eapply rawBetaMany_trans with (M' := App_trm (subst_trm (cons_subst x0 N' gamma) M1) (subst_trm (cons_subst x0 N gamma) M2)).
    + eapply rawBetaMany_app_l. eapply IHM1. exact BETA.
    + eapply rawBetaMany_app_r. eapply IHM2. exact BETA.
  - set (s := cons_subst x0 N gamma).
    set (s' := cons_subst x0 N' gamma).
    set (z := chi s (Lam_trm y ty M)).
    eapply rawBetaMany_trans with (M' := Lam_trm z ty (subst_trm (cons_subst y (Var_trm z) s') M)).
    + eapply rawBetaMany_lam.
      destruct (B.decide (y = x0)) as [y_eq_x | y_ne_x].
      * subst y. econs 1.
        unfold s, s'. eapply alpha_equiv_subst_ext. intros u FREE.
        unfold cons_subst. destruct (B.decide (u = x0)); reflexivity.
      * eapply rawBetaMany_trans with (M' := subst_trm (cons_subst x0 N (cons_subst y (Var_trm z) gamma)) M).
        { econs 1. unfold s. eapply alpha_equiv_subst_swap. rewrite Name.ne_iff. exact y_ne_x. }
        eapply rawBetaMany_trans with (M' := subst_trm (cons_subst x0 N' (cons_subst y (Var_trm z) gamma)) M).
        { eapply IHM. exact BETA. }
        { econs 1. symmetry. unfold s'. eapply alpha_equiv_subst_swap. rewrite Name.ne_iff. exact y_ne_x. }
    + econs 1. symmetry. eapply alpha_equiv_subst_lam_fresh.
      unfold z, s, s'. eapply rawBetaOnce_preserves_is_fresh_in_subst_update.
      * exact BETA.
      * eapply chi_is_fresh_in_subst.
  - econs 1. reflexivity.
Qed.

Inductive untyped_neutral : trm L -> Prop :=
  | untyped_neutral_var x
    : untyped_neutral (Var_trm x)
  | untyped_neutral_con c
    : untyped_neutral (Con_trm c)
  | untyped_neutral_app M N
    (NE : untyped_neutral M)
    : untyped_neutral (App_trm M N).

Lemma untyped_neutral_not_lam M x ty N
  (NE : untyped_neutral M)
  (EQ : M = Lam_trm x ty N)
  : False.
Proof.
  revert EQ; induction NE; intros EQ; inv EQ.
Qed.

Lemma untyped_neutral_rawBetaOnce M N
  (NE : untyped_neutral M)
  (BETA : M ~>β₀ N)
  : untyped_neutral N.
Proof.
  revert N BETA. induction NE; intros e1 BETA; inversion BETA; subst; eauto using untyped_neutral.
  contradiction (untyped_neutral_not_lam _ _ _ _ NE eq_refl).
Qed.

Lemma raw_sn_var x
  : raw_sn (Var_trm x).
Proof.
  econs. intros N BETA. inversion BETA.
Qed.

Lemma raw_sn_con c
  : raw_sn (Con_trm c).
Proof.
  econs. intros N BETA. inversion BETA.
Qed.

Fixpoint raw_sn_lam (M : trm L) (M_SN : raw_sn M) {struct M_SN} : forall x, forall ty, raw_sn (Lam_trm x ty M).
Proof.
  destruct M_SN as [M_SN_inv]. econs. intros N BETA.
  inversion BETA; subst. eapply raw_sn_lam. eapply M_SN_inv. exact BETA0.
Defined.

Lemma raw_sn_app_untyped_neutral M N
  (NE : untyped_neutral M)
  (M_SN : raw_sn M)
  (N_SN : raw_sn N)
  : raw_sn (App_trm M N).
Proof.
  revert N NE N_SN. induction M_SN as [M M_SN_inv IHM]; intros N NE N_SN.
  induction N_SN as [N N_SN_inv IHN]. econs. intros e1 BETA.
  inversion BETA; subst.
  - contradiction (untyped_neutral_not_lam _ _ _ _ NE eq_refl).
  - eapply IHM.
    + exact BETA0.
    + eapply untyped_neutral_rawBetaOnce; eassumption.
    + econs. exact N_SN_inv.
  - eapply IHN. exact BETA0.
Qed.

Lemma raw_wkh_exp_alpha x ty M N e2
  (N_SN : raw_sn N)
  (Q_SN : raw_sn e2)
  (ALPHA : e2 ≡ₐ subst_trm (one_subst x N) M)
  : raw_sn (App_trm (Lam_trm x ty M) N).
Proof.
  revert M e2 Q_SN ALPHA; induction N_SN as [N _ IHN]; intros M e2 e2_SN ALPHA.
  revert M ALPHA; induction e2_SN as [e2 e2_SN_inv IHe2]; intros M ALPHA.
  econs. intros e1 BETA. inversion BETA; subst.
  - eapply raw_sn_alpha.
    + econs. exact e2_SN_inv.
    + exact ALPHA.
  - inversion BETA0; subst.
    pose proof (rawBetaOnce_subst_compat (one_subst x N) _ _ BETA1) as (e' & e'_STEP & e'_ALPHA).
    pose proof (alpha_rawBetaOnce_comm e2 (subst_trm (one_subst x N) M) e' ALPHA e'_STEP) as (e'' & e''_STEP & e''_ALPHA).
    eapply IHe2.
    + exact e''_STEP.
    + transitivity e'; [exact e''_ALPHA | exact e'_ALPHA].
  - eapply IHN.
    + exact BETA0.
    + eapply rawBetaMany_preserves_raw_sn.
      * eapply rawBetaMany_subst_update. exact BETA0.
      * eapply raw_sn_alpha.
        { econs. exact e2_SN_inv. }
        { exact ALPHA. }
    + reflexivity.
Qed.

Lemma raw_wkh_exp x ty M N
  (N_SN : raw_sn N)
  (BODY_SN : raw_sn (subst_trm (one_subst x N) M))
  : raw_sn (App_trm (Lam_trm x ty M) N).
Proof.
  eapply raw_wkh_exp_alpha; [exact N_SN | exact BODY_SN | reflexivity].
Qed.

Inductive rawHeadStep : trm L -> trm L -> Prop :=
  | rawHeadStep_beta x ty M N e
    (N_SN : raw_sn N)
    (ALPHA : e ≡ₐ subst_trm (one_subst x N) M)
    : rawHeadStep (App_trm (Lam_trm x ty M) N) e
  | rawHeadStep_appl M M' N
    (STEP : rawHeadStep M M')
    : rawHeadStep (App_trm M N) (App_trm M' N).

Lemma rawHeadStep_not_lam M N x ty e1
  (STEP : rawHeadStep M N)
  (EQ : M = Lam_trm x ty e1)
  : False.
Proof.
  induction STEP; inv EQ.
Qed.

Lemma rawHead_confluence M N e1
  (STEP : rawHeadStep M N)
  (BETA : M ~>β₀ e1)
  : N ≡ₐ e1 \/ (exists e2, rawHeadStep e1 e2 /\ N ~>β₀* e2).
Proof.
  revert e1 BETA; induction STEP; ii; inversion BETA; subst.
  - left. exact ALPHA.
  - inversion BETA0; subst.
    pose proof (rawBetaOnce_subst_compat (one_subst x N) _ _ BETA1) as (e' & e'_STEP & e'_ALPHA).
    right. exists (subst_trm (one_subst x N) M'0). split.
    + econs 1; [exact N_SN | reflexivity].
    + eapply rawBetaMany_trans with (M' := subst_trm (one_subst x N) M).
      * econs 1. exact ALPHA.
      * eapply rawBetaMany_trans with (M' := e').
        { econs 2. exact e'_STEP. }
        { econs 1. exact e'_ALPHA. }
  - right. exists (subst_trm (one_subst x N') M). split.
    + econs 1.
      * eapply raw_sn_inv; eassumption.
      * reflexivity.
    + eapply rawBetaMany_trans with (M' := subst_trm (one_subst x N) M).
      * econs 1. exact ALPHA.
      * eapply rawBetaMany_subst_update. exact BETA0.
  - contradiction (rawHeadStep_not_lam _ _ _ _ _ STEP eq_refl).
  - pose proof (IHSTEP M'0 BETA0) as [ALPHA_STEP | (e2 & e2_STEP & e2_MANY)].
    + left. eapply alpha_equiv_App; [exact ALPHA_STEP | reflexivity].
    + right. exists (App_trm e2 N). split.
      * econs 2. exact e2_STEP.
      * eapply rawBetaMany_app_l. exact e2_MANY.
  - right. exists (App_trm M' N'). split.
    + econs 2. exact STEP.
    + eapply rawBetaMany_app_r. econs 2. exact BETA0.
Qed.

Fixpoint raw_sn_app_inv (M : trm L) (N : trm L) (MN_SN : raw_sn (App_trm M N)) {struct MN_SN} : raw_sn M /\ raw_sn N.
Proof.
  destruct MN_SN as [MN_SN_inv]. split.
  - econs. intros M' BETA. exact (proj1 (raw_sn_app_inv M' N (MN_SN_inv (App_trm M' N) (rawBetaOnce_appl M M' N BETA)))).
  - econs. intros N' BETA. exact (proj2 (raw_sn_app_inv M N' (MN_SN_inv (App_trm M N') (rawBetaOnce_appr M N N' BETA)))).
Defined.

Lemma rawHead_backward_aux M N M'
  (M_SN : raw_sn M)
  (N_SN : raw_sn N)
  (STEP : rawHeadStep M M')
  (M'N_SN : raw_sn (App_trm M' N))
  : raw_sn (App_trm M N).
Proof.
  revert N M' N_SN STEP M'N_SN; induction M_SN as [M M_SN_inv IHM]; ii.
  revert M' STEP M'N_SN; induction N_SN as [N N_SN_inv IHN]; ii.
  econs 1; intros e2 BETA. inversion BETA; subst.
  - contradiction (rawHeadStep_not_lam _ _ _ _ _ STEP eq_refl).
  - pose proof (rawHead_confluence M M' M'0 STEP BETA0) as [ALPHA_STEP | (e1 & e1_STEP & e1_MANY)].
    + eapply raw_sn_alpha.
      * exact M'N_SN.
      * eapply alpha_equiv_App; [exact ALPHA_STEP | reflexivity].
    + eapply IHM.
      * exact BETA0.
      * econs 1. exact N_SN_inv.
      * exact e1_STEP.
      * eapply rawBetaMany_preserves_raw_sn.
        { eapply rawBetaMany_app_l. exact e1_MANY. }
        { exact M'N_SN. }
  - eapply IHN.
    + exact BETA0.
    + exact STEP.
    + eapply raw_sn_inv.
      * exact M'N_SN.
      * econs 3. exact BETA0.
Qed.

Lemma rawHead_backward M M'
  (STEP : rawHeadStep M M')
  (M'_SN : raw_sn M')
  : raw_sn M.
Proof.
  induction STEP.
  - eapply raw_wkh_exp_alpha; eassumption.
  - pose proof (raw_sn_app_inv M' N M'_SN) as (M'_HEAD_SN & N_SN).
    eapply rawHead_backward_aux; eauto.
Qed.

Fixpoint jmSNe_untyped_neutral (M : trm L) (NE : jmSNe M) {struct NE} : untyped_neutral M.
Proof.
  destruct NE.
  - econs 1.
  - econs 2.
  - econs 3. eapply jmSNe_untyped_neutral. exact NE.
Defined.

Fixpoint jmSN_raw_sn (M : trm L) (M_SN : jmSN M) {struct M_SN} : raw_sn M
with jmSNe_raw_sn (M : trm L) (M_NE : jmSNe M) {struct M_NE} : raw_sn M
with jmStep_rawHead (M : trm L) (N : trm L) (STEP : jmStep M N) {struct STEP} : rawHeadStep M N.
Proof.
  - destruct M_SN.
    + eapply jmSNe_raw_sn. exact NE.
    + eapply raw_sn_lam. eapply jmSN_raw_sn. exact M_SN.
    + eapply rawHead_backward.
      * eapply jmStep_rawHead. exact STEP.
      * eapply jmSN_raw_sn. exact M_SN.
  - destruct M_NE.
    + eapply raw_sn_var.
    + eapply raw_sn_con.
    + eapply raw_sn_app_untyped_neutral.
      * eapply jmSNe_untyped_neutral. exact M_NE.
      * eapply jmSNe_raw_sn. exact M_NE.
      * eapply jmSN_raw_sn. exact N_SN.
  - destruct STEP.
    + econs 1.
      * eapply jmSN_raw_sn. exact N_SN.
      * symmetry. exact ALPHA.
    + econs 2. eapply jmStep_rawHead. exact STEP.
Defined.

Fixpoint raw_sn_to_sn_alpha (M : trm L) (M_SN : raw_sn M) {struct M_SN} : forall N, M ≡ₐ N -> sn N.
Proof.
  destruct M_SN as [M_SN_inv]. intros N ALPHA. econs. intros e1 BETA.
  pose proof (fullBetaOnce_rawBetaOnce N e1 BETA) as (e & e_STEP & e_ALPHA).
  pose proof (alpha_rawBetaOnce_comm M N e ALPHA e_STEP) as (e2 & e2_STEP & e2_ALPHA).
  eapply raw_sn_to_sn_alpha.
  - eapply M_SN_inv. exact e2_STEP.
  - transitivity e; eassumption.
Defined.

Definition raw_sn_to_sn (M : trm L) (M_SN : raw_sn M) : sn M :=
  raw_sn_to_sn_alpha M M_SN M eq_refl.

Theorem Typing_implies_StrongNormalisation {Gamma} {e} {ty}
  (TYPING : Gamma ⊢ e ⦂ ty)
  : sn e.
Proof.
  pose proof (Typing_implies_jmRed Gamma e ty TYPING nil_subst (jmRedSubst_nil Gamma)) as e_RED.
  pose proof (jmRed_jmSN ty _ e_RED) as e_JMSN.
  eapply raw_sn_to_sn_alpha.
  - eapply jmSN_raw_sn. exact e_JMSN.
  - symmetry. eapply alpha_equiv_nil_subst.
Qed.

End STLC_SN.

#[local]
Tactic Notation "case_lookup" ident( LOOKUP ) :=
  pattern LOOKUP; revert LOOKUP; eapply Lookup_cons.

Section STLC_NBE_SOUNDNESS.

(** Track the actual NbE witnesses and their typing at intermediate steps. *)

Lemma Typing_rename_body (Gamma : ctx L) (x : name) (x' : name) (A : typ L) (A' : typ L) (M : trm L)
  (TYPING : Typing ((x, A) :: Gamma) M A')
  (FRESH : is_free_in x' (Lam_trm x A M) = false)
  : Typing ((x', A) :: Gamma) (subst_trm (one_subst x (Var_trm x')) M) A'.
Proof.
  eapply TypingSubst_preserves_Typing'; [ | exact TYPING].
  intros x'' A'' FREE LOOKUP. unfold one_subst, cons_subst, nil_subst.
  destruct (B.decide (x'' = x)) as [EQ | NE].
  - subst x''. econs 1.
    assert (LOOKUP' : Lookup x A ((x, A) :: Gamma)) by now econs 1.
    obtain EQ with LOOKUP LOOKUP' by Lookup_unique.
    subst A''. econs 1; reflexivity.
  - econs 1. econs 2.
    + rewrite Name.ne_iff. intros EQ. subst x''.
      pose proof (is_free_in_Lam_intro x' x A M NE FREE) as FREE'.
      congruence.
    + case_lookup LOOKUP.
      * intros EQ. contradiction.
      * intros _ LOOKUP. exact LOOKUP.
Qed.

Lemma Typing_alpha (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (ALPHA : alpha_equiv M M')
  : Typing Gamma M' A.
Proof.
  eapply Typing_retraction. revert M Gamma A TYPING ALPHA.
  induction M' as [x | M' IH M'' IH' | x A' M' IH | c]; intros M Gamma A TYPING ALPHA.
  - symmetry in ALPHA. obtain EQ with ALPHA by alpha_equiv_Var_inv.
    subst M. econs. exact TYPING.
  - assert (ALPHA' : alpha_equiv (App_trm M' M'') M) by now symmetry.
    obtain (M''' & M'''' & EQ & ALPHA1 & ALPHA2) with ALPHA' by alpha_equiv_App_inv.
    subst M. obtain TYPING' with TYPING by Typing_encode.
    simpl in TYPING'. destruct TYPING' as (A' & TYPING1 & TYPING2).
    symmetry in ALPHA1, ALPHA2.
    obtain [TYPING1'] with TYPING1 ALPHA1 by IH.
    obtain [TYPING2'] with TYPING2 ALPHA2 by IH'.
    econs. econs 2; eassumption.
  - assert (ALPHA' : alpha_equiv (Lam_trm x A' M') M) by now symmetry.
    obtain (x' & M'' & x'' & EQ & ALPHA_BODY) with ALPHA' by alpha_equiv_Lam_inv.
    subst M. clear ALPHA_BODY x''.
    obtain TYPING' with TYPING by Typing_encode.
    simpl in TYPING'. destruct TYPING' as (A'' & TYPING_BODY & EQ).
    red in EQ. subst A.
    assert (FRESH : is_free_in x (Lam_trm x' A' M'') = false).
    { rewrite alpha_equiv_is_free_in with (M' := Lam_trm x A' M') by exact ALPHA. apply is_free_in_Lam_self. }
    obtain TYPING_BODY' with TYPING_BODY FRESH by Typing_rename_body.
    assert (ALPHA_BODY : alpha_equiv (subst_trm (one_subst x' (Var_trm x)) M'') M').
    { symmetry. eapply alpha_equiv_Lam_inv_body_left. exact ALPHA'. }
    obtain [TYPING_BODY''] with TYPING_BODY' ALPHA_BODY by IH.
    econs. econs 3. exact TYPING_BODY''.
  - symmetry in ALPHA. obtain EQ with ALPHA by alpha_equiv_Con_inv.
    subst M. econs. exact TYPING.
Qed.

Lemma TypingSubst_one (Gamma : ctx L) (x : name) (A : typ L) (M : trm L)
  (TYPING : Typing Gamma M A)
  : TypingSubst Gamma (one_subst x M) ((x, A) :: Gamma).
Proof.
  intros x' A' LOOKUP. unfold one_subst, cons_subst, nil_subst.
  case_lookup LOOKUP.
  - intros EQ EQ'. subst x' A'.
    destruct (B.decide (x = x)); [exact TYPING | contradiction].
  - intros NE LOOKUP. rewrite Name.ne_iff in NE.
    destruct (B.decide (x' = x)); [contradiction | ].
    econs 1. exact LOOKUP.
Qed.

Lemma Typing_one (Gamma : ctx L) (x : name) (A : typ L) (M : trm L) (A' : typ L) (M' : trm L)
  (BODY : Typing ((x, A) :: Gamma) M A')
  (ARG : Typing Gamma M' A)
  : Typing Gamma (subst_trm (one_subst x M') M) A'.
Proof.
  eapply TypingSubst_preserves_Typing; [ | exact BODY].
  apply TypingSubst_one. exact ARG.
Qed.

Lemma alpha_equiv_equality (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (ALPHA : alpha_equiv M M')
  : Gamma ⊢ M = M' ⦂ A.
Proof.
  revert Gamma M' A TYPING ALPHA. pattern M. revert M. eapply trm_height_lt_ind.
  intros M IH Gamma M' A TYPING ALPHA.
  destruct TYPING as [x A LOOKUP | M M'' A A' TYPING TYPING' | x M A A' TYPING | c].
  - obtain EQ with ALPHA by alpha_equiv_Var_inv.
    subst M'. econs 1. econs 1. exact LOOKUP.
  - obtain (M''' & M'''' & EQ & ALPHA1 & ALPHA2) with ALPHA by alpha_equiv_App_inv.
    subst M'. econs 4.
    + eapply IH; [ | exact TYPING | exact ALPHA1]. simpl. lia.
    + eapply IH; [ | exact TYPING' | exact ALPHA2]. simpl. lia.
  - destruct M' as [x' | M' M'' | x' A'' M' | c]; unfold alpha_equiv in ALPHA; simpl in ALPHA; try discriminate.
    assert (EQ : A'' = A) by now congruence.
    subst A''.
    assert (ALPHA_LAM : alpha_equiv (Lam_trm x A M) (Lam_trm x' A M')) by exact ALPHA.
    assert (FRESH : is_free_in x (Lam_trm x' A M') = false).
    { rewrite <- alpha_equiv_is_free_in with (M := Lam_trm x A M) by exact ALPHA_LAM. apply is_free_in_Lam_self. }
    eapply equality_Lam with (x := x); [apply is_free_in_Lam_self | exact FRESH | ].
    eapply IH.
    + rewrite trm_height_rename. simpl. lia.
    + eapply TypingSubst_preserves_Typing; [ | exact TYPING].
      intros x'' A'' LOOKUP. unfold one_subst, cons_subst, nil_subst.
      destruct (B.decide (x'' = x)) as [EQ' | NE].
      * subst x''. econs 1. exact LOOKUP.
      * econs 1. exact LOOKUP.
    + transitivity M.
      * apply alpha_equiv_one_subst_self.
      * eapply alpha_equiv_Lam_inv_body_left. exact ALPHA_LAM.
  - obtain EQ with ALPHA by alpha_equiv_Con_inv.
    subst M'. econs 1. econs 4.
Qed.

Lemma equality_typing (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (EQ : Gamma ⊢ M = M' ⦂ A)
  : inhabited (Typing Gamma M A) /\ inhabited (Typing Gamma M' A).
Proof.
  induction EQ.
  - split; now econs.
  - split; now econs.
  - split; now econs.
  - destruct IHEQ1 as ([TYPING] & [TYPING']), IHEQ2 as ([TYPING''] & [TYPING''']).
    split.
    + econs. econs 2; eassumption.
    + econs. econs 2; eassumption.
  - destruct IHEQ as ([TYPING] & [TYPING']). split; econs.
    + eapply Typing_alpha with (M := Lam_trm x A (subst_trm (one_subst y (Var_trm x)) M)).
      * econs 3. exact TYPING.
      * symmetry. eapply alpha_equiv_lam_rename. exact NOT_FV1.
    + eapply Typing_alpha with (M := Lam_trm x A (subst_trm (one_subst y' (Var_trm x)) M')).
      * econs 3. exact TYPING'.
      * symmetry. eapply alpha_equiv_lam_rename. exact NOT_FV2.
  - split; econs.
    + econs 2; [ | exact TYPING']. econs 3. exact TYPING.
    + eapply Typing_one; eassumption.
  - split; econs; [ | exact TYPING].
    econs 3. econs 2.
    + eapply Typing_shadowing; [exact TYPING | exact NOT_FV].
    + econs 1. econs 1; reflexivity.
Qed.

Lemma equality_transitive (Gamma : ctx L) (M : trm L) (M' : trm L) (M'' : trm L) (A : typ L)
  (EQ1 : Gamma ⊢ M = M' ⦂ A)
  (EQ2 : Gamma ⊢ M' = M'' ⦂ A)
  : Gamma ⊢ M = M'' ⦂ A.
Proof.
  obtain ([TYPING] & [TYPING']) with EQ1 by equality_typing.
  obtain (_ & [TYPING'']) with EQ2 by equality_typing.
  eapply equality_trans with (M' := M'); eassumption.
Qed.

Lemma equality_symmetric (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (EQ : Gamma ⊢ M = M' ⦂ A)
  : Gamma ⊢ M' = M ⦂ A.
Proof.
  obtain ([TYPING] & [TYPING']) with EQ by equality_typing.
  eapply equality_sym; eassumption.
Qed.

Lemma equality_Lam_same (Gamma : ctx L) (x : name) (M : trm L) (M' : trm L) (A : typ L) (A' : typ L)
  (EQ : (x, A) :: Gamma ⊢ M = M' ⦂ A')
  : Gamma ⊢ Lam_trm x A M = Lam_trm x A M' ⦂ (A -> A')%typ.
Proof.
  obtain ([TYPING] & [TYPING']) with EQ by equality_typing.
  eapply equality_Lam with (x := x); [apply is_free_in_Lam_self | apply is_free_in_Lam_self | ].
  eapply equality_transitive.
  - apply equality_symmetric. eapply alpha_equiv_equality; [exact TYPING | ].
    symmetry. apply alpha_equiv_one_subst_self.
  - eapply equality_transitive; [exact EQ | ].
    eapply alpha_equiv_equality; [exact TYPING' | ].
    symmetry. apply alpha_equiv_one_subst_self.
Qed.

Lemma whBeta_equality (M : trm L) (M' : trm L)
  (STEP : whBeta M M')
  : forall Gamma : ctx L, forall A : typ L, Typing Gamma M A -> Gamma ⊢ M = M' ⦂ A.
Proof.
  induction STEP; intros Gamma A TYPING.
  - obtain TYPING' with TYPING by Typing_encode.
    simpl in TYPING'. destruct TYPING' as (A' & TYPING_LAM & TYPING_ARG).
    obtain TYPING' with TYPING_LAM by Typing_encode.
    simpl in TYPING'. destruct TYPING' as (A'' & TYPING_BODY & EQ).
    red in EQ. injection EQ as <- <-.
    eapply equality_beta; eassumption.
  - obtain TYPING' with TYPING by Typing_encode.
    simpl in TYPING'. destruct TYPING' as (A' & TYPING_APP & TYPING_ARG).
    eapply equality_App.
    + apply IHSTEP. exact TYPING_APP.
    + econs 1. exact TYPING_ARG.
  - obtain EQ with TYPING by IHSTEP.
    obtain (_ & [TYPING']) with EQ by equality_typing.
    eapply equality_transitive; [exact EQ | ].
    apply alpha_equiv_equality; assumption.
Qed.

Lemma whBeta_typing (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (STEP : whBeta M M')
  : Typing Gamma M' A.
Proof.
  apply Typing_retraction.
  obtain EQ with STEP TYPING by whBeta_equality.
  obtain (_ & TYPING') with EQ by equality_typing.
  exact TYPING'.
Qed.

Lemma equality_weakening (Gamma : ctx L) (Gamma' : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (EQ : Gamma ⊢ M = M' ⦂ A)
  (LE : le_ctx Gamma Gamma')
  : Gamma' ⊢ M = M' ⦂ A.
Proof.
  revert Gamma' LE. induction EQ; intros Gamma' LE.
  - econs 1. eapply Typing_weakening; eassumption.
  - eapply equality_sym.
    + eapply Typing_weakening; eassumption.
    + eapply Typing_weakening; eassumption.
    + apply IHEQ. exact LE.
  - eapply equality_trans with (M' := M').
    + eapply Typing_weakening; eassumption.
    + eapply Typing_weakening; eassumption.
    + eapply Typing_weakening; eassumption.
    + apply IHEQ1. exact LE.
    + apply IHEQ2. exact LE.
  - econs 4.
    + apply IHEQ1. exact LE.
    + apply IHEQ2. exact LE.
  - eapply equality_Lam; [exact NOT_FV1 | exact NOT_FV2 | ].
    apply IHEQ. apply le_ctx_cons. exact LE.
  - eapply equality_beta.
    + eapply Typing_weakening; [exact TYPING | ].
      apply le_ctx_cons. exact LE.
    + eapply Typing_weakening; eassumption.
  - eapply equality_eta; [exact NOT_FV | ].
    eapply Typing_weakening; eassumption.
Qed.

Lemma whBetaStar_equality (M : trm L) (M' : trm L)
  (STEP : whBetaStar M M')
  : forall Gamma : ctx L, forall A : typ L, Typing Gamma M A -> Gamma ⊢ M = M' ⦂ A.
Proof.
  induction STEP; intros Gamma A TYPING.
  - apply alpha_equiv_equality; assumption.
  - apply whBeta_equality; assumption.
  - obtain EQ with TYPING by IHSTEP1.
    obtain (_ & [TYPING']) with EQ by equality_typing.
    eapply equality_transitive; [exact EQ | ].
    apply IHSTEP2. exact TYPING'.
Qed.

Definition nfNe (Gamma : ctx L) (A : typ L) (M : trm L) (H : wnNe Gamma A M) : trm L :=
  B.proj1_sig (wnNe_wnStep_typNe Gamma M A H).

Definition nfNf (Gamma : ctx L) (A : typ L) (M : trm L) (H : wnNf Gamma A M) : trm L :=
  B.proj1_sig (wnNf_wnStep_typNf Gamma M A H).

Definition goodNe (Gamma : ctx L) (A : typ L) (M : trm L) (H : wnNe Gamma A M) : Prop :=
  Gamma ⊢ M = nfNe Gamma A M H ⦂ A.

Definition goodNf (Gamma : ctx L) (A : typ L) (M : trm L) (H : wnNf Gamma A M) : Prop :=
  Gamma ⊢ M = nfNf Gamma A M H ⦂ A.

Lemma nfNe_le_ctx (Gamma : ctx L) (A : typ L) (M : trm L)
  (H : wnNe Gamma A M)
  : forall Gamma' : ctx L, forall LE : le_ctx Gamma Gamma', nfNe Gamma' A M (le_ctx_wnNe Gamma A M H Gamma' LE) = nfNe Gamma A M H
with nfNf_le_ctx (Gamma : ctx L) (A : typ L) (M : trm L)
  (H : wnNf Gamma A M)
  : forall Gamma' : ctx L, forall LE : le_ctx Gamma Gamma', nfNf Gamma' A M (le_ctx_wnNf Gamma A M H Gamma' LE) = nfNf Gamma A M H.
Proof.
  - destruct H; intros Gamma' LE; cbn [le_ctx_wnNe nfNe wnNe_wnStep_typNe B.proj1_sig].
    + reflexivity.
    + f_equal; [apply nfNe_le_ctx | apply nfNf_le_ctx].
    + reflexivity.
  - destruct H; intros Gamma' LE; cbn [le_ctx_wnNf nfNf wnNf_wnStep_typNf B.proj1_sig].
    + apply nfNe_le_ctx.
    + f_equal. apply nfNf_le_ctx.
    + apply nfNf_le_ctx.
    + apply nfNf_le_ctx.
    + apply nfNf_le_ctx.
Qed.

Corollary goodNe_le_ctx (Gamma : ctx L) (Gamma' : ctx L) (A : typ L) (M : trm L)
  (H : wnNe Gamma A M)
  (LE : le_ctx Gamma Gamma')
  (GOOD : goodNe Gamma A M H)
  : goodNe Gamma' A M (le_ctx_wnNe Gamma A M H Gamma' LE).
Proof.
  unfold goodNe. rewrite nfNe_le_ctx. eapply equality_weakening; eassumption.
Qed.

Corollary goodNf_le_ctx (Gamma : ctx L) (Gamma' : ctx L) (A : typ L) (M : trm L)
  (H : wnNf Gamma A M)
  (LE : le_ctx Gamma Gamma')
  (GOOD : goodNf Gamma A M H)
  : goodNf Gamma' A M (le_ctx_wnNf Gamma A M H Gamma' LE).
Proof.
  unfold goodNf. rewrite nfNf_le_ctx. eapply equality_weakening; eassumption.
Qed.

Variant eval_good_spec (Gamma : ctx L) (A : typ L) (M : trm L) (P : Prop) : Prop :=
  | eval_good_spec_intro
    (TYPING : inhabited (Typing Gamma M A))
    (GOOD : P)
    : eval_good_spec Gamma A M P.

Fixpoint eval_good (Gamma : ctx L) (A : typ L) (M : trm L) (H : eval_typ Gamma A M) : Prop :=
  match A as A' return eval_typ Gamma A' M -> Prop with
  | bty _ b => fun H => eval_good_spec Gamma (bty _ b) M (goodNe Gamma (bty _ b) (B.projT1 H) (fst (B.projT2 H)))
  | (A -> A')%typ => fun H => eval_good_spec Gamma (A -> A')%typ M (forall Gamma' : ctx L, forall LE : le_ctx Gamma Gamma', forall N : trm L, forall H_N : eval_typ Gamma' A N, eval_good Gamma' A N H_N -> eval_good Gamma' A' (App_trm M N) (H Gamma' LE N H_N))
  end H.

Corollary eval_good_typing (Gamma : ctx L) (A : typ L) (M : trm L)
  (H : eval_typ Gamma A M)
  (GOOD : eval_good Gamma A M H)
  : Typing Gamma M A.
Proof.
  apply Typing_retraction. destruct A; destruct GOOD as [TYPING GOOD]; exact TYPING.
Qed.

Lemma eval_good_alpha (M : trm L) (M' : trm L) (Gamma : ctx L) (A : typ L)
  (H : eval_typ Gamma A M)
  (ALPHA : alpha_equiv M M')
  (GOOD : eval_good Gamma A M H)
  : eval_good Gamma A M' (eval_typ_alpha M M' ALPHA Gamma A H).
Proof.
  revert M M' ALPHA Gamma H GOOD. induction A as [b | A IH A' IH']; intros M M' ALPHA Gamma H GOOD.
  - destruct GOOD as [TYPING GOOD]. destruct TYPING as [TYPING]. econs.
    + econs. eapply Typing_alpha; eassumption.
    + exact GOOD.
  - destruct GOOD as [TYPING GOOD]. destruct TYPING as [TYPING]. econs.
    + econs. eapply Typing_alpha; eassumption.
    + intros Gamma' LE N H_N GOOD_N. simpl.
      apply IH'. apply GOOD. exact GOOD_N.
Qed.

Lemma eval_good_le_ctx (Gamma : ctx L) (Gamma' : ctx L) (A : typ L) (M : trm L)
  (H : eval_typ Gamma A M)
  (LE : le_ctx Gamma Gamma')
  (GOOD : eval_good Gamma A M H)
  : eval_good Gamma' A M (eval_typ_le_ctx Gamma A M H Gamma' LE).
Proof.
  revert Gamma M H GOOD Gamma' LE. induction A as [b | A IH A' IH']; intros Gamma M H GOOD Gamma' LE.
  - destruct GOOD as [TYPING GOOD]. destruct TYPING as [TYPING]. econs.
    + econs. eapply Typing_weakening; eassumption.
    + simpl. apply goodNe_le_ctx. exact GOOD.
  - destruct GOOD as [TYPING GOOD]. destruct TYPING as [TYPING]. econs.
    + econs. eapply Typing_weakening; eassumption.
    + intros Gamma'' LE' N H_N GOOD_N. simpl.
      apply IH'. apply GOOD. exact GOOD_N.
Qed.

Lemma head_expand_good (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (H : eval_typ Gamma A M')
  (STEP : whBeta M M')
  (TYPING : Typing Gamma M A)
  (GOOD : eval_good Gamma A M' H)
  : eval_good Gamma A M (head_expand Gamma M M' A STEP H).
Proof.
  revert Gamma M M' STEP H TYPING GOOD.
  induction A as [b | A IH A' IH']; intros Gamma M M' STEP H TYPING GOOD.
  - destruct GOOD as [TYPING' GOOD]. econs; [now econs | exact GOOD].
  - destruct GOOD as [TYPING' GOOD]. econs; [now econs | ].
    intros Gamma' LE N H_N GOOD_N. apply IH'.
    + econs 2.
      * eapply Typing_weakening; [exact TYPING | exact LE].
      * eapply eval_good_typing. exact GOOD_N.
    + apply GOOD. exact GOOD_N.
Qed.

Lemma nfNf_whBetaStar (Gamma : ctx L) (A : typ L) (M : trm L) (M' : trm L)
  (H : wnNf Gamma A M')
  (STEP : whBetaStar M M')
  : nfNf Gamma A M (wnNf_whBetaStar_wnNf Gamma M M' A H STEP) = nfNf Gamma A M' H.
Proof.
  revert Gamma H. induction STEP; intros Gamma H; simpl; try reflexivity.
  rewrite IHSTEP1. apply IHSTEP2.
Qed.

Lemma reflect_good (Gamma : ctx L) (A : typ L)
  : forall M : trm L, forall H : wnNe Gamma A M, goodNe Gamma A M H -> eval_good Gamma A M (reflect Gamma A M H)
with reify_good (Gamma : ctx L) (A : typ L)
  : forall M : trm L, forall H : eval_typ Gamma A M, eval_good Gamma A M H -> goodNf Gamma A M (reify Gamma A M H).
Proof.
  - destruct A as [b | A A']; intros M H GOOD; simpl.
    + econs.
      * obtain (TYPING & TYPING') with GOOD by equality_typing. exact TYPING.
      * exact GOOD.
    + econs.
      * obtain (TYPING & TYPING') with GOOD by equality_typing. exact TYPING.
      * intros Gamma' LE N H_N GOOD_N. apply reflect_good.
        unfold goodNe, nfNe. simpl. eapply equality_App.
        { apply goodNe_le_ctx. exact GOOD. }
        { apply reify_good. exact GOOD_N. }
  - destruct A as [b | A A']; intros M H GOOD.
    + unfold goodNf. simpl. rewrite nfNf_whBetaStar.
      unfold nfNf. simpl. eapply equality_transitive.
      * eapply whBetaStar_equality.
        { exact (snd (B.projT2 H)). }
        { eapply eval_good_typing. exact GOOD. }
      * destruct GOOD as [TYPING GOOD]. exact GOOD.
    + destruct GOOD as [TYPING GOOD]. destruct TYPING as [TYPING].
      simpl. unfold goodNf, nfNf. simpl.
      set (x := Name.fresh_nm_variant1 (map fst Gamma ++ FVs M)).
      eapply equality_transitive with (M' := Lam_trm x A (App_trm M (Var_trm x))).
      * apply equality_symmetric. apply equality_eta; [ | exact TYPING].
        rewrite <- not_true_iff_false, is_free_in_iff. unfold x. pose proof (Name.fresh_nm_variant1_notin (map fst Gamma ++ FVs M)) as FRESH.
        rewrite List.in_app_iff in FRESH. tauto.
      * apply equality_Lam_same. apply reify_good. apply GOOD.
        apply reflect_good. unfold goodNe, nfNe. simpl.
        econs 1. econs 1. econs 1; reflexivity.
Qed.

Definition eval_ctx_good (Gamma : ctx L) (Gamma' : ctx L) (gamma : subst L) (H : eval_ctx Gamma Gamma' gamma) : Prop :=
  forall x : name, forall A : typ L, forall LOOKUP : Lookup x A Gamma', eval_good Gamma A (gamma x) (H x A LOOKUP).

Corollary eval_ctx_good_typing (Gamma : ctx L) (Gamma' : ctx L) (gamma : subst L)
  (H : eval_ctx Gamma Gamma' gamma)
  (GOOD : eval_ctx_good Gamma Gamma' gamma H)
  : TypingSubst Gamma gamma Gamma'.
Proof.
  intros x A LOOKUP. eapply eval_good_typing with (H := H x A LOOKUP). apply GOOD.
Qed.

Lemma eval_ctx_nil_good (Gamma : ctx L)
  : eval_ctx_good Gamma Gamma nil_subst eval_ctx_nil_subst.
Proof.
  intros x A LOOKUP. apply reflect_good. simpl.
  econs 1. econs 1. exact LOOKUP.
Qed.

Lemma eval_ctx_cons_good (Gamma : ctx L) (Gamma' : ctx L) (x : name) (A : typ L) (N : trm L) (gamma : subst L)
  (H_N : eval_typ Gamma' A N)
  (H_gamma : eval_ctx Gamma' Gamma gamma)
  (GOOD_N : eval_good Gamma' A N H_N)
  (GOOD_gamma : eval_ctx_good Gamma' Gamma gamma H_gamma)
  : eval_ctx_good Gamma' ((x, A) :: Gamma) (cons_subst x N gamma) (eval_ctx_cons_subst x A N gamma H_N H_gamma).
Proof.
  intros x' A' LOOKUP. case_lookup LOOKUP.
  - intros EQ EQ'. subst x' A'. unfold eval_ctx_cons_subst. simpl.
    unfold cons_subst. destruct (B.decide (x = x)); [exact GOOD_N | contradiction].
  - intros NE LOOKUP. unfold eval_ctx_cons_subst. simpl. unfold cons_subst.
    destruct (B.decide (x' = x)) as [EQ | NE'].
    + exfalso. exact (proj1 (Name.ne_iff x' x) NE EQ).
    + apply GOOD_gamma.
Qed.

Corollary eval_ctx_le_ctx_good (Gamma : ctx L) (Gamma' : ctx L) (Gamma'' : ctx L) (gamma : subst L)
  (H : eval_ctx Gamma' Gamma gamma)
  (LE : le_ctx Gamma' Gamma'')
  (GOOD : eval_ctx_good Gamma' Gamma gamma H)
  : eval_ctx_good Gamma'' Gamma gamma (eval_ctx_le_ctx H LE).
Proof.
  intros x A LOOKUP. apply eval_good_le_ctx. apply GOOD.
Qed.

Lemma semanticTyping_good (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : forall Gamma' : ctx L, forall gamma : subst L, forall H : eval_ctx Gamma' Gamma gamma, eval_ctx_good Gamma' Gamma gamma H -> eval_good Gamma' A (subst_trm gamma M) (semanticTyping_sound Gamma M A TYPING Gamma' gamma H).
Proof.
  induction TYPING; intros Gamma' gamma H GOOD.
  - simpl. apply GOOD.
  - simpl.
    obtain [TYPING GOOD'] with GOOD by IHTYPING1.
    apply GOOD'. apply IHTYPING2. exact GOOD.
  - assert (TYPING' : Typing Gamma' (subst_trm gamma (Lam_trm y ty1 e1)) (ty1 -> ty2)%typ).
    { eapply TypingSubst_preserves_Typing.
      - eapply eval_ctx_good_typing. exact GOOD.
      - econs 3. exact TYPING.
    }
    econs; [now econs | ].
    intros Gamma'' LE N H_N GOOD_N. simpl.
    apply head_expand_good.
    + econs 2.
      * eapply Typing_weakening; [exact TYPING' | exact LE].
      * eapply eval_good_typing. exact GOOD_N.
    + apply eval_good_alpha. apply IHTYPING.
      apply eval_ctx_cons_good; [exact GOOD_N | ].
      apply eval_ctx_le_ctx_good. exact GOOD.
  - simpl. apply reflect_good.
    unfold goodNe, nfNe. simpl. econs 1. econs 4.
Qed.

Theorem NbE_sound (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ M = NbE M TYPING ⦂ A.
Proof.
  eapply equality_transitive with (M' := subst_trm nil_subst M).
  - apply alpha_equiv_equality; [exact TYPING | ].
    apply alpha_equiv_nil_subst.
  - unfold NbE, Normalisation_by_Evaluation.
    apply reify_good. apply semanticTyping_good. apply eval_ctx_nil_good.
Qed.

End STLC_NBE_SOUNDNESS.

Section STLC_NBE_SEMANTICS.

(** A type-indexed model of term families. Quotation uses fresh levels;
    no function extensionality is needed. *)

Fixpoint sem_val (A : typ L) : Type :=
  match A with
  | bty _ _ => nat -> trm L
  | (A -> A')%typ => sem_val A -> sem_val A'
  end.

Fixpoint sem_rel (A : typ L) : sem_val A -> sem_val A -> Prop :=
  match A with
  | bty _ _ => fun v => fun v' => forall k : nat, v k = v' k
  | (A -> A')%typ => fun v => fun v' => forall a : sem_val A, forall a' : sem_val A, sem_rel A a a' -> sem_rel A' (v a) (v' a')
  end.

Fixpoint sem_quote (A : typ L) : sem_val A -> nat -> trm L :=
  match A as A return sem_val A -> nat -> trm L with
  | bty _ _ => fun v => v
  | (A -> A')%typ => fun v => fun k => Lam_trm (mk_name k) A (sem_quote A' (v (sem_reflect A (fun _ => Var_trm (mk_name k)))) (S k))
  end
with sem_reflect (A : typ L) : (nat -> trm L) -> sem_val A :=
  match A as A return (nat -> trm L) -> sem_val A with
  | bty _ _ => fun e => e
  | (A -> A')%typ => fun e => fun v => sem_reflect A' (fun k => App_trm (e k) (sem_quote A v k))
  end.

Lemma sem_quote_rel (A : typ L)
  : forall v : sem_val A, forall v' : sem_val A, sem_rel A v v' -> forall k : nat, sem_quote A v k = sem_quote A v' k
with sem_reflect_rel (A : typ L)
  : forall e : nat -> trm L, forall e' : nat -> trm L, (forall k : nat, e k = e' k) -> sem_rel A (sem_reflect A e) (sem_reflect A e').
Proof.
  - destruct A as [b | A A']; simpl; intros v v' REL k.
    + apply REL.
    + f_equal. apply sem_quote_rel. apply REL. apply sem_reflect_rel. reflexivity.
  - destruct A as [b | A A']; simpl; intros e e' EQ.
    + exact EQ.
    + intros v v' REL. apply sem_reflect_rel. intros k. f_equal.
      * apply EQ.
      * apply sem_quote_rel. exact REL.
Qed.

Lemma sem_rel_sym (A : typ L)
  : forall v : sem_val A, forall v' : sem_val A, sem_rel A v v' -> sem_rel A v' v.
Proof.
  induction A as [b | A IH A' IH']; simpl; intros v v' REL.
  - intros k. symmetry. apply REL.
  - intros a a' REL'. apply IH'. apply REL. apply IH. exact REL'.
Qed.

Lemma sem_rel_trans (A : typ L)
  : forall v : sem_val A, forall v' : sem_val A, forall v'' : sem_val A, sem_rel A v v' -> sem_rel A v' v'' -> sem_rel A v v''.
Proof.
  induction A as [b | A IH A' IH']; simpl; intros v v' v'' REL REL'.
  - intros k. transitivity (v' k); auto.
  - intros a a' REL''. eapply IH'.
    + apply REL. exact REL''.
    + apply REL'. eapply IH.
      * apply sem_rel_sym. exact REL''.
      * exact REL''.
Qed.

Definition sem_env (Gamma : ctx L) : Type :=
  forall x : name, forall A : typ L, Lookup x A Gamma -> sem_val A.

Definition sem_env_cons {Gamma : ctx L} (x : name) (A : typ L) (v : sem_val A) (rho : sem_env Gamma) : sem_env ((x, A) :: Gamma).
Proof.
  intros x' A' LOOKUP. case_lookup LOOKUP.
  - intros EQ EQ'. subst x' A'. exact v.
  - intros NE LOOKUP. exact (rho x' A' LOOKUP).
Defined.

Fixpoint sem_denote {Gamma : ctx L} {M : trm L} {A : typ L} (T : Typing Gamma M A) : sem_env Gamma -> sem_val A :=
  match T in Typing _ M A return sem_env Gamma -> sem_val A with
  | Var_typ _ x A LOOKUP => fun rho => rho x A LOOKUP
  | App_typ _ M M' A A' T T' => fun rho => sem_denote T rho (sem_denote T' rho)
  | Lam_typ _ x M A A' T => fun rho => fun v => sem_denote T (sem_env_cons x A v rho)
  | Con_typ _ c => fun _ => sem_reflect (signature c) (fun _ => Con_trm c)
  end.

End STLC_NBE_SEMANTICS.

Section STLC_NBE_SEMANTIC_EQUALITY.

(** Typed beta-eta equality preserves the logical relation in the semantic model. *)

Definition sem_env_rel {Gamma : ctx L} (rho : sem_env Gamma) (rho' : sem_env Gamma) : Prop :=
  forall x : name, forall A : typ L, forall p : Lookup x A Gamma, forall p' : Lookup x A Gamma, sem_rel A (rho x A p) (rho' x A p').

Lemma sem_env_cons_related (Gamma : ctx L) (x : name) (A : typ L) (v : sem_val A) (v' : sem_val A) (rho : sem_env Gamma) (rho' : sem_env Gamma)
  (REL : sem_rel A v v')
  (ENV : sem_env_rel rho rho')
  : sem_env_rel (sem_env_cons x A v rho) (sem_env_cons x A v' rho').
Proof.
  intros x' A' p p'. rewrite Lookup_proof_unique with (LOOKUP := p') (LOOKUP' := p). clear p'.
  case_lookup p.
  - intros EQ EQ'. subst x' A'. simpl. exact REL.
  - intros NE p. simpl. apply ENV.
Qed.

Lemma sem_denote_related (Gamma : ctx L) (M : trm L) (A : typ L)
  (T : Typing Gamma M A)
  : forall rho : sem_env Gamma, forall rho' : sem_env Gamma, sem_env_rel rho rho' -> sem_rel A (sem_denote T rho) (sem_denote T rho').
Proof.
  induction T; simpl; intros rho rho' ENV.
  - apply ENV.
  - apply IHT1; [exact ENV | ]. apply IHT2. exact ENV.
  - intros a a' REL. apply IHT. apply sem_env_cons_related; assumption.
  - apply sem_reflect_rel. reflexivity.
Qed.

Corollary sem_denote_proof (Gamma : ctx L) (M : trm L) (A : typ L) (rho : sem_env Gamma)
  (T : Typing Gamma M A)
  (T' : Typing Gamma M A)
  : sem_denote T rho = sem_denote T' rho.
Proof.
  now rewrite Typing_proof_unique with (TYPING := T) (TYPING' := T').
Qed.

Lemma sem_denote_context (Gamma : ctx L) (M : trm L) (A : typ L)
  (T : Typing Gamma M A)
  : forall Gamma' : ctx L, forall U : Typing Gamma' M A, forall rho : sem_env Gamma, forall sigma : sem_env Gamma', forall AGREE : (forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Lookup x A' Gamma'), (forall x : name, forall A' : typ L, forall p : Lookup x A' Gamma, forall q : Lookup x A' Gamma', is_free_in x M = true -> sem_rel A' (rho x A' p) (sigma x A' q)) -> sem_rel A (sem_denote T rho) (sem_denote U sigma).
Proof.
  induction T; intros Gamma' U rho sigma AGREE REL.
  - assert (q : Lookup x ty Gamma').
    { apply AGREE; [apply is_free_in_Var_refl | exact LOOKUP]. }
    rewrite sem_denote_proof with (T := U) (T' := Var_typ Gamma' x ty q). simpl.
    apply REL. apply is_free_in_Var_refl.
  - assert (AGREE1 : forall x : name, forall A' : typ L, is_free_in x e1 = true -> Lookup x A' Gamma -> Lookup x A' Gamma').
    { intros x A' FREE p. apply AGREE; [now apply is_free_in_App_l | exact p]. }
    assert (AGREE2 : forall x : name, forall A' : typ L, is_free_in x e2 = true -> Lookup x A' Gamma -> Lookup x A' Gamma').
    { intros x A' FREE p. apply AGREE; [now apply is_free_in_App_r | exact p]. }
    obtain U1 with T1 AGREE1 by Typing_context_invariance.
    obtain U2 with T2 AGREE2 by Typing_context_invariance.
    rewrite sem_denote_proof with (T := U) (T' := App_typ Gamma' e1 e2 ty1 ty2 U1 U2). simpl.
    apply IHT1 with (AGREE := AGREE1).
    + intros x A' p q FREE. apply REL. now apply is_free_in_App_l.
    + apply IHT2 with (AGREE := AGREE2).
      intros x A' p q FREE. apply REL. now apply is_free_in_App_r.
  - assert (AGREE' : forall x : name, forall A' : typ L, is_free_in x e1 = true -> Lookup x A' ((y, ty1) :: Gamma) -> Lookup x A' ((y, ty1) :: Gamma')).
    { intros x A' FREE p. case_lookup p.
      - intros EQ EQ'. subst x A'. econs 1; reflexivity.
      - intros NE p. econs 2; [exact NE | ]. apply AGREE; [ | exact p].
        apply is_free_in_Lam_intro; [ | exact FREE]. rewrite <- Name.ne_iff. exact NE.
    }
    obtain U1 with T AGREE' by Typing_context_invariance.
    rewrite sem_denote_proof with (T := U) (T' := Lam_typ Gamma' y e1 ty1 ty2 U1). simpl.
    intros a a' REL'. apply IHT with (AGREE := AGREE').
    intros x A' p q FREE. case_lookup p.
    + intros EQ EQ'. subst x A'.
      rewrite Lookup_proof_unique with (LOOKUP := q) (LOOKUP' := Lookup_Z y ty1 Gamma' y ty1 eq_refl eq_refl). simpl. exact REL'.
    + intros NE p. assert (q' : Lookup x A' Gamma').
      { apply AGREE; [ | exact p]. apply is_free_in_Lam_intro; [ | exact FREE].
        rewrite <- Name.ne_iff. exact NE.
      }
      rewrite Lookup_proof_unique with (LOOKUP := q) (LOOKUP' := Lookup_S x A' Gamma' y ty1 NE q'). simpl.
      apply REL. apply is_free_in_Lam_intro; [ | exact FREE]. rewrite <- Name.ne_iff. exact NE.
  - rewrite sem_denote_proof with (T := U) (T' := Con_typ Gamma' c). simpl.
    apply sem_reflect_rel. reflexivity.
Qed.

Corollary sem_env_rel_sym (Gamma : ctx L) (rho : sem_env Gamma) (rho' : sem_env Gamma)
  : sem_env_rel rho rho' -> sem_env_rel rho' rho.
Proof.
  intros REL x A p p'. apply sem_rel_sym. apply REL.
Qed.

Corollary sem_env_rel_trans (Gamma : ctx L) (rho : sem_env Gamma) (rho' : sem_env Gamma) (rho'' : sem_env Gamma)
  : sem_env_rel rho rho' -> sem_env_rel rho' rho'' -> sem_env_rel rho rho''.
Proof.
  intros REL REL' x A p p'. eapply sem_rel_trans; [exact (REL x A p p) | exact (REL' x A p p')].
Qed.

Lemma sem_env_rel_self (Gamma : ctx L) (rho : sem_env Gamma) (rho' : sem_env Gamma)
  (ENV : sem_env_rel rho rho')
  : sem_env_rel rho rho.
Proof.
  intros x A LOOKUP LOOKUP'. eapply sem_rel_trans.
  - exact (ENV x A LOOKUP LOOKUP).
  - apply sem_rel_sym. exact (ENV x A LOOKUP' LOOKUP).
Qed.

Corollary sem_env_rel_self' (Gamma : ctx L) (rho : sem_env Gamma) (rho' : sem_env Gamma)
  (ENV : sem_env_rel rho rho')
  : sem_env_rel rho' rho'.
Proof.
  eapply sem_env_rel_self with (rho' := rho). eapply sem_env_rel_sym. exact ENV.
Qed.

Lemma sem_denote_subst (Gamma : ctx L) (M : trm L) (A : typ L)
  (T : Typing Gamma M A)
  : forall Gamma' : ctx L, forall gamma : subst L, forall U : Typing Gamma' (subst_trm gamma M) A, forall rho : sem_env Gamma, forall sigma : sem_env Gamma', forall TS : (forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Typing Gamma' (gamma x) A'), sem_env_rel sigma sigma -> (forall x : name, forall A' : typ L, forall FREE : is_free_in x M = true, forall p : Lookup x A' Gamma, forall TX : Typing Gamma' (gamma x) A', sem_rel A' (rho x A' p) (sem_denote TX sigma)) -> sem_rel A (sem_denote T rho) (sem_denote U sigma).
Proof.
  induction T; intros Gamma' gamma U rho sigma TS SIGMA REL.
  - simpl in U. simpl. apply REL. apply is_free_in_Var_refl.
  - assert (TS1 : forall x : name, forall A' : typ L, is_free_in x e1 = true -> Lookup x A' Gamma -> Typing Gamma' (gamma x) A').
    { intros x A' FREE p. apply TS; [now apply is_free_in_App_l | exact p]. }
    assert (TS2 : forall x : name, forall A' : typ L, is_free_in x e2 = true -> Lookup x A' Gamma -> Typing Gamma' (gamma x) A').
    { intros x A' FREE p. apply TS; [now apply is_free_in_App_r | exact p]. }
    obtain U1 with TS1 T1 by TypingSubst_preserves_Typing'.
    obtain U2 with TS2 T2 by TypingSubst_preserves_Typing'.
    rewrite sem_denote_proof with (T := U) (T' := App_typ Gamma' _ _ ty1 ty2 U1 U2). simpl.
    apply IHT1 with (TS := TS1); [exact SIGMA | | ].
    + intros x A' FREE p TX. apply REL. now apply is_free_in_App_l.
    + apply IHT2 with (TS := TS2); [exact SIGMA | ].
      intros x A' FREE p TX. apply REL. now apply is_free_in_App_r.
  - set (y' := chi gamma (Lam_trm y ty1 e1)).
    assert (TS' : forall x : name, forall A' : typ L, is_free_in x e1 = true -> Lookup x A' ((y, ty1) :: Gamma) -> Typing ((y', ty1) :: Gamma') (cons_subst y (Var_trm y') gamma x) A').
    { intros x A' FREE p. case_lookup p.
      - intros EQ EQ'. subst x A'. unfold cons_subst. destruct (B.decide (y = y)); [ | contradiction].
        econs 1. econs 1; reflexivity.
      - intros NE p. unfold cons_subst. destruct (B.decide (x = y)) as [EQ | NE'].
        + rewrite Name.ne_iff in NE. contradiction.
        + apply Typing_shadowing.
          * apply TS; [ | exact p]. apply is_free_in_Lam_intro; assumption.
          * apply chi_not_free. rewrite <- is_free_in_iff. apply is_free_in_Lam_intro; assumption.
    }
    obtain U1 with TS' T by TypingSubst_preserves_Typing'.
    rewrite sem_denote_proof with (T := U) (T' := Lam_typ Gamma' y' _ ty1 ty2 U1). simpl.
    intros a a' REL'. apply IHT with (TS := TS').
    + apply sem_env_cons_related; [ | exact SIGMA]. eapply sem_rel_trans.
      * apply sem_rel_sym. exact REL'.
      * exact REL'.
    + intros x A' FREE p TX. case_lookup p.
      * intros EQ EQ'. subst x A'. simpl.
        unfold cons_subst in TX |- *. destruct (B.decide (y = y)); [ | contradiction].
        rewrite sem_denote_proof with (T := TX) (T' := Var_typ _ y' ty1 (Lookup_Z y' ty1 Gamma' y' ty1 eq_refl eq_refl)). simpl. exact REL'.
      * intros NE p. simpl. unfold cons_subst in TX |- *.
        destruct (B.decide (x = y)) as [EQ | NE'].
        { rewrite Name.ne_iff in NE. contradiction. }
        assert (LAM_FREE : is_free_in x (Lam_trm y ty1 e1) = true) by now apply is_free_in_Lam_intro.
        pose (TX' := TS x A' LAM_FREE p).
        eapply sem_rel_trans; [exact (REL x A' LAM_FREE p TX') | ].
        assert (FRESH : is_free_in y' (gamma x) = false).
        { apply chi_not_free. rewrite <- is_free_in_iff. exact LAM_FREE. }
        assert (AGREE : forall x' : name, forall A'' : typ L, is_free_in x' (gamma x) = true -> Lookup x' A'' Gamma' -> Lookup x' A'' ((y', ty1) :: Gamma')).
        { intros x' A'' FREE' p'. econs 2; [ | exact p'].
          rewrite Name.ne_iff. intros EQ. subst x'. congruence.
        }
        apply sem_denote_context with (AGREE := AGREE).
        intros x' A'' p' q FREE'.
        assert (NE'': x' ≠ y').
        { rewrite Name.ne_iff. intros EQ. subst x'. congruence. }
        rewrite Lookup_proof_unique with (LOOKUP := q) (LOOKUP' := Lookup_S x' A'' Gamma' y' ty1 NE'' p'). simpl. apply SIGMA.
  - rewrite sem_denote_proof with (T := U) (T' := Con_typ Gamma' c). simpl.
    apply sem_reflect_rel. reflexivity.
Qed.

Lemma sem_denote_nil (Gamma : ctx L) (M : trm L) (A : typ L) (rho : sem_env Gamma) (rho' : sem_env Gamma)
  (T : Typing Gamma M A)
  (U : Typing Gamma (subst_trm nil_subst M) A)
  (ENV : sem_env_rel rho rho')
  : sem_rel A (sem_denote T rho) (sem_denote U rho').
Proof.
  eapply sem_denote_subst.
  - intros x A' FREE p. econs 1. exact p.
  - eapply sem_env_rel_self'. exact ENV.
  - intros x A' FREE p TX. rewrite sem_denote_proof with (T := TX) (T' := Var_typ Gamma x A' p). simpl. apply ENV.
Qed.

Lemma sem_denote_alpha (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L) (rho : sem_env Gamma) (rho' : sem_env Gamma)
  (T : Typing Gamma M A)
  (U : Typing Gamma M' A)
  (ALPHA : alpha_equiv M M')
  (ENV : sem_env_rel rho rho')
  : sem_rel A (sem_denote T rho) (sem_denote U rho').
Proof.
  assert (TS : TypingSubst Gamma nil_subst Gamma).
  { intros x A' p. econs 1. exact p. }
  pose (V := TypingSubst_preserves_Typing Gamma nil_subst Gamma M' A TS U).
  eapply sem_rel_trans with (v' := sem_denote V rho').
  - unfold V. generalize (TypingSubst_preserves_Typing Gamma nil_subst Gamma M' A TS U).
    red in ALPHA. rewrite <- ALPHA. intros V'. apply sem_denote_nil. exact ENV.
  - apply sem_rel_sym. apply sem_denote_nil.
    eapply sem_env_rel_self'. exact ENV.
Qed.

Lemma sem_denote_beta (Gamma : ctx L) (x : name) (M : trm L) (M' : trm L) (A : typ L) (A' : typ L) (rho : sem_env Gamma) (rho' : sem_env Gamma)
  (TM : Typing ((x, A) :: Gamma) M A')
  (TN : Typing Gamma M' A)
  (U : Typing Gamma (subst_trm (one_subst x M') M) A')
  (ENV : sem_env_rel rho rho')
  : sem_rel A' (sem_denote TM (sem_env_cons x A (sem_denote TN rho) rho)) (sem_denote U rho').
Proof.
  eapply sem_denote_subst.
  - intros x' A'' FREE p. unfold one_subst, cons_subst, nil_subst.
    case_lookup p.
    + intros EQ EQ'. subst x' A''. destruct (B.decide (x = x)); [exact TN | contradiction].
    + intros NE p. rewrite Name.ne_iff in NE. destruct (B.decide (x' = x)); [contradiction | ]. econs 1. exact p.
  - eapply sem_env_rel_self'. exact ENV.
  - intros x' A'' FREE p TX. case_lookup p.
    + intros EQ EQ'. subst x' A''. simpl.
      unfold one_subst, cons_subst in TX |- *. destruct (B.decide (x = x)); [ | contradiction].
      rewrite sem_denote_proof with (T := TX) (T' := TN). apply sem_denote_related. exact ENV.
    + intros NE p. simpl. unfold one_subst, cons_subst, nil_subst in TX |- *.
      destruct (B.decide (x' = x)).
      * rewrite Name.ne_iff in NE. contradiction.
      * rewrite sem_denote_proof with (T := TX) (T' := Var_typ Gamma x' A'' p). simpl. apply ENV.
Qed.

Lemma sem_denote_shadow (Gamma : ctx L) (M : trm L) (A : typ L) (x : name) (A' : typ L) (rho : sem_env Gamma) (rho' : sem_env Gamma) (v : sem_val A')
  (T : Typing Gamma M A)
  (U : Typing ((x, A') :: Gamma) M A)
  (FRESH : is_free_in x M = false)
  (ENV : sem_env_rel rho rho')
  : sem_rel A (sem_denote T rho) (sem_denote U (sem_env_cons x A' v rho')).
Proof.
  assert (AGREE : forall x' : name, forall A'' : typ L, is_free_in x' M = true -> Lookup x' A'' Gamma -> Lookup x' A'' ((x, A') :: Gamma)).
  { intros x' A'' FREE p. econs 2; [ | exact p]. rewrite Name.ne_iff. intros EQ. subst x'. congruence. }
  apply sem_denote_context with (AGREE := AGREE).
  intros x' A'' p q FREE. assert (NE : x' ≠ x).
  { rewrite Name.ne_iff. intros EQ. subst x'. congruence. }
  rewrite Lookup_proof_unique with (LOOKUP := q) (LOOKUP' := Lookup_S x' A'' Gamma x A' NE p). simpl. apply ENV.
Qed.

Theorem sem_equality (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (EQ : Gamma ⊢ M = M' ⦂ A)
  : forall TM : Typing Gamma M A, forall TN : Typing Gamma M' A, forall rho : sem_env Gamma, forall rho' : sem_env Gamma, sem_env_rel rho rho' -> sem_rel A (sem_denote TM rho) (sem_denote TN rho').
Proof.
  induction EQ; intros TM TN rho rho' ENV.
  - rewrite sem_denote_proof with (T := TN) (T' := TM). apply sem_denote_related. exact ENV.
  - apply sem_rel_sym. apply IHEQ. apply sem_env_rel_sym. exact ENV.
  - eapply sem_rel_trans with (v' := sem_denote TYPING' rho').
    + apply IHEQ1. exact ENV.
    + apply IHEQ2. eapply sem_env_rel_self'. exact ENV.
  - obtain ([T1] & [T1']) with EQ1 by equality_typing.
    obtain ([T2] & [T2']) with EQ2 by equality_typing.
    rewrite sem_denote_proof with (T := TM) (T' := App_typ Gamma M N A B T1 T2).
    rewrite sem_denote_proof with (T := TN) (T' := App_typ Gamma M' N' A B T1' T2'). simpl.
    apply IHEQ1; [exact ENV | ]. apply IHEQ2. exact ENV.
  - obtain ([T1] & [T1']) with EQ by equality_typing.
    pose (T2 := Lam_typ Gamma x _ A B T1).
    pose (T2' := Lam_typ Gamma x _ A B T1').
    eapply sem_rel_trans with (v' := sem_denote T2 rho).
    + apply sem_denote_alpha.
      * apply alpha_equiv_lam_rename. exact NOT_FV1.
      * eapply sem_env_rel_self. exact ENV.
    + eapply sem_rel_trans with (v' := sem_denote T2' rho').
      * simpl. intros a a' REL. apply IHEQ. apply sem_env_cons_related; assumption.
      * apply sem_denote_alpha.
        { symmetry. apply alpha_equiv_lam_rename. exact NOT_FV2. }
        { eapply sem_env_rel_self'. exact ENV. }
  - rewrite sem_denote_proof with (T := TM) (T' := App_typ Gamma _ _ A B (Lam_typ Gamma x M A B TYPING) TYPING'). simpl.
    apply sem_denote_beta. exact ENV.
  - pose proof (Typing_shadowing x A TYPING NOT_FV) as TF.
    pose (TV := Var_typ ((x, A) :: Gamma) x A (Lookup_Z x A Gamma x A eq_refl eq_refl)).
    rewrite sem_denote_proof with (T := TM) (T' := Lam_typ Gamma x _ A B (App_typ _ M (Var_trm x) A B TF TV)).
    rewrite sem_denote_proof with (T := TN) (T' := TYPING). simpl.
    intros a a' REL.
    assert (ENV' : sem_env_rel rho' rho) by now apply sem_env_rel_sym.
    pose proof (sem_denote_shadow Gamma M (A -> B)%typ x A rho' rho a TYPING TF NOT_FV ENV') as REL'.
    apply sem_rel_sym in REL'. apply REL'. exact REL.
Qed.

End STLC_NBE_SEMANTIC_EQUALITY.

Section STLC_NBE_UNIQUENESS.

(* Quotation of an eta-long normal form is its canonical renaming. *)

Definition nf_renaming_cons (x : name) (x' : name) (r : name -> name) : name -> name :=
  fun x'' => if B.decide (x'' = x) then x' else r x''.

Fixpoint nf_rename (r : name -> name) (k : nat) (M : trm L) : trm L :=
  match M with
  | Var_trm x => Var_trm (r x)
  | App_trm M M' => App_trm (nf_rename r k M) (nf_rename r k M')
  | Lam_trm x A M => Lam_trm (mk_name k) A (nf_rename (nf_renaming_cons x (mk_name k) r) (S k) M)
  | Con_trm c => Con_trm c
  end.

Lemma nf_rename_subst (r : name -> name) (k : nat) (M : trm L)
  (BOUND : forall x : name, is_free_in x M = true -> un_name (r x) < k)
  : alpha_equiv (nf_rename r k M) (subst_trm (fun x => Var_trm (r x)) M).
Proof.
  revert r k BOUND. induction M as [x | M IH M' IH' | x A M IH | c]; intros r k BOUND; simpl.
  - reflexivity.
  - apply alpha_equiv_App.
    + apply IH. intros x FREE. apply BOUND. now apply is_free_in_App_l.
    + apply IH'. intros x FREE. apply BOUND. now apply is_free_in_App_r.
  - transitivity (Lam_trm (mk_name k) A (subst_trm (fun x' => Var_trm (nf_renaming_cons x (mk_name k) r x')) M)).
    + apply alpha_equiv_Lam_same. apply IH. intros x' FREE.
      unfold nf_renaming_cons. destruct (B.decide (x' = x)) as [EQ | NE].
      * simpl. lia.
      * assert (FREE' : is_free_in x' (Lam_trm x A M) = true).
        { rewrite is_free_in_Lam_iff. now split. }
        obtain BOUND' with FREE' by BOUND. lia.
    + symmetry. transitivity (Lam_trm (mk_name k) A (subst_trm (cons_subst x (Var_trm (mk_name k)) (fun x' => Var_trm (r x'))) M)).
      * apply alpha_equiv_subst_lam_fresh. unfold is_fresh_in_subst.
        rewrite forallb_forall. intros x' IN. unfold compose. rewrite negb_true_iff.
        simpl. rewrite eqb_neq. intros EQ.
        rewrite <- is_free_in_iff in IN. obtain BOUND' with IN by BOUND.
        rewrite <- EQ in BOUND'. simpl in BOUND'. lia.
      * apply alpha_equiv_Lam_same. apply alpha_equiv_subst_ext. intros x' FREE.
        unfold cons_subst, nf_renaming_cons. destruct (B.decide (x' = x)); reflexivity.
  - reflexivity.
Qed.

Lemma nf_rename_alpha (k : nat) (M : trm L)
  (BOUND : forall x : name, is_free_in x M = true -> un_name x < k)
  : alpha_equiv (nf_rename (fun x => x) k M) M.
Proof.
  transitivity (subst_trm nil_subst M).
  - apply nf_rename_subst. exact BOUND.
  - symmetry. apply alpha_equiv_nil_subst.
Qed.

Definition sem_reflected_env (Gamma : ctx L) (r : name -> name) : sem_env Gamma :=
  fun x => fun A => fun _ => sem_reflect A (fun _ => Var_trm (r x)).

Corollary sem_reflected_env_related (Gamma : ctx L) (r : name -> name)
  : sem_env_rel (sem_reflected_env Gamma r) (sem_reflected_env Gamma r).
Proof.
  intros x A LOOKUP LOOKUP'. apply sem_reflect_rel. reflexivity.
Qed.

Lemma sem_reflected_env_cons (Gamma : ctx L) (x : name) (x' : name) (A : typ L) (r : name -> name) (rho : sem_env Gamma)
  (ENV : sem_env_rel rho (sem_reflected_env Gamma r))
  : sem_env_rel (sem_env_cons x A (sem_reflect A (fun _ => Var_trm x')) rho) (sem_reflected_env ((x, A) :: Gamma) (nf_renaming_cons x x' r)).
Proof.
  intros x'' A' LOOKUP LOOKUP'. case_lookup LOOKUP.
  - intros EQ EQ'. subst x'' A'. simpl. unfold sem_reflected_env, nf_renaming_cons.
    destruct (B.decide (x = x)) as [EQ | NE]; [ | contradiction].
    apply sem_reflect_rel. reflexivity.
  - intros NE LOOKUP. simpl. unfold sem_reflected_env, nf_renaming_cons. rewrite Name.ne_iff in NE.
    destruct (B.decide (x'' = x)) as [EQ | NE']; [contradiction | exact (ENV x'' A' LOOKUP LOOKUP)].
Qed.

Lemma sem_ne_normal (Gamma : ctx L) (M : trm L) (A : typ L)
  (NE : typNe Gamma M A)
  : forall T : Typing Gamma M A, forall rho : sem_env Gamma, forall r : name -> name, sem_env_rel rho (sem_reflected_env Gamma r) -> sem_rel A (sem_denote T rho) (sem_reflect A (fun k => nf_rename r k M))
with sem_nf_normal (Gamma : ctx L) (M : trm L) (A : typ L)
  (NF : typNf Gamma M A)
  : forall T : Typing Gamma M A, forall rho : sem_env Gamma, forall r : name -> name, sem_env_rel rho (sem_reflected_env Gamma r) -> forall k : nat, sem_quote A (sem_denote T rho) k = nf_rename r k M.
Proof.
  - destruct NE; intros T rho r ENV.
    + rewrite Typing_proof_unique with (TYPING := T) (TYPING' := Var_typ Gamma x ty LOOKUP). simpl.
      exact (ENV x ty LOOKUP LOOKUP).
    + obtain [T'] with NE by typNe_Typing.
      obtain [T''] with v_typNf by typNf_Typing.
      rewrite Typing_proof_unique with (TYPING := T) (TYPING' := App_typ Gamma u v ty ty' T' T''). simpl.
      assert (REL : sem_rel ty' (sem_denote T' rho (sem_denote T'' rho)) (sem_reflect ty' (fun k => App_trm (nf_rename r k u) (sem_quote ty (sem_denote T'' rho) k)))).
      { pose proof (sem_ne_normal _ _ _ NE T' rho r ENV) as REL. apply REL.
        apply sem_denote_related. eapply sem_env_rel_self. exact ENV.
      }
      eapply sem_rel_trans; [exact REL | ].
      apply sem_reflect_rel. intros k. simpl. f_equal.
      exact (sem_nf_normal _ _ _ v_typNf T'' rho r ENV k).
    + subst ty. rewrite Typing_proof_unique with (TYPING := T) (TYPING' := Con_typ Gamma c). simpl.
      apply sem_reflect_rel. reflexivity.
  - destruct NF; intros T rho r ENV k.
    + destruct ty as [b | A A'].
      * exact (sem_ne_normal _ _ _ u_typNe T rho r ENV k).
      * simpl in ty_basic. lia.
    + obtain [T'] with NF by typNf_Typing.
      rewrite Typing_proof_unique with (TYPING := T) (TYPING' := Lam_typ Gamma x v ty ty' T'). simpl.
      f_equal. apply sem_nf_normal with (NF := NF) (T := T').
      apply sem_reflected_env_cons. exact ENV.
Qed.

Theorem sem_normal_injective (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (T : Typing Gamma M A)
  (T' : Typing Gamma M' A)
  (NF : typNf Gamma M A)
  (NF' : typNf Gamma M' A)
  (REL : sem_rel A (sem_denote T (sem_reflected_env Gamma (fun x => x))) (sem_denote T' (sem_reflected_env Gamma (fun x => x))))
  : alpha_equiv M M'.
Proof.
  set (k := S (Nat.max (un_name (Name.maxs (FVs M))) (un_name (Name.maxs (FVs M'))))).
  assert (EQ : nf_rename (fun x => x) k M = nf_rename (fun x => x) k M').
  { rewrite <- sem_nf_normal with (NF := NF) (T := T) (rho := sem_reflected_env Gamma (fun x => x)) by now apply sem_reflected_env_related.
    rewrite <- sem_nf_normal with (NF := NF') (T := T') (rho := sem_reflected_env Gamma (fun x => x)) by now apply sem_reflected_env_related.
    apply sem_quote_rel. exact REL.
  }
  transitivity (nf_rename (fun x => x) k M).
  - symmetry. apply nf_rename_alpha. intros x FREE.
    rewrite is_free_in_iff in FREE. obtain BOUND with FREE by Name.in_le_maxs. unfold k. lia.
  - rewrite EQ. apply nf_rename_alpha. intros x FREE.
    rewrite is_free_in_iff in FREE. obtain BOUND with FREE by Name.in_le_maxs. unfold k. lia.
Qed.

End STLC_NBE_UNIQUENESS.

(* Eta-long normal forms are unique modulo alpha-equivalence. *)
Theorem typNf_equality_iff_alpha (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (M_NF : typNf Gamma M A)
  (M_NF' : typNf Gamma M' A)
  : Gamma ⊢ M = M' ⦂ A <-> alpha_equiv M M'.
Proof.
  obtain [T] with M_NF by typNf_Typing.
  obtain [T'] with M_NF' by typNf_Typing.
  split; intros EQ.
  - eapply sem_normal_injective with (T := T) (T' := T'); [exact M_NF | exact M_NF' | ].
    eapply sem_equality; [exact EQ | ].
    apply sem_reflected_env_related.
  - apply alpha_equiv_equality; [exact T | exact EQ].
Qed.

Theorem NbE_complete (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (M_TYPING : Typing Gamma M A)
  (M_TYPING' : Typing Gamma M' A)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : alpha_equiv (NbE M M_TYPING) (NbE M' M_TYPING').
Proof.
  obtain M_NF with M_TYPING by NbE_typNf.
  obtain M_NF' with M_TYPING' by NbE_typNf.
  rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A) (M_NF := M_NF) (M_NF' := M_NF').
  eapply equality_transitive.
  - apply equality_symmetric. apply NbE_sound.
  - eapply equality_transitive; [exact EQUAL | apply NbE_sound].
Qed.

(* NbE computes beta-normal, eta-long forms; both terms have the same type. *)
Theorem equality_iff_NbE_alpha (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (M_TYPING : Typing Gamma M A)
  (M_TYPING' : Typing Gamma M' A)
  : Gamma ⊢ M = M' ⦂ A <-> alpha_equiv (NbE M M_TYPING) (NbE M' M_TYPING').
Proof.
  split.
  - apply NbE_complete.
  - intros ALPHA. eapply equality_transitive; [apply NbE_sound | ].
    eapply equality_transitive.
    + apply alpha_equiv_equality; [apply NbE_preservesTyping | exact ALPHA].
    + apply equality_symmetric. apply NbE_sound.
Qed.

End STLC_META.

Section NORMAL_FREE.

Context {L : language}.

Lemma whBeta_free (M : trm L) (M' : trm L) (x : name)
  (STEP : whBeta M M')
  (FREE : is_free_in x M' = true)
  : is_free_in x M = true.
Proof.
  induction STEP.
  - eapply fullBetaOnce_is_free_in; [econs 1 | exact FREE].
  - simpl in FREE |- *. rewrite orb_true_iff in FREE |- *.
    destruct FREE as [FREE | FREE]; [left | now right]. now apply IHSTEP.
  - apply IHSTEP. rewrite alpha_equiv_is_free_in with (M' := N'); assumption.
Qed.

Lemma whEta_free (M : trm L) (M' : trm L) (x : name)
  (STEP : whEta M M')
  (FREE : is_free_in x M' = true)
  : is_free_in x M = true.
Proof.
  inv STEP. simpl in FREE.
  rewrite andb_true_iff, negb_true_iff, orb_true_iff, !eqb_spec in FREE. tauto.
Qed.

Lemma wnStep_free (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (STEP : wnStep Gamma M M' A)
  : forall x : name, is_free_in x M' = true -> is_free_in x M = true.
Proof.
  induction STEP; intros x' FREE.
  - exact FREE.
  - simpl in FREE |- *. rewrite orb_true_iff in FREE |- *.
    destruct FREE as [FREE | FREE].
    + left. now apply IHSTEP1.
    + right. now apply IHSTEP2.
  - simpl in FREE |- *. rewrite andb_true_iff in FREE |- *.
    destruct FREE as (NE & FREE). split; [exact NE | now apply IHSTEP].
  - exact FREE.
  - eapply whBeta_free; [exact WHBETA | now apply IHSTEP].
  - eapply whEta_free; [exact WHETA | now apply IHSTEP].
  - rewrite alpha_equiv_is_free_in with (M' := v') by exact ALPHA. now apply IHSTEP.
Qed.

Corollary NbE_free (Gamma : ctx L) (M : trm L) (A : typ L) (x : name)
  (TYPING : Typing Gamma M A)
  (FREE : is_free_in x (NbE M TYPING) = true)
  : is_free_in x M = true.
Proof.
  eapply wnStep_free; [apply NbE_wnStep | exact FREE].
Qed.

End NORMAL_FREE.

Section NORMAL_INVARIANTS.

Context {L : language}.

Lemma substitution_body_typing (Gamma : ctx L) (Gamma' : ctx L) (s : subst L) (x : name) (A : typ L) (M : trm L)
  (TYPED : forall x' : name, forall A' : typ L, is_free_in x' (Lam_trm x A M) = true -> Lookup x' A' Gamma -> Typing Gamma' (s x') A')
  : forall x' : name, forall A' : typ L, is_free_in x' M = true -> Lookup x' A' ((x, A) :: Gamma) -> Typing ((chi s (Lam_trm x A M), A) :: Gamma') (cons_subst x (Var_trm (chi s (Lam_trm x A M))) s x') A'.
Proof.
  intros x' A' FREE LOOKUP. pattern LOOKUP. revert LOOKUP. eapply Lookup_cons.
  - intros EQ EQ'. subst x' A'. unfold cons_subst. destruct (B.decide (x = x)); [ | contradiction].
    econs 1. econs 1; reflexivity.
  - intros NE LOOKUP. unfold cons_subst. destruct (B.decide (x' = x)) as [EQ | NE'].
    + subst x'. rewrite Name.ne_iff in NE. contradiction.
    + assert (FREE' : is_free_in x' (Lam_trm x A M) = true).
      { apply is_free_in_Lam_intro; [exact NE' | exact FREE]. }
      apply Typing_shadowing.
      * apply TYPED; [exact FREE' | exact LOOKUP].
      * apply chi_not_free. rewrite <- is_free_in_iff. exact FREE'.
Qed.

Lemma typNe_subst_vars (Gamma : ctx L) (M : trm L) (A : typ L)
  (NORMAL : typNe Gamma M A)
  : forall Gamma' : ctx L, forall s : subst L, (forall x : name, exists x' : name, s x = Var_trm x') -> (forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Typing Gamma' (s x) A') -> typNe Gamma' (subst_trm s M) A
with typNf_subst_vars (Gamma : ctx L) (M : trm L) (A : typ L)
  (NORMAL : typNf Gamma M A)
  : forall Gamma' : ctx L, forall s : subst L, (forall x : name, exists x' : name, s x = Var_trm x') -> (forall x : name, forall A' : typ L, is_free_in x M = true -> Lookup x A' Gamma -> Typing Gamma' (s x) A') -> typNf Gamma' (subst_trm s M) A.
Proof.
  - destruct NORMAL as [x A LOOKUP | M M' A A' NORMAL NORMAL' | c A EQ]; intros Gamma' s VARS TYPED; simpl.
    + pose proof (VARS x) as (x' & EQ).
      pose proof (is_free_in_Var_refl x) as FREE. obtain TYPING with FREE LOOKUP by TYPED. rewrite EQ in TYPING |- *.
      inv TYPING. now apply typNe_Var.
    + eapply typNe_App.
      * eapply typNe_subst_vars; [exact NORMAL | exact VARS | ].
        intros x A'' FREE LOOKUP. apply TYPED; [now apply is_free_in_App_l | exact LOOKUP].
      * eapply typNf_subst_vars; [exact NORMAL' | exact VARS | ].
        intros x A'' FREE LOOKUP. apply TYPED; [now apply is_free_in_App_r | exact LOOKUP].
    + apply typNe_Con. exact EQ.
  - destruct NORMAL as [M A NORMAL ZERO | x M A A' NORMAL]; intros Gamma' s VARS TYPED; simpl.
    + eapply typNf_of_typNe; [ | exact ZERO]. eapply typNe_subst_vars; eassumption.
    + eapply typNf_Lam. eapply typNf_subst_vars; [exact NORMAL | | ].
      * intros x'. unfold cons_subst. destruct (B.decide (x' = x)).
        { eexists. reflexivity. }
        { apply VARS. }
      * apply substitution_body_typing. exact TYPED.
Qed.

Lemma typNf_rename_body (Gamma : ctx L) (x : name) (x' : name) (A : typ L) (A' : typ L) (M : trm L)
  (NORMAL : typNf ((x, A) :: Gamma) M A')
  (FRESH : is_free_in x' (Lam_trm x A M) = false)
  : typNf ((x', A) :: Gamma) (subst_trm (one_subst x (Var_trm x')) M) A'.
Proof.
  eapply typNf_subst_vars; [exact NORMAL | | ].
  - intros x''. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (x'' = x)); eexists; reflexivity.
  - intros x'' A'' FREE LOOKUP. unfold one_subst, cons_subst, nil_subst.
    destruct (B.decide (x'' = x)) as [EQ | NE].
    + subst x''. econs 1.
      assert (LOOKUP' : Lookup x A ((x, A) :: Gamma)) by now econs 1.
      obtain EQ with LOOKUP LOOKUP' by Lookup_unique. subst A''. econs 1; reflexivity.
    + econs 1. econs 2.
      * rewrite Name.ne_iff. intros EQ. subst x''.
        assert (FREE' : is_free_in x' (Lam_trm x A M) = true) by now apply is_free_in_Lam_intro.
        congruence.
      * pattern LOOKUP. revert LOOKUP. eapply Lookup_cons.
        { intros EQ. contradiction. }
        { intros _ LOOKUP. exact LOOKUP. }
Qed.

Lemma normal_alpha_aux (M : trm L)
  : forall Gamma : ctx L, forall A : typ L, forall M' : trm L, alpha_equiv M M' -> (typNe Gamma M A -> typNe Gamma M' A) /\ (typNf Gamma M A -> typNf Gamma M' A).
Proof.
  pattern M. revert M. eapply trm_height_lt_ind. intros M IH.
  assert (NE_TRANSPORT : forall Gamma : ctx L, forall A : typ L, forall M' : trm L, alpha_equiv M M' -> typNe Gamma M A -> typNe Gamma M' A).
  { intros Gamma A M' ALPHA NORMAL. destruct NORMAL as [x A LOOKUP | M M'' A A' NORMAL NORMAL' | c A EQ].
    - obtain EQ with ALPHA by alpha_equiv_Var_inv. subst M'. now apply typNe_Var.
    - obtain (M''' & M'''' & EQ & ALPHA1 & ALPHA2) with ALPHA by alpha_equiv_App_inv. subst M'.
      eapply typNe_App with (ty := A).
      + assert (LT : trm_height M < trm_height (App_trm M M'')) by now simpl; lia.
        pose proof (IH M LT Gamma (A -> A')%typ M''' ALPHA1) as (NE & NF). now apply NE.
      + assert (LT : trm_height M'' < trm_height (App_trm M M'')) by now simpl; lia.
        pose proof (IH M'' LT Gamma A M'''' ALPHA2) as (NE & NF). now apply NF.
    - obtain EQ' with ALPHA by alpha_equiv_Con_inv. subst M'. now apply typNe_Con.
  }
  intros Gamma A M' ALPHA. split.
  - now apply NE_TRANSPORT.
  - intros NORMAL. destruct NORMAL as [M A NORMAL ZERO | x M A A' NORMAL].
    + eapply typNf_of_typNe; [ | exact ZERO]. now apply NE_TRANSPORT.
    + obtain (x' & M'' & z & EQ & BODY) with ALPHA by alpha_equiv_Lam_inv. subst M'.
      assert (FRESH : is_free_in x' (Lam_trm x A M) = false).
      { rewrite alpha_equiv_is_free_in with (M' := Lam_trm x' A M'') by exact ALPHA. apply is_free_in_Lam_self. }
      assert (RENAMED : typNf ((x', A) :: Gamma) (subst_trm (one_subst x (Var_trm x')) M) A').
      { now apply typNf_rename_body. }
      assert (BODY_ALPHA : alpha_equiv (subst_trm (one_subst x (Var_trm x')) M) M'').
      { symmetry. apply alpha_equiv_Lam_inv_body_left with (ty := A). now symmetry. }
      assert (LT : trm_height (subst_trm (one_subst x (Var_trm x')) M) < trm_height (Lam_trm x A M)).
      { rewrite trm_height_rename. simpl. lia. }
      pose proof (IH _ LT ((x', A) :: Gamma) A' M'' BODY_ALPHA) as (NE & NF).
      apply typNf_Lam. now apply NF.
Qed.

Corollary typNe_alpha (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (NORMAL : typNe Gamma M A)
  (ALPHA : alpha_equiv M M')
  : typNe Gamma M' A.
Proof.
  obtain (NE & NF) with ALPHA by normal_alpha_aux. now apply NE.
Qed.

Corollary typNf_alpha (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (NORMAL : typNf Gamma M A)
  (ALPHA : alpha_equiv M M')
  : typNf Gamma M' A.
Proof.
  obtain (NE & NF) with ALPHA by normal_alpha_aux. now apply NF.
Qed.

Lemma typNf_subst1_rename_body (Gamma : ctx L) (x : name) (x' : name) (A : typ L) (A' : typ L) (M : trm L)
  (NORMAL : typNf ((x, A) :: Gamma) M A')
  (FRESH : is_free_in x' (Lam_trm x A M) = false)
  : typNf ((x', A) :: Gamma) (subst1 x (Var_trm x') M) A'.
Proof.
  eapply typNf_alpha with (M := subst_trm (one_subst x (Var_trm x')) M).
  - now apply typNf_rename_body.
  - symmetry. apply subst1_nice.
Qed.

End NORMAL_INVARIANTS.

Section ETA_LONG.

Context {L : language}.

(** A single eta contraction at any position. The document reads
    [etaOnce M M'] in reverse when speaking of expansion. *)
Inductive etaOnce : trm L -> trm L -> Prop :=
  | etaOnce_root (M : trm L) (M' : trm L)
    (STEP : whEta M' M)
    : etaOnce M M'
  | etaOnce_appl (M : trm L) (M' : trm L) (N : trm L)
    (STEP : etaOnce M M')
    : etaOnce (App_trm M N) (App_trm M' N)
  | etaOnce_appr (M : trm L) (N : trm L) (N' : trm L)
    (STEP : etaOnce N N')
    : etaOnce (App_trm M N) (App_trm M N')
  | etaOnce_lam (x : name) (A : typ L) (M : trm L) (M' : trm L)
    (STEP : etaOnce M M')
    : etaOnce (Lam_trm x A M) (Lam_trm x A M').

Lemma _etaOnce_incompatible (M : trm L) (M' : trm L)
  (STEP : etaOnce M M')
  : forall Gamma : ctx L, forall A : typ L, (typNe Gamma M A -> typNe Gamma M' A -> False) /\ (typNf Gamma M A -> typNf Gamma M' A -> False).
Proof.
  induction STEP; intros Gamma A'.
  - inv STEP. split.
    + intros NE NE'. inv NE.
    + intros NF NF'. inv NF.
      * inv u_typNe.
      * inv NF'.
        { simpl in ty_basic. lia. }
        eapply typNf_betaNf; [exact v_typNf | econs 1].
  - assert (INCOMPATIBLE : forall A'', typNe Gamma (App_trm M N) A'' -> typNe Gamma (App_trm M' N) A'' -> False).
    { intros A'' NE NE'. inv NE. inv NE'.
      obtain [T] with v_typNf by typNf_Typing.
      obtain [T'] with v_typNf0 by typNf_Typing.
      obtain EQ with T T' by Typing_unique. subst.
      pose proof (IHSTEP Gamma (ty0 -> A'')%typ) as (IH_NE & IH_NF).
      now apply IH_NE.
    }
    split; [now apply INCOMPATIBLE | ].
    intros NF NF'. inv NF. inv NF'. eapply INCOMPATIBLE; eassumption.
  - assert (INCOMPATIBLE : forall A'', typNe Gamma (App_trm M N) A'' -> typNe Gamma (App_trm M N') A'' -> False).
    { intros A'' NE NE'. inv NE. inv NE'.
      obtain [T] with u_typNe by typNe_Typing.
      obtain [T'] with u_typNe0 by typNe_Typing.
      obtain EQ with T T' by Typing_unique. injection EQ as <-.
      pose proof (IHSTEP Gamma ty) as (IH_NE & IH_NF).
      now apply IH_NF.
    }
    split; [now apply INCOMPATIBLE | ].
    intros NF NF'. inv NF. inv NF'. eapply INCOMPATIBLE; eassumption.
  - split.
    + intros NE NE'. inv NE.
    + intros NF NF'. inv NF; [inv u_typNe | ]. inv NF'; [inv u_typNe | ].
      pose proof (IHSTEP ((x, A) :: Gamma) ty') as (IH_NE & IH_NF).
      now apply IH_NF.
Qed.

Corollary typNf_no_eta_expansion (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (NF : typNf Gamma M A)
  (NF' : typNf Gamma M' A)
  (STEP : etaOnce M M')
  : False.
Proof.
  exact (proj2 (_etaOnce_incompatible M M' STEP Gamma A) NF NF').
Qed.

Lemma typNe_shadowing (Gamma : ctx L) (M : trm L) (A : typ L) (x : name) (A' : typ L)
  (NE : typNe Gamma M A)
  (FRESH : ~ In x (FVs M))
  : typNe ((x, A') :: Gamma) M A.
Proof.
  eapply typNe_alpha with (M := subst_trm nil_subst M).
  - eapply typNe_subst_vars; [exact NE | | ].
    + intros x'. now exists x'.
    + intros x' A'' FREE LOOKUP. apply Var_typ. econs 2; [ | exact LOOKUP].
      rewrite Name.ne_iff. intros EQ. subst x'. apply FRESH. now rewrite <- is_free_in_iff.
  - symmetry. apply alpha_equiv_nil_subst.
Qed.

(** The paper fixes a function choosing a name outside each given list.
    [Name.fresh_nm_variant1] satisfies this specification. *)
Section FRESH_NAMES.

Variable fresh_name : list name -> name.

Hypothesis FRESH_NAME : forall xs : list name, ~ In (fresh_name xs) xs.

Fixpoint etaExpansion (A : typ L) (M : trm L) {struct A} : trm L :=
  match A with
  | bty _ _ => M
  | (A' -> A'')%typ =>
    let x := fresh_name (FVs M) in
    Lam_trm x A' (etaExpansion A'' (App_trm M (etaExpansion A' (Var_trm x))))
  end.

Lemma etaExpansion_equality (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ etaExpansion A M = M ⦂ A.
Proof.
  revert Gamma M TYPING. induction A as [b | A IH A' IH']; intros Gamma M TYPING.
  - apply equality_refl. exact TYPING.
  - simpl. set (x := fresh_name (FVs M)).
    assert (FRESH : is_free_in x M = false).
    { rewrite <- not_true_iff_false, is_free_in_iff. apply FRESH_NAME. }
    assert (HEAD : Typing ((x, A) :: Gamma) M (A -> A')%typ) by now apply Typing_shadowing.
    assert (VAR : Typing ((x, A) :: Gamma) (Var_trm x) A).
    { econs 1. econs 1; reflexivity. }
    obtain ARG with VAR by IH.
    obtain ([T] & _) with ARG by equality_typing.
    eapply equality_transitive with (M' := Lam_trm x A (App_trm M (Var_trm x))).
    + apply equality_Lam_same. eapply equality_transitive.
      * apply IH'. econs 2; eassumption.
      * eapply equality_App with (A := A); [now apply equality_refl | exact ARG].
    + now apply equality_eta.
Qed.

Lemma etaExpansion_Typing_inhabited (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : inhabited (Typing Gamma (etaExpansion A M) A).
Proof.
  obtain EQ with TYPING by etaExpansion_equality.
  obtain (T & _) with EQ by equality_typing. exact T.
Qed.

Lemma etaExpansion_Typing (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : Typing Gamma (etaExpansion A M) A.
Proof.
  apply Typing_retraction.
  apply etaExpansion_Typing_inhabited. exact TYPING.
Defined.

Lemma etaExpansion_typNf (Gamma : ctx L) (M : trm L) (A : typ L)
  (NE : typNe Gamma M A)
  : typNf Gamma (etaExpansion A M) A.
Proof.
  revert Gamma M NE. induction A as [b | A IH A' IH']; intros Gamma M NE; simpl.
  - now apply typNf_of_typNe.
  - apply typNf_Lam. apply IH'. eapply typNe_App.
    + apply typNe_shadowing; [exact NE | apply FRESH_NAME].
    + apply IH. apply typNe_Var. econs 1; reflexivity.
Qed.

(** The mutually inductive judgements of cl.tex. The last rule admits
    every alpha-representative of the expansion of a neutral term. *)
Inductive clNe (Gamma : ctx L) : trm L -> typ L -> Prop :=
  | clNe_Var (x : name) (A : typ L)
    (LOOKUP : Lookup x A Gamma)
    : clNe Gamma (Var_trm x) A
  | clNe_App (M : trm L) (M' : trm L) (A : typ L) (A' : typ L)
    (NE : clNe Gamma M (A -> A')%typ)
    (NF : clNf Gamma M' A)
    : clNe Gamma (App_trm M M') A'
  | clNe_Con (c : L.(constants))
    : clNe Gamma (Con_trm c) (signature c)
with clNf (Gamma : ctx L) : trm L -> typ L -> Prop :=
  | clNf_Lam (x : name) (M : trm L) (A : typ L) (A' : typ L)
    (NF : clNf ((x, A) :: Gamma) M A')
    : clNf Gamma (Lam_trm x A M) (A -> A')%typ
  | clNf_expand (M : trm L) (M' : trm L) (A : typ L)
    (NE : clNe Gamma M A)
    (ALPHA : alpha_equiv (etaExpansion A M) M')
    : clNf Gamma M' A.

Lemma clNe_typNe (Gamma : ctx L) (M : trm L) (A : typ L)
  (NE : clNe Gamma M A)
  : typNe Gamma M A
with clNf_typNf (Gamma : ctx L) (M : trm L) (A : typ L)
  (NF : clNf Gamma M A)
  : typNf Gamma M A.
Proof.
  - destruct NE.
    + now apply typNe_Var.
    + eapply typNe_App with (ty := A).
      * now apply clNe_typNe.
      * now apply clNf_typNf.
    + now apply typNe_Con.
  - destruct NF.
    + apply typNf_Lam. now apply clNf_typNf.
    + eapply typNf_alpha; [ | exact ALPHA].
      apply etaExpansion_typNf. now apply clNe_typNe.
Qed.

Lemma typNe_clNe (Gamma : ctx L) (M : trm L) (A : typ L)
  (NE : typNe Gamma M A)
  : clNe Gamma M A
with typNf_clNf (Gamma : ctx L) (M : trm L) (A : typ L)
  (NF : typNf Gamma M A)
  : clNf Gamma M A.
Proof.
  - destruct NE.
    + now apply clNe_Var.
    + eapply clNe_App with (A := ty).
      * now apply typNe_clNe.
      * now apply typNf_clNf.
    + subst ty. apply clNe_Con.
  - destruct NF.
    + destruct ty.
      * eapply clNf_expand with (M := u); [now apply typNe_clNe | reflexivity].
      * simpl in ty_basic. lia.
    + apply clNf_Lam. now apply typNf_clNf.
Qed.

Corollary clNe_iff_typNe (Gamma : ctx L) (M : trm L) (A : typ L)
  : clNe Gamma M A <-> typNe Gamma M A.
Proof.
  split; [apply clNe_typNe | apply typNe_clNe].
Qed.

Corollary clNf_iff_typNf (Gamma : ctx L) (M : trm L) (A : typ L)
  : clNf Gamma M A <-> typNf Gamma M A.
Proof.
  split; [apply clNf_typNf | apply typNf_clNf].
Qed.

Corollary clNf_betaNf (Gamma : ctx L) (M : trm L) (A : typ L)
  (NF : clNf Gamma M A)
  : forall M' : trm L, ~ fullBetaOnce M M'.
Proof.
  apply typNf_betaNf with (Gamma := Gamma) (ty := A). now apply clNf_typNf.
Qed.

Corollary clNf_no_eta_expansion (Gamma : ctx L) (M : trm L) (A : typ L)
  (NF : clNf Gamma M A)
  : ~ exists M' : trm L, clNf Gamma M' A /\ etaOnce M' M.
Proof.
  intros (M' & NF' & STEP). eapply typNf_no_eta_expansion with (Gamma := Gamma) (A := A); [ | | exact STEP].
  - now apply clNf_typNf.
  - now apply clNf_typNf.
Qed.

End FRESH_NAMES.

Lemma etaExpansion_fresh_alpha (fresh_name : list name -> name) (fresh_name' : list name -> name) (Gamma : ctx L) (M : trm L) (A : typ L)
  (FRESH : forall xs : list name, ~ In (fresh_name xs) xs)
  (FRESH' : forall xs : list name, ~ In (fresh_name' xs) xs)
  (NE : typNe Gamma M A)
  : alpha_equiv (etaExpansion fresh_name A M) (etaExpansion fresh_name' A M).
Proof.
  rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := A).
  - obtain [T] with NE by typNe_Typing. eapply equality_transitive with (M' := M).
    + now apply etaExpansion_equality.
    + apply equality_symmetric. now apply etaExpansion_equality.
  - now apply etaExpansion_typNf.
  - now apply etaExpansion_typNf.
Qed.

End ETA_LONG.

Section EXECUTABLE_NORMALISATION.

Context {L : language}.

Definition semantic_normalise (Gamma : ctx L) (M : trm L) (A : typ L) (TYPING : Typing Gamma M A) : trm L :=
  sem_quote A (sem_denote (Typing_rebuild Gamma M A TYPING) (sem_reflected_env Gamma (fun x : name => x))) (S (un_name (Name.maxs (FVs M)))).

Lemma semantic_normalise_alpha (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : alpha_equiv (semantic_normalise Gamma M A TYPING) (NbE M TYPING).
Proof.
  unfold semantic_normalise.
  rewrite sem_denote_proof with (T' := TYPING).
  assert (EQ : sem_quote A (sem_denote TYPING (sem_reflected_env Gamma (fun x : name => x))) (S (un_name (Name.maxs (FVs M)))) = nf_rename (fun x : name => x) (S (un_name (Name.maxs (FVs M)))) (NbE M TYPING)).
  { rewrite <- sem_nf_normal with (NF := NbE_typNf Gamma M A TYPING) (T := NbE_preservesTyping Gamma M A TYPING) (rho := sem_reflected_env Gamma (fun x : name => x)) by now apply sem_reflected_env_related.
    apply sem_quote_rel. eapply sem_equality; [apply NbE_sound | apply sem_reflected_env_related].
  }
  rewrite EQ. apply nf_rename_alpha. intros x FREE.
  obtain FREE' with FREE by NbE_free. rewrite is_free_in_iff in FREE'.
  obtain BOUND with FREE' by Name.in_le_maxs. lia.
Qed.

(** Keep the NbE correctness witness opaque; the executable typing derivation
    below is reconstructed from the normalized term. *)
Lemma semantic_normalise_typing_inhabited (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : inhabited (Typing Gamma (semantic_normalise Gamma M A TYPING) A).
Proof.
  econs.
  eapply Typing_alpha with (M := NbE M TYPING); [apply NbE_preservesTyping | ].
  symmetry. apply semantic_normalise_alpha.
Qed.

Lemma semantic_normalise_typing (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : Typing Gamma (semantic_normalise Gamma M A TYPING) A.
Proof.
  apply Typing_retraction.
  apply semantic_normalise_typing_inhabited.
Defined.

Lemma semantic_normalise_normal (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : typNf Gamma (semantic_normalise Gamma M A TYPING) A.
Proof.
  eapply typNf_alpha with (M := NbE M TYPING); [apply NbE_typNf | ].
  symmetry. apply semantic_normalise_alpha.
Qed.

Lemma semantic_normalise_sound (Gamma : ctx L) (M : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ M = semantic_normalise Gamma M A TYPING ⦂ A.
Proof.
  eapply equality_transitive; [apply NbE_sound | ].
  apply alpha_equiv_equality; [apply NbE_preservesTyping | ].
  symmetry. apply semantic_normalise_alpha.
Qed.

Lemma semantic_normalise_complete (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : alpha_equiv (semantic_normalise Gamma M A TYPING) (semantic_normalise Gamma M' A TYPING').
Proof.
  transitivity (NbE M TYPING); [apply semantic_normalise_alpha | ].
  transitivity (NbE M' TYPING'); [now apply NbE_complete | ].
  symmetry. apply semantic_normalise_alpha.
Qed.

Corollary semantic_normalise_free (Gamma : ctx L) (M : trm L) (A : typ L) (x : name)
  (TYPING : Typing Gamma M A)
  (FREE : is_free_in x (semantic_normalise Gamma M A TYPING) = true)
  : is_free_in x M = true.
Proof.
  rewrite alpha_equiv_is_free_in with (M' := NbE M TYPING) in FREE by apply semantic_normalise_alpha.
  eapply NbE_free with (TYPING := TYPING). exact FREE.
Qed.

Theorem equality_iff_semantic_normalise_alpha (Gamma : ctx L) (M : trm L) (M' : trm L) (A : typ L)
  (TYPING : Typing Gamma M A)
  (TYPING' : Typing Gamma M' A)
  : Gamma ⊢ M = M' ⦂ A <-> alpha_equiv (semantic_normalise Gamma M A TYPING) (semantic_normalise Gamma M' A TYPING').
Proof.
  split.
  - apply semantic_normalise_complete.
  - intros ALPHA. eapply equality_transitive; [apply semantic_normalise_sound | ].
    eapply equality_transitive.
    + apply alpha_equiv_equality; [apply semantic_normalise_typing | exact ALPHA].
    + apply equality_symmetric. apply semantic_normalise_sound.
Qed.

End EXECUTABLE_NORMALISATION.

End ChurchStyleStlc1.
