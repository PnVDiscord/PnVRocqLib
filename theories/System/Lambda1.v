Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import Stdlib.Sorting.Permutation.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.Data.Vector.

Declare Scope typ_scope.
Delimit Scope typ_scope with typ.

Module StlcLang.

#[universes(template)]
Inductive typ (basic_types : Type) : Type :=
  | bty (B : basic_types)
  | arr (D : typ basic_types) (C : typ basic_types).

#[local]
Instance typ_hasEqDec (basic_types : Type)
  (bty_hasEqDec : hasEqDec basic_types)
  : hasEqDec (typ basic_types).
Proof.
  red in bty_hasEqDec |- *. decide equality.
Defined.

#[projections(primitive)]
Class language : Type@{Set_V} :=
  { basic_types : Set
  ; constants : Type@{Set_u}
  ; signature (c : constants) : typ basic_types
  ; basic_types_hasEqDec :: hasEqDec basic_types
  ; constants_hasEqDec :: hasEqDec constants
  }.

End StlcLang.

#[global] Bind Scope typ_scope with StlcLang.typ.
#[global] Notation "D -> C" := (@StlcLang.arr _ D C) : typ_scope.

Module ChurchStyleStlc.

Abbreviation language := StlcLang.language.
Abbreviation basic_types := StlcLang.basic_types.
Abbreviation constants := StlcLang.constants.
Abbreviation signature := StlcLang.signature.
Abbreviation bty := StlcLang.bty.

Definition typ (L : language) : Set :=
  StlcLang.typ L.(basic_types).

#[global] Bind Scope typ_scope with typ.

Definition mk_bty `{L : !language} : L.(basic_types) -> typ L :=
  bty L.(basic_types).

#[local] Open Scope name_scope.

Section STLC.

#[local] Hint Resolve Name.ne_pirrel : core.

#[local] Abbreviation bty := (StlcLang.bty _).

Context `{L : !language}.

#[local] Abbreviation typ := (typ L).

#[global]
Instance typ_hasEqDec
  : hasEqDec typ.
Proof.
  exact (StlcLang.typ_hasEqDec L.(basic_types) StlcLang.basic_types_hasEqDec).
Defined.

Definition arrows (As : list typ) (A : typ) : typ :=
  fold_right (fun A' : typ => fun A'' : typ => (A' -> A'')%typ) A As.

Inductive trm : Type@{Set_u} :=
  | Var_trm (x : name)
  | App_trm (e1 : trm) (e2 : trm)
  | Lam_trm (y : name) (ty : typ) (e1 : trm)
  | Con_trm (c : L.(constants)).

#[global]
Instance trm_hasEqDec
  : hasEqDec trm.
Proof.
  pose proof (name_hasEqDec) as HH1. rr in HH1.
  pose proof (typ_hasEqDec) as HH2. rr in HH2.
  pose proof (StlcLang.constants_hasEqDec) as HH3. rr in HH3.
  rr. decide equality.
Defined.

Fixpoint trm_height (M : trm) : nat :=
  match M with
  | Var_trm _ => 0
  | Con_trm _ => 1
  | App_trm M M' => S (max (trm_height M) (trm_height M'))
  | Lam_trm _ _ M => S (trm_height M)
  end.

Lemma trm_height_lt_ind (P : trm -> Type)
  (IND : forall M : trm, (forall M' : trm, trm_height M' < trm_height M -> P M') -> P M)
  : forall M : trm, P M.
Proof.
  intros M.
  pose proof (relation_on_image_liftsWellFounded Nat.lt trm_height lt_wf M) as H.
  revert M H.
  exact (
    fix go (e : trm) (H_Acc : Acc (binary_relation_on_image Nat.lt trm_height) e) {struct H_Acc} : P e :=
    match H_Acc with
    | @Acc_intro _ _ _ H_Acc_inv => IND e (fun e' : trm => fun LT : trm_height e' < trm_height e => go e' (H_Acc_inv e' LT))
    end
  ).
Defined.

Section FreeVariables.

Fixpoint FVs (e : trm) : list name :=
  match e with
  | Var_trm x => [x]
  | App_trm e1 e2 => FVs e1 ++ FVs e2
  | Lam_trm y ty e1 => L.remove name_hasEqDec y (FVs e1)
  | Con_trm c => []
  end.

End FreeVariables.

Section Substitution.

Definition subst : Type@{Set_u} :=
  name -> trm.

Definition nil_subst : subst :=
  Var_trm.

Definition cons_subst (x : name) (e : trm) (s : subst) : subst :=
  fun z : name => if B.decide (z = x) then e else s z.

Definition one_subst (x : name) (e : trm) : subst :=
  cons_subst x e nil_subst.

Definition chi (s : subst) (e : trm) : name :=
  Name.succ_name (Name.maxs (FVs e >>= fun x : name => FVs (s x))).

Fixpoint subst_trm (s : subst) (e : trm) : trm :=
  match e with
  | Var_trm x => s x
  | App_trm e1 e2 => App_trm (subst_trm s e1) (subst_trm s e2)
  | Lam_trm y ty e1 =>
    let z : name := chi s e in
    Lam_trm z ty (subst_trm (cons_subst y (Var_trm z) s) e1)
  | Con_trm c => Con_trm c
  end.

Lemma trm_height_subst_vars (M : trm) (s : subst)
  (VARS : forall x : name, exists x' : name, s x = Var_trm x')
  : trm_height (subst_trm s M) = trm_height M.
Proof.
  revert s VARS. induction M as [x | M IH M' IH' | x A M IH | c]; intros s VARS; simpl.
  - pose proof (VARS x) as (x' & EQ). rewrite EQ. reflexivity.
  - rewrite IH, IH' by exact VARS. reflexivity.
  - f_equal. apply IH. intros x'. unfold cons_subst. des_ifs. eexists. reflexivity.
  - reflexivity.
Qed.

Lemma trm_height_rename (M : trm) (x : name) (x' : name)
  : trm_height (subst_trm (one_subst x (Var_trm x')) M) = trm_height M.
Proof.
  apply trm_height_subst_vars. intros x''. unfold one_subst, cons_subst, nil_subst.
  des_ifs; eexists; reflexivity.
Qed.

End Substitution.

Section BASIC_THEORY1_ON_SYNTAX.

#[local] Open Scope program_scope.

Fixpoint is_free_in (x : name) (e : trm) : bool :=
  match e with
  | Var_trm x' => Prelude.eqb (hasEqDec := name_hasEqDec) x x'
  | App_trm e1 e2 => is_free_in x e1 || is_free_in x e2
  | Lam_trm x' ty e1 => negb (Prelude.eqb (hasEqDec := name_hasEqDec) x x') && is_free_in x e1
  | Con_trm c => false
  end.

#[local] Hint Rewrite @eqb_spec@{Set} : simplication_hints.
#[local] Hint Rewrite andb_true_iff : simplication_hints.
#[local] Hint Rewrite orb_true_iff : simplication_hints.
#[local] Hint Rewrite negb_true_iff : simplication_hints.
#[local] Hint Rewrite Name.maxs_app : simplication_hints.
#[local] Hint Rewrite @L.in_remove_iff@{Set} : simplication_hints.
#[local] Hint Rewrite @L.in_concat : simplication_hints.

Lemma is_free_in_iff x e
  : is_free_in x e = true <-> L.In x (FVs e).
Proof.
  split; intros H_free.
  - revert x e H_free; induction e; ss!.
  - revert x H_free; induction e; done!.
Qed.

#[local] Hint Rewrite <- is_free_in_iff : simplication_hints.

Lemma last_ivar_trm_gt z e
  (GT : un_name z > un_name (Name.maxs (FVs e)))
  : is_free_in z e = false.
Proof.
  enough (ENOUGH : ~ L.In z (FVs e)) by ss!.
  pose proof (Name.in_le_maxs (FVs e)) as claim1.
  intros CONTRA. apply claim1 in CONTRA. ss!.
Qed.

Lemma chi_not_free s e x
  (FREE : L.In x (FVs e))
  : is_free_in (chi s e) (s x) = false.
Proof.
  enough (ENOUGH : un_name (Name.maxs (FVs (s x))) < un_name (chi s e)) by now eapply last_ivar_trm_gt.
  unfold chi, "<". eapply Nat.le_lt_trans; [ | apply Name.succ_name_gt].
  eapply Name.maxs_subset. i; s!. exists (FVs (s x)). ss!. exists x; done!.
Qed.

Definition is_fresh_in_subst (x : name) (s : subst) (e : trm) : bool :=
  L.forallb (negb ∘ is_free_in x ∘ s) (FVs e).

Theorem chi_is_fresh_in_subst e s
  : is_fresh_in_subst (chi s e) s e = true.
Proof.
  unfold is_fresh_in_subst. rewrite forallb_forall. ii.
  unfold "∘". rewrite negb_true_iff. eapply chi_not_free. done!.
Qed.

Lemma chi_nil_subst e
  : is_free_in (chi nil_subst e) e = false.
Proof.
  pose proof (chi_is_fresh_in_subst e nil_subst) as claim1.
  unfold is_fresh_in_subst in claim1.
  rewrite <- not_true_iff_false. intros CONTRA. 
  rewrite forallb_forall in claim1. unfold "∘" in claim1. simpl in claim1.
  rewrite -> is_free_in_iff in CONTRA. apply claim1 in CONTRA. ss!.
Qed.

#[local] Hint Unfold compose : simplication_hints.
#[local] Hint Unfold one_subst : simplication_hints.
#[local] Hint Unfold cons_subst : simplication_hints.
#[local] Hint Unfold nil_subst : simplication_hints.

Theorem is_fresh_in_subst_iff e z s
  : is_fresh_in_subst z s e = true <-> is_free_in z (subst_trm s e) = false.
Proof.
  unfold is_fresh_in_subst; revert z s. induction e; simpl; ii; s!.
  - done!.
  - rewrite IHe1, IHe2. reflexivity.
  - split.
    + intros H_forallb.
      pose proof (B.decide (z = (chi s (Lam_trm y ty e)))) as [YES | NO]; [left; ss! | right].
      eapply IHe. rewrite L.forallb_forall. intros x x_in. s!. destruct (B.decide (x = y)) as [H_eq | H_ne].
      * subst y. ss!.
      * rewrite forallb_forall in H_forallb. rewrite <- negb_true_iff. eapply H_forallb. ss!.
    + intros [-> | NOT_FREE].
      * rewrite forallb_forall. intros x x_in. rewrite negb_true_iff. eapply chi_not_free. exact x_in.
      * rewrite <- IHe, forallb_forall in NOT_FREE. rewrite forallb_forall. intros x x_in.
        obtain [IN NE] with x_in by in_remove.
        obtain FREE with IN by NOT_FREE. unfold compose, cons_subst in FREE.
        destruct (B.decide (x = y)) as [EQ | NE']; [contradiction | exact FREE].
  - done!.
Qed.

Definition equiv_subst (s1 : subst) (s2 : subst) (e : trm) : Prop :=
  forall z : name, forall FREE : is_free_in z e = true, s1 z = s2 z.

Lemma chi_compat_equiv_subst s1 s2 e
  (EQUIV : equiv_subst s1 s2 e)
  : chi s1 e = chi s2 e.
Proof.
  red in EQUIV. unfold chi. f_equal. eapply Name.maxs_ext. i; ss!; exists x; ss!; exists x0; ss!.
Qed.

Lemma equiv_subst_implies_subst_same s1 s2 e
  (EQUIV : equiv_subst s1 s2 e)
  : subst_trm s1 e = subst_trm s2 e.
Proof.
  red in EQUIV. revert s1 s2 EQUIV. induction e; ii; s!.
  - eapply EQUIV. ss!.
  - f_equal; [eapply IHe1 | eapply IHe2]; ss!.
  - assert (claim1 : chi s1 (Lam_trm y ty e) = chi s2 (Lam_trm y ty e)) by now eapply chi_compat_equiv_subst.
    f_equal; [exact claim1 | ]. eapply IHe. intros z FREE. unfold cons_subst.
    destruct (B.decide (z = y)) as [EQ | NE].
    + now rewrite claim1.
    + apply EQUIV. change (is_free_in z (Lam_trm y ty e) = true).
      rewrite is_free_in_iff in FREE |- *. simpl. apply in_in_remove; assumption.
  - reflexivity.
Qed.

Definition subst_compose (s1 : subst) (s2 : subst) : subst :=
  fun z => subst_trm s2 (s1 z).

Lemma distr_compose_one (s1 : subst) (s2 : subst) (x : name) (x' : name) (e : trm) (z : name) (e' : trm)
  (FRESH : forallb (negb ∘ is_free_in x ∘ s1) (remove name_hasEqDec x' (FVs e')) = true)
  (FREE : is_free_in z e' = true)
  : cons_subst x' e (subst_compose s1 s2) z = subst_compose (cons_subst x' (Var_trm x) s1) (cons_subst x e s2) z.
Proof.
  unfold subst_compose, cons_subst. destruct (B.decide (z = x')) as [H_eq | H_ne].
  - subst z. simpl. destruct (B.decide (x = x)); [reflexivity | contradiction].
  - rewrite forallb_forall in FRESH. unfold "∘" in FRESH.
    assert (NOT_FREE : is_free_in x (s1 z) = false).
    { rewrite <- negb_true_iff. eapply FRESH. ss!. }
    eapply equiv_subst_implies_subst_same.
    intros z' FREE'. destruct (B.decide (z' = x)) as [EQ | NE]; [congruence | reflexivity].
Qed.

Definition free_in_wrt (x : name) (s : subst) (e : trm) : Prop :=
  exists y : name, is_free_in y e = true /\ is_free_in x (s y) = true.

Theorem free_in_wrt_iff e z s
  : free_in_wrt z s e <-> is_free_in z (subst_trm s e) = true.
Proof.
  rewrite <- not_false_iff_true, <- is_fresh_in_subst_iff, not_true_iff_false.
  unfold free_in_wrt, is_fresh_in_subst. rewrite L.forallb_spec. unfold compose. simpl.
  split; intros (x & FREE & FREE'); exists x; split.
  - now rewrite is_free_in_iff in FREE.
  - now rewrite negb_false_iff.
  - now rewrite is_free_in_iff.
  - now rewrite negb_false_iff in FREE'.
Qed.

Lemma chi_frm_ext s1 s2 e1 e2
  (EQUIV : forall z, free_in_wrt z s1 e1 <-> free_in_wrt z s2 e2)
  : chi s1 e1 = chi s2 e2.
Proof.
  assert (claim : forall z, In z (flat_map (FVs ∘ s1) (FVs e1)) <-> In z (flat_map (FVs ∘ s2) (FVs e2))).
  { unfold free_in_wrt in EQUIV. intros z. do 2 rewrite in_flat_map.
    split; intros [x [H_IN1 H_IN2]]; s!.
    - assert (claim1 : exists y, is_free_in y e1 = true /\ is_free_in z (s1 y) = true) by done!.
      apply EQUIV in claim1. destruct claim1 as [y [FREE FREE']]. rewrite -> is_free_in_iff in FREE. rewrite -> is_free_in_iff in FREE'. exists y. done!.
    - assert (claim2 : exists y, is_free_in y e2 = true /\ is_free_in z (s2 y) = true) by done!.
      apply EQUIV in claim2. destruct claim2 as [y [FREE FREE']]. rewrite -> is_free_in_iff in FREE. rewrite -> is_free_in_iff in FREE'. exists y. done!.
  }
  apply Name.maxs_ext in claim. unfold chi. f_equal.
  assert (ENOUGH : forall xs : list name, forall f : name -> list name, Name.maxs (xs >>= f) = Name.maxs (List.flat_map f xs)).
  { induction xs; simpl; i; eauto. eapply un_name_inj. rewrite Name.maxs_app; ss!. }
  do 2 rewrite <- ENOUGH in claim. done!.
Qed.

#[local] Hint Unfold subst_compose : simplication_hints.

Theorem subst_compose_spec e s s'
  : subst_trm (subst_compose s s') e = subst_trm s' (subst_trm s e).
Proof.
  revert s s'. induction e; simpl; i.
  - done!.
  - done!.
  - enough (ENOUGH : chi s' (subst_trm s (Lam_trm y ty e)) = chi (subst_compose s s') (Lam_trm y ty e)).
    { revert ENOUGH.
      set (x := chi s (Lam_trm y ty e)).
      set (z := chi (subst_compose s s') (Lam_trm y ty e)).
      set (w := chi s' (Lam_trm x ty (subst_trm (cons_subst y (Var_trm x) s) e))).
      i. rewrite <- IHe. assert (EQ : z = w) by done. subst z. f_equal; trivial.
      eapply equiv_subst_implies_subst_same. red. ii.
      rewrite <- distr_compose_one with (e' := e).
      - now rewrite EQ.
      - change (is_fresh_in_subst x s (Lam_trm y ty e) = true). eapply chi_is_fresh_in_subst.
      - done.
    }
    eapply chi_frm_ext. intros z. split.
    + simpl. unfold free_in_wrt. intros [x [FREE FREE']]. simpl in FREE.
      rewrite andb_true_iff in FREE. rewrite negb_true_iff in FREE. rewrite eqb_spec in FREE.
      destruct FREE as [NE FREE]. rewrite <- free_in_wrt_iff in FREE. unfold free_in_wrt in FREE.
      destruct FREE as [w [FREE1 FREE2]]. unfold cons_subst in FREE2. destruct (B.decide (w = y)) as [w_eq_y | w_ne_y].
      * unfold is_free_in in FREE2. subst w. exists x. done!.
      * exists w. split.
        { simpl. rewrite andb_true_iff, negb_true_iff, eqb_neq. split; assumption. }
        { unfold subst_compose. rewrite <- free_in_wrt_iff. exists x. split; assumption. }
    + intros [x [FREE FREE']]. s!. destruct FREE as [NE FREE].
      rewrite <- free_in_wrt_iff in FREE'. destruct FREE' as [u [FREE' FREE'']]. exists u. split.
      * change (is_free_in u (subst_trm s (Lam_trm y ty e)) = true). rewrite <- free_in_wrt_iff with (z := u).
        exists x. split.
        { simpl. rewrite andb_true_iff, negb_true_iff, eqb_neq. split; assumption. }
        { exact FREE'. }
      * exact FREE''.
  - done!.
Qed.

Lemma subst_cons_lemma_aux1 N M gamma x y ty
  (x_EQ : x = chi gamma (Lam_trm y ty M))
  : subst_trm nil_subst (subst_trm (one_subst x N) (subst_trm (cons_subst y (Var_trm x) gamma) M)) = subst_trm nil_subst (subst_trm (cons_subst y N gamma) M).
Proof.
  repeat rewrite <- subst_compose_spec. eapply equiv_subst_implies_subst_same.
  red; i. set (iota := nil_subst). s!. destruct (B.decide (_ = _)) as [EQ1 | NE1]; s!.
  - destruct (B.decide (_ = _)) as [EQ2 | NE2]; ss!.
  - eapply equiv_subst_implies_subst_same. red; intros u FREE'. s!.
    destruct (B.decide (u = x)) as [EQ3 | NE3]; trivial. subst u x.
    assert (claim1 : is_free_in z (Lam_trm y ty M) = true) by ss!.
    pose proof (chi_is_fresh_in_subst (Lam_trm y ty M) gamma) as claim2.
    set (u := chi gamma (Lam_trm y ty M)) in *. unfold is_fresh_in_subst in claim2.
    rewrite L.forallb_forall in claim2. rewrite -> is_free_in_iff in claim1.
    pose proof (claim2 z claim1) as claim3. ss!.
Qed.

End BASIC_THEORY1_ON_SYNTAX.

Section TypingRule.

Definition ctx : Set :=
  list (name * typ).

Definition lams (Psi : ctx) (M : trm) : trm :=
  fold_right (fun p : name * typ => Lam_trm (fst p) (snd p)) M Psi.

Section LOOKUP.

Inductive Lookup (x : name) (ty : typ) : ctx -> Set :=
  | Lookup_Z Gamma x' ty'
    (x_eq : x = x')
    (ty_eq : ty = ty')
    : Lookup x ty ((x', ty') :: Gamma)
  | Lookup_S Gamma x' ty'
    (x_ne : x ≠ x')
    (LOOKUP : Lookup x ty Gamma)
    : Lookup x ty ((x', ty') :: Gamma)
  where "Gamma '∋' x '⦂' A" := (Lookup x A Gamma).

Lemma Lookup_nil {x} {ty} (Phi : Lookup x ty [] -> Type)
  : forall LOOKUP, Phi LOOKUP.
Proof.
  intros LOOKUP.
  refine (
    match LOOKUP as LOOKUP in Lookup _ _ Gamma return (match Gamma as Gamma return Lookup x ty Gamma -> Type with [] => Phi | (x', ty') :: Gamma' => fun _ => unit end) LOOKUP with
    | Lookup_Z _ _ _ x' ty' x_eq ty_eq => _
    | Lookup_S _ _ _ x' ty' x_ne LOOKUP => _
    end
  ).
  - exact tt.
  - exact tt.
Defined.

Lemma Lookup_cons {x} {ty} {Gamma} {x'} {ty'} (Phi : Lookup x ty ((x', ty') :: Gamma) -> Type)
  (Phi_Z : forall x_eq : x = x', forall ty_eq : ty = ty', Phi (Lookup_Z x ty Gamma x' ty' x_eq ty_eq))
  (Phi_S : forall x_ne : x ≠ x', forall LOOKUP : Lookup x ty Gamma, Phi (Lookup_S x ty Gamma x' ty' x_ne LOOKUP))
  : forall LOOKUP, Phi LOOKUP.
Proof.
  intros LOOKUP. revert Phi Phi_Z Phi_S.
  refine (
    match LOOKUP as LOOKUP in Lookup _ _ Gamma return (match Gamma as Gamma return Lookup x ty Gamma -> Type with [] => fun _ => unit | (x', ty') :: Gamma' => fun LOOKUP => forall Phi, forall Phi_Z, forall Phi_S, Phi LOOKUP end) LOOKUP with
    | Lookup_Z _ _ _ x' ty' x_eq ty_eq => _
    | Lookup_S _ _ _ x' ty' x_ne LOOKUP => _
    end
  ).
  - intros. exact (Phi_Z x_eq ty_eq).
  - intros. exact (Phi_S x_ne LOOKUP).
Defined.

Fixpoint infer_lookup (Gamma : ctx) (x : name) {struct Gamma}
  : option { A : typ & unit -> Lookup x A Gamma }.
Proof.
  destruct Gamma as [ | [x' A'] Gamma]; [exact None | ].
  destruct (name_hasEqDec x x') as [EQ | NE].
  - refine (Some (@existT _ _ A' _)). intros _. econs 1; [exact EQ | reflexivity].
  - destruct (infer_lookup Gamma x) as [[A T] | ]; [ | exact None].
    refine (Some (@existT _ _ A _)). intros _. econs 2.
    + rewrite Name.ne_iff. exact NE.
    + exact (T tt).
Defined.

Lemma infer_lookup_type (Gamma : ctx) (x : name)
  : option_map (@projT1 _ _) (infer_lookup Gamma x) = L.lookup x Gamma.
Proof.
  induction Gamma as [ | [x' A'] Gamma IH]; simpl; [reflexivity | ].
  destruct (name_hasEqDec x x') as [EQ | NE]; simpl; [reflexivity | ].
  destruct (infer_lookup Gamma x) as [[A T] | ]; simpl in *; exact IH.
Qed.

Lemma Lookup_from_lookup_eq (Gamma : ctx)
  : forall x : name, forall ty : typ, Some ty = L.lookup (EQ_DEC := name_hasEqDec) x Gamma -> Lookup x ty Gamma.
Proof.
  intros x ty E. rewrite <- infer_lookup_type in E.
  destruct (infer_lookup Gamma x) as [[ty' T] | ]; simpl in E; [ | discriminate].
  destruct (typ_hasEqDec ty' ty) as [EQ | NE].
  - subst ty'. exact (T tt).
  - exfalso. injection E as EQ. congruence.
Defined.

Theorem Lookup_iff x ty Gamma
  : inhabited (Lookup x ty Gamma) <-> L.lookup (EQ_DEC := name_hasEqDec) x Gamma = Some ty.
Proof.
  split.
  - intros [X]. induction X; simpl; destruct (B.decide (x = x')) as [EQ | NE]; try congruence.
    rewrite Name.ne_iff in x_ne. contradiction.
  - intros E. econs. now eapply Lookup_from_lookup_eq.
Qed.

Fixpoint LookupProp (x : name) (ty : typ) (Gamma : ctx) {struct Gamma} : Prop :=
  match Gamma with
  | [] => False
  | (x', ty') :: Gamma' => if B.decide (x = x') then ty = ty' else LookupProp x ty Gamma'
  end.

Lemma Lookup_to_LookupProp x ty Gamma
  (LOOKUP : Lookup x ty Gamma)
  : LookupProp x ty Gamma.
Proof.
  induction LOOKUP; simpl; destruct (B.decide (_ = _)) as [EQ | NE]; eauto.
  - contradiction.
  - rewrite Name.ne_iff in x_ne. contradiction.
Defined.

Lemma LookupProp_to_Lookup x ty Gamma
  (LOOKUP : LookupProp x ty Gamma)
  : Lookup x ty Gamma.
Proof.
  induction Gamma as [ | [x' ty'] Gamma IH]; simpl in *.
  - exact (False_rec _ LOOKUP).
  - destruct (B.decide (x = x')) as [EQ | NE].
    + econs 1; eassumption.
    + econs 2; [rewrite <- Name.ne_iff in NE; eassumption | exact (IH LOOKUP)].
Defined.

Lemma LookupProp_Lookup_LookupProp x ty Gamma
  (X : Lookup x ty Gamma)
  : LookupProp_to_Lookup x ty Gamma (Lookup_to_LookupProp x ty Gamma X) = X.
Proof.
  induction X; simpl.
  - destruct (B.decide (x = x')) as [EQ | NE].
    + f_equal. eapply eq_pirrel_fromEqDec.
    + contradiction.
  - destruct (B.decide (x = x')) as [EQ | NE].
    + pose proof (COPY := x_ne). rewrite -> Name.ne_iff in COPY. contradiction.
    + f_equal; try eapply Name.ne_pirrel. congruence.
Qed.

Lemma Lookup_unique x ty ty' Gamma
  (LOOKUP : Lookup x ty Gamma)
  (LOOKUP' : Lookup x ty' Gamma)
  : ty = ty'.
Proof.
  revert LOOKUP'; induction LOOKUP; eapply Lookup_cons; intros.
  - congruence.
  - pose proof (COPY := x_ne). rewrite -> Name.ne_iff in COPY. contradiction.
  - pose proof (COPY := x_ne). rewrite -> Name.ne_iff in COPY. contradiction.
  - eauto.
Qed.

Lemma LookupProp_pirrel x ty Gamma
  (LOOKUP : LookupProp x ty Gamma)
  (LOOKUP' : LookupProp x ty Gamma)
  : LOOKUP = LOOKUP'.
Proof.
  revert LOOKUP LOOKUP'; induction Gamma as [ | [x' ty'] Gamma IH]; simpl; intros.
  - tauto.
  - destruct (B.decide (x = x')) as [EQ | NE].
    + eapply eq_pirrel_fromEqDec.
    + eapply IH.
Qed.

#[global, program]
Instance Lookup_retracts x ty Gamma : B.retracts (Lookup x ty Gamma) (LookupProp x ty Gamma) :=
  { section := Lookup_to_LookupProp x ty Gamma
  ; retraction := LookupProp_to_Lookup x ty Gamma
  ; retraction_section := LookupProp_Lookup_LookupProp x ty Gamma
  }.
Next Obligation.
  eapply LookupProp_pirrel.
Qed.

Lemma Lookup_proof_unique x ty Gamma
  (LOOKUP : Lookup x ty Gamma)
  (LOOKUP' : Lookup x ty Gamma)
  : LOOKUP = LOOKUP'.
Proof.
  revert LOOKUP'; induction LOOKUP; eapply Lookup_cons; intros.
  - f_equal; eapply eq_pirrel_fromEqDec.
  - pose proof (COPY := x_ne). rewrite -> Name.ne_iff in COPY. contradiction.
  - pose proof (COPY := x_ne). rewrite -> Name.ne_iff in COPY. contradiction.
  - f_equal; eauto.
Qed.

End LOOKUP.

Inductive Typing (Gamma : ctx) : trm -> typ -> Type@{Set_u} :=
  | Var_typ (x : name) (ty : typ)
    (LOOKUP : Lookup x ty Gamma)
    : Gamma ⊢ Var_trm x ⦂ ty
  | App_typ (e1 : trm) (e2 : trm) (ty1 : typ) (ty2 : typ)
    (TYPING1 : Gamma ⊢ e1 ⦂ (ty1 -> ty2)%typ)
    (TYPING2 : Gamma ⊢ e2 ⦂ ty1)
    : Gamma ⊢ (App_trm e1 e2) ⦂ ty2
  | Lam_typ (y : name) (e1 : trm) (ty1 : typ) (ty2 : typ)
    (TYPING1 : (y, ty1) :: Gamma ⊢ e1 ⦂ ty2)
    : Gamma ⊢ Lam_trm y ty1 e1 ⦂ (ty1 -> ty2)%typ
  | Con_typ (c : L.(constants))
    : Gamma ⊢ Con_trm c ⦂ signature c
  where "Gamma '⊢' M '⦂' A" := (Typing Gamma M A) : type_scope.

Definition Typing_code (Gamma : ctx) (e : trm) (ty : typ) : Type@{Set_u} :=
  match e with
  | Var_trm x => Lookup x ty Gamma
  | App_trm e1 e2 => { ty1 : typ & (Typing Gamma e1 (ty1 -> ty)%typ * Typing Gamma e2 ty1)%type }
  | Lam_trm y ty1 e1 => { ty2 : typ & (Typing ((y, ty1) :: Gamma) e1 ty2 * B.Prop_to_Set (ty = (ty1 -> ty2)%typ))%type }
  | Con_trm c => B.Prop_to_Set (ty = signature c)
  end.

Definition Typing_encode {Gamma} {e} {ty} (TYPING : Typing Gamma e ty) : Typing_code Gamma e ty :=
  match TYPING with
  | Var_typ _ x ty LOOKUP => LOOKUP
  | App_typ _ e1 e2 ty1 ty2 TYPING1 TYPING2 => @existT _ _ ty1 (TYPING1, TYPING2)
  | Lam_typ _ y e1 ty1 ty2 TYPING1 => @existT _ _ ty2 (TYPING1, eq_refl)
  | Con_typ _ c => eq_refl
  end.

Lemma Typing_decode {Gamma} {e} {ty}
  (TYPING : Typing_code Gamma e ty)
  : Typing Gamma e ty.
Proof.
  destruct e; simpl in *.
  - econs 1; eassumption.
  - destruct TYPING as [ty1 [TYPING1 TYPING2]]. econs 2; eassumption.
  - destruct TYPING as [ty2 [TYPING1 EQ]]. red in EQ. subst ty. econs 3; eassumption.
  - red in TYPING. subst ty. econs 4.
Defined.

Lemma Typing_encode_decode Gamma e ty
  (TYPING : Typing_code Gamma e ty)
  : (Typing_encode (Typing_decode TYPING)) = TYPING.
Proof.
  destruct e; simpl in *.
  - reflexivity.
  - destruct TYPING as [ty1 [TYPING1 TYPING2]]. reflexivity.
  - destruct TYPING as [ty1 [TYPING EQ]]. red in EQ. subst ty. reflexivity.
  - red in TYPING. subst ty. reflexivity.
Qed.

Lemma Typing_decode_encode Gamma e ty
  (TYPING : Typing Gamma e ty)
  : (Typing_decode (Typing_encode TYPING)) = TYPING.
Proof.
  destruct TYPING; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma Typing_unique Gamma e ty ty'
  (TYPING : Typing Gamma e ty)
  (TYPING' : Typing Gamma e ty')
  : ty = ty'.
Proof.
  revert ty' TYPING'. induction TYPING; simpl; intros ty'.
  - intros TYPING'. inversion TYPING'. subst. eapply Lookup_unique; eauto.
  - intros TYPING'. inversion TYPING'. subst.
    obtain EQ with TYPING0 by IHTYPING1. congruence.
  - intros TYPING'. inversion TYPING'. subst.
    f_equal. eapply IHTYPING; eauto.
  - intros TYPING'. inversion TYPING'. congruence.
Qed.

Lemma Typing_proof_unique Gamma e ty
  (TYPING : Typing Gamma e ty)
  (TYPING' : Typing Gamma e ty)
  : TYPING = TYPING'.
Proof.
  revert TYPING'. induction TYPING; simpl.
  - intros TYPING'. rewrite <- Typing_decode_encode.
    remember (Typing_encode TYPING') as code eqn: E.
    apply f_equal with (f := Typing_decode) in E.
    rewrite Typing_decode_encode in E. simpl in *.
    f_equal. eapply Lookup_proof_unique.
  - intros TYPING'. rewrite <- Typing_decode_encode.
    remember (Typing_encode TYPING') as code eqn: E.
    apply f_equal with (f := Typing_decode) in E.
    rewrite Typing_decode_encode in E. simpl in *.
    f_equal. destruct code as [ty1' [TYPING1' TYPING2']].
    assert (ty1 = ty1') as EQ.
    { eapply Typing_unique; eauto. }
    subst ty1'. f_equal; eauto.
  - intros TYPING'. rewrite <- Typing_decode_encode.
    remember (Typing_encode TYPING') as code eqn: E.
    apply f_equal with (f := Typing_decode) in E.
    rewrite Typing_decode_encode in E. simpl in *.
    f_equal. destruct code as [ty1' [TYPING1' EQ']].
    assert (ty1' = ty2) as EQ'' by congruence.
    subst ty2.
    rewrite eq_pirrel_fromEqDec with (EQ1 := EQ') (EQ2 := eq_refl).
    cbv. f_equal; eauto.
  - intros TYPING'. rewrite <- Typing_decode_encode.
    remember (Typing_encode TYPING') as code eqn: E.
    apply f_equal with (f := Typing_decode) in E.
    rewrite Typing_decode_encode in E. simpl in *.
    rewrite eq_pirrel_fromEqDec with (EQ1 := code) (EQ2 := eq_refl).
    reflexivity.
Qed.

(** Infer each subterm once and retain its derivation as a thunk. Reading only
    the inferred type does not construct the typing evidence. *)
Fixpoint infer_typing (Gamma : ctx) (M : trm) {struct M}
  : option { A : typ & unit -> Typing Gamma M A }.
Proof.
  destruct M as [x | M M' | x A M | c].
  - destruct (infer_lookup Gamma x) as [[A T] | ]; [ | exact None].
    refine (Some (@existT _ _ A _)). intros _. econs 1. exact (T tt).
  - destruct (infer_typing Gamma M) as [[A T] | ]; [ | exact None].
    destruct A as [b | A A'']; [exact None | ].
    destruct (infer_typing Gamma M') as [[A' T'] | ]; [ | exact None].
    destruct (typ_hasEqDec A A') as [EQ | NE]; [ | exact None].
    subst A'. refine (Some (@existT _ _ A'' _)). intros _.
    econs 2; [exact (T tt) | exact (T' tt)].
  - destruct (infer_typing ((x, A) :: Gamma) M) as [[A' T] | ]; [ | exact None].
    refine (Some (@existT _ _ (A -> A')%typ _)). intros _.
    econs 3. exact (T tt).
  - refine (Some (@existT _ _ (signature c) _)). intros _. econs 4.
Defined.

Definition TypeInfer (Gamma : ctx) (e : trm) : option typ :=
  option_map (@projT1 _ _) (infer_typing Gamma e).

Corollary TypeInfer_Var (Gamma : ctx) (x : name)
  : TypeInfer Gamma (Var_trm x) = L.lookup x Gamma.
Proof.
  unfold TypeInfer. simpl. rewrite <- infer_lookup_type.
  destruct (infer_lookup Gamma x) as [[A T] | ]; reflexivity.
Qed.

Lemma TypeInfer_App (Gamma : ctx) (M : trm) (M' : trm)
  : TypeInfer Gamma (App_trm M M') = match TypeInfer Gamma M, TypeInfer Gamma M' with Some (A -> A')%typ, Some A'' => if eqb (hasEqDec := typ_hasEqDec) A A'' then Some A' else None | _, _ => None end.
Proof.
  unfold TypeInfer. simpl.
  destruct (infer_typing Gamma M) as [[[b | A A'] T] | ]; simpl; try reflexivity.
  destruct (infer_typing Gamma M') as [[A'' T'] | ]; simpl; [ | reflexivity].
  unfold eqb. destruct (typ_hasEqDec A A'') as [EQ | NE]; [subst A'' | ]; reflexivity.
Qed.

Corollary TypeInfer_Lam (Gamma : ctx) (x : name) (A : typ) (M : trm)
  : TypeInfer Gamma (Lam_trm x A M) = option_map (fun A' : typ => (A -> A')%typ) (TypeInfer ((x, A) :: Gamma) M).
Proof.
  unfold TypeInfer. simpl. destruct (infer_typing ((x, A) :: Gamma) M) as [[A' T] | ]; reflexivity.
Qed.

Corollary TypeInfer_Con (Gamma : ctx) (c : L.(constants))
  : TypeInfer Gamma (Con_trm c) = Some (signature c).
Proof.
  reflexivity.
Qed.

Lemma TypeInfer_eq_Some_intro (Gamma : ctx) (e : trm) (ty : typ)
  (TYPING : Typing Gamma e ty)
  : TypeInfer Gamma e = Some ty.
Proof.
  induction TYPING.
  - rewrite TypeInfer_Var, <- Lookup_iff. econs; eassumption.
  - rewrite TypeInfer_App, IHTYPING1, IHTYPING2. unfold eqb.
    destruct (B.decide (_ = _)) as [EQ | NE]; [reflexivity | contradiction].
  - rewrite TypeInfer_Lam, IHTYPING. reflexivity.
  - apply TypeInfer_Con.
Defined.

Lemma TypeInfer_eq_Some_elim
  : forall e : trm, forall Gamma : ctx, forall ty : typ, Some ty = TypeInfer Gamma e -> Typing Gamma e ty.
Proof.
  intros e Gamma ty E. unfold TypeInfer in E.
  destruct (infer_typing Gamma e) as [[ty' T] | ]; [ | discriminate]. simpl in E.
  destruct (typ_hasEqDec ty' ty) as [EQ | NE].
  - subst ty'. exact (T tt).
  - exfalso. injection E as EQ. congruence.
Defined.

Lemma Typing_retraction (Gamma : ctx) (e : trm) (ty : typ)
  (TYPING : inhabited (Typing Gamma e ty))
  : Typing Gamma e ty.
Proof.
  destruct (infer_typing Gamma e) as [[ty' T] | ] eqn: TYPE.
  - destruct (typ_hasEqDec ty' ty) as [EQ | NE].
    + subst ty'. exact (T tt).
    + exfalso. destruct TYPING as [TYPING].
      obtain EQ with TYPING by TypeInfer_eq_Some_intro.
      unfold TypeInfer in EQ. rewrite TYPE in EQ. simpl in EQ.
      injection EQ as EQ. contradiction.
  - exfalso. destruct TYPING as [TYPING].
    obtain EQ with TYPING by TypeInfer_eq_Some_intro.
    unfold TypeInfer in EQ. rewrite TYPE in EQ. discriminate.
Defined.

(** Reconstruct the computational derivation from the term. The supplied
    derivation is consulted only in impossible type-checking branches. *)
Definition Typing_rebuild (Gamma : ctx) (e : trm) (ty : typ) (TYPING : Typing Gamma e ty) : Typing Gamma e ty :=
  Typing_retraction Gamma e ty (inhabits TYPING).

#[global, program]
Instance Typing_retracts Gamma e ty : B.retracts (Typing Gamma e ty) (inhabited (Typing Gamma e ty)) :=
  { section := @inhabits (Typing Gamma e ty)
  ; retraction := Typing_retraction Gamma e ty
  }.
Next Obligation.
  eapply Typing_proof_unique.
Qed.
Next Obligation.
  destruct H. f_equal. eapply Typing_proof_unique.
Qed.

Inductive equality (Gamma : ctx) : trm -> trm -> typ -> Prop :=
  | equality_refl A M
    (TYPING : Gamma ⊢ M ⦂ A)
    : Gamma ⊢ M = M ⦂ A
  | equality_sym A M M'
    (TYPING : Gamma ⊢ M ⦂ A)
    (TYPING' : Gamma ⊢ M' ⦂ A)
    (EQUAL : Gamma ⊢ M = M' ⦂ A)
    : Gamma ⊢ M' = M ⦂ A
  | equality_trans A M M' M''
    (TYPING : Gamma ⊢ M ⦂ A)
    (TYPING' : Gamma ⊢ M' ⦂ A)
    (TYPING'' : Gamma ⊢ M'' ⦂ A)
    (EQUAL1 : Gamma ⊢ M = M' ⦂ A)
    (EQUAL2 : Gamma ⊢ M' = M'' ⦂ A)
    : Gamma ⊢ M = M'' ⦂ A
  | equality_App A B M M' N N'
    (EQUAL1 : Gamma ⊢ M = M' ⦂ (A -> B)%typ)
    (EQUAL2 : Gamma ⊢ N = N' ⦂ A)
    : Gamma ⊢ App_trm M N = App_trm M' N' ⦂ B
  | equality_Lam A B x y y' M M'
    (NOT_FV1 : is_free_in x (Lam_trm y A M) = false)
    (NOT_FV2 : is_free_in x (Lam_trm y' A M') = false)
    (EQUAL1 : (x, A) :: Gamma ⊢ subst_trm (one_subst y (Var_trm x)) M = subst_trm (one_subst y' (Var_trm x)) M' ⦂ B)
    : Gamma ⊢ Lam_trm y A M = Lam_trm y' A M' ⦂ (A -> B)%typ
  | equality_beta A B x M N
    (TYPING : (x, A) :: Gamma ⊢ M ⦂ B)
    (TYPING' : Gamma ⊢ N ⦂ A)
    : Gamma ⊢ App_trm (Lam_trm x A M) N = subst_trm (one_subst x N) M ⦂ B
  | equality_eta A B x M
    (NOT_FV : is_free_in x M = false)
    (TYPING : Gamma ⊢ M ⦂ (A -> B)%typ)
    : Gamma ⊢ Lam_trm x A (App_trm M (Var_trm x)) = M ⦂ (A -> B)%typ
  where "Gamma '⊢' M '=' N '⦂' A" := (equality Gamma M N A).

End TypingRule.

Section AUX1.

Fixpoint typ_height (ty : typ) : nat :=
  match ty with
  | bty b => 0
  | (ty1 -> ty2)%typ => 1 + max (typ_height ty1) (typ_height ty2)
  end.

Definition le_ctx (Gamma : ctx) (Delta : ctx) : Set :=
  forall x, forall ty, Lookup x ty Gamma -> Lookup x ty Delta.

Lemma Typing_weakening {Gamma : ctx} {Delta : ctx} {e : trm} {ty : typ}
  (TYPING : Typing Gamma e ty)
  (LE : le_ctx Gamma Delta)
  : Typing Delta e ty.
Proof.
  revert Delta LE. induction TYPING; simpl; intros.
  - econs 1. eapply LE. exact LOOKUP.
  - econs 2; eauto.
  - econs 3; eapply IHTYPING. intros x ty LOOKUP. pattern LOOKUP. revert LOOKUP. eapply Lookup_cons.
    + intros x_EQ ty_EQ. subst x ty. econs 1; reflexivity.
    + intros x_NE LOOKUP. econs 2; eauto.
  - econs 4.
Defined.

Definition alpha_equiv (M : trm) (N : trm) : Prop :=
  subst_trm nil_subst M = subst_trm nil_subst N.

#[local] Infix "≡ₐ" := alpha_equiv.

#[global]
Instance alpha_equiv_Reflexive
  : Reflexive alpha_equiv.
Proof.
  intros e. reflexivity.
Qed.

#[global]
Instance alpha_equiv_Symmetric
  : Symmetric alpha_equiv.
Proof.
  intros e1 e2 ALPHA. red in ALPHA |- *. symmetry. exact ALPHA.
Qed.

#[global]
Instance alpha_equiv_Transitive
  : Transitive alpha_equiv.
Proof.
  intros e1 e2 e3 ALPHA1 ALPHA2. red in ALPHA1, ALPHA2 |- *. congruence.
Qed.

#[global]
Instance alpha_equiv_Equivalence
  : Equivalence alpha_equiv.
Proof.
  split; [exact alpha_equiv_Reflexive | exact alpha_equiv_Symmetric | exact alpha_equiv_Transitive].
Defined.

Lemma alpha_equiv_subst_ext s1 s2 M
  (EQUIV : forall z, is_free_in z M = true -> s1 z ≡ₐ s2 z)
  : subst_trm s1 M ≡ₐ subst_trm s2 M.
Proof.
  red. do 2 rewrite <- subst_compose_spec.
  eapply equiv_subst_implies_subst_same. intros z FREE.
  unfold subst_compose. eapply EQUIV. exact FREE.
Qed.

Lemma alpha_equiv_subst_cons_compose x s N M
  : subst_trm (cons_subst x (subst_trm s N) s) M ≡ₐ subst_trm s (subst_trm (one_subst x N) M).
Proof.
  transitivity (subst_trm (subst_compose (one_subst x N) s) M).
  - eapply alpha_equiv_subst_ext. intros z FREE.
    unfold subst_compose, one_subst, cons_subst.
    destruct (B.decide (z = x)) as [EQ | NE].
    + subst z. reflexivity.
    + cbn. reflexivity.
  - red. rewrite subst_compose_spec. reflexivity.
Qed.

Lemma alpha_equiv_one_subst z N N' M
  (ALPHA : N ≡ₐ N')
  : subst_trm (one_subst z N) M ≡ₐ subst_trm (one_subst z N') M.
Proof.
  red. repeat rewrite <- subst_compose_spec.
  eapply equiv_subst_implies_subst_same. intros u FREE.
  unfold subst_compose, one_subst, cons_subst, nil_subst.
  destruct (B.decide (u = z)) as [EQ | NE].
  - subst u. exact ALPHA.
  - reflexivity.
Qed.

#[local] Opaque chi.

Lemma alpha_equiv_beta_contract x x' ty M M' N N'
  (ALPHA_LAM : Lam_trm x ty M ≡ₐ Lam_trm x' ty M')
  (ALPHA_ARG : N ≡ₐ N')
  : subst_trm (one_subst x N) M ≡ₐ subst_trm (one_subst x' N') M'.
Proof.
  red in ALPHA_LAM, ALPHA_ARG |- *. cbn -[chi] in ALPHA_LAM.
  pose proof (subst_cons_lemma_aux1 N M nil_subst (chi nil_subst (Lam_trm x ty M)) x ty eq_refl) as EQ1.
  pose proof (subst_cons_lemma_aux1 N' M' nil_subst (chi nil_subst (Lam_trm x' ty M')) x' ty eq_refl) as EQ2.
  unfold one_subst. rewrite <- EQ1. rewrite <- EQ2.
  assert (H_chi : chi nil_subst (Lam_trm x ty M) = chi nil_subst (Lam_trm x' ty M')).
  { destruct (chi nil_subst (Lam_trm x ty M)) as [n1], (chi nil_subst (Lam_trm x' ty M')) as [n2]. now inversion ALPHA_LAM; subst. }
  assert (H_body : subst_trm (cons_subst x (Var_trm (chi nil_subst (Lam_trm x ty M))) nil_subst) M = subst_trm (cons_subst x' (Var_trm (chi nil_subst (Lam_trm x' ty M'))) nil_subst) M').
  { now inversion ALPHA_LAM. }
  rewrite <- H_body. rewrite <- H_chi.
  exact (alpha_equiv_one_subst _ _ _ _ ALPHA_ARG).
Qed.

Lemma subst_nil_precompose s M
  : subst_trm (subst_compose s nil_subst) M = subst_trm (subst_compose s nil_subst) (subst_trm nil_subst M).
Proof.
  rewrite <- subst_compose_spec.
  eapply equiv_subst_implies_subst_same. intros z FREE.
  unfold subst_compose, nil_subst. reflexivity.
Qed.

Lemma alpha_equiv_subst_same s M M'
  (ALPHA : M ≡ₐ M')
  : subst_trm s M ≡ₐ subst_trm s M'.
Proof.
  red in ALPHA |- *.
  do 2 rewrite <- subst_compose_spec.
  rewrite subst_nil_precompose with (s := s) (M := M).
  rewrite subst_nil_precompose with (s := s) (M := M').
  now rewrite ALPHA.
Qed.

Lemma is_free_in_nil_subst z M
  : is_free_in z (subst_trm nil_subst M) = true <-> is_free_in z M = true.
Proof.
  rewrite <- free_in_wrt_iff. unfold free_in_wrt, nil_subst.
  split.
  - intros [y [FREE FREE']]. cbn in FREE'.
    rewrite eqb_spec in FREE'. subst y. exact FREE.
  - intros FREE. exists z. split; [exact FREE | cbn].
    rewrite eqb_spec. reflexivity.
Qed.

Lemma alpha_equiv_is_free_in z M M'
  (ALPHA : M ≡ₐ M')
  : is_free_in z M = is_free_in z M'.
Proof.
  destruct (is_free_in z M) eqn: FREE1, (is_free_in z M') eqn: FREE2; try reflexivity.
  - exfalso.
    rewrite <- is_free_in_nil_subst in FREE1.
    rewrite -> ALPHA in FREE1.
    rewrite -> is_free_in_nil_subst in FREE1.
    congruence.
  - rewrite <- is_free_in_nil_subst in FREE2.
    rewrite <- ALPHA in FREE2.
    rewrite -> is_free_in_nil_subst in FREE2.
    congruence.
Qed.

Lemma alpha_equiv_chi_nil_lam x ty M M'
  (ALPHA : M ≡ₐ M')
  : chi nil_subst (Lam_trm x ty M) = chi nil_subst (Lam_trm x ty M').
Proof.
  eapply chi_frm_ext. intros z. unfold free_in_wrt, nil_subst.
  assert (FREE_EQ : is_free_in z (Lam_trm x ty M) = is_free_in z (Lam_trm x ty M')).
  { cbn. rewrite alpha_equiv_is_free_in with (z := z) (M := M) (M' := M'); eauto. }
  split; intros (y & FREE & FREE'); cbn in FREE'; rewrite eqb_spec in FREE'; subst y; exists z; split; try (cbn; rewrite eqb_spec; reflexivity).
  - now rewrite <- FREE_EQ.
  - now rewrite FREE_EQ.
Qed.

Lemma subst_nil_renaming x z M
  : subst_trm (cons_subst x (Var_trm z) nil_subst) M = subst_trm (cons_subst x (Var_trm z) nil_subst) (subst_trm nil_subst M).
Proof.
  set (s := cons_subst x (Var_trm z) nil_subst).
  assert (EXT : forall u, subst_compose s nil_subst u = s u).
  { intros u. unfold s, subst_compose, cons_subst, nil_subst. destruct (B.decide (u = x)); reflexivity. }
  transitivity (subst_trm (subst_compose s nil_subst) M).
  { symmetry. eapply equiv_subst_implies_subst_same. intros u FREE. exact (EXT u). }
  rewrite subst_nil_precompose.
  eapply equiv_subst_implies_subst_same.
  intros u FREE. exact (EXT u).
Qed.

Lemma alpha_equiv_Lam_same x ty M M'
  (ALPHA : M ≡ₐ M')
  : Lam_trm x ty M ≡ₐ Lam_trm x ty M'.
Proof.
  red in ALPHA |- *. cbn -[chi].
  pose proof (alpha_equiv_chi_nil_lam x ty M M' ALPHA) as H_chi.
  rewrite H_chi. f_equal.
  set (z := chi nil_subst (Lam_trm x ty M')).
  rewrite subst_nil_renaming with (x := x) (z := z) (M := M).
  rewrite ALPHA. symmetry. eapply subst_nil_renaming.
Qed.

#[global]
Add Parametric Morphism
  : Lam_trm with signature (eq ==> eq ==> alpha_equiv ==> alpha_equiv)
  as Lam_alpha_alpha.
Proof.
  eapply alpha_equiv_Lam_same.
Qed.

Lemma alpha_equiv_nil_subst M
  : M ≡ₐ subst_trm nil_subst M.
Proof.
  red. rewrite <- subst_compose_spec. eapply equiv_subst_implies_subst_same.
  ii. reflexivity.
Qed.

Lemma alpha_equiv_App M M' N N'
  (ALPHA1 : M ≡ₐ M')
  (ALPHA2 : N ≡ₐ N')
  : App_trm M N ≡ₐ App_trm M' N'.
Proof.
  red in ALPHA1, ALPHA2 |- *. simpl. congruence.
Qed.

#[global]
Add Parametric Morphism
  : App_trm with signature (alpha_equiv ==> alpha_equiv ==> alpha_equiv)
  as App_alpha_alpha_alpha.
Proof.
  ii; eapply alpha_equiv_App; eauto.
Qed.

Lemma alpha_equiv_Var_inv x e
  (ALPHA : Var_trm x ≡ₐ e)
  : e = Var_trm x.
Proof.
  destruct e as [x' | M' N' | x' ty M' | c']; red in ALPHA; simpl in ALPHA; inv ALPHA.
  reflexivity.
Qed.

Lemma alpha_equiv_App_inv M N e
  (ALPHA : App_trm M N ≡ₐ e)
  : exists M', exists N', e = App_trm M' N' /\ M ≡ₐ M' /\ N ≡ₐ N'.
Proof.
  destruct e as [x' | M' N' | x' ty' M' | c]; red in ALPHA; simpl in ALPHA; inv ALPHA.
  exists M', N'. repeat split; try reflexivity; red; assumption.
Qed.

Lemma alpha_equiv_Lam_inv x ty M e
  (ALPHA : Lam_trm x ty M ≡ₐ e)
  : exists x', exists M', exists z, e = Lam_trm x' ty M' /\ subst_trm (one_subst x (Var_trm z)) M ≡ₐ subst_trm (one_subst x' (Var_trm z)) M'. 
Proof.
  destruct e as [x' | M' N' | x' ty' | c']; red in ALPHA; unfold nil_subst in ALPHA; simpl in ALPHA; try congruence.
  assert (claim1 : ty = ty') by congruence.
  subst ty'.
  assert (claim2 : (chi Var_trm (Lam_trm x ty M)) = (chi Var_trm (Lam_trm x' ty e))) by congruence.
  assert (claim3 : (subst_trm (cons_subst x (Var_trm (chi Var_trm (Lam_trm x ty M))) Var_trm) M) = (subst_trm (cons_subst x' (Var_trm (chi Var_trm (Lam_trm x' ty e))) Var_trm) e)) by congruence.
  exists x'. exists e. exists (chi Var_trm (Lam_trm x' ty e)). split; eauto.
  rewrite claim2 in claim3. unfold one_subst, nil_subst. rewrite claim3. reflexivity.
Qed.

Lemma alpha_equiv_Con_inv c e
  (ALPHA : Con_trm c ≡ₐ e)
  : e = Con_trm c.
Proof.
  destruct e as [x' | M' N' | x ty M' | c']; red in ALPHA; simpl in ALPHA; inv ALPHA.
  reflexivity.
Qed.

Lemma alpha_equiv_dec M M'
  : {M ≡ₐ M'} + {~ M ≡ₐ M'}.
Proof.
  eapply trm_hasEqDec with (x := subst_trm nil_subst M) (y := subst_trm nil_subst M').
Defined.

Definition TypingSubst (Gamma : ctx) (gamma : subst) (Delta : ctx) : Type@{Set_u} :=
  forall x, forall ty, Lookup x ty Delta -> Typing Gamma (gamma x) ty.

Lemma is_free_in_Lam_intro x y ty M
  (NE : x <> y)
  (FREE : is_free_in x M = true)
  : is_free_in x (Lam_trm y ty M) = true.
Proof.
  simpl. unfold eqb. destruct (B.decide (x = y)) as [EQ | NE']; ss!.
Qed.

Lemma is_free_in_Var_refl x
  : is_free_in x (Var_trm x) = true.
Proof.
  simpl. unfold eqb. destruct (B.decide (x = x)); ss!.
Qed.

Lemma is_free_in_Lam_iff (z : name) (x : name) (ty : typ) (M : trm)
  : is_free_in z (Lam_trm x ty M) = true <-> (z <> x /\ is_free_in z M = true).
Proof.
  simpl. rewrite andb_true_iff, negb_true_iff. unfold eqb.
  destruct (B.decide (z = x)) as [EQ | NE]; split.
  - intros [CONTRA _]. discriminate.
  - intros [NE _]. contradiction.
  - intros [_ FREE]. now split.
  - intros [_ FREE]. now split.
Qed.

Corollary is_free_in_Lam_self (x : name) (ty : typ) (M : trm)
  : is_free_in x (Lam_trm x ty M) = false.
Proof.
  simpl. unfold eqb. destruct (B.decide (x = x)) as [_ | NE]; [reflexivity | contradiction].
Qed.

Corollary is_free_in_App_l (x : name) (M : trm) (M' : trm)
  (FREE : is_free_in x M = true)
  : is_free_in x (App_trm M M') = true.
Proof.
  simpl. now rewrite FREE.
Qed.

Corollary is_free_in_App_r (x : name) (M : trm) (M' : trm)
  (FREE : is_free_in x M' = true)
  : is_free_in x (App_trm M M') = true.
Proof.
  simpl. rewrite FREE. eapply orb_true_r.
Qed.

Lemma Typing_context_invariance {Gamma : ctx} {Delta : ctx} {M : trm} {ty : typ}
  (TYPING : Typing Gamma M ty)
  (AGREE : forall x, forall ty, is_free_in x M = true -> Lookup x ty Gamma -> Lookup x ty Delta)
  : Typing Delta M ty.
Proof.
  revert Delta AGREE. induction TYPING; simpl; intros Delta' AGREE.
  - econs 1. eapply AGREE; [eapply is_free_in_Var_refl | exact LOOKUP].
  - eapply App_typ with (ty1 := ty1).
    + eapply IHTYPING1. intros x ty FREE LOOKUP.
      eapply AGREE; [rewrite FREE; reflexivity | exact LOOKUP].
    + eapply IHTYPING2. intros x ty FREE LOOKUP.
      eapply AGREE; [rewrite FREE | exact LOOKUP].
      destruct (is_free_in x e1); reflexivity.
  - eapply Lam_typ with (ty2 := ty2). eapply IHTYPING. intros x ty FREE LOOKUP.
    pattern LOOKUP. revert LOOKUP. eapply Lookup_cons.
    + intros x_EQ ty_EQ. subst x ty.
      exact (Lookup_Z y ty1 Delta' y ty1 eq_refl eq_refl).
    + intros x_ne LOOKUP.
      pose proof (COPY := x_ne). rewrite -> Name.ne_iff in COPY.
      refine (Lookup_S x ty Delta' y ty1 x_ne (AGREE x ty (is_free_in_Lam_intro x y ty1 e1 COPY FREE) LOOKUP)).
  - econs 4.
Qed.

Lemma Typing_shadowing {Gamma : ctx} {M : trm} {ty : typ} z z_ty
  (TYPING : Typing Gamma M ty)
  (NOT_FREE : is_free_in z M = false)
  : Typing ((z, z_ty) :: Gamma) M ty.
Proof.
  eapply Typing_context_invariance; [exact TYPING |].
  intros x ty' FREE LOOKUP.
  destruct (B.decide (x = z)) as [EQ | NE].
  - subst x. congruence.
  - rewrite <- Name.ne_iff in NE.
    exact (Lookup_S x ty' Gamma z z_ty NE LOOKUP).
Qed.

Lemma TypingSubst_preserves_Typing' Gamma gamma Delta M ty
  (TYPING_SUBST : forall x, forall ty, is_free_in x M = true -> Lookup x ty Delta -> Typing Gamma (gamma x) ty)
  (TYPING : Typing Delta M ty)
  : Typing Gamma (subst_trm gamma M) ty.
Proof.
  revert Gamma gamma TYPING_SUBST.
  induction TYPING; simpl; intros Gamma' gamma TYPING_SUBST.
  - eapply TYPING_SUBST; [eapply is_free_in_Var_refl | exact LOOKUP].
  - eapply App_typ with (ty1 := ty1).
    + eapply IHTYPING1. intros x ty FREE LOOKUP.
      eapply TYPING_SUBST; [rewrite FREE; reflexivity | exact LOOKUP].
    + eapply IHTYPING2. intros x ty FREE LOOKUP.
      eapply TYPING_SUBST; [rewrite FREE | exact LOOKUP].
      destruct (is_free_in x e1); reflexivity.
  - set (z := chi gamma (Lam_trm y ty1 e1)).
    eapply Lam_typ with (ty2 := ty2). eapply IHTYPING. intros x ty FREE LOOKUP.
    pattern LOOKUP. revert LOOKUP. eapply Lookup_cons.
    + intros x_EQ ty_EQ. subst x ty.
      unfold cons_subst. destruct (B.decide (y = y)) as [_ | CONTRA].
      * econs 1. exact (Lookup_Z z ty1 Gamma' z ty1 eq_refl eq_refl).
      * contradiction.
    + intros x_ne LOOKUP.
      unfold cons_subst. destruct (B.decide (x = y)) as [EQ | NE].
      * subst x. pose proof (COPY := x_ne).
        rewrite -> Name.ne_iff in COPY. contradiction.
      * assert (LAM_FREE : is_free_in x (Lam_trm y ty1 e1) = true).
        { eapply is_free_in_Lam_intro; eauto. }
        eapply Typing_shadowing.
        { eapply TYPING_SUBST; [exact LAM_FREE | exact LOOKUP]. }
        pose proof (chi_is_fresh_in_subst (Lam_trm y ty1 e1) gamma) as FRESH.
        unfold z. unfold is_fresh_in_subst in FRESH.
        rewrite L.forallb_forall in FRESH. unfold "∘" in FRESH.
        rewrite <- negb_true_iff. eapply FRESH.
        rewrite <- is_free_in_iff. exact LAM_FREE.
  - econs 4.
Qed.

Theorem TypingSubst_preserves_Typing Gamma gamma Delta M ty
  (TYPING_SUBST : TypingSubst Gamma gamma Delta)
  (TYPING : Typing Delta M ty)
  : Typing Gamma (subst_trm gamma M) ty.
Proof.
  eapply TypingSubst_preserves_Typing'; [intros x ty' _ LOOKUP | exact TYPING].
  eapply TYPING_SUBST. exact LOOKUP.
Qed.

End AUX1.

Section MULTIPLE_ABSTRACTION.

Corollary arrows_app (As : list typ) (As' : list typ) (A : typ)
  : arrows (As ++ As') A = arrows As (arrows As' A).
Proof.
  unfold arrows. now rewrite fold_right_app.
Qed.

Corollary lams_app (Psi : ctx) (Psi' : ctx) (M : trm)
  : lams (Psi ++ Psi') M = lams Psi (lams Psi' M).
Proof.
  unfold lams. now rewrite fold_right_app.
Qed.

Lemma LookupProp_app (Psi : ctx) (Gamma : ctx) (x : name) (A : typ)
  : LookupProp x A (Psi ++ Gamma) <-> (LookupProp x A Psi \/ (~ In x (map fst Psi) /\ LookupProp x A Gamma)).
Proof.
  induction Psi as [ | [x' A'] Psi IH]; simpl.
  - tauto.
  - destruct (B.decide (x = x')) as [EQ | NE].
    + intuition congruence.
    + rewrite IH. intuition congruence.
Defined.

Lemma LookupProp_nodup (Psi : ctx) (x : name) (A : typ)
  (NO_DUP : NoDup (map fst Psi))
  : LookupProp x A Psi <-> In (x, A) Psi.
Proof.
  revert NO_DUP. induction Psi as [ | [x' A'] Psi IH]; intros NO_DUP; simpl in *.
  - tauto.
  - rewrite NoDup_cons_iff in NO_DUP. destruct NO_DUP as (NOT_IN & NO_DUP).
    destruct (B.decide (x = x')) as [EQ | NE].
    + subst x'. split.
      * intros EQ. subst A'. now left.
      * intros [EQ | IN].
        { now inv EQ. }
        exfalso. apply NOT_IN. rewrite in_map_iff. exists (x, A). now split.
    + rewrite IH by exact NO_DUP. split.
      * intros IN. now right.
      * intros [EQ | IN]; [ | exact IN]. inv EQ. contradiction.
Defined.

(** Only the permuted prefix has distinct names; the ambient context may repeat
    their names and may itself contain repeated names. *)

Lemma Lookup_permutation_prefix (Psi : ctx) (Psi' : ctx) (Gamma : ctx) (x : name) (A : typ)
  (NO_DUP : NoDup (map fst Psi))
  (PERM : Permutation Psi Psi')
  (LOOKUP : Lookup x A (Psi ++ Gamma))
  : Lookup x A (Psi' ++ Gamma).
Proof.
  apply LookupProp_to_Lookup.
  obtain SOURCE with LOOKUP by Lookup_to_LookupProp.
  rewrite LookupProp_app in SOURCE |- *.
  assert (NO_DUP' : NoDup (map fst Psi')).
  { eapply Permutation_NoDup; [ | exact NO_DUP].
    now apply Permutation_map.
  }
  rewrite LookupProp_nodup with (Psi := Psi) in SOURCE by exact NO_DUP.
  rewrite LookupProp_nodup with (Psi := Psi') by exact NO_DUP'.
  destruct SOURCE as [IN | (NOT_IN & SOURCE)].
  - left. eapply Permutation_in; [exact PERM | exact IN].
  - right. split; [ | exact SOURCE]. intros IN. apply NOT_IN.
    eapply Permutation_in; [ | exact IN]. apply Permutation_map. now symmetry.
Defined.

Lemma lams_typing_rev (Gamma : ctx) (Psi : ctx) (M : trm) (A : typ)
  (TYPING : Typing (rev Psi ++ Gamma) M A)
  : Typing Gamma (lams Psi M) (arrows (map snd Psi) A).
Proof.
  revert Gamma TYPING. induction Psi as [ | [x A'] Psi IH]; intros Gamma TYPING; simpl in *.
  - exact TYPING.
  - econs 3. apply IH. rewrite <- app_assoc in TYPING. exact TYPING.
Defined.

Lemma lams_typing (Gamma : ctx) (Psi : ctx) (M : trm) (A : typ)
  (NO_DUP : NoDup (map fst Psi))
  (TYPING : Typing (Psi ++ Gamma) M A)
  : Typing Gamma (lams Psi M) (arrows (map snd Psi) A).
Proof.
  apply lams_typing_rev.
  eapply Typing_weakening; [exact TYPING | ]. intros x A' LOOKUP.
  eapply Lookup_permutation_prefix; [exact NO_DUP | apply Permutation_rev | exact LOOKUP].
Defined.

Corollary lams_closed_typing (Psi : ctx) (M : trm) (A : typ)
  (NO_DUP : NoDup (map fst Psi))
  (TYPING : Typing Psi M A)
  : Typing [] (lams Psi M) (arrows (map snd Psi) A).
Proof.
  apply lams_typing; [exact NO_DUP | now rewrite app_nil_r].
Defined.

Lemma lams_free (Psi : ctx) (M : trm) (x : name)
  : is_free_in x (lams Psi M) = true <-> (~ In x (map fst Psi) /\ is_free_in x M = true).
Proof.
  induction Psi as [ | [x' A] Psi IH]; simpl.
  - tauto.
  - rewrite andb_true_iff, negb_true_iff, eqb_spec, IH. intuition congruence.
Qed.

Lemma lams_closed (Psi : ctx) (M : trm)
  (SCOPE : forall x : name, is_free_in x M = true -> In x (map fst Psi))
  : forall x : name, is_free_in x (lams Psi M) = false.
Proof.
  intros x. rewrite <- not_true_iff_false. intros FREE.
  rewrite lams_free in FREE. destruct FREE as (NOT_IN & FREE).
  apply NOT_IN. now apply SCOPE.
Qed.

End MULTIPLE_ABSTRACTION.

Section BASIC_THEORY2_ON_SYNTAX.

#[local] Opaque chi.

#[local] Abbreviation bty := (bty _).
#[local] Infix "≡ₐ" := alpha_equiv : type_scope.

Lemma alpha_equiv_subst_shadow x e gamma M
  : subst_trm (cons_subst x e (cons_subst x e gamma)) M ≡ₐ subst_trm (cons_subst x e gamma) M.
Proof.
  eapply alpha_equiv_subst_ext. intros z FREE. unfold cons_subst. destruct (B.decide (z = x)); reflexivity.
Qed.

Lemma alpha_equiv_subst_swap x y e e' gamma M
  (NE : y ≠ x)
  : subst_trm (cons_subst y e' (cons_subst x e gamma)) M ≡ₐ subst_trm (cons_subst x e (cons_subst y e' gamma)) M.
Proof.
  eapply alpha_equiv_subst_ext. intros z FREE. unfold cons_subst.
  destruct (B.decide (z = y)) as [z_eq_y | z_ne_y].
  - subst z. destruct (B.decide (y = x)) as [y_eq_x | y_ne_x].
    + rewrite Name.ne_iff in NE. contradiction.
    + reflexivity.
  - destruct (B.decide (z = x)) as [z_eq_x | z_ne_x].
    + reflexivity.
    + destruct (B.decide (z = y)) as [z_eq_y | z_ne_y']; [contradiction | reflexivity].
Qed.

Lemma alpha_equiv_lam_rename (x : name) (ty : typ) (M : trm) (z : name)
  (NOT_FREE : is_free_in z (Lam_trm x ty M) = false)
  : Lam_trm x ty M ≡ₐ Lam_trm z ty (subst_trm (one_subst x (Var_trm z)) M).
Proof.
  rewrite <- not_true_iff_false, is_free_in_Lam_iff in NOT_FREE.
  red. simpl.
  set (w := chi nil_subst (Lam_trm x ty M)).
  enough (H_chi : chi nil_subst (Lam_trm z ty (subst_trm (one_subst x (Var_trm z)) M)) = w).
  { rewrite H_chi. unfold w. f_equal.
    rewrite <- subst_compose_spec.
    eapply equiv_subst_implies_subst_same. intros u FREE_u.
    unfold subst_compose, one_subst, cons_subst, nil_subst.
    destruct (B.decide (u = x)) as [u_eq_x | u_ne_x].
    - subst u. simpl. destruct (B.decide (z = z)) as [_ | z_ne_z]; [reflexivity | contradiction].
    - destruct (B.decide (u = z)) as [u_eq_z | u_ne_z].
      + subst u. contradiction NOT_FREE. now split.
      + simpl. destruct (B.decide (u = z)) as [u_eq_z | u_ne_z']; [contradiction | reflexivity].
  }
  subst w. eapply chi_frm_ext. intros u. unfold free_in_wrt, nil_subst. split.
  - intros (v & FREE_v & FREE_u). simpl in FREE_u. rewrite eqb_spec in FREE_u. subst u. exists v.
    split.
    + rewrite is_free_in_Lam_iff in FREE_v |- *. destruct FREE_v as (v_ne_z & FREE_v).
      rewrite <- free_in_wrt_iff in FREE_v. destruct FREE_v as (u & FREE_u & FREE_v).
      unfold one_subst, cons_subst, nil_subst in FREE_v.
      destruct (B.decide (u = x)) as [u_eq_x | u_ne_x].
      * subst u. simpl in FREE_v. rewrite eqb_spec in FREE_v. contradiction.
      * simpl in FREE_v. rewrite eqb_spec in FREE_v. subst v. now split.
    + simpl. rewrite eqb_spec. reflexivity.
  - intros (v & FREE_v & FREE_u). simpl in FREE_u. rewrite eqb_spec in FREE_u. subst u.
    rewrite is_free_in_Lam_iff in FREE_v. destruct FREE_v as (v_ne_x & FREE_v).
    exists v. split.
    + rewrite is_free_in_Lam_iff. split.
      * intros v_eq_z. subst v. contradiction NOT_FREE. now split.
      * rewrite <- free_in_wrt_iff. exists v. split; [exact FREE_v | ].
        unfold one_subst, cons_subst, nil_subst.
        destruct (B.decide (v = x)) as [v_eq_x | v_ne_x']; [contradiction | ].
        simpl. rewrite eqb_spec. reflexivity.
    + simpl. rewrite eqb_spec. reflexivity.
Qed.

Lemma alpha_equiv_subst_lam_fresh (s : subst) (x : name) (ty : typ) (M : trm) (z : name)
  (FRESH : is_fresh_in_subst z s (Lam_trm x ty M) = true)
  : subst_trm s (Lam_trm x ty M) ≡ₐ Lam_trm z ty (subst_trm (cons_subst x (Var_trm z) s) M).
Proof.
  simpl. set (w := chi s (Lam_trm x ty M)).
  transitivity (Lam_trm z ty (subst_trm (one_subst w (Var_trm z)) (subst_trm (cons_subst x (Var_trm w) s) M))).
  - eapply alpha_equiv_lam_rename.
    change (is_free_in z (subst_trm s (Lam_trm x ty M)) = false).
    rewrite <- is_fresh_in_subst_iff. exact FRESH.
  - eapply alpha_equiv_Lam_same. red.
    unfold w. eapply subst_cons_lemma_aux1 with (ty := ty). reflexivity.
Qed.

Lemma alpha_equiv_one_subst_not_free (x : name) (M : trm) (M' : trm)
  (NOT_FREE : is_free_in x M' = false)
  : subst_trm (one_subst x M) M' ≡ₐ M'.
Proof.
  transitivity (subst_trm nil_subst M').
  - apply alpha_equiv_subst_ext. intros x' FREE.
    unfold one_subst, cons_subst, nil_subst.
    destruct (B.decide (x' = x)) as [EQ | NE].
    + subst x'. rewrite NOT_FREE in FREE. discriminate.
    + reflexivity.
  - symmetry. apply alpha_equiv_nil_subst.
Qed.

Lemma is_fresh_in_one_subst (x : name) (x' : name) (M : trm) (M' : trm)
  (NOT_FREE : is_free_in x' M = false)
  (NOT_FREE' : is_free_in x' M' = false)
  : is_fresh_in_subst x' (one_subst x M) M' = true.
Proof.
  unfold is_fresh_in_subst. rewrite forallb_forall.
  intros x'' FREE. unfold compose, one_subst, cons_subst, nil_subst.
  rewrite negb_true_iff.
  destruct (B.decide (x'' = x)) as [EQ | NE].
  - exact NOT_FREE.
  - simpl. rewrite <- not_true_iff_false. intros EQ.
    rewrite eqb_spec in EQ. subst x''.
    rewrite <- is_free_in_iff in FREE. congruence.
Qed.

End BASIC_THEORY2_ON_SYNTAX.

Section SINGLE_SUBSTITUTION.

#[local] Infix "≡ₐ" := alpha_equiv : type_scope.

(** Capture-avoiding single substitution, constructed by induction on term height. *)

Definition subst1_fresh (x : name) (M : trm) (M' : trm) : name :=
  Name.fresh_nm_variant1 (x :: FVs M ++ FVs M').

Lemma subst1_fresh_spec (x : name) (M : trm) (M' : trm)
  : ~ subst1_fresh x M M' = x /\ is_free_in (subst1_fresh x M M') M = false /\ is_free_in (subst1_fresh x M M') M' = false.
Proof.
  pose proof (Name.fresh_nm_variant1_notin (x :: FVs M ++ FVs M')) as NOT_IN. fold (subst1_fresh x M M') in NOT_IN.
  splits.
  - intros EQ. apply NOT_IN. rewrite EQ. now left.
  - rewrite <- not_true_iff_false, is_free_in_iff. intros IN. apply NOT_IN. right. apply in_or_app. now left.
  - rewrite <- not_true_iff_false, is_free_in_iff. intros IN. apply NOT_IN. right. apply in_or_app. now right.
Qed.

Inductive subst1_spec (x : name) (M : trm) : trm -> trm -> Prop :=
  | subst1_Var_EQ (x' : name)
    (EQ : x = x')
    : subst1_spec x M (Var_trm x') M
  | subst1_Var_NE (x' : name)
    (NE : ~ x = x')
    : subst1_spec x M (Var_trm x') (Var_trm x')
  | subst1_Con (c : L.(constants))
    : subst1_spec x M (Con_trm c) (Con_trm c)
  | subst1_App (M' : trm) (M'' : trm) (M''' : trm) (M'''' : trm)
    (SUBST1 : subst1_spec x M M' M''')
    (SUBST2 : subst1_spec x M M'' M'''')
    : subst1_spec x M (App_trm M' M'') (App_trm M''' M'''')
  | subst1_Lam_EQ (x' : name) (A : typ) (M' : trm)
    (EQ : x = x')
    : subst1_spec x M (Lam_trm x' A M') (Lam_trm x' A M')
  | subst1_Lam_FRESH (x' : name) (A : typ) (M' : trm) (M'' : trm)
    (NE : ~ x = x')
    (FRESH : is_free_in x' M = false)
    (SUBST : subst1_spec x M M' M'')
    : subst1_spec x M (Lam_trm x' A M') (Lam_trm x' A M'')
  | subst1_Lam_RENAME (x' : name) (x'' : name) (A : typ) (M' : trm) (M'' : trm) (M''' : trm)
    (NEW_NAME : x'' = subst1_fresh x M M')
    (NE : ~ x = x')
    (NOT_FRESH : is_free_in x' M = true)
    (RENAME : subst1_spec x' (Var_trm x'') M' M'')
    (SUBST : subst1_spec x M M'' M''')
    : subst1_spec x M (Lam_trm x' A M') (Lam_trm x'' A M''').

Lemma subst1_spec_functional (x : name) (M : trm) (M' : trm) (M'' : trm)
  (SUBST : subst1_spec x M M' M'')
  : forall M''' : trm, subst1_spec x M M' M''' -> M''' = M''.
Proof.
  induction SUBST; intros ? SUBST0; inv SUBST0; try congruence.
  - f_equal.
    + now eapply IHSUBST1.
    + now eapply IHSUBST2.
  - f_equal. now eapply IHSUBST.
  - obtain -> with RENAME by IHSUBST1. f_equal. now eapply IHSUBST2.
Qed.

Variant subst1_result (x : name) (M : trm) (M' : trm) (M'' : trm) : Prop :=
  | subst1_result_intro
    (SPEC : subst1_spec x M M' M'')
    (HEIGHT : trm_height M'' <= trm_height M' + trm_height M)
    (UNIQUE : forall M''' : trm, subst1_spec x M M' M''' -> M''' = M'').

Lemma subst1_uniquely_exists (x : name) (M : trm) (M' : trm)
  : B.sig trm (subst1_result x M M').
Proof.
  revert x M. pattern M'. revert M'. eapply trm_height_lt_ind.
  intros M' IH x M. destruct M' as [x' | M' M'' | x' A M' | c].
  - destruct (B.decide (x = x')) as [EQ | NE].
    + exists M. econs.
      * now eapply subst1_Var_EQ.
      * simpl. lia.
      * intros M'' SUBST. inv SUBST; congruence.
    + exists (Var_trm x'). econs.
      * now eapply subst1_Var_NE.
      * simpl. lia.
      * intros M'' SUBST. inv SUBST; congruence.
  - assert (LT1 : trm_height M' < trm_height (App_trm M' M'')) by now simpl; lia.
    assert (LT2 : trm_height M'' < trm_height (App_trm M' M'')) by now simpl; lia.
    pose proof (IH M' LT1 x M) as [M''' RESULT1]. destruct RESULT1 as [SPEC1 HEIGHT1 UNIQUE1].
    pose proof (IH M'' LT2 x M) as [M'''' RESULT2]. destruct RESULT2 as [SPEC2 HEIGHT2 UNIQUE2].
    assert (SPEC : subst1_spec x M (App_trm M' M'') (App_trm M''' M'''')) by now eapply subst1_App.
    exists (App_trm M''' M''''). econs.
    + exact SPEC.
    + simpl. lia.
    + now eapply subst1_spec_functional.
  - destruct (B.decide (x = x')) as [EQ | NE].
    + exists (Lam_trm x' A M'). econs.
      * now eapply subst1_Lam_EQ.
      * lia.
      * intros M'' SUBST. inv SUBST; congruence.
    + assert (LT1 : trm_height M' < trm_height (Lam_trm x' A M')) by now simpl; lia.
      destruct (is_free_in x' M) eqn: FREE.
      * set (x'' := subst1_fresh x M M').
        pose proof (IH M' LT1 x' (Var_trm x'')) as [M'' RESULT1]. destruct RESULT1 as [RENAME HEIGHT1 UNIQUE1].
        assert (LT2 : trm_height M'' < trm_height (Lam_trm x' A M')) by now simpl in *; lia.
        pose proof (IH M'' LT2 x M) as [M''' RESULT2]. destruct RESULT2 as [SUBST HEIGHT2 UNIQUE2].
        assert (SPEC : subst1_spec x M (Lam_trm x' A M') (Lam_trm x'' A M''')).
        { eapply subst1_Lam_RENAME with (M'' := M''); assumption || reflexivity. }
        exists (Lam_trm x'' A M'''). econs.
        { exact SPEC. }
        { simpl in *. lia. }
        { now eapply subst1_spec_functional. }
      * pose proof (IH M' LT1 x M) as [M'' RESULT]. destruct RESULT as [SUBST HEIGHT UNIQUE].
        assert (SPEC : subst1_spec x M (Lam_trm x' A M') (Lam_trm x' A M'')) by now eapply subst1_Lam_FRESH.
        exists (Lam_trm x' A M''). econs.
        { exact SPEC. }
        { simpl. lia. }
        { now eapply subst1_spec_functional. }
  - exists (Con_trm c). econs.
    + eapply subst1_Con.
    + simpl. lia.
    + intros M'' SUBST. now inv SUBST.
Defined.

Definition subst1 (x : name) (M : trm) (M' : trm) : trm :=
  (subst1_uniquely_exists x M M').(B.proj1_sig).

Corollary subst1_satisfies_spec (x : name) (M : trm) (M' : trm)
  : subst1_spec x M M' (subst1 x M M').
Proof.
  unfold subst1. pose proof (B.proj2_sig (subst1_uniquely_exists x M M')) as [SPEC HEIGHT UNIQUE]. exact SPEC.
Qed.

Corollary subst1_height (x : name) (M : trm) (M' : trm)
  : trm_height (subst1 x M M') <= trm_height M' + trm_height M.
Proof.
  unfold subst1. pose proof (B.proj2_sig (subst1_uniquely_exists x M M')) as [SPEC HEIGHT UNIQUE]. exact HEIGHT.
Qed.

Lemma subst1_satisfies_spec_uniquely (x : name) (M : trm) (M' : trm) (M'' : trm)
  : subst1_spec x M M' M'' <-> M'' = subst1 x M M'.
Proof.
  split.
  - intros SUBST. eapply subst1_spec_functional; [eapply subst1_satisfies_spec | exact SUBST].
  - intros ->. eapply subst1_satisfies_spec.
Qed.

Lemma subst1_unfold (x : name) (M : trm) (M' : trm)
  : subst1 x M M' = match M' with Var_trm x' => if B.decide (x = x') then M else Var_trm x' | Con_trm c => Con_trm c | App_trm M' M'' => App_trm (subst1 x M M') (subst1 x M M'') | Lam_trm x' A M' => if B.decide (x = x') then Lam_trm x' A M' else if is_free_in x' M then Lam_trm (subst1_fresh x M M') A (subst1 x M (subst1 x' (Var_trm (subst1_fresh x M M')) M')) else Lam_trm x' A (subst1 x M M') end.
Proof.
  symmetry. rewrite <- subst1_satisfies_spec_uniquely. destruct M' as [x' | M' M'' | x' A M' | c].
  - destruct (B.decide (x = x')) as [EQ | NE].
    + now eapply subst1_Var_EQ.
    + now eapply subst1_Var_NE.
  - eapply subst1_App; eapply subst1_satisfies_spec.
  - destruct (B.decide (x = x')) as [EQ | NE].
    + now eapply subst1_Lam_EQ.
    + destruct (is_free_in x' M) eqn: FREE.
      * eapply subst1_Lam_RENAME with (M'' := subst1 x' (Var_trm (subst1_fresh x M M')) M').
        { reflexivity. }
        { exact NE. }
        { exact FREE. }
        { apply subst1_satisfies_spec. }
        { apply subst1_satisfies_spec. }
      * eapply subst1_Lam_FRESH; try assumption. eapply subst1_satisfies_spec.
  - eapply subst1_Con.
Qed.

Corollary subst1_spec_height_le (x : name) (M : trm) (M' : trm) (M'' : trm)
  (SUBST : subst1_spec x M M' M'')
  : trm_height M' <= trm_height M''.
Proof.
  induction SUBST; simpl in *; lia.
Qed.

Corollary subst1_height_le (x : name) (M : trm) (M' : trm)
  : trm_height M' <= trm_height (subst1 x M M').
Proof.
  eapply subst1_spec_height_le. apply subst1_satisfies_spec.
Qed.

Lemma subst1_preserves_height (x : name) (x' : name) (M : trm)
  : trm_height (subst1 x (Var_trm x') M) = trm_height M.
Proof.
  pose proof (subst1_height x (Var_trm x') M) as HEIGHT.
  pose proof (subst1_height_le x (Var_trm x') M) as HEIGHT'.
  simpl in HEIGHT. lia.
Qed.

Lemma subst1_nil (x : name) (M : trm)
  : subst1 x (Var_trm x) M = M.
Proof.
  revert x. induction M as [x' | M IH M' IH' | x' A M IH | c]; intros x; rewrite subst1_unfold.
  - destruct (B.decide (x = x')) as [EQ | NE]; subst; reflexivity.
  - rewrite IH, IH'. reflexivity.
  - destruct (B.decide (x = x')) as [EQ | NE]; [reflexivity | ].
    simpl. unfold eqb. destruct (B.decide (x' = x)) as [EQ | NE']; [congruence | ].
    rewrite IH. reflexivity.
  - reflexivity.
Qed.

Lemma subst1_spec_nice (x : name) (M : trm) (M' : trm) (M'' : trm)
  (SUBST : subst1_spec x M M' M'')
  : M'' ≡ₐ subst_trm (one_subst x M) M'.
Proof.
  induction SUBST.
  - subst x'. simpl. unfold one_subst, cons_subst.
    destruct (B.decide (x = x)); [reflexivity | contradiction].
  - simpl. unfold one_subst, cons_subst, nil_subst.
    destruct (B.decide (x' = x)); [congruence | reflexivity].
  - reflexivity.
  - simpl. now apply alpha_equiv_App.
  - subst x'. symmetry. apply alpha_equiv_one_subst_not_free. apply is_free_in_Lam_self.
  - transitivity (Lam_trm x' A (subst_trm (one_subst x M) M')).
    + now apply alpha_equiv_Lam_same.
    + transitivity (Lam_trm x' A (subst_trm (cons_subst x' (Var_trm x') (one_subst x M)) M')).
      * apply alpha_equiv_Lam_same. apply alpha_equiv_subst_ext.
        intros x'' FREE. unfold one_subst, cons_subst, nil_subst.
        destruct (B.decide (x'' = x')) as [EQ | NE'].
        { subst x''. destruct (B.decide (x' = x)); [congruence | reflexivity]. }
        { reflexivity. }
      * symmetry. apply alpha_equiv_subst_lam_fresh.
        apply is_fresh_in_one_subst; [exact FRESH | apply is_free_in_Lam_self].
  - pose proof (subst1_fresh_spec x M M') as (NE' & FRESH & FRESH'). rewrite <- NEW_NAME in NE', FRESH, FRESH'.
    transitivity (Lam_trm x'' A (subst_trm (one_subst x M) M'')).
    + now apply alpha_equiv_Lam_same.
    + transitivity (Lam_trm x'' A (subst_trm (one_subst x M) (subst_trm (one_subst x' (Var_trm x'')) M'))).
      * apply alpha_equiv_Lam_same. now apply alpha_equiv_subst_same.
      * transitivity (Lam_trm x'' A (subst_trm (cons_subst x' (Var_trm x'') (one_subst x M)) M')).
        { apply alpha_equiv_Lam_same. symmetry.
          pose proof (alpha_equiv_subst_cons_compose x' (one_subst x M) (Var_trm x'') M') as ALPHA.
          simpl in ALPHA. unfold one_subst, cons_subst, nil_subst at 2 in ALPHA.
          destruct (B.decide (x'' = x)); [contradiction | exact ALPHA].
        }
        { symmetry. apply alpha_equiv_subst_lam_fresh.
          apply is_fresh_in_one_subst; [exact FRESH | ].
          simpl. rewrite FRESH'. apply andb_false_r.
        }
Qed.

Corollary subst1_nice (x : name) (M : trm) (M' : trm)
  : subst1 x M M' ≡ₐ subst_trm (one_subst x M) M'.
Proof.
  apply subst1_spec_nice. apply subst1_satisfies_spec.
Qed.

End SINGLE_SUBSTITUTION.

Section SN.

#[local] Infix "≡ₐ" := alpha_equiv.

Inductive fullBetaOnce : trm -> trm -> Prop :=
  | fullBetaOnce_beta x ty M N
    : App_trm (Lam_trm x ty M) N ~>β subst_trm (one_subst x N) M
  | fullBetaOnce_appl M M' N
    (BETA' : M ~>β M')
    : App_trm M N ~>β App_trm M' N
  | fullBetaOnce_appr M N N'
    (BETA' : N ~>β N')
    : App_trm M N ~>β App_trm M N'
  | fullBetaOnce_lam x ty M M'
    (BETA' : M ~>β M')
    : Lam_trm x ty M ~>β Lam_trm x ty M'
  | fullBetaOnce_alpha M N N'
    (BETA' : M ~>β N)
    (ALPHA : N ≡ₐ N')
    : M ~>β N'
  where "M ~>β N" := (fullBetaOnce M N).

Inductive fullBetaMany (M : trm) (N : trm) : Type@{Set_u} :=
  | fullBetaMany_alpha
    (ALPHA : M ≡ₐ N)
    : M ~>β* N
  | fullBetaMany_beta
    (STEP : M ~>β N)
    : M ~>β* N
  | fullBetaMany_trans N'
    (STEPS1 : M ~>β* N')
    (STEPS2 : N' ~>β* N)
    : M ~>β* N
  where "M ~>β* N" := (fullBetaMany M N).

#[local] Hint Constructors fullBetaMany : core.

Lemma Var_stuck x
  : forall N, ~ Var_trm x ~>β N.
Proof.
  intros N BETA.
  remember (Var_trm x) as X eqn: EQ.
  induction BETA; inv EQ; eauto.
Qed.

Lemma App_stuck M1 M2
  (NOT_LAM : forall x, forall ty, forall M, ~ M1 = Lam_trm x ty M)
  (NOT_BETA1 : forall N, ~ M1 ~>β N)
  (NOT_BETA2 : forall N, ~ M2 ~>β N)
  : forall N, ~ App_trm M1 M2 ~>β N.
Proof.
  intros N BETA.
  remember (App_trm M1 M2) as X eqn: EQ.
  induction BETA; inv EQ; eauto.
  - contradiction (NOT_LAM x ty M eq_refl).
  - eapply NOT_BETA1; eassumption.
  - eapply NOT_BETA2; eassumption.
Qed.

Lemma Lam_stuck x ty M
  (NOT_BETA : forall N, ~ M ~>β N)
  : forall N, ~ Lam_trm x ty M ~>β N.
Proof.
  intros N BETA.
  remember (Lam_trm x ty M) as X eqn: EQ.
  induction BETA; inv EQ; eauto.
  eapply NOT_BETA; eassumption.
Qed.

Lemma Con_stuck c
  : forall N, ~ Con_trm c ~>β N.
Proof.
  intros N BETA.
  remember (Con_trm c) as X eqn: EQ.
  induction BETA; inv EQ; eauto.
Qed.

Lemma fullBetaOnce_dec (M : trm)
  : B.sig trm (fun N => M ~>β N) + B.Prop_to_Set (forall N : trm, ~ M ~>β N).
Proof.
  induction M.
  - right. red. eapply Var_stuck.
  - destruct M1 as [x | M N | x ty M | c].
    + destruct IHM1 as [N | NOT_BETA1].
      { left. exists (App_trm N.(B.proj1_sig) M2). econs 2. exact N.(B.proj2_sig). }
      destruct IHM2 as [N | NOT_BETA2].
      { left. exists (App_trm (Var_trm x) N.(B.proj1_sig)). econs 3. exact N.(B.proj2_sig). }
      right. red in NOT_BETA1, NOT_BETA2 |- *. eapply App_stuck; eauto; ii; congruence.
    + destruct IHM1 as [N' | NOT_BETA1].
      { left. exists (App_trm N'.(B.proj1_sig) M2). econs 2. exact N'.(B.proj2_sig). }
      destruct IHM2 as [N' | NOT_BETA2].
      { left. exists (App_trm (App_trm M N) N'.(B.proj1_sig)). econs 3. exact N'.(B.proj2_sig). }
      right. red in NOT_BETA1, NOT_BETA2 |- *. eapply App_stuck; eauto; ii; congruence.
    + left. exists (subst_trm (one_subst x M2) M). econs 1.
    + destruct IHM1 as [N | NOT_BETA1].
      { left. exists (App_trm N.(B.proj1_sig) M2). econs 2. exact N.(B.proj2_sig). }
      destruct IHM2 as [N | NOT_BETA2].
      { left. exists (App_trm (Con_trm c) N.(B.proj1_sig)). econs 3. exact N.(B.proj2_sig). }
      right. red in NOT_BETA1, NOT_BETA2 |- *. eapply App_stuck; eauto; ii; congruence.
  - destruct IHM as [N' | NOT_BETA1].
    + left. exists (Lam_trm y ty N'.(B.proj1_sig)). econs 4. exact N'.(B.proj2_sig).
    + right. red in NOT_BETA1 |- *. eapply Lam_stuck; eauto.
  - right. red. eapply Con_stuck; eauto.
Defined.

Inductive sn (M : trm) : Prop :=
  | sn_intro
    (sn_inv : forall N, M ~>β N -> sn N).

Definition sn_inv {M : trm} (H_sn : sn M) : forall N, M ~>β N -> sn N :=
  match H_sn with
  | @sn_intro _ sn_inv => sn_inv
  end.

Fixpoint normalize_with_sn (M : trm) (H_sn : sn M) {struct H_sn} : trm :=
  match fullBetaOnce_dec M with
  | inl YES =>
    let N : trm := B.proj1_sig YES in
    normalize_with_sn N (sn_inv H_sn N (B.proj2_sig YES))
  | inr NO => M
  end.

Lemma normalize_with_sn_unfold M H_sn :
  normalize_with_sn M H_sn =
  match fullBetaOnce_dec M with
  | inl YES =>
    let N : trm := B.proj1_sig YES in
    normalize_with_sn N (sn_inv H_sn N (B.proj2_sig YES))
  | inr NO => M
  end.
Proof.
  destruct H_sn; reflexivity.
Defined.

Fixpoint normalize_with_sn_pirrel (M : trm) (H_sn : sn M) (H_sn' : sn M) {struct H_sn}
  : normalize_with_sn M H_sn = normalize_with_sn M H_sn'.
Proof.
  destruct H_sn, H_sn'; simpl. destruct (fullBetaOnce_dec M) as [YES | NO]; simpl.
  - eapply normalize_with_sn_pirrel.
  - reflexivity.
Qed.

Fixpoint normalize_with_sn_normalized (M : trm) (N : trm) (H_sn : sn M) {struct H_sn}
  : ~ normalize_with_sn M H_sn ~>β N.
Proof.
  destruct H_sn; simpl. intros BETA. destruct (fullBetaOnce_dec M) as [YES | NO].
  - eapply normalize_with_sn_normalized. exact BETA.
  - red in NO. exact (NO N BETA).
Qed.

End SN.

Fixpoint trm_size (M : trm) : nat :=
  match M with
  | Var_trm _ => 1
  | App_trm M M' => S (trm_size M + trm_size M')
  | Lam_trm _ _ M => S (trm_size M)
  | Con_trm _ => 1
  end.

Corollary subst1_spec_preserves_size (x : name) (M : trm) (M' : trm) (M'' : trm)
  (SUBST : subst1_spec x M M' M'')
  : trm_size M = 1 -> trm_size M'' = trm_size M'.
Proof.
  induction SUBST; simpl in *; intuition lia.
Qed.

Corollary subst1_preserves_size (x : name) (x' : name) (M : trm)
  : trm_size (subst1 x (Var_trm x') M) = trm_size M.
Proof.
  eapply subst1_spec_preserves_size; [apply subst1_satisfies_spec | reflexivity].
Qed.

End STLC.

#[global] Arguments trm : clear implicits.
#[global] Arguments ctx : clear implicits.
#[global] Arguments subst : clear implicits.

#[global] Coercion ChurchStyleStlc.mk_bty : StlcLang.basic_types >-> ChurchStyleStlc.typ.

End ChurchStyleStlc.
