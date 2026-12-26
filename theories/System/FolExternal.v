Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUInvariants.
Require Import PnV.System.HOPUSolver.

(** A first-order vocabulary supplies symbols and arities without depending on
    an internal formula representation. *)
#[projections(primitive)]
Record vocabulary : Type@{Set_V} :=
  { function_symbols : Type@{Set_u}
  ; constant_symbols : Type@{Set_u}
  ; relation_symbols : Type@{Set_u}
  ; function_arity (f : function_symbols) : nat
  ; relation_arity (R : relation_symbols) : nat
  ; function_symbols_hasEqDec : hasEqDec function_symbols
  ; constant_symbols_hasEqDec : hasEqDec constant_symbols
  ; relation_symbols_hasEqDec : hasEqDec relation_symbols
  } as V.

Module ExternalSyntax.

Export ChurchStyleStlc.

Section HOAS.

Variant fol_basic_types : Set :=
  | trm_bty
  | trms_bty (arity : nat)
  | frm_bty.

Context {V : vocabulary}.

Variant fol_symbols : Type@{Set_u} :=
  | Function_symbol (f : V.(function_symbols))
  | Constant_symbol (c : V.(constant_symbols))
  | Relation_symbol (R : V.(relation_symbols))
  | Nil_symbol
  | Cons_symbol (n : nat)
  | Equality_symbol
  | Contradiction_symbol
  | Negation_symbol
  | Conjunction_symbol
  | Disjunction_symbol
  | Implication_symbol
  | Biconditional_symbol
  | UniversalQuantifier_symbol
  | ExistentialQuantifier_symbol.

Let mk_bty : fol_basic_types -> StlcLang.typ fol_basic_types :=
  @StlcLang.bty fol_basic_types.

Definition fol_signature (sym : fol_symbols) : StlcLang.typ fol_basic_types :=
  match sym with
  | Function_symbol f => (mk_bty (trms_bty (V.(function_arity) f)) -> mk_bty trm_bty)%typ
  | Constant_symbol c => mk_bty trm_bty
  | Relation_symbol R => (mk_bty (trms_bty (V.(relation_arity) R)) -> mk_bty frm_bty)%typ
  | Nil_symbol => mk_bty (trms_bty O)
  | Cons_symbol n => (mk_bty trm_bty -> mk_bty (trms_bty n) -> mk_bty (trms_bty (S n)))%typ
  | Equality_symbol => (mk_bty trm_bty -> mk_bty trm_bty -> mk_bty frm_bty)%typ
  | Contradiction_symbol => mk_bty frm_bty
  | Negation_symbol => (mk_bty frm_bty -> mk_bty frm_bty)%typ
  | Conjunction_symbol => (mk_bty frm_bty -> mk_bty frm_bty -> mk_bty frm_bty)%typ
  | Disjunction_symbol => (mk_bty frm_bty -> mk_bty frm_bty -> mk_bty frm_bty)%typ
  | Implication_symbol => (mk_bty frm_bty -> mk_bty frm_bty -> mk_bty frm_bty)%typ
  | Biconditional_symbol => (mk_bty frm_bty -> mk_bty frm_bty -> mk_bty frm_bty)%typ
  | UniversalQuantifier_symbol => ((mk_bty trm_bty -> mk_bty frm_bty) -> mk_bty frm_bty)%typ
  | ExistentialQuantifier_symbol => ((mk_bty trm_bty -> mk_bty frm_bty) -> mk_bty frm_bty)%typ
  end.

#[global, program]
Instance fol_hoas : StlcLang.language :=
  { basic_types := fol_basic_types
  ; constants := fol_symbols
  ; signature := fol_signature
  }.
Next Obligation.
  pose proof nat_hasEqDec as HH1. r in HH1.
  red. decide equality.
Defined.
Next Obligation.
  pose proof nat_hasEqDec as HH1. r in HH1.
  pose proof V.(function_symbols_hasEqDec) as EQ_F.
  pose proof V.(relation_symbols_hasEqDec) as EQ_R.
  pose proof V.(constant_symbols_hasEqDec) as EQ_C.
  r in EQ_F. r in EQ_R. r in EQ_C.
  red. decide equality.
Defined.

Definition trm_type : typ fol_hoas :=
  StlcLang.bty fol_basic_types trm_bty.

Definition trms_type (n : nat) : typ fol_hoas :=
  StlcLang.bty fol_basic_types (trms_bty n).

Definition frm_type : typ fol_hoas :=
  StlcLang.bty fol_basic_types frm_bty.

Definition var : name -> trm (HOPU.extended_language (L := fol_hoas)) :=
  Var_trm.

Definition symbol (c : fol_symbols) : trm (HOPU.extended_language (L := fol_hoas)) :=
  @Con_trm (HOPU.extended_language (L := fol_hoas)) (HOPU.external (L := fol_hoas) c).

Definition individual_context : list name -> ctx fol_hoas :=
  map (fun x : name => (x, trm_type)).

End HOAS.

#[global] Arguments Function_symbol {V} & (f).
#[global] Arguments Constant_symbol {V} & (c).
#[global] Arguments Relation_symbol {V} & (R).

End ExternalSyntax.

(** Derived connectives expand into negation, implication, equality and universal
    quantification before canonical formula matching. *)
Module FolCanonical.

Import ChurchStyleStlc1.
Import ExternalSyntax.

Section EXPANSION.

Context {V : vocabulary}.

#[local] Abbreviation L_H := (fol_hoas (V := V)).
#[local] Abbreviation L_E := (HOPU.extended_language (L := L_H)).

Definition neg : trm L_E -> trm L_E :=
  @App_trm L_E (@Con_trm L_E (@HOPU.external L_H Negation_symbol)).

Definition imp (M : trm L_E) : trm L_E -> trm L_E :=
  @App_trm L_E (@App_trm L_E (@Con_trm L_E (@HOPU.external L_H Implication_symbol)) M).

Definition conj (M : trm L_E) (M' : trm L_E) : trm L_E :=
  neg (imp M (neg M')).

Definition disj (M : trm L_E) (M' : trm L_E) : trm L_E :=
  neg (conj (neg M) (neg M')).

Definition iff (M : trm L_E) (M' : trm L_E) : trm L_E :=
  conj (imp M M') (imp M' M).

Definition all (x : name) (A : typ L_E) (M : trm L_E) : trm L_E :=
  @App_trm L_E (@Con_trm L_E (@HOPU.external L_H UniversalQuantifier_symbol)) (@Lam_trm L_E x A M).

Definition bot : trm L_E :=
  neg (all (mk_name 0) (@ExternalSyntax.trm_type V) (@App_trm L_E (@App_trm L_E (@Con_trm L_E (@HOPU.external L_H Equality_symbol)) (@Var_trm L_E (mk_name 0))) (@Var_trm L_E (mk_name 0)))).

Definition symbol_expansion (c : fol_symbols (V := V)) : trm L_E :=
  match c with
  | Contradiction_symbol => bot
  | Conjunction_symbol => @Lam_trm L_E (mk_name 0) (@ExternalSyntax.frm_type V) (@Lam_trm L_E (mk_name 1) (@ExternalSyntax.frm_type V) (conj (@Var_trm L_E (mk_name 0)) (@Var_trm L_E (mk_name 1))))
  | Disjunction_symbol => @Lam_trm L_E (mk_name 0) (@ExternalSyntax.frm_type V) (@Lam_trm L_E (mk_name 1) (@ExternalSyntax.frm_type V) (disj (@Var_trm L_E (mk_name 0)) (@Var_trm L_E (mk_name 1))))
  | Biconditional_symbol => @Lam_trm L_E (mk_name 0) (@ExternalSyntax.frm_type V) (@Lam_trm L_E (mk_name 1) (@ExternalSyntax.frm_type V) (iff (@Var_trm L_E (mk_name 0)) (@Var_trm L_E (mk_name 1))))
  | ExistentialQuantifier_symbol => @Lam_trm L_E (mk_name 0) ((@ExternalSyntax.trm_type V) -> (@ExternalSyntax.frm_type V))%typ (neg (all (mk_name 1) (@ExternalSyntax.trm_type V) (neg (@App_trm L_E (@Var_trm L_E (mk_name 0)) (@Var_trm L_E (mk_name 1))))))
  | _ => @Con_trm L_E (@HOPU.external L_H c)
  end.

Corollary symbol_expansion_typing (c : fol_symbols (V := V))
  : Typing [] (symbol_expansion c) (fol_signature c).
Proof.
  apply TypeInfer_eq_Some_elim. destruct c; reflexivity.
Defined.

Fixpoint expand (M : trm L_E) : trm L_E :=
  match M with
  | Var_trm x => Var_trm x
  | App_trm M M' => App_trm (expand M) (expand M')
  | Lam_trm x A M => Lam_trm x A (expand M)
  | Con_trm (HOPU.external c) => symbol_expansion c
  | Con_trm (HOPU.flexible X) => @Con_trm L_E (@HOPU.flexible L_H X)
  end.

Lemma expand_metas (M : trm L_E)
  : HOPU.metas (expand M) = HOPU.metas M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl; try congruence.
  destruct c; reflexivity.
Qed.

Lemma expand_typing (Gamma : ctx L_E) (M : trm L_E) (A : typ L_E)
  (TYPING : Typing Gamma M A)
  : Typing Gamma (expand M) A.
Proof.
  induction TYPING; simpl.
  - econs 1. exact LOOKUP.
  - econs 2; eassumption.
  - econs 3. exact IHTYPING.
  - destruct c as [c | X]; simpl.
    + eapply @Typing_weakening with (Gamma := []).
      * apply symbol_expansion_typing.
      * intros x A LOOKUP. inv LOOKUP.
    + econs 4.
Defined.

Lemma symbol_expansion_closed (c : fol_symbols (V := V))
  : forall x : name, is_free_in x (symbol_expansion c) = false.
Proof.
  intros x. rewrite <- not_true_iff_false. intros FREE.
  pose proof (symbol_expansion_typing c) as TYPING.
  obtain (A & [LOOKUP]) with TYPING FREE by HOPU.typing_free_lookup. inv LOOKUP.
Qed.

Lemma expand_free (M : trm L_E) (x : name)
  : is_free_in x (expand M) = is_free_in x M.
Proof.
  induction M as [x' | M IH M' IH' | x' A M IH | [c | X]]; simpl; try reflexivity; try congruence.
  apply symbol_expansion_closed.
Qed.

Lemma expand_FVs (M : trm L_E)
  : FVs (expand M) = FVs M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl; try reflexivity; try congruence.
  apply HOPU.closed_FVs. apply symbol_expansion_closed.
Qed.

Corollary expand_chi (s : subst L_E) (M : trm L_E)
  : chi (fun x => expand (s x)) (expand M) = chi s M.
Proof.
  unfold chi. rewrite expand_FVs. f_equal. f_equal. apply f_equal with (f := @concat name). apply map_ext. intros x. apply expand_FVs.
Qed.

Lemma expand_subst (s : subst L_E) (M : trm L_E)
  : alpha_equiv (expand (subst_trm s M)) (subst_trm (fun x => expand (s x)) (expand M)).
Proof.
  revert s. induction M as [x | M IH M' IH' | x A M IH | [c | X]]; intros s.
  - reflexivity.
  - simpl. apply alpha_equiv_App; [apply IH | apply IH'].
  - simpl. rewrite expand_chi with (M := Lam_trm x A M). apply alpha_equiv_Lam_same.
    transitivity (subst_trm (fun x' => expand (cons_subst x (Var_trm (chi s (Lam_trm x A M))) s x')) (expand M)).
    + apply IH.
    + apply alpha_equiv_subst_ext. intros x' FREE. unfold cons_subst. destruct (B.decide (x' = x)); reflexivity.
  - simpl. rewrite HOPU.subst_closed by apply symbol_expansion_closed. apply alpha_equiv_nil_subst.
  - reflexivity.
Qed.

Lemma expand_one_subst (x : name) (M : trm L_E) (M' : trm L_E)
  : alpha_equiv (expand (subst_trm (one_subst x M) M')) (subst_trm (one_subst x (expand M)) (expand M')).
Proof.
  transitivity (subst_trm (fun x' => expand (one_subst x M x')) (expand M')).
  - apply expand_subst.
  - apply alpha_equiv_subst_ext. intros x' FREE. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (x' = x)); reflexivity.
Qed.

Lemma expand_alpha (M : trm L_E) (M' : trm L_E)
  (ALPHA : alpha_equiv M M')
  : alpha_equiv (expand M) (expand M').
Proof.
  transitivity (expand (subst_trm nil_subst M)).
  - transitivity (subst_trm nil_subst (expand M)); [apply alpha_equiv_nil_subst | ]. symmetry. apply expand_subst.
  - unfold alpha_equiv in ALPHA. rewrite ALPHA.
    transitivity (subst_trm nil_subst (expand M')); [apply expand_subst | ]. symmetry. apply alpha_equiv_nil_subst.
Qed.

Lemma expand_equality (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E) (A : typ L_E)
  (EQUAL : Gamma ⊢ M = M' ⦂ A)
  : Gamma ⊢ expand M = expand M' ⦂ A.
Proof.
  induction EQUAL.
  - apply equality_refl. now apply expand_typing.
  - apply equality_symmetric. exact IHEQUAL.
  - eapply equality_transitive; eassumption.
  - simpl. eapply equality_App; eassumption.
  - simpl. eapply @equality_Lam with (L := L_E) (x := x).
    + change (is_free_in x (expand (Lam_trm y A M)) = false). now rewrite expand_free.
    + change (is_free_in x (expand (Lam_trm y' A M')) = false). now rewrite expand_free.
    + eapply HOPU.equality_alpha_endpoints; [exact IHEQUAL | apply expand_one_subst | apply expand_one_subst].
  - simpl. eapply HOPU.equality_alpha_endpoints.
    + eapply @equality_beta with (L := L_E); apply expand_typing; eassumption.
    + reflexivity.
    + symmetry. apply expand_one_subst.
  - simpl. apply @equality_eta with (L := L_E).
    + now rewrite expand_free.
    + now apply expand_typing.
Qed.

Definition expand_assignment (sigma : HOPU.assignment (L := L_H)) : HOPU.assignment (L := L_H) :=
  fun X => expand (sigma X).

Corollary expand_assignment_typed (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.assignment_typed (expand_assignment sigma).
Proof.
  intros X. apply expand_typing. apply TYPED.
Defined.

Lemma expand_lams (Psi : ctx L_E) (M : trm L_E)
  : expand (lams Psi M) = lams Psi (expand M).
Proof.
  induction Psi as [ | [x A] Psi IH]; simpl; [reflexivity | ].
  now rewrite IH.
Qed.

Lemma _expand_instantiate_closed (sigma : HOPU.assignment (L := L_H)) (M : trm L_E)
  : expand (HOPU._instantiate_closed sigma M) = HOPU._instantiate_closed (expand_assignment sigma) (expand M).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl; try reflexivity; try congruence; try apply expand_lams.
  destruct c; reflexivity.
Qed.

Lemma expand_instantiate (sigma : HOPU.assignment (L := L_H)) (Gamma : ctx L_E) (M : trm L_E) (A : typ L_E)
  (TYPED : HOPU.assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ expand (HOPU.instantiate sigma M) = HOPU.instantiate (expand_assignment sigma) (expand M) ⦂ A.
Proof.
  eapply equality_transitive.
  - apply expand_equality. now apply HOPU.instantiate_closed_equality.
  - rewrite _expand_instantiate_closed. apply equality_symmetric. apply HOPU.instantiate_closed_equality.
    + now apply expand_assignment_typed.
    + now apply expand_typing.
Qed.

Corollary expand_symbol_expansion (c : fol_symbols (V := V))
  : expand (symbol_expansion c) = symbol_expansion c.
Proof.
  destruct c; reflexivity.
Qed.

Lemma expand_idempotent (M : trm L_E)
  : expand (expand M) = expand M.
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X]]; simpl; try reflexivity; try congruence.
  apply expand_symbol_expansion.
Qed.

Corollary symbol_expansion_typing_in (Gamma : ctx L_E) (c : fol_symbols (V := V))
  : Typing Gamma (symbol_expansion c) (fol_signature c).
Proof.
  apply TypeInfer_eq_Some_elim. destruct c; reflexivity.
Defined.

Corollary expand_apps (M : trm L_E) (Ms : list (trm L_E))
  : expand (HOPU.apps M Ms) = HOPU.apps (expand M) (map expand Ms).
Proof.
  revert M. induction Ms as [ | M' Ms IH]; intros M; simpl; [reflexivity | apply IH].
Qed.

End EXPANSION.

End FolCanonical.

(** A typed external schema carries an arbitrary condition on assignments.
    Raw matching compares STLC terms without expanding logical symbols. *)
Module ExternalSchema.

Import DoNotations.
Import ChurchStyleStlc1.

#[local] Open Scope monad_scope.

#[local] Infix "\in" := E.In.

Section SCHEMATA.

Context {V : vocabulary}.

#[local] Abbreviation L_H := (ExternalSyntax.fol_hoas (V := V)).

Definition schema_language : language :=
  HOPU.extended_language (L := L_H).

#[projections(primitive)]
Record schema (Gamma : ctx schema_language) : Type :=
  mk_schema
  { schema_body : trm schema_language
  ; schema_typing : Typing Gamma schema_body (ExternalSyntax.frm_type (V := V))
  ; schema_condition : HOPU.assignment (L := L_H) -> Prop
  } as S.

#[local] Arguments mk_schema (Gamma) & (schema_body) (schema_typing) (schema_condition).
#[local] Arguments schema_body {Gamma}.
#[local] Arguments schema_typing {Gamma}.
#[local] Arguments schema_condition {Gamma}.

Definition normal_instance (Gamma : ctx schema_language) (p : schema Gamma) (sigma : HOPU.assignment (L := L_H)) (TYPED : HOPU.assignment_typed sigma) : trm schema_language :=
  semantic_normalise Gamma (HOPU.instantiate sigma p.(schema_body)) (ExternalSyntax.frm_type (V := V)) (HOPU.instantiate_typing sigma _ _ _ TYPED p.(schema_typing)).

Corollary normal_instance_typing (Gamma : ctx schema_language) (p : schema Gamma) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : Typing Gamma (normal_instance Gamma p sigma TYPED) (ExternalSyntax.frm_type (V := V)).
Proof.
  apply semantic_normalise_typing.
Qed.

Corollary normal_instance_normal (Gamma : ctx schema_language) (p : schema Gamma) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : typNf Gamma (normal_instance Gamma p sigma TYPED) (ExternalSyntax.frm_type (V := V)).
Proof.
  apply semantic_normalise_normal.
Qed.

Corollary normal_instance_sound (Gamma : ctx schema_language) (p : schema Gamma) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : Gamma ⊢ HOPU.instantiate sigma p.(schema_body) = normal_instance Gamma p sigma TYPED ⦂ ExternalSyntax.frm_type (V := V).
Proof.
  apply semantic_normalise_sound.
Qed.

Variant instance (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) : Prop :=
  | instance_intro (sigma : HOPU.assignment (L := L_H)) (TYPED : HOPU.assignment_typed sigma)
    (CONDITION : S.(schema_condition) sigma)
    (EQUAL : Gamma ⊢ M = HOPU.instantiate sigma S.(schema_body) ⦂ ExternalSyntax.frm_type (V := V)).

Lemma instance_iff (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language)
  : instance Gamma S M <-> (exists sigma : HOPU.assignment (L := L_H), exists TYPED : HOPU.assignment_typed sigma, exists N : trm schema_language, S.(schema_condition) sigma /\ HOPU.Instantiates sigma S.(schema_body) N /\ (Gamma ⊢ M = N ⦂ ExternalSyntax.frm_type (V := V))).
Proof.
  split.
  - intros [sigma TYPED CONDITION EQUAL].
    exists sigma, TYPED, (HOPU.instantiate sigma S.(schema_body)).
    splits; [exact CONDITION | apply HOPU.Instantiates_total | exact EQUAL].
  - intros (sigma & TYPED & N & CONDITION & INSTANCE & EQUAL).
    eapply instance_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | ].
    eapply equality_transitive; [exact EQUAL | ]. apply equality_symmetric.
    eapply HOPU.Instantiates_adequate; [exact TYPED | exact S.(schema_typing) | exact INSTANCE].
Qed.

Definition normal_assignment (sigma : HOPU.assignment (L := L_H)) (TYPED : HOPU.assignment_typed sigma) : HOPU.assignment (L := L_H) :=
  fun X : HOPU.meta (L := L_H) => @semantic_normalise schema_language (HOPU.meta_context X) (sigma X) (HOPU.meta_type X) (TYPED X).

Corollary normal_assignment_typed (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.assignment_typed (normal_assignment sigma TYPED).
Proof.
  intros X. apply semantic_normalise_typing.
Defined.

Corollary normal_assignment_normal (sigma : HOPU.assignment (L := L_H)) (X : HOPU.meta (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : @typNf schema_language (HOPU.meta_context X) (normal_assignment sigma TYPED X) (HOPU.meta_type X).
Proof.
  apply semantic_normalise_normal.
Qed.

Corollary normal_assignment_sound (sigma : HOPU.assignment (L := L_H)) (X : HOPU.meta (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : @equality schema_language (HOPU.meta_context X) (sigma X) (normal_assignment sigma TYPED X) (HOPU.meta_type X).
Proof.
  apply semantic_normalise_sound.
Qed.

Lemma instantiate_normal_assignment (sigma : HOPU.assignment (L := L_H)) (Gamma : ctx schema_language) (M : trm schema_language) (A : typ schema_language)
  (TYPED : HOPU.assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ HOPU.instantiate sigma M = HOPU.instantiate (normal_assignment sigma TYPED) M ⦂ A.
Proof.
  apply HOPU.instantiate_equiv_on; [exact TYPED | apply normal_assignment_typed | exact TYPING | ].
  intros X IN. apply normal_assignment_sound.
Qed.

(** Normalization changes the images used by the specification. The condition
    remains a condition on the original witness. *)
Lemma instance_normal_assignment_iff (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language)
  : instance Gamma S M <-> (exists sigma : HOPU.assignment (L := L_H), exists TYPED : HOPU.assignment_typed sigma, exists N : trm schema_language, S.(schema_condition) sigma /\ HOPU.Instantiates (normal_assignment sigma TYPED) S.(schema_body) N /\ (Gamma ⊢ M = N ⦂ ExternalSyntax.frm_type (V := V))).
Proof.
  split.
  - intros [sigma TYPED CONDITION EQUAL].
    exists sigma, TYPED, (HOPU.instantiate (normal_assignment sigma TYPED) S.(schema_body)).
    splits; [exact CONDITION | apply HOPU.Instantiates_total | ].
    eapply equality_transitive; [exact EQUAL | ].
    apply instantiate_normal_assignment. exact S.(schema_typing).
  - intros (sigma & TYPED & N & CONDITION & INSTANCE & EQUAL).
    eapply instance_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | ].
    eapply equality_transitive; [exact EQUAL | ]. apply equality_symmetric.
    eapply equality_transitive.
    + apply instantiate_normal_assignment. exact S.(schema_typing).
    + eapply HOPU.Instantiates_adequate; [apply normal_assignment_typed | exact S.(schema_typing) | exact INSTANCE].
Qed.

Lemma instance_equality (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (M' : trm schema_language)
  (INSTANCE : instance Gamma S M)
  (EQUAL : Gamma ⊢ M = M' ⦂ ExternalSyntax.frm_type (V := V))
  : instance Gamma S M'.
Proof.
  destruct INSTANCE as [sigma TYPED CONDITION EQUAL'].
  eapply instance_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | ].
  eapply equality_transitive; [ | exact EQUAL'].
  apply equality_symmetric. exact EQUAL.
Qed.

Lemma normal_instance_instance (Gamma : ctx schema_language) (S : schema Gamma) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  (CONDITION : S.(schema_condition) sigma)
  : instance Gamma S (normal_instance Gamma S sigma TYPED).
Proof.
  eapply instance_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | ].
  apply equality_symmetric. apply normal_instance_sound.
Qed.

Variant theory (Gamma : ctx schema_language) (Ss : ensemble (schema Gamma)) (M : trm schema_language) : Prop :=
  | theory_intro (S : schema Gamma)
    (MEMBER : S \in Ss)
    (INSTANCE : instance Gamma S M).

Lemma theory_equality (Gamma : ctx schema_language) (Ss : ensemble (schema Gamma)) (M : trm schema_language) (M' : trm schema_language)
  (MEMBER : M \in theory Gamma Ss)
  (EQUAL : Gamma ⊢ M = M' ⦂ ExternalSyntax.frm_type (V := V))
  : M' \in theory Gamma Ss.
Proof.
  destruct MEMBER as [S MEMBER INSTANCE]. eapply theory_intro; [exact MEMBER | ].
  eapply instance_equality; [exact INSTANCE | exact EQUAL].
Qed.

Definition schema_equation (Gamma : ctx schema_language) (p : schema Gamma) (p' : schema Gamma) : HOPU.equation (L := schema_language) :=
  {|
    HOPU.equation_context := Gamma;
    HOPU.equation_type := ExternalSyntax.frm_type (V := V);
    HOPU.equation_lhs := p.(schema_body);
    HOPU.equation_rhs := p'.(schema_body);
    HOPU.equation_lhs_typing := p.(schema_typing);
    HOPU.equation_rhs_typing := p'.(schema_typing);
  |}.

Lemma schema_equation_solves (Gamma : ctx schema_language) (p : schema Gamma) (p' : schema Gamma) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.solves sigma [schema_equation Gamma p p'] <-> Gamma ⊢ HOPU.instantiate sigma p.(schema_body) = HOPU.instantiate sigma p'.(schema_body) ⦂ ExternalSyntax.frm_type (V := V).
Proof.
  rewrite HOPU.solves_cons by exact TYPED. simpl. split; [now intros (EQ & SOLVES) | ].
  intros EQ. split; [exact EQ | apply HOPU.solves_nil].
Qed.

Definition check_schema_from_type (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop) (A : option (typ schema_language))
  (TYPE : A = TypeInfer Gamma M)
  : option (schema Gamma).
Proof.
  destruct A as [A | ]; [ | exact None].
  destruct (@typ_hasEqDec schema_language A (ExternalSyntax.frm_type (V := V))) as [EQ | NE]; [ | exact None].
  subst A. refine (Some {| schema_body := M; schema_typing := _; schema_condition := condition |}).
  apply TypeInfer_eq_Some_elim. exact TYPE.
Defined.

Definition check_schema (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop) : option (schema Gamma) :=
  check_schema_from_type Gamma M condition (TypeInfer Gamma M) eq_refl.

Lemma check_schema_from_type_fields (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop) (A : option (typ schema_language)) (p : schema Gamma)
  (TYPE : A = TypeInfer Gamma M)
  (CHECK : check_schema_from_type Gamma M condition A TYPE = Some p)
  : p.(schema_body) = M /\ p.(schema_condition) = condition.
Proof.
  destruct A as [A | ]; [ | discriminate]. simpl in CHECK.
  destruct (typ_hasEqDec A (ExternalSyntax.frm_type (V := V))) as [EQ | NE]; [ | discriminate].
  subst A. inv CHECK. split; reflexivity.
Qed.

Corollary check_schema_fields (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop) (p : schema Gamma)
  (CHECK : check_schema Gamma M condition = Some p)
  : p.(schema_body) = M /\ p.(schema_condition) = condition.
Proof.
  eapply check_schema_from_type_fields. exact CHECK.
Qed.

Corollary check_schema_from_type_complete (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop) (A : option (typ schema_language))
  (TYPE : A = TypeInfer Gamma M)
  (OBS : A = Some (ExternalSyntax.frm_type (V := V)))
  : exists p : schema Gamma, check_schema_from_type Gamma M condition A TYPE = Some p.
Proof.
  destruct A as [A | ]; [ | discriminate]. injection OBS as ->. simpl. eexists. reflexivity.
Qed.

Corollary check_schema_complete (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  : exists p : schema Gamma, check_schema Gamma M condition = Some p.
Proof.
  apply check_schema_from_type_complete. eapply @TypeInfer_eq_Some_intro with (L := schema_language). exact TYPING.
Qed.

Lemma check_schema_rejects (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop)
  : check_schema Gamma M condition = None <-> ~ inhabited (Typing Gamma M (ExternalSyntax.frm_type (V := V))).
Proof.
  split.
  - intros CHECK [TYPING]. obtain (p & CHECK') with TYPING by check_schema_complete. congruence.
  - intros UNTYPED. destruct (check_schema Gamma M condition) as [p | ] eqn: CHECK; [ | reflexivity].
    exfalso. apply UNTYPED. obtain (BODY & CONDITION) with CHECK by check_schema_fields.
    rewrite <- BODY. econs. exact p.(schema_typing).
Qed.

Definition schema_is_flexible : HOPU.symbol (L := L_H) -> bool :=
  HOPU.is_flexible_symbol (L := L_H).

Definition normal_schema_body (Gamma : ctx schema_language) (p : schema Gamma) : trm schema_language :=
  semantic_normalise Gamma p.(schema_body) (ExternalSyntax.frm_type (V := V)) p.(schema_typing).

Definition schema_patternb (Gamma : ctx schema_language) (p : schema Gamma) : bool :=
  @HOPU.patternb schema_language schema_is_flexible Gamma (HOPU.context_names Gamma) (normal_schema_body Gamma p).

Corollary schema_patternb_spec (Gamma : ctx schema_language) (p : schema Gamma)
  : schema_patternb Gamma p = true <-> @HOPU.pattern schema_language schema_is_flexible Gamma (HOPU.context_names Gamma) (normal_schema_body Gamma p).
Proof.
  now rewrite <- HOPU.patternb_spec.
Qed.

Definition check_pattern_schema (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop) : option (schema Gamma) := do
  'p <- check_schema Gamma M condition;
  if schema_patternb Gamma p then ret p else None.

Lemma check_pattern_schema_sound (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop) (p : schema Gamma)
  (CHECK : check_pattern_schema Gamma M condition = Some p)
  : p.(schema_body) = M /\ p.(schema_condition) = condition /\ @HOPU.pattern schema_language schema_is_flexible Gamma (HOPU.context_names Gamma) (normal_schema_body Gamma p).
Proof.
  unfold check_pattern_schema in CHECK. destruct (check_schema Gamma M condition) as [p' | ] eqn: TYPED; [ | discriminate].
  change ((if schema_patternb Gamma p' then Some p' else None) = Some p) in CHECK.
  destruct (schema_patternb Gamma p') eqn: PATTERN; [ | discriminate]. inv CHECK.
  obtain (BODY & CONDITION) with TYPED by check_schema_fields. splits; [exact BODY | exact CONDITION | ].
  now rewrite <- schema_patternb_spec.
Qed.

Lemma normal_schema_body_eq (Gamma : ctx schema_language) (p : schema Gamma) (M : trm schema_language)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (BODY : p.(schema_body) = M)
  : normal_schema_body Gamma p = semantic_normalise Gamma M (ExternalSyntax.frm_type (V := V)) TYPING.
Proof.
  destruct p as [M' TYPING' condition]. simpl in BODY. subst M'. unfold normal_schema_body. simpl.
  rewrite Typing_proof_unique with (TYPING := TYPING') (TYPING' := TYPING). reflexivity.
Qed.

Lemma normal_schema_body_NbE_alpha (Gamma : ctx schema_language) (p : schema Gamma) (M : trm schema_language)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (BODY : p.(schema_body) = M)
  : alpha_equiv (normal_schema_body Gamma p) (NbE M TYPING).
Proof.
  rewrite normal_schema_body_eq with (M := M) (TYPING := TYPING) by exact BODY.
  apply semantic_normalise_alpha.
Qed.

Lemma check_pattern_schema_complete (Gamma : ctx schema_language) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (PATTERN : @HOPU.pattern schema_language schema_is_flexible Gamma (HOPU.context_names Gamma) (NbE M TYPING))
  : exists p : schema Gamma, check_pattern_schema Gamma M condition = Some p.
Proof.
  pose proof (check_schema_complete Gamma M condition TYPING) as (p & CHECK).
  obtain (BODY & CONDITION) with CHECK by check_schema_fields.
  assert (PATTERN' : schema_patternb Gamma p = true).
  { rewrite schema_patternb_spec. rewrite normal_schema_body_eq with (M := M) (TYPING := TYPING) by exact BODY.
    eapply HOPUInvariants.pattern_alpha; [exact PATTERN | ]. symmetry. apply semantic_normalise_alpha.
  }
  unfold check_pattern_schema. rewrite CHECK. exists p.
  change ((if schema_patternb Gamma p then Some p else None) = Some p).
  now rewrite PATTERN'.
Qed.

Definition unify (Gamma : ctx schema_language) (p : schema Gamma) (p' : schema Gamma) : HOPU.kernel_answer (L := L_H) :=
  HOPU.solve [schema_equation Gamma p p'].

Corollary unify_most_general (Gamma : ctx schema_language) (p : schema Gamma) (p' : schema Gamma) (sigma : HOPU.assignment (L := L_H))
  (RUN : unify Gamma p p' = HOPU.answer_solved sigma)
  : HOPU.most_general [schema_equation Gamma p p'] sigma.
Proof.
  eapply HOPUSolver.solve_most_general. exact RUN.
Qed.

Lemma schemata_pattern (Gamma : ctx schema_language) (p : schema Gamma) (p' : schema Gamma)
  (PATTERN : schema_patternb Gamma p = true)
  (PATTERN' : schema_patternb Gamma p' = true)
  : Forall HOPU.equation_pattern (HOPU.initial_state [schema_equation Gamma p p']).(HOPU.pending_equations).
Proof.
  change (Forall HOPU.equation_pattern [HOPU.normalise_equation (schema_equation Gamma p p')]).
  econs; [ | econs]. econs; simpl; setoid_rewrite <- schema_patternb_spec; assumption.
Qed.

Corollary unify_failure (Gamma : ctx schema_language) (p : schema Gamma) (p' : schema Gamma) (reason : HOPU.kernel_failure (L := L_H))
  (PATTERN : schema_patternb Gamma p = true)
  (PATTERN' : schema_patternb Gamma p' = true)
  (RUN : unify Gamma p p' = HOPU.answer_failed reason)
  : forall sigma : HOPU.assignment (L := L_H), HOPU.assignment_typed sigma -> ~ HOPU.solves sigma [schema_equation Gamma p p'].
Proof.
  eapply HOPUSolver.solve_failure; [ | exact RUN]. now apply schemata_pattern.
Qed.

Corollary unify_complete (Gamma : ctx schema_language) (p : schema Gamma) (p' : schema Gamma) (sigma : HOPU.assignment (L := L_H))
  (PATTERN : schema_patternb Gamma p = true)
  (PATTERN' : schema_patternb Gamma p' = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [schema_equation Gamma p p'])
  : exists sigma' : HOPU.assignment (L := L_H), unify Gamma p p' = HOPU.answer_solved sigma' /\ HOPU.most_general [schema_equation Gamma p p'] sigma'.
Proof.
  eapply HOPUSolver.solve_complete; [ | exact TYPED | exact SOLVES]. now apply schemata_pattern.
Qed.

Definition of_term (Gamma : ctx schema_language) (M : trm schema_language) (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V))) : schema Gamma :=
  {| schema_body := M; schema_typing := TYPING; schema_condition := fun _ => True |}.

Definition matching_equation (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V))) : HOPU.equation (L := schema_language) :=
  schema_equation Gamma S (of_term Gamma M TYPING).

Lemma matching_equation_solves (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (sigma : HOPU.assignment (L := L_H))
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.solves sigma [matching_equation Gamma S M TYPING] <-> Gamma ⊢ M = HOPU.instantiate sigma S.(schema_body) ⦂ ExternalSyntax.frm_type (V := V).
Proof.
  unfold matching_equation. rewrite schema_equation_solves by exact TYPED. simpl.
  obtain (M' & UNEMBED) with GROUND by HOPU.unembed_complete.
  obtain EMBED with UNEMBED by HOPU.embed_unembed.
  rewrite <- EMBED, HOPU.instantiate_embed. split; apply equality_symmetric.
Qed.

Definition match_term (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V))) (GROUND : HOPU.metas M = []) : HOPU.kernel_answer (L := L_H) :=
  HOPU.solve [matching_equation Gamma S M TYPING].

Corollary match_term_most_general (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (sigma : HOPU.assignment (L := L_H))
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  (RUN : match_term Gamma S M TYPING GROUND = HOPU.answer_solved sigma)
  : HOPU.most_general [matching_equation Gamma S M TYPING] sigma.
Proof.
  eapply HOPUSolver.solve_most_general. exact RUN.
Qed.

Lemma match_term_sound (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (sigma : HOPU.assignment (L := L_H))
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  (CONDITION : S.(schema_condition) sigma)
  (RUN : match_term Gamma S M TYPING GROUND = HOPU.answer_solved sigma)
  : instance Gamma S M.
Proof.
  obtain [TYPED SOLVES GENERAL] with RUN by match_term_most_general.
  eapply instance_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | ].
  now rewrite <- matching_equation_solves with (TYPING := TYPING).
Qed.

Lemma of_term_pattern (Gamma : ctx schema_language) (M : trm schema_language)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  : schema_patternb Gamma (of_term Gamma M TYPING) = true.
Proof.
  rewrite schema_patternb_spec. unfold normal_schema_body.
  apply HOPUInvariants.ground_normal_pattern with (A := ExternalSyntax.frm_type (V := V)); [apply semantic_normalise_normal | ].
  now apply HOPUInvariants.semantic_normalise_ground.
Qed.

Lemma match_term_complete (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  (PATTERN : schema_patternb Gamma S = true)
  (INSTANCE : instance Gamma S M)
  : exists sigma : HOPU.assignment (L := L_H), match_term Gamma S M TYPING GROUND = HOPU.answer_solved sigma /\ HOPU.most_general [matching_equation Gamma S M TYPING] sigma.
Proof.
  destruct INSTANCE as [sigma TYPED CONDITION EQUAL].
  apply unify_complete with (sigma := sigma).
  - exact PATTERN.
  - now apply of_term_pattern.
  - exact TYPED.
  - now setoid_rewrite matching_equation_solves.
Qed.

Corollary match_term_failure (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (reason : HOPU.kernel_failure (L := L_H))
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  (PATTERN : schema_patternb Gamma S = true)
  (RUN : match_term Gamma S M TYPING GROUND = HOPU.answer_failed reason)
  : ~ instance Gamma S M.
Proof.
  intros INSTANCE. obtain (sigma & RUN' & GENERAL) with TYPING GROUND PATTERN INSTANCE by match_term_complete. congruence.
Qed.

(** This contract concerns raw beta-eta normal forms. It performs no
    interpretation-specific expansion of derived connectives. *)

Definition anchored (Gamma : ctx schema_language) (S : schema Gamma) : Prop :=
  forall X : HOPU.meta (L := L_H), In X (HOPU.metas (normal_schema_body Gamma S)) -> HOPUSolver.accessible_anchor Gamma X (normal_schema_body Gamma S).

Definition anchoredb (Gamma : ctx schema_language) (S : schema Gamma) : bool :=
  forallb (fun X : HOPU.meta (L := L_H) => HOPU.meta_member X (HOPUSolver.accessible_metas Gamma (normal_schema_body Gamma S))) (HOPU.metas (normal_schema_body Gamma S)).

Lemma anchoredb_spec (Gamma : ctx schema_language) (S : schema Gamma)
  : anchoredb Gamma S = true <-> anchored Gamma S.
Proof.
  unfold anchoredb, anchored. rewrite forallb_forall. split; intros COVER X IN.
  - rewrite <- HOPUSolver.accessible_metas_spec. rewrite <- HOPU.meta_member_spec. now apply COVER.
  - rewrite HOPU.meta_member_spec. rewrite HOPUSolver.accessible_metas_spec. now apply COVER.
Qed.

Lemma matching_equation_ground (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  : HOPUSolver.matching_problem [matching_equation Gamma S M TYPING].
Proof.
  intros E IN. simpl in IN. destruct IN as [<- | IN]; [ | contradiction].
  change (HOPU.metas (semantic_normalise Gamma M (ExternalSyntax.frm_type (V := V)) TYPING) = []).
  now apply HOPUInvariants.semantic_normalise_ground.
Qed.

Lemma matching_equation_support (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  : HOPUSolver.normalised_support [matching_equation Gamma S M TYPING] = HOPU.metas (normal_schema_body Gamma S).
Proof.
  change ((HOPU.metas (normal_schema_body Gamma S) ++ HOPU.metas (semantic_normalise Gamma M (ExternalSyntax.frm_type (V := V)) TYPING)) ++ [] = HOPU.metas (normal_schema_body Gamma S)).
  rewrite HOPUInvariants.semantic_normalise_ground with (M := M) by exact GROUND. now rewrite !app_nil_r.
Qed.

Lemma matching_equation_anchored (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  : HOPUSolver.anchored [matching_equation Gamma S M TYPING] <-> anchored Gamma S.
Proof.
  unfold HOPUSolver.anchored, anchored. rewrite matching_equation_support by exact GROUND. split; intros COVER X IN.
  - obtain [E MEMBER ANCHOR] with IN by COVER. simpl in MEMBER. destruct MEMBER as [<- | MEMBER]; [exact ANCHOR | contradiction].
  - econs; [now left | ]. now apply COVER.
Qed.

Lemma match_term_anchored_complete_of_solves (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (sigma : HOPU.assignment (L := L_H))
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  (ANCHORED : anchoredb Gamma S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation Gamma S M TYPING])
  : exists sigma' : HOPU.assignment (L := L_H), match_term Gamma S M TYPING GROUND = HOPU.answer_solved sigma' /\ HOPU.most_general [matching_equation Gamma S M TYPING] sigma'.
Proof.
  eapply HOPUSolver.solve_anchored_complete; [now apply matching_equation_ground | | exact TYPED | exact SOLVES].
  rewrite matching_equation_anchored; [ | exact GROUND]. now rewrite <- anchoredb_spec.
Qed.

Lemma match_term_anchored_complete (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language)
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  (ANCHORED : anchoredb Gamma S = true)
  (INSTANCE : instance Gamma S M)
  : exists sigma : HOPU.assignment (L := L_H), match_term Gamma S M TYPING GROUND = HOPU.answer_solved sigma /\ HOPU.most_general [matching_equation Gamma S M TYPING] sigma.
Proof.
  destruct INSTANCE as [sigma TYPED CONDITION EQUAL].
  eapply match_term_anchored_complete_of_solves; [exact ANCHORED | exact TYPED | ].
  rewrite matching_equation_solves; [exact EQUAL | exact GROUND | exact TYPED].
Qed.

Corollary match_term_anchored_failure (Gamma : ctx schema_language) (S : schema Gamma) (M : trm schema_language) (reason : HOPU.kernel_failure (L := L_H))
  (TYPING : Typing Gamma M (ExternalSyntax.frm_type (V := V)))
  (GROUND : HOPU.metas M = [])
  (ANCHORED : anchoredb Gamma S = true)
  (RUN : match_term Gamma S M TYPING GROUND = HOPU.answer_failed reason)
  : ~ instance Gamma S M.
Proof.
  intros INSTANCE. obtain (sigma & RUN' & GENERAL) with TYPING GROUND ANCHORED INSTANCE by match_term_anchored_complete. congruence.
Qed.

End SCHEMATA.

#[global] Arguments mk_schema {V} (Gamma) & (schema_body) (schema_typing) (schema_condition).
#[global] Arguments schema_body {V} {Gamma}.
#[global] Arguments schema_typing {V} {Gamma}.
#[global] Arguments schema_condition {V} {Gamma}.

End ExternalSchema.
