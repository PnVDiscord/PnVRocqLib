Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.System.P.
Require Import PnV.Math.ThN.
Require Import PnV.Data.Vector.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUInvariants.
Require Import PnV.System.HOPUSolver.
Require Import PnV.System.Copy.
Require Import PnV.System.CopySolver.
Require Export PnV.System.FolExternal.

#[global] Arguments ChurchStyleStlc.Con_trm {L} & (c).
#[global] Arguments ChurchStyleStlc.App_trm {L} & (e1) (e2).
#[global] Arguments ChurchStyleStlc.Lam_trm {L} & (y) (ty) (e1).
#[global] Arguments HOPU.external {L} & (c).

(** The language index guides coercions;
    the variable representation remains definitionally equal to that of BasicFol. *)
Definition ivar' (L : InternalSyntax.language) : Set :=
  InternalSyntax.ivar.

#[global]
Coercion named_var (nm : name) : ivar :=
  un_name nm.

#[global]
Instance Similarity_name_ivar : Similarity Name.t ivar :=
  fun nm : name => fun x : ivar => named_var nm = x.

#[global] Identity Coercion ivar'_ivar : ivar' >-> InternalSyntax.ivar.

Module FolSyntaxNotations.

(** The source variable carries its language. Applications may additionally
    declare local coercions from names into their fixed term languages. *)
#[global]
Coercion ivar_trm {L : InternalSyntax.language} (x : ivar' L) : InternalSyntax.trm L :=
  InternalSyntax.Var_trm x.

#[projections(primitive)]
Class isFormula (L : InternalSyntax.language) (F : Type@{Set_u}) : Type :=
  { term_type : Type@{Set_u}
  ; neg (p : F) : F
  ; imp (p : F) (p' : F) : F
  ; all (x : ivar' L) (p : F) : F
  ; equal (t : term_type) (t' : term_type) : F
  }.

#[global] Arguments term_type {L} {F} {isFormula}.
#[global] Arguments neg {L} {F} {isFormula} & p.
#[global] Arguments imp {L} {F} {isFormula} & p p'.
#[global] Arguments all {L} {F} {isFormula} & x p.
#[global] Arguments equal {L} {F} {isFormula} & t t'.
#[global] Hint Mode isFormula - + : typeclass_instances.

Definition conj {L : InternalSyntax.language} {F : Type} `{F_isFormula : isFormula L F} (p : F) (p' : F) : F :=
  neg (imp p (neg p')).

Definition disj {L : InternalSyntax.language} {F : Type} `{F_isFormula : isFormula L F} (p : F) (p' : F) : F :=
  neg (conj (neg p) (neg p')).

Definition iff {L : InternalSyntax.language} {F : Type} `{F_isFormula : isFormula L F} (p : F) (p' : F) : F :=
  conj (imp p p') (imp p' p).

Definition exs {L : InternalSyntax.language} {F : Type} `{F_isFormula : isFormula L F} (x : ivar' L) (p : F) : F :=
  neg (all x (neg p)).

#[global] Arguments conj {L} {F} {F_isFormula} & p p'.
#[global] Arguments disj {L} {F} {F_isFormula} & p p'.
#[global] Arguments iff {L} {F} {F_isFormula} & p p'.
#[global] Arguments exs {L} {F} {F_isFormula} & x p.

#[global]
Instance frm_isFormula {L : InternalSyntax.language} : isFormula L (InternalSyntax.frm L) :=
  { term_type := InternalSyntax.trm L
  ; neg := InternalSyntax.Neg_frm
  ; imp := InternalSyntax.Imp_frm
  ; all := InternalSyntax.All_frm
  ; equal := InternalSyntax.Eqn_frm
  }.

Notation "'∀' x , p" := (all x%name p) (in custom math_mode at level 10, x constr at level 0, p at level 10, right associativity) : math_scope.
Notation "'∃' x , p" := (exs x%name p) (in custom math_mode at level 10, x constr at level 0, p at level 10, right associativity) : math_scope.
Notation "¬ p" := (neg p) (in custom math_mode at level 3, right associativity) : math_scope.
Notation "p ∧ p'" := (conj p p') (in custom math_mode at level 4, right associativity) : math_scope.
Notation "p ∨ p'" := (disj p p') (in custom math_mode at level 5, right associativity) : math_scope.
Notation "p → p'" := (imp p p') (in custom math_mode at level 8, right associativity) : math_scope.
Notation "p ↔ p'" := (iff p p') (in custom math_mode at level 9, no associativity) : math_scope.
Notation "x = y" := (equal x%name y%name) (in custom math_mode at level 2, no associativity) : math_scope.

End FolSyntaxNotations.

Definition vocabulary_of (L : InternalSyntax.language) {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)} {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)} {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)} : vocabulary :=
  {|
    FolExternal.function_symbols := L.(InternalSyntax.function_symbols);
    FolExternal.constant_symbols := L.(InternalSyntax.constant_symbols);
    FolExternal.relation_symbols := L.(InternalSyntax.relation_symbols);
    FolExternal.function_arity := L.(InternalSyntax.function_arity_table);
    FolExternal.relation_arity := L.(InternalSyntax.relation_arity_table);
    FolExternal.function_symbols_hasEqDec := function_symbols_hasEqDec;
    FolExternal.constant_symbols_hasEqDec := constant_symbols_hasEqDec;
    FolExternal.relation_symbols_hasEqDec := relation_symbols_hasEqDec
  |}.

Module FolViewer.

Import ChurchStyleStlc1.
Import ExternalSyntax.

Section ENCODING.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.

#[local] Abbreviation L_H := (fol_hoas (V := vocabulary_of L)).

Definition trm_type : typ L_H :=
  ExternalSyntax.trm_type.

Definition trms_type : nat -> typ L_H :=
  ExternalSyntax.trms_type.

Definition frm_type : typ L_H :=
  ExternalSyntax.frm_type.

Fixpoint encode_trm (t : InternalSyntax.trm L) : trm L_H :=
  match t with
  | InternalSyntax.Var_trm x => Var_trm (mk_name x)
  | InternalSyntax.Fun_trm f ts => App_trm (Con_trm (Function_symbol f)) (encode_trms ts)
  | InternalSyntax.Con_trm c => Con_trm (Constant_symbol c)
  end
with encode_trms {n : nat} (ts : InternalSyntax.trms L n) : trm L_H :=
  match ts with
  | InternalSyntax.O_trms => Con_trm Nil_symbol
  | InternalSyntax.S_trms n t ts => App_trm (App_trm (Con_trm (Cons_symbol n)) (encode_trm t)) (encode_trms ts)
  end.

Fixpoint encode_frm (p : InternalSyntax.frm L) : trm L_H :=
  match p with
  | InternalSyntax.Rel_frm R ts => App_trm (Con_trm (Relation_symbol R)) (encode_trms ts)
  | InternalSyntax.Eqn_frm t t' => App_trm (App_trm (Con_trm Equality_symbol) (encode_trm t)) (encode_trm t')
  | InternalSyntax.Neg_frm p => App_trm (Con_trm Negation_symbol) (encode_frm p)
  | InternalSyntax.Imp_frm p p' => App_trm (App_trm (Con_trm Implication_symbol) (encode_frm p)) (encode_frm p')
  | InternalSyntax.All_frm x p => App_trm (Con_trm UniversalQuantifier_symbol) (Lam_trm (mk_name x) trm_type (encode_frm p))
  end.

Fixpoint decode_trm (M : trm L_H) {struct M} : option (InternalSyntax.trm L) :=
  match M with
  | Var_trm x => Some (InternalSyntax.Var_trm (un_name x))
  | Con_trm (Constant_symbol c) => Some (InternalSyntax.Con_trm c)
  | App_trm (Con_trm (Function_symbol f)) M =>
    fmap (InternalSyntax.Fun_trm f) (decode_trms (L.(InternalSyntax.function_arity_table) f) M)
  | _ => None
  end
with decode_trms (n : nat) (M : trm L_H) {struct M} : option (InternalSyntax.trms L n) :=
  match n as n' return option (InternalSyntax.trms L n') with
  | O =>
    match M with
    | Con_trm Nil_symbol => Some InternalSyntax.O_trms
    | _ => None
    end
  | S n =>
    match M with
    | App_trm (App_trm (Con_trm (Cons_symbol n')) M) M' =>
      if Nat.eqb n n' then
        liftM2 (@InternalSyntax.S_trms L n) (decode_trm M) (decode_trms n M')
      else
        None
    | _ => None
    end
  end.

Fixpoint decode_frm (M : trm L_H) {struct M} : option (InternalSyntax.frm L) :=
  match M with
  | Con_trm Contradiction_symbol => Some InternalSyntax.Bot_frm
  | App_trm (Con_trm (Relation_symbol R)) M =>
    fmap (InternalSyntax.Rel_frm R) (decode_trms (L.(InternalSyntax.relation_arity_table) R) M)
  | App_trm (App_trm (Con_trm Equality_symbol) M) M' =>
    liftM2 (@InternalSyntax.Eqn_frm L) (decode_trm M) (decode_trm M')
  | App_trm (Con_trm Negation_symbol) M =>
    fmap InternalSyntax.Neg_frm (decode_frm M)
  | App_trm (App_trm (Con_trm Conjunction_symbol) M) M' =>
    liftM2 (@InternalSyntax.Con_frm L) (decode_frm M) (decode_frm M')
  | App_trm (App_trm (Con_trm Disjunction_symbol) M) M' =>
    liftM2 (@InternalSyntax.Dis_frm L) (decode_frm M) (decode_frm M')
  | App_trm (App_trm (Con_trm Implication_symbol) M) M' =>
    liftM2 (@InternalSyntax.Imp_frm L) (decode_frm M) (decode_frm M')
  | App_trm (App_trm (Con_trm Biconditional_symbol) M) M' =>
    liftM2 (@InternalSyntax.Iff_frm L) (decode_frm M) (decode_frm M')
  | App_trm (Con_trm UniversalQuantifier_symbol) (Lam_trm x A M) =>
    if Prelude.eqb A trm_type then
      fmap (InternalSyntax.All_frm (un_name x)) (decode_frm M)
    else
      None
  | App_trm (Con_trm ExistentialQuantifier_symbol) (Lam_trm x A M) =>
    if Prelude.eqb A trm_type then
      fmap (InternalSyntax.Exs_frm (un_name x)) (decode_frm M)
    else
      None
  | _ => None
  end.

Lemma decode_encode_trm (t : InternalSyntax.trm L)
  : decode_trm (encode_trm t) = Some t
with decode_encode_trms (n : nat) (ts : InternalSyntax.trms L n)
  : decode_trms n (encode_trms ts) = Some ts.
Proof.
  - destruct t as [x | f ts | c]; simpl.
    + reflexivity.
    + rewrite decode_encode_trms. reflexivity.
    + reflexivity.
  - destruct ts as [ | n t ts]; simpl.
    + reflexivity.
    + rewrite Nat.eqb_refl, decode_encode_trm, decode_encode_trms. reflexivity.
Qed.

Lemma decode_encode_frm (p : InternalSyntax.frm L)
  : decode_frm (encode_frm p) = Some p.
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; simpl.
  - rewrite decode_encode_trms. reflexivity.
  - rewrite decode_encode_trm, decode_encode_trm. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH, IH'. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Corollary encode_trm_injective (t : InternalSyntax.trm L) (t' : InternalSyntax.trm L)
  (EQ : encode_trm t = encode_trm t')
  : t = t'.
Proof.
  apply f_equal with (f := decode_trm) in EQ. rewrite decode_encode_trm, decode_encode_trm in EQ. congruence.
Qed.

Corollary encode_frm_injective (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L)
  (EQ : encode_frm p = encode_frm p')
  : p = p'.
Proof.
  apply f_equal with (f := decode_frm) in EQ. rewrite decode_encode_frm, decode_encode_frm in EQ. congruence.
Qed.

Definition covers (Gamma : ctx L_H) (xs : list (ivar' L)) : Type :=
  forall x : ivar' L, In x xs -> Lookup (mk_name x) trm_type Gamma.

Corollary covers_app_l (Gamma : ctx L_H) (xs : list (ivar' L)) (xs' : list (ivar' L))
  (COVERS : covers Gamma (xs ++ xs'))
  : covers Gamma xs.
Proof.
  intros x IN. apply COVERS. apply in_or_app. now left.
Defined.

Corollary covers_app_r (Gamma : ctx L_H) (xs : list (ivar' L)) (xs' : list (ivar' L))
  (COVERS : covers Gamma (xs ++ xs'))
  : covers Gamma xs'.
Proof.
  intros x IN. apply COVERS. apply in_or_app. now right.
Defined.

Lemma covers_remove (Gamma : ctx L_H) (x : ivar' L) (xs : list (ivar' L))
  (COVERS : covers Gamma (remove InternalSyntax.ivar_hasEqDec x xs))
  : covers ((mk_name x, trm_type) :: Gamma) xs.
Proof.
  intros x' IN. destruct (Nat.eq_dec x' x) as [EQ | NE].
  - subst x'. econs 1; reflexivity.
  - econs 2.
    + rewrite Name.ne_iff. intros EQ. apply NE. now injection EQ.
    + apply COVERS. apply in_in_remove; assumption.
Defined.

Lemma encode_trm_typing (t : InternalSyntax.trm L)
  : forall Gamma : ctx L_H, covers Gamma (InternalSyntax.fvs_trm t) -> Typing Gamma (encode_trm t) trm_type
with encode_trms_typing (n : nat) (ts : InternalSyntax.trms L n)
  : forall Gamma : ctx L_H, covers Gamma (InternalSyntax.fvs_trms ts) -> Typing Gamma (encode_trms ts) (trms_type n).
Proof.
  - destruct t as [x | f ts | c]; intros Gamma COVERS; simpl in *.
    + econs 1. apply COVERS. now left.
    + eapply App_typ with (ty1 := trms_type (L.(InternalSyntax.function_arity_table) f)).
      * exact (@Con_typ L_H Gamma (Function_symbol f)).
      * apply encode_trms_typing. exact COVERS.
    + econs 4.
  - destruct ts as [ | n t ts]; intros Gamma COVERS; simpl in *.
    + econs 4.
    + econs 2.
      * econs 2.
        { exact (@Con_typ L_H Gamma (Cons_symbol n)). }
        { apply encode_trm_typing. eapply covers_app_l. exact COVERS. }
      * apply encode_trms_typing. eapply covers_app_r. exact COVERS.
Defined.

Lemma encode_frm_typing (p : InternalSyntax.frm L)
  : forall Gamma : ctx L_H, covers Gamma (InternalSyntax.fvs_frm p) -> Typing Gamma (encode_frm p) frm_type.
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros Gamma COVERS; simpl in *.
  - econs 2.
    + exact (@Con_typ L_H Gamma (Relation_symbol R)).
    + apply encode_trms_typing. exact COVERS.
  - econs 2.
    + econs 2.
      * exact (@Con_typ L_H Gamma Equality_symbol).
      * apply encode_trm_typing. eapply covers_app_l. exact COVERS.
    + apply encode_trm_typing. eapply covers_app_r. exact COVERS.
  - econs 2.
    + exact (@Con_typ L_H Gamma Negation_symbol).
    + apply IH. exact COVERS.
  - econs 2.
    + econs 2.
      * exact (@Con_typ L_H Gamma Implication_symbol).
      * apply IH. eapply covers_app_l. exact COVERS.
    + apply IH'. eapply covers_app_r. exact COVERS.
  - econs 2.
    + exact (@Con_typ L_H Gamma UniversalQuantifier_symbol).
    + econs 3. apply IH. apply covers_remove. exact COVERS.
Defined.

Definition variable_context : list (ivar' L) -> ctx L_H :=
  map (fun x => (mk_name x, trm_type)).

Lemma variable_context_covers (xs : list (ivar' L))
  : covers (variable_context xs) xs.
Proof.
  induction xs as [ | x xs IH]; intros x' IN; simpl in *.
  - contradiction.
  - destruct (Nat.eq_dec x' x) as [EQ | NE].
    + subst x'. econs 1; reflexivity.
    + econs 2.
      * rewrite Name.ne_iff. intros EQ. apply NE. now injection EQ.
      * apply IH. destruct IN as [EQ | IN]; [congruence | exact IN].
Defined.

Corollary encode_frm_infer (p : InternalSyntax.frm L)
  : TypeInfer (variable_context (InternalSyntax.fvs_frm p)) (encode_frm p) = Some frm_type.
Proof.
  apply TypeInfer_eq_Some_intro. apply encode_frm_typing. apply variable_context_covers.
Qed.

Lemma encode_trm_normal (t : InternalSyntax.trm L)
  : forall Gamma : ctx L_H, covers Gamma (InternalSyntax.fvs_trm t) -> typNf Gamma (encode_trm t) trm_type
with encode_trms_normal (n : nat) (ts : InternalSyntax.trms L n)
  : forall Gamma : ctx L_H, covers Gamma (InternalSyntax.fvs_trms ts) -> typNf Gamma (encode_trms ts) (trms_type n).
Proof.
  - destruct t as [x | f ts | c]; intros Gamma COVERS; simpl in *.
    + eapply typNf_of_typNe; [ | reflexivity]. eapply typNe_Var. apply COVERS. now left.
    + eapply typNf_of_typNe; [ | reflexivity].
      eapply typNe_App with (ty := trms_type (L.(InternalSyntax.function_arity_table) f)).
      * eapply typNe_Con. reflexivity.
      * apply encode_trms_normal. exact COVERS.
    + eapply typNf_of_typNe; [ | reflexivity]. eapply typNe_Con. reflexivity.
  - destruct ts as [ | n t ts]; intros Gamma COVERS; simpl in *.
    + eapply typNf_of_typNe; [ | reflexivity]. eapply typNe_Con. reflexivity.
    + eapply typNf_of_typNe; [ | reflexivity].
      eapply typNe_App with (ty := trms_type n).
      * eapply typNe_App with (ty := trm_type).
        { eapply typNe_Con. reflexivity. }
        { apply encode_trm_normal. eapply covers_app_l. exact COVERS. }
      * apply encode_trms_normal. eapply covers_app_r. exact COVERS.
Qed.

Lemma encode_frm_normal (p : InternalSyntax.frm L)
  : forall Gamma : ctx L_H, covers Gamma (InternalSyntax.fvs_frm p) -> typNf Gamma (encode_frm p) frm_type.
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros Gamma COVERS; simpl in *.
  - eapply typNf_of_typNe; [ | reflexivity].
    eapply typNe_App with (ty := trms_type (L.(InternalSyntax.relation_arity_table) R)).
    + eapply typNe_Con. reflexivity.
    + apply encode_trms_normal. exact COVERS.
  - eapply typNf_of_typNe; [ | reflexivity]. eapply typNe_App with (ty := trm_type).
    + eapply typNe_App with (ty := trm_type).
      * eapply typNe_Con. reflexivity.
      * apply encode_trm_normal. eapply covers_app_l. exact COVERS.
    + apply encode_trm_normal. eapply covers_app_r. exact COVERS.
  - eapply typNf_of_typNe; [ | reflexivity]. eapply typNe_App with (ty := frm_type).
    + eapply typNe_Con. reflexivity.
    + apply IH. exact COVERS.
  - eapply typNf_of_typNe; [ | reflexivity]. eapply typNe_App with (ty := frm_type).
    + eapply typNe_App with (ty := frm_type).
      * eapply typNe_Con. reflexivity.
      * apply IH. eapply covers_app_l. exact COVERS.
    + apply IH'. eapply covers_app_r. exact COVERS.
  - eapply typNf_of_typNe; [ | reflexivity]. eapply typNe_App with (ty := (trm_type -> frm_type)%typ).
    + eapply typNe_Con. reflexivity.
    + eapply typNf_Lam. apply IH. apply covers_remove. exact COVERS.
Qed.

Lemma encode_frm_NbE (Gamma : ctx L_H) (p : InternalSyntax.frm L)
  (COVERS : covers Gamma (InternalSyntax.fvs_frm p))
  : alpha_equiv (NbE (encode_frm p) (encode_frm_typing p Gamma COVERS)) (encode_frm p).
Proof.
  rewrite <- typNf_equality_iff_alpha with (Gamma := Gamma) (A := frm_type).
  - apply equality_symmetric. apply NbE_sound.
  - apply NbE_typNf.
  - apply encode_frm_normal. exact COVERS.
Qed.

Lemma encode_trm_FVs (t : InternalSyntax.trm L)
  : FVs (encode_trm t) = map mk_name (InternalSyntax.fvs_trm t)
with encode_trms_FVs (n : nat) (ts : InternalSyntax.trms L n)
  : FVs (encode_trms ts) = map mk_name (InternalSyntax.fvs_trms ts).
Proof.
  - destruct t as [x | f ts | c]; simpl.
    + reflexivity.
    + apply encode_trms_FVs.
    + reflexivity.
  - destruct ts as [ | n t ts]; simpl.
    + reflexivity.
    + rewrite encode_trm_FVs, encode_trms_FVs. change (map mk_name (InternalSyntax.fvs_trm t) ++ map mk_name (InternalSyntax.fvs_trms ts) = map mk_name (InternalSyntax.fvs_trm t ++ InternalSyntax.fvs_trms ts)). now rewrite map_app.
Qed.

Lemma encode_frm_FVs (p : InternalSyntax.frm L)
  : FVs (encode_frm p) = map mk_name (InternalSyntax.fvs_frm p).
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; simpl.
  - apply encode_trms_FVs.
  - rewrite encode_trm_FVs, encode_trm_FVs, map_app. reflexivity.
  - exact IH.
  - rewrite IH, IH', map_app. reflexivity.
  - rewrite IH. apply remove_map_injective. intros x' x'' EQ. now injection EQ.
Qed.

Definition lift_subst (s : InternalSyntax.subst L) : subst L_H :=
  fun x => encode_trm (s (un_name x)).

Lemma lift_subst_cons (s : InternalSyntax.subst L) (x : ivar' L) (x' : ivar' L) (x'' : name)
  : lift_subst (InternalSyntax.cons_subst x (InternalSyntax.Var_trm x') s) x'' = cons_subst (mk_name x) (Var_trm (mk_name x')) (lift_subst s) x''.
Proof.
  destruct x'' as [x'']. unfold lift_subst, InternalSyntax.cons_subst, cons_subst. simpl.
  des_ifs; congruence.
Qed.

Lemma encode_chi (s : InternalSyntax.subst L) (p : InternalSyntax.frm L)
  : chi (lift_subst s) (encode_frm p) = mk_name (InternalSyntax.chi_frm s p).
Proof.
  assert (MAXS : forall xs : list nat, un_name (Name.maxs (map mk_name xs)) = maxs xs).
  { intros xs. induction xs as [ | x xs IH]; simpl; [reflexivity | ].
    unfold Name.max. simpl. now rewrite IH.
  }
  assert (BOUND : forall xs : list nat, un_name (Name.maxs (concat (map (fun x => FVs (encode_trm (s x))) xs))) = maxs (map (fun x => InternalSyntax.last_ivar_trm (s x)) xs)).
  { intros xs. induction xs as [ | x xs IH]; simpl; [reflexivity | ].
    rewrite Name.maxs_app, IH, encode_trm_FVs, MAXS. reflexivity.
  }
  unfold chi, InternalSyntax.chi_frm. rewrite encode_frm_FVs.
  change (Name.succ_name (Name.maxs (concat (map (fun x => FVs (lift_subst s x)) (map mk_name (InternalSyntax.fvs_frm p))))) = mk_name (un_name (Name.succ_name (mk_name (maxs (map (fun x => InternalSyntax.last_ivar_trm (s x)) (InternalSyntax.fvs_frm p))))))).
  assert (EQ : Name.maxs (concat (map (fun x => FVs (lift_subst s x)) (map mk_name (InternalSyntax.fvs_frm p)))) = mk_name (maxs (map (fun x => InternalSyntax.last_ivar_trm (s x)) (InternalSyntax.fvs_frm p)))).
  { apply un_name_inj. change (un_name (Name.maxs (concat (map (fun x => FVs (lift_subst s x)) (map mk_name (InternalSyntax.fvs_frm p))))) = maxs (map (fun x => InternalSyntax.last_ivar_trm (s x)) (InternalSyntax.fvs_frm p))).
    rewrite map_map. unfold lift_subst. simpl. rewrite BOUND. reflexivity.
  }
  rewrite EQ. destruct (Name.succ_name (mk_name (maxs (map (fun x => InternalSyntax.last_ivar_trm (s x)) (InternalSyntax.fvs_frm p))))). reflexivity.
Qed.

Lemma encode_subst_trm (t : InternalSyntax.trm L)
  : forall s : InternalSyntax.subst L, encode_trm (InternalSyntax.subst_trm s t) = subst_trm (lift_subst s) (encode_trm t)
with encode_subst_trms (n : nat) (ts : InternalSyntax.trms L n)
  : forall s : InternalSyntax.subst L, encode_trms (InternalSyntax.subst_trms s ts) = subst_trm (lift_subst s) (encode_trms ts).
Proof.
  - destruct t as [x | f ts | c]; intros s; simpl.
    + reflexivity.
    + change (@App_trm L_H (Con_trm (Function_symbol f)) (encode_trms (InternalSyntax.subst_trms s ts)) = App_trm (Con_trm (Function_symbol f)) (subst_trm (lift_subst s) (encode_trms ts))). rewrite encode_subst_trms. reflexivity.
    + reflexivity.
  - destruct ts as [ | n t ts]; intros s; simpl.
    + reflexivity.
    + change (@App_trm L_H (App_trm (Con_trm (Cons_symbol n)) (encode_trm (InternalSyntax.subst_trm s t))) (encode_trms (InternalSyntax.subst_trms s ts)) = App_trm (App_trm (Con_trm (Cons_symbol n)) (subst_trm (lift_subst s) (encode_trm t))) (subst_trm (lift_subst s) (encode_trms ts))). rewrite encode_subst_trm, encode_subst_trms. reflexivity.
Qed.

Lemma encode_subst_frm (p : InternalSyntax.frm L)
  : forall s : InternalSyntax.subst L, encode_frm (InternalSyntax.subst_frm s p) = subst_trm (lift_subst s) (encode_frm p).
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros s; simpl.
  - rewrite encode_subst_trms. reflexivity.
  - rewrite encode_subst_trm, encode_subst_trm. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH, IH'. reflexivity.
  - rewrite IH.
    pose proof (encode_chi s (InternalSyntax.All_frm x p)) as CHI.
    change (chi (lift_subst s) (Lam_trm (mk_name x) trm_type (encode_frm p)) = mk_name (InternalSyntax.chi_frm s (InternalSyntax.All_frm x p))) in CHI.
    rewrite CHI. f_equal. f_equal. apply equiv_subst_implies_subst_same. intros x' FREE.
    apply lift_subst_cons.
Qed.

Corollary encode_subst_nil (p : InternalSyntax.frm L)
  : encode_frm (InternalSyntax.subst_frm InternalSyntax.nil_subst p) = subst_trm nil_subst (encode_frm p).
Proof.
  rewrite encode_subst_frm. apply equiv_subst_implies_subst_same. intros [x] FREE. reflexivity.
Qed.

Lemma encode_frm_alpha_iff (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L)
  : alpha_equiv (encode_frm p) (encode_frm p') <-> InternalSyntax.alpha_equiv p p'.
Proof.
  unfold alpha_equiv. rewrite <- encode_subst_nil, <- encode_subst_nil.
  rewrite InternalSyntax.alpha_equiv_iff_subst_nil_eq. split.
  - intros EQ. now apply encode_frm_injective.
  - intros EQ. now rewrite EQ.
Qed.

Definition decode_canonical_frm (M : trm L_H) : option (InternalSyntax.frm L) :=
  decode_frm (subst_trm nil_subst M).

Corollary decode_canonical_frm_alpha (M : trm L_H) (M' : trm L_H)
  (ALPHA : alpha_equiv M M')
  : decode_canonical_frm M = decode_canonical_frm M'.
Proof.
  unfold decode_canonical_frm, alpha_equiv in *. now rewrite ALPHA.
Qed.

Corollary decode_canonical_encode_frm (p : InternalSyntax.frm L)
  : decode_canonical_frm (encode_frm p) = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p).
Proof.
  unfold decode_canonical_frm. rewrite <- encode_subst_nil. apply decode_encode_frm.
Qed.

Lemma decode_canonical_NbE_encode_frm (Gamma : ctx L_H) (p : InternalSyntax.frm L)
  (COVERS : covers Gamma (InternalSyntax.fvs_frm p))
  : decode_canonical_frm (NbE (encode_frm p) (encode_frm_typing p Gamma COVERS)) = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p).
Proof.
  rewrite decode_canonical_frm_alpha with (M' := encode_frm p) by apply encode_frm_NbE.
  apply decode_canonical_encode_frm.
Qed.

Lemma decode_canonical_NbE_encode_frm_alpha (Gamma : ctx L_H) (p : InternalSyntax.frm L)
  (COVERS : covers Gamma (InternalSyntax.fvs_frm p))
  : exists p' : InternalSyntax.frm L, decode_canonical_frm (NbE (encode_frm p) (encode_frm_typing p Gamma COVERS)) = Some p' /\ InternalSyntax.alpha_equiv p' p.
Proof.
  exists (InternalSyntax.subst_frm InternalSyntax.nil_subst p). split.
  - apply decode_canonical_NbE_encode_frm.
  - apply InternalSyntax.subst_nil_frm. intros x FREE. reflexivity.
Qed.

Corollary encode_Bot_frm
  : HOPU.embed (encode_frm InternalSyntax.Bot_frm) = FolCanonical.bot.
Proof.
  reflexivity.
Qed.

Lemma expand_embed_encode_trm (t : InternalSyntax.trm L)
  : FolCanonical.expand (HOPU.embed (encode_trm t)) = HOPU.embed (encode_trm t)
with expand_embed_encode_trms (n : nat) (ts : InternalSyntax.trms L n)
  : FolCanonical.expand (HOPU.embed (encode_trms ts)) = HOPU.embed (encode_trms ts).
Proof.
  - destruct t; simpl; try reflexivity. now rewrite expand_embed_encode_trms.
  - destruct ts; simpl; try reflexivity. now rewrite expand_embed_encode_trm, expand_embed_encode_trms.
Qed.

Lemma expand_embed_encode_frm (p : InternalSyntax.frm L)
  : FolCanonical.expand (HOPU.embed (encode_frm p)) = HOPU.embed (encode_frm p).
Proof.
  induction p; simpl; try reflexivity; try congruence.
  - now rewrite expand_embed_encode_trms.
  - now rewrite !expand_embed_encode_trm.
Qed.

End ENCODING.

End FolViewer.

Module FolCanonicalSound.

Import ChurchStyleStlc1.
Import ExternalSyntax.
Import FolCanonical.

Section NORMAL_EXPANSION.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.

#[local] Abbreviation L_H := (fol_hoas (V := vocabulary_of L)).
#[local] Abbreviation L_E := (HOPU.extended_language (L := L_H)).

Fixpoint expand_normal (M : trm L_E) : trm L_E :=
  match M with
  | Con_trm (HOPU.external Contradiction_symbol) => HOPU.embed (FolViewer.encode_frm InternalSyntax.Bot_frm)
  | App_trm (App_trm (Con_trm (HOPU.external Conjunction_symbol)) M) M' => conj (expand_normal M) (expand_normal M')
  | App_trm (App_trm (Con_trm (HOPU.external Disjunction_symbol)) M) M' => disj (expand_normal M) (expand_normal M')
  | App_trm (App_trm (Con_trm (HOPU.external Biconditional_symbol)) M) M' => iff (expand_normal M) (expand_normal M')
  | App_trm (Con_trm (HOPU.external ExistentialQuantifier_symbol)) (Lam_trm x A M) => neg (all x A (neg (expand_normal M)))
  | App_trm M M' => App_trm (expand_normal M) (expand_normal M')
  | Lam_trm x A M => Lam_trm x A (expand_normal M)
  | _ => M
  end.

Lemma expand_normal_metas (M : trm L_E) (X : HOPU.meta (L := L_H))
  : In X (HOPU.metas (expand_normal M)) <-> In X (HOPU.metas M).
Proof.
  induction M as [x | M IH M' IH' | x A M IH | [c | X']]; simpl; try tauto.
  - destruct M as [x | M M'' | x A M | [c | X']]; simpl in *; try tauto.
    + destruct M as [x | M M''' | x A M | [c | X']]; try destruct c; simpl in *; unfold conj, disj, iff, imp, neg in *; simpl in *; repeat rewrite in_app_iff in *; try tauto.
    + repeat rewrite in_app_iff. tauto.
    + destruct c; simpl in *; try tauto.
      destruct M'; simpl in *; tauto.
  - destruct c; simpl; tauto.
Qed.

Definition regular_symbol (c : fol_symbols (V := vocabulary_of L)) : bool :=
  match c with
  | Contradiction_symbol | Conjunction_symbol | Disjunction_symbol | Biconditional_symbol | ExistentialQuantifier_symbol => false
  | _ => true
  end.

Definition regular_head (M : trm L_E) : bool :=
  match fst (HOPU.spine M) with
  | Var_trm _ => true
  | Con_trm (HOPU.flexible _) => true
  | Con_trm (HOPU.external c) => regular_symbol c
  | _ => false
  end.

Lemma expand_normal_regular_app (M : trm L_E) (M' : trm L_E)
  (REGULAR : regular_head M = true)
  : expand_normal (App_trm M M') = App_trm (expand_normal M) (expand_normal M').
Proof.
  destruct M as [x | M M'' | x A M | [c | X]]; try reflexivity.
  - destruct M as [x | M M''' | x A M | [c | X]]; try reflexivity.
    destruct c; try reflexivity; discriminate REGULAR.
  - destruct c; try reflexivity; discriminate REGULAR.
Qed.

Corollary regular_head_app (M : trm L_E) (M' : trm L_E)
  : regular_head (App_trm M M') = regular_head M.
Proof.
  unfold regular_head. simpl. now destruct (HOPU.spine M).
Qed.

Lemma expand_normal_regular_apps (M : trm L_E) (Ms : list (trm L_E))
  (REGULAR : regular_head M = true)
  : expand_normal (HOPU.apps M Ms) = HOPU.apps (expand_normal M) (map expand_normal Ms).
Proof.
  revert M REGULAR. induction Ms as [ | M' Ms IH]; intros M REGULAR; simpl; [reflexivity | ].
  rewrite IH by now rewrite regular_head_app.
  rewrite expand_normal_regular_app by exact REGULAR. reflexivity.
Qed.

Lemma normal_arguments (Gamma : ctx L_E) (A : typ L_E) (Ms : list (trm L_E)) (A' : typ L_E)
  (TYPED : HOPU.spine_typing Gamma A Ms A')
  (NORMAL : Forall (fun M => exists A'', typNf Gamma M A'') Ms)
  : inhabited (HOPU.spine_normal Gamma A Ms A').
Proof.
  induction TYPED as [A | A A' A'' M Ms TYPING TYPED IH].
  - econs. econs.
  - inv NORMAL. destruct H1 as (A''' & NORMAL').
    obtain [TYPING'] with NORMAL' by typNf_Typing.
    obtain EQ with TYPING TYPING' by Typing_unique. subst A'''.
    obtain [NORMAL''] with H2 by IH.
    econs. econs; [exact NORMAL' | exact NORMAL''].
Qed.

Lemma spine_argument_height (M : trm L_E) (M' : trm L_E)
  (IN : In M' (snd (HOPU.spine M)))
  : trm_height M' < trm_height M.
Proof.
  induction M as [x | M IH M'' IH' | x A M IH | c]; simpl in IN |- *; try contradiction.
  destruct (HOPU.spine M) as [M''' Ms] eqn: SPINE. simpl in IN.
  rewrite in_app_iff in IN. destruct IN as [IN | [<- | IN]]; [ | lia | contradiction].
  obtain LT with IN by IH. lia.
Qed.

Definition expand_spine_typing (Gamma : ctx L_E) (A : typ L_E) (Ms : list (trm L_E)) (A' : typ L_E)
  (TYPED : HOPU.spine_typing Gamma A Ms A')
  : HOPU.spine_typing Gamma A (map FolCanonical.expand Ms) A'.
Proof.
  induction TYPED; simpl; econs; [now apply FolCanonical.expand_typing | exact IHTYPED].
Defined.

Lemma expand_normal_arguments (Gamma : ctx L_E) (A : typ L_E) (Ms : list (trm L_E)) (A' : typ L_E)
  (NORMAL : HOPU.spine_normal Gamma A Ms A')
  (CORRECT : forall M, In M Ms -> forall A'', typNf Gamma M A'' -> typNf Gamma (expand_normal M) A'' /\ (Gamma ⊢ FolCanonical.expand M = expand_normal M ⦂ A''))
  : inhabited (HOPU.spine_normal Gamma A (map expand_normal Ms) A') /\ Forall2 (HOPU.convertible Gamma) (map FolCanonical.expand Ms) (map expand_normal Ms).
Proof.
  induction NORMAL as [A | A A' A'' M Ms NORMAL NORMAL' IH]; simpl.
  - split; [ | econs]. econs. econs.
  - assert (IN : In M (M :: Ms)) by now left.
    obtain (NF & EQ) with IN NORMAL by CORRECT.
    assert (CORRECT' : forall M', In M' Ms -> forall A''', typNf Gamma M' A''' -> typNf Gamma (expand_normal M') A''' /\ (Gamma ⊢ FolCanonical.expand M' = expand_normal M' ⦂ A''')).
    { intros M' IN' A''' NF'. apply CORRECT; [now right | exact NF']. }
    obtain ([NFS] & EQS) with CORRECT' by IH. split.
    + econs. econs; [exact NF | exact NFS].
    + econs; [ | exact EQS]. eapply HOPU.convertible_intro with (A := A).
      * apply Typing_retraction. obtain [T] with NORMAL by typNf_Typing. econs. now apply FolCanonical.expand_typing.
      * apply Typing_retraction. now apply typNf_Typing.
      * exact EQ.
Qed.

Corollary neutral_head (Gamma : ctx L_E) (M : trm L_E) (A : typ L_E)
  (NORMAL : typNe Gamma M A)
  : match fst (HOPU.spine M) with Var_trm _ | Con_trm _ => True | _ => False end.
Proof.
  induction NORMAL; simpl; try exact I. destruct (HOPU.spine u); exact IHNORMAL.
Qed.

Corollary neg_normal (Gamma : ctx L_E) (M : trm L_E)
  (NORMAL : typNf Gamma M FolViewer.frm_type)
  : typNf Gamma (neg M) FolViewer.frm_type.
Proof.
  econs 1; [ | reflexivity]. econs 2; [ | exact NORMAL]. econs 3. reflexivity.
Qed.

Corollary imp_normal (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E)
  (NORMAL : typNf Gamma M FolViewer.frm_type)
  (NORMAL' : typNf Gamma M' FolViewer.frm_type)
  : typNf Gamma (imp M M') FolViewer.frm_type.
Proof.
  econs 1; [ | reflexivity]. econs 2; [ | exact NORMAL']. econs 2; [ | exact NORMAL]. econs 3. reflexivity.
Qed.

Lemma all_normal (Gamma : ctx L_E) (x : name) (M : trm L_E)
  (NORMAL : @typNf L_E ((x, FolViewer.trm_type) :: Gamma) M FolViewer.frm_type)
  : typNf Gamma (all x FolViewer.trm_type M) FolViewer.frm_type.
Proof.
  econs 1; [ | reflexivity]. econs 2.
  - econs 3. reflexivity.
  - econs 2. exact NORMAL.
Qed.

Definition neg_typing (Gamma : ctx L_E) (M : trm L_E) : Typing Gamma M FolViewer.frm_type -> Typing Gamma (neg M) FolViewer.frm_type :=
  @App_typ L_E Gamma (@Con_trm L_E (HOPU.external Negation_symbol)) M _ _ (@Con_typ L_E Gamma (HOPU.external Negation_symbol)).

Definition imp_typing (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E) (T : Typing Gamma M FolViewer.frm_type) : Typing Gamma M' FolViewer.frm_type -> Typing Gamma (imp M M') FolViewer.frm_type :=
  @App_typ L_E Gamma (@App_trm L_E (@Con_trm L_E (HOPU.external Implication_symbol)) M) M' _ _ (@App_typ L_E Gamma (@Con_trm L_E (HOPU.external Implication_symbol)) M _ _ (@Con_typ L_E Gamma (HOPU.external Implication_symbol)) T).

Definition conj_typing (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E) (T : Typing Gamma M FolViewer.frm_type) (T' : Typing Gamma M' FolViewer.frm_type) : Typing Gamma (conj M M') FolViewer.frm_type :=
  neg_typing Gamma _ (imp_typing Gamma M _ T (neg_typing Gamma M' T')).

Definition disj_typing (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E) (T : Typing Gamma M FolViewer.frm_type) (T' : Typing Gamma M' FolViewer.frm_type) : Typing Gamma (disj M M') FolViewer.frm_type :=
  neg_typing Gamma _ (conj_typing Gamma _ _ (neg_typing Gamma M T) (neg_typing Gamma M' T')).

Definition iff_typing (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E) (T : Typing Gamma M FolViewer.frm_type) (T' : Typing Gamma M' FolViewer.frm_type) : Typing Gamma (iff M M') FolViewer.frm_type :=
  conj_typing Gamma _ _ (imp_typing Gamma M M' T T') (imp_typing Gamma M' M T' T).

Lemma expanded_conj (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E)
  (T : Typing Gamma M FolViewer.frm_type)
  (T' : Typing Gamma M' FolViewer.frm_type)
  : Gamma ⊢ App_trm (App_trm (FolCanonical.symbol_expansion Conjunction_symbol) M) M' = conj M M' ⦂ FolViewer.frm_type.
Proof.
  eapply HOPU.sem_equality_complete with (T := @App_typ L_E Gamma _ M' _ _ (@App_typ L_E Gamma _ M _ _ (FolCanonical.symbol_expansion_typing_in (V := vocabulary_of L) Gamma Conjunction_symbol) T) T') (T' := conj_typing Gamma M M' T T').
  simpl. intros k. reflexivity.
Qed.

Lemma expanded_disj (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E)
  (T : Typing Gamma M FolViewer.frm_type)
  (T' : Typing Gamma M' FolViewer.frm_type)
  : Gamma ⊢ App_trm (App_trm (FolCanonical.symbol_expansion Disjunction_symbol) M) M' = disj M M' ⦂ FolViewer.frm_type.
Proof.
  eapply HOPU.sem_equality_complete with (T := @App_typ L_E Gamma _ M' _ _ (@App_typ L_E Gamma _ M _ _ (FolCanonical.symbol_expansion_typing_in (V := vocabulary_of L) Gamma Disjunction_symbol) T) T') (T' := disj_typing Gamma M M' T T').
  simpl. intros k. reflexivity.
Qed.

Lemma expanded_iff (Gamma : ctx L_E) (M : trm L_E) (M' : trm L_E)
  (T : Typing Gamma M FolViewer.frm_type)
  (T' : Typing Gamma M' FolViewer.frm_type)
  : Gamma ⊢ App_trm (App_trm (FolCanonical.symbol_expansion Biconditional_symbol) M) M' = iff M M' ⦂ FolViewer.frm_type.
Proof.
  eapply HOPU.sem_equality_complete with (T := @App_typ L_E Gamma _ M' _ _ (@App_typ L_E Gamma _ M _ _ (FolCanonical.symbol_expansion_typing_in (V := vocabulary_of L) Gamma Biconditional_symbol) T) T') (T' := iff_typing Gamma M M' T T').
  simpl. intros k. reflexivity.
Qed.

Definition all_typing (Gamma : ctx L_E) (x : name) (M : trm L_E) (T : @Typing L_E ((x, FolViewer.trm_type) :: Gamma) M FolViewer.frm_type) : Typing Gamma (all x FolViewer.trm_type M) FolViewer.frm_type :=
  @App_typ L_E Gamma (@Con_trm L_E (HOPU.external UniversalQuantifier_symbol)) (@Lam_trm L_E x FolViewer.trm_type M) _ _ (@Con_typ L_E Gamma (HOPU.external UniversalQuantifier_symbol)) (@Lam_typ L_E Gamma x M _ _ T).

Lemma expanded_exs (Gamma : ctx L_E) (x : name) (M : trm L_E)
  (T : @Typing L_E ((x, FolViewer.trm_type) :: Gamma) M FolViewer.frm_type)
  : Gamma ⊢ App_trm (FolCanonical.symbol_expansion ExistentialQuantifier_symbol) (@Lam_trm L_E x FolViewer.trm_type M) = neg (all x FolViewer.trm_type (neg M)) ⦂ FolViewer.frm_type.
Proof.
  eapply HOPU.sem_equality_complete with (T := @App_typ L_E Gamma _ _ _ _ (FolCanonical.symbol_expansion_typing_in (V := vocabulary_of L) Gamma ExistentialQuantifier_symbol) (@Lam_typ L_E Gamma x M _ _ T)) (T' := neg_typing Gamma _ (all_typing Gamma x _ (neg_typing _ M T))).
  simpl. intros k. reflexivity.
Qed.

Lemma regular_atom_expansion (M : trm L_E)
  (ATOM : match M with Var_trm _ | Con_trm _ => True | _ => False end)
  (REGULAR : regular_head M = true)
  : FolCanonical.expand M = M /\ expand_normal M = M.
Proof.
  destruct M as [x | M M' | x A M | [c | X]]; try contradiction; try now split.
  destruct c; try discriminate REGULAR; now split.
Qed.

Corollary atom_normal (Gamma : ctx L_E) (M : trm L_E) (A : typ L_E)
  (ATOM : match M with Var_trm _ | Con_trm _ => True | _ => False end)
  (TYPED : Typing Gamma M A)
  : typNe Gamma M A.
Proof.
  destruct M; try contradiction; inv TYPED; econs; eassumption || reflexivity.
Qed.

Lemma expand_normal_correct (M : trm L_E)
  : forall Gamma : ctx L_E, forall A : typ L_E, typNf Gamma M A -> typNf Gamma (expand_normal M) A /\ (Gamma ⊢ FolCanonical.expand M = expand_normal M ⦂ A).
Proof.
  pattern M. revert M. apply trm_height_lt_ind. intros M IH Gamma A NORMAL.
  destruct NORMAL as [M A NORMAL BASIC | x M A A' NORMAL].
  - pose proof (HOPU.spine_reconstruct M) as RECONSTRUCT.
    remember (fst (HOPU.spine M)) as M' eqn: HEAD.
    remember (snd (HOPU.spine M)) as Ms eqn: ARGS.
    assert (TERM : M = HOPU.apps M' Ms) by now symmetry.
    obtain [TYPED] with NORMAL by typNe_Typing.
    assert (TYPED' : Typing Gamma (HOPU.apps M' Ms) A) by now rewrite <- TERM.
    obtain [A' T_HEAD T_ARGS] with TYPED' by HOPU.typing_apps.
    assert (N_ARGS : Forall (fun M'' => exists A'', typNf Gamma M'' A'') Ms).
    { rewrite ARGS. eapply HOPUInvariants.typNe_spine_normal. exact NORMAL. }
    obtain [N_ARGS'] with T_ARGS N_ARGS by normal_arguments.
    assert (CORRECT : forall M'', In M'' Ms -> forall A'', typNf Gamma M'' A'' -> typNf Gamma (expand_normal M'') A'' /\ (Gamma ⊢ FolCanonical.expand M'' = expand_normal M'' ⦂ A'')).
    { intros M'' IN A'' NF. apply IH; [ | exact NF]. apply spine_argument_height. now rewrite <- ARGS. }
    obtain ([N_ARGS''] & EQ_ARGS) with N_ARGS' CORRECT by expand_normal_arguments.
    assert (EQUAL : Gamma ⊢ FolCanonical.expand M = HOPU.apps (FolCanonical.expand M') (map expand_normal Ms) ⦂ A).
    { rewrite TERM, FolCanonical.expand_apps.
      eapply HOPU.spine_typing_convertible_congr.
      - apply expand_spine_typing. exact T_ARGS.
      - exact EQ_ARGS.
      - apply equality_refl. now apply FolCanonical.expand_typing.
    }
    assert (ATOM : match M' with Var_trm _ | Con_trm _ => True | _ => False end).
    { rewrite HEAD. eapply neutral_head. exact NORMAL. }
    destruct (regular_head M') eqn: REGULAR.
    + obtain (EXPAND & EXPAND') with ATOM REGULAR by regular_atom_expansion. split.
      * rewrite TERM, expand_normal_regular_apps by exact REGULAR. rewrite EXPAND'. econs 1; [ | exact BASIC].
        eapply HOPU.spine_normal_neutral; [exact N_ARGS'' | ]. eapply atom_normal; eassumption.
      * rewrite EXPAND in EQUAL. rewrite TERM, expand_normal_regular_apps by exact REGULAR. rewrite EXPAND'. now rewrite <- TERM.
    + destruct M' as [x | M' M'' | x A'' M' | [c | X]]; try contradiction; try discriminate REGULAR.
      rewrite TERM in EQUAL |- *. clear HEAD ARGS RECONSTRUCT TERM.
      assert (TYPE : A' = @StlcLang.signature L_E (HOPU.external c)).
      { eapply Typing_unique; [exact T_HEAD | econs 4]. }
      subst A'. destruct c; try discriminate REGULAR.
      all: simpl in T_ARGS, N_ARGS', N_ARGS''.
      all: repeat match goal with H : HOPU.spine_normal _ (StlcLang.bty _ _) _ _ |- _ => inv H | H : HOPU.spine_normal _ (_ -> _)%typ _ _ |- _ => inv H end; simpl in BASIC; try discriminate.
      all: simpl in *.
      all: repeat match goal with H : _ :: _ = _ :: _ |- _ => inv H end.
      * split.
        { change (typNf Gamma (HOPU.embed (FolViewer.encode_frm InternalSyntax.Bot_frm)) FolViewer.frm_type).
          apply HOPU.embed_typNf. apply FolViewer.encode_frm_normal. intros x FREE. simpl in FREE. contradiction.
        }
        { exact EQUAL. }
      * split.
        { unfold conj; repeat first [apply neg_normal | apply imp_normal]; assumption. }
        { eapply equality_transitive; [exact EQUAL | ].
          apply expanded_conj; apply Typing_retraction; now apply typNf_Typing.
        }
      * split.
        { unfold disj, conj; repeat first [apply neg_normal | apply imp_normal]; assumption. }
        { eapply equality_transitive; [exact EQUAL | ].
          apply expanded_disj; apply Typing_retraction; now apply typNf_Typing.
        }
      * split.
        { unfold iff, conj; repeat first [apply neg_normal | apply imp_normal]; assumption. }
        { eapply equality_transitive; [exact EQUAL | ].
          apply expanded_iff; apply Typing_retraction; now apply typNf_Typing.
        }
      * inv ARGUMENT0; simpl in *; try discriminate.
        inv ARGUMENT; simpl in *; try discriminate. split.
        { apply neg_normal. apply all_normal. apply neg_normal. assumption. }
        { eapply equality_transitive; [exact EQUAL | ].
          apply expanded_exs. apply Typing_retraction. now apply typNf_Typing.
        }
  - assert (LT : trm_height M < trm_height (Lam_trm x A M)) by now simpl; lia.
    obtain (NF & EQ) with LT NORMAL by IH. split.
    + simpl. econs 2. exact NF.
    + simpl. apply @equality_Lam_same with (L := L_E). exact EQ.
Qed.

End NORMAL_EXPANSION.

End FolCanonicalSound.

Module FolCanonicalDecode.

Import ChurchStyleStlc1.
Import ExternalSyntax.

Section DECODING.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.

#[local] Abbreviation L_H := (ExternalSyntax.fol_hoas (V := vocabulary_of L)).
#[local] Abbreviation L_E := (HOPU.extended_language (L := L_H)).

Lemma decode_trm_encode (M : trm L_H)
  : forall t, FolViewer.decode_trm M = Some t -> M = FolViewer.encode_trm t
with decode_trms_encode (M : trm L_H)
  : forall n, forall ts, FolViewer.decode_trms n M = Some ts -> M = FolViewer.encode_trms ts.
Proof.
  - destruct M as [x | M M' | x A M | c]; intros t DECODE; simpl in DECODE.
    + injection DECODE as <-. now destruct x.
    + destruct M as [x | M M'' | x A M | c]; try discriminate.
      destruct c; try discriminate.
      destruct (FolViewer.decode_trms (L.(InternalSyntax.function_arity_table) f) M') as [ts | ] eqn: DECODE'; [ | discriminate].
      injection DECODE as <-. simpl. f_equal. eapply decode_trms_encode. exact DECODE'.
    + discriminate.
    + destruct c; try discriminate. now injection DECODE as <-.
  - destruct n as [ | n]; destruct M as [x | M M' | x A M | c]; intros ts DECODE; simpl in DECODE; try discriminate.
    + destruct c; try discriminate. now injection DECODE as <-.
    + destruct M as [x | M M'' | x A M | c]; try discriminate.
      destruct M as [x | M M''' | x A M | c]; try discriminate.
      destruct c; try discriminate.
      destruct (Nat.eqb n n0) eqn: EQ; [ | discriminate]. rewrite Nat.eqb_eq in EQ. subst n0.
      destruct (FolViewer.decode_trm M'') as [t | ] eqn: DECODE'; [ | discriminate].
      destruct (FolViewer.decode_trms n M') as [ts' | ] eqn: DECODE''; [ | discriminate].
      injection DECODE as <-. simpl. f_equal.
      * f_equal. eapply decode_trm_encode. exact DECODE'.
      * eapply decode_trms_encode. exact DECODE''.
Qed.

Lemma decode_frm_expand_aux
  : forall M : trm L_H, forall Gamma : ctx L_E, forall p : InternalSyntax.frm L, Typing Gamma (HOPU.embed M) FolViewer.frm_type -> FolViewer.decode_frm M = Some p -> Gamma ⊢ FolCanonical.expand (HOPU.embed M) = HOPU.embed (FolViewer.encode_frm p) ⦂ FolViewer.frm_type.
Proof.
  fix IH 1. intros M Gamma p TYPING DECODE.
  destruct M as [x | M M' | x A M | c]; simpl in DECODE; try discriminate.
  - destruct M as [x | M M'' | x A M | c]; try discriminate.
    + destruct M as [x | M M''' | x A M | c]; try discriminate.
      destruct c; try discriminate.
      * destruct (FolViewer.decode_trm M'') as [t | ] eqn: LEFT; [ | discriminate].
        destruct (FolViewer.decode_trm M') as [t' | ] eqn: RIGHT; [ | discriminate].
        injection DECODE as <-. obtain -> with LEFT by decode_trm_encode. obtain -> with RIGHT by decode_trm_encode.
        change (Gamma ⊢ FolCanonical.expand (HOPU.embed (FolViewer.encode_frm (InternalSyntax.Eqn_frm t t'))) = HOPU.embed (FolViewer.encode_frm (InternalSyntax.Eqn_frm t t')) ⦂ FolViewer.frm_type).
        rewrite FolViewer.expand_embed_encode_frm. apply equality_refl. exact TYPING.
      * destruct (FolViewer.decode_frm M'') as [p' | ] eqn: LEFT; [ | discriminate].
        destruct (FolViewer.decode_frm M') as [p'' | ] eqn: RIGHT; [ | discriminate].
        injection DECODE as <-.
        obtain (A & APP & T') with TYPING by Typing_encode.
        obtain (A' & TC & T) with APP by Typing_encode.
        obtain EQ with TC by Typing_encode.
        simpl in EQ.
        red in EQ. injection EQ as -> ->.
        assert (EQUAL : Gamma ⊢ FolCanonical.expand (HOPU.embed M'') = HOPU.embed (FolViewer.encode_frm p') ⦂ FolViewer.frm_type).
        { apply IH; assumption. }
        assert (EQUAL' : Gamma ⊢ FolCanonical.expand (HOPU.embed M') = HOPU.embed (FolViewer.encode_frm p'') ⦂ FolViewer.frm_type).
        { apply IH; assumption. }
        obtain (_ & [T_ENCODE]) with EQUAL by equality_typing.
        obtain (_ & [T_ENCODE']) with EQUAL' by equality_typing.
        change (Gamma ⊢ App_trm (App_trm (FolCanonical.symbol_expansion Conjunction_symbol) (FolCanonical.expand (HOPU.embed M''))) (FolCanonical.expand (HOPU.embed M')) = HOPU.embed (FolViewer.encode_frm (InternalSyntax.Con_frm p' p'')) ⦂ FolViewer.frm_type).
        eapply equality_transitive with (M' := App_trm (App_trm (FolCanonical.symbol_expansion Conjunction_symbol) (HOPU.embed (FolViewer.encode_frm p'))) (HOPU.embed (FolViewer.encode_frm p''))).
        { eapply equality_App; [ | exact EQUAL']. eapply equality_App; [ | exact EQUAL].
          apply equality_refl. apply FolCanonical.symbol_expansion_typing_in.
        }
        apply FolCanonicalSound.expanded_conj; [exact T_ENCODE | exact T_ENCODE'].
      * destruct (FolViewer.decode_frm M'') as [p' | ] eqn: LEFT; [ | discriminate].
        destruct (FolViewer.decode_frm M') as [p'' | ] eqn: RIGHT; [ | discriminate].
        injection DECODE as <-.
        obtain (A & APP & T') with TYPING by Typing_encode.
        obtain (A' & TC & T) with APP by Typing_encode.
        obtain EQ with TC by Typing_encode.
        simpl in EQ.
        red in EQ. injection EQ as -> ->.
        assert (EQUAL : Gamma ⊢ FolCanonical.expand (HOPU.embed M'') = HOPU.embed (FolViewer.encode_frm p') ⦂ FolViewer.frm_type).
        { apply IH; assumption. }
        assert (EQUAL' : Gamma ⊢ FolCanonical.expand (HOPU.embed M') = HOPU.embed (FolViewer.encode_frm p'') ⦂ FolViewer.frm_type).
        { apply IH; assumption. }
        obtain (_ & [T_ENCODE]) with EQUAL by equality_typing.
        obtain (_ & [T_ENCODE']) with EQUAL' by equality_typing.
        change (Gamma ⊢ App_trm (App_trm (FolCanonical.symbol_expansion Disjunction_symbol) (FolCanonical.expand (HOPU.embed M''))) (FolCanonical.expand (HOPU.embed M')) = HOPU.embed (FolViewer.encode_frm (InternalSyntax.Dis_frm p' p'')) ⦂ FolViewer.frm_type).
        eapply equality_transitive with (M' := App_trm (App_trm (FolCanonical.symbol_expansion Disjunction_symbol) (HOPU.embed (FolViewer.encode_frm p'))) (HOPU.embed (FolViewer.encode_frm p''))).
        { eapply equality_App; [ | exact EQUAL']. eapply equality_App; [ | exact EQUAL].
          apply equality_refl. apply FolCanonical.symbol_expansion_typing_in.
        }
        apply FolCanonicalSound.expanded_disj; [exact T_ENCODE | exact T_ENCODE'].
      * destruct (FolViewer.decode_frm M'') as [p' | ] eqn: LEFT; [ | discriminate].
        destruct (FolViewer.decode_frm M') as [p'' | ] eqn: RIGHT; [ | discriminate].
        injection DECODE as <-.
        obtain (A & APP & T') with TYPING by Typing_encode.
        obtain (A' & TC & T) with APP by Typing_encode.
        obtain EQ with TC by Typing_encode.
        simpl in EQ.
        red in EQ. injection EQ as -> ->.
        assert (EQUAL : Gamma ⊢ FolCanonical.expand (HOPU.embed M'') = HOPU.embed (FolViewer.encode_frm p') ⦂ FolViewer.frm_type).
        { apply IH; assumption. }
        assert (EQUAL' : Gamma ⊢ FolCanonical.expand (HOPU.embed M') = HOPU.embed (FolViewer.encode_frm p'') ⦂ FolViewer.frm_type).
        { apply IH; assumption. }
        obtain (_ & [T_ENCODE]) with EQUAL by equality_typing.
        obtain (_ & [T_ENCODE']) with EQUAL' by equality_typing.
        simpl. eapply equality_App; [ | exact EQUAL'].
        eapply equality_App; [ | exact EQUAL]. apply equality_refl. econs 4.
      * destruct (FolViewer.decode_frm M'') as [p' | ] eqn: LEFT; [ | discriminate].
        destruct (FolViewer.decode_frm M') as [p'' | ] eqn: RIGHT; [ | discriminate].
        injection DECODE as <-.
        obtain (A & APP & T') with TYPING by Typing_encode.
        obtain (A' & TC & T) with APP by Typing_encode.
        obtain EQ with TC by Typing_encode.
        simpl in EQ.
        red in EQ. injection EQ as -> ->.
        assert (EQUAL : Gamma ⊢ FolCanonical.expand (HOPU.embed M'') = HOPU.embed (FolViewer.encode_frm p') ⦂ FolViewer.frm_type).
        { apply IH; assumption. }
        assert (EQUAL' : Gamma ⊢ FolCanonical.expand (HOPU.embed M') = HOPU.embed (FolViewer.encode_frm p'') ⦂ FolViewer.frm_type).
        { apply IH; assumption. }
        obtain (_ & [T_ENCODE]) with EQUAL by equality_typing.
        obtain (_ & [T_ENCODE']) with EQUAL' by equality_typing.
        change (Gamma ⊢ App_trm (App_trm (FolCanonical.symbol_expansion Biconditional_symbol) (FolCanonical.expand (HOPU.embed M''))) (FolCanonical.expand (HOPU.embed M')) = HOPU.embed (FolViewer.encode_frm (InternalSyntax.Iff_frm p' p'')) ⦂ FolViewer.frm_type).
        eapply equality_transitive with (M' := App_trm (App_trm (FolCanonical.symbol_expansion Biconditional_symbol) (HOPU.embed (FolViewer.encode_frm p'))) (HOPU.embed (FolViewer.encode_frm p''))).
        { eapply equality_App; [ | exact EQUAL']. eapply equality_App; [ | exact EQUAL].
          apply equality_refl. apply FolCanonical.symbol_expansion_typing_in.
        }
        apply FolCanonicalSound.expanded_iff; [exact T_ENCODE | exact T_ENCODE'].
    + destruct c; try discriminate.
      * destruct (FolViewer.decode_trms (L.(InternalSyntax.relation_arity_table) R) M') as [ts | ] eqn: TERMS; [ | discriminate].
        injection DECODE as <-. obtain -> with TERMS by decode_trms_encode.
        change (Gamma ⊢ FolCanonical.expand (HOPU.embed (FolViewer.encode_frm (InternalSyntax.Rel_frm R ts))) = HOPU.embed (FolViewer.encode_frm (InternalSyntax.Rel_frm R ts)) ⦂ FolViewer.frm_type).
        rewrite FolViewer.expand_embed_encode_frm. apply equality_refl. exact TYPING.
      * destruct (FolViewer.decode_frm M') as [p' | ] eqn: BODY; [ | discriminate].
        injection DECODE as <-.
        obtain (A & TC & T) with TYPING by Typing_encode.
        obtain EQ with TC by Typing_encode. red in EQ. injection EQ as ->.
        simpl. eapply equality_App.
        { apply equality_refl. exact TC. }
        { apply IH; assumption. }
      * destruct M' as [x | M M' | x A M | c]; try discriminate.
        destruct (Prelude.eqb A FolViewer.trm_type) eqn: EQ; [ | discriminate].
        rewrite eqb_spec in EQ. subst A.
        destruct (FolViewer.decode_frm M) as [p' | ] eqn: BODY; [ | discriminate].
        injection DECODE as <-.
        obtain (A & TC & T) with TYPING by Typing_encode.
        obtain EQ with TC by Typing_encode. red in EQ. injection EQ as ->.
        obtain (A & TB & EQ) with T by Typing_encode. red in EQ. injection EQ as <-.
        destruct x as [x]. simpl. eapply equality_App.
        { apply equality_refl. exact TC. }
        { apply @equality_Lam_same with (L := L_E). apply IH; assumption. }
      * destruct M' as [x | M M' | x A M | c]; try discriminate.
        destruct (Prelude.eqb A FolViewer.trm_type) eqn: EQ; [ | discriminate].
        rewrite eqb_spec in EQ. subst A.
        destruct (FolViewer.decode_frm M) as [p' | ] eqn: BODY; [ | discriminate].
        injection DECODE as <-.
        obtain (A & TC & T) with TYPING by Typing_encode.
        obtain EQ with TC by Typing_encode. red in EQ. injection EQ as ->.
        obtain (A & TB & EQ) with T by Typing_encode. red in EQ. injection EQ as <-.
        assert (EQUAL : @equality L_E ((x, FolViewer.trm_type) :: Gamma) (FolCanonical.expand (HOPU.embed M)) (HOPU.embed (FolViewer.encode_frm p')) FolViewer.frm_type).
        { apply IH; assumption. }
        obtain (_ & [T_ENCODE]) with EQUAL by equality_typing.
        destruct x as [x].
        eapply equality_transitive with (M' := App_trm (FolCanonical.symbol_expansion ExistentialQuantifier_symbol) (@Lam_trm L_E (mk_name x) FolViewer.trm_type (HOPU.embed (FolViewer.encode_frm p')))).
        { eapply @equality_App with (L := L_E) (A := (FolViewer.trm_type -> FolViewer.frm_type)%typ).
          { apply equality_refl. apply FolCanonical.symbol_expansion_typing_in. }
          { apply @equality_Lam_same with (L := L_E). exact EQUAL. }
        }
        apply FolCanonicalSound.expanded_exs. exact T_ENCODE.
  - destruct c; try discriminate. injection DECODE as <-.
    apply equality_refl. exact (FolCanonical.symbol_expansion_typing_in Gamma Contradiction_symbol).
Qed.

Corollary decode_frm_expand (Gamma : ctx L_E) (M : trm L_H) (p : InternalSyntax.frm L)
  (TYPING : Typing Gamma (HOPU.embed M) FolViewer.frm_type)
  (DECODE : FolViewer.decode_frm M = Some p)
  : Gamma ⊢ FolCanonical.expand (HOPU.embed M) = HOPU.embed (FolViewer.encode_frm p) ⦂ FolViewer.frm_type.
Proof.
  eapply decode_frm_expand_aux; eassumption.
Qed.

Lemma decode_canonical_frm_expand (Gamma : ctx L_E) (M : trm L_H) (p : InternalSyntax.frm L)
  (TYPING : Typing Gamma (HOPU.embed M) FolViewer.frm_type)
  (DECODE : FolViewer.decode_canonical_frm M = Some p)
  : Gamma ⊢ FolCanonical.expand (HOPU.embed M) = HOPU.embed (FolViewer.encode_frm p) ⦂ FolViewer.frm_type.
Proof.
  assert (ALPHA : alpha_equiv (HOPU.embed M) (HOPU.embed (subst_trm nil_subst M))).
  { rewrite HOPU.embed_alpha_iff. apply alpha_equiv_nil_subst. }
  eapply equality_transitive with (M' := FolCanonical.expand (HOPU.embed (subst_trm nil_subst M))).
  - apply alpha_equiv_equality.
    + apply FolCanonical.expand_typing. exact TYPING.
    + apply FolCanonical.expand_alpha. exact ALPHA.
  - eapply decode_frm_expand; [ | exact DECODE].
    eapply Typing_alpha; [exact TYPING | exact ALPHA].
Qed.

End DECODING.

End FolCanonicalDecode.

Module FolNormalReadback.

Import ChurchStyleStlc1.
Import ExternalSyntax.

Section READBACK.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.

#[local] Abbreviation variable_context := (FolViewer.variable_context (L := L)).
#[local] Abbreviation L_H := (fol_hoas (V := vocabulary_of L)).

Definition individual_context (Gamma : ctx L_H) : Prop :=
  forall x, forall A, Lookup x A Gamma -> A = FolViewer.trm_type.

Corollary individual_context_cons (Gamma : ctx L_H) (x : name)
  (CONTEXT : individual_context Gamma)
  : individual_context ((x, FolViewer.trm_type) :: Gamma).
Proof.
  intros x' A LOOKUP. inv LOOKUP; [reflexivity | now apply CONTEXT with (x := x')].
Qed.

Lemma neutral_arity (Gamma : ctx L_H) (M : trm L_H) (A : typ L_H)
  (CONTEXT : individual_context Gamma)
  (NORMAL : typNe Gamma M A)
  : HOPU.type_arity A <= 2.
Proof.
  induction NORMAL.
  - obtain EQ with LOOKUP by CONTEXT. rewrite EQ. simpl. lia.
  - obtain BOUND with CONTEXT by IHNORMAL. simpl in BOUND. lia.
  - subst ty. destruct c; simpl; lia.
Qed.

Corollary normal_basic_neutral (Gamma : ctx L_H) (M : trm L_H) (b : fol_basic_types)
  (NORMAL : typNf Gamma M (StlcLang.bty fol_basic_types b))
  : typNe Gamma M (StlcLang.bty fol_basic_types b).
Proof.
  inv NORMAL. assumption.
Qed.

Variant normal_application (Gamma : ctx L_H) (M : trm L_H) (M' : trm L_H) (A : typ L_H) : Prop :=
  | normal_application_intro (A' : typ L_H)
    (HEAD : typNe Gamma M (A' -> A)%typ)
    (ARGUMENT : typNf Gamma M' A').

Corollary normal_application_inv (Gamma : ctx L_H) (M : trm L_H) (M' : trm L_H) (A : typ L_H)
  (NORMAL : typNe Gamma (App_trm M M') A)
  : normal_application Gamma M M' A.
Proof.
  inv NORMAL. econs; eassumption.
Qed.

Definition decodes (b : fol_basic_types) (M : trm L_H) : Prop :=
  match b with
  | trm_bty => exists t, FolViewer.decode_trm M = Some t
  | trms_bty n => exists ts, FolViewer.decode_trms n M = Some ts
  | frm_bty => exists p, FolViewer.decode_frm M = Some p
  end.

Lemma normal_decodes (M : trm L_H)
  : forall Gamma, individual_context Gamma -> forall b, typNf Gamma M (StlcLang.bty fol_basic_types b) -> decodes b M.
Proof.
  pattern M. revert M. apply trm_height_lt_ind. intros M IH Gamma CONTEXT b NORMAL.
  obtain NE with NORMAL by normal_basic_neutral.
  destruct M as [x | M M' | x A M | c].
  - inv NE. obtain EQ with LOOKUP by CONTEXT. inv EQ. eexists. reflexivity.
  - obtain [A HEAD ARGUMENT] with NE by normal_application_inv.
    destruct M as [x | M M'' | x A' M | c].
    + inv HEAD. obtain EQ with LOOKUP by CONTEXT. discriminate.
    + obtain [A' HEAD' ARGUMENT'] with HEAD by normal_application_inv.
      destruct M as [x | M M''' | x A'' M | c].
      * inv HEAD'. obtain EQ with LOOKUP by CONTEXT. discriminate.
      * obtain [A'' HEAD'' ARGUMENT''] with HEAD' by normal_application_inv.
        obtain BOUND with CONTEXT HEAD'' by neutral_arity. simpl in BOUND. lia.
      * inv HEAD'.
      * assert (SMALL : trm_height M'' < trm_height (App_trm (App_trm (Con_trm c) M'') M')).
        { change (trm_height M'' < S (max (S (max 1 (trm_height M''))) (trm_height M'))). lia. }
        assert (SMALL' : trm_height M' < trm_height (App_trm (App_trm (Con_trm c) M'') M')).
        { change (trm_height M' < S (max (S (max 1 (trm_height M''))) (trm_height M'))). lia. }
        inv HEAD'. destruct c; simpl in ty_eq; try discriminate; inv ty_eq.
        all: obtain [t DECODE] with SMALL CONTEXT ARGUMENT' by IH.
        all: obtain [t' DECODE'] with SMALL' CONTEXT ARGUMENT by IH.
        all: simpl; rewrite ?Nat.eqb_refl, DECODE, DECODE'; eexists; reflexivity.
    + inv HEAD.
    + assert (SMALL : trm_height M' < trm_height (App_trm (Con_trm c) M')).
      { change (trm_height M' < S (max 1 (trm_height M'))). lia. }
      inv HEAD. destruct c; simpl in ty_eq; try discriminate; inv ty_eq.
      * obtain [ts DECODE] with SMALL CONTEXT ARGUMENT by IH. simpl. rewrite DECODE. eexists. reflexivity.
      * obtain [ts DECODE] with SMALL CONTEXT ARGUMENT by IH. simpl. rewrite DECODE. eexists. reflexivity.
      * obtain [p DECODE] with SMALL CONTEXT ARGUMENT by IH. simpl. rewrite DECODE. eexists. reflexivity.
      * inv ARGUMENT; [discriminate | ].
        assert (CONTEXT' : individual_context ((x, FolViewer.trm_type) :: Gamma)) by now apply individual_context_cons.
        assert (SMALL' : trm_height v < S (max 1 (S (trm_height v)))) by lia.
        obtain [p DECODE] with SMALL' CONTEXT' v_typNf by IH. simpl. rewrite DECODE. eexists. reflexivity.
      * inv ARGUMENT; [discriminate | ].
        assert (CONTEXT' : individual_context ((x, FolViewer.trm_type) :: Gamma)) by now apply individual_context_cons.
        assert (SMALL' : trm_height v < S (max 1 (S (trm_height v)))) by lia.
        obtain [p DECODE] with SMALL' CONTEXT' v_typNf by IH. simpl. rewrite DECODE. eexists. reflexivity.
  - inv NE.
  - inv NE. destruct c; simpl in ty_eq; try discriminate; inv ty_eq; eexists; reflexivity.
Qed.

Corollary normal_frm_decodes (Gamma : ctx L_H) (M : trm L_H)
  (CONTEXT : individual_context Gamma)
  (NORMAL : typNf Gamma M FolViewer.frm_type)
  : exists p, FolViewer.decode_frm M = Some p.
Proof.
  exact (normal_decodes M Gamma CONTEXT frm_bty NORMAL).
Qed.

Lemma normal_canonical_frm_decodes (Gamma : ctx L_H) (M : trm L_H)
  (CONTEXT : individual_context Gamma)
  (NORMAL : typNf Gamma M FolViewer.frm_type)
  : exists p, FolViewer.decode_canonical_frm M = Some p.
Proof.
  unfold FolViewer.decode_canonical_frm. apply normal_frm_decodes with (Gamma := Gamma); [exact CONTEXT | ].
  eapply typNf_alpha; [exact NORMAL | apply alpha_equiv_nil_subst].
Qed.

Lemma variable_context_individual (xs : list (ivar' L))
  : individual_context (variable_context xs).
Proof.
  induction xs as [ | x xs IH]; intros x' A LOOKUP; simpl in LOOKUP; inv LOOKUP.
  - reflexivity.
  - now apply IH with (x := x').
Qed.

End READBACK.

End FolNormalReadback.

(** A schema carries a typed higher-order body and a condition on its instances.
    HOPU solves the body equations; using an instance also requires its condition.
*)
Module AxiomSchema.

Import DoNotations.
Import ChurchStyleStlc1.

#[local] Open Scope monad_scope.
#[local] Infix "\in" := E.In.

#[local] Opaque HOPU.solve.

#[global] Abbreviation schema_body := ExternalSchema.schema_body.
#[global] Abbreviation schema_typing := ExternalSchema.schema_typing.
#[global] Abbreviation schema_condition := ExternalSchema.schema_condition.

Section SCHEMATA.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.

#[local] Abbreviation trm_type := (FolViewer.trm_type (L := L)).
#[local] Abbreviation variable_context := (FolViewer.variable_context (L := L)).
#[local] Abbreviation frm_type := (FolViewer.frm_type (L := L)).
#[local] Abbreviation variable_context_individual := (FolNormalReadback.variable_context_individual (L := L)).
#[local] Abbreviation L_H := (ExternalSyntax.fol_hoas (V := vocabulary_of L)).

Definition schema_language : language :=
  ExternalSchema.schema_language (V := vocabulary_of L).

Definition var (x : ivar' L) : trm schema_language :=
  ExternalSyntax.var (V := vocabulary_of L) (mk_name x).

Definition symbol (c : ExternalSyntax.fol_symbols (V := vocabulary_of L)) : trm schema_language :=
  ExternalSyntax.symbol c.

Definition eq (M : trm schema_language) (M' : trm schema_language) : trm schema_language :=
  App_trm (App_trm (symbol ExternalSyntax.Equality_symbol) M) M'.

#[global]
Instance schema_isFormula : FolSyntaxNotations.isFormula L (trm schema_language) :=
  { FolSyntaxNotations.term_type := trm schema_language
  ; FolSyntaxNotations.neg := App_trm (symbol ExternalSyntax.Negation_symbol)
  ; FolSyntaxNotations.imp := fun M : trm schema_language => App_trm (App_trm (symbol ExternalSyntax.Implication_symbol) M)
  ; FolSyntaxNotations.all := fun x : ivar' L => fun M : trm schema_language => App_trm (symbol ExternalSyntax.UniversalQuantifier_symbol) (@Lam_trm schema_language (mk_name x) trm_type M)
  ; FolSyntaxNotations.equal := eq
  }.

Definition schema_context : list (ivar' L) -> ctx schema_language :=
  variable_context.

Definition schema (xs : list (ivar' L)) : Type :=
  ExternalSchema.schema (V := vocabulary_of L) (schema_context xs).

Definition mk_schema (xs : list (ivar' L)) (schema_body : trm schema_language) (schema_typing : Typing (schema_context xs) schema_body frm_type) (schema_condition : HOPU.assignment (L := L_H) -> Prop) : schema xs :=
  ExternalSchema.mk_schema (schema_context xs) schema_body schema_typing schema_condition.

#[local] Arguments mk_schema xs & schema_body schema_typing schema_condition.

Definition normal_instance (xs : list (ivar' L)) (p : schema xs) (sigma : HOPU.assignment (L := L_H)) : HOPU.assignment_typed sigma -> trm schema_language :=
  ExternalSchema.normal_instance (schema_context xs) p sigma.

Corollary normal_instance_typing (xs : list (ivar' L)) (p : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : Typing (schema_context xs) (normal_instance xs p sigma TYPED) frm_type.
Proof.
  apply ExternalSchema.normal_instance_typing.
Qed.

Corollary normal_instance_normal (xs : list (ivar' L)) (p : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : typNf (schema_context xs) (normal_instance xs p sigma TYPED) frm_type.
Proof.
  apply ExternalSchema.normal_instance_normal.
Qed.

Corollary normal_instance_sound (xs : list (ivar' L)) (p : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : schema_context xs ⊢ HOPU.instantiate sigma p.(schema_body) = normal_instance xs p sigma TYPED ⦂ frm_type.
Proof.
  apply ExternalSchema.normal_instance_sound.
Qed.

Definition materialise (M : trm schema_language) : option (InternalSyntax.frm L) := do
  'M <- HOPU.unembed M;
  FolViewer.decode_canonical_frm M.

Definition instantiate_schema (xs : list (ivar' L)) (p : schema xs) (sigma : HOPU.assignment (L := L_H)) (TYPED : HOPU.assignment_typed sigma) : option (InternalSyntax.frm L) :=
  materialise (normal_instance xs p sigma TYPED).

Variant instance_of (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) : Prop :=
  | instance_of_intro (sigma : HOPU.assignment (L := L_H)) (TYPED : HOPU.assignment_typed sigma) (p'' : InternalSyntax.frm L)
    (CONDITION : p.(schema_condition) sigma)
    (RESULT : instantiate_schema xs p sigma TYPED = Some p'')
    (ALPHA : InternalSyntax.alpha_equiv p'' p').

Corollary instantiate_schema_instance (xs : list (ivar' L)) (p : schema xs) (sigma : HOPU.assignment (L := L_H)) (p' : InternalSyntax.frm L)
  (TYPED : HOPU.assignment_typed sigma)
  (CONDITION : p.(schema_condition) sigma)
  (RESULT : instantiate_schema xs p sigma TYPED = Some p')
  : instance_of xs p p'.
Proof.
  eapply instance_of_intro; [exact CONDITION | exact RESULT | reflexivity].
Qed.

Lemma instance_of_alpha (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (p'' : InternalSyntax.frm L)
  (INSTANCE : instance_of xs p p')
  (ALPHA : InternalSyntax.alpha_equiv p' p'')
  : instance_of xs p p''.
Proof.
  destruct INSTANCE as [sigma TYPED p''' CONDITION RESULT ALPHA'].
  eapply instance_of_intro; [exact CONDITION | exact RESULT | ].
  etransitivity; [exact ALPHA' | exact ALPHA].
Qed.

Variant theory (xs : list (ivar' L)) (Ss : ensemble (schema xs)) (p : InternalSyntax.frm L) : Prop :=
  | theory_intro (S : schema xs)
    (MEMBER : S \in Ss)
    (INSTANCE : instance_of xs S p).

Corollary instance_proves (xs : list (ivar' L)) (Ss : ensemble (schema xs)) (S : schema xs) (p : InternalSyntax.frm L)
  (MEMBER : S \in Ss)
  (INSTANCE : instance_of xs S p)
  : proves (theory xs Ss) p.
Proof.
  apply for_ByHyp. eapply theory_intro with (S := S); [exact MEMBER | exact INSTANCE].
Qed.

Lemma theory_alpha (xs : list (ivar' L)) (Ss : ensemble (schema xs)) (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L)
  (MEMBER : p \in theory xs Ss)
  (ALPHA : InternalSyntax.alpha_equiv p p')
  : p' \in theory xs Ss.
Proof.
  destruct MEMBER as [S MEMBER INSTANCE]. eapply theory_intro; [exact MEMBER | ].
  eapply instance_of_alpha; [exact INSTANCE | exact ALPHA].
Qed.

Definition schema_equation (xs : list (ivar' L)) : schema xs -> schema xs -> HOPU.equation (L := schema_language) :=
  ExternalSchema.schema_equation (schema_context xs).

Corollary schema_equation_solves (xs : list (ivar' L)) (p : schema xs) (p' : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.solves sigma [schema_equation xs p p'] <-> schema_context xs ⊢ HOPU.instantiate sigma p.(schema_body) = HOPU.instantiate sigma p'.(schema_body) ⦂ frm_type.
Proof.
  apply ExternalSchema.schema_equation_solves. exact TYPED.
Qed.

Definition of_formula_in (xs : list (ivar' L)) (p : InternalSyntax.frm L) (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p)) : schema xs :=
  ExternalSchema.of_term (schema_context xs) (HOPU.embed (FolViewer.encode_frm p)) (HOPU.embed_typing _ _ _ (FolViewer.encode_frm_typing p _ COVERS)).

Definition of_formula (p : InternalSyntax.frm L) : schema (InternalSyntax.fvs_frm p) :=
  of_formula_in (InternalSyntax.fvs_frm p) p (FolViewer.variable_context_covers (InternalSyntax.fvs_frm p)).

Definition check_schema_from_type (xs : list (ivar' L)) (M : trm schema_language) (condition : HOPU.assignment (L := L_H) -> Prop) (A : option (typ schema_language)) : A = TypeInfer (schema_context xs) M -> option (schema xs) :=
  ExternalSchema.check_schema_from_type (schema_context xs) M condition A.

Definition check_schema (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop) : option (schema xs) :=
  ExternalSchema.check_schema (schema_context xs) M condition.

Corollary check_schema_from_type_fields (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop) (A : option (typ (schema_language))) (p : schema xs)
  (TYPE : A = TypeInfer (schema_context xs) M)
  (CHECK : check_schema_from_type xs M condition A TYPE = Some p)
  : p.(schema_body) = M /\ p.(schema_condition) = condition.
Proof.
  eapply ExternalSchema.check_schema_from_type_fields. exact CHECK.
Qed.

Corollary check_schema_fields (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop) (p : schema xs)
  (CHECK : check_schema xs M condition = Some p)
  : p.(schema_body) = M /\ p.(schema_condition) = condition.
Proof.
  eapply ExternalSchema.check_schema_fields. exact CHECK.
Qed.

Corollary check_schema_from_type_complete (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop) (A : option (typ (schema_language)))
  (TYPE : A = TypeInfer (schema_context xs) M)
  (OBS : A = Some frm_type)
  : exists p : schema xs, check_schema_from_type xs M condition A TYPE = Some p.
Proof.
  eapply ExternalSchema.check_schema_from_type_complete. exact OBS.
Qed.

Corollary check_schema_complete (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop)
  (TYPING : Typing (schema_context xs) M frm_type)
  : exists p : schema xs, check_schema xs M condition = Some p.
Proof.
  eapply ExternalSchema.check_schema_complete. exact TYPING.
Qed.

Corollary check_schema_rejects (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop)
  : check_schema xs M condition = None <-> ~ inhabited (Typing (schema_context xs) M frm_type).
Proof.
  now setoid_rewrite ExternalSchema.check_schema_rejects.
Qed.

Definition schema_is_flexible : HOPU.symbol (L := L_H) -> bool :=
  ExternalSchema.schema_is_flexible (V := vocabulary_of L).

Definition normal_schema_body (xs : list (ivar' L)) : schema xs -> trm (schema_language) :=
  ExternalSchema.normal_schema_body (schema_context xs).

Definition schema_patternb (xs : list (ivar' L)) : schema xs -> bool :=
  ExternalSchema.schema_patternb (schema_context xs).

Corollary schema_patternb_spec (xs : list (ivar' L)) (p : schema xs)
  : schema_patternb xs p = true <-> @HOPU.pattern (schema_language) schema_is_flexible (schema_context xs) (map mk_name xs) (normal_schema_body xs p).
Proof.
  unfold schema_patternb. rewrite ExternalSchema.schema_patternb_spec.
  unfold HOPU.context_names, schema_context, FolViewer.variable_context. now rewrite map_map.
Qed.

Definition check_pattern_schema (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop) : option (schema xs) :=
  ExternalSchema.check_pattern_schema (schema_context xs) M condition.

Lemma check_pattern_schema_sound (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop) (p : schema xs)
  (CHECK : check_pattern_schema xs M condition = Some p)
  : p.(schema_body) = M /\ p.(schema_condition) = condition /\ @HOPU.pattern (schema_language) schema_is_flexible (schema_context xs) (map mk_name xs) (normal_schema_body xs p).
Proof.
  obtain (BODY & CONDITION & PATTERN) with CHECK by ExternalSchema.check_pattern_schema_sound.
  splits; [exact BODY | exact CONDITION | ].
  unfold HOPU.context_names, schema_context, FolViewer.variable_context in PATTERN. now rewrite map_map in PATTERN.
Qed.

Corollary normal_schema_body_eq (xs : list (ivar' L)) (p : schema xs) (M : trm (schema_language))
  (TYPING : Typing (schema_context xs) M frm_type)
  (BODY : p.(schema_body) = M)
  : normal_schema_body xs p = semantic_normalise (schema_context xs) M frm_type TYPING.
Proof.
  eapply ExternalSchema.normal_schema_body_eq. exact BODY.
Qed.

Corollary normal_schema_body_NbE_alpha (xs : list (ivar' L)) (p : schema xs) (M : trm (schema_language))
  (TYPING : Typing (schema_context xs) M frm_type)
  (BODY : p.(schema_body) = M)
  : alpha_equiv (normal_schema_body xs p) (NbE M TYPING).
Proof.
  eapply ExternalSchema.normal_schema_body_NbE_alpha. exact BODY.
Qed.

Lemma check_pattern_schema_complete (xs : list (ivar' L)) (M : trm (schema_language)) (condition : HOPU.assignment (L := L_H) -> Prop)
  (TYPING : Typing (schema_context xs) M frm_type)
  (PATTERN : @HOPU.pattern (schema_language) schema_is_flexible (schema_context xs) (map mk_name xs) (NbE M TYPING))
  : exists p : schema xs, check_pattern_schema xs M condition = Some p.
Proof.
  eapply ExternalSchema.check_pattern_schema_complete with (TYPING := TYPING).
  unfold HOPU.context_names, schema_context, FolViewer.variable_context. now rewrite map_map.
Qed.

Lemma normal_instance_of_formula (xs : list (ivar' L)) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (TYPED : HOPU.assignment_typed sigma)
  : alpha_equiv (normal_instance xs (of_formula_in xs p COVERS) sigma TYPED) (HOPU.embed (FolViewer.encode_frm p)).
Proof.
  rewrite <- @typNf_equality_iff_alpha with (L := schema_language) (Gamma := schema_context xs) (A := frm_type).
  - apply equality_symmetric. pose proof (normal_instance_sound xs (of_formula_in xs p COVERS) sigma TYPED) as EQUAL.
    change (schema_context xs ⊢ HOPU.instantiate sigma (HOPU.embed (FolViewer.encode_frm p)) = normal_instance xs (of_formula_in xs p COVERS) sigma TYPED ⦂ frm_type) in EQUAL.
    rewrite HOPU.instantiate_embed in EQUAL. exact EQUAL.
  - apply normal_instance_normal.
  - apply HOPU.embed_typNf. apply FolViewer.encode_frm_normal. exact COVERS.
Qed.

Lemma instantiate_of_formula_in (xs : list (ivar' L)) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (TYPED : HOPU.assignment_typed sigma)
  : instantiate_schema xs (of_formula_in xs p COVERS) sigma TYPED = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p).
Proof.
  obtain ALPHA with COVERS TYPED by normal_instance_of_formula.
  pose proof (HOPU.unembed_embed (FolViewer.encode_frm p)) as OBS.
  symmetry in ALPHA. obtain (M & OBS' & ALPHA') with OBS ALPHA by HOPU.unembed_alpha.
  unfold instantiate_schema, materialise. rewrite OBS'.
  change (FolViewer.decode_canonical_frm M = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p)).
  rewrite FolViewer.decode_canonical_frm_alpha with (M' := FolViewer.encode_frm p) by now symmetry.
  apply FolViewer.decode_canonical_encode_frm.
Qed.

Corollary instantiate_of_formula (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : instantiate_schema (InternalSyntax.fvs_frm p) (of_formula p) sigma TYPED = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p).
Proof.
  apply instantiate_of_formula_in.
Qed.

Lemma of_formula_instance (p : InternalSyntax.frm L)
  : instance_of (InternalSyntax.fvs_frm p) (of_formula p) p.
Proof.
  eapply instance_of_intro with (sigma := HOPU.identity_assignment) (TYPED := HOPU.identity_assignment_typed).
  - exact I.
  - apply instantiate_of_formula.
  - apply InternalSyntax.subst_nil_frm. intros x FREE. reflexivity.
Qed.

Lemma of_formula_instance_iff (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L)
  : instance_of (InternalSyntax.fvs_frm p) (of_formula p) p' <-> InternalSyntax.alpha_equiv p p'.
Proof.
  split.
  - intros [sigma TYPED p'' CONDITION RESULT ALPHA]. rewrite instantiate_of_formula in RESULT. inv RESULT.
    transitivity (InternalSyntax.subst_frm InternalSyntax.nil_subst p); [ | exact ALPHA].
    symmetry. apply InternalSyntax.subst_nil_frm. intros x FREE. reflexivity.
  - intros ALPHA. eapply instance_of_alpha; [apply of_formula_instance | exact ALPHA].
Qed.

Definition unify_schemata (xs : list (ivar' L)) : schema xs -> schema xs -> HOPU.kernel_answer (L := L_H) :=
  ExternalSchema.unify (schema_context xs).

Lemma instantiate_schema_matching (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [schema_equation xs p (of_formula_in xs p' COVERS)])
  : instantiate_schema xs p sigma TYPED = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p').
Proof.
  rewrite schema_equation_solves in SOLVES by exact TYPED. simpl in SOLVES.
  rewrite HOPU.instantiate_embed in SOLVES.
  assert (ALPHA : alpha_equiv (normal_instance xs p sigma TYPED) (HOPU.embed (FolViewer.encode_frm p'))).
  { rewrite <- @typNf_equality_iff_alpha with (L := schema_language) (Gamma := schema_context xs) (A := frm_type).
    - eapply equality_transitive; [ | exact SOLVES].
      apply equality_symmetric. apply normal_instance_sound.
    - apply normal_instance_normal.
    - apply HOPU.embed_typNf. apply FolViewer.encode_frm_normal. exact COVERS.
  }
  pose proof (HOPU.unembed_embed (FolViewer.encode_frm p')) as OBS.
  symmetry in ALPHA. obtain (M & OBS' & ALPHA') with OBS ALPHA by HOPU.unembed_alpha.
  unfold instantiate_schema, materialise. rewrite OBS'.
  change (FolViewer.decode_canonical_frm M = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p')).
  rewrite FolViewer.decode_canonical_frm_alpha with (M' := FolViewer.encode_frm p') by now symmetry.
  apply FolViewer.decode_canonical_encode_frm.
Qed.

Lemma matching_instance (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (TYPED : HOPU.assignment_typed sigma)
  (CONDITION : p.(schema_condition) sigma)
  (SOLVES : HOPU.solves sigma [schema_equation xs p (of_formula_in xs p' COVERS)])
  : instance_of xs p p'.
Proof.
  eapply instance_of_intro with (sigma := sigma) (TYPED := TYPED).
  - exact CONDITION.
  - now apply instantiate_schema_matching with (COVERS := COVERS).
  - apply InternalSyntax.subst_nil_frm. intros x FREE. reflexivity.
Qed.

Lemma matching_proves (xs : list (ivar' L)) (Ss : ensemble (schema xs)) (p : schema xs) (p' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (TYPED : HOPU.assignment_typed sigma)
  (MEMBER : p \in Ss)
  (CONDITION : p.(schema_condition) sigma)
  (SOLVES : HOPU.solves sigma [schema_equation xs p (of_formula_in xs p' COVERS)])
  : proves (theory xs Ss) p'.
Proof.
  eapply instance_proves; [exact MEMBER | ].
  eapply matching_instance with (TYPED := TYPED); [exact CONDITION | exact SOLVES].
Qed.

Lemma materialise_alpha (M : trm schema_language) (M' : trm schema_language)
  (ALPHA : alpha_equiv M M')
  : materialise M = materialise M'.
Proof.
  unfold materialise. destruct (HOPU.unembed M) as [M'' | ] eqn: OBS.
  - obtain (M''' & OBS' & ALPHA') with OBS ALPHA by HOPU.unembed_alpha.
    rewrite OBS'. now apply FolViewer.decode_canonical_frm_alpha.
  - destruct (HOPU.unembed M') as [M'' | ] eqn: OBS'; [ | reflexivity].
    symmetry in ALPHA. obtain (M''' & OBS'' & ALPHA') with OBS' ALPHA by HOPU.unembed_alpha.
    congruence.
Qed.

Lemma instance_of_external_iff (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L)
  : instance_of xs p p' <-> (exists M : trm schema_language, exists TYPING : Typing (schema_context xs) M frm_type, exists p'' : InternalSyntax.frm L, ExternalSchema.instance (schema_context xs) p M /\ materialise (semantic_normalise (schema_context xs) M frm_type TYPING) = Some p'' /\ InternalSyntax.alpha_equiv p'' p').
Proof.
  split.
  - intros [sigma TYPED p'' CONDITION RESULT ALPHA].
    exists (HOPU.instantiate sigma p.(schema_body)).
    exists (HOPU.instantiate_typing sigma _ _ _ TYPED p.(schema_typing)).
    exists p''. splits; [ | exact RESULT | exact ALPHA].
    eapply ExternalSchema.instance_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | ].
    apply equality_refl. eapply HOPU.instantiate_typing; [exact TYPED | exact p.(schema_typing)].
  - intros (M & TYPING & p'' & INSTANCE & RESULT & ALPHA).
    destruct INSTANCE as [sigma TYPED CONDITION EQUAL].
    assert (RESULT' : materialise (semantic_normalise (schema_context xs) M frm_type TYPING) = materialise (normal_instance xs p sigma TYPED)).
    { apply materialise_alpha. apply semantic_normalise_complete. exact EQUAL. }
    eapply instance_of_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | | exact ALPHA].
    unfold instantiate_schema. now rewrite <- RESULT'.
Qed.

Lemma instantiate_schema_Instantiates (xs : list (ivar' L)) (S : schema xs) (sigma : HOPU.assignment (L := L_H)) (N : trm schema_language)
  (TYPED : HOPU.assignment_typed sigma)
  (INSTANCE : HOPU.Instantiates sigma S.(schema_body) N)
  : instantiate_schema xs S sigma TYPED = materialise (semantic_normalise (schema_context xs) N frm_type (HOPU.Instantiates_typing sigma (schema_context xs) S.(schema_body) N frm_type TYPED S.(schema_typing) INSTANCE)).
Proof.
  unfold instantiate_schema, normal_instance, ExternalSchema.normal_instance.
  apply materialise_alpha. apply semantic_normalise_complete.
  eapply HOPU.Instantiates_adequate; [exact TYPED | exact S.(schema_typing) | exact INSTANCE].
Qed.

Lemma instance_of_iff (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L)
  : instance_of xs S p <-> (exists sigma : HOPU.assignment (L := L_H), exists TYPED : HOPU.assignment_typed sigma, exists N : trm schema_language, exists INSTANCE : HOPU.Instantiates sigma S.(schema_body) N, exists p' : InternalSyntax.frm L, S.(schema_condition) sigma /\ materialise (semantic_normalise (schema_context xs) N frm_type (HOPU.Instantiates_typing sigma (schema_context xs) S.(schema_body) N frm_type TYPED S.(schema_typing) INSTANCE)) = Some p' /\ InternalSyntax.alpha_equiv p' p).
Proof.
  split.
  - intros [sigma TYPED p' CONDITION RESULT ALPHA].
    exists sigma, TYPED, (HOPU.instantiate sigma S.(schema_body)), (HOPU.Instantiates_total sigma S.(schema_body)), p'.
    splits; [exact CONDITION | | exact ALPHA].
    rewrite <- instantiate_schema_Instantiates. exact RESULT.
  - intros (sigma & TYPED & N & INSTANCE & p' & CONDITION & RESULT & ALPHA).
    eapply instance_of_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | | exact ALPHA].
    rewrite instantiate_schema_Instantiates with (N := N) (INSTANCE := INSTANCE). exact RESULT.
Qed.

Lemma instantiate_schema_equation (xs : list (ivar' L)) (p : schema xs) (p' : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [schema_equation xs p p'])
  : instantiate_schema xs p sigma TYPED = instantiate_schema xs p' sigma TYPED.
Proof.
  unfold instantiate_schema. apply materialise_alpha. unfold normal_instance.
  apply semantic_normalise_complete. now rewrite schema_equation_solves in SOLVES by exact TYPED.
Qed.

Lemma instantiate_schema_ext (xs : list (ivar' L)) (p : schema xs) (sigma : HOPU.assignment (L := L_H)) (sigma' : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  (TYPED' : HOPU.assignment_typed sigma')
  (AGREE : HOPU.assignment_equiv_on (HOPU.metas p.(schema_body)) sigma sigma')
  : instantiate_schema xs p sigma TYPED = instantiate_schema xs p sigma' TYPED'.
Proof.
  unfold instantiate_schema. apply materialise_alpha. unfold normal_instance.
  apply semantic_normalise_complete. apply HOPU.instantiate_equiv_on; [exact TYPED | exact TYPED' | exact p.(schema_typing) | exact AGREE].
Qed.

Corollary instantiate_schema_NbE (xs : list (ivar' L)) (p : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : instantiate_schema xs p sigma TYPED = materialise (NbE (HOPU.instantiate sigma p.(schema_body)) (HOPU.instantiate_typing sigma _ _ _ TYPED p.(schema_typing))).
Proof.
  unfold instantiate_schema, normal_instance. apply materialise_alpha. apply semantic_normalise_alpha.
Qed.

Corollary unify_schemata_most_general (xs : list (ivar' L)) (p : schema xs) (p' : schema xs) (sigma : HOPU.assignment (L := L_H))
  (RUN : unify_schemata xs p p' = HOPU.answer_solved sigma)
  : HOPU.most_general [schema_equation xs p p'] sigma.
Proof.
  eapply ExternalSchema.unify_most_general. exact RUN.
Qed.

Corollary schema_context_names (xs : list (ivar' L))
  : HOPU.context_names (schema_context xs) = map mk_name xs.
Proof.
  unfold HOPU.context_names, schema_context, FolViewer.variable_context. now rewrite map_map.
Qed.

Lemma of_formula_in_pattern (xs : list (ivar' L)) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  : schema_patternb xs (of_formula_in xs p COVERS) = true.
Proof.
  rewrite schema_patternb_spec. unfold normal_schema_body.
  apply HOPUInvariants.ground_normal_pattern with (A := frm_type); [apply semantic_normalise_normal | ].
  apply HOPUInvariants.semantic_normalise_ground. simpl. apply HOPU.embed_metas.
Qed.

Corollary schemata_pattern (xs : list (ivar' L)) (p : schema xs) (p' : schema xs)
  (PATTERN : schema_patternb xs p = true)
  (PATTERN' : schema_patternb xs p' = true)
  : Forall HOPU.equation_pattern (HOPU.initial_state [schema_equation xs p p']).(HOPU.pending_equations).
Proof.
  eapply ExternalSchema.schemata_pattern; [exact PATTERN | exact PATTERN'].
Qed.

Corollary unify_schemata_failure (xs : list (ivar' L)) (p : schema xs) (p' : schema xs) (reason : HOPU.kernel_failure (L := L_H))
  (PATTERN : schema_patternb xs p = true)
  (PATTERN' : schema_patternb xs p' = true)
  (RUN : unify_schemata xs p p' = HOPU.answer_failed reason)
  : forall sigma : HOPU.assignment (L := L_H), HOPU.assignment_typed sigma -> ~ HOPU.solves sigma [schema_equation xs p p'].
Proof.
  eapply ExternalSchema.unify_failure with (Gamma := schema_context xs) (p := p) (p' := p') (reason := reason); [exact PATTERN | exact PATTERN' | exact RUN].
Qed.

Corollary unify_schemata_complete (xs : list (ivar' L)) (p : schema xs) (p' : schema xs) (sigma : HOPU.assignment (L := L_H))
  (PATTERN : schema_patternb xs p = true)
  (PATTERN' : schema_patternb xs p' = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [schema_equation xs p p'])
  : exists sigma' : HOPU.assignment (L := L_H), unify_schemata xs p p' = HOPU.answer_solved sigma' /\ HOPU.most_general [schema_equation xs p p'] sigma'.
Proof.
  eapply ExternalSchema.unify_complete with (Gamma := schema_context xs) (p := p) (p' := p') (sigma := sigma); [exact PATTERN | exact PATTERN' | exact TYPED | exact SOLVES].
Qed.

Lemma unembed_typNe (Gamma : ctx schema_language) (M : trm schema_language) (A : typ schema_language)
  (NORMAL : typNe Gamma M A)
  : forall M', HOPU.unembed M = Some M' -> @typNe L_H Gamma M' A
with unembed_typNf (Gamma : ctx schema_language) (M : trm schema_language) (A : typ schema_language)
  (NORMAL : typNf Gamma M A)
  : forall M', HOPU.unembed M = Some M' -> @typNf L_H Gamma M' A.
Proof.
  - destruct NORMAL; intros M' OBS; simpl in OBS.
    + inv OBS. econs 1. now apply HOPU.unembed_lookup.
    + destruct (HOPU.unembed u) as [M'' | ] eqn: OBS'; [ | discriminate].
      destruct (HOPU.unembed v) as [M''' | ] eqn: OBS''; [ | discriminate].
      inv OBS. econs 2.
      * eapply unembed_typNe; eassumption.
      * eapply unembed_typNf; eassumption.
    + destruct c as [c | X]; [ | discriminate]. inv OBS. econs 3. reflexivity.
  - destruct NORMAL; intros M' OBS; simpl in OBS.
    + econs 1; [ | exact ty_basic]. eapply unembed_typNe; eassumption.
    + destruct (HOPU.unembed v) as [M'' | ] eqn: OBS'; [ | discriminate].
      inv OBS. apply @typNf_Lam with (L := L_H). eapply unembed_typNf; eassumption.
Qed.

(** Matching expands derived connectives before beta-eta normalization.
    The pattern condition is checked on this expanded body. The context xs may
    contain ordinary free variables; assignment images use their declared formal
    contexts and are closed by lambda abstraction at each occurrence. A solved body still requires the
    schema condition before it can be used as an axiom instance. *)
Definition expanded_schema (xs : list (ivar' L)) (p : schema xs) : schema xs :=
  {| schema_body := FolCanonical.expand p.(schema_body); schema_typing := FolCanonical.expand_typing _ _ _ p.(schema_typing); schema_condition := p.(schema_condition) |}.

Definition matching_equation (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p')) : HOPU.equation (L := schema_language) :=
  schema_equation xs (expanded_schema xs p) (of_formula_in xs p' COVERS).

Definition matching_patternb (xs : list (ivar' L)) (p : schema xs) : bool :=
  schema_patternb xs (expanded_schema xs p).

Lemma expand_instantiate_expanded (sigma : HOPU.assignment (L := L_H)) (Gamma : ctx schema_language) (M : trm schema_language) (A : typ schema_language)
  (TYPED : HOPU.assignment_typed sigma)
  (TYPING : Typing Gamma M A)
  : Gamma ⊢ FolCanonical.expand (HOPU.instantiate sigma (FolCanonical.expand M)) = FolCanonical.expand (HOPU.instantiate sigma M) ⦂ A.
Proof.
  eapply equality_transitive.
  - apply FolCanonical.expand_instantiate; [exact TYPED | now apply FolCanonical.expand_typing].
  - rewrite FolCanonical.expand_idempotent. apply equality_symmetric. now apply FolCanonical.expand_instantiate.
Qed.

Lemma expanded_matching_normal (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs p p' COVERS])
  : schema_context xs ⊢ FolCanonical.expand (normal_instance xs p sigma TYPED) = HOPU.embed (FolViewer.encode_frm p') ⦂ frm_type.
Proof.
  unfold matching_equation in SOLVES. rewrite schema_equation_solves in SOLVES by exact TYPED. simpl in SOLVES.
  rewrite HOPU.instantiate_embed in SOLVES. obtain EQUAL with SOLVES by FolCanonical.expand_equality.
  rewrite FolViewer.expand_embed_encode_frm in EQUAL.
  eapply equality_transitive.
  - apply equality_symmetric. apply FolCanonical.expand_equality. apply normal_instance_sound.
  - eapply equality_transitive; [ | exact EQUAL]. apply equality_symmetric.
    apply expand_instantiate_expanded; [exact TYPED | exact p.(schema_typing)].
Qed.

Definition match_formula (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p')) : HOPU.kernel_answer (L := L_H) :=
  ExternalSchema.match_term (schema_context xs) (expanded_schema xs p) (HOPU.embed (FolViewer.encode_frm p')) (HOPU.embed_typing _ _ _ (FolViewer.encode_frm_typing p' _ COVERS)) (HOPU.embed_metas (FolViewer.encode_frm p')).

Corollary match_formula_most_general (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (RUN : match_formula xs p p' COVERS = HOPU.answer_solved sigma)
  : HOPU.most_general [matching_equation xs p p' COVERS] sigma.
Proof.
  eapply ExternalSchema.match_term_most_general with (GROUND := HOPU.embed_metas (FolViewer.encode_frm p')). exact RUN.
Qed.

Corollary match_formula_complete_of_solves (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (PATTERN : matching_patternb xs p = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs p p' COVERS])
  : exists sigma', match_formula xs p p' COVERS = HOPU.answer_solved sigma' /\ HOPU.most_general [matching_equation xs p p' COVERS] sigma'.
Proof.
  apply unify_schemata_complete with (sigma := sigma); [exact PATTERN | apply of_formula_in_pattern | exact TYPED | exact SOLVES].
Qed.

Lemma ground_normal_materialise (xs : list (ivar' L)) (M : trm schema_language)
  (NORMAL : typNf (schema_context xs) M frm_type)
  (GROUND : HOPU.metas M = [])
  : exists p, materialise M = Some p.
Proof.
  obtain (M' & OBS) with GROUND by HOPU.unembed_complete.
  obtain NORMAL' with NORMAL OBS by unembed_typNf.
  pose proof (variable_context_individual xs) as CONTEXT.
  obtain (p & RESULT) with CONTEXT NORMAL' by FolNormalReadback.normal_canonical_frm_decodes.
  exists p. unfold materialise. now rewrite OBS.
Qed.

Lemma encoded_formula_covers (xs : list (ivar' L)) (p : InternalSyntax.frm L)
  (TYPING : Typing (schema_context xs) (HOPU.embed (FolViewer.encode_frm p)) frm_type)
  : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p).
Proof.
  intros x IN. apply Lookup_from_lookup_eq. symmetry. apply Lookup_iff.
  assert (FREE : is_free_in (mk_name x) (HOPU.embed (FolViewer.encode_frm p)) = true).
  { rewrite is_free_in_iff, HOPU.embed_FVs, FolViewer.encode_frm_FVs. now apply in_map. }
  obtain (A & [LOOKUP]) with TYPING FREE by HOPU.typing_free_lookup.
  obtain LOOKUP' with LOOKUP by HOPU.unembed_lookup.
  obtain EQ with LOOKUP' by FolNormalReadback.variable_context_individual. subst A. now econs.
Defined.

Lemma materialise_expand (Gamma : ctx schema_language) (M : trm schema_language) (p : InternalSyntax.frm L)
  (TYPING : Typing Gamma M frm_type)
  (RESULT : materialise M = Some p)
  : Gamma ⊢ FolCanonical.expand M = HOPU.embed (FolViewer.encode_frm p) ⦂ frm_type.
Proof.
  unfold materialise in RESULT. destruct (HOPU.unembed M) as [M' | ] eqn: OBS; [ | discriminate].
  obtain EQ with OBS by HOPU.embed_unembed. rewrite <- EQ in TYPING |- *.
  eapply FolCanonicalDecode.decode_canonical_frm_expand; [exact TYPING | exact RESULT].
Qed.

Lemma instance_covers (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L)
  (INSTANCE : instance_of xs p p')
  : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p').
Proof.
  apply encoded_formula_covers. apply Typing_retraction.
  destruct INSTANCE as [sigma TYPED p'' CONDITION RESULT ALPHA].
  pose proof (normal_instance_typing xs p sigma TYPED) as TYPING.
  obtain EQUAL with TYPING RESULT by materialise_expand.
  obtain ([TYPING'] & [TYPING'']) with EQUAL by equality_typing.
  econs. eapply Typing_alpha with (M := HOPU.embed (FolViewer.encode_frm p'')); [exact TYPING'' | ].
  apply HOPU.embed_alpha_iff. now apply FolViewer.encode_frm_alpha_iff.
Defined.

Lemma instance_expanded_solution (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (p'' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (TYPED : HOPU.assignment_typed sigma)
  (RESULT : instantiate_schema xs p sigma TYPED = Some p'')
  (ALPHA : InternalSyntax.alpha_equiv p'' p')
  : HOPU.solves (FolCanonical.expand_assignment sigma) [matching_equation xs p p' COVERS].
Proof.
  unfold matching_equation. rewrite schema_equation_solves by now apply FolCanonical.expand_assignment_typed. simpl. rewrite HOPU.instantiate_embed.
  eapply equality_transitive.
  - apply equality_symmetric. apply FolCanonical.expand_instantiate; [exact TYPED | exact p.(schema_typing)].
  - eapply equality_transitive.
    + apply FolCanonical.expand_equality. apply normal_instance_sound.
    + eapply equality_transitive.
      * eapply materialise_expand; [apply normal_instance_typing | exact RESULT].
      * apply equality_symmetric. apply alpha_equiv_equality.
        { apply HOPU.embed_typing. apply FolViewer.encode_frm_typing. exact COVERS. }
        { setoid_rewrite HOPU.embed_alpha_iff. rewrite FolViewer.encode_frm_alpha_iff. now symmetry. }
Qed.

Lemma match_formula_complete (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (PATTERN : matching_patternb xs p = true)
  (INSTANCE : instance_of xs p p')
  : exists sigma, match_formula xs p p' COVERS = HOPU.answer_solved sigma /\ HOPU.most_general [matching_equation xs p p' COVERS] sigma.
Proof.
  destruct INSTANCE as [sigma TYPED p'' CONDITION RESULT ALPHA].
  apply match_formula_complete_of_solves with (sigma := FolCanonical.expand_assignment sigma).
  - exact PATTERN.
  - now apply FolCanonical.expand_assignment_typed.
  - eapply instance_expanded_solution; [exact RESULT | exact ALPHA].
Qed.

Corollary match_formula_failure (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (reason : HOPU.kernel_failure (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (PATTERN : matching_patternb xs p = true)
  (RUN : match_formula xs p p' COVERS = HOPU.answer_failed reason)
  : ~ instance_of xs p p'.
Proof.
  intros INSTANCE. obtain (sigma & RUN' & GENERAL) with COVERS PATTERN INSTANCE by match_formula_complete. congruence.
Qed.

Lemma materialise_expanded_normal (xs : list (ivar' L)) (M : trm schema_language) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (NORMAL : typNf (schema_context xs) M frm_type)
  (EQUAL : schema_context xs ⊢ FolCanonical.expand M = HOPU.embed (FolViewer.encode_frm p) ⦂ frm_type)
  : exists p', materialise M = Some p' /\ InternalSyntax.alpha_equiv p' p.
Proof.
  obtain (NORMAL' & EQUAL') with NORMAL by FolCanonicalSound.expand_normal_correct.
  assert (ALPHA : alpha_equiv (FolCanonicalSound.expand_normal M) (HOPU.embed (FolViewer.encode_frm p))).
  { rewrite <- @typNf_equality_iff_alpha with (L := schema_language) (Gamma := schema_context xs) (A := frm_type).
    - eapply equality_transitive; [ | exact EQUAL]. now apply equality_symmetric.
    - exact NORMAL'.
    - apply HOPU.embed_typNf. now apply FolViewer.encode_frm_normal.
  }
  obtain EMPTY with ALPHA by HOPU.metas_alpha. rewrite HOPU.embed_metas in EMPTY.
  assert (GROUND : HOPU.metas M = []).
  { destruct (HOPU.metas M) as [ | X Xs] eqn: METAS; [reflexivity | ].
    exfalso. assert (IN : In X (HOPU.metas M)) by now rewrite METAS; left.
    rewrite <- FolCanonicalSound.expand_normal_metas in IN. rewrite EMPTY in IN. contradiction.
  }
  obtain (p' & RESULT) with NORMAL GROUND by ground_normal_materialise.
  obtain [TYPING] with NORMAL by typNf_Typing.
  obtain READBACK with TYPING RESULT by materialise_expand.
  obtain ([TYPING'] & [TYPING'']) with READBACK by equality_typing.
  obtain COVERS' with TYPING'' by encoded_formula_covers.
  exists p'. split; [exact RESULT | ].
  rewrite <- FolViewer.encode_frm_alpha_iff. rewrite <- HOPU.embed_alpha_iff.
  rewrite <- @typNf_equality_iff_alpha with (L := schema_language) (Gamma := schema_context xs) (A := frm_type).
  - eapply equality_transitive; [ | exact EQUAL]. now apply equality_symmetric.
  - apply HOPU.embed_typNf. now apply FolViewer.encode_frm_normal.
  - apply HOPU.embed_typNf. now apply FolViewer.encode_frm_normal.
Qed.

Lemma match_formula_sound (xs : list (ivar' L)) (p : schema xs) (p' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (CONDITION : p.(schema_condition) sigma)
  (RUN : match_formula xs p p' COVERS = HOPU.answer_solved sigma)
  : instance_of xs p p'.
Proof.
  obtain [TYPED SOLVES GENERAL] with RUN by match_formula_most_general.
  obtain EQUAL with TYPED SOLVES by expanded_matching_normal.
  pose proof (normal_instance_normal xs p sigma TYPED) as NORMAL.
  obtain (p'' & RESULT & ALPHA) with COVERS NORMAL EQUAL by materialise_expanded_normal.
  eapply instance_of_intro with (sigma := sigma) (TYPED := TYPED); [exact CONDITION | exact RESULT | exact ALPHA].
Qed.

Lemma match_formula_proves (xs : list (ivar' L)) (Ss : ensemble (schema xs)) (p : schema xs) (p' : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p'))
  (MEMBER : p \in Ss)
  (CONDITION : p.(schema_condition) sigma)
  (RUN : match_formula xs p p' COVERS = HOPU.answer_solved sigma)
  : proves (theory xs Ss) p'.
Proof.
  eapply instance_proves; [exact MEMBER | ].
  eapply match_formula_sound; [exact CONDITION | exact RUN].
Qed.

Definition assignment_typedb (theta : HOPU.finite_assignment (L := L_H)) : bool :=
  forallb (fun p => Prelude.eqb (@TypeInfer schema_language (HOPU.meta_context (fst p)) (snd p)) (Some (HOPU.meta_type (fst p)))) theta.

Lemma checked_assignment_typing (theta : HOPU.finite_assignment (L := L_H))
  (CHECK : assignment_typedb theta = true)
  : HOPU.finite_assignment_typed theta.
Proof.
  intros X M IN. apply TypeInfer_eq_Some_elim.
  unfold assignment_typedb in CHECK. rewrite forallb_forall in CHECK.
  obtain EQ with IN by CHECK. rewrite eqb_spec in EQ. symmetry. exact EQ.
Defined.

Lemma assignment_typedb_spec (theta : HOPU.finite_assignment (L := L_H))
  : assignment_typedb theta = true <-> inhabited (HOPU.finite_assignment_typed theta).
Proof.
  split.
  - intros CHECK. econs. now apply checked_assignment_typing.
  - intros [TYPED]. unfold assignment_typedb. rewrite forallb_forall.
    intros [X M] IN. rewrite eqb_spec. simpl.
    apply TypeInfer_eq_Some_intro. now apply TYPED.
Qed.

Definition formula_alphab (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L) : bool :=
  if alpha_equiv_dec (FolViewer.encode_frm p) (FolViewer.encode_frm p') then true else false.

Lemma formula_alphab_spec (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L)
  : formula_alphab p p' = true <-> InternalSyntax.alpha_equiv p p'.
Proof.
  unfold formula_alphab. rewrite <- FolViewer.encode_frm_alpha_iff.
  destruct (alpha_equiv_dec (FolViewer.encode_frm p) (FolViewer.encode_frm p')); intuition discriminate.
Qed.

#[projections(primitive)]
Class condition_checker (xs : list (ivar' L)) (S : schema xs) : Type :=
  condition_checker_intro
  { conditionb : HOPU.finite_assignment (L := L_H) -> bool
  ; conditionb_spec : forall theta : HOPU.finite_assignment (L := L_H), forall TYPED : HOPU.finite_assignment_typed theta, conditionb theta = true <-> S.(schema_condition) (HOPU.assignment_of_list theta)
  }.

#[local] Arguments condition_checker_intro (xs) (S) (conditionb) (conditionb_spec) : clear implicits.
#[local] Arguments conditionb {xs} {S} (_) (theta).
#[local] Arguments conditionb_spec {xs} {S} (_) (theta) (TYPED).

Definition check_instance_result (xs : list (ivar' L)) (S : schema xs) (theta : HOPU.finite_assignment (L := L_H)) (p : InternalSyntax.frm L) : bool :=
  match Bool.bool_dec (assignment_typedb theta) true with
  | left CHECK => maybe false (fun p' => formula_alphab p' p) (instantiate_schema xs S (HOPU.assignment_of_list theta) (HOPU.assignment_of_list_typed theta (checked_assignment_typing theta CHECK)))
  | right _ => false
  end.

Lemma check_instance_result_spec (xs : list (ivar' L)) (S : schema xs) (theta : HOPU.finite_assignment (L := L_H)) (p : InternalSyntax.frm L)
  : check_instance_result xs S theta p = true <-> (exists TYPED : HOPU.finite_assignment_typed theta, exists p' : InternalSyntax.frm L, instantiate_schema xs S (HOPU.assignment_of_list theta) (HOPU.assignment_of_list_typed theta TYPED) = Some p' /\ InternalSyntax.alpha_equiv p' p).
Proof.
  unfold check_instance_result. destruct (Bool.bool_dec (assignment_typedb theta) true) as [CHECK | CHECK].
  - set (TYPED := checked_assignment_typing theta CHECK).
    split.
    + destruct (instantiate_schema xs S (HOPU.assignment_of_list theta) (HOPU.assignment_of_list_typed theta TYPED)) as [p' | ] eqn: RESULT; [ | discriminate].
      intros ALPHA. exists TYPED, p'. split; [exact RESULT | ].
      now rewrite <- formula_alphab_spec.
    + intros (TYPED' & p' & RESULT & ALPHA).
      assert (SAME : instantiate_schema xs S (HOPU.assignment_of_list theta) (HOPU.assignment_of_list_typed theta TYPED) = instantiate_schema xs S (HOPU.assignment_of_list theta) (HOPU.assignment_of_list_typed theta TYPED')).
      { apply instantiate_schema_ext. intros X IN. apply equality_refl.
        exact (HOPU.assignment_of_list_typed theta TYPED X).
      }
      rewrite SAME, RESULT. simpl. now rewrite formula_alphab_spec.
  - split; [discriminate | ]. intros (TYPED & p' & RESULT & ALPHA). exfalso.
    apply CHECK. rewrite assignment_typedb_spec. now econs.
Qed.

Definition check_instance (xs : list (ivar' L)) (S : schema xs) (CHECKER : condition_checker xs S) (theta : HOPU.finite_assignment (L := L_H)) (p : InternalSyntax.frm L) : bool :=
  CHECKER.(conditionb) theta && check_instance_result xs S theta p.

Lemma instance_of_by_computation_with_condition (xs : list (ivar' L)) (S : schema xs) (theta : HOPU.finite_assignment (L := L_H)) (p : InternalSyntax.frm L)
  (CONDITION : S.(schema_condition) (HOPU.assignment_of_list theta))
  (CHECK : check_instance_result xs S theta p = true)
  : instance_of xs S p.
Proof.
  rewrite check_instance_result_spec in CHECK. destruct CHECK as (TYPED & p' & RESULT & ALPHA).
  eapply instance_of_intro; [exact CONDITION | exact RESULT | exact ALPHA].
Qed.

Lemma instance_of_by_computation (xs : list (ivar' L)) (S : schema xs) (CHECKER : condition_checker xs S) (theta : HOPU.finite_assignment (L := L_H)) (p : InternalSyntax.frm L)
  (CHECK : check_instance xs S CHECKER theta p = true)
  : instance_of xs S p.
Proof.
  unfold check_instance in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as (CONDITION & RESULT).
  rewrite check_instance_result_spec in RESULT. destruct RESULT as (TYPED & p' & RESULT & ALPHA).
  eapply instance_of_intro; [ | exact RESULT | exact ALPHA].
  now apply CHECKER.(conditionb_spec) with (theta := theta) (TYPED := TYPED).
Qed.

Lemma check_instance_complete (xs : list (ivar' L)) (S : schema xs) (CHECKER : condition_checker xs S) (theta : HOPU.finite_assignment (L := L_H)) (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L)
  (TYPED : HOPU.finite_assignment_typed theta)
  (CONDITION : S.(schema_condition) (HOPU.assignment_of_list theta))
  (RESULT : instantiate_schema xs S (HOPU.assignment_of_list theta) (HOPU.assignment_of_list_typed theta TYPED) = Some p')
  (ALPHA : InternalSyntax.alpha_equiv p' p)
  : check_instance xs S CHECKER theta p = true.
Proof.
  unfold check_instance. rewrite andb_true_iff. split.
  - now apply CHECKER.(conditionb_spec) with (theta := theta) (TYPED := TYPED).
  - rewrite check_instance_result_spec. exists TYPED, p'. now split.
Qed.

Definition matching_support (xs : list (ivar' L)) (S : schema xs) : list (HOPU.meta (L := L_H)) :=
  nodup HOPU.meta_hasEqDec (HOPU.metas (normal_schema_body xs (expanded_schema xs S))).

Corollary matching_support_nodup (xs : list (ivar' L)) (S : schema xs)
  : NoDup (matching_support xs S).
Proof.
  apply NoDup_nodup.
Qed.

Corollary in_matching_support (xs : list (ivar' L)) (S : schema xs) (X : HOPU.meta (L := L_H))
  : In X (matching_support xs S) <-> In X (HOPU.metas (normal_schema_body xs (expanded_schema xs S))).
Proof.
  now setoid_rewrite nodup_In.
Qed.

Definition canonical_image (sigma : HOPU.assignment (L := L_H)) (TYPED : HOPU.assignment_typed sigma) : HOPU.assignment (L := L_H) :=
  ExternalSchema.normal_assignment (FolCanonical.expand_assignment sigma) (FolCanonical.expand_assignment_typed sigma TYPED).

Corollary canonical_image_typed (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.assignment_typed (canonical_image sigma TYPED).
Proof.
  apply ExternalSchema.normal_assignment_typed.
Defined.

Corollary canonical_image_normal (sigma : HOPU.assignment (L := L_H)) (X : HOPU.meta (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : @typNf schema_language (HOPU.meta_context X) (canonical_image sigma TYPED X) (HOPU.meta_type X).
Proof.
  apply ExternalSchema.normal_assignment_normal.
Qed.

Definition canonical_assignment (xs : list (ivar' L)) (S : schema xs) (sigma : HOPU.assignment (L := L_H)) (TYPED : HOPU.assignment_typed sigma) : HOPU.finite_assignment (L := L_H) :=
  HOPUSessionCore.snapshot (matching_support xs S) (canonical_image sigma TYPED).

Corollary canonical_assignment_typed (xs : list (ivar' L)) (S : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.finite_assignment_typed (canonical_assignment xs S sigma TYPED).
Proof.
  apply HOPUSessionCore.snapshot_typed. apply canonical_image_typed.
Defined.

Corollary canonical_assignment_lookup (xs : list (ivar' L)) (S : schema xs) (sigma : HOPU.assignment (L := L_H)) (X : HOPU.meta (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  (IN : In X (matching_support xs S))
  : HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED) X = canonical_image sigma TYPED X.
Proof.
  apply HOPUSessionCore.snapshot_lookup. exact IN.
Qed.

Corollary canonical_assignment_frame (xs : list (ivar' L)) (S : schema xs) (sigma : HOPU.assignment (L := L_H)) (X : HOPU.meta (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  (NOT_IN : ~ In X (matching_support xs S))
  : HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED) X = HOPU.identity_assignment X.
Proof.
  apply HOPUSessionCore.assignment_of_list_frame. unfold canonical_assignment.
  now rewrite HOPUSessionCore.snapshot_domain.
Qed.

Lemma canonical_assignment_equiv (xs : list (ivar' L)) (S : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : HOPU.assignment_equiv_on (matching_support xs S) (FolCanonical.expand_assignment sigma) (HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED)).
Proof.
  intros X IN. rewrite canonical_assignment_lookup by exact IN.
  apply ExternalSchema.normal_assignment_sound.
Qed.

Lemma canonical_assignment_body (xs : list (ivar' L)) (S : schema xs) (sigma : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  : schema_context xs ⊢ HOPU.instantiate (FolCanonical.expand_assignment sigma) (FolCanonical.expand S.(schema_body)) = HOPU.instantiate (HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED)) (FolCanonical.expand S.(schema_body)) ⦂ frm_type.
Proof.
  assert (NORMAL : schema_context xs ⊢ FolCanonical.expand S.(schema_body) = normal_schema_body xs (expanded_schema xs S) ⦂ frm_type).
  { apply semantic_normalise_sound. }
  eapply equality_transitive.
  - apply HOPU.instantiate_equality; [now apply FolCanonical.expand_assignment_typed | exact NORMAL].
  - eapply equality_transitive.
    + apply HOPU.instantiate_equiv_on.
      * now apply FolCanonical.expand_assignment_typed.
      * apply HOPU.assignment_of_list_typed. apply canonical_assignment_typed.
      * apply semantic_normalise_typing.
      * intros X IN. apply canonical_assignment_equiv. rewrite in_matching_support. exact IN.
    + apply equality_symmetric. apply HOPU.instantiate_equality.
      * apply HOPU.assignment_of_list_typed. apply canonical_assignment_typed.
      * exact NORMAL.
Qed.

Lemma expanded_solution (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs S p COVERS])
  : HOPU.solves (FolCanonical.expand_assignment sigma) [matching_equation xs S p COVERS].
Proof.
  unfold matching_equation in *. rewrite schema_equation_solves in SOLVES by exact TYPED.
  rewrite schema_equation_solves by now apply FolCanonical.expand_assignment_typed. simpl in *.
  rewrite HOPU.instantiate_embed in *. obtain EQUAL with SOLVES by FolCanonical.expand_equality.
  rewrite FolViewer.expand_embed_encode_frm in EQUAL.
  pose proof S.(schema_typing) as TYPING.
  obtain EXPANDED with TYPING by FolCanonical.expand_typing.
  obtain COMPAT with TYPED EXPANDED by FolCanonical.expand_instantiate.
  rewrite FolCanonical.expand_idempotent in COMPAT.
  eapply equality_transitive; [ | exact EQUAL]. now apply equality_symmetric.
Qed.

Lemma canonical_assignment_solves (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs S p COVERS])
  : HOPU.solves (HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED)) [matching_equation xs S p COVERS].
Proof.
  obtain SOLVES' with COVERS TYPED SOLVES by expanded_solution.
  unfold matching_equation in *. rewrite schema_equation_solves in SOLVES' by now apply FolCanonical.expand_assignment_typed.
  assert (TYPED' : HOPU.assignment_typed (HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED))).
  { apply HOPU.assignment_of_list_typed. apply canonical_assignment_typed. }
  rewrite schema_equation_solves by exact TYPED'. simpl in *.
  rewrite HOPU.instantiate_embed in *.
  eapply equality_transitive; [ | exact SOLVES'].
  apply equality_symmetric. apply canonical_assignment_body.
Qed.

#[projections(primitive)]
Class automatic_condition (xs : list (ivar' L)) (S : schema xs) : Type :=
  automatic_condition_intro
  { automatic_checker : condition_checker xs S
  ; condition_canonical : forall sigma : HOPU.assignment (L := L_H), forall TYPED : HOPU.assignment_typed sigma, S.(schema_condition) sigma -> S.(schema_condition) (HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED))
  ; condition_support_alpha : forall sigma : HOPU.assignment (L := L_H), forall sigma' : HOPU.assignment (L := L_H), HOPU.assignment_typed sigma -> HOPU.assignment_typed sigma' -> (forall X : HOPU.meta (L := L_H), In X (matching_support xs S) -> alpha_equiv (sigma X) (sigma' X)) -> S.(schema_condition) sigma -> S.(schema_condition) sigma'
  }.

#[local] Arguments automatic_condition_intro (xs) (S) (automatic_checker) (condition_canonical) (condition_support_alpha) : clear implicits.
#[local] Arguments automatic_checker {xs} {S} (_).
#[local] Arguments condition_canonical {xs} {S} (_) (sigma) (TYPED) (_).
#[local] Arguments condition_support_alpha {xs} {S} (_) (sigma) (sigma') (_) (_) (_) (_).

Definition condition_checker_true (xs : list (ivar' L)) (S : schema xs) (TRUE : forall sigma : HOPU.assignment (L := L_H), S.(schema_condition) sigma) : condition_checker xs S.
Proof.
  refine {| conditionb := fun _ => true |}.
  intros theta TYPED. split.
  - intros CHECK. apply TRUE.
  - reflexivity.
Defined.

Definition automatic_condition_true (xs : list (ivar' L)) (S : schema xs) (TRUE : forall sigma : HOPU.assignment (L := L_H), S.(schema_condition) sigma) : automatic_condition xs S.
Proof.
  refine {| automatic_checker := condition_checker_true xs S TRUE |}.
  - intros sigma TYPED CONDITION. apply TRUE.
  - intros sigma sigma' TYPED TYPED' ALPHA CONDITION. apply TRUE.
Defined.

Corollary canonical_image_alpha (sigma : HOPU.assignment (L := L_H)) (sigma' : HOPU.assignment (L := L_H)) (X : HOPU.meta (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  (TYPED' : HOPU.assignment_typed sigma')
  (EQUAL : @equality schema_language (HOPU.meta_context X) (FolCanonical.expand (sigma X)) (FolCanonical.expand (sigma' X)) (HOPU.meta_type X))
  : alpha_equiv (canonical_image sigma TYPED X) (canonical_image sigma' TYPED' X).
Proof.
  apply semantic_normalise_complete. exact EQUAL.
Qed.

Lemma canonical_assignment_alpha (xs : list (ivar' L)) (S : schema xs) (sigma : HOPU.assignment (L := L_H)) (sigma' : HOPU.assignment (L := L_H))
  (TYPED : HOPU.assignment_typed sigma)
  (TYPED' : HOPU.assignment_typed sigma')
  (AGREE : HOPU.assignment_equiv_on (matching_support xs S) (FolCanonical.expand_assignment sigma) (FolCanonical.expand_assignment sigma'))
  : forall X : HOPU.meta (L := L_H), In X (matching_support xs S) -> alpha_equiv (HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED) X) (HOPU.assignment_of_list (canonical_assignment xs S sigma' TYPED') X).
Proof.
  intros X IN. rewrite !canonical_assignment_lookup by exact IN.
  apply canonical_image_alpha. now apply AGREE.
Qed.

Lemma canonical_assignment_result (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs S p COVERS])
  : check_instance_result xs S (canonical_assignment xs S sigma TYPED) p = true.
Proof.
  pose proof (canonical_assignment_typed xs S sigma TYPED) as FINITE_TYPED.
  pose (TYPED' := HOPU.assignment_of_list_typed _ FINITE_TYPED).
  obtain SOLVES' with COVERS TYPED SOLVES by canonical_assignment_solves.
  obtain EQUAL with TYPED' SOLVES' by expanded_matching_normal.
  pose proof (normal_instance_normal xs S _ TYPED') as NORMAL.
  obtain (p' & RESULT & ALPHA) with COVERS NORMAL EQUAL by materialise_expanded_normal.
  rewrite check_instance_result_spec. exists FINITE_TYPED, p'. split; [exact RESULT | exact ALPHA].
Qed.

Lemma match_formula_assignment_typed (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (RUN : match_formula xs S p COVERS = HOPU.answer_solved sigma)
  : HOPU.assignment_typed sigma.
Proof.
  intros X. apply Typing_retraction.
  obtain [TYPED SOLVES GENERAL] with RUN by match_formula_most_general.
  econs. apply TYPED.
Defined.

Variant instance_search_result : Type :=
  | instance_found (theta : HOPU.finite_assignment (L := L_H))
  | instance_matching_failed (reason : HOPU.kernel_failure (L := L_H))
  | instance_condition_failed (theta : HOPU.finite_assignment (L := L_H))
  | instance_readback_failed (theta : HOPU.finite_assignment (L := L_H)).

Definition checked_instance_candidate (xs : list (ivar' L)) (S : schema xs) (CHECKER : condition_checker xs S) (theta : HOPU.finite_assignment (L := L_H)) (p : InternalSyntax.frm L) : instance_search_result :=
  if CHECKER.(conditionb) theta then
    if check_instance_result xs S theta p then instance_found theta else instance_readback_failed theta
  else
    instance_condition_failed theta.

Lemma checked_instance_candidate_sound (xs : list (ivar' L)) (S : schema xs) (CHECKER : condition_checker xs S) (theta : HOPU.finite_assignment (L := L_H)) (theta' : HOPU.finite_assignment (L := L_H)) (p : InternalSyntax.frm L)
  (RUN : checked_instance_candidate xs S CHECKER theta p = instance_found theta')
  : check_instance xs S CHECKER theta' p = true.
Proof.
  unfold checked_instance_candidate in RUN.
  destruct (CHECKER.(conditionb) theta) eqn: CONDITION; [ | discriminate].
  destruct (check_instance_result xs S theta p) eqn: RESULT; [ | discriminate].
  inv RUN. unfold check_instance. now rewrite CONDITION, RESULT.
Qed.

Definition find_instance_from_answer (xs : list (ivar' L)) (S : schema xs) (check_candidate : HOPU.finite_assignment (L := L_H) -> instance_search_result) (p : InternalSyntax.frm L) (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p)) (answer : HOPU.kernel_answer (L := L_H)) (RUN : match_formula xs S p COVERS = answer) : instance_search_result.
Proof.
  destruct answer as [sigma | reason]; [ | exact (instance_matching_failed reason)].
  exact (check_candidate (canonical_assignment xs S sigma (match_formula_assignment_typed xs S p sigma COVERS RUN))).
Defined.

Definition find_instance (xs : list (ivar' L)) (S : schema xs) (CHECKER : condition_checker xs S) (p : InternalSyntax.frm L) (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p)) : instance_search_result :=
  find_instance_from_answer xs S (fun theta => checked_instance_candidate xs S CHECKER theta p) p COVERS (match_formula xs S p COVERS) eq_refl.

Definition find_candidate (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p)) : instance_search_result :=
  find_instance_from_answer xs S instance_found p COVERS (match_formula xs S p COVERS) eq_refl.

Definition found_assignment (result : instance_search_result) : option (HOPU.finite_assignment (L := L_H)) :=
  match result with
  | instance_found theta => Some theta
  | _ => None
  end.

Lemma find_instance_from_answer_sound (xs : list (ivar' L)) (S : schema xs) (CHECKER : condition_checker xs S) (p : InternalSyntax.frm L) (answer : HOPU.kernel_answer (L := L_H)) (theta : HOPU.finite_assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (RUN : match_formula xs S p COVERS = answer)
  (FOUND : find_instance_from_answer xs S (fun theta => checked_instance_candidate xs S CHECKER theta p) p COVERS answer RUN = instance_found theta)
  : instance_of xs S p.
Proof.
  destruct answer as [sigma | reason]; simpl in FOUND; [ | discriminate].
  apply instance_of_by_computation with (CHECKER := CHECKER) (theta := theta).
  eapply checked_instance_candidate_sound. exact FOUND.
Qed.

Corollary find_instance_sound (xs : list (ivar' L)) (S : schema xs) (CHECKER : condition_checker xs S) (p : InternalSyntax.frm L) (theta : HOPU.finite_assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (FOUND : find_instance xs S CHECKER p COVERS = instance_found theta)
  : instance_of xs S p.
Proof.
  eapply find_instance_from_answer_sound. exact FOUND.
Qed.

Lemma find_candidate_from_answer_result (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (answer : HOPU.kernel_answer (L := L_H)) (theta : HOPU.finite_assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (RUN : match_formula xs S p COVERS = answer)
  (FOUND : find_instance_from_answer xs S instance_found p COVERS answer RUN = instance_found theta)
  : check_instance_result xs S theta p = true.
Proof.
  destruct answer as [sigma | reason]; [ | discriminate].
  change (instance_found (canonical_assignment xs S sigma (match_formula_assignment_typed xs S p sigma COVERS RUN)) = instance_found theta) in FOUND.
  injection FOUND as <-. apply canonical_assignment_result with (COVERS := COVERS).
  obtain [TYPED SOLVES GENERAL] with RUN by match_formula_most_general. exact SOLVES.
Qed.

Corollary find_candidate_result (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (theta : HOPU.finite_assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (FOUND : find_candidate xs S p COVERS = instance_found theta)
  : check_instance_result xs S theta p = true.
Proof.
  eapply find_candidate_from_answer_result. exact FOUND.
Qed.

Lemma find_candidate_sound (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (theta : HOPU.finite_assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (CONDITION : S.(schema_condition) (HOPU.assignment_of_list theta))
  (FOUND : find_candidate xs S p COVERS = instance_found theta)
  : instance_of xs S p.
Proof.
  apply instance_of_by_computation_with_condition with (theta := theta); [exact CONDITION | ].
  eapply find_candidate_result. exact FOUND.
Qed.

Definition matching_anchoredb (xs : list (ivar' L)) (S : schema xs) : bool :=
  ExternalSchema.anchoredb (schema_context xs) (expanded_schema xs S).

Corollary matching_anchoredb_spec (xs : list (ivar' L)) (S : schema xs)
  : matching_anchoredb xs S = true <-> ExternalSchema.anchored (schema_context xs) (expanded_schema xs S).
Proof.
  now rewrite <- ExternalSchema.anchoredb_spec.
Qed.

Corollary matching_equation_ground (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  : HOPUSolver.matching_problem [matching_equation xs S p COVERS].
Proof.
  apply ExternalSchema.matching_equation_ground. apply HOPU.embed_metas.
Qed.

Corollary matching_equation_support (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  : HOPUSolver.normalised_support [matching_equation xs S p COVERS] = HOPU.metas (normal_schema_body xs (expanded_schema xs S)).
Proof.
  apply ExternalSchema.matching_equation_support. apply HOPU.embed_metas.
Qed.

Corollary matching_support_normalised (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  : nodup HOPU.meta_hasEqDec (HOPUSolver.normalised_support [matching_equation xs S p COVERS]) = matching_support xs S.
Proof.
  now rewrite matching_equation_support.
Qed.

Corollary in_matching_equation_support (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (X : HOPU.meta (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  : In X (HOPUSolver.normalised_support [matching_equation xs S p COVERS]) <-> In X (matching_support xs S).
Proof.
  rewrite matching_equation_support, in_matching_support. reflexivity.
Qed.

Corollary matching_equation_anchored (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  : HOPUSolver.anchored [matching_equation xs S p COVERS] <-> matching_anchoredb xs S = true.
Proof.
  rewrite matching_anchoredb_spec. apply ExternalSchema.matching_equation_anchored. apply HOPU.embed_metas.
Qed.

Lemma matching_solutions_unique (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H)) (sigma' : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (TYPED' : HOPU.assignment_typed sigma')
  (SOLVES : HOPU.solves sigma [matching_equation xs S p COVERS])
  (SOLVES' : HOPU.solves sigma' [matching_equation xs S p COVERS])
  : HOPU.assignment_equiv_on (matching_support xs S) sigma sigma'.
Proof.
  intros X IN.
  eapply HOPUSolver.anchored_matching_solutions_unique; [exact TYPED | exact TYPED' | apply matching_equation_ground | | exact SOLVES | exact SOLVES' | ].
  - now rewrite matching_equation_anchored.
  - now rewrite in_matching_equation_support.
Qed.

Lemma canonical_assignments_of_solutions_alpha (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H)) (sigma' : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (TYPED' : HOPU.assignment_typed sigma')
  (SOLVES : HOPU.solves (FolCanonical.expand_assignment sigma) [matching_equation xs S p COVERS])
  (SOLVES' : HOPU.solves (FolCanonical.expand_assignment sigma') [matching_equation xs S p COVERS])
  : forall X : HOPU.meta (L := L_H), In X (matching_support xs S) -> alpha_equiv (HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED) X) (HOPU.assignment_of_list (canonical_assignment xs S sigma' TYPED') X).
Proof.
  apply canonical_assignment_alpha. eapply matching_solutions_unique; [exact ANCHORED | | | exact SOLVES | exact SOLVES'].
  - now apply FolCanonical.expand_assignment_typed.
  - now apply FolCanonical.expand_assignment_typed.
Qed.

Lemma canonical_condition_transport (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H)) (sigma' : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (TYPED' : HOPU.assignment_typed sigma')
  (SOLVES : HOPU.solves (FolCanonical.expand_assignment sigma) [matching_equation xs S p COVERS])
  (SOLVES' : HOPU.solves (FolCanonical.expand_assignment sigma') [matching_equation xs S p COVERS])
  (CONDITION : S.(schema_condition) sigma)
  : S.(schema_condition) (HOPU.assignment_of_list (canonical_assignment xs S sigma' TYPED')).
Proof.
  eapply AUTO.(condition_support_alpha) with (sigma := HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED)).
  - apply HOPU.assignment_of_list_typed. apply canonical_assignment_typed.
  - apply HOPU.assignment_of_list_typed. apply canonical_assignment_typed.
  - eapply canonical_assignments_of_solutions_alpha; [exact ANCHORED | exact SOLVES | exact SOLVES'].
  - now apply AUTO.(condition_canonical).
Qed.

Lemma canonical_condition_of_instance_solution (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs S p COVERS])
  (INSTANCE : instance_of xs S p)
  : S.(schema_condition) (HOPU.assignment_of_list (canonical_assignment xs S sigma TYPED)).
Proof.
  destruct INSTANCE as [sigma' TYPED' p' CONDITION RESULT ALPHA].
  eapply canonical_condition_transport with (sigma := sigma') (TYPED := TYPED'); [exact AUTO | exact ANCHORED | | | exact CONDITION].
  - eapply instance_expanded_solution; [exact RESULT | exact ALPHA].
  - eapply expanded_solution; [exact TYPED | exact SOLVES].
Qed.

Lemma canonical_image_ground_of_solution (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H)) (X : HOPU.meta (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves (FolCanonical.expand_assignment sigma) [matching_equation xs S p COVERS])
  (IN : In X (matching_support xs S))
  : HOPU.metas (canonical_image sigma TYPED X) = [].
Proof.
  unfold canonical_image, ExternalSchema.normal_assignment.
  pose proof (semantic_normalise_alpha _ _ _ (FolCanonical.expand_assignment_typed sigma TYPED X)) as ALPHA.
  obtain SUPPORT with ALPHA by HOPU.metas_alpha. transitivity (HOPU.metas (NbE (FolCanonical.expand_assignment sigma X) (FolCanonical.expand_assignment_typed sigma TYPED X))); [exact SUPPORT | ].
  eapply HOPUSolver.anchored_solution_image_ground; [apply matching_equation_ground | | exact SOLVES | ].
  - now rewrite matching_equation_anchored.
  - now rewrite in_matching_equation_support.
Qed.

Lemma canonical_assignment_condition_complete (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs S p COVERS])
  (INSTANCE : instance_of xs S p)
  : AUTO.(automatic_checker).(conditionb) (canonical_assignment xs S sigma TYPED) = true.
Proof.
  apply AUTO.(automatic_checker).(conditionb_spec) with (TYPED := canonical_assignment_typed xs S sigma TYPED).
  eapply canonical_condition_of_instance_solution; [exact AUTO | exact ANCHORED | exact SOLVES | exact INSTANCE].
Qed.

Lemma checked_canonical_candidate_complete (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs S p COVERS])
  (INSTANCE : instance_of xs S p)
  : checked_instance_candidate xs S AUTO.(automatic_checker) (canonical_assignment xs S sigma TYPED) p = instance_found (canonical_assignment xs S sigma TYPED).
Proof.
  assert (CONDITION : AUTO.(automatic_checker).(conditionb) (canonical_assignment xs S sigma TYPED) = true).
  { eapply canonical_assignment_condition_complete; [exact ANCHORED | exact SOLVES | exact INSTANCE]. }
  assert (RESULT : check_instance_result xs S (canonical_assignment xs S sigma TYPED) p = true).
  { eapply canonical_assignment_result. exact SOLVES. }
  unfold checked_instance_candidate. now rewrite CONDITION, RESULT.
Qed.

Lemma match_formula_anchored_complete_of_solves (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (sigma : HOPU.assignment (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (TYPED : HOPU.assignment_typed sigma)
  (SOLVES : HOPU.solves sigma [matching_equation xs S p COVERS])
  : exists sigma' : HOPU.assignment (L := L_H), match_formula xs S p COVERS = HOPU.answer_solved sigma' /\ HOPU.most_general [matching_equation xs S p COVERS] sigma'.
Proof.
  eapply HOPUSolver.solve_anchored_complete; [apply matching_equation_ground | | exact TYPED | exact SOLVES].
  now rewrite matching_equation_anchored.
Qed.

Lemma match_formula_anchored_complete (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (INSTANCE : instance_of xs S p)
  : exists sigma : HOPU.assignment (L := L_H), match_formula xs S p COVERS = HOPU.answer_solved sigma /\ HOPU.most_general [matching_equation xs S p COVERS] sigma.
Proof.
  destruct INSTANCE as [sigma TYPED p' CONDITION RESULT ALPHA].
  eapply match_formula_anchored_complete_of_solves with (sigma := FolCanonical.expand_assignment sigma); [exact ANCHORED | | ].
  - now apply FolCanonical.expand_assignment_typed.
  - eapply instance_expanded_solution; [exact RESULT | exact ALPHA].
Qed.

Corollary match_formula_anchored_failure (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L) (reason : HOPU.kernel_failure (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (RUN : match_formula xs S p COVERS = HOPU.answer_failed reason)
  : ~ instance_of xs S p.
Proof.
  intros INSTANCE. obtain (sigma & RUN' & GENERAL) with COVERS ANCHORED INSTANCE by match_formula_anchored_complete. congruence.
Qed.

Lemma find_instance_from_answer_complete (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L) (answer : HOPU.kernel_answer (L := L_H))
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (RUN : match_formula xs S p COVERS = answer)
  (ANCHORED : matching_anchoredb xs S = true)
  (SOLVED : exists sigma : HOPU.assignment (L := L_H), answer = HOPU.answer_solved sigma)
  (INSTANCE : instance_of xs S p)
  : exists theta : HOPU.finite_assignment (L := L_H), find_instance_from_answer xs S (fun theta : HOPU.finite_assignment (L := L_H) => checked_instance_candidate xs S AUTO.(automatic_checker) theta p) p COVERS answer RUN = instance_found theta.
Proof.
  destruct SOLVED as [sigma ->]. simpl.
  obtain [TYPED SOLVES GENERAL] with RUN by match_formula_most_general.
  eexists. eapply checked_canonical_candidate_complete; [exact ANCHORED | exact SOLVES | exact INSTANCE].
Qed.

Lemma find_instance_complete (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (INSTANCE : instance_of xs S p)
  : exists theta : HOPU.finite_assignment (L := L_H), find_instance xs S AUTO.(automatic_checker) p COVERS = instance_found theta.
Proof.
  unfold find_instance. eapply find_instance_from_answer_complete; [exact ANCHORED | | exact INSTANCE].
  obtain (sigma & RUN & GENERAL) with COVERS ANCHORED INSTANCE by match_formula_anchored_complete. now exists sigma.
Qed.

Corollary find_instance_rejects (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (REJECTS : forall theta : HOPU.finite_assignment (L := L_H), (find_instance xs S AUTO.(automatic_checker) p COVERS ≠ instance_found theta)%type)
  : ~ instance_of xs S p.
Proof.
  intros INSTANCE. obtain (theta & FOUND) with AUTO COVERS ANCHORED INSTANCE by find_instance_complete. exact (REJECTS theta FOUND).
Qed.

Corollary find_instance_failure (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  (FAILED : found_assignment (find_instance xs S AUTO.(automatic_checker) p COVERS) = None)
  : ~ instance_of xs S p.
Proof.
  eapply find_instance_rejects; [exact ANCHORED | ]. intros theta FOUND. rewrite FOUND in FAILED. discriminate.
Qed.

Lemma instance_of_iff_found (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (ANCHORED : matching_anchoredb xs S = true)
  : instance_of xs S p <-> (exists theta : HOPU.finite_assignment (L := L_H), find_instance xs S AUTO.(automatic_checker) p COVERS = instance_found theta).
Proof.
  split.
  - intros INSTANCE. eapply find_instance_complete; [exact ANCHORED | exact INSTANCE].
  - intros (theta & FOUND). eapply find_instance_sound. exact FOUND.
Qed.

Definition _instance_of_dec_covers (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L) (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p)) (ANCHORED : matching_anchoredb xs S = true) : {instance_of xs S p} + {~ instance_of xs S p}.
Proof.
  destruct (find_instance xs S AUTO.(automatic_checker) p COVERS) as [theta | reason | theta | theta] eqn: RUN.
  - left. eapply find_instance_sound. exact RUN.
  - right. eapply find_instance_rejects; [exact ANCHORED | ]. intros theta. rewrite RUN. discriminate.
  - right. eapply find_instance_rejects; [exact ANCHORED | ]. intros theta'. rewrite RUN. discriminate.
  - right. eapply find_instance_rejects; [exact ANCHORED | ]. intros theta'. rewrite RUN. discriminate.
Defined.

Corollary instance_encoded_type (xs : list (ivar' L)) (S : schema xs) (p : InternalSyntax.frm L)
  (INSTANCE : instance_of xs S p)
  : TypeInfer (schema_context xs) (HOPU.embed (FolViewer.encode_frm p)) = Some frm_type.
Proof.
  apply @TypeInfer_eq_Some_intro with (L := schema_language). apply HOPU.embed_typing. apply FolViewer.encode_frm_typing. now apply instance_covers with (p := S).
Qed.

Definition instance_of_dec (xs : list (ivar' L)) (S : schema xs) (AUTO : automatic_condition xs S) (p : InternalSyntax.frm L) (ANCHORED : matching_anchoredb xs S = true) : {instance_of xs S p} + {~ instance_of xs S p}.
Proof.
  destruct (TypeInfer (schema_context xs) (HOPU.embed (FolViewer.encode_frm p))) as [A | ] eqn: TYPE.
  - destruct (typ_hasEqDec A frm_type) as [EQ | NE].
    + subst A. assert (TYPING : Typing (schema_context xs) (HOPU.embed (FolViewer.encode_frm p)) frm_type).
      { apply TypeInfer_eq_Some_elim. symmetry. exact TYPE. }
      exact (_instance_of_dec_covers xs S AUTO p (encoded_formula_covers xs p TYPING) ANCHORED).
    + right. intros INSTANCE. obtain TYPE' with INSTANCE by instance_encoded_type. rewrite TYPE in TYPE'. congruence.
  - right. intros INSTANCE. obtain TYPE' with INSTANCE by instance_encoded_type. rewrite TYPE in TYPE'. discriminate.
Defined.

End SCHEMATA.

#[global] Arguments var {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} x.
#[global] Arguments symbol {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} c.
#[global] Arguments eq {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} M M'.

#[global] Arguments mk_schema {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} xs & schema_body schema_typing schema_condition.

#[global] Arguments condition_checker_intro {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} (xs) (S) (conditionb) (conditionb_spec).
#[global] Arguments conditionb {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {xs} {S} (_) (theta).
#[global] Arguments conditionb_spec {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {xs} {S} (_) (theta) (TYPED).

#[global] Arguments automatic_condition_intro {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} (xs) (S) (automatic_checker) (condition_canonical) (condition_support_alpha).
#[global] Arguments automatic_checker {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {xs} {S} (_).
#[global] Arguments condition_canonical {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {xs} {S} (_) (sigma) (TYPED) (_).
#[global] Arguments condition_support_alpha {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {xs} {S} (_) (sigma) (sigma') (_) (_) (_) (_).

#[global] Existing Instance automatic_checker.

Ltac _schema_compute :=
  vm_compute; reflexivity.

Ltac _schema_formula_typing :=
  apply TypeInfer_eq_Some_elim; _schema_compute.

Ltac _schema_apply_checked_candidate checker candidate :=
  apply instance_of_by_computation with (CHECKER := checker) (theta := candidate);
  _schema_compute.

Ltac _schema_apply_candidate candidate :=
  apply instance_of_by_computation_with_condition with (theta := candidate);
  [try exact I | _schema_compute].

Ltac schema_instance S :=
  lazymatch goal with
  | |- @instance_of ?L ?FS ?RS ?CS ?xs S ?p =>
    let CTX := constr:(@schema_context L FS RS CS xs) in
    let A := constr:(@FolViewer.frm_type L FS RS CS) in
    let TYPE := fresh "TYPE" in
    assert (TYPE : Typing CTX (HOPU.embed (FolViewer.encode_frm p)) A) by _schema_formula_typing;
    let COVERS := constr:(encoded_formula_covers xs p TYPE) in
    tryif (let checker := constr:(_ : condition_checker xs S) in tryif has_evar checker then fail 0 else idtac) then
      let checker := constr:(_ : condition_checker xs S) in
      let RESULT := eval vm_compute in (find_instance xs S checker p COVERS) in
      lazymatch RESULT with
      | instance_found ?found_theta => _schema_apply_checked_candidate checker found_theta
      | instance_matching_failed ?reason => fail 1 "schema_instance: matching failed:" reason
      | instance_condition_failed _ => fail 1 "schema_instance: condition checker rejected the candidate"
      | instance_readback_failed _ => fail 1 "schema_instance: candidate result does not match the formula"
      end
    else
      let RESULT := eval vm_compute in (find_candidate xs S p COVERS) in
      lazymatch RESULT with
      | instance_found ?found_theta => _schema_apply_candidate found_theta
      | instance_matching_failed ?reason => fail 1 "schema_instance: matching failed:" reason
      end
  end.

End AxiomSchema.

(** Capture-avoiding formula substitution is computed by the copy kernel.
    The fresh eigenvariable is local to the query; the result is read back to FOL. *)
Module FolCopy.

Import DoNotations.
Import ChurchStyleStlc1.
Import HOPU.
Import Copy.
Import CopySolver.

#[local] Open Scope monad_scope.

Section FOL.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.

#[local] Abbreviation schema_context := (AxiomSchema.schema_context (L := L)).
#[local] Abbreviation L_H := (ExternalSyntax.fol_hoas (V := vocabulary_of L)).

Lemma _lift_one_subst (x : ivar' L) (t : InternalSyntax.trm L) (x' : name)
  : FolViewer.lift_subst (InternalSyntax.one_subst x t) x' = one_subst (mk_name x) (FolViewer.encode_trm t) x'.
Proof.
  destruct x' as [x']. unfold FolViewer.lift_subst, InternalSyntax.one_subst, InternalSyntax.cons_subst, InternalSyntax.nil_subst, one_subst, cons_subst, nil_subst. simpl.
  des_ifs; congruence.
Qed.

Lemma _encode_subst1 (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  : alpha_equiv (FolViewer.encode_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p)) (subst1 (mk_name x) (FolViewer.encode_trm t) (FolViewer.encode_frm p)).
Proof.
  rewrite FolViewer.encode_subst_frm.
  assert (EQ : subst_trm (FolViewer.lift_subst (InternalSyntax.one_subst x t)) (FolViewer.encode_frm p) = subst_trm (one_subst (mk_name x) (FolViewer.encode_trm t)) (FolViewer.encode_frm p)).
  { apply equiv_subst_implies_subst_same. intros x' FREE. apply _lift_one_subst. }
  rewrite EQ. symmetry. apply subst1_nice.
Qed.

Lemma _embed_encode_subst1 (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  : alpha_equiv (embed (FolViewer.encode_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p))) (subst1 (mk_name x) (embed (FolViewer.encode_trm t)) (embed (FolViewer.encode_frm p))).
Proof.
  rewrite FolViewer.encode_subst_frm, embed_subst.
  assert (EQ : subst_trm (fun x' => embed (FolViewer.lift_subst (InternalSyntax.one_subst x t) x')) (embed (FolViewer.encode_frm p)) = subst_trm (one_subst (mk_name x) (embed (FolViewer.encode_trm t))) (embed (FolViewer.encode_frm p))).
  { apply equiv_subst_implies_subst_same. intros x' FREE. rewrite _lift_one_subst.
    unfold one_subst, cons_subst, nil_subst. destruct (B.decide (x' = mk_name x)); reflexivity.
  }
  rewrite EQ. symmetry. apply subst1_nice.
Qed.

Lemma copy_encode_subst_frm (Gamma : ctx L_H) (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  (FRESH : ~ In (mk_name x) (map fst Gamma))
  (COVERS : FolViewer.covers Gamma (InternalSyntax.fvs_trm t))
  (COVERS' : FolViewer.covers ((mk_name x, FolViewer.trm_type) :: Gamma) (InternalSyntax.fvs_frm p))
  : copy ((mk_name x, FolViewer.trm_type) :: Gamma) ((mk_name x, FolViewer.encode_trm t) :: identity_assumptions (map fst Gamma)) (FolViewer.encode_frm p) (FolViewer.encode_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p)).
Proof.
  rewrite copy_subst1; [apply _encode_subst1 | exact FRESH | | ].
  - intros x' FREE. rewrite <- is_free_in_iff in FREE.
    eapply typing_free_names.
    + apply FolViewer.encode_trm_typing. exact COVERS.
    + exact FREE.
  - intros x' FREE. rewrite <- is_free_in_iff in FREE.
    eapply typing_free_names.
    + apply FolViewer.encode_frm_typing. exact COVERS'.
    + exact FREE.
Qed.

(** The solver computes internal FOL substitution through its lambda encoding. *)
Theorem subst_frm_by_computation (Gamma : ctx L_H) (Psi : meta_context_data (L := L_H)) (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L) (TYPING : Typing ((mk_name x, FolViewer.trm_type) :: Gamma) (FolViewer.encode_frm p) FolViewer.frm_type) (TYPING' : Typing Gamma (FolViewer.encode_trm t) FolViewer.trm_type) (n : nat)
  (CONTEXT : check_meta_context (L := L_H) Gamma = Some Psi)
  (FRESH : ~ In (mk_name x) (map fst Gamma))
  : exists s : HOPUSessionCore.session (L := L_H), copy_run (L := L_H) ((mk_name x, FolViewer.trm_type) :: Gamma) ((mk_name x, embed (FolViewer.encode_trm t)) :: identity_assumptions (map fst Gamma)) (embed (FolViewer.encode_frm p)) FolViewer.frm_type (embed_typing _ _ _ TYPING) (occurrence (n, (Psi, FolViewer.frm_type)) Gamma) = Some s /\ @equality (extended_language (L := L_H)) Gamma (HOPUSessionCore.assignment s (n, (Psi, FolViewer.frm_type))) (embed (FolViewer.encode_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p))) FolViewer.frm_type.
Proof.
  pose proof (embed_metas (FolViewer.encode_frm p)) as GROUND.
  pose proof (embed_metas (FolViewer.encode_trm t)) as GROUND'.
  pose proof (@subst_by_computation L_H Gamma Psi (mk_name x) FolViewer.trm_type FolViewer.frm_type (embed (FolViewer.encode_frm p)) (embed (FolViewer.encode_trm t)) (embed_typing _ _ _ TYPING) (embed_typing _ _ _ TYPING') n CONTEXT FRESH GROUND GROUND') as (s & RUN & EQUAL).
  exists s. split; [exact RUN | ].
  eapply equality_transitive; [exact EQUAL | ].
  obtain (_ & [TYPING'']) with EQUAL by equality_typing.
  apply alpha_equiv_equality; [exact TYPING'' | ].
  symmetry. apply _embed_encode_subst1.
Qed.

#[local] Abbreviation L_E := (extended_language (L := L_H)).

Definition variables (t : InternalSyntax.trm L) (p : InternalSyntax.frm L) : list (ivar' L) :=
  nodup Nat.eq_dec (InternalSyntax.fvs_frm p ++ InternalSyntax.fvs_trm t).

Lemma variables_covers_frm (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  : FolViewer.covers (FolViewer.variable_context (variables t p)) (InternalSyntax.fvs_frm p).
Proof.
  intros x IN. apply FolViewer.variable_context_covers. unfold variables. rewrite nodup_In. apply in_or_app. now left.
Qed.

Lemma variables_covers_trm (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  : FolViewer.covers (FolViewer.variable_context (variables t p)) (InternalSyntax.fvs_trm t).
Proof.
  intros x IN. apply FolViewer.variable_context_covers. unfold variables. rewrite nodup_In. apply in_or_app. now right.
Qed.

Definition abstraction (x : ivar' L) (p : InternalSyntax.frm L) : trm L_E :=
  @Lam_trm L_E (mk_name x) FolViewer.trm_type (embed (FolViewer.encode_frm p)).

Lemma _abstraction_typing (xs : list (ivar' L)) (x : ivar' L) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  : @Typing L_E (AxiomSchema.schema_context xs) (abstraction x p) (FolViewer.trm_type -> FolViewer.frm_type)%typ.
Proof.
  apply @Lam_typ with (L := L_E). apply embed_typing. apply FolViewer.encode_frm_typing.
  intros x' IN. destruct (Nat.eq_dec x' x) as [EQ | NE].
  - subst x'. apply @Lookup_Z with (L := L_H); reflexivity.
  - apply @Lookup_S with (L := L_H).
    + rewrite Name.ne_iff. congruence.
    + now apply COVERS.
Qed.

Definition eigen (xs : list (ivar' L)) : name :=
  Name.fresh_nm_variant1 (map fst (schema_context xs)).

Corollary eigen_fresh (xs : list (ivar' L))
  : ~ In (eigen xs) (map fst (schema_context xs)).
Proof.
  apply Name.fresh_nm_variant1_notin.
Qed.

Definition opened (xs : list (ivar' L)) (x : ivar' L) (p : InternalSyntax.frm L) : trm L_E :=
  App_trm (abstraction x p) (Var_trm (eigen xs)).

Lemma _opened_typing_inhabited (xs : list (ivar' L)) (x : ivar' L) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  : inhabited (@Typing L_E ((eigen xs, FolViewer.trm_type) :: AxiomSchema.schema_context xs) (opened xs x p) FolViewer.frm_type).
Proof.
  econs. econs 2.
  - eapply Typing_weakening.
    + exact (_abstraction_typing xs x p COVERS).
    + apply @le_ctx_fresh_cons with (L := L_E). apply eigen_fresh.
  - apply @Var_typ with (L := L_E). apply @Lookup_Z with (L := L_E); reflexivity.
Qed.

Definition readback (xs : list (ivar' L)) (M : trm L_E) : option (InternalSyntax.frm L) := do
  '(@existT _ _ A T) <- @infer_typing L_E (AxiomSchema.schema_context xs) M;
  AxiomSchema.materialise (semantic_normalise (AxiomSchema.schema_context xs) M A (T tt)).

Lemma readback_correct (xs : list (ivar' L)) (M : trm L_E) (p : InternalSyntax.frm L)
  (EQUAL : @equality L_E (AxiomSchema.schema_context xs) M (embed (FolViewer.encode_frm p)) FolViewer.frm_type)
  : readback xs M = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p).
Proof.
  obtain ([TYPING] & [TYPING']) with EQUAL by equality_typing.
  obtain TYPE with TYPING by TypeInfer_eq_Some_intro.
  obtain COVERS with TYPING' by AxiomSchema.encoded_formula_covers.
  unfold TypeInfer in TYPE. unfold readback.
  destruct (@infer_typing L_E (AxiomSchema.schema_context xs) M) as [[A T] | ]; [ | discriminate].
  simpl in TYPE. injection TYPE as EQ. subst A.
  assert (ALPHA : alpha_equiv (semantic_normalise (AxiomSchema.schema_context xs) M FolViewer.frm_type (T tt)) (embed (FolViewer.encode_frm p))).
  { apply @typNf_equality_iff_alpha with (L := L_E) (Gamma := AxiomSchema.schema_context xs) (A := FolViewer.frm_type).
    - apply semantic_normalise_normal.
    - apply embed_typNf. now apply FolViewer.encode_frm_normal.
    - eapply equality_transitive; [ | exact EQUAL]. apply equality_symmetric. apply semantic_normalise_sound.
  }
  change (AxiomSchema.materialise (semantic_normalise (AxiomSchema.schema_context xs) M FolViewer.frm_type (T tt)) = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst p)).
  rewrite AxiomSchema.materialise_alpha with (M' := embed (FolViewer.encode_frm p)) by exact ALPHA.
  unfold AxiomSchema.materialise. rewrite unembed_embed. apply FolViewer.decode_canonical_encode_frm.
Qed.

Lemma _opened_substitution (xs : list (ivar' L)) (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (COVERS' : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_trm t))
  : @equality L_E (AxiomSchema.schema_context xs) (subst1 (eigen xs) (embed (FolViewer.encode_trm t)) (opened xs x p)) (embed (FolViewer.encode_frm (InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p))) FolViewer.frm_type.
Proof.
  assert (TYPING_R : @Typing L_E (AxiomSchema.schema_context xs) (abstraction x p) (FolViewer.trm_type -> FolViewer.frm_type)%typ) by now apply _abstraction_typing.
  assert (TYPING_N : @Typing L_E (AxiomSchema.schema_context xs) (embed (FolViewer.encode_trm t)) FolViewer.trm_type).
  { apply embed_typing. now apply FolViewer.encode_trm_typing. }
  assert (NOT_FREE : is_free_in (eigen xs) (abstraction x p) = false).
  { destruct (is_free_in (eigen xs) (abstraction x p)) eqn: FREE; [ | reflexivity].
    exfalso. apply eigen_fresh with (xs := xs). now apply typing_free_names with (M := abstraction x p) (A := (FolViewer.trm_type -> FolViewer.frm_type)%typ).
  }
  assert (ALPHA : alpha_equiv (subst1 (eigen xs) (embed (FolViewer.encode_trm t)) (opened xs x p)) (App_trm (abstraction x p) (embed (FolViewer.encode_trm t)))).
  { transitivity (subst_trm (one_subst (eigen xs) (embed (FolViewer.encode_trm t))) (opened xs x p)); [apply subst1_nice | ].
    unfold opened. change (alpha_equiv (App_trm (subst_trm (one_subst (eigen xs) (embed (FolViewer.encode_trm t))) (abstraction x p)) (one_subst (eigen xs) (embed (FolViewer.encode_trm t)) (eigen xs))) (App_trm (abstraction x p) (embed (FolViewer.encode_trm t)))).
    unfold one_subst at 2, cons_subst. destruct (B.decide (eigen xs = eigen xs)) as [EQ | NE]; [ | contradiction].
    apply alpha_equiv_App; [now apply alpha_equiv_one_subst_not_free | reflexivity].
  }
  eapply equality_transitive with (M' := App_trm (abstraction x p) (embed (FolViewer.encode_trm t))).
  - apply equality_symmetric. apply alpha_equiv_equality.
    + apply @App_typ with (L := L_E) (ty1 := FolViewer.trm_type); assumption.
    + now symmetry.
  - assert (BODY : @Typing L_E ((mk_name x, FolViewer.trm_type) :: AxiomSchema.schema_context xs) (embed (FolViewer.encode_frm p)) FolViewer.frm_type).
    { inv TYPING_R. assumption. }
    obtain BETA with BODY TYPING_N by CopySolver._substitution_beta.
    obtain (_ & [TYPING']) with BETA by equality_typing.
    eapply equality_transitive; [exact BETA | ].
    apply alpha_equiv_equality; [exact TYPING' | ]. symmetry. apply _embed_encode_subst1.
Qed.

Definition substitute_in (xs : list (ivar' L)) (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L) (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p)) : option (InternalSyntax.frm L) := do
  'Psi <- check_meta_context (L := L_H) (AxiomSchema.schema_context xs);
  let Gamma := AxiomSchema.schema_context xs;
  let z := eigen xs;
  let M := opened xs x p;
  let T := @Typing_retraction L_E ((z, FolViewer.trm_type) :: Gamma) M FolViewer.frm_type (_opened_typing_inhabited xs x p COVERS);
  's <- copy_run (L := L_H) ((z, FolViewer.trm_type) :: Gamma) ((z, embed (FolViewer.encode_trm t)) :: identity_assumptions (L := L_E) (map fst Gamma)) M FolViewer.frm_type T (occurrence (L := L_H) (0, (Psi, FolViewer.frm_type)) Gamma);
  readback xs (HOPUSessionCore.assignment s (0, (Psi, FolViewer.frm_type))).

Lemma substitute_in_result (xs : list (ivar' L)) (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  (COVERS : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_frm p))
  (COVERS' : FolViewer.covers (FolViewer.variable_context xs) (InternalSyntax.fvs_trm t))
  (DISTINCT : NoDup xs)
  : substitute_in xs x t p COVERS = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst (InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p)).
Proof.
  assert (DISTINCT' : NoDup (map fst (schema_context xs))).
  { unfold AxiomSchema.schema_context, FolViewer.variable_context. rewrite map_map.
    apply NoDup_map_inj; [exact DISTINCT | ]. intros x' x'' IN IN' EQ. simpl in EQ. congruence.
  }
  obtain (Psi & CONTEXT) with DISTINCT' by (@check_meta_context_complete L_H).
  unfold substitute_in. rewrite CONTEXT. unfold bind, B.option_isMonad, B.maybe.
  set (Gamma := schema_context xs).
  set (z := eigen xs).
  set (M := opened xs x p).
  set (T := @Typing_retraction L_E ((z, FolViewer.trm_type) :: Gamma) M FolViewer.frm_type (_opened_typing_inhabited xs x p COVERS)).
  assert (FRESH : ~ In z (map fst Gamma)) by apply eigen_fresh.
  assert (TYPING_N : @Typing L_E Gamma (embed (FolViewer.encode_trm t)) FolViewer.trm_type).
  { apply embed_typing. now apply FolViewer.encode_trm_typing. }
  assert (GROUND : metas M = []).
  { unfold M, opened, abstraction. simpl. rewrite embed_metas. reflexivity. }
  pose proof (embed_metas (FolViewer.encode_trm t)) as GROUND'.
  pose proof (@subst_by_computation L_H Gamma Psi z FolViewer.trm_type FolViewer.frm_type M (embed (FolViewer.encode_trm t)) T TYPING_N 0 CONTEXT FRESH GROUND GROUND') as (s & RUN & EQUAL).
  unfold AxiomSchema.schema_language, ExternalSchema.schema_language in *.
  rewrite RUN. apply readback_correct.
  eapply equality_transitive; [exact EQUAL | ]. now apply _opened_substitution.
Qed.

Definition substitute (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L) : option (InternalSyntax.frm L) :=
  substitute_in (variables t p) x t p (variables_covers_frm t p).

Corollary substitute_result (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  : substitute x t p = Some (InternalSyntax.subst_frm InternalSyntax.nil_subst (InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p)).
Proof.
  apply substitute_in_result; [apply variables_covers_trm | apply NoDup_nodup].
Qed.

Lemma substitute_sound (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L)
  (RUN : substitute x t p = Some p')
  : InternalSyntax.alpha_equiv p' (InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p).
Proof.
  rewrite substitute_result in RUN. injection RUN as <-.
  apply InternalSyntax.subst_nil_frm. intros z FREE. reflexivity.
Qed.

Corollary substitute_total (x : ivar' L) (t : InternalSyntax.trm L) (p : InternalSyntax.frm L)
  : exists p' : InternalSyntax.frm L, substitute x t p = Some p'.
Proof.
  eexists. apply substitute_result.
Qed.

Lemma proves_all_elim (Gamma : ensemble (InternalSyntax.frm L)) (x : ivar' L) (p : InternalSyntax.frm L) (t : InternalSyntax.trm L) (p' : InternalSyntax.frm L)
  (PROVE : proves Gamma (InternalSyntax.All_frm x p))
  (RUN : substitute x t p = Some p')
  : proves Gamma p'.
Proof.
  eapply proves_alpha_proves with (p := InternalSyntax.subst_frm (InternalSyntax.one_subst x t) p).
  - now apply for_All_E.
  - symmetry. now apply substitute_sound.
Qed.

End FOL.

End FolCopy.

(** Schema families generate theories of universally closed instances and their
    alpha-equivalent sentences. The closure lemmas apply to any language. *)
Module SchemaTheory.

Import InternalSyntax.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.

Definition parameter_vars : list InternalSyntax.ivar -> list InternalSyntax.ivar :=
  nodup Nat.eq_dec.

Corollary parameter_vars_nodup (ws : list InternalSyntax.ivar)
  : NoDup (parameter_vars ws).
Proof.
  apply NoDup_nodup.
Qed.

Corollary in_parameter_vars (ws : list InternalSyntax.ivar) (x : InternalSyntax.ivar)
  : In x (parameter_vars ws) <-> In x ws.
Proof.
  now setoid_rewrite nodup_In.
Qed.

Section CLOSURE.

Context {L : InternalSyntax.language}.

Lemma close_ivars_intro (Gamma : ensemble (frm L)) (ws : list ivar) (p : frm L)
  (FRESH : forall z : ivar, In z ws -> is_not_free_in_frms z Gamma)
  (PROVE : Gamma ⊢ p)
  : Gamma ⊢ close_ivars p ws.
Proof.
  induction ws as [ | z ws IH]; simpl; [exact PROVE | ].
  eapply for_All_I.
  - eapply FRESH. now left.
  - eapply IH. intros z' IN. eapply FRESH. now right.
Qed.

Lemma close_ivars_intro_closed (Gamma : ensemble (frm L)) (ws : list ivar) (p : frm L)
  (CLOSED : forall p' : frm L, p' \in Gamma -> forall z : ivar, is_free_in_frm z p' = false)
  (PROVE : Gamma ⊢ p)
  : Gamma ⊢ close_ivars p ws.
Proof.
  eapply close_ivars_intro.
  - intros z _ p' IN. eapply CLOSED. exact IN.
  - exact PROVE.
Qed.

Lemma ofTheory_closed (T : FolTheory.Theory L) (p : frm L) (z : ivar)
  (IN : p \in FolTheory.ofTheory T)
  : is_free_in_frm z p = false.
Proof.
  unfold FolTheory.ofTheory in IN. rewrite E.in_image_iff in IN.
  destruct IN as (sigma & EQ & _). subst p.
  destruct sigma as [p CLOSED]. simpl. rewrite L.null_spec in CLOSED.
  destruct (is_free_in_frm z p) eqn: FREE; [ | reflexivity].
  rewrite <- fv_is_free_in_frm in FREE. rewrite CLOSED in FREE. contradiction.
Qed.

Lemma close_ivars_intro_theory (T : FolTheory.Theory L) (ws : list ivar) (p : frm L)
  (PROVE : FolTheory.ofTheory T ⊢ p)
  : FolTheory.ofTheory T ⊢ close_ivars p ws.
Proof.
  eapply close_ivars_intro_closed.
  - intros p' IN z. eapply ofTheory_closed. exact IN.
  - exact PROVE.
Qed.

Lemma close_ivars_elim (Gamma : ensemble (frm L)) (ws : list ivar) (p : frm L)
  (PROVE : Gamma ⊢ close_ivars p ws)
  : Gamma ⊢ p.
Proof.
  revert PROVE. induction ws as [ | z ws IH]; simpl; intros PROVE; [exact PROVE | ].
  eapply IH. eapply proves_alpha_proves with (p := subst_frm (one_subst z (Var_trm z)) (close_ivars p ws)).
  - eapply for_All_E. exact PROVE.
  - rewrite trivial_subst. eapply subst_nil_frm. intros z' FREE. reflexivity.
Qed.

Lemma close_ivars_alpha (ws : list ivar) (p : frm L) (p' : frm L)
  (ALPHA : p ≡ p')
  : close_ivars p ws ≡ close_ivars p' ws.
Proof.
  induction ws as [ | z ws IH]; simpl; [exact ALPHA | ].
  eapply alpha_equiv_All_frm_intro. exact IH.
Qed.

Lemma close_ivars_free (ws : list ivar) (p : frm L) (z : ivar)
  : is_free_in_frm z (close_ivars p ws) = true <-> (~ In z ws /\ is_free_in_frm z p = true).
Proof.
  induction ws as [ | x ws IH]; simpl.
  - tauto.
  - rewrite andb_true_iff, negb_true_iff, Nat.eqb_neq, IH. intuition congruence.
Qed.

Lemma close_ivars_closed (ws : list ivar) (p : frm L)
  (SCOPE : forall z : ivar, is_free_in_frm z p = true -> In z ws)
  : L.null (fvs_frm (close_ivars p ws)) = true.
Proof.
  rewrite L.null_spec. destruct (fvs_frm (close_ivars p ws)) as [ | z zs] eqn: FVS; [reflexivity | ].
  exfalso. assert (FREE : is_free_in_frm z (close_ivars p ws) = true).
  { rewrite <- fv_is_free_in_frm. rewrite FVS. now left. }
  rewrite close_ivars_free in FREE. destruct FREE as (NOT_IN & FREE).
  apply NOT_IN. now apply SCOPE.
Qed.

Lemma is_sentence_alpha (p : frm L) (p' : frm L)
  (CLOSED : L.null (fvs_frm p) = true)
  (ALPHA : p ≡ p')
  : L.null (fvs_frm p') = true.
Proof.
  rewrite L.null_spec in CLOSED |- *.
  destruct (fvs_frm p') as [ | z zs] eqn: FVS; [reflexivity | ].
  exfalso. assert (FREE : is_free_in_frm z p' = true).
  { rewrite <- fv_is_free_in_frm. rewrite FVS. now left. }
  assert (NOT_FREE : is_free_in_frm z p = false).
  { rewrite <- not_true_iff_false. intros FREE'.
    rewrite <- fv_is_free_in_frm in FREE'. rewrite CLOSED in FREE'. contradiction.
  }
  rewrite alpha_equiv_compat_fresh with (p' := p') in NOT_FREE by exact ALPHA.
  congruence.
Qed.

End CLOSURE.

Section THEORY.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.

Lemma instance_free (ws : list (ivar' L)) (S : AxiomSchema.schema ws) (p : frm L)
  (INSTANCE : AxiomSchema.instance_of ws S p)
  : forall z : ivar, is_free_in_frm z p = true -> In z ws.
Proof.
  pose proof (AxiomSchema.instance_covers ws S p INSTANCE) as COVERS.
  intros z FREE. rewrite <- fv_is_free_in_frm in FREE.
  obtain LOOKUP with FREE by COVERS.
  obtain IN with LOOKUP by HOPU.lookup_name_in.
  unfold FolViewer.variable_context in IN. rewrite map_map, in_map_iff in IN.
  destruct IN as (z' & EQ & IN). simpl in EQ. injection EQ as EQ. now subst z'.
Qed.

Variant theory (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (s : sentence L) : Prop :=
  | theory_intro (ws : list (ivar' L)) (S : AxiomSchema.schema ws) (q : frm L)
    (MEMBER : S \in Ss ws)
    (INSTANCE : AxiomSchema.instance_of ws S q)
    (ALPHA : close_ivars q ws ≡ proj1_sig s).

#[local] Arguments theory_intro {Ss} {s} (ws) (S) (q) (MEMBER) (INSTANCE) (ALPHA).

Corollary closed (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (p : frm L) (z : ivar)
  (IN : p \in FolTheory.ofTheory (theory Ss))
  : is_free_in_frm z p = false.
Proof.
  eapply ofTheory_closed. exact IN.
Qed.

Lemma theory_alpha (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (s : sentence L) (s' : sentence L)
  (IN : s \in theory Ss)
  (ALPHA : proj1_sig s ≡ proj1_sig s')
  : s' \in theory Ss.
Proof.
  destruct IN as [ws S q MEMBER INSTANCE ALPHA'].
  eapply theory_intro with (ws := ws) (S := S) (q := q); [exact MEMBER | exact INSTANCE | ].
  etransitivity; [exact ALPHA' | exact ALPHA].
Qed.

Lemma ofTheory_alpha (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (p : frm L) (p' : frm L)
  (IN : p \in FolTheory.ofTheory (theory Ss))
  (ALPHA : p ≡ p')
  : p' \in FolTheory.ofTheory (theory Ss).
Proof.
  unfold FolTheory.ofTheory in IN |- *. rewrite E.in_image_iff in IN |- *.
  destruct IN as (s & EQ & MEMBER). subst p.
  pose proof (proj2_sig s) as CLOSED.
  assert (CLOSED' : L.null (fvs_frm p') = true).
  { eapply is_sentence_alpha; [exact CLOSED | exact ALPHA]. }
  exists (@exist _ _ p' CLOSED'). split; [reflexivity | ].
  eapply theory_alpha; [exact MEMBER | exact ALPHA].
Qed.

Lemma instance_in_theory (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (ws : list (ivar' L)) (S : AxiomSchema.schema ws) (p : frm L)
  (MEMBER : S \in Ss ws)
  (INSTANCE : AxiomSchema.instance_of ws S p)
  : close_ivars p ws \in FolTheory.ofTheory (theory Ss).
Proof.
  assert (CLOSED : L.null (fvs_frm (close_ivars p ws)) = true).
  { apply close_ivars_closed. eapply instance_free. exact INSTANCE. }
  unfold FolTheory.ofTheory. rewrite E.in_image_iff.
  exists (@exist _ _ (close_ivars p ws) CLOSED). split; [reflexivity | ].
  eapply theory_intro with (ws := ws) (S := S) (q := p); [exact MEMBER | exact INSTANCE | reflexivity].
Qed.

Lemma proves_instance (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (ws : list (ivar' L)) (S : AxiomSchema.schema ws) (p : frm L)
  (MEMBER : S \in Ss ws)
  (INSTANCE : AxiomSchema.instance_of ws S p)
  : FolTheory.ofTheory (theory Ss) ⊢ p.
Proof.
  eapply close_ivars_elim with (ws := ws). apply for_ByHyp.
  eapply instance_in_theory; [exact MEMBER | exact INSTANCE].
Qed.

Lemma match_formula_proves (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (ws : list (ivar' L)) (S : AxiomSchema.schema ws) (p : frm L) (sigma : HOPU.assignment (L := ExternalSyntax.fol_hoas (V := vocabulary_of L)))
  (COVERS : FolViewer.covers (FolViewer.variable_context ws) (fvs_frm p))
  (MEMBER : S \in Ss ws)
  (CONDITION : S.(AxiomSchema.schema_condition) sigma)
  (RUN : AxiomSchema.match_formula ws S p COVERS = HOPU.answer_solved sigma)
  : FolTheory.ofTheory (theory Ss) ⊢ close_ivars p ws.
Proof.
  apply for_ByHyp. eapply instance_in_theory with (S := S); [exact MEMBER | ].
  eapply AxiomSchema.match_formula_sound; [exact CONDITION | exact RUN].
Qed.

Lemma models_intro (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (M : FolModel.StructureOf L)
  (TRUE : forall ws : list (ivar' L), forall S : AxiomSchema.schema ws, S \in Ss ws -> forall psi : frm L, AxiomSchema.instance_of ws S psi -> forall env : ivar -> M.(FolModel.structure).(domain_of_discourse), satisfies_frm M.(FolModel.structure) env psi)
  : FolModel.models M (theory Ss).
Proof.
  intros env phi IN. unfold FolTheory.ofTheory in IN. rewrite E.in_image_iff in IN.
  destruct IN as (s & EQ & MEMBER). subst phi.
  destruct MEMBER as [ws S psi MEMBER INSTANCE ALPHA]. unfold satisfies_frm.
  rewrite <- alpha_equiv_compat_interpret_frm with (phi := close_ivars psi ws) by exact ALPHA.
  eapply interpret_close_ivars_intro. intros env'.
  eapply TRUE with (ws := ws) (S := S); [exact MEMBER | exact INSTANCE].
Qed.

Lemma mono (Ss : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws)) (Ss' : forall ws : list (ivar' L), ensemble (AxiomSchema.schema ws))
  (SUBSET : forall ws : list (ivar' L), E.isSubsetOf (Ss ws) (Ss' ws))
  : E.isSubsetOf (theory Ss) (theory Ss').
Proof.
  intros s IN. destruct IN as [ws S q MEMBER INSTANCE ALPHA].
  eapply theory_intro with (ws := ws) (S := S) (q := q).
  - eapply SUBSET. exact MEMBER.
  - exact INSTANCE.
  - exact ALPHA.
Qed.

End THEORY.

#[global] Arguments theory_intro {L} {function_symbols_hasEqDec} {relation_symbols_hasEqDec} {constant_symbols_hasEqDec} {Ss} {s} (ws) (S) (q) (MEMBER) (INSTANCE) (ALPHA).

Ltac _schema_open_parameters p ws :=
  let ws' := eval compute in ws in
  lazymatch ws' with
  | [] => p
  | ?w :: ?ws'' =>
    let p' := eval hnf in p in
    lazymatch p' with
    | InternalSyntax.All_frm ?z ?q =>
      let SAME := eval vm_compute in (Nat.eqb z w) in
      lazymatch SAME with
      | true => _schema_open_parameters q ws''
      | false =>
        let result := eval vm_compute in (FolCopy.substitute z (InternalSyntax.Var_trm w) q) in
        lazymatch result with
        | Some ?q' => _schema_open_parameters q' ws''
        | None => fail "schema_axiom: CopySolver could not rename the parameter"
        end
      end
    | _ => fail "schema_axiom: the formula has fewer outer quantifiers than the parameter list"
    end
  end.

Ltac _schema_family_member :=
  try solve [econs].

Ltac _schema_theory_member given_schema :=
  eapply SchemaTheory.instance_in_theory with (S := given_schema);
  [_schema_family_member | AxiomSchema.schema_instance given_schema].

Ltac _schema_alpha :=
  apply AxiomSchema.formula_alphab_spec; AxiomSchema._schema_compute.

Ltac schema_axiom_with_parameters given_schema parameters :=
  let parameters := constr:(parameters : list InternalSyntax.ivar) in
  lazymatch goal with
  | |- ?target \in (FolTheory.ofTheory ?T) =>
    let T' := eval hnf in T in
    lazymatch T' with
    | SchemaTheory.theory ?Ss =>
      change (target \in (FolTheory.ofTheory (SchemaTheory.theory Ss)));
      let q := _schema_open_parameters target parameters in
      eapply SchemaTheory.ofTheory_alpha with (p := InternalSyntax.close_ivars q parameters);
      [_schema_theory_member given_schema | _schema_alpha]
    end
  end.

Tactic Notation "schema_axiom" constr(S) "(" "ws" ":=" uconstr(ws) ")" :=
  schema_axiom_with_parameters S ws.

Ltac _schema_prove_axiom given_schema parameters :=
  apply for_ByHyp; schema_axiom_with_parameters given_schema parameters.

Ltac _schema_prove_instance given_schema parameters :=
  eapply SchemaTheory.proves_instance with (ws := parameters) (S := given_schema);
  [_schema_family_member | AxiomSchema.schema_instance given_schema].

Ltac schema_proves_with_parameters given_schema parameters :=
  let parameters := constr:(parameters : list InternalSyntax.ivar) in
  first
    [ _schema_prove_axiom given_schema parameters
    | _schema_prove_instance given_schema parameters
    ].

Tactic Notation "schema_proves" constr(S) "(" "ws" ":=" uconstr(ws) ")" :=
  schema_proves_with_parameters S ws.

End SchemaTheory.

Module FolSolver.

Import DoNotations.

#[local] Open Scope monad_scope.

Section MATCHING.

Context {L : InternalSyntax.language}.
Context {function_symbols_hasEqDec : hasEqDec L.(InternalSyntax.function_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(InternalSyntax.relation_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(InternalSyntax.constant_symbols)}.

#[local] Abbreviation trm_type := (FolViewer.trm_type (L := L)).
#[local] Abbreviation variable_context := (FolViewer.variable_context (L := L)).
#[local] Abbreviation L_H := (ExternalSyntax.fol_hoas (V := vocabulary_of L)).
#[local] Abbreviation L_E := (HOPU.extended_language (L := L_H)).

Fixpoint quantifiers (p : InternalSyntax.frm L) : list InternalSyntax.ivar * InternalSyntax.frm L :=
  match p with
  | InternalSyntax.All_frm x p' =>
    let '(xs, p'') := quantifiers p' in (x :: xs, p'')
  | _ => ([], p)
  end.

Fixpoint conclusion (p : InternalSyntax.frm L) : InternalSyntax.frm L :=
  match p with
  | InternalSyntax.Imp_frm _ p' => conclusion p'
  | _ => p
  end.

Definition _read_argument (sigma : HOPU.assignment (L := L_H)) (X : HOPU.meta (L := L_H)) (x : InternalSyntax.ivar) : option (InternalSyntax.trm L) := do
  '(@existT _ _ A T) <- ChurchStyleStlc.infer_typing (L := L_E) (HOPU.meta_context X) (sigma X);
  let M := ChurchStyleStlc1.semantic_normalise (L := L_E) (HOPU.meta_context X) (sigma X) A (T tt);
  if Prelude.eqb M (HOPU.identity_assignment X) then ret (InternalSyntax.Var_trm x) else maybe None FolViewer.decode_trm (HOPU.unembed M).

Fixpoint _read_arguments (sigma : HOPU.assignment (L := L_H)) (Psi : HOPU.meta_context_data (L := L_H)) (xs : list InternalSyntax.ivar) (n : nat) : option (list (InternalSyntax.trm L)) :=
  match xs with
  | [] => Some []
  | x :: xs' =>
    let X := (n, (Psi, trm_type)) in
    liftM2 (@L.cons _) (_read_argument sigma X x) (_read_arguments sigma Psi xs' (S n))
  end.

Definition match_arguments (xs : list InternalSyntax.ivar) (ws : list InternalSyntax.ivar) (M : ChurchStyleStlc.trm L_E) (M' : ChurchStyleStlc.trm L_E) : option (list (InternalSyntax.trm L)) := do
  let Gamma := variable_context (nodup InternalSyntax.ivar_hasEqDec ws);
  'Psi <- HOPU.check_meta_context Gamma;
  let Ms := map (fun n : nat => CopySolver.occurrence (n, (Psi, trm_type)) Gamma) (seq 0 (length xs));
  let M'' := HOPU.apps (@ChurchStyleStlc.lams L_E (variable_context xs) M) Ms;
  'E <- HOPU.checked_equation (L := L_H) Gamma M'' M';
  match HOPU.solve [E] with
  | HOPU.answer_solved sigma => _read_arguments sigma Psi xs 0
  | HOPU.answer_failed _ => None
  end.

Fixpoint _formula_conclusions (xs : list InternalSyntax.ivar) (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L) {struct p} : option (list (InternalSyntax.trm L)) :=
  match match_arguments xs ws (HOPU.embed (FolViewer.encode_frm p)) (HOPU.embed (FolViewer.encode_frm p')) with
  | Some ts => Some ts
  | None =>
    match p with
    | InternalSyntax.Imp_frm _ p'' => _formula_conclusions xs ws p'' p'
    | _ => None
    end
  end.

Fixpoint _formula_arguments (xs : list InternalSyntax.ivar) (ws : list InternalSyntax.ivar) (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L) {struct p} : option (list (InternalSyntax.trm L)) :=
  match _formula_conclusions xs ws p p' with
  | Some ts => Some ts
  | None =>
    match p with
    | InternalSyntax.All_frm x p'' => _formula_arguments (xs ++ [x]) ws p'' p'
    | _ => None
    end
  end.

Definition formula_arguments (p : InternalSyntax.frm L) (p' : InternalSyntax.frm L) : option (list (InternalSyntax.trm L)) :=
  _formula_arguments [] (InternalSyntax.fvs_frm p ++ InternalSyntax.fvs_frm p') p p'.

Definition equation_arguments (p : InternalSyntax.frm L) (t : InternalSyntax.trm L) : option (list (InternalSyntax.trm L)) :=
  let '(xs, p') := quantifiers p in
  match conclusion p' with
  | InternalSyntax.Eqn_frm t' _ => match_arguments xs (InternalSyntax.fvs_frm p ++ InternalSyntax.fvs_trm t) (HOPU.embed (FolViewer.encode_trm t')) (HOPU.embed (FolViewer.encode_trm t))
  | _ => None
  end.

End MATCHING.

Ltac fol_match H target :=
  let HT := type of H in
  lazymatch HT with
  | @proves ?L ?Gamma ?p =>
    let result := eval vm_compute in (formula_arguments p target) in
    lazymatch result with
    | Some ?ts => ts
    | None => fail "fol_match: no matching instantiation"
    end
  end.

Ltac fol_match_equation H target :=
  let HT := type of H in
  lazymatch HT with
  | @proves ?L ?Gamma ?p =>
    let result := eval vm_compute in (equation_arguments p target) in
    lazymatch result with
    | Some ?ts => ts
    | None => fail "fol_match_equation: no matching instantiation"
    end
  end.

Ltac fol_specialize_list H ts k :=
  let terms := eval cbv beta iota zeta in ts in
  lazymatch terms with
  | [] => k H
  | ?t :: ?ts' =>
    let HT := type of H in
    lazymatch HT with
    | @proves ?L ?Gamma ?p =>
      let formula := eval hnf in p in
      lazymatch formula with
      | InternalSyntax.All_frm ?x ?body =>
        let result := eval vm_compute in (FolCopy.substitute x t body) in
        lazymatch result with
        | Some ?body' =>
          let RUN := fresh "COPY" in
          assert (RUN : FolCopy.substitute x t body = Some body') by AxiomSchema._schema_compute;
          let H' := fresh "INSTANCE" in
          pose proof (FolCopy.proves_all_elim Gamma x body t body' H RUN) as H';
          clear RUN;
          fol_specialize_list H' ts' k
        | None => fail "fol_specialize: substitution failed"
        end
      | _ => fail "fol_specialize: more terms than universal quantifiers"
      end
    end
  end.

Ltac _fol_alpha :=
  apply AxiomSchema.formula_alphab_spec; AxiomSchema._schema_compute.

Ltac _fol_exact H :=
  let HT := type of H in
  lazymatch HT with
  | @proves ?L ?Gamma ?p =>
    first
      [ exact H
      | eapply proves_alpha_proves;
        [exact H | _fol_alpha]
      ]
  end.

Ltac _fol_premises H :=
  first
    [ _fol_exact H
    | let HT := type of H in
      lazymatch HT with
      | @proves ?L ?Gamma ?p =>
        let formula := eval hnf in p in
        lazymatch formula with
        | InternalSyntax.Imp_frm ?p' ?p'' =>
          let PREMISE := fresh "PREMISE" in
          assert (PREMISE : proves Gamma p');
          [idtac | let H' := constr:(for_Imp_E Gamma p' p'' H PREMISE) in _fol_premises H']
        end
      end
    ].

Ltac fol_apply H :=
  first
    [ _fol_exact H
    | lazymatch goal with
      | |- proves ?Gamma ?p =>
        let ts := fol_match H p in
        fol_specialize_list H ts ltac:(fun H' => _fol_premises H')
      end
    ].

Tactic Notation "fol_specialize" constr(H) "with" constr(ts) "as" ident(H') :=
  fol_specialize_list H ts ltac:(fun RESULT => pose proof RESULT as H').

End FolSolver.
