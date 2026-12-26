Require Import Stdlib.ZArith.ZArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Data.Vector.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.LinearArithmetic.

Module IntegerFol.

Import FolModel.
Import FolHilbert.
#[local] Infix "\in" := E.In.

Variant zfun : Set :=
  | add_sym
  | sub_sym
  | mul_sym.

Variant zrel : Set :=
  | le_sym
  | lt_sym.

Definition L_Z : language :=
  {|
    function_symbols := zfun;
    constant_symbols := Z;
    relation_symbols := zrel;
    function_arity_table := fun _ => 2;
    relation_arity_table := fun _ => 2;
    function_arity_gt_0 := fun _ => le_S 1 1 (le_n 1);
    relation_arity_gt_0 := fun _ => le_S 1 1 (le_n 1)
  |}.

#[global]
Instance Z_function_symbols_hasEqDec
  : hasEqDec L_Z.(function_symbols).
Proof.
  change (hasEqDec zfun). red. decide equality.
Defined.

#[global]
Instance Z_relation_symbols_hasEqDec
  : hasEqDec L_Z.(relation_symbols).
Proof.
  change (hasEqDec zrel). red. decide equality.
Defined.

#[global]
Instance Z_constant_symbols_hasEqDec : hasEqDec L_Z.(constant_symbols) :=
  Z.eq_dec.

Definition Z_fun (f : zfun) (vs : Vector.t Z 2) : Z :=
  let op := match f with add_sym => Z.add | sub_sym => Z.sub | mul_sym => Z.mul end in
  op (V.head vs) (V.head (V.tail vs)).

Definition Z_rel (R : zrel) (vs : Vector.t Z 2) : Prop :=
  let op := match R with le_sym => Z.le | lt_sym => Z.lt end in
  op (V.head vs) (V.head (V.tail vs)).

#[local]
Instance Z_isSetoid : isSetoid Z :=
  mkSetoid_from_eq.

#[local] Existing Instance V.vec_isSetoid.

Lemma Z_fun_preserves_eqProp (f : zfun) (vs : Vector.t Z 2) (vs' : Vector.t Z 2)
  (EQ : vs == vs')
  : Z_fun f vs = Z_fun f vs'.
Proof.
  assert (EQ' : vs = vs') by now rewrite V.vec_ext_eq.
  now subst vs'.
Qed.

Lemma Z_rel_preserves_eqProp (R : zrel) (vs : Vector.t Z 2) (vs' : Vector.t Z 2)
  (EQ : vs == vs')
  : Z_rel R vs <-> Z_rel R vs'.
Proof.
  assert (EQ' : vs = vs') by now rewrite V.vec_ext_eq.
  now subst vs'.
Qed.

Definition Z_structure : isStructureOf L_Z :=
  @Build_isStructureOf L_Z Z mkSetoid_from_eq Z_fun (@id Z) Z_rel (inhabits 0%Z) Z_fun_preserves_eqProp Z_rel_preserves_eqProp.

Definition Z_model : StructureOf L_Z :=
  {|
    structure := Z_structure;
    eqProp_eq := fun _ => fun _ => fun EQ => EQ
  |}.

Definition ZLit : Z -> trm L_Z :=
  @Con_trm L_Z.

Definition binary_trms (t : trm L_Z) (t' : trm L_Z) : trms L_Z 2 :=
  S_trms 1 t (S_trms 0 t' O_trms).

Definition ZAdd (t : trm L_Z) (t' : trm L_Z) : trm L_Z :=
  @Fun_trm L_Z add_sym (binary_trms t t').

Definition ZSub (t : trm L_Z) (t' : trm L_Z) : trm L_Z :=
  @Fun_trm L_Z sub_sym (binary_trms t t').

Definition ZOpp : trm L_Z -> trm L_Z :=
  ZSub (ZLit 0%Z).

Definition ZMul (t : trm L_Z) (t' : trm L_Z) : trm L_Z :=
  @Fun_trm L_Z mul_sym (binary_trms t t').

Definition ZLe (t : trm L_Z) (t' : trm L_Z) : frm L_Z :=
  @Rel_frm L_Z le_sym (binary_trms t t').

Definition ZLt (t : trm L_Z) (t' : trm L_Z) : frm L_Z :=
  @Rel_frm L_Z lt_sym (binary_trms t t').

Definition T_Z : FolTheory.Theory L_Z :=
  FolModel.Th Z_model.

Definition holds : (ivar -> Z) -> frm L_Z -> Prop :=
  satisfies_frm Z_model.

Lemma holds_stable (rho : ivar -> Z) (phi : frm L_Z)
  (STABLE : ~ ~ holds rho phi)
  : holds rho phi.
Proof.
  revert rho STABLE. unfold holds, satisfies_frm. frm_ind phi; simpl; intros rho H.
  - destruct R; unfold Z_rel in *; lia.
  - change (~ ~ (interpret_trm Z_model rho t1 = interpret_trm Z_model rho t2)) in H.
    change (interpret_trm Z_model rho t1 = interpret_trm Z_model rho t2).
    destruct (Z.eq_dec (interpret_trm Z_model rho t1) (interpret_trm Z_model rho t2)); tauto.
  - tauto.
  - intros SAT. apply IH2. intros NEG. apply H. intros STEP. exact (NEG (STEP SAT)).
  - intros d. apply IH1. intros NEG. apply H. intros ALL. exact (NEG (ALL d)).
Qed.

Theorem T_Z_proves_iff (phi : frm L_Z)
  : FolTheory.ofTheory T_Z ⊢ phi <-> (forall rho : ivar -> Z, holds rho phi).
Proof.
  split.
  - intros PROVE rho. exact (proves_sound_in_model Z_model holds_stable _ _ PROVE rho (models_Th Z_model rho)).
  - exact (proves_of_valid_in_model Z_model phi).
Qed.

Corollary ZLit_closed (x : ivar) (n : Z)
  : is_free_in_trm x (ZLit n) = false.
Proof.
  now rewrite is_free_in_trm_unfold.
Qed.

Corollary subst_trm_ZLit (s : subst L_Z) (n : Z)
  : subst_trm s (ZLit n) = ZLit n.
Proof.
  now rewrite subst_trm_unfold.
Qed.

Corollary interpret_ZLit (rho : ivar -> Z) (n : Z)
  : interpret_trm Z_structure rho (ZLit n) = n.
Proof.
  reflexivity.
Qed.

Corollary ZLit_injective (n : Z) (n' : Z)
  (EQ : ZLit n = ZLit n')
  : n = n'.
Proof.
  now injection EQ.
Qed.

Definition ZLit_subst (rho : ivar -> Z) : subst L_Z :=
  fun x => ZLit (rho x).

Lemma ZLit_subst_closed (rho : ivar -> Z) (phi : frm L_Z)
  : L.null (fvs_frm (subst_frm (ZLit_subst rho) phi)) = true.
Proof.
  rewrite L.null_spec. destruct (fvs_frm (subst_frm (ZLit_subst rho) phi)) as [ | z zs] eqn: FV; [reflexivity | ].
  assert (FREE : List.In z (fvs_frm (subst_frm (ZLit_subst rho) phi))) by now rewrite FV; left.
  rewrite fv_is_free_in_frm, <- free_in_frm_wrt_iff in FREE.
  destruct FREE as (x & _ & CONTRA). unfold ZLit_subst in CONTRA. rewrite ZLit_closed in CONTRA. discriminate.
Qed.

Definition Z_sentence_at (rho : ivar -> Z) (phi : frm L_Z) : sentence L_Z :=
  @exist _ _ (subst_frm (ZLit_subst rho) phi) (ZLit_subst_closed rho phi).

Corollary satisfies_ZLit_subst (rho : ivar -> Z) (rho' : ivar -> Z) (phi : frm L_Z)
  : holds rho' (subst_frm (ZLit_subst rho) phi) <-> holds rho phi.
Proof.
  unfold holds, satisfies_frm. now rewrite <- substitution_lemma_frm.
Qed.

Lemma Z_sentence_at_in_Th_iff (rho : ivar -> Z) (phi : frm L_Z)
  : Z_sentence_at rho phi \in T_Z <-> holds rho phi.
Proof.
  change ((exists rho', holds rho' (subst_frm (ZLit_subst rho) phi)) <-> holds rho phi).
  split.
  - intros (rho' & SAT). now rewrite satisfies_ZLit_subst in SAT.
  - intros SAT. exists rho. now rewrite satisfies_ZLit_subst.
Qed.

Corollary ZLit_distinct (n : Z) (n' : Z)
  (NE : n ≠ n')
  : FolTheory.ofTheory T_Z ⊢ Neg_frm (Eqn_frm (ZLit n) (ZLit n')).
Proof.
  rewrite T_Z_proves_iff. intros rho. exact NE.
Qed.

Corollary ZAdd_literals (n : Z) (n' : Z)
  : FolTheory.ofTheory T_Z ⊢ Eqn_frm (ZAdd (ZLit n) (ZLit n')) (ZLit (n + n')%Z).
Proof.
  rewrite T_Z_proves_iff. intros rho. reflexivity.
Qed.

Corollary ZSub_literals (n : Z) (n' : Z)
  : FolTheory.ofTheory T_Z ⊢ Eqn_frm (ZSub (ZLit n) (ZLit n')) (ZLit (n - n')%Z).
Proof.
  rewrite T_Z_proves_iff. intros rho. reflexivity.
Qed.

Corollary ZMul_literals (n : Z) (n' : Z)
  : FolTheory.ofTheory T_Z ⊢ Eqn_frm (ZMul (ZLit n) (ZLit n')) (ZLit (n * n')%Z).
Proof.
  rewrite T_Z_proves_iff. intros rho. reflexivity.
Qed.

Lemma ZLe_not_ZLt (t : trm L_Z) (t' : trm L_Z)
  : FolTheory.ofTheory T_Z ⊢ Iff_frm (ZLe t t') (Neg_frm (ZLt t' t)).
Proof.
  rewrite T_Z_proves_iff. intros rho.
  unfold holds, satisfies_frm. simpl. lia.
Qed.

End IntegerFol.

Module ZSolver.

Import IntegerFol.
Import FolModel.
Import FolHilbert.
Import LinearArithmetic.
Import DoNotations.
#[local] Open Scope monad_scope.

Definition operator (f : zfun) : expr -> expr -> expr :=
  match f with add_sym => Add | sub_sym => Sub | mul_sym => Mul end.

Fixpoint read_trm (t : trm L_Z) {struct t} : option expr :=
  match t with
  | Var_trm x => Some (Var x)
  | Con_trm n => Some (Lit n)
  | Fun_trm f (S_trms _ t (S_trms _ t' _)) => liftM2 (operator f) (read_trm t) (read_trm t')
  | _ => None
  end.

Definition read_atom (phi : frm L_Z) : option formula :=
  match phi with
  | Rel_frm R (S_trms _ t (S_trms _ t' _)) =>
    let op := match R with lt_sym => Less | le_sym => LessEqual end in
    liftM2 (Atom op) (read_trm t) (read_trm t')
  | _ => None
  end.

Definition read_z : frm L_Z -> option formula :=
  read_formula read_trm read_atom.

Definition check_z_raw (phi : frm L_Z) (c : certificate) : bool :=
  maybe false (fun p => check false p c) (read_z phi).

Section CORRECTNESS.

Context (rho : ivar -> Z).

Lemma read_trm_spec (t : trm L_Z) (a : expr)
  (READ : read_trm t = Some a)
  : eval rho a = interpret_trm Z_structure rho t.
Proof.
  remember (trm_depth t) as n eqn: DEPTH.
  assert (BOUND : trm_depth t <= n) by lia. clear DEPTH.
  revert t a READ BOUND.
  induction n as [ | n IH]; intros [x | f ts | c] a READ BOUND; try solve [inv READ; reflexivity].
  - simpl in BOUND. lia.
  - revert READ BOUND. pattern ts. revert ts. eapply trms_caseS. intros t ts. pattern ts. revert ts. eapply trms_caseS. intros t' ts READ BOUND.
    simpl in READ, BOUND. destruct (read_trm t) as [b | ] eqn: ARG; [ | discriminate].
    destruct (read_trm t') as [b' | ] eqn: ARG'; inv READ.
    assert (LT : trm_depth t <= n) by lia. assert (LT' : trm_depth t' <= n) by lia.
    destruct f; simpl; rewrite IH with (READ := ARG) (BOUND := LT), IH with (READ := ARG') (BOUND := LT'); reflexivity.
Qed.

Lemma read_z_spec (phi : frm L_Z) (p : formula)
  (READ : read_z phi = Some p)
  : interpret rho p <-> IntegerFol.holds rho phi.
Proof.
  unfold IntegerFol.holds, satisfies_frm. eapply read_formula_spec; [ | | exact READ].
  - intros R ts. pattern ts. revert ts. eapply trms_caseS. intros t ts. pattern ts. revert ts. eapply trms_caseS. intros t' ts q ATOM.
    simpl in ATOM. destruct (read_trm t) as [a | ] eqn: ARG; [ | discriminate].
    destruct (read_trm t') as [a' | ] eqn: ARG'; inv ATOM.
    destruct R; simpl; rewrite read_trm_spec with (READ := ARG), read_trm_spec with (READ := ARG'); reflexivity.
  - intros t t' a a' ARG ARG'. rewrite read_trm_spec with (READ := ARG), read_trm_spec with (READ := ARG'). reflexivity.
Qed.

End CORRECTNESS.

Theorem check_z_valid (phi : frm L_Z) (c : certificate)
  (CHECK : check_z_raw phi c = true)
  : forall rho : ivar -> Z, IntegerFol.holds rho phi.
Proof.
  unfold check_z_raw in CHECK. destruct (read_z phi) as [p | ] eqn: READ; [ | discriminate].
  intros rho. rewrite <- read_z_spec with (READ := READ). now apply check_valid with (c := c).
Qed.

Corollary check_z_proves (phi : frm L_Z) (c : certificate)
  (CHECK : check_z_raw phi c = true)
  : FolTheory.ofTheory T_Z ⊢ phi.
Proof.
  rewrite T_Z_proves_iff. now apply check_z_valid with (c := c).
Qed.

Definition supported_z (phi : frm L_Z) : bool :=
  maybe false (fun p => B.isSome (prepare false p)) (read_z phi).

Import Residue.

Definition check_z_full_using_raw (policy : nat -> list row -> list Z) (phi : frm L_Z) (cs : list tree) : bool :=
  maybe false (fun p => check_full_using policy false p cs) (read_z phi).

Definition search_z_full_using (policy : nat -> list row -> list Z) (phi : frm L_Z) : option (list Z + list tree) := do
  'p <- read_z phi;
  search_full_using policy false p.

Definition search_z_full : frm L_Z -> option (list Z + list tree) :=
  search_z_full_using uniform_policy.

Definition check_z_full_columns_raw : frm L_Z -> list tree -> bool :=
  check_z_full_using_raw column_moduli.

Definition search_z_full_columns : frm L_Z -> option (list Z + list tree) :=
  search_z_full_using column_moduli.

Theorem check_z_full_proves_using (policy : nat -> list row -> list Z) (phi : frm L_Z) (cs : list tree)
  (COVER : covers policy)
  (CHECK : check_z_full_using_raw policy phi cs = true)
  : FolTheory.ofTheory T_Z ⊢ phi.
Proof.
  unfold check_z_full_using_raw in CHECK. destruct (read_z phi) as [p | ] eqn: READ; [ | discriminate].
  rewrite T_Z_proves_iff. intros rho. rewrite <- read_z_spec with (READ := READ).
  apply check_full_using_sound with (policy := policy) (natural := false) (cs := cs); [exact COVER | exact CHECK | ]. intros FALSE. discriminate.
Qed.

Corollary check_z_full_columns_proves (phi : frm L_Z) (cs : list tree)
  (CHECK : check_z_full_columns_raw phi cs = true)
  : FolTheory.ofTheory T_Z ⊢ phi.
Proof.
  exact (check_z_full_proves_using column_moduli phi cs columns_cover CHECK).
Qed.

Theorem search_z_refutes_using (policy : nat -> list row -> list Z) (phi : frm L_Z) (vs : list Z)
  (VALID : valid_policy policy)
  (FOUND : search_z_full_using policy phi = Some (inl vs))
  : ~ FolTheory.ofTheory T_Z ⊢ phi.
Proof.
  unfold search_z_full_using in FOUND. destruct (read_z phi) as [p | ] eqn: READ; [ | discriminate].
  obtain COUNTER with VALID FOUND by search_full_using_refutes. rewrite refutes_spec in COUNTER.
  destruct COUNTER as (_ & _ & REFUTE). rewrite T_Z_proves_iff. intros PROVE. apply REFUTE.
  rewrite read_z_spec with (READ := READ). apply PROVE.
Qed.

Corollary search_z_refutes (phi : frm L_Z) (vs : list Z)
  (FOUND : search_z_full phi = Some (inl vs))
  : ~ FolTheory.ofTheory T_Z ⊢ phi.
Proof.
  exact (search_z_refutes_using uniform_policy phi vs uniform_policy_valid FOUND).
Qed.

Corollary search_z_columns_refutes (phi : frm L_Z) (vs : list Z)
  (FOUND : search_z_full_columns phi = Some (inl vs))
  : ~ FolTheory.ofTheory T_Z ⊢ phi.
Proof.
  exact (search_z_refutes_using column_moduli phi vs column_moduli_valid FOUND).
Qed.

Ltac _z_run full :=
  lazymatch goal with
  | |- proves (E.insert _ _) _ => rewrite <- Deduction_theorem; _z_run full
  | |- proves ?G ?phi =>
    tryif has_evar G then fail "z_lia: unresolved base" else
    tryif unify G (FolTheory.ofTheory T_Z) then
      solve_linear_using full false read_z search_full_columns check_z_proves check_z_full_columns_proves phi
    else fail "z_lia: expected the theory of Z_model"
  end.

Tactic Notation "z_lia" := _z_run false.
Tactic Notation "z_lia" "complete" := _z_run true.

End ZSolver.
