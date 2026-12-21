Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.

Import ListNotations.
Import FolNotations.
Import FolHilbert.
Import (notations) FolModel.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** * The language of arithmetic *)

Variant arith_function_symbols : Set :=
  | Succ_sym : arith_function_symbols
  | Plus_sym : arith_function_symbols
  | Mult_sym : arith_function_symbols.

Variant arith_constant_symbols : Set :=
  | Zero_sym : arith_constant_symbols.

Variant arith_relation_symbols : Set :=
  | Lt_sym : arith_relation_symbols.

Definition arith_function_arity (f : arith_function_symbols) : nat :=
  match f with
  | Succ_sym => 1
  | Plus_sym => 2
  | Mult_sym => 2
  end.

Definition L_arith : language :=
  {|
    function_symbols := arith_function_symbols;
    constant_symbols := arith_constant_symbols;
    relation_symbols := arith_relation_symbols;
    function_arity_table := arith_function_arity;
    relation_arity_table := fun _ => 2;
    function_arity_gt_0 := fun f =>
      match f with
      | Succ_sym => le_n 1
      | Plus_sym => le_S 1 1 (le_n 1)
      | Mult_sym => le_S 1 1 (le_n 1)
      end;
    relation_arity_gt_0 := fun _ => le_S 1 1 (le_n 1)
  |}.

Definition Zero : trm L_arith :=
  @Con_trm L_arith Zero_sym.

Definition Succ (t : trm L_arith) : trm L_arith :=
  @Fun_trm L_arith Succ_sym (S_trms 0 t O_trms).

Definition Plus (t : trm L_arith) (t' : trm L_arith) : trm L_arith :=
  @Fun_trm L_arith Plus_sym (S_trms 1 t (S_trms 0 t' O_trms)).

Definition Mult (t : trm L_arith) (t' : trm L_arith) : trm L_arith :=
  @Fun_trm L_arith Mult_sym (S_trms 1 t (S_trms 0 t' O_trms)).

Definition Lt (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  @Rel_frm L_arith Lt_sym (S_trms 1 t (S_trms 0 t' O_trms)).

Fixpoint numeral (n : nat) : trm L_arith :=
  match n with
  | O => Zero
  | S n' => Succ (numeral n')
  end.

Definition numeral_subst (env : ivar -> nat) : subst L_arith :=
  fun z : ivar => numeral (env z).

(** * The standard structure *)

Definition N_fun (f : arith_function_symbols) : Vector.t nat (arith_function_arity f) -> nat :=
  match f as f' return Vector.t nat (arith_function_arity f') -> nat with
  | Succ_sym => fun vs => S (V.head vs)
  | Plus_sym => fun vs => V.head vs + V.head (V.tail vs)
  | Mult_sym => fun vs => V.head vs * V.head (V.tail vs)
  end.

Definition N_rel (R : arith_relation_symbols) : Vector.t nat 2 -> Prop :=
  fun vs => V.head vs < V.head (V.tail vs).

#[local] Existing Instance V.vec_isSetoid.

Lemma N_fun_preserves_eqProp (f : arith_function_symbols) (vs : Vector.t nat (arith_function_arity f)) (vs' : Vector.t nat (arith_function_arity f))
  (EQ : vs == vs')
  : N_fun f vs = N_fun f vs'.
Proof.
  destruct f; simpl in *.
  - revert vs vs' EQ. introVCons x xs. revert xs. introVNil. introVCons x' xs'. revert xs'. introVNil. intros EQ.
    pose proof (EQ FZ) as EQ0. simpl in EQ0. congruence.
  - revert vs vs' EQ. introVCons x xs. revert xs. introVCons y ys. revert ys. introVNil. introVCons x' xs'. revert xs'. introVCons y' ys'. revert ys'. introVNil. intros EQ.
    pose proof (EQ FZ) as EQ0. pose proof (EQ (FS FZ)) as EQ1. simpl in EQ0, EQ1. congruence.
  - revert vs vs' EQ. introVCons x xs. revert xs. introVCons y ys. revert ys. introVNil. introVCons x' xs'. revert xs'. introVCons y' ys'. revert ys'. introVNil. intros EQ.
    pose proof (EQ FZ) as EQ0. pose proof (EQ (FS FZ)) as EQ1. simpl in EQ0, EQ1. congruence.
Qed.

Lemma N_rel_preserves_eqProp (R : arith_relation_symbols) (vs : Vector.t nat 2) (vs' : Vector.t nat 2)
  (EQ : vs == vs')
  : N_rel R vs <-> N_rel R vs'.
Proof.
  revert vs vs' EQ. introVCons x xs. revert xs. introVCons y ys. revert ys. introVNil. introVCons x' xs'. revert xs'. introVCons y' ys'. revert ys'. introVNil. intros EQ.
  pose proof (EQ FZ) as EQ0. pose proof (EQ (FS FZ)) as EQ1. simpl in EQ0, EQ1. unfold N_rel. simpl. rewrite EQ0, EQ1. reflexivity.
Qed.

Definition N_structure : isStructureOf L_arith :=
  @Build_isStructureOf L_arith nat mkSetoid_from_eq N_fun (fun _ => O) N_rel (inhabits O) N_fun_preserves_eqProp N_rel_preserves_eqProp.

Definition N_model : FolModel.StructureOf L_arith :=
  {| FolModel.structure := N_structure; FolModel.eqProp_eq := fun d => fun d' => fun EQ => EQ |}.

Lemma interpret_numeral (env : ivar -> nat) (n : nat)
  : interpret_trm N_structure env (numeral n) = n.
Proof.
  induction n as [ | n IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

(** * The theory Q *)

Definition Q1_frm : frm L_arith :=
  All_frm 0 (Neg_frm (Eqn_frm (Succ (Var_trm 0)) Zero)).

Definition Q2_frm : frm L_arith :=
  All_frm 0 (All_frm 1 (Imp_frm (Eqn_frm (Succ (Var_trm 0)) (Succ (Var_trm 1))) (Eqn_frm (Var_trm 0) (Var_trm 1)))).

Definition Q3_frm : frm L_arith :=
  All_frm 0 (Eqn_frm (Plus (Var_trm 0) Zero) (Var_trm 0)).

Definition Q4_frm : frm L_arith :=
  All_frm 0 (All_frm 1 (Eqn_frm (Plus (Var_trm 0) (Succ (Var_trm 1))) (Succ (Plus (Var_trm 0) (Var_trm 1))))).

Definition Q5_frm : frm L_arith :=
  All_frm 0 (Eqn_frm (Mult (Var_trm 0) Zero) Zero).

Definition Q6_frm : frm L_arith :=
  All_frm 0 (All_frm 1 (Eqn_frm (Mult (Var_trm 0) (Succ (Var_trm 1))) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 0)))).

Definition Q7_frm : frm L_arith :=
  All_frm 0 (Neg_frm (Lt (Var_trm 0) Zero)).

Definition Q8_frm : frm L_arith :=
  All_frm 0 (All_frm 1 (Iff_frm (Lt (Var_trm 0) (Succ (Var_trm 1))) (Dis_frm (Lt (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) (Var_trm 1))))).

Definition Q9_frm : frm L_arith :=
  All_frm 0 (All_frm 1 (Dis_frm (Lt (Var_trm 0) (Var_trm 1)) (Dis_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Lt (Var_trm 1) (Var_trm 0))))).

Definition Q_frms : list (frm L_arith) :=
  [Q1_frm; Q2_frm; Q3_frm; Q4_frm; Q5_frm; Q6_frm; Q7_frm; Q8_frm; Q9_frm].

Corollary Q_frms_closed (p : frm L_arith)
  (IN : In p Q_frms)
  : L.null (fvs_frm p) = true.
Proof.
  simpl in IN. repeat (destruct IN as [<- | IN]; [reflexivity | ]). contradiction IN.
Qed.

Definition Q : FolTheory.Theory L_arith :=
  fun sigma : sentence L_arith => In (proj1_sig sigma) Q_frms.

Lemma in_ofTheory_Q_iff (p : frm L_arith)
  : p \in FolTheory.ofTheory Q <-> In p Q_frms.
Proof.
  unfold FolTheory.ofTheory. rewrite E.in_image_iff. split.
  - intros (sigma & -> & IN). exact IN.
  - intros IN. exists (@exist (frm L_arith) (fun varphi => L.null (fvs_frm varphi) = true) p (Q_frms_closed p IN)). split.
    + reflexivity.
    + exact IN.
Qed.

Lemma Q_is_not_free (x : ivar)
  : is_not_free_in_frms x (FolTheory.ofTheory Q).
Proof.
  intros p IN. rewrite in_ofTheory_Q_iff in IN. obtain CLOSED with IN by Q_frms_closed.
  rewrite L.null_spec in CLOSED. destruct (is_free_in_frm x p) eqn: FREE.
  - rewrite <- fv_is_free_in_frm in FREE. rewrite CLOSED in FREE. contradiction FREE.
  - reflexivity.
Qed.

Lemma N_models_Q
  : N_model ⊧ Q.
Proof.
  intros env phi IN. rewrite in_ofTheory_Q_iff in IN. simpl in IN.
  repeat (destruct IN as [<- | IN]; [ | ]).
  - simpl. intros v. lia.
  - simpl. intros v v'. lia.
  - simpl. intros v. lia.
  - simpl. intros v v'. lia.
  - simpl. intros v. lia.
  - simpl. intros v v'. lia.
  - simpl. unfold N_rel. simpl. intros v. lia.
  - simpl. unfold N_rel. simpl. intros v v'. lia.
  - simpl. unfold N_rel. simpl. intros v v'. lia.
  - contradiction IN.
Qed.

(** * Instantiating nested universal quantifiers *)

Section INSTANTIATION.

Context {L : language}.

Lemma subst_frm_cons_chi (s : subst L) (y : ivar) (p : frm L) (t : trm L)
  : subst_frm (one_subst (chi_frm s (All_frm y p)) t) (subst_frm (cons_subst y (Var_trm (chi_frm s (All_frm y p))) s) p) = subst_frm (cons_subst y t s) p.
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same.
  intros z FREE. unfold subst_compose, cons_subst. destruct (B.decide (z = y)) as [EQ | NE].
  - rewrite subst_trm_unfold. simpl. unfold one_subst, cons_subst. destruct (B.decide (chi_frm s (All_frm y p) = chi_frm s (All_frm y p))) as [EQ' | NE'].
    + reflexivity.
    + contradiction NE'. reflexivity.
  - eapply subst_nil_trm. intros x FREE'. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (x = chi_frm s (All_frm y p))) as [EQ' | NE'].
    + subst x. pose proof (chi_frm_not_free s (All_frm y p) z) as NOT_FREE.
      rewrite is_free_in_frm_unfold in NOT_FREE. rewrite FREE in NOT_FREE. simpl in NOT_FREE.
      destruct (z =? y) eqn: EQ.
      * rewrite Nat.eqb_eq in EQ. contradiction NE.
      * simpl in NOT_FREE. pose proof (NOT_FREE eq_refl) as NOT_FREE'. rewrite NOT_FREE' in FREE'. discriminate FREE'.
    + reflexivity.
Qed.

Lemma for_All_E2 (Gamma : ensemble (frm L)) (x : ivar) (y : ivar) (p : frm L) (t : trm L) (t' : trm L)
  (PROVE : Gamma ⊢ All_frm x (All_frm y p))
  : Gamma ⊢ subst_frm (cons_subst y t' (one_subst x t)) p.
Proof.
  pose proof (for_All_E x t (All_frm y p) Gamma PROVE) as PROVE'. simpl in PROVE'.
  pose proof (for_All_E (chi_frm (one_subst x t) (All_frm y p)) t' _ Gamma PROVE') as PROVE''.
  rewrite subst_frm_cons_chi in PROVE''. exact PROVE''.
Qed.

Lemma proves_insert (Gamma : ensemble (frm L)) (A : frm L) (B : frm L)
  (PROVE : Gamma ⊢ B)
  : E.insert A Gamma ⊢ B.
Proof.
  eapply extend_proves with (Gamma := Gamma); [ | exact PROVE].
  intros p IN. rewrite E.in_insert_iff. right. exact IN.
Qed.

Corollary proves_insert_hyp (Gamma : ensemble (frm L)) (A : frm L)
  : E.insert A Gamma ⊢ A.
Proof.
  eapply for_ByHyp. rewrite E.in_insert_iff. left. reflexivity.
Qed.

End INSTANTIATION.

(** * Instances of the axioms of Q *)

Corollary Q_axiom (p : frm L_arith)
  (IN : In p Q_frms)
  : FolTheory.ofTheory Q ⊢ p.
Proof.
  eapply for_ByHyp. rewrite in_ofTheory_Q_iff. exact IN.
Qed.

Lemma Q1_inst (t : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Neg_frm (Eqn_frm (Succ t) Zero).
Proof.
  assert (IN : In Q1_frm Q_frms) by now left.
  obtain AX with IN by Q_axiom. exact (for_All_E 0 t _ _ AX).
Qed.

Lemma Q2_inst (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Imp_frm (Eqn_frm (Succ t) (Succ t')) (Eqn_frm t t').
Proof.
  assert (IN : In Q2_frm Q_frms).
  { right. left. reflexivity. }
  obtain AX with IN by Q_axiom. exact (for_All_E2 _ 0 1 _ t t' AX).
Qed.

Lemma Q3_inst (t : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Eqn_frm (Plus t Zero) t.
Proof.
  assert (IN : In Q3_frm Q_frms).
  { do 2 right. left. reflexivity. }
  obtain AX with IN by Q_axiom. exact (for_All_E 0 t _ _ AX).
Qed.

Lemma Q4_inst (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Eqn_frm (Plus t (Succ t')) (Succ (Plus t t')).
Proof.
  assert (IN : In Q4_frm Q_frms).
  { do 3 right. left. reflexivity. }
  obtain AX with IN by Q_axiom. exact (for_All_E2 _ 0 1 _ t t' AX).
Qed.

Lemma Q5_inst (t : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Eqn_frm (Mult t Zero) Zero.
Proof.
  assert (IN : In Q5_frm Q_frms).
  { do 4 right. left. reflexivity. }
  obtain AX with IN by Q_axiom. exact (for_All_E 0 t _ _ AX).
Qed.

Lemma Q6_inst (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Eqn_frm (Mult t (Succ t')) (Plus (Mult t t') t).
Proof.
  assert (IN : In Q6_frm Q_frms).
  { do 5 right. left. reflexivity. }
  obtain AX with IN by Q_axiom. exact (for_All_E2 _ 0 1 _ t t' AX).
Qed.

Lemma Q7_inst (t : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Neg_frm (Lt t Zero).
Proof.
  assert (IN : In Q7_frm Q_frms).
  { do 6 right. left. reflexivity. }
  obtain AX with IN by Q_axiom. exact (for_All_E 0 t _ _ AX).
Qed.

Lemma Q8_inst (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Iff_frm (Lt t (Succ t')) (Dis_frm (Lt t t') (Eqn_frm t t')).
Proof.
  assert (IN : In Q8_frm Q_frms).
  { do 7 right. left. reflexivity. }
  obtain AX with IN by Q_axiom. exact (for_All_E2 _ 0 1 _ t t' AX).
Qed.

Lemma Q9_inst (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory Q ⊢ Dis_frm (Lt t t') (Dis_frm (Eqn_frm t t') (Lt t' t)).
Proof.
  assert (IN : In Q9_frm Q_frms).
  { do 8 right. left. reflexivity. }
  obtain AX with IN by Q_axiom. exact (for_All_E2 _ 0 1 _ t t' AX).
Qed.

(** * Congruences *)

Corollary Succ_cong (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (PROVE : Gamma ⊢ Eqn_frm t t')
  : Gamma ⊢ Eqn_frm (Succ t) (Succ t').
Proof.
  eapply proves_eqn_fun. simpl. split; [exact PROVE | exact I].
Qed.

Corollary Plus_cong (Gamma : ensemble (frm L_arith)) (t1 : trm L_arith) (t1' : trm L_arith) (t2 : trm L_arith) (t2' : trm L_arith)
  (PROVE1 : Gamma ⊢ Eqn_frm t1 t1')
  (PROVE2 : Gamma ⊢ Eqn_frm t2 t2')
  : Gamma ⊢ Eqn_frm (Plus t1 t2) (Plus t1' t2').
Proof.
  eapply proves_eqn_fun. simpl. splits; [exact PROVE1 | exact PROVE2 | exact I].
Qed.

Corollary Mult_cong (Gamma : ensemble (frm L_arith)) (t1 : trm L_arith) (t1' : trm L_arith) (t2 : trm L_arith) (t2' : trm L_arith)
  (PROVE1 : Gamma ⊢ Eqn_frm t1 t1')
  (PROVE2 : Gamma ⊢ Eqn_frm t2 t2')
  : Gamma ⊢ Eqn_frm (Mult t1 t2) (Mult t1' t2').
Proof.
  eapply proves_eqn_fun. simpl. splits; [exact PROVE1 | exact PROVE2 | exact I].
Qed.

Corollary Lt_cong (Gamma : ensemble (frm L_arith)) (t1 : trm L_arith) (t1' : trm L_arith) (t2 : trm L_arith) (t2' : trm L_arith)
  (PROVE1 : Gamma ⊢ Eqn_frm t1 t1')
  (PROVE2 : Gamma ⊢ Eqn_frm t2 t2')
  : Gamma ⊢ Imp_frm (Lt t1 t2) (Lt t1' t2').
Proof.
  eapply proves_eqn_rel. simpl. splits; [exact PROVE1 | exact PROVE2 | exact I].
Qed.

(** * Numerals in Q *)

Lemma Q_numeral_add (n : nat) (m : nat)
  : FolTheory.ofTheory Q ⊢ Eqn_frm (Plus (numeral n) (numeral m)) (numeral (n + m)).
Proof.
  induction m as [ | m IH].
  - rewrite Nat.add_0_r. exact (Q3_inst (numeral n)).
  - rewrite Nat.add_succ_r. change (numeral (S (n + m))) with (Succ (numeral (n + m))). change (numeral (S m)) with (Succ (numeral m)).
    eapply proves_transitivity with (t2 := Succ (Plus (numeral n) (numeral m))).
    + exact (Q4_inst (numeral n) (numeral m)).
    + eapply Succ_cong. exact IH.
Qed.

Lemma Q_numeral_mul (n : nat) (m : nat)
  : FolTheory.ofTheory Q ⊢ Eqn_frm (Mult (numeral n) (numeral m)) (numeral (n * m)).
Proof.
  induction m as [ | m IH].
  - rewrite Nat.mul_0_r. exact (Q5_inst (numeral n)).
  - rewrite Nat.mul_succ_r. change (numeral (S m)) with (Succ (numeral m)).
    eapply proves_transitivity with (t2 := Plus (Mult (numeral n) (numeral m)) (numeral n)).
    + exact (Q6_inst (numeral n) (numeral m)).
    + eapply proves_transitivity with (t2 := Plus (numeral (n * m)) (numeral n)).
      * eapply Plus_cong; [exact IH | eapply EquationI].
      * exact (Q_numeral_add (n * m) n).
Qed.

Lemma Q_numeral_neq (n : nat) (m : nat)
  (NE : n ≠ m)
  : FolTheory.ofTheory Q ⊢ Neg_frm (Eqn_frm (numeral n) (numeral m)).
Proof.
  revert m NE. induction n as [ | n IH]; intros [ | m] NE.
  - unfold ne in NE. lia.
  - change (numeral (S m)) with (Succ (numeral m)). eapply NegationI.
    eapply ContradictionI with (A := Eqn_frm (Succ (numeral m)) Zero).
    + eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply proves_insert. exact (Q1_inst (numeral m)).
  - change (numeral (S n)) with (Succ (numeral n)). exact (Q1_inst (numeral n)).
  - change (numeral (S n)) with (Succ (numeral n)). change (numeral (S m)) with (Succ (numeral m)).
    eapply for_Imp_E with (p := Neg_frm (Eqn_frm (numeral n) (numeral m))).
    + eapply for_CP1. exact (Q2_inst (numeral n) (numeral m)).
    + eapply IH. unfold ne in *. lia.
Qed.

Lemma Q_numeral_lt (n : nat) (m : nat)
  (LT : n < m)
  : FolTheory.ofTheory Q ⊢ Lt (numeral n) (numeral m).
Proof.
  induction m as [ | m IH].
  - lia.
  - change (numeral (S m)) with (Succ (numeral m)).
    eapply BiconditionalE2; [exact (Q8_inst (numeral n) (numeral m)) | ].
    destruct (Nat.eq_dec n m) as [EQ | NE].
    + subst m. eapply DisjunctionI2. eapply EquationI.
    + eapply DisjunctionI1. eapply IH. lia.
Qed.

Lemma Q_numeral_nlt (n : nat) (m : nat)
  (GE : ~ n < m)
  : FolTheory.ofTheory Q ⊢ Neg_frm (Lt (numeral n) (numeral m)).
Proof.
  induction m as [ | m IH].
  - exact (Q7_inst (numeral n)).
  - change (numeral (S m)) with (Succ (numeral m)). eapply NegationI.
    eapply DisjunctionE with (A := Lt (numeral n) (numeral m)) (B := Eqn_frm (numeral n) (numeral m)).
    + eapply BiconditionalE1.
      * eapply proves_insert. exact (Q8_inst (numeral n) (numeral m)).
      * eapply proves_insert_hyp.
    + eapply ContradictionI with (A := Lt (numeral n) (numeral m)).
      * eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert. eapply IH. lia.
    + eapply ContradictionI with (A := Eqn_frm (numeral n) (numeral m)).
      * eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert. eapply Q_numeral_neq. unfold ne. lia.
Qed.

(** * Evaluating closed terms in Q *)

Definition numeral_trms {n : nat} (env : ivar -> nat) : forall ts : trms L_arith n, trms L_arith n :=
  trms_rect (L := L_arith) _ O_trms (fun n : nat => fun t : trm L_arith => fun ts : trms L_arith n => fun accum : trms L_arith n => S_trms n (numeral (interpret_trm N_structure env t)) accum) n.

Lemma Q_fun_numeral (env : ivar -> nat) (f : arith_function_symbols) (ts : trms L_arith (arith_function_arity f))
  : FolTheory.ofTheory Q ⊢ Eqn_frm (@Fun_trm L_arith f (numeral_trms env ts)) (numeral (interpret_trm N_structure env (@Fun_trm L_arith f ts))).
Proof.
  destruct f; simpl in ts.
  - revert ts. eapply trms_caseS. intros t ts. revert ts. eapply trms_case0. simpl. eapply EquationI.
  - revert ts. eapply trms_caseS. intros t ts. revert ts. eapply trms_caseS. intros t' ts. revert ts. eapply trms_case0. simpl.
    exact (Q_numeral_add (interpret_trm N_structure env t) (interpret_trm N_structure env t')).
  - revert ts. eapply trms_caseS. intros t ts. revert ts. eapply trms_caseS. intros t' ts. revert ts. eapply trms_case0. simpl.
    exact (Q_numeral_mul (interpret_trm N_structure env t) (interpret_trm N_structure env t')).
Qed.

Fixpoint Q_trm_eval (env : ivar -> nat) (t : trm L_arith) {struct t}
  : FolTheory.ofTheory Q ⊢ Eqn_frm (subst_trm (numeral_subst env) t) (numeral (interpret_trm N_structure env t))
with Q_trms_eval (env : ivar -> nat) (n : nat) (ts : trms L_arith n) {struct ts}
  : pairwise_equal (FolTheory.ofTheory Q) (subst_trms (numeral_subst env) ts) (numeral_trms env ts).
Proof.
  - destruct t as [x | f ts | c].
    + rewrite subst_trm_unfold. simpl. eapply EquationI.
    + rewrite subst_trm_unfold. eapply proves_transitivity with (t2 := @Fun_trm L_arith f (numeral_trms env ts)).
      * eapply proves_eqn_fun. eapply Q_trms_eval.
      * eapply Q_fun_numeral.
    + rewrite subst_trm_unfold. destruct c. simpl. eapply EquationI.
  - destruct ts as [ | n t ts].
    + rewrite subst_trms_unfold. simpl. exact I.
    + rewrite subst_trms_unfold. simpl. split.
      * eapply Q_trm_eval.
      * eapply Q_trms_eval.
Qed.

Lemma numeral_closed (z : ivar) (n : nat)
  : is_free_in_trm z (numeral n) = false.
Proof.
  induction n as [ | n IH].
  - reflexivity.
  - change (numeral (S n)) with (Succ (numeral n)). rewrite is_free_in_trm_unfold. simpl. rewrite is_free_in_trms_unfold. rewrite IH. reflexivity.
Qed.

Corollary subst_trm_numeral (s : subst L_arith) (n : nat)
  : subst_trm s (numeral n) = numeral n.
Proof.
  eapply subst_nil_trm. intros x FREE. rewrite numeral_closed in FREE. discriminate FREE.
Qed.

(** * Bounded universal quantifiers *)

Lemma Q_bounded_All_I (Gamma : ensemble (frm L_arith)) (x : ivar) (n : nat) (p : frm L_arith)
  (EXTENDS : FolTheory.ofTheory Q \subseteq Gamma)
  (INSTANCES : forall i : nat, i < n -> Gamma ⊢ subst_frm (one_subst x (numeral i)) p)
  : Gamma ⊢ Imp_frm (Lt (Var_trm x) (numeral n)) p.
Proof.
  induction n as [ | n IH].
  - eapply for_Imp_I. eapply ContradictionE. eapply ContradictionI with (A := Lt (Var_trm x) Zero).
    + eapply proves_insert_hyp.
    + eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact (Q7_inst (Var_trm x))].
  - change (numeral (S n)) with (Succ (numeral n)). eapply for_Imp_I.
    eapply DisjunctionE with (A := Lt (Var_trm x) (numeral n)) (B := Eqn_frm (Var_trm x) (numeral n)).
    + eapply BiconditionalE1.
      * eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact (Q8_inst (Var_trm x) (numeral n))].
      * eapply proves_insert_hyp.
    + eapply for_Imp_E with (p := Lt (Var_trm x) (numeral n)).
      * eapply proves_insert. eapply proves_insert. eapply IH. intros i LT. eapply INSTANCES. lia.
      * eapply proves_insert_hyp.
    + eapply proves_alpha_proves with (p := subst_frm (one_subst x (Var_trm x)) p).
      * eapply EquationE with (t1 := numeral n).
        { eapply proves_symmetry. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert. eapply INSTANCES. lia. }
      * eapply subst_nil_frm. intros z FREE. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (z = x)) as [EQ | NE].
        { subst z. reflexivity. }
        { reflexivity. }
Qed.

(** * Δ₀ formulae *)

Inductive Delta0 : frm L_arith -> Prop :=
  | Delta0_Rel (R : arith_relation_symbols) (ts : trms L_arith 2)
    : Delta0 (@Rel_frm L_arith R ts)
  | Delta0_Eqn (t : trm L_arith) (t' : trm L_arith)
    : Delta0 (Eqn_frm t t')
  | Delta0_Neg (p : frm L_arith)
    (DELTA0 : Delta0 p)
    : Delta0 (Neg_frm p)
  | Delta0_Imp (p : frm L_arith) (p' : frm L_arith)
    (DELTA0 : Delta0 p)
    (DELTA0' : Delta0 p')
    : Delta0 (Imp_frm p p')
  | Delta0_All (y : ivar) (t : trm L_arith) (p : frm L_arith)
    (NOT_FREE : is_free_in_trm y t = false)
    (DELTA0 : Delta0 p)
    : Delta0 (All_frm y (Imp_frm (Lt (Var_trm y) t) p)).

Lemma bounded_forall_dec (P : nat -> Prop) (n : nat)
  (DEC : forall i : nat, i < n -> P i \/ ~ P i)
  : (forall i : nat, i < n -> P i) \/ (exists i : nat, i < n /\ ~ P i).
Proof.
  induction n as [ | n IH].
  - left. intros i LT. lia.
  - assert (DEC' : forall i : nat, i < n -> P i \/ ~ P i).
    { intros i LT. eapply DEC. lia. }
    obtain [ALL | (i & LT & NOT)] with DEC' by IH.
    + assert (LT_n : n < S n) by lia. obtain [YES | NO] with LT_n by DEC.
      * left. intros i LT. destruct (Nat.eq_dec i n) as [EQ | NE].
        { subst i. exact YES. }
        { eapply ALL. lia. }
      * right. exists n. split; [lia | exact NO].
    + right. exists i. split; [lia | exact NOT].
Qed.

Lemma upd_env_same (y : ivar) (v : nat) (env : ivar -> nat)
  : upd_env (STRUCTURE := N_structure) y v env y = v.
Proof.
  unfold upd_env. destruct (B.decide (y = y)) as [EQ | NE].
  - reflexivity.
  - contradiction NE. reflexivity.
Qed.

Lemma interpret_bounded_All (y : ivar) (t : trm L_arith) (phi : frm L_arith) (env : ivar -> nat) (v : nat)
  (NOT_FREE : is_free_in_trm y t = false)
  : interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) (Imp_frm (Lt (Var_trm y) t) phi) <-> (v < interpret_trm N_structure env t -> interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) phi).
Proof.
  pose proof (not_free_no_effect_on_interpret_trm N_structure env t y v NOT_FREE) as EQ.
  change (interpret_trm N_structure env t = interpret_trm N_structure (upd_env (STRUCTURE := N_structure) y v env) t) in EQ.
  simpl. unfold N_rel. simpl. rewrite upd_env_same. rewrite <- EQ. reflexivity.
Qed.

Lemma Delta0_dec (phi : frm L_arith) (env : ivar -> nat)
  (DELTA0 : Delta0 phi)
  : interpret_frm N_structure env phi \/ ~ interpret_frm N_structure env phi.
Proof.
  revert env. induction DELTA0 as [R ts | t t' | phi DELTA0 IH | phi psi DELTA0 IH DELTA0' IH' | y t phi NOT_FREE DELTA0 IH]; intros env.
  - destruct R. revert ts. eapply trms_caseS. intros t ts. revert ts. eapply trms_caseS. intros t' ts. revert ts. eapply trms_case0.
    simpl. unfold N_rel. simpl. destruct (lt_dec (interpret_trm N_structure env t) (interpret_trm N_structure env t')) as [LT | GE].
    + left. exact LT.
    + right. exact GE.
  - simpl. destruct (Nat.eq_dec (interpret_trm N_structure env t) (interpret_trm N_structure env t')) as [EQ | NE].
    + left. exact EQ.
    + right. exact NE.
  - simpl. pose proof (IH env) as [YES | NO].
    + right. intros NO. contradiction NO.
    + left. exact NO.
  - simpl. pose proof (IH env) as [YES | NO].
    + pose proof (IH' env) as [YES' | NO'].
      * left. intros _. exact YES'.
      * right. intros IMP. contradiction NO'. eapply IMP. exact YES.
    + left. intros YES. contradiction NO.
  - change (interpret_frm N_structure env (All_frm y (Imp_frm (Lt (Var_trm y) t) phi))) with (forall v : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) (Imp_frm (Lt (Var_trm y) t) phi)).
    assert (DEC : forall i : nat, i < interpret_trm N_structure env t -> interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y i env) phi \/ ~ interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y i env) phi).
    { intros i LT. eapply IH. }
    obtain [ALL | (i & LT & NOT)] with DEC by bounded_forall_dec.
    + left. intros v. rewrite interpret_bounded_All by exact NOT_FREE. intros LT. eapply ALL. exact LT.
    + right. intros ALL. pose proof (ALL i) as H_i. rewrite interpret_bounded_All in H_i by exact NOT_FREE. contradiction NOT. eapply H_i. exact LT.
Qed.

(** * Σ₁-completeness of Q *)

Lemma subst_frm_cons_numeral (env : ivar -> nat) (y : ivar) (chi : ivar) (i : nat) (p : frm L_arith)
  : subst_frm (one_subst chi (numeral i)) (subst_frm (cons_subst y (Var_trm chi) (numeral_subst env)) p) = subst_frm (numeral_subst (upd_env (STRUCTURE := N_structure) y i env)) p.
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same.
  intros z FREE. unfold subst_compose, cons_subst, numeral_subst, upd_env. destruct (B.decide (z = y)) as [EQ | NE].
  - rewrite subst_trm_unfold. simpl. unfold one_subst, cons_subst. destruct (B.decide (chi = chi)) as [EQ' | NE'].
    + reflexivity.
    + contradiction NE'. reflexivity.
  - eapply subst_trm_numeral.
Qed.

Lemma subst_trm_numeral_subst (s : subst L_arith) (env : ivar -> nat) (t : trm L_arith)
  : subst_trm s (subst_trm (numeral_subst env) t) = subst_trm (numeral_subst env) t.
Proof.
  rewrite <- subst_compose_trm_spec. eapply equiv_subst_in_trm_implies_subst_trm_same.
  intros z FREE. unfold subst_compose, numeral_subst. eapply subst_trm_numeral.
Qed.

Lemma subst_frm_bounded_All (s : subst L_arith) (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NOT_FREE : is_free_in_trm y t = false)
  : subst_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) p)) = All_frm (chi_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) p))) (Imp_frm (Lt (Var_trm (chi_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) p)))) (subst_trm s t)) (subst_frm (cons_subst y (Var_trm (chi_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) p)))) s) p)).
Proof.
  set (chi := chi_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) p))). simpl. fold chi. unfold Lt.
  rewrite subst_trms_unfold. rewrite subst_trms_unfold. rewrite subst_trms_unfold. rewrite subst_trm_unfold.
  simpl. unfold cons_subst at 1. destruct (B.decide (y = y)) as [EQ | NE].
  - do 5 f_equal. eapply equiv_subst_in_trm_implies_subst_trm_same. intros z FREE. unfold cons_subst. destruct (B.decide (z = y)) as [EQ' | NE'].
    + subst z. rewrite NOT_FREE in FREE. discriminate FREE.
    + reflexivity.
  - contradiction NE. reflexivity.
Qed.

Theorem Delta0_complete (phi : frm L_arith)
  (DELTA0 : Delta0 phi)
  : forall env : ivar -> nat, (interpret_frm N_structure env phi -> FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst env) phi) /\ (~ interpret_frm N_structure env phi -> FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (numeral_subst env) phi)).
Proof.
  induction DELTA0 as [R ts | t t' | phi DELTA0 IH | phi psi DELTA0 IH DELTA0' IH' | y t phi NOT_FREE DELTA0 IH]; intros env.
  - destruct R. revert ts. eapply trms_caseS. intros t ts. revert ts. eapply trms_caseS. intros t' ts. revert ts. eapply trms_case0.
    simpl. unfold N_rel. simpl. rewrite subst_trms_unfold. rewrite subst_trms_unfold. rewrite subst_trms_unfold.
    pose proof (Q_trm_eval env t) as EQ. pose proof (Q_trm_eval env t') as EQ'. split.
    + intros LT. eapply for_Imp_E with (p := Lt (numeral (interpret_trm N_structure env t)) (numeral (interpret_trm N_structure env t'))).
      * eapply Lt_cong.
        { eapply proves_symmetry. exact EQ. }
        { eapply proves_symmetry. exact EQ'. }
      * eapply Q_numeral_lt. exact LT.
    + intros GE. eapply for_Imp_E with (p := Neg_frm (Lt (numeral (interpret_trm N_structure env t)) (numeral (interpret_trm N_structure env t')))).
      * eapply for_CP1. eapply Lt_cong.
        { exact EQ. }
        { exact EQ'. }
      * eapply Q_numeral_nlt. exact GE.
  - simpl. pose proof (Q_trm_eval env t) as EQ. pose proof (Q_trm_eval env t') as EQ'. split.
    + intros EQ_v. eapply proves_transitivity with (t2 := numeral (interpret_trm N_structure env t)).
      * exact EQ.
      * rewrite EQ_v. eapply proves_symmetry. exact EQ'.
    + intros NE_v. eapply NegationI. eapply ContradictionI with (A := Eqn_frm (numeral (interpret_trm N_structure env t)) (numeral (interpret_trm N_structure env t'))).
      * eapply proves_transitivity with (t2 := subst_trm (numeral_subst env) t).
        { eapply proves_insert. eapply proves_symmetry. exact EQ. }
        { eapply proves_transitivity with (t2 := subst_trm (numeral_subst env) t').
          - eapply proves_insert_hyp.
          - eapply proves_insert. exact EQ'.
        }
      * eapply proves_insert. eapply Q_numeral_neq. unfold ne. lia.
  - simpl. pose proof (IH env) as [IH_YES IH_NO]. split.
    + intros NO. eapply IH_NO. exact NO.
    + intros NOT_NO. pose proof (Delta0_dec phi env DELTA0) as [YES | NO].
      * eapply NegationI. eapply ContradictionI with (A := subst_frm (numeral_subst env) phi).
        { eapply proves_insert. eapply IH_YES. exact YES. }
        { eapply proves_insert_hyp. }
      * contradiction NOT_NO.
  - simpl. pose proof (IH env) as [IH_YES IH_NO]. pose proof (IH' env) as [IH_YES' IH_NO']. split.
    + intros IMP. pose proof (Delta0_dec phi env DELTA0) as [YES | NO].
      * eapply for_Imp_I. eapply proves_insert. eapply IH_YES'. eapply IMP. exact YES.
      * eapply for_Imp_I. eapply ContradictionE. eapply ContradictionI with (A := subst_frm (numeral_subst env) phi).
        { eapply proves_insert_hyp. }
        { eapply proves_insert. eapply IH_NO. exact NO. }
    + intros NOT_IMP.
      assert (YES : interpret_frm N_structure env phi).
      { pose proof (Delta0_dec phi env DELTA0) as [YES | NO].
        - exact YES.
        - contradiction NOT_IMP. intros YES. contradiction NO.
      }
      assert (NO' : ~ interpret_frm N_structure env psi).
      { intros YES'. contradiction NOT_IMP. intros _. exact YES'. }
      eapply NegationI. eapply ContradictionI with (A := subst_frm (numeral_subst env) psi).
      * eapply for_Imp_E with (p := subst_frm (numeral_subst env) phi).
        { eapply proves_insert_hyp. }
        { eapply proves_insert. eapply IH_YES. exact YES. }
      * eapply proves_insert. eapply IH_NO'. exact NO'.
  - rewrite subst_frm_bounded_All by exact NOT_FREE.
    change (interpret_frm N_structure env (All_frm y (Imp_frm (Lt (Var_trm y) t) phi))) with (forall v : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) (Imp_frm (Lt (Var_trm y) t) phi)).
    set (chi := chi_frm (numeral_subst env) (All_frm y (Imp_frm (Lt (Var_trm y) t) phi))).
    set (n := interpret_trm N_structure env t).
    pose proof (Q_trm_eval env t) as EQ_t. fold n in EQ_t.
    split.
    + intros ALL. eapply for_All_I; [eapply Q_is_not_free | ].
      eapply for_compose with (q := Lt (Var_trm chi) (numeral n)).
      * eapply Q_bounded_All_I; [reflexivity | ].
        intros i LT. rewrite subst_frm_cons_numeral. pose proof (IH (upd_env (STRUCTURE := N_structure) y i env)) as [IH_YES _]. eapply IH_YES.
        pose proof (ALL i) as H_i. rewrite interpret_bounded_All in H_i by exact NOT_FREE. eapply H_i. exact LT.
      * eapply Lt_cong.
        { eapply EquationI. }
        { exact EQ_t. }
    + intros NOT_ALL.
      assert (DEC : forall i : nat, i < n -> interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y i env) phi \/ ~ interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y i env) phi).
      { intros i LT. eapply Delta0_dec. exact DELTA0. }
      obtain [ALL | (i & LT & NOT)] with DEC by bounded_forall_dec.
      * contradiction NOT_ALL. intros v. rewrite interpret_bounded_All by exact NOT_FREE. intros LT. eapply ALL. exact LT.
      * eapply NegationI. eapply ContradictionI with (A := subst_frm (numeral_subst (upd_env (STRUCTURE := N_structure) y i env)) phi).
        { pose proof (for_All_E chi (numeral i) _ _ (proves_insert_hyp (FolTheory.ofTheory Q) (All_frm chi (Imp_frm (Lt (Var_trm chi) (subst_trm (numeral_subst env) t)) (subst_frm (cons_subst y (Var_trm chi) (numeral_subst env)) phi))))) as INST.
          simpl in INST. rewrite subst_frm_cons_numeral in INST.
          rewrite subst_trms_unfold in INST. rewrite subst_trms_unfold in INST. rewrite subst_trms_unfold in INST.
          rewrite subst_trm_unfold with (t := Var_trm chi) in INST. simpl in INST.
          rewrite subst_trm_numeral_subst in INST. unfold one_subst, cons_subst in INST.
          destruct (B.decide (chi = chi)) as [EQ | NE]; [ | contradiction (NE eq_refl)].
          eapply for_Imp_E; [exact INST | ]. eapply for_Imp_E with (p := Lt (numeral i) (numeral n)).
          - eapply Lt_cong.
            + eapply EquationI.
            + eapply proves_insert. eapply proves_symmetry. exact EQ_t.
          - eapply proves_insert. eapply Q_numeral_lt. exact LT.
        }
        { pose proof (IH (upd_env (STRUCTURE := N_structure) y i env)) as [_ IH_NO]. eapply proves_insert. eapply IH_NO. exact NOT. }
Qed.

Corollary Sigma1_complete (y : ivar) (phi : frm L_arith) (env : ivar -> nat) (v : nat)
  (DELTA0 : Delta0 phi)
  (TRUE : interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) phi)
  : FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst env) (Exs_frm y phi).
Proof.
  change (subst_frm (numeral_subst env) (Exs_frm y phi)) with (Exs_frm (chi_frm (numeral_subst env) (All_frm y (Neg_frm phi))) (subst_frm (cons_subst y (Var_trm (chi_frm (numeral_subst env) (All_frm y (Neg_frm phi)))) (numeral_subst env)) phi)).
  eapply ExistentialI with (t := numeral v). rewrite subst_frm_cons_numeral.
  pose proof (Delta0_complete phi DELTA0 (upd_env (STRUCTURE := N_structure) y v env)) as [COMPLETE _]. eapply COMPLETE. exact TRUE.
Qed.

(** ** Representability of μ-recursive functions (formerly [MuRec2.v]) *)

(** * Bounded quantifiers *)

Definition Le (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  Lt t (Succ t').

Definition bounded_All (y : ivar) (t : trm L_arith) (p : frm L_arith) : frm L_arith :=
  All_frm y (Imp_frm (Lt (Var_trm y) t) p).

Definition bounded_Exs (y : ivar) (t : trm L_arith) (p : frm L_arith) : frm L_arith :=
  Neg_frm (All_frm y (Imp_frm (Lt (Var_trm y) t) (Neg_frm p))).

Corollary Delta0_Con (p : frm L_arith) (p' : frm L_arith)
  (DELTA0 : Delta0 p)
  (DELTA0' : Delta0 p')
  : Delta0 (Con_frm p p').
Proof.
  unfold Con_frm. econs. econs; [exact DELTA0 | ]. econs. exact DELTA0'.
Qed.

Lemma bounded_All_fresh (y : ivar) (z : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH : z <> y -> is_free_in_trm z t = false /\ is_free_in_frm z p = false)
  : is_free_in_frm z (bounded_All y t p) = false.
Proof.
  unfold bounded_All, Lt. simpl. destruct (Nat.eq_dec z y) as [EQ | NE].
  - subst z. rewrite Nat.eqb_refl. eapply andb_false_r.
  - obtain [FT FP] with NE by FRESH. rewrite FP.
    rewrite is_free_in_trms_unfold, is_free_in_trms_unfold, is_free_in_trms_unfold.
    rewrite is_free_in_trm_unfold. assert (EQ : (y =? z) = false).
    { rewrite Nat.eqb_neq. lia. }
    rewrite EQ, FT. reflexivity.
Qed.

Corollary Delta0_Lt (t : trm L_arith) (t' : trm L_arith)
  : Delta0 (Lt t t').
Proof.
  unfold Lt. econs.
Qed.

Corollary Delta0_Le (t : trm L_arith) (t' : trm L_arith)
  : Delta0 (Le t t').
Proof.
  unfold Le. eapply Delta0_Lt.
Qed.

Corollary Delta0_bounded_All (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NOT_FREE : is_free_in_trm y t = false)
  (DELTA0 : Delta0 p)
  : Delta0 (bounded_All y t p).
Proof.
  unfold bounded_All. econs; [exact NOT_FREE | exact DELTA0].
Qed.

Corollary Delta0_bounded_Exs (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NOT_FREE : is_free_in_trm y t = false)
  (DELTA0 : Delta0 p)
  : Delta0 (bounded_Exs y t p).
Proof.
  unfold bounded_Exs. econs. econs; [exact NOT_FREE | ]. econs. exact DELTA0.
Qed.

Lemma Delta0_subst (s : subst L_arith) (p : frm L_arith)
  (DELTA0 : Delta0 p)
  : Delta0 (subst_frm s p).
Proof.
  revert s. induction DELTA0 as [R ts | t t' | p DELTA0 IH | p p' DELTA0 IH DELTA0' IH' | y t p NOT_FREE DELTA0 IH]; intros s.
  - simpl. econs.
  - simpl. econs.
  - simpl. econs. eapply IH.
  - simpl. econs; [eapply IH | eapply IH'].
  - rewrite subst_frm_bounded_All by exact NOT_FREE. econs; [ | eapply IH].
    destruct (is_free_in_trm (chi_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) p))) (subst_trm s t)) eqn: FREE; [ | reflexivity].
    rewrite <- free_in_trm_wrt_iff in FREE. destruct FREE as (z & FREE_z & FREE_chi).
    assert (FREE_z' : is_free_in_frm z (All_frm y (Imp_frm (Lt (Var_trm y) t) p)) = true).
    { rewrite is_free_in_frm_unfold. rewrite is_free_in_frm_unfold. unfold Lt. rewrite is_free_in_frm_unfold.
      rewrite is_free_in_trms_unfold. rewrite is_free_in_trms_unfold. rewrite FREE_z.
      destruct (z =? y) eqn: EQ.
      - rewrite Nat.eqb_eq in EQ. subst z. rewrite NOT_FREE in FREE_z. discriminate FREE_z.
      - simpl. rewrite orb_true_r. reflexivity.
    }
    pose proof (chi_frm_not_free s (All_frm y (Imp_frm (Lt (Var_trm y) t) p)) z FREE_z') as NOT_FREE'.
    rewrite NOT_FREE' in FREE_chi. discriminate FREE_chi.
Qed.

(** * Semantics of the connectives in the standard structure *)

Corollary interpret_Con (phi : frm L_arith) (psi : frm L_arith) (env : ivar -> nat)
  (DELTA0 : Delta0 phi)
  (DELTA0' : Delta0 psi)
  : interpret_frm N_structure env (Con_frm phi psi) <-> (interpret_frm N_structure env phi /\ interpret_frm N_structure env psi).
Proof.
  unfold Con_frm. simpl. pose proof (Delta0_dec phi env DELTA0) as [YES | NO]; pose proof (Delta0_dec psi env DELTA0') as [YES' | NO']; tauto.
Qed.

Corollary interpret_Lt (t : trm L_arith) (t' : trm L_arith) (env : ivar -> nat)
  : interpret_frm N_structure env (Lt t t') <-> interpret_trm N_structure env t < interpret_trm N_structure env t'.
Proof.
  simpl. unfold N_rel. simpl. reflexivity.
Qed.

Corollary interpret_Le (t : trm L_arith) (t' : trm L_arith) (env : ivar -> nat)
  : interpret_frm N_structure env (Le t t') <-> interpret_trm N_structure env t <= interpret_trm N_structure env t'.
Proof.
  unfold Le. rewrite interpret_Lt. simpl. lia.
Qed.

Corollary interpret_Eqn (t : trm L_arith) (t' : trm L_arith) (env : ivar -> nat)
  : interpret_frm N_structure env (Eqn_frm t t') <-> interpret_trm N_structure env t = interpret_trm N_structure env t'.
Proof.
  simpl. reflexivity.
Qed.

Lemma interpret_bounded_All' (y : ivar) (t : trm L_arith) (phi : frm L_arith) (env : ivar -> nat)
  (NOT_FREE : is_free_in_trm y t = false)
  : interpret_frm N_structure env (bounded_All y t phi) <-> (forall v : nat, v < interpret_trm N_structure env t -> interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) phi).
Proof.
  unfold bounded_All.
  change (interpret_frm N_structure env (All_frm y (Imp_frm (Lt (Var_trm y) t) phi))) with (forall v : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) (Imp_frm (Lt (Var_trm y) t) phi)).
  split.
  - intros ALL v LT. pose proof (ALL v) as H_v. rewrite interpret_bounded_All in H_v by exact NOT_FREE. exact (H_v LT).
  - intros ALL v. rewrite interpret_bounded_All by exact NOT_FREE. intros LT. exact (ALL v LT).
Qed.

Lemma interpret_bounded_Exs (y : ivar) (t : trm L_arith) (phi : frm L_arith) (env : ivar -> nat)
  (NOT_FREE : is_free_in_trm y t = false)
  (DELTA0 : Delta0 phi)
  : interpret_frm N_structure env (bounded_Exs y t phi) <-> (exists v : nat, v < interpret_trm N_structure env t /\ interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) phi).
Proof.
  unfold bounded_Exs.
  change (interpret_frm N_structure env (Neg_frm (All_frm y (Imp_frm (Lt (Var_trm y) t) (Neg_frm phi))))) with (~ forall v : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) (Imp_frm (Lt (Var_trm y) t) (Neg_frm phi))).
  split.
  - intros NOT_ALL.
    assert (DEC : forall i : nat, i < interpret_trm N_structure env t -> ~ interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y i env) phi \/ ~ ~ interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y i env) phi).
    { intros i LT. pose proof (Delta0_dec phi (upd_env (STRUCTURE := N_structure) y i env) DELTA0) as [YES | NO].
      - right. intros NO. contradiction NO.
      - left. exact NO.
    }
    obtain [ALL | (i & LT & NOTNOT)] with DEC by bounded_forall_dec.
    + contradiction NOT_ALL. intros v. rewrite interpret_bounded_All by exact NOT_FREE. intros LT. exact (ALL v LT).
    + exists i. split; [exact LT | ]. pose proof (Delta0_dec phi (upd_env (STRUCTURE := N_structure) y i env) DELTA0) as [YES | NO].
      * exact YES.
      * contradiction NOTNOT.
  - intros (v & LT & YES) ALL. pose proof (ALL v) as H_v. rewrite interpret_bounded_All in H_v by exact NOT_FREE. exact (H_v LT YES).
Qed.

(** * Relocating formulae by substitution *)

Definition list_subst (ts : list (trm L_arith)) : subst L_arith :=
  fun z : ivar => nth z ts (Var_trm z).

Corollary interpret_subst (s : subst L_arith) (phi : frm L_arith) (env : ivar -> nat)
  : interpret_frm N_structure env (subst_frm s phi) <-> interpret_frm N_structure (fun z : ivar => interpret_trm N_structure env (s z)) phi.
Proof.
  symmetry. exact (substitution_lemma_frm N_structure env s phi).
Qed.

Definition vars (from : nat) (count : nat) : list (trm L_arith) :=
  map Var_trm (seq from count).

Corollary interpret_Var (env : ivar -> nat) (z : ivar)
  : interpret_trm N_structure env (Var_trm z) = env z.
Proof.
  reflexivity.
Qed.

Corollary interpret_Zero (env : ivar -> nat)
  : interpret_trm N_structure env Zero = 0.
Proof.
  reflexivity.
Qed.

Corollary interpret_Succ (env : ivar -> nat) (t : trm L_arith)
  : interpret_trm N_structure env (Succ t) = S (interpret_trm N_structure env t).
Proof.
  reflexivity.
Qed.

Corollary interpret_Plus (env : ivar -> nat) (t : trm L_arith) (t' : trm L_arith)
  : interpret_trm N_structure env (Plus t t') = interpret_trm N_structure env t + interpret_trm N_structure env t'.
Proof.
  reflexivity.
Qed.

Corollary interpret_Mult (env : ivar -> nat) (t : trm L_arith) (t' : trm L_arith)
  : interpret_trm N_structure env (Mult t t') = interpret_trm N_structure env t * interpret_trm N_structure env t'.
Proof.
  reflexivity.
Qed.

(** * Vectors from functions *)

Fixpoint vec_of_fun (k : nat) (f : nat -> nat) {struct k} : Vector.t nat k :=
  match k with
  | O => VNil
  | S k' => VCons k' (f 0) (vec_of_fun k' (fun j : nat => f (S j)))
  end.

Lemma vec_of_fun_nth (k : nat) (f : nat -> nat) (i : Fin.t k)
  : vec_of_fun k f !! i = f (Fin.evalFin i).
Proof.
  revert f. induction i as [k | k i IH]; intros f.
  - rewrite Fin.evalFin_unfold. reflexivity.
  - rewrite Fin.evalFin_unfold. simpl. eapply IH.
Qed.

Lemma vec_of_fun_ext (k : nat) (f : nat -> nat) (f' : nat -> nat)
  (EXT : forall j : nat, j < k -> f j = f' j)
  : vec_of_fun k f = vec_of_fun k f'.
Proof.
  revert f f' EXT. induction k as [ | k IH]; intros f f' EXT; simpl.
  - reflexivity.
  - rewrite EXT by lia. f_equal. eapply IH. intros j LT. eapply EXT. lia.
Qed.

(** * Updating several variables *)

Fixpoint upd_list (ys : list ivar) (vs : list nat) (env : ivar -> nat) {struct ys} : ivar -> nat :=
  match ys, vs with
  | y :: ys', v :: vs' => upd_list ys' vs' (upd_env (STRUCTURE := N_structure) y v env)
  | _, _ => env
  end.

Lemma upd_env_other (y : ivar) (v : nat) (env : ivar -> nat) (z : ivar)
  (NE : z <> y)
  : upd_env (STRUCTURE := N_structure) y v env z = env z.
Proof.
  unfold upd_env. destruct (B.decide (z = y)) as [EQ | NE'].
  - contradiction NE.
  - reflexivity.
Qed.

Lemma upd_list_other (ys : list ivar) (vs : list nat) (env : ivar -> nat) (z : ivar)
  (NOT_IN : ~ In z ys)
  : upd_list ys vs env z = env z.
Proof.
  revert vs env. induction ys as [ | y ys IH]; intros [ | v vs] env; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IH.
    + eapply upd_env_other. intros EQ. eapply NOT_IN. left. exact (eq_sym EQ).
    + intros IN. eapply NOT_IN. right. exact IN.
Qed.

Lemma upd_list_nth (ys : list ivar) (vs : list nat) (env : ivar -> nat) (j : nat)
  (NODUP : NoDup ys)
  (LT : j < length ys)
  (LEN : length vs = length ys)
  : upd_list ys vs env (nth j ys 0) = nth j vs 0.
Proof.
  revert vs env j LT LEN. induction ys as [ | y ys IH]; intros [ | v vs] env j LT LEN; simpl in *.
  - lia.
  - lia.
  - lia.
  - inv NODUP. destruct j as [ | j].
    + rewrite upd_list_other by exact H1. eapply upd_env_same.
    + eapply IH; [exact H2 | lia | lia].
Qed.

(** * Nested bounded existential quantifiers *)

Fixpoint bounded_Exs_many (ys : list ivar) (t : trm L_arith) (p : frm L_arith) {struct ys} : frm L_arith :=
  match ys with
  | [] => p
  | y :: ys' => bounded_Exs y t (bounded_Exs_many ys' t p)
  end.

Lemma Delta0_bounded_Exs_many (ys : list ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH : forall y : ivar, In y ys -> is_free_in_trm y t = false)
  (DELTA0 : Delta0 p)
  : Delta0 (bounded_Exs_many ys t p).
Proof.
  induction ys as [ | y ys IH]; simpl.
  - exact DELTA0.
  - eapply Delta0_bounded_Exs.
    + eapply FRESH. left. reflexivity.
    + eapply IH. intros y' IN. eapply FRESH. right. exact IN.
Qed.

Lemma interpret_trm_upd_not_free (y : ivar) (v : nat) (env : ivar -> nat) (t : trm L_arith)
  (NOT_FREE : is_free_in_trm y t = false)
  : interpret_trm N_structure (upd_env (STRUCTURE := N_structure) y v env) t = interpret_trm N_structure env t.
Proof.
  pose proof (not_free_no_effect_on_interpret_trm N_structure env t y v NOT_FREE) as EQ.
  change (interpret_trm N_structure env t = interpret_trm N_structure (upd_env (STRUCTURE := N_structure) y v env) t) in EQ.
  exact (eq_sym EQ).
Qed.

Lemma interpret_bounded_Exs_many (ys : list ivar) (t : trm L_arith) (phi : frm L_arith) (env : ivar -> nat)
  (FRESH : forall y : ivar, In y ys -> is_free_in_trm y t = false)
  (DELTA0 : Delta0 phi)
  : interpret_frm N_structure env (bounded_Exs_many ys t phi) <-> (exists vs : list nat, length vs = length ys /\ (forall v : nat, In v vs -> v < interpret_trm N_structure env t) /\ interpret_frm N_structure (upd_list ys vs env) phi).
Proof.
  revert env. induction ys as [ | y ys IH]; intros env.
  - split.
    + intros YES. exists []. splits; [reflexivity | | exact YES]. intros v IN. contradiction IN.
    + intros ([ | v vs] & LEN & BOUND & YES).
      * exact YES.
      * simpl in LEN. discriminate LEN.
  - assert (FRESH_y : is_free_in_trm y t = false).
    { eapply FRESH. left. reflexivity. }
    assert (FRESH_ys : forall y' : ivar, In y' ys -> is_free_in_trm y' t = false).
    { intros y' IN. eapply FRESH. right. exact IN. }
    change (bounded_Exs_many (y :: ys) t phi) with (bounded_Exs y t (bounded_Exs_many ys t phi)). rewrite interpret_bounded_Exs.
    + split.
      * intros (v & LT & YES). rewrite IH in YES by exact FRESH_ys. destruct YES as (vs & LEN & BOUND & YES).
        exists (v :: vs). splits; [exact (f_equal S LEN) | | exact YES]. intros v' [EQ | IN].
        { subst v'. exact LT. }
        { rewrite <- interpret_trm_upd_not_free with (y := y) (v := v) by exact FRESH_y. eapply BOUND. exact IN. }
      * intros ([ | v vs] & LEN & BOUND & YES).
        { simpl in LEN. discriminate LEN. }
        { exists v. split.
          - eapply BOUND. left. reflexivity.
          - rewrite IH by exact FRESH_ys. exists vs. splits; [exact (f_equal Nat.pred LEN) | | exact YES].
            intros v' IN. rewrite interpret_trm_upd_not_free by exact FRESH_y. eapply BOUND. right. exact IN.
        }
    + exact FRESH_y.
    + eapply Delta0_bounded_Exs_many; [exact FRESH_ys | exact DELTA0].
Qed.

(** * The β function as a formula *)

Definition beta_frm (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) : frm L_arith :=
  Con_frm (Lt v (Succ (Mult (Succ i) b))) (bounded_Exs q (Succ a) (Eqn_frm a (Plus (Mult (Var_trm q) (Succ (Mult (Succ i) b))) v))).

Corollary is_free_in_trm_Succ (z : ivar) (t : trm L_arith)
  : is_free_in_trm z (Succ t) = is_free_in_trm z t.
Proof.
  unfold Succ. rewrite is_free_in_trm_unfold. rewrite is_free_in_trms_unfold. rewrite is_free_in_trms_unfold. rewrite orb_false_r. reflexivity.
Qed.

Corollary is_free_in_trm_Var (z : ivar) (y : ivar)
  : is_free_in_trm z (@Var_trm L_arith y) = Nat.eqb y z.
Proof.
  rewrite is_free_in_trm_unfold. reflexivity.
Qed.

Corollary is_free_in_trm_Zero (z : ivar)
  : is_free_in_trm z Zero = false.
Proof.
  rewrite is_free_in_trm_unfold. reflexivity.
Qed.

Lemma Delta0_beta_frm (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (FRESH : is_free_in_trm q a = false)
  : Delta0 (beta_frm q a b i v).
Proof.
  unfold beta_frm. eapply Delta0_Con.
  - eapply Delta0_Lt.
  - eapply Delta0_bounded_Exs.
    + rewrite is_free_in_trm_Succ. exact FRESH.
    + econs.
Qed.

Lemma interpret_beta_frm (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) (env : ivar -> nat)
  (FRESH_a : is_free_in_trm q a = false)
  (FRESH_b : is_free_in_trm q b = false)
  (FRESH_i : is_free_in_trm q i = false)
  (FRESH_v : is_free_in_trm q v = false)
  : interpret_frm N_structure env (beta_frm q a b i v) <-> beta (interpret_trm N_structure env a) (interpret_trm N_structure env b) (interpret_trm N_structure env i) = interpret_trm N_structure env v.
Proof.
  unfold beta_frm.
  assert (FRESH_Sa : is_free_in_trm q (Succ a) = false) by now rewrite is_free_in_trm_Succ.
  assert (DELTA0_e : Delta0 (bounded_Exs q (Succ a) (Eqn_frm a (Plus (Mult (Var_trm q) (Succ (Mult (Succ i) b))) v)))).
  { eapply Delta0_bounded_Exs; [exact FRESH_Sa | econs]. }
  rewrite interpret_Con; [ | eapply Delta0_Lt | exact DELTA0_e].
  rewrite interpret_Lt. rewrite interpret_bounded_Exs; [ | exact FRESH_Sa | econs].
  rewrite interpret_Succ. rewrite interpret_Succ. rewrite interpret_Mult. rewrite interpret_Succ.
  set (m := S (S (interpret_trm N_structure env i) * interpret_trm N_structure env b)).
  set (va := interpret_trm N_structure env a). set (vv := interpret_trm N_structure env v).
  unfold beta. fold m. fold va. fold vv.
  assert (EQ_inner : forall w : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) q w env) (Eqn_frm a (Plus (Mult (Var_trm q) (Succ (Mult (Succ i) b))) v)) <-> va = w * m + vv).
  { intros w. rewrite interpret_Eqn. rewrite interpret_Plus. rewrite interpret_Mult. rewrite interpret_Var. rewrite upd_env_same.
    rewrite interpret_Succ. rewrite interpret_Mult. rewrite interpret_Succ.
    rewrite interpret_trm_upd_not_free with (t := a) by exact FRESH_a. rewrite interpret_trm_upd_not_free with (t := b) by exact FRESH_b.
    rewrite interpret_trm_upd_not_free with (t := i) by exact FRESH_i. rewrite interpret_trm_upd_not_free with (t := v) by exact FRESH_v.
    fold m. fold va. fold vv. reflexivity.
  }
  split.
  - intros (LT & w & LT_w & EQ). rewrite EQ_inner in EQ. rewrite EQ. rewrite Nat.add_comm. rewrite Nat.Div0.mod_add. eapply Nat.mod_small. exact LT.
  - intros EQ. split.
    + rewrite <- EQ. eapply Nat.mod_upper_bound. unfold m. lia.
    + exists (va / m). split.
      * assert (LE : va / m <= va).
        { eapply Nat.Div0.div_le_upper_bound. unfold m. nia. }
        lia.
      * rewrite EQ_inner. rewrite <- EQ. rewrite Nat.mul_comm. eapply Nat.Div0.div_mod.
Qed.

(** * Certificate formulae for μ-recursive programs *)

Definition reloc_frm (q : frm L_arith) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith) : frm L_arith :=
  subst_frm (list_subst (ins ++ [out; bnd])) q.

Fixpoint cert_frm {k : nat} (p : MuRec k) {struct p} : frm L_arith :=
  match p with
  | MR_succ => Con_frm (Le (Var_trm 1) (Var_trm 2)) (Eqn_frm (Var_trm 1) (Succ (Var_trm 0)))
  | MR_zero => Con_frm (Le (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) Zero)
  | @MR_proj k i => Con_frm (Le (Var_trm k) (Var_trm (S k))) (Eqn_frm (Var_trm k) (Var_trm (Fin.evalFin i)))
  | @MR_compose k m g h =>
    Con_frm (Le (Var_trm k) (Var_trm (S k))) (bounded_Exs_many (seq (k + 2) (2 * m + 1)) (Succ (Var_trm (S k))) (Con_frm (certs_frm g (k + 2) (k + 2 + m)) (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))))
  | @MR_primRec k g h =>
    Con_frm (Le (Var_trm (S k)) (Var_trm (S (S k)))) (bounded_Exs (k + 3) (Succ (Var_trm (S (S k)))) (bounded_Exs (k + 4) (Succ (Var_trm (S (S k)))) (Con_frm (Con_frm (bounded_Exs (k + 6) (Succ (Var_trm (S (S k)))) (bounded_Exs (k + 7) (Succ (Var_trm (S (S k)))) (Con_frm (beta_frm (k + 9) (Var_trm (k + 3)) (Var_trm (k + 4)) Zero (Var_trm (k + 7))) (reloc_frm (cert_frm g) (vars 1 k) (Var_trm (k + 7)) (Var_trm (k + 6)))))) (bounded_All (k + 5) (Var_trm 0) (bounded_Exs (k + 6) (Succ (Var_trm (S (S k)))) (bounded_Exs (k + 7) (Succ (Var_trm (S (S k)))) (bounded_Exs (k + 8) (Succ (Var_trm (S (S k)))) (Con_frm (Con_frm (beta_frm (k + 9) (Var_trm (k + 3)) (Var_trm (k + 4)) (Var_trm (k + 5)) (Var_trm (k + 7))) (beta_frm (k + 9) (Var_trm (k + 3)) (Var_trm (k + 4)) (Succ (Var_trm (k + 5))) (Var_trm (k + 8)))) (reloc_frm (cert_frm h) (Var_trm (k + 5) :: Var_trm (k + 7) :: vars 1 k) (Var_trm (k + 8)) (Var_trm (k + 6))))))))) (beta_frm (k + 9) (Var_trm (k + 3)) (Var_trm (k + 4)) (Var_trm 0) (Var_trm (S k))))))
  | @MR_mu k g =>
    Con_frm (Le (Var_trm k) (Var_trm (S k))) (Con_frm (bounded_Exs (k + 2) (Succ (Var_trm (S k))) (reloc_frm (cert_frm g) (Var_trm k :: vars 0 k) Zero (Var_trm (k + 2)))) (bounded_All (k + 3) (Var_trm k) (bounded_Exs (k + 4) (Succ (Var_trm (S k))) (bounded_Exs (k + 5) (Succ (Var_trm (S k))) (Con_frm (Lt Zero (Var_trm (k + 5))) (reloc_frm (cert_frm g) (Var_trm (k + 3) :: vars 0 k) (Var_trm (k + 5)) (Var_trm (k + 4))))))))
  end
with certs_frm {k : nat} {m : nat} (gs : MuRecs k m) (off : nat) (off' : nat) {struct gs} : frm L_arith :=
  match gs with
  | MRs_nil => Eqn_frm Zero Zero
  | MRs_cons f fs => Con_frm (reloc_frm (cert_frm f) (vars 0 k) (Var_trm off) (Var_trm off')) (certs_frm fs (S off) (S off'))
  end.

Corollary is_free_in_trm_Succ_Var (z : ivar) (y : ivar)
  (NE : z <> y)
  : is_free_in_trm z (Succ (Var_trm y)) = false.
Proof.
  rewrite is_free_in_trm_Succ. rewrite is_free_in_trm_Var. rewrite Nat.eqb_neq. lia.
Qed.

Corollary is_free_in_trm_Var' (z : ivar) (y : ivar)
  (NE : z <> y)
  : is_free_in_trm z (@Var_trm L_arith y) = false.
Proof.
  rewrite is_free_in_trm_Var. rewrite Nat.eqb_neq. lia.
Qed.

Corollary Delta0_reloc_frm (q : frm L_arith) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith)
  (DELTA0 : Delta0 q)
  : Delta0 (reloc_frm q ins out bnd).
Proof.
  unfold reloc_frm. eapply Delta0_subst. exact DELTA0.
Qed.

Corollary Delta0_bounded_Exs_Succ_Var (y : ivar) (s : ivar) (p : frm L_arith)
  (NE : y <> s)
  (DELTA0 : Delta0 p)
  : Delta0 (bounded_Exs y (Succ (Var_trm s)) p).
Proof.
  eapply Delta0_bounded_Exs; [exact (is_free_in_trm_Succ_Var y s NE) | exact DELTA0].
Qed.

Corollary Delta0_bounded_All_Var (y : ivar) (s : ivar) (p : frm L_arith)
  (NE : y <> s)
  (DELTA0 : Delta0 p)
  : Delta0 (bounded_All y (Var_trm s) p).
Proof.
  eapply Delta0_bounded_All; [exact (is_free_in_trm_Var' y s NE) | exact DELTA0].
Qed.

Corollary Delta0_beta_frm_Var (q : ivar) (x : ivar) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (NE : q <> x)
  : Delta0 (beta_frm q (Var_trm x) b i v).
Proof.
  eapply Delta0_beta_frm. exact (is_free_in_trm_Var' q x NE).
Qed.

Fixpoint Delta0_cert_frm (k : nat) (p : MuRec k) {struct p}
  : Delta0 (cert_frm p)
with Delta0_certs_frm (k : nat) (m : nat) (gs : MuRecs k m) (off : nat) (off' : nat) {struct gs}
  : Delta0 (certs_frm gs off off').
Proof.
  - destruct p as [ | | k i | k m g h | k g h | k g]; simpl.
    + eapply Delta0_Con; [eapply Delta0_Le | econs].
    + eapply Delta0_Con; [eapply Delta0_Le | econs].
    + eapply Delta0_Con; [eapply Delta0_Le | econs].
    + eapply Delta0_Con; [eapply Delta0_Le | ]. eapply Delta0_bounded_Exs_many.
      * intros y IN. rewrite in_seq in IN. eapply is_free_in_trm_Succ_Var. lia.
      * eapply Delta0_Con; [eapply Delta0_certs_frm | ]. eapply Delta0_reloc_frm. eapply Delta0_cert_frm.
    + eapply Delta0_Con; [eapply Delta0_Le | ].
      eapply Delta0_bounded_Exs_Succ_Var; [lia | ]. eapply Delta0_bounded_Exs_Succ_Var; [lia | ].
      eapply Delta0_Con; [eapply Delta0_Con | ].
      * eapply Delta0_bounded_Exs_Succ_Var; [lia | ]. eapply Delta0_bounded_Exs_Succ_Var; [lia | ].
        eapply Delta0_Con.
        { eapply Delta0_beta_frm_Var. lia. }
        { eapply Delta0_reloc_frm. eapply Delta0_cert_frm. }
      * eapply Delta0_bounded_All_Var; [lia | ].
        eapply Delta0_bounded_Exs_Succ_Var; [lia | ]. eapply Delta0_bounded_Exs_Succ_Var; [lia | ]. eapply Delta0_bounded_Exs_Succ_Var; [lia | ].
        eapply Delta0_Con; [eapply Delta0_Con | ].
        { eapply Delta0_beta_frm_Var. lia. }
        { eapply Delta0_beta_frm_Var. lia. }
        { eapply Delta0_reloc_frm. eapply Delta0_cert_frm. }
      * eapply Delta0_beta_frm_Var. lia.
    + eapply Delta0_Con; [eapply Delta0_Le | ]. eapply Delta0_Con.
      * eapply Delta0_bounded_Exs_Succ_Var; [lia | ]. eapply Delta0_reloc_frm. eapply Delta0_cert_frm.
      * eapply Delta0_bounded_All_Var; [lia | ].
        eapply Delta0_bounded_Exs_Succ_Var; [lia | ]. eapply Delta0_bounded_Exs_Succ_Var; [lia | ].
        eapply Delta0_Con; [eapply Delta0_Lt | ]. eapply Delta0_reloc_frm. eapply Delta0_cert_frm.
  - destruct gs as [k | k m f fs]; simpl.
    + econs.
    + eapply Delta0_Con; [ | eapply Delta0_certs_frm]. eapply Delta0_reloc_frm. eapply Delta0_cert_frm.
Qed.

(** * Semantics of certificate formulae *)

Create HintDb delta0.

#[local] Hint Resolve Delta0_Con Delta0_Le Delta0_Lt Delta0_Eqn Delta0_Rel Delta0_reloc_frm Delta0_cert_frm Delta0_certs_frm Delta0_bounded_Exs Delta0_bounded_All Delta0_beta_frm Delta0_bounded_Exs_many : delta0.
#[local] Hint Extern 1 (is_free_in_trm _ (Succ (Var_trm _)) = false) => (eapply is_free_in_trm_Succ_Var; lia) : delta0.
#[local] Hint Extern 1 (is_free_in_trm _ (Var_trm _) = false) => (eapply is_free_in_trm_Var'; lia) : delta0.
#[local] Hint Extern 1 (is_free_in_trm _ Zero = false) => (eapply is_free_in_trm_Zero) : delta0.
#[local] Hint Extern 1 (forall y : ivar, In y (seq _ _) -> is_free_in_trm y _ = false) => (intros ? IN; rewrite in_seq in IN; eapply is_free_in_trm_Succ_Var; lia) : delta0.

Lemma interpret_bounded_Exs_Succ_Var (y : ivar) (s : ivar) (phi : frm L_arith) (env : ivar -> nat)
  (NE : y <> s)
  (DELTA0 : Delta0 phi)
  : interpret_frm N_structure env (bounded_Exs y (Succ (Var_trm s)) phi) <-> (exists v : nat, v <= env s /\ interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) phi).
Proof.
  rewrite interpret_bounded_Exs; [ | exact (is_free_in_trm_Succ_Var y s NE) | exact DELTA0].
  rewrite interpret_Succ. rewrite interpret_Var. split.
  - intros (v & LT & YES). exists v. split; [lia | exact YES].
  - intros (v & LE & YES). exists v. split; [lia | exact YES].
Qed.

Corollary interpret_bounded_All_Var (y : ivar) (s : ivar) (phi : frm L_arith) (env : ivar -> nat)
  (NE : y <> s)
  : interpret_frm N_structure env (bounded_All y (Var_trm s) phi) <-> (forall v : nat, v < env s -> interpret_frm N_structure (upd_env (STRUCTURE := N_structure) y v env) phi).
Proof.
  rewrite interpret_bounded_All'; [ | exact (is_free_in_trm_Var' y s NE)]. rewrite interpret_Var. reflexivity.
Qed.

Definition reloc_env (env : ivar -> nat) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith) : ivar -> nat :=
  fun z : ivar => interpret_trm N_structure env (nth z (ins ++ [out; bnd]) (Var_trm z)).

Corollary interpret_reloc_frm (phi : frm L_arith) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith) (env : ivar -> nat)
  : interpret_frm N_structure env (reloc_frm phi ins out bnd) <-> interpret_frm N_structure (reloc_env env ins out bnd) phi.
Proof.
  unfold reloc_frm, reloc_env. rewrite interpret_subst. reflexivity.
Qed.

Corollary length_vars (a : nat) (m : nat)
  : length (vars a m) = m.
Proof.
  unfold vars. rewrite length_map. rewrite length_seq. reflexivity.
Qed.

Lemma nth_vars (a : nat) (m : nat) (z : nat) (d : trm L_arith)
  (LT : z < m)
  : nth z (vars a m) d = Var_trm (a + z).
Proof.
  unfold vars. rewrite nth_indep with (d' := Var_trm 0) by now rewrite length_map, length_seq.
  rewrite map_nth. rewrite seq_nth by exact LT. reflexivity.
Qed.

Corollary reloc_env_in (env : ivar -> nat) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith) (z : nat)
  (LT : z < length ins)
  : reloc_env env ins out bnd z = interpret_trm N_structure env (nth z ins (Var_trm z)).
Proof.
  unfold reloc_env. rewrite app_nth1 by exact LT. reflexivity.
Qed.

Corollary reloc_env_out (env : ivar -> nat) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith) (m : nat)
  (LEN : length ins = m)
  : reloc_env env ins out bnd m = interpret_trm N_structure env out.
Proof.
  unfold reloc_env. rewrite app_nth2 by lia. replace (m - length ins) with 0 by lia. reflexivity.
Qed.

Corollary reloc_env_bnd (env : ivar -> nat) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith) (m : nat)
  (LEN : length ins = m)
  : reloc_env env ins out bnd (S m) = interpret_trm N_structure env bnd.
Proof.
  unfold reloc_env. rewrite app_nth2 by lia. replace (S m - length ins) with 1 by lia. reflexivity.
Qed.

Corollary reloc_env_vars (env : ivar -> nat) (a : nat) (m : nat) (out : trm L_arith) (bnd : trm L_arith)
  : vec_of_fun m (reloc_env env (vars a m) out bnd) = vec_of_fun m (fun j : nat => env (a + j)).
Proof.
  eapply vec_of_fun_ext. intros j LT. rewrite reloc_env_in by now rewrite length_vars. rewrite nth_vars by exact LT. reflexivity.
Qed.

Corollary vec_of_fun_reloc_cons (m : nat) (env : ivar -> nat) (t : trm L_arith) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith)
  (LEN : length ins = m)
  : vec_of_fun (S m) (reloc_env env (t :: ins) out bnd) = VCons m (interpret_trm N_structure env t) (vec_of_fun m (reloc_env env ins out bnd)).
Proof.
  simpl. f_equal. eapply vec_of_fun_ext. intros j LT. unfold reloc_env. simpl. rewrite app_nth1 by lia. rewrite app_nth1 by lia. f_equal. eapply nth_indep. lia.
Qed.

Corollary vec_of_fun_upd (k : nat) (env : ivar -> nat) (y : ivar) (v : nat)
  (GE : k <= y)
  : vec_of_fun k (upd_env (STRUCTURE := N_structure) y v env) = vec_of_fun k env.
Proof.
  eapply vec_of_fun_ext. intros j LT. eapply upd_env_other. lia.
Qed.

Corollary vec_of_fun_upd_shift (k : nat) (env : ivar -> nat) (y : ivar) (v : nat) (a : nat)
  (GE : a + k <= y)
  : vec_of_fun k (fun j : nat => upd_env (STRUCTURE := N_structure) y v env (a + j)) = vec_of_fun k (fun j : nat => env (a + j)).
Proof.
  eapply vec_of_fun_ext. intros j LT. eapply upd_env_other. lia.
Qed.

Corollary vec_of_fun_upd_list (k : nat) (env : ivar -> nat) (ys : list ivar) (vs : list nat)
  (GE : forall y : ivar, In y ys -> k <= y)
  : vec_of_fun k (upd_list ys vs env) = vec_of_fun k env.
Proof.
  eapply vec_of_fun_ext. intros j LT. eapply upd_list_other. intros IN. obtain GE' with IN by GE. lia.
Qed.

Ltac simpl_upd_in H :=
  repeat (rewrite upd_env_same in H || rewrite upd_env_other in H by lia).

Ltac simpl_upd :=
  repeat (rewrite upd_env_same || rewrite upd_env_other by lia).

Fixpoint cert_sound (k : nat) (p : MuRec k) {struct p}
  : forall env : ivar -> nat, interpret_frm N_structure env (cert_frm p) -> MuRecSpec k p (vec_of_fun k env) (env k)
with certs_sound (k : nat) (m : nat) (gs : MuRecs k m) {struct gs}
  : forall off : nat, forall off' : nat, forall env : ivar -> nat, interpret_frm N_structure env (certs_frm gs off off') -> MuRecsSpec k m gs (vec_of_fun k env) (vec_of_fun m (fun j : nat => env (off + j))).
Proof.
  - destruct p as [ | | k i | k m g h | k g h | k g]; intros env SEM.
    + cbn [cert_frm] in SEM. rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [_ EQ].
      rewrite interpret_Eqn in EQ. rewrite interpret_Var in EQ. rewrite interpret_Succ in EQ. rewrite interpret_Var in EQ.
      simpl. rewrite EQ. eapply MR_succ_spec.
    + cbn [cert_frm] in SEM. rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [_ EQ].
      rewrite interpret_Eqn in EQ. rewrite interpret_Var in EQ. rewrite interpret_Zero in EQ.
      simpl. rewrite EQ. eapply MR_zero_spec.
    + cbn [cert_frm] in SEM. rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [_ EQ].
      rewrite interpret_Eqn in EQ. rewrite interpret_Var in EQ. rewrite interpret_Var in EQ.
      rewrite EQ. rewrite <- vec_of_fun_nth. eapply MR_proj_spec.
    + cbn [cert_frm] in SEM. rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [_ SEM].
      rewrite interpret_bounded_Exs_many in SEM by auto 40 with delta0. destruct SEM as (vs & LEN & BOUND & SEM).
      set (env' := upd_list (seq (k + 2) (2 * m + 1)) vs env) in SEM.
      rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [SEM_g SEM_h].
      obtain SPEC_g with SEM_g by certs_sound.
      rewrite interpret_reloc_frm in SEM_h. obtain SPEC_h with SEM_h by cert_sound.
      rewrite reloc_env_vars in SPEC_h. rewrite reloc_env_out in SPEC_h by eapply length_vars. rewrite interpret_Var in SPEC_h.
      assert (EQ_k : env' k = env k).
      { eapply upd_list_other. rewrite in_seq. lia. }
      assert (EQ_xs : vec_of_fun k env' = vec_of_fun k env).
      { eapply vec_of_fun_upd_list. intros y IN. rewrite in_seq in IN. lia. }
      rewrite EQ_k in SPEC_h. rewrite EQ_xs in SPEC_g.
      eapply MR_compose_spec; [exact SPEC_g | exact SPEC_h].
    + cbn [cert_frm] in SEM. rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [_ SEM].
      rewrite interpret_bounded_Exs_Succ_Var in SEM by first [lia | auto 40 with delta0]. destruct SEM as (alpha & _ & SEM).
      rewrite interpret_bounded_Exs_Succ_Var in SEM by first [lia | auto 40 with delta0]. destruct SEM as (beta' & _ & SEM).
      rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [SEM FINAL].
      rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [BASE STEP].
      rewrite interpret_beta_frm in FINAL by auto 40 with delta0. repeat rewrite interpret_Var in FINAL. simpl_upd_in FINAL.
      rewrite interpret_bounded_Exs_Succ_Var in BASE by first [lia | auto 40 with delta0]. destruct BASE as (c0 & _ & BASE).
      rewrite interpret_bounded_Exs_Succ_Var in BASE by first [lia | auto 40 with delta0]. destruct BASE as (v0 & _ & BASE).
      rewrite interpret_Con in BASE by auto 40 with delta0. destruct BASE as [BETA0 SPEC0].
      rewrite interpret_beta_frm in BETA0 by auto 40 with delta0. repeat rewrite interpret_Var in BETA0. rewrite interpret_Zero in BETA0. simpl_upd_in BETA0.
      rewrite interpret_reloc_frm in SPEC0. obtain SPEC0' with SPEC0 by cert_sound.
      rewrite reloc_env_vars in SPEC0'. rewrite reloc_env_out in SPEC0' by eapply length_vars. rewrite interpret_Var in SPEC0'. simpl_upd_in SPEC0'.
      repeat rewrite vec_of_fun_upd_shift in SPEC0' by lia.
      rewrite interpret_bounded_All_Var in STEP by lia. simpl_upd_in STEP.
      assert (ACC : forall i : nat, i <= env 0 -> MuRecSpec (S k) (MR_primRec g h) (VCons k i (vec_of_fun k (fun j : nat => env (1 + j)))) (beta alpha beta' i)).
      { intros i. induction i as [ | i IH]; intros LE.
        - rewrite BETA0. eapply MR_primRec_spec_O. exact SPEC0'.
        - assert (LT_i : i < env 0) by lia. obtain STEP_i with LT_i by STEP.
          rewrite interpret_bounded_Exs_Succ_Var in STEP_i by first [lia | auto 40 with delta0]. destruct STEP_i as (c & _ & STEP_i).
          rewrite interpret_bounded_Exs_Succ_Var in STEP_i by first [lia | auto 40 with delta0]. destruct STEP_i as (v & _ & STEP_i).
          rewrite interpret_bounded_Exs_Succ_Var in STEP_i by first [lia | auto 40 with delta0]. destruct STEP_i as (v' & _ & STEP_i).
          rewrite interpret_Con in STEP_i by auto 40 with delta0. destruct STEP_i as [BETAS SPEC_h].
          rewrite interpret_Con in BETAS by auto 40 with delta0. destruct BETAS as [BETA_i BETA_Si].
          rewrite interpret_beta_frm in BETA_i by auto 40 with delta0. repeat rewrite interpret_Var in BETA_i. simpl_upd_in BETA_i.
          rewrite interpret_beta_frm in BETA_Si by auto 40 with delta0. rewrite interpret_Succ in BETA_Si. repeat rewrite interpret_Var in BETA_Si. simpl_upd_in BETA_Si.
          rewrite interpret_reloc_frm in SPEC_h. obtain SPEC_h' with SPEC_h by cert_sound.
          rewrite vec_of_fun_reloc_cons in SPEC_h' by now rewrite !length_cons, length_vars.
          rewrite vec_of_fun_reloc_cons in SPEC_h' by eapply length_vars.
          rewrite reloc_env_vars in SPEC_h'. rewrite reloc_env_out in SPEC_h' by now rewrite !length_cons, length_vars.
          repeat rewrite interpret_Var in SPEC_h'. simpl_upd_in SPEC_h'. repeat rewrite vec_of_fun_upd_shift in SPEC_h' by lia.
          rewrite BETA_Si. eapply MR_primRec_spec_S with (accum := v).
          + rewrite <- BETA_i. eapply IH. lia.
          + exact SPEC_h'.
      }
      pose proof (le_n (env 0)) as LE0. obtain ACC' with LE0 by ACC. rewrite FINAL in ACC'. exact ACC'.
    + cbn [cert_frm] in SEM. rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [_ SEM].
      rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [ZERO MIN].
      rewrite interpret_bounded_Exs_Succ_Var in ZERO by first [lia | auto 40 with delta0]. destruct ZERO as (c & _ & ZERO).
      rewrite interpret_reloc_frm in ZERO. obtain SPEC_0 with ZERO by cert_sound.
      rewrite vec_of_fun_reloc_cons in SPEC_0 by eapply length_vars. rewrite reloc_env_vars in SPEC_0. rewrite reloc_env_out in SPEC_0 by now rewrite !length_cons, length_vars.
      rewrite interpret_Var in SPEC_0. rewrite interpret_Zero in SPEC_0. simpl_upd_in SPEC_0. rewrite vec_of_fun_upd_shift in SPEC_0 by lia.
      rewrite interpret_bounded_All_Var in MIN by lia.
      eapply MR_mu_spec.
      * exact SPEC_0.
      * intros y LT. obtain MIN_y with LT by MIN.
        rewrite interpret_bounded_Exs_Succ_Var in MIN_y by first [lia | auto 40 with delta0]. destruct MIN_y as (c' & _ & MIN_y).
        rewrite interpret_bounded_Exs_Succ_Var in MIN_y by first [lia | auto 40 with delta0]. destruct MIN_y as (v & _ & MIN_y).
        rewrite interpret_Con in MIN_y by auto 40 with delta0. destruct MIN_y as [POS SPEC_y].
        rewrite interpret_Lt in POS. rewrite interpret_Zero in POS. rewrite interpret_Var in POS. simpl_upd_in POS.
        rewrite interpret_reloc_frm in SPEC_y. obtain SPEC_y' with SPEC_y by cert_sound.
        rewrite vec_of_fun_reloc_cons in SPEC_y' by eapply length_vars. rewrite reloc_env_vars in SPEC_y'. rewrite reloc_env_out in SPEC_y' by now rewrite !length_cons, length_vars.
        repeat rewrite interpret_Var in SPEC_y'. simpl_upd_in SPEC_y'. repeat rewrite vec_of_fun_upd_shift in SPEC_y' by lia.
        exists v. split; [lia | exact SPEC_y'].
  - destruct gs as [k | k m f fs]; intros off off' env SEM.
    + eapply MRs_nil_spec.
    + cbn [certs_frm] in SEM. rewrite interpret_Con in SEM by auto 40 with delta0. destruct SEM as [SEM_f SEM_fs].
      rewrite interpret_reloc_frm in SEM_f. obtain SPEC_f with SEM_f by cert_sound.
      rewrite reloc_env_vars in SPEC_f. rewrite reloc_env_out in SPEC_f by eapply length_vars. rewrite interpret_Var in SPEC_f.
      obtain SPEC_fs with SEM_fs by certs_sound.
      change (vec_of_fun (S m) (fun j : nat => env (off + j))) with (VCons m (env (off + 0)) (vec_of_fun m (fun j : nat => env (off + S j)))).
      rewrite Nat.add_0_r. eapply MRs_cons_spec.
      * exact SPEC_f.
      * assert (EXT : forall j : nat, j < m -> env (off + S j) = env (S off + j)).
        { intros j LT. f_equal. lia. }
        rewrite vec_of_fun_ext with (f := fun j : nat => env (off + S j)) (f' := fun j : nat => env (S off + j)) by exact EXT. exact SPEC_fs.
Qed.

(** * Completeness of certificate formulae *)

Lemma bounded_choice (P : nat -> nat -> Prop) (n : nat)
  (MONO : forall i : nat, forall s : nat, forall s' : nat, s <= s' -> P i s -> P i s')
  (EXIST : forall i : nat, i < n -> exists s : nat, P i s)
  : exists s : nat, forall i : nat, i < n -> P i s.
Proof.
  induction n as [ | n IH].
  - exists 0. intros i LT. lia.
  - assert (EXIST' : forall i : nat, i < n -> exists s : nat, P i s).
    { intros i LT. eapply EXIST. lia. }
    obtain [s IH'] with EXIST' by IH. assert (LT_n : n < S n) by lia. obtain [s' H_n] with LT_n by EXIST.
    exists (max s s'). intros i LT. destruct (Nat.eq_dec i n) as [EQ | NE].
    + subst i. eapply MONO with (s := s'); [lia | exact H_n].
    + eapply MONO with (s := s); [lia | ]. eapply IH'. lia.
Qed.

Lemma to_list_length (n : nat) (xs : Vector.t nat n)
  : length (V.to_list xs) = n.
Proof.
  induction xs as [ | n x xs IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma vec_of_fun_to_list (m : nat) (ys : Vector.t nat m)
  : vec_of_fun m (fun j : nat => nth j (V.to_list ys) 0) = ys.
Proof.
  induction ys as [ | m y ys IH]; simpl.
  - reflexivity.
  - f_equal. exact IH.
Qed.

Lemma nth_repeat' (x : nat) (m : nat) (j : nat) (d : nat)
  (LT : j < m)
  : nth j (repeat x m) d = x.
Proof.
  revert j LT. induction m as [ | m IH]; intros [ | j] LT; simpl.
  - lia.
  - lia.
  - reflexivity.
  - eapply IH. lia.
Qed.

Corollary in_maxs_le (ns : list nat) (n : nat)
  (IN : In n ns)
  : n <= maxs ns.
Proof.
  obtain GE with IN by in_maxs_ge. lia.
Qed.

Corollary vec_of_fun_head (k : nat) (env : ivar -> nat) (a : nat) (xs : Vector.t nat k)
  (EQ : vec_of_fun (S k) env = VCons k a xs)
  : env 0 = a.
Proof.
  pose proof (f_equal (@V.head nat k) EQ) as EQ'. simpl in EQ'. exact EQ'.
Qed.

Corollary vec_of_fun_tail (k : nat) (env : ivar -> nat) (a : nat) (xs : Vector.t nat k)
  (EQ : vec_of_fun (S k) env = VCons k a xs)
  : vec_of_fun k (fun j : nat => env (1 + j)) = xs.
Proof.
  pose proof (f_equal (@V.tail nat k) EQ) as EQ'. simpl in EQ'. exact EQ'.
Qed.

Lemma primRec_trace (k : nat) (g : MuRec k) (h : MuRec (S (S k))) (xs : Vector.t nat k) (a : nat) (z : nat)
  (SPEC : MuRecSpec (S k) (MR_primRec g h) (VCons k a xs) z)
  : exists accs : list nat, length accs = S a /\ nth a accs 0 = z /\ MuRecSpec k g xs (nth 0 accs 0) /\ (forall i : nat, i < a -> MuRecSpec (S (S k)) h (VCons (S k) i (VCons k (nth i accs 0) xs)) (nth (S i) accs 0)).
Proof.
  revert z SPEC. induction a as [ | a IH]; intros z SPEC; rewrite <- MuRecGraph_correct in SPEC; simpl in SPEC; unfold V.tail, V.head in SPEC; simpl in SPEC.
  - exists [z]. splits; [reflexivity | reflexivity | | ].
    + rewrite MuRecGraph_correct in SPEC. exact SPEC.
    + intros i LT. lia.
  - destruct SPEC as (y & ACC & STEP).
    assert (SPEC_a : MuRecSpec (S k) (MR_primRec g h) (VCons k a xs) y).
    { rewrite <- MuRecGraph_correct. simpl. unfold V.tail, V.head. simpl. exact ACC. }
    obtain (accs & LEN & LAST & BASE & STEPS) with SPEC_a by IH.
    assert (LEN' : length (accs ++ [z]) = S (S a)).
    { rewrite length_app. simpl. lia. }
    exists (accs ++ [z]). splits; [exact LEN' | | | ].
    + rewrite app_nth2 by lia. replace (S a - length accs) with 0 by lia. reflexivity.
    + rewrite app_nth1 by lia. exact BASE.
    + intros i LT. destruct (Nat.eq_dec i a) as [EQ | NE].
      * subst i. rewrite app_nth1 by lia. rewrite app_nth2 by lia. replace (S a - length accs) with 0 by lia. simpl. rewrite LAST. rewrite MuRecGraph_correct in STEP. exact STEP.
      * rewrite app_nth1 by lia. rewrite app_nth1 by lia. eapply STEPS. lia.
Qed.

Fixpoint cert_complete (k : nat) (p : MuRec k) {struct p}
  : forall xs : Vector.t nat k, forall y : nat, MuRecSpec k p xs y -> exists s : nat, forall env : ivar -> nat, vec_of_fun k env = xs -> env k = y -> s <= env (S k) -> interpret_frm N_structure env (cert_frm p)
with certs_complete (k : nat) (m : nat) (gs : MuRecs k m) {struct gs}
  : forall xs : Vector.t nat k, forall ys : Vector.t nat m, MuRecsSpec k m gs xs ys -> exists s : nat, forall off : nat, forall off' : nat, forall env : ivar -> nat, vec_of_fun k env = xs -> vec_of_fun m (fun j : nat => env (off + j)) = ys -> (forall j : nat, j < m -> s <= env (off' + j)) -> interpret_frm N_structure env (certs_frm gs off off').
Proof.
  - destruct p as [ | | k i | k m g h | k g h | k g]; intros xs y SPEC.
    + rewrite <- MuRecGraph_correct in SPEC. simpl in SPEC. exists y. intros env EQ_xs EQ_y LE.
      cbn [cert_frm]. rewrite interpret_Con by auto 40 with delta0. split.
      * rewrite interpret_Le. repeat rewrite interpret_Var. lia.
      * rewrite interpret_Eqn. rewrite interpret_Var. rewrite interpret_Succ. rewrite interpret_Var.
        rewrite <- EQ_xs in SPEC. simpl in SPEC. lia.
    + rewrite <- MuRecGraph_correct in SPEC. simpl in SPEC. exists y. intros env EQ_xs EQ_y LE.
      cbn [cert_frm]. rewrite interpret_Con by auto 40 with delta0. split.
      * rewrite interpret_Le. repeat rewrite interpret_Var. lia.
      * rewrite interpret_Eqn. rewrite interpret_Var. rewrite interpret_Zero. lia.
    + rewrite <- MuRecGraph_correct in SPEC. simpl in SPEC. exists y. intros env EQ_xs EQ_y LE.
      cbn [cert_frm]. rewrite interpret_Con by auto 40 with delta0. split.
      * rewrite interpret_Le. repeat rewrite interpret_Var. lia.
      * rewrite interpret_Eqn. rewrite interpret_Var. rewrite interpret_Var. rewrite <- vec_of_fun_nth. rewrite EQ_xs. lia.
    + rewrite <- MuRecGraph_correct in SPEC. simpl in SPEC. destruct SPEC as (ys & SPEC_g & SPEC_h).
      rewrite MuRecsGraph_correct in SPEC_g. rewrite MuRecGraph_correct in SPEC_h.
      obtain [s_g H_g] with SPEC_g by certs_complete. obtain [s_h H_h] with SPEC_h by cert_complete.
      exists (max (max s_g s_h) (max y (maxs (V.to_list ys)))). intros env EQ_xs EQ_y LE.
      cbn [cert_frm]. rewrite interpret_Con by auto 40 with delta0. split.
      * rewrite interpret_Le. repeat rewrite interpret_Var. lia.
      * rewrite interpret_bounded_Exs_many by auto 40 with delta0.
        set (vs := V.to_list ys ++ repeat s_g m ++ [s_h]).
        pose proof (to_list_length m ys) as LEN_ys. pose proof (repeat_length s_g m) as LEN_rep.
        assert (LEN_vs : length vs = length (seq (k + 2) (2 * m + 1))).
        { unfold vs. rewrite length_seq. repeat rewrite length_app. rewrite to_list_length. rewrite repeat_length. simpl. lia. }
        assert (NTH_vs : forall j : nat, j < 2 * m + 1 -> upd_list (seq (k + 2) (2 * m + 1)) vs env (k + 2 + j) = nth j vs 0).
        { intros j LT. replace (k + 2 + j) with (nth j (seq (k + 2) (2 * m + 1)) 0) by now rewrite seq_nth.
          eapply upd_list_nth; [eapply seq_NoDup | now rewrite length_seq | exact LEN_vs].
        }
        assert (NTH_ys : forall j : nat, j < m -> nth j vs 0 = nth j (V.to_list ys) 0).
        { intros j LT. unfold vs. rewrite app_nth1 by lia. reflexivity. }
        assert (NTH_cs : forall j : nat, j < m -> nth (m + j) vs 0 = s_g).
        { intros j LT. unfold vs. rewrite app_nth2 by lia. rewrite LEN_ys. replace (m + j - m) with j by lia.
          rewrite app_nth1 by lia. eapply nth_repeat'. exact LT.
        }
        assert (NTH_c : nth (2 * m) vs 0 = s_h).
        { unfold vs. rewrite app_nth2 by lia. rewrite LEN_ys. rewrite app_nth2 by lia. rewrite LEN_rep.
          replace (2 * m - m - m) with 0 by lia. reflexivity.
        }
        assert (OTHER : forall z : ivar, z < k + 2 -> upd_list (seq (k + 2) (2 * m + 1)) vs env z = env z).
        { intros z LT. eapply upd_list_other. rewrite in_seq. lia. }
        exists vs. splits; [exact LEN_vs | | ].
        { intros v IN. rewrite interpret_Succ. rewrite interpret_Var. unfold vs in IN. repeat rewrite in_app_iff in IN. destruct IN as [IN | [IN | [IN | []]]].
          - obtain LE' with IN by in_maxs_le. lia.
          - obtain EQ_v with IN by repeat_spec. subst v. lia.
          - subst v. lia.
        }
        assert (GE_k : forall y' : ivar, In y' (seq (k + 2) (2 * m + 1)) -> k <= y').
        { intros y' IN. rewrite in_seq in IN. lia. }
        set (env' := upd_list (seq (k + 2) (2 * m + 1)) vs env).
        rewrite interpret_Con by auto 40 with delta0. split.
        { eapply H_g.
          - unfold env'. rewrite vec_of_fun_upd_list by exact GE_k. exact EQ_xs.
          - rewrite <- vec_of_fun_to_list with (ys := ys). eapply vec_of_fun_ext. intros j LT. unfold env'. rewrite NTH_vs by lia. eapply NTH_ys. exact LT.
          - intros j LT. unfold env'. replace (k + 2 + m + j) with (k + 2 + (m + j)) by lia. rewrite NTH_vs by lia. rewrite NTH_cs by exact LT. lia.
        }
        { rewrite interpret_reloc_frm. eapply H_h.
          - rewrite reloc_env_vars. rewrite <- vec_of_fun_to_list with (ys := ys). eapply vec_of_fun_ext. intros j LT. unfold env'. rewrite NTH_vs by lia. eapply NTH_ys. exact LT.
          - rewrite reloc_env_out by eapply length_vars. rewrite interpret_Var. unfold env'. rewrite OTHER by lia. exact EQ_y.
          - rewrite reloc_env_bnd by eapply length_vars. rewrite interpret_Var. unfold env'. rewrite NTH_vs by lia. rewrite NTH_c. lia.
        }
    + revert y SPEC. revert xs. introVCons a xs. intros y SPEC.
      obtain (accs & LEN & LAST & BASE & STEPS) with SPEC by primRec_trace.
      obtain [s_g H_g] with BASE by cert_complete.
      assert (EXIST : forall i : nat, i < a -> exists s : nat, forall env : ivar -> nat, vec_of_fun (S (S k)) env = VCons (S k) i (VCons k (nth i accs 0) xs) -> env (S (S k)) = nth (S i) accs 0 -> s <= env (S (S (S k))) -> interpret_frm N_structure env (cert_frm h)).
      { intros i LT. eapply cert_complete. eapply STEPS. exact LT. }
      set (P := fun i : nat => fun s : nat => forall env : ivar -> nat, vec_of_fun (S (S k)) env = VCons (S k) i (VCons k (nth i accs 0) xs) -> env (S (S k)) = nth (S i) accs 0 -> s <= env (S (S (S k))) -> interpret_frm N_structure env (cert_frm h)).
      assert (MONO : forall i : nat, forall s : nat, forall s' : nat, s <= s' -> P i s -> P i s').
      { intros i s s' LE H env EQ1 EQ2 LE'. eapply H; [exact EQ1 | exact EQ2 | lia]. }
      obtain [s_h H_h] with MONO EXIST by bounded_choice. unfold P in H_h. clear P MONO.
      pose proof (beta_lemma accs) as (alpha & beta' & BETA).
      exists (max (max alpha beta') (max (max s_g s_h) (maxs accs))). intros env EQ_xs EQ_y LE.
      obtain EQ_0 with EQ_xs by vec_of_fun_head. obtain EQ_tl with EQ_xs by vec_of_fun_tail.
      assert (ACC_LE : forall i : nat, i < S a -> nth i accs 0 <= maxs accs).
      { intros i LT. eapply in_maxs_le. eapply nth_In. lia. }
      cbn [cert_frm]. rewrite interpret_Con by auto 40 with delta0. split.
      * rewrite interpret_Le. repeat rewrite interpret_Var. assert (LT_a : a < S a) by lia. obtain LE' with LT_a by ACC_LE. lia.
      * rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists alpha. split; [lia | ].
        rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists beta'. simpl_upd. split; [lia | ].
        rewrite interpret_Con by auto 40 with delta0. split.
        { rewrite interpret_Con by auto 40 with delta0. split.
          - rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists s_g. simpl_upd. split; [lia | ].
            rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists (nth 0 accs 0). simpl_upd. assert (LT0 : 0 < S a) by lia. obtain LE0 with LT0 by ACC_LE. split; [lia | ].
            rewrite interpret_Con by auto 40 with delta0. split.
            + rewrite interpret_beta_frm by auto 40 with delta0. repeat rewrite interpret_Var. rewrite interpret_Zero. simpl_upd. eapply BETA. lia.
            + rewrite interpret_reloc_frm. eapply H_g.
              * rewrite reloc_env_vars. repeat rewrite vec_of_fun_upd_shift by lia. exact EQ_tl.
              * rewrite reloc_env_out by eapply length_vars. rewrite interpret_Var. simpl_upd. reflexivity.
              * rewrite reloc_env_bnd by eapply length_vars. rewrite interpret_Var. simpl_upd. reflexivity.
          - rewrite interpret_bounded_All_Var by lia. intros i LT. simpl_upd_in LT.
            rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists s_h. simpl_upd. split; [lia | ].
            rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists (nth i accs 0). simpl_upd. assert (LT_i : i < S a) by lia. obtain LE_i with LT_i by ACC_LE. split; [lia | ].
            rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists (nth (S i) accs 0). simpl_upd. assert (LT_Si : S i < S a) by lia. obtain LE_Si with LT_Si by ACC_LE. split; [lia | ].
            rewrite interpret_Con by auto 40 with delta0. split.
            + rewrite interpret_Con by auto 40 with delta0. split.
              * rewrite interpret_beta_frm by auto 40 with delta0. repeat rewrite interpret_Var. simpl_upd. eapply BETA. lia.
              * rewrite interpret_beta_frm by auto 40 with delta0. rewrite interpret_Succ. repeat rewrite interpret_Var. simpl_upd. eapply BETA. lia.
            + rewrite interpret_reloc_frm. eapply H_h with (i := i); [lia | | | ].
              * rewrite vec_of_fun_reloc_cons by now rewrite !length_cons, length_vars. rewrite vec_of_fun_reloc_cons by eapply length_vars.
                rewrite reloc_env_vars. repeat rewrite interpret_Var. simpl_upd. repeat rewrite vec_of_fun_upd_shift by lia. rewrite EQ_tl. reflexivity.
              * rewrite reloc_env_out by now rewrite !length_cons, length_vars. rewrite interpret_Var. simpl_upd. reflexivity.
              * rewrite reloc_env_bnd by now rewrite !length_cons, length_vars. rewrite interpret_Var. simpl_upd. reflexivity.
        }
        { rewrite interpret_beta_frm by auto 40 with delta0. repeat rewrite interpret_Var. simpl_upd. rewrite EQ_0. rewrite EQ_y. rewrite <- LAST. eapply BETA. lia. }
    + rewrite <- MuRecGraph_correct in SPEC. simpl in SPEC. destruct SPEC as [MIN ZERO].
      rewrite MuRecGraph_correct in ZERO. obtain [s_0 H_0] with ZERO by cert_complete.
      assert (EXIST : forall i : nat, i < y -> exists s : nat, exists p : nat, 0 < p /\ p <= s /\ (forall env : ivar -> nat, vec_of_fun (S k) env = VCons k i xs -> env (S k) = p -> s <= env (S (S k)) -> interpret_frm N_structure env (cert_frm g))).
      { intros i LT. obtain (p & POS & SPEC_i) with LT by MIN. rewrite MuRecGraph_correct in SPEC_i.
        obtain [s_i H_i] with SPEC_i by cert_complete. exists (max p s_i), p. splits; try lia.
        intros env EQ1 EQ2 LE. eapply H_i; [exact EQ1 | exact EQ2 | lia].
      }
      set (P := fun i : nat => fun s : nat => exists p : nat, 0 < p /\ p <= s /\ (forall env : ivar -> nat, vec_of_fun (S k) env = VCons k i xs -> env (S k) = p -> s <= env (S (S k)) -> interpret_frm N_structure env (cert_frm g))).
      assert (MONO : forall i : nat, forall s : nat, forall s' : nat, s <= s' -> P i s -> P i s').
      { intros i s s' LE (p & POS & LE_p & H). exists p. splits; [exact POS | lia | ]. intros env EQ1 EQ2 LE'. eapply H; [exact EQ1 | exact EQ2 | lia]. }
      obtain [s_min H_min] with MONO EXIST by bounded_choice. unfold P in H_min. clear P MONO.
      exists (max (max s_0 s_min) y). intros env EQ_xs EQ_y LE.
      cbn [cert_frm]. rewrite interpret_Con by auto 40 with delta0. split.
      * rewrite interpret_Le. repeat rewrite interpret_Var. lia.
      * rewrite interpret_Con by auto 40 with delta0. split.
        { rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists s_0. split; [lia | ].
          rewrite interpret_reloc_frm. eapply H_0.
          - rewrite vec_of_fun_reloc_cons by eapply length_vars. rewrite reloc_env_vars. rewrite interpret_Var. simpl_upd. rewrite vec_of_fun_upd_shift by lia.
            rewrite EQ_y. rewrite <- EQ_xs. reflexivity.
          - rewrite reloc_env_out by now rewrite !length_cons, length_vars. rewrite interpret_Zero. reflexivity.
          - rewrite reloc_env_bnd by now rewrite !length_cons, length_vars. rewrite interpret_Var. simpl_upd. reflexivity.
        }
        { rewrite interpret_bounded_All_Var by lia. intros i LT. rewrite EQ_y in LT.
          obtain (p & POS & LE_p & H_p) with LT by H_min.
          rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists s_min. simpl_upd. split; [lia | ].
          rewrite interpret_bounded_Exs_Succ_Var by first [lia | auto 40 with delta0]. exists p. simpl_upd. split; [lia | ].
          rewrite interpret_Con by auto 40 with delta0. split.
          - rewrite interpret_Lt. rewrite interpret_Zero. rewrite interpret_Var. simpl_upd. exact POS.
          - rewrite interpret_reloc_frm. eapply H_p.
            + rewrite vec_of_fun_reloc_cons by eapply length_vars. rewrite reloc_env_vars. rewrite interpret_Var. simpl_upd. repeat rewrite vec_of_fun_upd_shift by lia.
              rewrite <- EQ_xs. reflexivity.
            + rewrite reloc_env_out by now rewrite !length_cons, length_vars. rewrite interpret_Var. simpl_upd. reflexivity.
            + rewrite reloc_env_bnd by now rewrite !length_cons, length_vars. rewrite interpret_Var. simpl_upd. reflexivity.
        }
  - destruct gs as [k | k m f fs]; intros xs ys SPEC.
    + exists 0. intros off off' env EQ_xs EQ_ys BOUND. cbn [certs_frm]. rewrite interpret_Eqn. reflexivity.
    + rewrite <- MuRecsGraph_correct in SPEC. simpl in SPEC. destruct SPEC as (y0 & ys' & SPEC_f & SPEC_fs & EQ_ys'). subst ys.
      rewrite MuRecGraph_correct in SPEC_f. rewrite MuRecsGraph_correct in SPEC_fs.
      obtain [s_f H_f] with SPEC_f by cert_complete. obtain [s_fs H_fs] with SPEC_fs by certs_complete.
      exists (max s_f s_fs). intros off off' env EQ_xs EQ_ys BOUND.
      pose proof (f_equal (@V.head nat m) EQ_ys) as EQ_hd. simpl in EQ_hd. rewrite Nat.add_0_r in EQ_hd.
      pose proof (f_equal (@V.tail nat m) EQ_ys) as EQ_tl. simpl in EQ_tl.
      cbn [certs_frm]. rewrite interpret_Con by auto 40 with delta0. split.
      * rewrite interpret_reloc_frm. eapply H_f.
        { rewrite reloc_env_vars. exact EQ_xs. }
        { rewrite reloc_env_out by eapply length_vars. rewrite interpret_Var. exact EQ_hd. }
        { rewrite reloc_env_bnd by eapply length_vars. rewrite interpret_Var. assert (LT0 : 0 < S m) by lia. obtain LE with LT0 by BOUND. rewrite Nat.add_0_r in LE. lia. }
      * eapply H_fs.
        { exact EQ_xs. }
        { rewrite <- EQ_tl. eapply vec_of_fun_ext. intros j LT. f_equal. lia. }
        { intros j LT. assert (LT' : S j < S m) by lia. obtain LE with LT' by BOUND. replace (S off' + j) with (off' + S j) by lia. lia. }
Qed.

(** * Representability in Q *)

Definition unique_frm {k : nat} (p : MuRec k) : frm L_arith :=
  bounded_All (k + 2) (Succ (Var_trm (S k))) (bounded_All (k + 3) (Succ (Var_trm (k + 2))) (Imp_frm (reloc_frm (cert_frm p) (vars 0 k) (Var_trm (k + 3)) (Var_trm (k + 2))) (Eqn_frm (Var_trm (k + 3)) (Var_trm k)))).

Definition repr_frm {k : nat} (p : MuRec k) : frm L_arith :=
  Exs_frm (S k) (Con_frm (cert_frm p) (unique_frm p)).

Lemma Delta0_unique_frm (k : nat) (p : MuRec k)
  : Delta0 (unique_frm p).
Proof.
  unfold unique_frm. eapply Delta0_bounded_All; [auto with delta0 | ]. eapply Delta0_bounded_All; [auto with delta0 | ].
  econs; [ | econs]. eapply Delta0_reloc_frm. eapply Delta0_cert_frm.
Qed.

#[local] Hint Resolve Delta0_unique_frm : delta0.

Corollary subst_trm_Var (s : subst L_arith) (y : ivar)
  : subst_trm s (Var_trm y) = s y.
Proof.
  rewrite subst_trm_unfold. reflexivity.
Qed.

Corollary subst_trm_Succ (s : subst L_arith) (t : trm L_arith)
  : subst_trm s (Succ t) = Succ (subst_trm s t).
Proof.
  unfold Succ. rewrite subst_trm_unfold. rewrite subst_trms_unfold. rewrite subst_trms_unfold. reflexivity.
Qed.

Corollary subst_frm_Lt (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith)
  : subst_frm s (Lt t t') = Lt (subst_trm s t) (subst_trm s t').
Proof.
  unfold Lt. simpl. rewrite subst_trms_unfold. rewrite subst_trms_unfold. rewrite subst_trms_unfold. reflexivity.
Qed.

Corollary cons_subst_same {L : language} (y : ivar) (t : trm L) (s : subst L)
  : cons_subst y t s y = t.
Proof.
  unfold cons_subst. destruct (B.decide (y = y)) as [EQ | NE]; [reflexivity | contradiction (NE eq_refl)].
Qed.

Corollary cons_subst_other {L : language} (y : ivar) (t : trm L) (s : subst L) (z : ivar)
  (NE : z <> y)
  : cons_subst y t s z = s z.
Proof.
  unfold cons_subst. destruct (B.decide (z = y)) as [EQ | NE']; [contradiction NE | reflexivity].
Qed.

Corollary one_subst_same {L : language} (x : ivar) (t : trm L)
  : one_subst x t x = t.
Proof.
  unfold one_subst. eapply cons_subst_same.
Qed.

Lemma for_bounded_All_E (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (y : ivar) (t : trm L_arith) (P : frm L_arith) (u : trm L_arith)
  (NOT_FREE : is_free_in_trm y t = false)
  (PROVE : Gamma ⊢ subst_frm s (bounded_All y t P))
  (LT : Gamma ⊢ Lt u (subst_trm s t))
  : Gamma ⊢ subst_frm (cons_subst y u s) P.
Proof.
  unfold bounded_All in PROVE.
  change (subst_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) P))) with (All_frm (chi_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) P))) (subst_frm (cons_subst y (Var_trm (chi_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) P)))) s) (Imp_frm (Lt (Var_trm y) t) P))) in PROVE.
  pose proof (for_All_E _ u _ _ PROVE) as PROVE'. rewrite subst_frm_cons_chi in PROVE'.
  change (subst_frm (cons_subst y u s) (Imp_frm (Lt (Var_trm y) t) P)) with (Imp_frm (subst_frm (cons_subst y u s) (Lt (Var_trm y) t)) (subst_frm (cons_subst y u s) P)) in PROVE'.
  eapply for_Imp_E; [exact PROVE' | ]. rewrite subst_frm_Lt. rewrite subst_trm_Var.
  rewrite cons_subst_same.
  replace (subst_trm (cons_subst y u s) t) with (subst_trm s t); [exact LT | ].
  eapply equiv_subst_in_trm_implies_subst_trm_same. intros z FREE. unfold cons_subst. destruct (B.decide (z = y)) as [EQ | NE].
  - subst z. rewrite NOT_FREE in FREE. discriminate FREE.
  - reflexivity.
Qed.

Theorem repr_frm_true (k : nat) (p : MuRec k) (env : ivar -> nat)
  (SPEC : MuRecSpec k p (vec_of_fun k env) (env k))
  : FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst env) (repr_frm p).
Proof.
  obtain [s H_s] with SPEC by cert_complete.
  unfold repr_frm. eapply Sigma1_complete with (v := s); [auto 40 with delta0 | ].
  rewrite interpret_Con by auto 40 with delta0. split.
  - eapply H_s.
    + rewrite vec_of_fun_upd by lia. reflexivity.
    + rewrite upd_env_other by lia. reflexivity.
    + rewrite upd_env_same. reflexivity.
  - unfold unique_frm. rewrite interpret_bounded_All' by auto with delta0. intros v _.
    rewrite interpret_bounded_All' by auto with delta0. intros v' _.
    change (interpret_frm N_structure ?e (Imp_frm ?phi ?psi)) with (interpret_frm N_structure e phi -> interpret_frm N_structure e psi). intros RT.
    rewrite interpret_Eqn. repeat rewrite interpret_Var. simpl_upd.
    rewrite interpret_reloc_frm in RT. obtain SPEC' with RT by cert_sound.
    rewrite reloc_env_vars in SPEC'. rewrite reloc_env_out in SPEC' by eapply length_vars. rewrite interpret_Var in SPEC'. simpl_upd_in SPEC'.
    repeat rewrite vec_of_fun_upd_shift in SPEC' by lia. change (vec_of_fun k (fun j : nat => env (0 + j))) with (vec_of_fun k env) in SPEC'.
    eapply MuRec_isPartialFunction; [exact SPEC' | exact SPEC].
Qed.

Corollary cert_frm_Le (k : nat) (p : MuRec k)
  : exists rest : frm L_arith, cert_frm p = Con_frm (Le (Var_trm k) (Var_trm (S k))) rest.
Proof.
  destruct p; eexists; reflexivity.
Qed.

(** Free variables of the certificates are confined to the input, output,
    and certificate-bound slots. *)
Corollary bounded_Exs_fresh (y : ivar) (z : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH : z <> y -> is_free_in_trm z t = false /\ is_free_in_frm z p = false)
  : is_free_in_frm z (bounded_Exs y t p) = false.
Proof.
  change (is_free_in_frm z (bounded_All y t (Neg_frm p)) = false). eapply bounded_All_fresh. exact FRESH.
Qed.

Lemma bounded_Exs_many_fresh (ys : list ivar) (z : ivar) (t : trm L_arith) (p : frm L_arith)
  (FT : is_free_in_trm z t = false)
  (FP : ~ In z ys -> is_free_in_frm z p = false)
  : is_free_in_frm z (bounded_Exs_many ys t p) = false.
Proof.
  induction ys as [ | y ys IH].
  - eapply FP. simpl. tauto.
  - change (is_free_in_frm z (bounded_Exs y t (bounded_Exs_many ys t p)) = false).
    eapply bounded_Exs_fresh. intros NE. split; [exact FT | ].
    eapply IH. intros NOTIN. eapply FP. intros [EQ | IN]; [congruence | contradiction].
Qed.

Lemma beta_frm_fresh (q : ivar) (z : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (FA : is_free_in_trm z a = false)
  (FB : is_free_in_trm z b = false)
  (FI : is_free_in_trm z i = false)
  (FV : is_free_in_trm z v = false)
  : is_free_in_frm z (beta_frm q a b i v) = false.
Proof.
  change (is_free_in_frm z (Lt v (Succ (Mult (Succ i) b))) || is_free_in_frm z (bounded_Exs q (Succ a) (Eqn_frm a (Plus (Mult (Var_trm q) (Succ (Mult (Succ i) b))) v))) = false).
  rewrite orb_false_iff. split.
  - unfold Lt, Succ, Mult. simpl. cbn [is_free_in_trms is_free_in_trm]. rewrite FB, FI, FV. reflexivity.
  - eapply bounded_Exs_fresh. intros NE. split.
    + rewrite is_free_in_trm_Succ. exact FA.
    + unfold Plus, Mult, Succ. simpl. cbn [is_free_in_trms is_free_in_trm]. rewrite FA, FB, FI, FV.
      assert (EQ : (q =? z) = false).
      { rewrite Nat.eqb_neq. lia. }
      rewrite EQ. reflexivity.
Qed.

Lemma vars_fresh (a : nat) (k : nat) (z : ivar) (t : trm L_arith)
  (OUTSIDE : ~ (a <= z < a + k))
  (IN : In t (vars a k))
  : is_free_in_trm z t = false.
Proof.
  unfold vars in IN. rewrite in_map_iff in IN. destruct IN as (y & <- & IN).
  rewrite in_seq in IN. eapply is_free_in_trm_Var'. lia.
Qed.

Lemma reloc_frm_fresh (k : nat) (p : frm L_arith) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith) (z : ivar)
  (SCOPE : forall x : ivar, S k < x -> is_free_in_frm x p = false)
  (LEN : length ins = k)
  (FRESH : forall t : trm L_arith, In t (ins ++ [out; bnd]) -> is_free_in_trm z t = false)
  : is_free_in_frm z (reloc_frm p ins out bnd) = false.
Proof.
  unfold reloc_frm. rewrite <- frm_is_fresh_in_subst_iff. unfold frm_is_fresh_in_subst.
  rewrite forallb_forall. intros x IN. unfold compose. rewrite negb_true_iff.
  rewrite fv_is_free_in_frm in IN. assert (BOUND : x <= S k).
  { destruct (le_dec x (S k)) as [LE | GT]; [exact LE | ].
    assert (LT : S k < x) by lia. obtain FRESH' with LT by SCOPE. rewrite FRESH' in IN. discriminate IN.
  }
  unfold list_subst. eapply FRESH. eapply nth_In. rewrite length_app, LEN. simpl. lia.
Qed.

Ltac cert_frm_fresh_step :=
  first
    [ match goal with
      | |- is_free_in_frm ?z (Con_frm ?p ?p') = false =>
        change (is_free_in_frm z p || is_free_in_frm z p' = false); rewrite orb_false_iff; split
      | |- is_free_in_frm ?z (Eqn_frm ?t ?t') = false =>
        change (is_free_in_trm z t || is_free_in_trm z t' = false); rewrite orb_false_iff; split
      | |- is_free_in_frm ?z (Le ?t ?t') = false =>
        change (is_free_in_trm z t || ((is_free_in_trm z t' || false) || false) = false); rewrite !orb_false_iff; repeat split
      | |- is_free_in_frm ?z (Lt ?t ?t') = false =>
        change (is_free_in_trm z t || (is_free_in_trm z t' || false) = false); rewrite !orb_false_iff; repeat split
      | |- _ /\ _ => split
      end
    | eapply bounded_Exs_fresh; intros
    | eapply bounded_All_fresh; intros
    | eapply beta_frm_fresh
    | solve [eapply is_free_in_trm_Succ_Var; lia]
    | solve [eapply is_free_in_trm_Var'; lia]
    | eapply is_free_in_trm_Zero
    | reflexivity ].

Fixpoint cert_frm_fresh (k : nat) (p : MuRec k) (z : ivar) (GT : S k < z) {struct p}
  : is_free_in_frm z (cert_frm p) = false
with certs_frm_fresh (k : nat) (m : nat) (ps : MuRecs k m) (off : nat) (off' : nat) (z : ivar) (INS : k <= z) (OUT : ~ (off <= z < off + m)) (BND : ~ (off' <= z < off' + m)) {struct ps}
  : is_free_in_frm z (certs_frm ps off off') = false.
Proof.
  - destruct p as [ | | k i | k m ps p | k p p' | k p]; cbn [cert_frm].
    + repeat cert_frm_fresh_step.
    + repeat cert_frm_fresh_step.
    + pose proof (Fin.Fin_evalFin_lt i) as LT. repeat cert_frm_fresh_step.
    + repeat cert_frm_fresh_step. eapply bounded_Exs_many_fresh.
      * eapply is_free_in_trm_Succ_Var. lia.
      * intros NOTIN. rewrite in_seq in NOTIN. repeat cert_frm_fresh_step.
        { eapply certs_frm_fresh; lia. }
        { eapply reloc_frm_fresh.
          - intros x LT. eapply cert_frm_fresh. exact LT.
          - eapply length_vars.
          - intros t IN. rewrite in_app_iff in IN. destruct IN as [IN | [EQ | [EQ | IN]]].
            + eapply vars_fresh; [ | exact IN]. lia.
            + subst t. eapply is_free_in_trm_Var'. lia.
            + subst t. eapply is_free_in_trm_Var'. lia.
            + contradiction IN.
        }
    + repeat cert_frm_fresh_step.
      * eapply reloc_frm_fresh.
        { intros x LT. eapply cert_frm_fresh. exact LT. }
        { eapply length_vars. }
        { intros t IN. rewrite in_app_iff in IN. destruct IN as [IN | [EQ | [EQ | IN]]].
          - eapply vars_fresh; [ | exact IN]. lia.
          - subst t. eapply is_free_in_trm_Var'. lia.
          - subst t. eapply is_free_in_trm_Var'. lia.
          - contradiction IN.
        }
      * eapply reloc_frm_fresh.
        { intros x LT. eapply cert_frm_fresh. exact LT. }
        { simpl. rewrite length_vars. reflexivity. }
        { intros t IN. rewrite in_app_iff in IN. destruct IN as [[EQ | [EQ | IN]] | [EQ | [EQ | IN]]].
          - subst t. eapply is_free_in_trm_Var'. lia.
          - subst t. eapply is_free_in_trm_Var'. lia.
          - eapply vars_fresh; [ | exact IN]. lia.
          - subst t. eapply is_free_in_trm_Var'. lia.
          - subst t. eapply is_free_in_trm_Var'. lia.
          - contradiction IN.
        }
    + repeat cert_frm_fresh_step.
      * eapply reloc_frm_fresh.
        { intros x LT. eapply cert_frm_fresh. exact LT. }
        { simpl. rewrite length_vars. reflexivity. }
        { intros t IN. rewrite in_app_iff in IN. destruct IN as [[EQ | IN] | [EQ | [EQ | IN]]].
          - subst t. eapply is_free_in_trm_Var'. lia.
          - eapply vars_fresh; [ | exact IN]. lia.
          - subst t. eapply is_free_in_trm_Zero.
          - subst t. eapply is_free_in_trm_Var'. lia.
          - contradiction IN.
        }
      * eapply reloc_frm_fresh.
        { intros x LT. eapply cert_frm_fresh. exact LT. }
        { simpl. rewrite length_vars. reflexivity. }
        { intros t IN. rewrite in_app_iff in IN. destruct IN as [[EQ | IN] | [EQ | [EQ | IN]]].
          - subst t. eapply is_free_in_trm_Var'. lia.
          - eapply vars_fresh; [ | exact IN]. lia.
          - subst t. eapply is_free_in_trm_Var'. lia.
          - subst t. eapply is_free_in_trm_Var'. lia.
          - contradiction IN.
        }
  - destruct ps as [k | k m p ps]; cbn [certs_frm]; repeat cert_frm_fresh_step.
    + eapply reloc_frm_fresh.
      * intros x LT. eapply cert_frm_fresh. exact LT.
      * eapply length_vars.
      * intros t IN. rewrite in_app_iff in IN. destruct IN as [IN | [EQ | [EQ | IN]]].
        { eapply vars_fresh; [ | exact IN]. lia. }
        { subst t. eapply is_free_in_trm_Var'. lia. }
        { subst t. eapply is_free_in_trm_Var'. lia. }
        { contradiction IN. }
    + eapply certs_frm_fresh; lia.
Qed.

Lemma cert_frm_free (k : nat) (p : MuRec k) (z : ivar)
  (FREE : is_free_in_frm z (cert_frm p) = true)
  : z <= S k.
Proof.
  destruct (le_dec z (S k)) as [LE | GT]; [exact LE | ].
  assert (LT : S k < z) by lia. pose proof (cert_frm_fresh k p z LT) as FRESH.
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma cert_frm_bound_proves (k : nat) (p : MuRec k) (Gamma : ensemble (frm L_arith)) (s : subst L_arith)
  (CERT : Gamma ⊢ subst_frm s (cert_frm p))
  : Gamma ⊢ Le (s k) (s (S k)).
Proof.
  pose proof (cert_frm_Le k p) as [rest EQ]. rewrite EQ in CERT.
  change (Gamma ⊢ Con_frm (subst_frm s (Le (Var_trm k) (Var_trm (S k)))) (subst_frm s rest)) in CERT.
  obtain BOUND with CERT by ConjunctionE1. unfold Le in BOUND |- *.
  rewrite subst_frm_Lt, subst_trm_Succ in BOUND. repeat rewrite subst_trm_Var in BOUND. exact BOUND.
Qed.

Lemma unique_frm_value (k : nat) (p : MuRec k) (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (s' : subst L_arith)
  (SAME : forall z : ivar, z < k -> s z = s' z)
  (BOUND : Gamma ⊢ Le (s' (S k)) (s (S k)))
  (CERT : Gamma ⊢ subst_frm s' (cert_frm p))
  (UNIQUE : Gamma ⊢ subst_frm s (unique_frm p))
  : Gamma ⊢ Eqn_frm (s' k) (s k).
Proof.
  assert (FRESH : is_free_in_trm (k + 2) (Succ (Var_trm (S k))) = false) by auto with delta0.
  assert (FRESH' : is_free_in_trm (k + 3) (Succ (Var_trm (k + 2))) = false) by auto with delta0.
  unfold unique_frm in UNIQUE.
  pose proof (for_bounded_All_E Gamma s (k + 2) (Succ (Var_trm (S k))) _ (s' (S k)) FRESH UNIQUE) as ALL.
  rewrite subst_trm_Succ, subst_trm_Var in ALL. obtain ALL' with BOUND by ALL.
  pose proof (for_bounded_All_E Gamma _ (k + 3) (Succ (Var_trm (k + 2))) _ (s' k) FRESH' ALL') as IMP.
  rewrite subst_trm_Succ, subst_trm_Var, cons_subst_same in IMP.
  obtain BOUND' with CERT by cert_frm_bound_proves. obtain IMP' with BOUND' by IMP.
  set (s'' := cons_subst (k + 3) (s' k) (cons_subst (k + 2) (s' (S k)) s)) in IMP'.
  change (Gamma ⊢ Imp_frm (subst_frm s'' (reloc_frm (cert_frm p) (vars 0 k) (Var_trm (k + 3)) (Var_trm (k + 2)))) (Eqn_frm (s'' (k + 3)) (s'' k))) in IMP'.
  assert (EQ : subst_frm s'' (reloc_frm (cert_frm p) (vars 0 k) (Var_trm (k + 3)) (Var_trm (k + 2))) = subst_frm s' (cert_frm p)).
  { unfold reloc_frm. rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same.
    intros z FREE. obtain BOUND_z with FREE by cert_frm_free. unfold subst_compose, list_subst.
    destruct (lt_dec z k) as [LT | GE].
    - rewrite app_nth1 by now rewrite length_vars. rewrite nth_vars by exact LT. rewrite Nat.add_0_l, subst_trm_Var.
      unfold s''. rewrite cons_subst_other by lia. rewrite cons_subst_other by lia. eapply SAME. exact LT.
    - assert (LE : length (vars 0 k) <= z).
      { rewrite length_vars. lia. }
      rewrite app_nth2 by exact LE. rewrite length_vars.
      destruct (Nat.eq_dec z k) as [EQ_z | NE_z].
      + subst z. replace (k - k) with 0 by lia. simpl. rewrite subst_trm_Var. unfold s''. eapply cons_subst_same.
      + assert (EQ_z : z = S k) by lia. subst z. replace (S k - k) with 1 by lia. simpl. rewrite subst_trm_Var.
        unfold s''. rewrite cons_subst_other by lia. eapply cons_subst_same.
  }
  rewrite EQ in IMP'. unfold s'' in IMP'. rewrite cons_subst_same in IMP'.
  rewrite cons_subst_other in IMP' by lia. rewrite cons_subst_other in IMP' by lia.
  eapply ImplicationE; [exact IMP' | exact CERT].
Qed.

Lemma repr_body_functional (k : nat) (p : MuRec k) (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (s' : subst L_arith)
  (EXTENDS : FolTheory.ofTheory Q \subseteq Gamma)
  (SAME : forall z : ivar, z < k -> s z = s' z)
  (BODY : Gamma ⊢ subst_frm s (Con_frm (cert_frm p) (unique_frm p)))
  (BODY' : Gamma ⊢ subst_frm s' (Con_frm (cert_frm p) (unique_frm p)))
  : Gamma ⊢ Eqn_frm (s k) (s' k).
Proof.
  change (Gamma ⊢ Con_frm (subst_frm s (cert_frm p)) (subst_frm s (unique_frm p))) in BODY.
  change (Gamma ⊢ Con_frm (subst_frm s' (cert_frm p)) (subst_frm s' (unique_frm p))) in BODY'.
  obtain CERT with BODY by ConjunctionE1. obtain UNIQUE with BODY by ConjunctionE2.
  obtain CERT' with BODY' by ConjunctionE1. obtain UNIQUE' with BODY' by ConjunctionE2.
  eapply DisjunctionE with (A := Lt (s (S k)) (s' (S k))) (B := Dis_frm (Eqn_frm (s (S k)) (s' (S k))) (Lt (s' (S k)) (s (S k)))).
  - eapply extend_proves; [exact EXTENDS | eapply Q9_inst].
  - eapply unique_frm_value with (s := s') (s' := s).
    + intros z LT. symmetry. eapply SAME. exact LT.
    + eapply BiconditionalE2.
      * eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply Q8_inst].
      * eapply DisjunctionI1. eapply proves_insert_hyp.
    + eapply proves_insert. exact CERT.
    + eapply proves_insert. exact UNIQUE'.
  - eapply DisjunctionE with (A := Eqn_frm (s (S k)) (s' (S k))) (B := Lt (s' (S k)) (s (S k))); [eapply proves_insert_hyp | | ].
    + eapply unique_frm_value with (s := s') (s' := s).
      * intros z LT. symmetry. eapply SAME. exact LT.
      * eapply BiconditionalE2.
        { do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply Q8_inst]. }
        { eapply DisjunctionI2. eapply proves_insert_hyp. }
      * do 2 eapply proves_insert. exact CERT.
      * do 2 eapply proves_insert. exact UNIQUE'.
    + eapply proves_symmetry. eapply unique_frm_value with (s := s) (s' := s'); [exact SAME | | | ].
      * eapply BiconditionalE2.
        { do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply Q8_inst]. }
        { eapply DisjunctionI1. eapply proves_insert_hyp. }
      * do 2 eapply proves_insert. exact CERT'.
      * do 2 eapply proves_insert. exact UNIQUE.
Qed.

Lemma for_Exs_subst_E (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (x : ivar) (y : ivar) (p : frm L_arith) (p' : frm L_arith)
  (FRESH : is_not_free_in_frms y Gamma)
  (FRESH' : is_free_in_frm y (subst_frm s (Exs_frm x p)) = false)
  (FRESH'' : is_free_in_frm y p' = false)
  (PROVE : Gamma ⊢ subst_frm s (Exs_frm x p))
  (BODY : E.insert (subst_frm (cons_subst x (Var_trm y) s) p) Gamma ⊢ p')
  : Gamma ⊢ p'.
Proof.
  set (chi := chi_frm s (All_frm x (Neg_frm p))).
  change (Gamma ⊢ Exs_frm chi (subst_frm (cons_subst x (Var_trm chi) s) p)) in PROVE.
  eapply ExistentialE with (x := chi) (y := y) (A := subst_frm (cons_subst x (Var_trm chi) s) p).
  - exact FRESH.
  - exact FRESH'.
  - exact FRESH''.
  - exact PROVE.
  - pose proof (subst_frm_cons_chi s x (Neg_frm p) (Var_trm y)) as EQ.
    fold chi in EQ.
    change (Neg_frm (subst_frm (one_subst chi (Var_trm y)) (subst_frm (cons_subst x (Var_trm chi) s) p)) = Neg_frm (subst_frm (cons_subst x (Var_trm y) s) p)) in EQ.
    injection EQ as EQ. rewrite EQ. exact BODY.
Qed.

(** Comparing the two certificate bounds lets either uniqueness clause
    inspect the other certificate. No induction or numerical inputs are used. *)
Theorem repr_frm_functional (k : nat) (p : MuRec k) (s : subst L_arith) (s' : subst L_arith)
  (SAME : forall z : ivar, z < k -> s z = s' z)
  : FolTheory.ofTheory Q ⊢ Imp_frm (subst_frm s (repr_frm p)) (Imp_frm (subst_frm s' (repr_frm p)) (Eqn_frm (s k) (s' k))).
Proof.
  set (R := subst_frm s (repr_frm p)). set (R' := subst_frm s' (repr_frm p)).
  set (C := Eqn_frm (s k) (s' k)). set (B := Con_frm (cert_frm p) (unique_frm p)).
  set (y := S (max (last_ivar_frm R) (max (last_ivar_frm R') (last_ivar_frm C)))).
  assert (FRESH_R : is_free_in_frm y R = false).
  { eapply last_ivar_frm_gt. unfold y. lia. }
  assert (FRESH_R' : is_free_in_frm y R' = false).
  { eapply last_ivar_frm_gt. unfold y. lia. }
  assert (FRESH_C : is_free_in_frm y C = false).
  { eapply last_ivar_frm_gt. unfold y. lia. }
  eapply ImplicationI. eapply ImplicationI.
  set (Gamma := E.insert R' (E.insert R (FolTheory.ofTheory Q))).
  change (Gamma ⊢ C).
  eapply for_Exs_subst_E with (s := s) (x := S k) (y := y) (p := B).
  - intros q IN. unfold Gamma in IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
    + subst q. exact FRESH_R'.
    + rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst q. exact FRESH_R.
      * eapply Q_is_not_free. exact IN.
  - exact FRESH_R.
  - exact FRESH_C.
  - unfold Gamma. eapply proves_insert. eapply proves_insert_hyp.
  - set (s'' := cons_subst (S k) (Var_trm y) s).
    set (B' := subst_frm s'' B). set (Gamma' := E.insert B' Gamma).
    change (Gamma' ⊢ C).
    set (y' := S (max (last_ivar_frm B') (max (last_ivar_frm R) (max (last_ivar_frm R') (last_ivar_frm C))))).
    assert (FRESH_B' : is_free_in_frm y' B' = false).
    { eapply last_ivar_frm_gt. unfold y'. lia. }
    assert (FRESH_R0 : is_free_in_frm y' R = false).
    { eapply last_ivar_frm_gt. unfold y'. lia. }
    assert (FRESH_R0' : is_free_in_frm y' R' = false).
    { eapply last_ivar_frm_gt. unfold y'. lia. }
    assert (FRESH_C0 : is_free_in_frm y' C = false).
    { eapply last_ivar_frm_gt. unfold y'. lia. }
    eapply for_Exs_subst_E with (s := s') (x := S k) (y := y') (p := B).
    + intros q IN. unfold Gamma' in IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst q. exact FRESH_B'.
      * unfold Gamma in IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
        { subst q. exact FRESH_R0'. }
        { rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
          - subst q. exact FRESH_R0.
          - eapply Q_is_not_free. exact IN.
        }
    + exact FRESH_R0'.
    + exact FRESH_C0.
    + unfold Gamma', Gamma. eapply proves_insert. eapply proves_insert_hyp.
    + set (s''' := cons_subst (S k) (Var_trm y') s').
      set (Gamma'' := E.insert (subst_frm s''' B) Gamma').
      assert (RESULT : Gamma'' ⊢ Eqn_frm (s'' k) (s''' k)).
      { eapply repr_body_functional with (p := p).
        - intros q IN. unfold Gamma'', Gamma', Gamma. do 4 (rewrite E.in_insert_iff; right). exact IN.
        - intros z LT. unfold s'', s'''. rewrite cons_subst_other by lia. rewrite cons_subst_other by lia.
          eapply SAME. exact LT.
        - unfold Gamma'', Gamma', B'. eapply proves_insert. eapply proves_insert_hyp.
        - unfold Gamma''. eapply proves_insert_hyp.
      }
      unfold s'', s''' in RESULT. rewrite cons_subst_other in RESULT by lia. rewrite cons_subst_other in RESULT by lia. exact RESULT.
Qed.

(** The numeralwise uniqueness and negative representation properties follow
    from the internal functionality theorem and a single positive instance. *)
Theorem repr_frm_unique (k : nat) (p : MuRec k) (env : ivar -> nat) (m : nat) (y : ivar)
  (SPEC : MuRecSpec k p (vec_of_fun k env) m)
  : FolTheory.ofTheory Q ⊢ Imp_frm (subst_frm (cons_subst k (Var_trm y) (numeral_subst env)) (repr_frm p)) (Eqn_frm (Var_trm y) (numeral m)).
Proof.
  set (env' := upd_env (STRUCTURE := N_structure) k m env).
  assert (SPEC' : MuRecSpec k p (vec_of_fun k env') (env' k)).
  { unfold env'. rewrite vec_of_fun_upd by lia. rewrite upd_env_same. exact SPEC. }
  assert (SAME : forall z : ivar, z < k -> cons_subst k (Var_trm y) (numeral_subst env) z = numeral_subst env' z).
  { intros z LT. rewrite cons_subst_other by lia. unfold numeral_subst, env'. rewrite upd_env_other by lia. reflexivity. }
  pose proof (repr_frm_functional k p _ _ SAME) as FUNCTIONAL.
  rewrite cons_subst_same in FUNCTIONAL. unfold numeral_subst, env' in FUNCTIONAL. rewrite upd_env_same in FUNCTIONAL.
  eapply ImplicationI. eapply ImplicationE.
  - eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply proves_insert. exact FUNCTIONAL.
  - eapply proves_insert. eapply repr_frm_true. exact SPEC'.
Qed.

Theorem repr_frm_false (k : nat) (p : MuRec k) (env : ivar -> nat) (m : nat)
  (SPEC : MuRecSpec k p (vec_of_fun k env) m)
  (NE : env k <> m)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (numeral_subst env) (repr_frm p)).
Proof.
  set (env' := upd_env (STRUCTURE := N_structure) k m env).
  assert (SPEC' : MuRecSpec k p (vec_of_fun k env') (env' k)).
  { unfold env'. rewrite vec_of_fun_upd by lia. rewrite upd_env_same. exact SPEC. }
  assert (SAME : forall z : ivar, z < k -> numeral_subst env z = numeral_subst env' z).
  { intros z LT. unfold numeral_subst, env'. rewrite upd_env_other by lia. reflexivity. }
  pose proof (repr_frm_functional k p _ _ SAME) as FUNCTIONAL.
  unfold numeral_subst, env' in FUNCTIONAL. rewrite upd_env_same in FUNCTIONAL.
  eapply NegationI. eapply ContradictionI with (A := Eqn_frm (numeral (env k)) (numeral m)).
  - eapply ImplicationE.
    + eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply proves_insert. exact FUNCTIONAL.
    + eapply proves_insert. eapply repr_frm_true. exact SPEC'.
  - eapply proves_insert. eapply Q_numeral_neq. unfold ne. lia.
Qed.
