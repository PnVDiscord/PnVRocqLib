Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Godel.Arith1.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.

(** The logical part of diagonalisation is independent of the signature and
    of the implementation of the certified syntax operations. *)
Module Diagonal.

Corollary subst_frm_Imp {L : language} (s : subst L) (p : frm L) (p' : frm L)
  : subst_frm s (Imp_frm p p') = Imp_frm (subst_frm s p) (subst_frm s p').
Proof.
  reflexivity.
Qed.

Corollary subst_frm_All {L : language} (s : subst L) (x : ivar) (p : frm L)
  : subst_frm s (All_frm x p) = All_frm (chi_frm s (All_frm x p)) (subst_frm (cons_subst x (Var_trm (chi_frm s (All_frm x p))) s) p).
Proof.
  reflexivity.
Qed.

Section DIAGONAL.

Context {L : language}.
Variable Gamma : ensemble (frm L).
Variable numeral : nat -> trm L.
Variable code_frm : frm L -> nat.
Variable Diag_frm : frm L.
Hypothesis Gamma_is_not_free : forall x : ivar, is_not_free_in_frms x Gamma.
Hypothesis numeral_closed : forall n : nat, forall z : ivar, is_free_in_trm z (numeral n) = false.
Hypothesis Diag_frm_free : forall z : ivar, is_free_in_frm z Diag_frm = true -> z < 2.

Definition numeral_subst (env : ivar -> nat) : subst L :=
  fun z : ivar => numeral (env z).

Definition diag_env (n : nat) (m : nat) : ivar -> nat :=
  fun z : ivar => if z =? 0 then n else if z =? 1 then m else 0.

Definition dcode (p : frm L) : nat :=
  code_frm (subst_frm (one_subst 0 (numeral (code_frm p))) p).

Hypothesis Diag_true : forall p : frm L, Gamma ⊢ subst_frm (numeral_subst (diag_env (code_frm p) (dcode p))) Diag_frm.
Hypothesis Diag_unique : forall p : frm L, forall y : ivar, Gamma ⊢ Imp_frm (subst_frm (cons_subst 1 (Var_trm y) (numeral_subst (diag_env (code_frm p) 0))) Diag_frm) (Eqn_frm (Var_trm y) (numeral (dcode p))).

Definition fixed_point (F : frm L) : frm L :=
  subst_frm (one_subst 0 (numeral (code_frm (All_frm 1 (Imp_frm Diag_frm F))))) (All_frm 1 (Imp_frm Diag_frm F)).

Lemma closed_subst_one (F : frm L) (t : trm L) (z : ivar)
  (FREE : forall z : ivar, is_free_in_frm z F = true -> z = 1)
  (CLOSED : forall z : ivar, is_free_in_trm z t = false)
  : is_free_in_frm z (subst_frm (one_subst 1 t) F) = false.
Proof.
  destruct (is_free_in_frm z (subst_frm (one_subst 1 t) F)) eqn: E; [ | reflexivity].
  rewrite <- free_in_frm_wrt_iff in E. destruct E as (x & FREEx & FREEz). apply FREE in FREEx. subst x.
  rewrite one_subst_same in FREEz. rewrite CLOSED in FREEz. discriminate FREEz.
Qed.

Lemma fixed_point_closed (F : frm L) (z : ivar)
  (FREE : forall z : ivar, is_free_in_frm z F = true -> z = 1)
  : is_free_in_frm z (fixed_point F) = false.
Proof.
  unfold fixed_point. destruct (is_free_in_frm z (subst_frm _ _)) eqn: E; [ | reflexivity].
  rewrite <- free_in_frm_wrt_iff in E. destruct E as (x & FREEx & FREEz).
  cbn [is_free_in_frm] in FREEx. rewrite andb_true_iff in FREEx. destruct FREEx as [FREEx NE1]. rewrite negb_true_iff in NE1. rewrite Nat.eqb_neq in NE1.
  rewrite orb_true_iff in FREEx. destruct FREEx as [FREEx | FREEx].
  - apply Diag_frm_free in FREEx. assert (EQ : x = 0) by lia. subst x. rewrite one_subst_same in FREEz. rewrite numeral_closed in FREEz. discriminate FREEz.
  - apply FREE in FREEx. contradiction NE1.
Qed.

Theorem diagonal_lemma (F : frm L)
  (FREE : forall z : ivar, is_free_in_frm z F = true -> z = 1)
  : Gamma ⊢ Iff_frm (fixed_point F) (subst_frm (one_subst 1 (numeral (code_frm (fixed_point F)))) F).
Proof.
  set (H := All_frm 1 (Imp_frm Diag_frm F)). set (n := code_frm H). set (s0 := one_subst 0 (numeral n)).
  set (chi := chi_frm s0 H). set (s1 := cons_subst 1 (Var_trm chi) s0).
  set (m := code_frm (fixed_point F)).
  assert (G_EQ : fixed_point F = All_frm chi (subst_frm s1 (Imp_frm Diag_frm F))).
  { unfold fixed_point. rewrite subst_frm_All. fold H. fold n. fold s0. fold chi. fold s1. reflexivity. }
  assert (E1 : forall t : trm L, subst_frm (one_subst chi t) (subst_frm s1 (Imp_frm Diag_frm F)) = subst_frm (cons_subst 1 t s0) (Imp_frm Diag_frm F)).
  { intros t. unfold s1, chi. eapply subst_frm_cons_chi. }
  assert (E2 : forall t : trm L, subst_frm (cons_subst 1 t s0) Diag_frm = subst_frm (cons_subst 1 t (numeral_subst (diag_env n 0))) Diag_frm).
  { intros t. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREEz. apply Diag_frm_free in FREEz.
    destruct (Nat.eq_dec z 1) as [EQ | NE].
    - subst z. rewrite cons_subst_same. rewrite cons_subst_same. reflexivity.
    - assert (EQ0 : z = 0) by lia. subst z. rewrite cons_subst_other by lia. rewrite cons_subst_other by lia. unfold s0. rewrite one_subst_same. unfold numeral_subst, diag_env. reflexivity.
  }
  assert (E2' : subst_frm (cons_subst 1 (numeral m) s0) Diag_frm = subst_frm (numeral_subst (diag_env n m)) Diag_frm).
  { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREEz. apply Diag_frm_free in FREEz.
    destruct (Nat.eq_dec z 1) as [EQ | NE].
    - subst z. rewrite cons_subst_same. unfold numeral_subst, diag_env. reflexivity.
    - assert (EQ0 : z = 0) by lia. subst z. rewrite cons_subst_other by lia. unfold s0. rewrite one_subst_same. unfold numeral_subst, diag_env. reflexivity.
  }
  assert (E3 : forall t : trm L, subst_frm (cons_subst 1 t s0) F = subst_frm (one_subst 1 t) F).
  { intros t. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREEz. apply FREE in FREEz. subst z. rewrite cons_subst_same. rewrite one_subst_same. reflexivity. }
  rewrite G_EQ. eapply BiconditionalI.
  - pose proof (UniversalE (E.insert (All_frm chi (subst_frm s1 (Imp_frm Diag_frm F))) (Gamma)) chi (numeral m) _ (proves_insert_hyp _ _)) as HG.
    rewrite E1 in HG. rewrite subst_frm_Imp with (s := cons_subst 1 (numeral m) s0) in HG. rewrite E2' in HG. rewrite E3 in HG.
    eapply ImplicationE; [exact HG | ]. eapply proves_insert. exact (Diag_true H).
  - eapply for_All_I.
    + intros q IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst q. eapply closed_subst_one; [exact FREE | ]. intros z. eapply numeral_closed.
      * eapply Gamma_is_not_free. exact IN.
    + rewrite subst_frm_Imp. eapply ImplicationI. unfold s1. rewrite E3.
      eapply EquationE with (x := 1) (t1 := numeral m) (t2 := Var_trm chi) (A := F).
      * eapply proves_symmetry. eapply ImplicationE with (A := subst_frm (cons_subst 1 (Var_trm chi) (numeral_subst (diag_env n 0))) Diag_frm).
        { do 2 eapply proves_insert. exact (Diag_unique H chi). }
        { rewrite <- E2. eapply proves_insert_hyp. }
      * eapply proves_insert. eapply proves_insert_hyp.
Qed.

End DIAGONAL.

#[global] Arguments numeral_subst {L} (numeral) (env).
#[global] Arguments diag_env (n) (m) (z).
#[global] Arguments dcode {L} (numeral) (code_frm) (p).
#[global] Arguments fixed_point {L} (numeral) (code_frm) (Diag_frm) (F).
#[global] Arguments closed_subst_one {L} (F) (t) (z) (FREE) (CLOSED).
#[global] Arguments fixed_point_closed {L} (numeral) (code_frm) (Diag_frm) (numeral_closed) (Diag_frm_free) (F) (z) (FREE).
#[global] Arguments diagonal_lemma {L} (Gamma) (numeral) (code_frm) (Diag_frm) (Gamma_is_not_free) (numeral_closed) (Diag_frm_free) (Diag_true) (Diag_unique) (F) (FREE).

End Diagonal.
