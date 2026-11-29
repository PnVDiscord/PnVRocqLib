Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.Godel1.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith3.

Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Corollary subst_self_alpha (x : ivar) (p : frm L_arith)
  : subst_frm (one_subst x (Var_trm x)) p ≡ p.
Proof.
  rewrite trivial_subst. eapply subst_nil_frm. intros z _. reflexivity.
Qed.

Lemma ExistentialE_self (Gamma : ensemble (frm L_arith)) (x : ivar) (p : frm L_arith) (p' : frm L_arith)
  (FRESH_Gamma : is_not_free_in_frms x Gamma)
  (FRESH_p' : is_free_in_frm x p' = false)
  (PROVE : Gamma ⊢ Exs_frm x p)
  (BODY : E.insert p Gamma ⊢ p')
  : Gamma ⊢ p'.
Proof.
  eapply ExistentialE with (x := x) (y := x) (A := p).
  - exact FRESH_Gamma.
  - eapply Exs_bound_closed.
  - exact FRESH_p'.
  - exact PROVE.
  - eapply ImplicationE with (A := p).
    + eapply proves_insert. eapply ImplicationI. exact BODY.
    + eapply proves_alpha_proves; [eapply proves_insert_hyp | eapply subst_self_alpha].
Qed.

Lemma UniversalE_self (Gamma : ensemble (frm L_arith)) (x : ivar) (p : frm L_arith)
  (PROVE : Gamma ⊢ All_frm x p)
  : Gamma ⊢ p.
Proof.
  eapply proves_alpha_proves with (p := subst_frm (one_subst x (Var_trm x)) p).
  - eapply UniversalE. exact PROVE.
  - eapply subst_self_alpha.
Qed.

Corollary ExistentialI_self (Gamma : ensemble (frm L_arith)) (x : ivar) (p : frm L_arith)
  (PROVE : Gamma ⊢ p)
  : Gamma ⊢ Exs_frm x p.
Proof.
  eapply ExistentialI with (t := Var_trm x). rewrite subst_self_alpha. exact PROVE.
Qed.

Lemma subst_All_fresh_alpha (x : ivar) (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NE : x <> y)
  (FRESH : is_free_in_trm y t = false)
  : subst_frm (one_subst x t) (All_frm y p) ≡ All_frm y (subst_frm (one_subst x t) p).
Proof.
  transitivity (subst1 x t (All_frm y p)).
  - symmetry. eapply subst1_nice.
  - rewrite subst1_unfold. unfold B.decide, ivar_hasEqDec. destruct (Nat.eq_dec x y) as [EQ | NE']; [contradiction NE | ].
    rewrite FRESH. eapply alpha_equiv_All_frm_intro. eapply subst1_nice.
Qed.

Lemma _bounded_All_subst_parameter (x : ivar) (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NE : x <> y)
  (FRESH_t : is_free_in_trm y t = false)
  (FRESH_p : is_free_in_frm x p = false)
  : subst_frm (one_subst x t) (bounded_All y (Var_trm x) p) ≡ bounded_All y t p.
Proof.
  unfold bounded_All. transitivity (All_frm y (subst_frm (one_subst x t) (Imp_frm (Lt (Var_trm y) (Var_trm x)) p))).
  - eapply subst_All_fresh_alpha; [exact NE | exact FRESH_t].
  - eapply alpha_equiv_All_frm_intro. rewrite subst_frm_Imp, subst_frm_Lt.
    do 2 rewrite subst_trm_Var'. rewrite one_subst_same.
    unfold one_subst at 1. rewrite cons_subst_other by lia. change (nil_subst y) with (@Var_trm L_arith y).
    eapply alpha_Imp_frm; [reflexivity | ]. eapply subst_nil_frm. intros z FREE.
    unfold one_subst. rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst z. rewrite FRESH_p in FREE. discriminate FREE.
Qed.

(** Full induction proves the least-number principle for every formula,
    with its other free variables retained as parameters. The proof uses
    only the zero and successor clauses for the strict order. *)
Theorem PA_least_number (x : ivar) (y : ivar) (p : frm L_arith)
  (NE : x <> y)
  (FRESH : is_free_in_frm y p = false)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Exs_frm x p) (Exs_frm x (Con_frm p (bounded_All y (Var_trm x) (Neg_frm (subst_frm (one_subst x (Var_trm y)) p))))).
Proof.
  set (p' := subst_frm (one_subst x (Var_trm y)) p).
  set (r := bounded_All y (Var_trm x) (Neg_frm p')).
  set (m := Exs_frm x (Con_frm p r)).
  set (Gamma := E.insert (Neg_frm m) (E.insert (Exs_frm x p) (FolTheory.ofTheory PA_rec))).
  assert (FRESH_p' : is_free_in_frm x p' = false).
  { unfold p'. rewrite <- frm_is_fresh_in_subst_iff. unfold frm_is_fresh_in_subst. rewrite forallb_forall.
    intros z FREE. unfold compose. rewrite negb_true_iff. unfold one_subst, cons_subst, nil_subst.
    destruct (B.decide (z = x)) as [EQ | NE']; rewrite is_free_in_trm_Var; rewrite Nat.eqb_neq; lia.
  }
  assert (FRESH_r : is_free_in_frm y r = false).
  { unfold r, bounded_All. rewrite is_free_in_frm_unfold. rewrite Nat.eqb_refl. simpl. eapply andb_false_r. }
  assert (FRESH_m : is_free_in_frm y m = false).
  { change ((is_free_in_frm y p || is_free_in_frm y r) && negb (y =? x) = false). rewrite FRESH, FRESH_r. reflexivity. }
  assert (FRESH_Gamma_x : is_not_free_in_frms x Gamma).
  { intros q IN. unfold Gamma in IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
    - subst q. change (is_free_in_frm x m = false). unfold m. eapply Exs_bound_closed.
    - rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      + subst q. eapply Exs_bound_closed.
      + eapply ofTheory_closed. exact IN.
  }
  assert (FRESH_Gamma_y : is_not_free_in_frms y Gamma).
  { intros q IN. unfold Gamma in IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
    - subst q. exact FRESH_m.
    - rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      + subst q. unfold Exs_frm. simpl is_free_in_frm. rewrite FRESH. reflexivity.
      + eapply ofTheory_closed. exact IN.
  }
  assert (EXTENDS : FolTheory.ofTheory Q \subseteq Gamma).
  { intros q IN. unfold Gamma. rewrite E.in_insert_iff. right. rewrite E.in_insert_iff. right.
    eapply ofTheory_mono; [exact Q_subseteq_PA_rec | exact IN].
  }
  assert (NO_P : Gamma ⊢ Imp_frm r (Neg_frm p)).
  { eapply ImplicationI. eapply NegationI. eapply ContradictionI with (A := m).
    - unfold m. eapply ExistentialI_self. eapply ConjunctionI.
      + eapply proves_insert_hyp.
      + eapply proves_insert. eapply proves_insert_hyp.
    - do 2 eapply proves_insert. eapply ByAssumption. unfold Gamma. rewrite E.in_insert_iff. now left.
  }
  assert (ALL_R : Gamma ⊢ All_frm x r).
  { eapply PA_induction.
    - intros q IN. unfold Gamma. rewrite E.in_insert_iff. right. rewrite E.in_insert_iff. now right.
    - exact FRESH_Gamma_x.
    - eapply proves_alpha_proves with (p := bounded_All y Zero (Neg_frm p')).
      + unfold bounded_All. eapply for_All_I; [exact FRESH_Gamma_y | ]. eapply ImplicationI.
        eapply ContradictionE. eapply ContradictionI with (A := Lt (Var_trm y) Zero).
        * eapply proves_insert_hyp.
        * eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply Q7_inst].
      + symmetry. unfold r. eapply _bounded_All_subst_parameter; [exact NE | reflexivity | exact FRESH_p'].
    - eapply proves_alpha_proves with (p := bounded_All y (Succ (Var_trm x)) (Neg_frm p')).
      + unfold bounded_All. eapply for_All_I.
        * intros q IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
          { subst q. exact FRESH_r. }
          { eapply FRESH_Gamma_y. exact IN. }
        * eapply ImplicationI. eapply DisjunctionE with (A := Lt (Var_trm y) (Var_trm x)) (B := Eqn_frm (Var_trm y) (Var_trm x)).
          { eapply BiconditionalE1.
            - do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply Q8_inst].
            - eapply proves_insert_hyp.
          }
          { eapply ImplicationE with (A := Lt (Var_trm y) (Var_trm x)).
            - eapply UniversalE_self with (x := y). change (E.insert (Lt (Var_trm y) (Var_trm x)) (E.insert (Lt (Var_trm y) (Succ (Var_trm x))) (E.insert r Gamma)) ⊢ r).
              do 2 eapply proves_insert. eapply proves_insert_hyp.
            - eapply proves_insert_hyp.
          }
          { change (Neg_frm p') with (subst_frm (one_subst x (Var_trm y)) (Neg_frm p)).
            eapply EquationE with (t1 := Var_trm x).
            - eapply proves_symmetry. eapply proves_insert_hyp.
            - rewrite subst_self_alpha. eapply ImplicationE with (A := r).
              + do 3 eapply proves_insert. exact NO_P.
              + do 2 eapply proves_insert. eapply proves_insert_hyp.
          }
      + symmetry. unfold r. eapply _bounded_All_subst_parameter; [exact NE | | exact FRESH_p'].
        rewrite is_free_in_trm_Succ, is_free_in_trm_Var. rewrite Nat.eqb_neq. exact NE.
  }
  assert (ALL_NOT : Gamma ⊢ All_frm x (Neg_frm p)).
  { eapply for_All_I; [exact FRESH_Gamma_x | ]. eapply ImplicationE; [exact NO_P | ].
    eapply UniversalE_self. exact ALL_R.
  }
  eapply ImplicationI. eapply NegationE. fold m. change (Gamma ⊢ Bot_frm).
  eapply ContradictionI with (A := All_frm x (Neg_frm p)); [exact ALL_NOT | ].
  unfold Gamma. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma bounded_Exs_E_self (Gamma : ensemble (frm L_arith)) (x : ivar) (t : trm L_arith) (p : frm L_arith) (p' : frm L_arith)
  (FRESH_Gamma : is_not_free_in_frms x Gamma)
  (FRESH_p' : is_free_in_frm x p' = false)
  (PROVE : Gamma ⊢ bounded_Exs x t p)
  (BODY : E.insert p (E.insert (Lt (Var_trm x) t) Gamma) ⊢ p')
  : Gamma ⊢ p'.
Proof.
  eapply NegationE. eapply ContradictionI with (A := All_frm x (Imp_frm (Lt (Var_trm x) t) (Neg_frm p))).
  - eapply for_All_I.
    + intros q IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst q. exact FRESH_p'.
      * eapply FRESH_Gamma. exact IN.
    + eapply ImplicationI. eapply NegationI. eapply ContradictionI with (A := p').
      * eapply extend_proves; [ | exact BODY]. intros q IN. rewrite !E.in_insert_iff in *. tauto.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. exact PROVE.
Qed.

Lemma bounded_Exs_intro (Gamma : ensemble (frm L_arith)) (x : ivar) (t : trm L_arith) (u : trm L_arith) (p : frm L_arith)
  (FRESH : is_free_in_trm x t = false)
  (BOUND : Gamma ⊢ Lt u t)
  (PROVE : Gamma ⊢ subst_frm (one_subst x u) p)
  : Gamma ⊢ bounded_Exs x t p.
Proof.
  eapply proves_alpha_proves with (p := subst_frm nil_subst (bounded_Exs x t p)).
  - eapply for_bounded_Exs_I with (u := u); [exact FRESH | | exact PROVE].
    assert (EQ : subst_trm nil_subst t = t).
    { eapply subst_nil_trm. intros z _. reflexivity. }
    rewrite EQ. exact BOUND.
  - eapply subst_nil_frm. intros z _. reflexivity.
Qed.

Lemma _subst_one_not_free (x : ivar) (z : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH_t : is_free_in_trm z t = false)
  (FRESH_p : z = x \/ is_free_in_frm z p = false)
  : is_free_in_frm z (subst_frm (one_subst x t) p) = false.
Proof.
  rewrite <- frm_is_fresh_in_subst_iff. unfold frm_is_fresh_in_subst. rewrite forallb_forall.
  intros u FREE. unfold compose. rewrite negb_true_iff. rewrite fv_is_free_in_frm in FREE.
  unfold one_subst, cons_subst, nil_subst. destruct (B.decide (u = x)) as [EQ | NE].
  - exact FRESH_t.
  - rewrite is_free_in_trm_Var, Nat.eqb_neq. intros EQ. subst u. destruct FRESH_p as [EQ | FRESH_p].
    + contradiction NE.
    + rewrite FRESH_p in FREE. discriminate FREE.
Qed.

Corollary subst_Exs_fresh_alpha (x : ivar) (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NE : x <> y)
  (FRESH : is_free_in_trm y t = false)
  : subst_frm (one_subst x t) (Exs_frm y p) ≡ Exs_frm y (subst_frm (one_subst x t) p).
Proof.
  unfold Exs_frm. eapply alpha_Neg_frm. eapply subst_All_fresh_alpha; [exact NE | exact FRESH].
Qed.

Lemma _bounded_Exs_subst_parameter (x : ivar) (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NE : x <> y)
  (FRESH_t : is_free_in_trm y t = false)
  (FRESH_p : is_free_in_frm x p = false)
  : subst_frm (one_subst x t) (bounded_Exs y (Var_trm x) p) ≡ bounded_Exs y t p.
Proof.
  change (Neg_frm (subst_frm (one_subst x t) (bounded_All y (Var_trm x) (Neg_frm p))) ≡ Neg_frm (bounded_All y t (Neg_frm p))).
  eapply alpha_Neg_frm. eapply _bounded_All_subst_parameter; [exact NE | exact FRESH_t | exact FRESH_p].
Qed.

Lemma _witness_bound_inst (b : ivar) (x : ivar) (y : ivar) (t : trm L_arith) (u : trm L_arith) (p : frm L_arith)
  (NE_x : b <> x)
  (NE_y : b <> y)
  (FRESH_t : is_free_in_trm b t = false)
  (FRESH_x : is_free_in_trm x u = false)
  (FRESH_y : is_free_in_trm y u = false)
  (FRESH_p : is_free_in_frm b p = false)
  : subst_frm (one_subst b u) (bounded_All x t (bounded_Exs y (Var_trm b) p)) ≡ bounded_All x t (bounded_Exs y u p).
Proof.
  unfold bounded_All at 1 2. transitivity (All_frm x (subst_frm (one_subst b u) (Imp_frm (Lt (Var_trm x) t) (bounded_Exs y (Var_trm b) p)))).
  - eapply subst_All_fresh_alpha; [exact NE_x | exact FRESH_x].
  - eapply alpha_equiv_All_frm_intro. rewrite subst_frm_Imp, subst_frm_Lt, subst_trm_Var'.
    unfold one_subst at 1. rewrite cons_subst_other by lia. change (nil_subst x) with (@Var_trm L_arith x).
    assert (EQ : subst_trm (one_subst b u) t = t).
    { eapply subst_nil_trm. intros z FREE. unfold one_subst. rewrite cons_subst_other; [reflexivity | ].
      intros EQUAL. subst z. rewrite FRESH_t in FREE. discriminate FREE.
    }
    rewrite EQ. eapply alpha_Imp_frm; [reflexivity | ].
    eapply _bounded_Exs_subst_parameter; [exact NE_y | exact FRESH_y | exact FRESH_p].
Qed.

Lemma _witness_bound_intro (Gamma : ensemble (frm L_arith)) (b : ivar) (x : ivar) (y : ivar) (t : trm L_arith) (u : trm L_arith) (p : frm L_arith)
  (NE_x : b <> x)
  (NE_y : b <> y)
  (FRESH_t : is_free_in_trm b t = false)
  (FRESH_x : is_free_in_trm x u = false)
  (FRESH_y : is_free_in_trm y u = false)
  (FRESH_p : is_free_in_frm b p = false)
  (PROVE : Gamma ⊢ bounded_All x t (bounded_Exs y u p))
  : Gamma ⊢ Exs_frm b (bounded_All x t (bounded_Exs y (Var_trm b) p)).
Proof.
  eapply ExistentialI with (t := u). eapply proves_alpha_proves; [exact PROVE | ].
  symmetry. eapply _witness_bound_inst; [exact NE_x | exact NE_y | exact FRESH_t | exact FRESH_x | exact FRESH_y | exact FRESH_p].
Qed.

Lemma _not_free_insert (Gamma : ensemble (frm L_arith)) (x : ivar) (p : frm L_arith)
  (FRESH_p : is_free_in_frm x p = false)
  (FRESH_Gamma : is_not_free_in_frms x Gamma)
  : is_not_free_in_frms x (E.insert p Gamma).
Proof.
  intros q IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
  - subst q. exact FRESH_p.
  - eapply FRESH_Gamma. exact IN.
Qed.

Lemma _bounded_All_not_free (z : ivar) (x : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH_t : is_free_in_trm z t = false)
  (FRESH_p : is_free_in_frm z p = false)
  : is_free_in_frm z (bounded_All x t p) = false.
Proof.
  unfold bounded_All. rewrite is_free_in_frm_unfold, is_free_in_frm_unfold, is_free_in_frm_Lt, is_free_in_trm_Var, FRESH_t, FRESH_p.
  replace (x =? z) with (z =? x) by eapply Nat.eqb_sym. destruct (z =? x); reflexivity.
Qed.

Corollary _bounded_Exs_not_free (z : ivar) (x : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH_t : is_free_in_trm z t = false)
  (FRESH_p : is_free_in_frm z p = false)
  : is_free_in_frm z (bounded_Exs x t p) = false.
Proof.
  eapply _bounded_All_not_free; [exact FRESH_t | exact FRESH_p].
Qed.

Lemma _collection_cutoff_inst (z : ivar) (b : ivar) (x : ivar) (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NE_b : z <> b)
  (NE_x : z <> x)
  (FRESH_b : is_free_in_trm b t = false)
  (FRESH_x : is_free_in_trm x t = false)
  (FRESH_p : is_free_in_frm z p = false)
  : subst_frm (one_subst z t) (Exs_frm b (bounded_All x (Var_trm z) (bounded_Exs y (Var_trm b) p))) ≡ Exs_frm b (bounded_All x t (bounded_Exs y (Var_trm b) p)).
Proof.
  transitivity (Exs_frm b (subst_frm (one_subst z t) (bounded_All x (Var_trm z) (bounded_Exs y (Var_trm b) p)))).
  - eapply subst_Exs_fresh_alpha; [exact NE_b | exact FRESH_b].
  - unfold Exs_frm. eapply alpha_Neg_frm. eapply alpha_equiv_All_frm_intro. eapply alpha_Neg_frm.
    eapply _bounded_All_subst_parameter; [exact NE_x | exact FRESH_x | ].
    eapply _bounded_Exs_not_free; [ | exact FRESH_p]. rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
Qed.

Corollary Exs_not_free (z : ivar) (x : ivar) (p : frm L_arith)
  (FRESH : is_free_in_frm z p = false)
  : is_free_in_frm z (Exs_frm x p) = false.
Proof.
  change (is_free_in_frm z p && negb (z =? x) = false). rewrite FRESH. reflexivity.
Qed.

Corollary _bounded_All_bound_closed (x : ivar) (t : trm L_arith) (p : frm L_arith)
  : is_free_in_frm x (bounded_All x t p) = false.
Proof.
  unfold bounded_All. rewrite is_free_in_frm_unfold, Nat.eqb_refl. simpl. eapply andb_false_r.
Qed.

Corollary _bounded_Exs_bound_closed (x : ivar) (t : trm L_arith) (p : frm L_arith)
  : is_free_in_frm x (bounded_Exs x t p) = false.
Proof.
  eapply _bounded_All_bound_closed.
Qed.

Lemma _collection_input_fresh (i : ivar) (x : ivar) (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH_t : is_free_in_trm i t = false)
  (FRESH_p : i = x \/ i = y \/ is_free_in_frm i p = false)
  : is_free_in_frm i (bounded_All x t (Exs_frm y p)) = false.
Proof.
  destruct FRESH_p as [EQ | [EQ | FRESH_p]].
  - subst i. eapply _bounded_All_bound_closed.
  - subst i. eapply _bounded_All_not_free; [exact FRESH_t | eapply Exs_bound_closed].
  - eapply _bounded_All_not_free; [exact FRESH_t | ]. eapply Exs_not_free. exact FRESH_p.
Qed.

Lemma _collection_output_fresh (i : ivar) (x : ivar) (y : ivar) (b : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH_t : is_free_in_trm i t = false)
  (FRESH_p : i = x \/ i = y \/ i = b \/ is_free_in_frm i p = false)
  : is_free_in_frm i (Exs_frm b (bounded_All x t (bounded_Exs y (Var_trm b) p))) = false.
Proof.
  destruct (Nat.eq_dec i b) as [EQ | NE].
  - subst i. eapply Exs_bound_closed.
  - eapply Exs_not_free. destruct FRESH_p as [EQ | [EQ | [EQ | FRESH_p]]].
    + subst i. eapply _bounded_All_bound_closed.
    + subst i. eapply _bounded_All_not_free; [exact FRESH_t | eapply _bounded_Exs_bound_closed].
    + contradiction NE.
    + eapply _bounded_All_not_free; [exact FRESH_t | ]. eapply _bounded_Exs_not_free; [ | exact FRESH_p].
      rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
Qed.

Definition gap_frm (t : trm L_arith) : frm L_arith :=
  Exs_frm 2 (Eqn_frm t (Plus (Var_trm 0) (Succ (Var_trm 2)))).

Lemma PA_lt_gap
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (gap_frm (Var_trm 1)).
Proof.
  eapply PA_induction_self with (x := 1).
  - unfold gap_frm. rewrite subst_frm_Imp.
    rewrite subst_Exs_fresh_alpha with (x := 1) (y := 2) by easy.
    eapply ImplicationI. eapply ContradictionE.
    eapply ContradictionI with (A := Lt (Var_trm 0) Zero).
    + eapply proves_insert_hyp.
    + eapply proves_insert. eapply PA_from_Q. eapply Q7_inst.
  - unfold gap_frm. rewrite subst_frm_Imp.
    rewrite subst_Exs_fresh_alpha with (x := 1) (y := 2) by easy.
    eapply ImplicationI.
    eapply DisjunctionE with (A := Lt (Var_trm 0) (Var_trm 1)) (B := Eqn_frm (Var_trm 0) (Var_trm 1)).
    + eapply BiconditionalE1.
      * do 2 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
      * eapply proves_insert_hyp.
    + assert (GAP : E.insert (Lt (Var_trm 0) (Var_trm 1)) (E.insert (Lt (Var_trm 0) (Succ (Var_trm 1))) (E.insert (Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (gap_frm (Var_trm 1))) (FolTheory.ofTheory PA_rec))) ⊢ gap_frm (Var_trm 1)).
      { eapply ImplicationE with (A := Lt (Var_trm 0) (Var_trm 1)).
        - do 2 eapply proves_insert. eapply proves_insert_hyp.
        - eapply proves_insert_hyp.
      }
      eapply ExistentialE_self with (x := 2) (PROVE := GAP).
      * intros p IN. rewrite !E.in_insert_iff in IN. destruct IN as [EQ | [EQ | [EQ | IN]]].
        { subst p. reflexivity. }
        { subst p. reflexivity. }
        { subst p. reflexivity. }
        { eapply ofTheory_closed. exact IN. }
      * eapply Exs_bound_closed.
      * eapply ExistentialI with (t := Succ (Var_trm 2)).
        match goal with |- ?Gamma ⊢ _ => change (Gamma ⊢ Eqn_frm (Succ (Var_trm 1)) (Plus (Var_trm 0) (Succ (Succ (Var_trm 2))))) end.
        eapply proves_transitivity with (t2 := Succ (Plus (Var_trm 0) (Succ (Var_trm 2)))).
        { eapply Succ_cong. eapply proves_insert_hyp. }
        { eapply proves_symmetry. do 4 eapply proves_insert. eapply PA_from_Q. eapply Q4_inst. }
    + eapply ExistentialI with (t := Zero).
      match goal with |- ?Gamma ⊢ _ => change (Gamma ⊢ Eqn_frm (Succ (Var_trm 1)) (Plus (Var_trm 0) (Succ Zero))) end.
      eapply proves_transitivity with (t2 := Succ (Var_trm 0)).
      * eapply Succ_cong. eapply proves_symmetry. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply PA_succ_add_one.
Qed.

Corollary PA_lt_gap_at (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (one_subst 1 t')) (Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (gap_frm (Var_trm 1))).
Proof.
  eapply PA_substitutivity. eapply PA_lt_gap.
Qed.
