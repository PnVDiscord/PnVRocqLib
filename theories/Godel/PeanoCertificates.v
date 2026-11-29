Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoArith2.

Import FolNotations.
Import FolHilbert.
Import ListNotations.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** ** Representability *)

(** The arithmetic needed to compare certificates is proved with variables
    in PA_rec. No interpretation in the standard natural numbers is used. *)
Lemma PA_add_cancel_l (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Eqn_frm (Plus t t') (Plus t t'')) (Eqn_frm t' t'').
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (cons_subst 1 t' (one_subst 2 t''))) (Imp_frm (Eqn_frm (Plus (Var_trm 0) (Var_trm 1)) (Plus (Var_trm 0) (Var_trm 2))) (Eqn_frm (Var_trm 1) (Var_trm 2)))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 0).
  - change (FolTheory.ofTheory PA_rec ⊢ Imp_frm (Eqn_frm (Plus Zero (Var_trm 1)) (Plus Zero (Var_trm 2))) (Eqn_frm (Var_trm 1) (Var_trm 2))).
    eapply ImplicationI. eapply proves_transitivity with (t2 := Plus Zero (Var_trm 1)).
    + eapply proves_symmetry. eapply proves_insert. eapply PA_zero_add.
    + eapply proves_transitivity with (t2 := Plus Zero (Var_trm 2)).
      * eapply proves_insert_hyp.
      * eapply proves_insert. eapply PA_zero_add.
  - change (E.insert (Imp_frm (Eqn_frm (Plus (Var_trm 0) (Var_trm 1)) (Plus (Var_trm 0) (Var_trm 2))) (Eqn_frm (Var_trm 1) (Var_trm 2))) (FolTheory.ofTheory PA_rec) ⊢ Imp_frm (Eqn_frm (Plus (Succ (Var_trm 0)) (Var_trm 1)) (Plus (Succ (Var_trm 0)) (Var_trm 2))) (Eqn_frm (Var_trm 1) (Var_trm 2))).
    eapply ImplicationI. eapply ImplicationE with (A := Eqn_frm (Plus (Var_trm 0) (Var_trm 1)) (Plus (Var_trm 0) (Var_trm 2))).
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply ImplicationE with (A := Eqn_frm (Succ (Plus (Var_trm 0) (Var_trm 1))) (Succ (Plus (Var_trm 0) (Var_trm 2)))).
      * do 2 eapply proves_insert. eapply PA_from_Q. eapply Q2_inst.
      * eapply proves_transitivity with (t2 := Plus (Succ (Var_trm 0)) (Var_trm 1)).
        { eapply proves_symmetry. do 2 eapply proves_insert. eapply PA_add_succ_l. }
        { eapply proves_transitivity with (t2 := Plus (Succ (Var_trm 0)) (Var_trm 2)).
          - eapply proves_insert_hyp.
          - do 2 eapply proves_insert. eapply PA_add_succ_l.
        }
Qed.

Lemma PA_le_mul_r (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le t t') (Le (Mult t u) (Mult t' u)).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (cons_subst 1 t' (one_subst 2 u))) (Imp_frm (Le (Var_trm 0) (Var_trm 1)) (Le (Mult (Var_trm 0) (Var_trm 2)) (Mult (Var_trm 1) (Var_trm 2))))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 2).
  - change (FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le (Var_trm 0) (Var_trm 1)) (Le (Mult (Var_trm 0) Zero) (Mult (Var_trm 1) Zero))).
    eapply ImplicationI. eapply ImplicationE with (A := Le Zero Zero).
    + eapply Le_cong.
      * eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q5_inst.
      * eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q5_inst.
    + eapply proves_insert. eapply PA_le_refl.
  - change (E.insert (Imp_frm (Le (Var_trm 0) (Var_trm 1)) (Le (Mult (Var_trm 0) (Var_trm 2)) (Mult (Var_trm 1) (Var_trm 2)))) (FolTheory.ofTheory PA_rec) ⊢ Imp_frm (Le (Var_trm 0) (Var_trm 1)) (Le (Mult (Var_trm 0) (Succ (Var_trm 2))) (Mult (Var_trm 1) (Succ (Var_trm 2))))).
    eapply ImplicationI. eapply ImplicationE with (A := Le (Plus (Mult (Var_trm 0) (Var_trm 2)) (Var_trm 0)) (Plus (Mult (Var_trm 1) (Var_trm 2)) (Var_trm 1))).
    + eapply Le_cong.
      * eapply proves_symmetry. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
      * eapply proves_symmetry. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
    + eapply ImplicationE with (A := Le (Plus (Mult (Var_trm 1) (Var_trm 2)) (Var_trm 0)) (Plus (Mult (Var_trm 1) (Var_trm 2)) (Var_trm 1))).
      * eapply ImplicationE with (A := Le (Plus (Mult (Var_trm 0) (Var_trm 2)) (Var_trm 0)) (Plus (Mult (Var_trm 1) (Var_trm 2)) (Var_trm 0))).
        { do 2 eapply proves_insert. eapply PA_le_trans. }
        { eapply ImplicationE with (A := Le (Mult (Var_trm 0) (Var_trm 2)) (Mult (Var_trm 1) (Var_trm 2))).
          - do 2 eapply proves_insert. eapply PA_add_le_mono_r.
          - eapply ImplicationE with (A := Le (Var_trm 0) (Var_trm 1)).
            + eapply proves_insert. eapply proves_insert_hyp.
            + eapply proves_insert_hyp.
        }
      * eapply ImplicationE with (A := Le (Var_trm 0) (Var_trm 1)).
        { do 2 eapply proves_insert. eapply PA_add_le_mono_l. }
        { eapply proves_insert_hyp. }
Qed.

Lemma PA_remainder_quotient_lt (Gamma : ensemble (frm L_arith)) (q : trm L_arith) (q' : trm L_arith) (m : trm L_arith) (r : trm L_arith) (r' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (LT : Gamma ⊢ Lt q q')
  (BOUND : Gamma ⊢ Lt r m)
  : Gamma ⊢ Lt (Plus (Mult q m) r) (Plus (Mult q' m) r').
Proof.
  assert (LT' : Gamma ⊢ Lt (Plus (Mult q m) r) (Mult (Succ q) m)).
  { eapply ImplicationE with (A := Lt (Plus (Mult q m) r) (Plus (Mult q m) m)).
    - eapply Lt_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply extend_proves; [exact EXTENDS | eapply PA_mul_succ_l].
    - eapply ImplicationE; [ | exact BOUND]. eapply extend_proves; [exact EXTENDS | eapply PA_add_lt_mono_l].
  }
  assert (LE : Gamma ⊢ Le (Mult (Succ q) m) (Mult q' m)).
  { eapply ImplicationE with (A := Le (Succ q) q').
    - eapply extend_proves; [exact EXTENDS | eapply PA_le_mul_r].
    - eapply ImplicationE; [ | exact LT]. eapply extend_proves; [exact EXTENDS | eapply PA_lt_succ_le].
  }
  assert (LT'' : Gamma ⊢ Lt (Plus (Mult q m) r) (Mult q' m)).
  { eapply ImplicationE; [ | exact LE]. eapply ImplicationE; [ | exact LT']. eapply extend_proves; [exact EXTENDS | eapply PA_lt_le_trans]. }
  eapply ImplicationE with (A := Le (Mult q' m) (Plus (Mult q' m) r')).
  - eapply ImplicationE; [ | exact LT'']. eapply extend_proves; [exact EXTENDS | eapply PA_lt_le_trans].
  - eapply extend_proves; [exact EXTENDS | eapply PA_le_add].
Qed.

Lemma PA_remainder_no_quotient_lt (Gamma : ensemble (frm L_arith)) (a : trm L_arith) (m : trm L_arith) (q : trm L_arith) (q' : trm L_arith) (r : trm L_arith) (r' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (LT : Gamma ⊢ Lt q q')
  (BOUND : Gamma ⊢ Lt r m)
  (EQ : Gamma ⊢ Eqn_frm a (Plus (Mult q m) r))
  (EQ' : Gamma ⊢ Eqn_frm a (Plus (Mult q' m) r'))
  : Gamma ⊢ Bot_frm.
Proof.
  eapply ContradictionI with (A := Lt a a).
  - eapply ImplicationE with (A := Lt (Plus (Mult q m) r) (Plus (Mult q' m) r')).
    + eapply Lt_cong; eapply proves_symmetry; eassumption.
    + eapply PA_remainder_quotient_lt; [exact EXTENDS | exact LT | exact BOUND].
  - eapply extend_proves; [exact EXTENDS | eapply PA_lt_irrefl].
Qed.

Lemma PA_remainder_unique (Gamma : ensemble (frm L_arith)) (a : trm L_arith) (m : trm L_arith) (q : trm L_arith) (q' : trm L_arith) (r : trm L_arith) (r' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (BOUND : Gamma ⊢ Lt r m)
  (BOUND' : Gamma ⊢ Lt r' m)
  (EQ : Gamma ⊢ Eqn_frm a (Plus (Mult q m) r))
  (EQ' : Gamma ⊢ Eqn_frm a (Plus (Mult q' m) r'))
  : Gamma ⊢ Eqn_frm r r'.
Proof.
  eapply DisjunctionE with (A := Lt q q') (B := Dis_frm (Eqn_frm q q') (Lt q' q)).
  - eapply extend_proves; [exact EXTENDS | ]. eapply PA_from_Q. eapply Q9_inst.
  - eapply ContradictionE. eapply PA_remainder_no_quotient_lt with (a := a) (m := m) (q := q) (q' := q') (r := r) (r' := r').
    + intros p IN. rewrite E.in_insert_iff. right. eapply EXTENDS. exact IN.
    + eapply proves_insert_hyp.
    + eapply proves_insert. exact BOUND.
    + eapply proves_insert. exact EQ.
    + eapply proves_insert. exact EQ'.
  - eapply DisjunctionE with (A := Eqn_frm q q') (B := Lt q' q).
    + eapply proves_insert_hyp.
    + eapply ImplicationE with (A := Eqn_frm (Plus (Mult q m) r) (Plus (Mult q m) r')).
      * do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_add_cancel_l].
      * eapply proves_transitivity with (t2 := a).
        { eapply proves_symmetry. do 2 eapply proves_insert. exact EQ. }
        { eapply proves_transitivity with (t2 := Plus (Mult q' m) r').
          - do 2 eapply proves_insert. exact EQ'.
          - eapply Plus_cong; [ | eapply EquationI]. eapply Mult_cong; [ | eapply EquationI]. eapply proves_symmetry. eapply proves_insert_hyp.
        }
    + eapply ContradictionE. eapply PA_remainder_no_quotient_lt with (a := a) (m := m) (q := q') (q' := q) (r := r') (r' := r).
      * intros p IN. do 2 (rewrite E.in_insert_iff; right). eapply EXTENDS. exact IN.
      * eapply proves_insert_hyp.
      * do 2 eapply proves_insert. exact BOUND'.
      * do 2 eapply proves_insert. exact EQ'.
      * do 2 eapply proves_insert. exact EQ.
Qed.

Lemma PA_bounded_Exs_forget (x : ivar) (t : trm L_arith) (p : frm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (bounded_Exs x t p) (Exs_frm x p).
Proof.
  eapply ImplicationI. eapply NegationI.
  eapply ContradictionI with (A := All_frm x (Imp_frm (Lt (Var_trm x) t) (Neg_frm p))).
  - eapply for_All_I.
    + intros p' IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst p'. simpl. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
      * rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
        { subst p'. unfold bounded_Exs. simpl. rewrite Nat.eqb_refl, andb_false_r. reflexivity. }
        { eapply ofTheory_closed. exact IN. }
    + eapply ImplicationI.
      eapply proves_alpha_proves with (p := subst_frm (one_subst x (Var_trm x)) (Neg_frm p)).
      * eapply UniversalE. eapply proves_insert. eapply proves_insert_hyp.
      * rewrite trivial_subst. eapply subst_nil_frm. intros z FREE. reflexivity.
  - eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma subst_trm_cons_fresh (s : subst L_arith) (x : ivar) (u : trm L_arith) (t : trm L_arith)
  (FRESH : is_free_in_trm x t = false)
  : subst_trm (cons_subst x u s) t = subst_trm s t.
Proof.
  eapply equiv_subst_in_trm_implies_subst_trm_same. intros z FREE.
  destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. rewrite FRESH in FREE. discriminate FREE.
  - rewrite cons_subst_other by exact NE. reflexivity.
Qed.

Lemma quotient_equation_subst_cons (s : subst L_arith) (x : ivar) (u : trm L_arith) (a : trm L_arith) (m : trm L_arith) (r : trm L_arith)
  (FA : is_free_in_trm x a = false)
  (FM : is_free_in_trm x m = false)
  (FR : is_free_in_trm x r = false)
  : subst_frm (cons_subst x u s) (Eqn_frm a (Plus (Mult (Var_trm x) m) r)) = Eqn_frm (subst_trm s a) (Plus (Mult u (subst_trm s m)) (subst_trm s r)).
Proof.
  change (Eqn_frm (subst_trm (cons_subst x u s) a) (Plus (Mult (cons_subst x u s x) (subst_trm (cons_subst x u s) m)) (subst_trm (cons_subst x u s) r)) = Eqn_frm (subst_trm s a) (Plus (Mult u (subst_trm s m)) (subst_trm s r))).
  rewrite cons_subst_same. rewrite subst_trm_cons_fresh by exact FA. rewrite subst_trm_cons_fresh by exact FM. rewrite subst_trm_cons_fresh by exact FR. reflexivity.
Qed.

(** ** Division *)

(** Variable 0 is the modulus; variables 2 and 3 bind the quotient and
    remainder. The dividend used in the induction is variable 1. *)
Definition division_frm (t : trm L_arith) : frm L_arith :=
  Exs_frm 2 (Exs_frm 3 (Con_frm (Eqn_frm t (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))) (Lt (Var_trm 3) (Var_trm 0)))).

Lemma division_subst (t : trm L_arith)
  (FRESH : is_free_in_trm 2 t = false)
  (FRESH' : is_free_in_trm 3 t = false)
  : subst_frm (one_subst 1 t) (division_frm (Var_trm 1)) ≡ division_frm t.
Proof.
  unfold division_frm.
  rewrite subst_Exs_fresh_alpha with (x := 1) (y := 2) by congruence.
  eapply alpha_Neg_frm. eapply alpha_equiv_All_frm_intro. eapply alpha_Neg_frm.
  rewrite subst_Exs_fresh_alpha with (x := 1) (y := 3) by congruence.
  reflexivity.
Qed.

Theorem PA_division_total
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt Zero (Var_trm 0)) (division_frm (Var_trm 1)).
Proof.
  eapply PA_induction_self with (x := 1).
  - rewrite subst_frm_Imp. change (subst_frm (one_subst 1 Zero) (Lt Zero (Var_trm 0))) with (Lt Zero (Var_trm 0)).
    rewrite division_subst by reflexivity. eapply ImplicationI.
    unfold division_frm. eapply ExistentialI with (t := Zero).
    rewrite subst_Exs_fresh_alpha with (x := 2) (y := 3) by easy.
    eapply ExistentialI with (t := Zero).
    change (E.insert (Lt Zero (Var_trm 0)) (FolTheory.ofTheory PA_rec) ⊢ Con_frm (Eqn_frm Zero (Plus (Mult Zero (Var_trm 0)) Zero)) (Lt Zero (Var_trm 0))).
    eapply ConjunctionI.
    + eapply proves_insert. pa_ring.
    + eapply proves_insert_hyp.
  - rewrite subst_frm_Imp. change (subst_frm (one_subst 1 (Succ (Var_trm 1))) (Lt Zero (Var_trm 0))) with (Lt Zero (Var_trm 0)).
    rewrite division_subst by reflexivity. eapply ImplicationI.
    set (Gamma := E.insert (Lt Zero (Var_trm 0)) (E.insert (Imp_frm (Lt Zero (Var_trm 0)) (division_frm (Var_trm 1))) (FolTheory.ofTheory PA_rec))).
    change (Gamma ⊢ division_frm (Succ (Var_trm 1))).
    assert (DIV : Gamma ⊢ division_frm (Var_trm 1)).
    { eapply ImplicationE with (A := Lt Zero (Var_trm 0)).
      - unfold Gamma. eapply proves_insert. eapply proves_insert_hyp.
      - unfold Gamma. eapply proves_insert_hyp.
    }
    assert (FRESH2 : is_not_free_in_frms 2 Gamma).
    { intros p IN. unfold Gamma in IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      - subst p. reflexivity.
      - rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
        + subst p. reflexivity.
        + eapply ofTheory_closed. exact IN.
    }
    assert (FRESH3 : is_not_free_in_frms 3 Gamma).
    { intros p IN. unfold Gamma in IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      - subst p. reflexivity.
      - rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
        + subst p. reflexivity.
        + eapply ofTheory_closed. exact IN.
    }
    unfold division_frm in DIV. eapply ExistentialE_self with (x := 2); [exact FRESH2 | reflexivity | exact DIV | ].
    eapply ExistentialE_self with (x := 3) (p := Con_frm (Eqn_frm (Var_trm 1) (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))) (Lt (Var_trm 3) (Var_trm 0))).
    + intros p IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst p. eapply Exs_bound_closed.
      * eapply FRESH3. exact IN.
    + reflexivity.
    + eapply proves_insert_hyp.
    + eapply DisjunctionE with (A := Lt (Succ (Var_trm 3)) (Var_trm 0)) (B := Eqn_frm (Succ (Var_trm 3)) (Var_trm 0)).
      * eapply BiconditionalE1.
        { do 2 eapply proves_insert. unfold Gamma. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst. }
        { eapply ImplicationE with (A := Lt (Var_trm 3) (Var_trm 0)).
          - do 2 eapply proves_insert. unfold Gamma. do 2 eapply proves_insert. eapply PA_lt_succ_le.
          - eapply ConjunctionE2. eapply proves_insert_hyp.
        }
      * unfold division_frm. eapply ExistentialI_self. eapply ExistentialI with (t := Succ (Var_trm 3)).
        change (E.insert (Lt (Succ (Var_trm 3)) (Var_trm 0)) (E.insert (Con_frm (Eqn_frm (Var_trm 1) (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))) (Lt (Var_trm 3) (Var_trm 0))) (E.insert (Exs_frm 3 (Con_frm (Eqn_frm (Var_trm 1) (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))) (Lt (Var_trm 3) (Var_trm 0)))) Gamma)) ⊢ Con_frm (Eqn_frm (Succ (Var_trm 1)) (Plus (Mult (Var_trm 2) (Var_trm 0)) (Succ (Var_trm 3)))) (Lt (Succ (Var_trm 3)) (Var_trm 0))).
        eapply ConjunctionI.
        { eapply proves_transitivity with (t2 := Succ (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))).
          - eapply Succ_cong. eapply ConjunctionE1. eapply proves_insert. eapply proves_insert_hyp.
          - eapply proves_symmetry. do 3 eapply proves_insert. unfold Gamma. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
        }
        { eapply proves_insert_hyp. }
      * unfold division_frm. eapply ExistentialI with (t := Succ (Var_trm 2)).
        rewrite subst_Exs_fresh_alpha with (x := 2) (y := 3) by easy.
        eapply ExistentialI with (t := Zero).
        change (E.insert (Eqn_frm (Succ (Var_trm 3)) (Var_trm 0)) (E.insert (Con_frm (Eqn_frm (Var_trm 1) (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))) (Lt (Var_trm 3) (Var_trm 0))) (E.insert (Exs_frm 3 (Con_frm (Eqn_frm (Var_trm 1) (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))) (Lt (Var_trm 3) (Var_trm 0)))) Gamma)) ⊢ Con_frm (Eqn_frm (Succ (Var_trm 1)) (Plus (Mult (Succ (Var_trm 2)) (Var_trm 0)) Zero)) (Lt Zero (Var_trm 0))).
        eapply ConjunctionI.
        { eapply proves_transitivity with (t2 := Succ (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))).
          - eapply Succ_cong. eapply ConjunctionE1. eapply proves_insert. eapply proves_insert_hyp.
          - eapply proves_transitivity with (t2 := Plus (Mult (Var_trm 2) (Var_trm 0)) (Succ (Var_trm 3))).
            + eapply proves_symmetry. do 3 eapply proves_insert. unfold Gamma. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
            + eapply proves_transitivity with (t2 := Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 0)).
              * eapply Plus_cong; [eapply EquationI | eapply proves_insert_hyp].
              * eapply proves_transitivity with (t2 := Mult (Succ (Var_trm 2)) (Var_trm 0)).
                { eapply proves_symmetry. do 3 eapply proves_insert. unfold Gamma. do 2 eapply proves_insert. eapply PA_mul_succ_l. }
                { eapply proves_symmetry. do 3 eapply proves_insert. unfold Gamma. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q3_inst. }
        }
        { do 3 eapply proves_insert. unfold Gamma. eapply proves_insert_hyp. }
Qed.

Corollary PA_division_at (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t' (one_subst 1 t)) (Imp_frm (Lt Zero (Var_trm 0)) (division_frm (Var_trm 1))).
Proof.
  eapply PA_substitutivity. eapply PA_division_total.
Qed.

Lemma PA_le_mul_succ (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Le t (Mult t (Succ t')).
Proof.
  eapply ImplicationE with (A := Le t (Plus t (Mult t t'))).
  - eapply Le_cong; [eapply EquationI | ].
    eapply proves_transitivity with (t2 := Plus (Mult t t') t).
    + eapply PA_add_comm.
    + eapply proves_symmetry. eapply PA_from_Q. eapply Q6_inst.
  - eapply PA_le_add.
Qed.

Lemma PA_quotient_bound (a : trm L_arith) (t : trm L_arith) (q : trm L_arith) (r : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Eqn_frm a (Plus (Mult q (Succ t)) r)) (Le q a).
Proof.
  eapply ImplicationI. eapply ImplicationE with (A := Le q (Plus (Mult q (Succ t)) r)).
  - eapply Le_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply ImplicationE with (A := Le (Mult q (Succ t)) (Plus (Mult q (Succ t)) r)).
    + eapply ImplicationE with (A := Le q (Mult q (Succ t))).
      * eapply proves_insert. eapply PA_le_trans.
      * eapply proves_insert. eapply PA_le_mul_succ.
    + eapply proves_insert. eapply PA_le_add.
Qed.

Theorem PA_beta_total
  : FolTheory.ofTheory PA_rec ⊢ Exs_frm 4 (beta_frm 3 (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 4)).
Proof.
  set (s := cons_subst 0 (Succ (Mult (Succ (Var_trm 2)) (Var_trm 1))) (one_subst 1 (Var_trm 0))).
  assert (DIV : FolTheory.ofTheory PA_rec ⊢ subst_frm s (division_frm (Var_trm 1))).
  { eapply ImplicationE with (A := Lt Zero (Succ (Mult (Succ (Var_trm 2)) (Var_trm 1)))).
    - exact (PA_division_at (Var_trm 0) (Succ (Mult (Succ (Var_trm 2)) (Var_trm 1)))).
    - eapply PA_zero_le.
  }
  unfold division_frm in DIV.
  eapply for_Exs_subst_E with (s := s) (x := 2) (y := 5) (PROVE := DIV).
  - intros p IN. eapply ofTheory_closed. exact IN.
  - reflexivity.
  - reflexivity.
  - eapply for_Exs_subst_E with (s := cons_subst 2 (Var_trm 5) s) (x := 3) (y := 6) (p := Con_frm (Eqn_frm (Var_trm 1) (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))) (Lt (Var_trm 3) (Var_trm 0))).
    + intros p IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst p. reflexivity.
      * eapply ofTheory_closed. exact IN.
    + reflexivity.
    + reflexivity.
    + eapply proves_insert_hyp.
    + eapply ExistentialI with (t := Var_trm 6).
      assert (ALPHA : subst_frm (one_subst 4 (Var_trm 6)) (beta_frm 3 (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 4)) ≡ beta_frm 3 (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 6)).
      { unfold beta_frm, Con_frm, bounded_Exs.
        repeat first [rewrite subst_frm_Neg | rewrite subst_frm_Imp].
        rewrite subst_All_fresh_alpha with (x := 4) (y := 3) by easy. reflexivity.
      }
      rewrite ALPHA. unfold beta_frm. eapply ConjunctionI.
      * eapply ConjunctionE2. eapply proves_insert_hyp.
      * eapply bounded_Exs_intro with (u := Var_trm 5).
        { reflexivity. }
        { eapply ImplicationE.
          - do 2 eapply proves_insert. eapply PA_quotient_bound with (t := Mult (Succ (Var_trm 2)) (Var_trm 1)) (r := Var_trm 6).
          - eapply ConjunctionE1. eapply proves_insert_hyp.
        }
        { eapply ConjunctionE1. eapply proves_insert_hyp. }
Qed.

Lemma PA_remainder_bound (a : trm L_arith) (t : trm L_arith) (q : trm L_arith) (r : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Eqn_frm a (Plus (Mult q t) r)) (Le r a).
Proof.
  eapply ImplicationI. eapply ImplicationE with (A := Le r (Plus r (Mult q t))).
  - eapply Le_cong; [eapply EquationI | ].
    eapply proves_transitivity with (t2 := Plus (Mult q t) r).
    + eapply proves_insert. eapply PA_add_comm.
    + eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply proves_insert. eapply PA_le_add.
Qed.

(** ** Multiples *)

(** Variables 3 and 4 bind the index and quotient. The first argument is
    the number of positive divisors; the second is the common multiple. *)
Definition common_multiple_matrix (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  bounded_All 3 t (Exs_frm 4 (Eqn_frm t' (Mult (Succ (Var_trm 3)) (Var_trm 4)))).

(** Variable 2 binds the common multiple. Variables 0 and 1 are used for
    the index bound and the strict lower bound in the main theorem. *)
Definition common_multiple_frm (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  Exs_frm 2 (Con_frm (Lt t' (Var_trm 2)) (common_multiple_matrix t (Var_trm 2))).

Definition successor_multiple_frm (t : trm L_arith) : frm L_arith :=
  Exs_frm 2 (common_multiple_matrix t (Succ (Var_trm 2))).

Lemma common_multiple_matrix_subst (x : ivar) (u : trm L_arith) (t : trm L_arith) (t' : trm L_arith)
  (NE : x <> 3)
  (NE' : x <> 4)
  (FRESH : is_free_in_trm 3 u = false)
  (FRESH' : is_free_in_trm 4 u = false)
  : subst_frm (one_subst x u) (common_multiple_matrix t t') ≡ common_multiple_matrix (subst_trm (one_subst x u) t) (subst_trm (one_subst x u) t').
Proof.
  assert (EQ3 : one_subst x u 3 = Var_trm 3).
  { unfold one_subst. rewrite cons_subst_other; [reflexivity | lia]. }
  assert (EQ4 : one_subst x u 4 = Var_trm 4).
  { unfold one_subst. rewrite cons_subst_other; [reflexivity | lia]. }
  unfold common_multiple_matrix, bounded_All.
  rewrite subst_All_fresh_alpha with (x := x) (y := 3) by assumption.
  eapply alpha_equiv_All_frm_intro. rewrite subst_frm_Imp, subst_frm_Lt, subst_trm_Var', EQ3.
  eapply alpha_Imp_frm; [reflexivity | ].
  rewrite subst_Exs_fresh_alpha with (x := x) (y := 4) by assumption.
  eapply alpha_Neg_frm. eapply alpha_equiv_All_frm_intro. eapply alpha_Neg_frm.
  rewrite subst_frm_Eqn, subst_trm_Mult, subst_trm_Succ. do 2 rewrite subst_trm_Var'. rewrite EQ3, EQ4. reflexivity.
Qed.

Lemma successor_multiple_subst (t : trm L_arith)
  (FRESH2 : is_free_in_trm 2 t = false)
  (FRESH3 : is_free_in_trm 3 t = false)
  (FRESH4 : is_free_in_trm 4 t = false)
  : subst_frm (one_subst 0 t) (successor_multiple_frm (Var_trm 0)) ≡ successor_multiple_frm t.
Proof.
  unfold successor_multiple_frm. rewrite subst_Exs_fresh_alpha with (x := 0) (y := 2) by congruence.
  eapply alpha_Neg_frm. eapply alpha_equiv_All_frm_intro. eapply alpha_Neg_frm.
  rewrite common_multiple_matrix_subst by congruence. reflexivity.
Qed.

Lemma PA_successor_multiple_step (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Succ (Plus t' (Mult t (Succ t')))) (Mult (Succ t) (Succ t')).
Proof.
  eapply proves_symmetry. eapply proves_transitivity with (t2 := Plus (Mult t (Succ t')) (Succ t')).
  - eapply PA_mul_succ_l.
  - eapply proves_transitivity with (t2 := Plus (Succ t') (Mult t (Succ t'))).
    + eapply PA_add_comm.
    + eapply PA_add_succ_l.
Qed.

Theorem PA_successor_common_multiple
  : FolTheory.ofTheory PA_rec ⊢ successor_multiple_frm (Var_trm 0).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite successor_multiple_subst by reflexivity. unfold successor_multiple_frm.
    eapply ExistentialI with (t := Zero). rewrite common_multiple_matrix_subst by easy.
    change (FolTheory.ofTheory PA_rec ⊢ common_multiple_matrix Zero (Succ Zero)).
    unfold common_multiple_matrix, bounded_All. eapply for_All_I.
    + intros p IN. eapply ofTheory_closed. exact IN.
    + eapply ImplicationI. eapply ContradictionE. eapply ContradictionI with (A := Lt (Var_trm 3) Zero).
      * eapply proves_insert_hyp.
      * eapply proves_insert. eapply PA_from_Q. eapply Q7_inst.
  - rewrite successor_multiple_subst by reflexivity.
    eapply ExistentialE_self with (x := 2) (p := common_multiple_matrix (Var_trm 0) (Succ (Var_trm 2))).
    + intros p IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst p. reflexivity.
      * eapply ofTheory_closed. exact IN.
    + reflexivity.
    + eapply proves_insert_hyp.
    + unfold successor_multiple_frm. eapply ExistentialI with (t := Plus (Var_trm 2) (Mult (Var_trm 0) (Succ (Var_trm 2)))).
      rewrite common_multiple_matrix_subst by easy.
      change (E.insert (common_multiple_matrix (Var_trm 0) (Succ (Var_trm 2))) (E.insert (successor_multiple_frm (Var_trm 0)) (FolTheory.ofTheory PA_rec)) ⊢ common_multiple_matrix (Succ (Var_trm 0)) (Succ (Plus (Var_trm 2) (Mult (Var_trm 0) (Succ (Var_trm 2)))))).
      set (Gamma := E.insert (common_multiple_matrix (Var_trm 0) (Succ (Var_trm 2))) (E.insert (successor_multiple_frm (Var_trm 0)) (FolTheory.ofTheory PA_rec))).
      assert (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma).
      { intros p IN. unfold Gamma. do 2 (rewrite E.in_insert_iff; right). exact IN. }
      unfold common_multiple_matrix at 1. unfold bounded_All. eapply for_All_I.
      * intros p IN. unfold Gamma in IN. rewrite !E.in_insert_iff in IN. destruct IN as [EQ | [EQ | IN]].
        { subst p. reflexivity. }
        { subst p. reflexivity. }
        { eapply ofTheory_closed. exact IN. }
      * eapply ImplicationI. eapply DisjunctionE with (A := Lt (Var_trm 3) (Var_trm 0)) (B := Eqn_frm (Var_trm 3) (Var_trm 0)).
        { eapply BiconditionalE1.
          - eapply proves_insert. eapply extend_proves; [exact EXTENDS | ]. eapply PA_from_Q. eapply Q8_inst.
          - eapply proves_insert_hyp.
        }
        { eapply ExistentialE_self with (x := 4) (p := Eqn_frm (Succ (Var_trm 2)) (Mult (Succ (Var_trm 3)) (Var_trm 4))).
          - intros p IN. rewrite !E.in_insert_iff in IN. destruct IN as [EQ | [EQ | IN]].
            + subst p. reflexivity.
            + subst p. reflexivity.
            + unfold Gamma in IN. rewrite !E.in_insert_iff in IN. destruct IN as [EQ | [EQ | IN]].
              * subst p. reflexivity.
              * subst p. reflexivity.
              * eapply ofTheory_closed. exact IN.
          - reflexivity.
          - eapply ImplicationE with (A := Lt (Var_trm 3) (Var_trm 0)).
            + eapply UniversalE_self with (x := 3). do 2 eapply proves_insert. unfold Gamma. eapply proves_insert_hyp.
            + eapply proves_insert_hyp.
          - eapply ExistentialI with (t := Mult (Succ (Var_trm 0)) (Var_trm 4)).
            change (E.insert (Eqn_frm (Succ (Var_trm 2)) (Mult (Succ (Var_trm 3)) (Var_trm 4))) (E.insert (Lt (Var_trm 3) (Var_trm 0)) (E.insert (Lt (Var_trm 3) (Succ (Var_trm 0))) Gamma)) ⊢ Eqn_frm (Succ (Plus (Var_trm 2) (Mult (Var_trm 0) (Succ (Var_trm 2))))) (Mult (Succ (Var_trm 3)) (Mult (Succ (Var_trm 0)) (Var_trm 4)))).
            eapply proves_transitivity with (t2 := Mult (Succ (Var_trm 0)) (Succ (Var_trm 2))).
            + do 3 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_successor_multiple_step].
            + eapply proves_transitivity with (t2 := Mult (Succ (Var_trm 0)) (Mult (Succ (Var_trm 3)) (Var_trm 4))).
              * eapply Mult_cong; [eapply EquationI | eapply proves_insert_hyp].
              * do 3 eapply proves_insert. eapply extend_proves; [exact EXTENDS | pa_ring].
        }
        { eapply ExistentialI with (t := Succ (Var_trm 2)).
          change (E.insert (Eqn_frm (Var_trm 3) (Var_trm 0)) (E.insert (Lt (Var_trm 3) (Succ (Var_trm 0))) Gamma) ⊢ Eqn_frm (Succ (Plus (Var_trm 2) (Mult (Var_trm 0) (Succ (Var_trm 2))))) (Mult (Succ (Var_trm 3)) (Succ (Var_trm 2)))).
          eapply proves_transitivity with (t2 := Mult (Succ (Var_trm 0)) (Succ (Var_trm 2))).
          - do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_successor_multiple_step].
          - eapply Mult_cong; [ | eapply EquationI]. eapply Succ_cong. eapply proves_symmetry. eapply proves_insert_hyp.
        }
Qed.

Lemma _subst_one_trm_fresh (x : ivar) (u : trm L_arith) (t : trm L_arith)
  (FRESH : is_free_in_trm x t = false)
  : subst_trm (one_subst x u) t = t.
Proof.
  eapply subst_nil_trm. intros z FREE. unfold one_subst. rewrite cons_subst_other; [reflexivity | ].
  intros EQ. subst z. rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma PA_common_multiple_scale (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (FRESH3 : is_not_free_in_frms 3 Gamma)
  (FRESH4 : is_not_free_in_frms 4 Gamma)
  (FRESH_t : is_free_in_trm 4 t = false)
  (FRESH_t' : is_free_in_trm 4 t' = false)
  (FRESH_u : is_free_in_trm 4 u = false)
  (MULTIPLE : Gamma ⊢ common_multiple_matrix t t')
  : Gamma ⊢ common_multiple_matrix t (Mult u t').
Proof.
  unfold common_multiple_matrix, bounded_All. eapply for_All_I; [exact FRESH3 | ]. eapply ImplicationI.
  eapply ExistentialE_self with (x := 4) (p := Eqn_frm t' (Mult (Succ (Var_trm 3)) (Var_trm 4))).
  - intros p IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
    + subst p. rewrite is_free_in_frm_Lt, FRESH_t. reflexivity.
    + eapply FRESH4. exact IN.
  - eapply Exs_bound_closed.
  - eapply ImplicationE with (A := Lt (Var_trm 3) t).
    + eapply UniversalE_self with (x := 3). eapply proves_insert. exact MULTIPLE.
    + eapply proves_insert_hyp.
  - eapply ExistentialI with (t := Mult u (Var_trm 4)).
    rewrite subst_frm_Eqn, !subst_trm_Mult, subst_trm_Succ.
    rewrite _subst_one_trm_fresh with (t := u) by exact FRESH_u.
    rewrite _subst_one_trm_fresh with (t := t') by exact FRESH_t'.
    change (E.insert (Eqn_frm t' (Mult (Succ (Var_trm 3)) (Var_trm 4))) (E.insert (Lt (Var_trm 3) t) Gamma) ⊢ Eqn_frm (Mult u t') (Mult (Succ (Var_trm 3)) (Mult u (Var_trm 4)))).
    eapply proves_transitivity with (t2 := Mult u (Mult (Succ (Var_trm 3)) (Var_trm 4))).
    + eapply Mult_cong; [eapply EquationI | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | pa_ring].
Qed.

Lemma PA_scaled_multiple_bound (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Lt t (Mult (Succ t) (Succ t')).
Proof.
  eapply ImplicationE with (A := Lt t (Plus t (Succ (Mult (Succ t) t')))).
  - eapply Lt_cong; [eapply EquationI | ]. eapply proves_symmetry.
    eapply proves_transitivity with (t2 := Plus (Mult (Succ t) t') (Succ t)).
    + eapply PA_from_Q. eapply Q6_inst.
    + eapply proves_transitivity with (t2 := Plus (Succ t) (Mult (Succ t) t')).
      * eapply PA_add_comm.
      * eapply proves_transitivity with (t2 := Succ (Plus t (Mult (Succ t) t'))).
        { eapply PA_add_succ_l. }
        { eapply proves_symmetry. eapply PA_from_Q. eapply Q4_inst. }
  - eapply PA_lt_add_succ.
Qed.

Theorem PA_common_multiple_total
  : FolTheory.ofTheory PA_rec ⊢ common_multiple_frm (Var_trm 0) (Var_trm 1).
Proof.
  eapply ExistentialE_self with (x := 2) (p := common_multiple_matrix (Var_trm 0) (Succ (Var_trm 2))).
  - intros p IN. eapply ofTheory_closed. exact IN.
  - reflexivity.
  - eapply PA_successor_common_multiple.
  - unfold common_multiple_frm. eapply ExistentialI with (t := Mult (Succ (Var_trm 1)) (Succ (Var_trm 2))).
    change (E.insert (common_multiple_matrix (Var_trm 0) (Succ (Var_trm 2))) (FolTheory.ofTheory PA_rec) ⊢ Con_frm (Lt (Var_trm 1) (Mult (Succ (Var_trm 1)) (Succ (Var_trm 2)))) (subst_frm (one_subst 2 (Mult (Succ (Var_trm 1)) (Succ (Var_trm 2)))) (common_multiple_matrix (Var_trm 0) (Var_trm 2)))).
    eapply ConjunctionI.
    + eapply proves_insert. eapply PA_scaled_multiple_bound.
    + rewrite common_multiple_matrix_subst by easy.
      change (E.insert (common_multiple_matrix (Var_trm 0) (Succ (Var_trm 2))) (FolTheory.ofTheory PA_rec) ⊢ common_multiple_matrix (Var_trm 0) (Mult (Succ (Var_trm 1)) (Succ (Var_trm 2)))).
      eapply PA_common_multiple_scale.
      * intros p IN. rewrite E.in_insert_iff. now right.
      * intros p IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
        { subst p. reflexivity. }
        { eapply ofTheory_closed. exact IN. }
      * intros p IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
        { subst p. reflexivity. }
        { eapply ofTheory_closed. exact IN. }
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * eapply proves_insert_hyp.
Qed.

Corollary PA_common_multiple_at (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (one_subst 1 t')) (common_multiple_frm (Var_trm 0) (Var_trm 1)).
Proof.
  eapply PA_substitutivity. eapply PA_common_multiple_total.
Qed.

(** ** Certificates *)

(** A polarity derivation records syntactically how a certificate bound
    occurs. Its soundness is proved in PA_rec before it is applied to certificates. *)
Inductive bound_polarity (x : ivar) : bool -> frm L_arith -> Prop :=
  | bound_polarity_fresh (b : bool) (p : frm L_arith)
    (FRESH : is_free_in_frm x p = false)
    : bound_polarity x b p
  | bound_polarity_Le (t : trm L_arith)
    (FRESH : is_free_in_trm x t = false)
    : bound_polarity x true (Le t (Var_trm x))
  | bound_polarity_Neg (b : bool) (p : frm L_arith)
    (POLARITY : bound_polarity x (negb b) p)
    : bound_polarity x b (Neg_frm p)
  | bound_polarity_Imp (b : bool) (p : frm L_arith) (p' : frm L_arith)
    (POLARITY : bound_polarity x (negb b) p)
    (POLARITY' : bound_polarity x b p')
    : bound_polarity x b (Imp_frm p p')
  | bound_polarity_All (b : bool) (y : ivar) (p : frm L_arith)
    (NE : y <> x)
    (POLARITY : bound_polarity x b p)
    : bound_polarity x b (All_frm y p).

Lemma for_All_subst_E (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (x : ivar) (p : frm L_arith) (t : trm L_arith)
  (PROVE : Gamma ⊢ subst_frm s (All_frm x p))
  : Gamma ⊢ subst_frm (cons_subst x t s) p.
Proof.
  change (Gamma ⊢ All_frm (chi_frm s (All_frm x p)) (subst_frm (cons_subst x (Var_trm (chi_frm s (All_frm x p))) s) p)) in PROVE.
  pose proof (for_All_E _ t _ Gamma PROVE) as INST. rewrite subst_frm_cons_chi in INST. exact INST.
Qed.

Lemma subst_list_template (s : subst L_arith) (p : frm L_arith) (ts : list (trm L_arith))
  (FREE : forall z : ivar, is_free_in_frm z p = true -> z < length ts)
  : subst_frm s (subst_frm (list_subst ts) p) = subst_frm (list_subst (map (subst_trm s) ts)) p.
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z IN.
  obtain LT with IN by FREE. unfold subst_compose, list_subst.
  rewrite <- map_nth with (f := subst_trm s) (l := ts) (d := Var_trm z) (n := z). eapply nth_indep. rewrite length_map. exact LT.
Qed.

Lemma list_template_fresh (p : frm L_arith) (ts : list (trm L_arith)) (z : ivar)
  (FREE : forall x : ivar, is_free_in_frm x p = true -> x < length ts)
  (FRESH : Forall (fun t : trm L_arith => is_free_in_trm z t = false) ts)
  : is_free_in_frm z (subst_frm (list_subst ts) p) = false.
Proof.
  rewrite <- frm_is_fresh_in_subst_iff. unfold frm_is_fresh_in_subst. rewrite forallb_forall.
  intros x IN. unfold compose. rewrite negb_true_iff. rewrite fv_is_free_in_frm in IN.
  obtain LT with IN by FREE. rewrite Forall_forall in FRESH. unfold list_subst. eapply FRESH. eapply nth_In. exact LT.
Qed.

Lemma bound_polarity_Con (x : ivar) (p : frm L_arith) (p' : frm L_arith)
  (POLARITY : bound_polarity x true p)
  (POLARITY' : bound_polarity x true p')
  : bound_polarity x true (Con_frm p p').
Proof.
  unfold Con_frm. eapply bound_polarity_Neg. eapply bound_polarity_Imp; [exact POLARITY | ].
  eapply bound_polarity_Neg. exact POLARITY'.
Qed.

Lemma bound_polarity_bounded_Exs (x : ivar) (y : ivar) (p : frm L_arith)
  (NE : y <> x)
  (POLARITY : bound_polarity x true p)
  : bound_polarity x true (bounded_Exs y (Succ (Var_trm x)) p).
Proof.
  unfold bounded_Exs. eapply bound_polarity_Neg. eapply bound_polarity_All; [exact NE | ].
  eapply bound_polarity_Imp.
  - eapply bound_polarity_Le. eapply is_free_in_trm_Var'. lia.
  - eapply bound_polarity_Neg. exact POLARITY.
Qed.

Lemma bound_polarity_bounded_All (x : ivar) (y : ivar) (t : trm L_arith) (p : frm L_arith)
  (NE : y <> x)
  (FRESH : is_free_in_trm x t = false)
  (POLARITY : bound_polarity x true p)
  : bound_polarity x true (bounded_All y t p).
Proof.
  unfold bounded_All. eapply bound_polarity_All; [exact NE | ]. eapply bound_polarity_Imp; [ | exact POLARITY].
  eapply bound_polarity_fresh. change ((y =? x) || (is_free_in_trm x t || false) = false).
  rewrite FRESH. assert (EQ : (y =? x) = false) by now rewrite Nat.eqb_neq. rewrite EQ. reflexivity.
Qed.

Corollary bound_polarity_bounded_All_Var (x : ivar) (y : ivar) (z : ivar) (p : frm L_arith)
  (NE : y <> x)
  (NE' : z <> x)
  (POLARITY : bound_polarity x true p)
  : bound_polarity x true (bounded_All y (Var_trm z) p).
Proof.
  eapply bound_polarity_bounded_All; [exact NE | | exact POLARITY]. eapply is_free_in_trm_Var'. lia.
Qed.

Ltac cert_bound_polarity_step :=
  first
    [ solve [eapply bound_polarity_fresh; repeat cert_frm_fresh_step]
    | eapply bound_polarity_Con
    | eapply bound_polarity_bounded_Exs; [lia | ]
    | eapply bound_polarity_bounded_All_Var; [lia | lia | ] ].

(** Equality of substituted parameters can be used inside certificates,
    including when the parameters are outputs of earlier computations. *)
Lemma proves_cons_subst_eqn (Gamma : ensemble (frm L_arith)) (p : frm L_arith) (s : subst L_arith) (x : ivar) (t : trm L_arith) (t' : trm L_arith)
  (EQ : Gamma ⊢ Eqn_frm t t')
  : Gamma ⊢ Imp_frm (subst_frm (cons_subst x t s) p) (subst_frm (cons_subst x t' s) p).
Proof.
  pose proof (proves_eqn_frm (subst_frm (cons_subst x (Var_trm (chi_frm s (All_frm x p))) s) p) t t' Gamma (chi_frm s (All_frm x p)) EQ) as CONG.
  rewrite subst_frm_cons_chi, subst_frm_cons_chi in CONG. exact CONG.
Qed.

Lemma proves_subst_eqn_below (Gamma : ensemble (frm L_arith)) (n : nat) (p : frm L_arith) (s : subst L_arith) (s' : subst L_arith)
  (EQUAL : forall z : ivar, z < n -> Gamma ⊢ Eqn_frm (s z) (s' z))
  (SAME : forall z : ivar, n <= z -> s z = s' z)
  : Gamma ⊢ Imp_frm (subst_frm s p) (subst_frm s' p).
Proof.
  revert s s' EQUAL SAME. induction n as [ | n IH]; intros s s' EQUAL SAME.
  - assert (EQ : subst_frm s p = subst_frm s' p).
    { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z _. eapply SAME. lia. }
    rewrite EQ. eapply ImplicationI. eapply proves_insert_hyp.
  - set (s'' := cons_subst n (s' n) s).
    assert (EQUAL' : forall z : ivar, z < n -> Gamma ⊢ Eqn_frm (s'' z) (s' z)).
    { intros z LT. unfold s''. rewrite cons_subst_other by lia. eapply EQUAL. lia. }
    assert (SAME' : forall z : ivar, n <= z -> s'' z = s' z).
    { intros z LE. unfold s''. destruct (Nat.eq_dec z n) as [EQ | NE].
      - subst z. eapply cons_subst_same.
      - rewrite cons_subst_other by exact NE. eapply SAME. lia.
    }
    pose proof (IH s'' s' EQUAL' SAME') as STEP.
    assert (FIRST : Gamma ⊢ Imp_frm (subst_frm s p) (subst_frm s'' p)).
    { replace (subst_frm s p) with (subst_frm (cons_subst n (s n) s) p).
      - unfold s''. eapply proves_cons_subst_eqn. eapply EQUAL. lia.
      - eapply equiv_subst_in_frm_implies_subst_frm_same. intros z _.
        destruct (Nat.eq_dec z n) as [EQ | NE].
        + subst z. eapply cons_subst_same.
        + eapply cons_subst_other. exact NE.
    }
    eapply ImplicationI. eapply ImplicationE.
    + eapply proves_insert. exact STEP.
    + eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply proves_insert. exact FIRST.
Qed.

Lemma proves_scoped_subst_eqn (Gamma : ensemble (frm L_arith)) (n : nat) (p : frm L_arith) (s : subst L_arith) (s' : subst L_arith)
  (SCOPE : forall z : ivar, is_free_in_frm z p = true -> z < n)
  (EQUAL : forall z : ivar, z < n -> Gamma ⊢ Eqn_frm (s z) (s' z))
  : Gamma ⊢ Imp_frm (subst_frm s p) (subst_frm s' p).
Proof.
  set (s'' := fun z : ivar => if z <? n then s z else Var_trm z).
  set (s''' := fun z : ivar => if z <? n then s' z else Var_trm z).
  assert (EQ : subst_frm s p = subst_frm s'' p).
  { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. obtain LT with FREE by SCOPE.
    unfold s''. assert (TEST : (z <? n) = true) by now rewrite Nat.ltb_lt. rewrite TEST. reflexivity.
  }
  assert (EQ' : subst_frm s' p = subst_frm s''' p).
  { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. obtain LT with FREE by SCOPE.
    unfold s'''. assert (TEST : (z <? n) = true) by now rewrite Nat.ltb_lt. rewrite TEST. reflexivity.
  }
  rewrite EQ, EQ'. eapply proves_subst_eqn_below with (n := n).
  - intros z LT. unfold s'', s'''. assert (TEST : (z <? n) = true) by now rewrite Nat.ltb_lt. rewrite TEST. eapply EQUAL. exact LT.
  - intros z LE. unfold s'', s'''. assert (TEST : (z <? n) = false) by now rewrite Nat.ltb_ge. rewrite TEST. reflexivity.
Qed.

Lemma cert_subst_eqn (k : nat) (p : MuRec k) (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (s' : subst L_arith)
  (EQUAL : forall z : ivar, z <= S k -> Gamma ⊢ Eqn_frm (s z) (s' z))
  (CERT : Gamma ⊢ subst_frm s (cert_frm p))
  : Gamma ⊢ subst_frm s' (cert_frm p).
Proof.
  eapply ImplicationE; [ | exact CERT]. eapply proves_scoped_subst_eqn with (n := S (S k)).
  - intros z FREE. obtain LE with FREE by cert_frm_free. lia.
  - intros z LT. eapply EQUAL. lia.
Qed.

Lemma cert_functional_apply (k : nat) (p : MuRec k) (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (s' : subst L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < k -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm p)) (Imp_frm (subst_frm r' (cert_frm p)) (Eqn_frm (r k) (r' k))))
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (EQUAL : forall z : ivar, z < k -> Gamma ⊢ Eqn_frm (s z) (s' z))
  (CERT : Gamma ⊢ subst_frm s (cert_frm p))
  (CERT' : Gamma ⊢ subst_frm s' (cert_frm p))
  : Gamma ⊢ Eqn_frm (s k) (s' k).
Proof.
  set (r := fun z : ivar => if z <? k then s z else s' z).
  assert (SAME : forall z : ivar, z < k -> s z = r z).
  { intros z LT. unfold r. assert (TEST : (z <? k) = true) by now rewrite Nat.ltb_lt. rewrite TEST. reflexivity. }
  pose proof (FUNCTIONAL s r SAME) as FUNC.
  assert (OUT : r k = s' k).
  { unfold r. rewrite Nat.ltb_irrefl. reflexivity. }
  rewrite OUT in FUNC. eapply ImplicationE.
  - eapply ImplicationE; [ | exact CERT]. eapply extend_proves; [exact EXTENDS | exact FUNC].
  - eapply cert_subst_eqn; [ | exact CERT'].
    intros z LE. unfold r. destruct (z <? k) eqn: TEST.
    + rewrite Nat.ltb_lt in TEST. eapply proves_symmetry. eapply EQUAL. exact TEST.
    + eapply EquationI.
Qed.

Lemma cert_reloc_functional_apply (k : nat) (p : MuRec k) (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (s' : subst L_arith) (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (out : trm L_arith) (out' : trm L_arith) (bnd : trm L_arith) (bnd' : trm L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < k -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm p)) (Imp_frm (subst_frm r' (cert_frm p)) (Eqn_frm (r k) (r' k))))
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (LEN : length ins = k)
  (LEN' : length ins' = k)
  (EQUAL : forall z : ivar, z < k -> Gamma ⊢ Eqn_frm (subst_trm s (nth z ins Zero)) (subst_trm s' (nth z ins' Zero)))
  (CERT : Gamma ⊢ subst_frm s (reloc_frm (cert_frm p) ins out bnd))
  (CERT' : Gamma ⊢ subst_frm s' (reloc_frm (cert_frm p) ins' out' bnd'))
  : Gamma ⊢ Eqn_frm (subst_trm s out) (subst_trm s' out').
Proof.
  unfold reloc_frm in CERT, CERT'. rewrite <- subst_compose_frm_spec in CERT, CERT'.
  assert (EQUAL' : forall z : ivar, z < k -> Gamma ⊢ Eqn_frm (subst_compose (list_subst (ins ++ [out; bnd])) s z) (subst_compose (list_subst (ins' ++ [out'; bnd'])) s' z)).
  { intros z LT. unfold subst_compose, list_subst. rewrite app_nth1 by lia. rewrite app_nth1 by lia.
    assert (INDEX : z < length ins) by lia. assert (INDEX' : z < length ins') by lia.
    replace (nth z ins (Var_trm z)) with (nth z ins Zero) by now eapply nth_indep.
    replace (nth z ins' (Var_trm z)) with (nth z ins' Zero) by now eapply nth_indep.
    eapply EQUAL. exact LT.
  }
  pose proof (cert_functional_apply k p Gamma _ _ FUNCTIONAL EXTENDS EQUAL' CERT CERT') as EQ.
  unfold subst_compose, list_subst in EQ. rewrite app_nth2 in EQ by lia. rewrite app_nth2 in EQ by lia.
  rewrite LEN, LEN', Nat.sub_diag in EQ. exact EQ.
Qed.

(** The additional hypotheses in these elimination rules are finite. Fresh
    names are chosen from their syntax, so callers may use arbitrary terms. *)
Fixpoint PA_context (ps : list (frm L_arith)) : ensemble (frm L_arith) :=
  match ps with
  | [] => FolTheory.ofTheory PA_rec
  | p :: ps' => E.insert p (PA_context ps')
  end.

Fixpoint PA_context_last (ps : list (frm L_arith)) : nat :=
  match ps with
  | [] => 0
  | p :: ps' => max (last_ivar_frm p) (PA_context_last ps')
  end.

Lemma PA_context_extends (ps : list (frm L_arith))
  : FolTheory.ofTheory PA_rec \subseteq PA_context ps.
Proof.
  induction ps as [ | p ps IH]; intros q IN; simpl.
  - exact IN.
  - rewrite E.in_insert_iff. right. eapply IH. exact IN.
Qed.

Lemma PA_context_fresh (ps : list (frm L_arith)) (z : ivar)
  (LT : PA_context_last ps < z)
  : is_not_free_in_frms z (PA_context ps).
Proof.
  intros p IN.
  revert p IN. induction ps as [ | p' ps IH]; intros p IN; simpl in LT, IN.
  - eapply GodelRosser.ofTheory_closed. exact IN.
  - rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
    + subst p. eapply last_ivar_frm_gt. lia.
    + eapply IH; [lia | exact IN].
Qed.

Lemma PA_All_subst_intro (ps : list (frm L_arith)) (s : subst L_arith) (x : ivar) (p : frm L_arith)
  (PROVE : forall t : trm L_arith, PA_context ps ⊢ subst_frm (cons_subst x t s) p)
  : PA_context ps ⊢ subst_frm s (All_frm x p).
Proof.
  set (y := S (max (PA_context_last ps) (last_ivar_frm (subst_frm s (All_frm x p))))).
  change (PA_context ps ⊢ All_frm (chi_frm s (All_frm x p)) (subst_frm (cons_subst x (Var_trm (chi_frm s (All_frm x p))) s) p)).
  eapply for_All_I' with (y := y).
  - eapply PA_context_fresh. unfold y. lia.
  - eapply last_ivar_frm_gt. unfold y. change (last_ivar_frm (subst_frm s (All_frm x p)) < S (max (PA_context_last ps) (last_ivar_frm (subst_frm s (All_frm x p))))). lia.
  - rewrite subst_frm_cons_chi. eapply PROVE.
Qed.

Lemma for_Exs_subst_I (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (x : ivar) (p : frm L_arith) (t : trm L_arith)
  (PROVE : Gamma ⊢ subst_frm (cons_subst x t s) p)
  : Gamma ⊢ subst_frm s (Exs_frm x p).
Proof.
  set (chi := chi_frm s (All_frm x (Neg_frm p))).
  change (Gamma ⊢ Exs_frm chi (subst_frm (cons_subst x (Var_trm chi) s) p)).
  eapply ExistentialI with (t := t).
  pose proof (subst_frm_cons_chi s x (Neg_frm p) t) as EQ. fold chi in EQ.
  change (Neg_frm (subst_frm (one_subst chi t) (subst_frm (cons_subst x (Var_trm chi) s) p)) = Neg_frm (subst_frm (cons_subst x t s) p)) in EQ.
  injection EQ as EQ. rewrite EQ. exact PROVE.
Qed.

Lemma PA_Exs_subst_case (ps : list (frm L_arith)) (s : subst L_arith) (x : ivar) (p : frm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ subst_frm s (Exs_frm x p))
  (CASE : forall u : trm L_arith, PA_context (subst_frm (cons_subst x u s) p :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  set (y := S (max (PA_context_last ps) (max (last_ivar_frm (subst_frm s (Exs_frm x p))) (last_ivar_frm C)))).
  eapply for_Exs_subst_E with (s := s) (x := x) (y := y) (p := p).
  - eapply PA_context_fresh. unfold y. lia.
  - eapply last_ivar_frm_gt. unfold y. lia.
  - eapply last_ivar_frm_gt. unfold y. lia.
  - exact PROVE.
  - eapply CASE.
Qed.

Lemma PA_bounded_Exs_subst_case (ps : list (frm L_arith)) (s : subst L_arith) (x : ivar) (t : trm L_arith) (p : frm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ subst_frm s (bounded_Exs x t p))
  (CASE : forall u : trm L_arith, PA_context (subst_frm (cons_subst x u s) p :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := s) (x := x) (p := p).
  - eapply ImplicationE; [ | exact PROVE]. eapply extend_proves; [eapply PA_context_extends | ].
    change (FolTheory.ofTheory PA_rec ⊢ subst_frm s (Imp_frm (bounded_Exs x t p) (Exs_frm x p))).
    eapply PA_substitutivity. eapply PA_bounded_Exs_forget.
  - eapply CASE.
Qed.

(** [PA_subst_case ps ys s p C] says that in every extension of [PA_context ps],
    [C] follows from [p] under each substitution that agrees with [s] outside [ys]. *)
Definition PA_subst_case (ps : list (frm L_arith)) (ys : list ivar) (s : subst L_arith) (p : frm L_arith) (C : frm L_arith) : Prop :=
  forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall r : subst L_arith, (forall z : ivar, ~ In z ys -> r z = s z) -> PA_context ps' ⊢ subst_frm r p -> PA_context ps' ⊢ C.

Lemma PA_bounded_Exs_many_subst_case (ys : list ivar) (ps : list (frm L_arith)) (s : subst L_arith) (t : trm L_arith) (p : frm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ subst_frm s (bounded_Exs_many ys t p))
  (CASE : PA_subst_case ps ys s p C)
  : PA_context ps ⊢ C.
Proof.
  revert ps s PROVE CASE. induction ys as [ | y ys IH]; intros ps s PROVE CASE.
  - eapply CASE with (ps' := ps) (r := s); try exact PROVE.
    + intros q IN. exact IN.
    + intros z _. reflexivity.
  - eapply PA_bounded_Exs_subst_case with (s := s) (x := y) (t := t) (p := bounded_Exs_many ys t p); [exact PROVE | ].
    intros u. eapply IH; [eapply proves_insert_hyp | ]. intros ps' EXTENDS s' SAME BODY.
    eapply CASE with (ps' := ps') (r := s'); [ | | exact BODY].
    + intros q IN. eapply EXTENDS. simpl. rewrite E.in_insert_iff. right. exact IN.
    + intros z OUTSIDE. rewrite SAME.
      * eapply cons_subst_other. intros EQ. subst z. eapply OUTSIDE. now left.
      * intros IN. eapply OUTSIDE. now right.
Qed.

Lemma PA_cert_compose_functional (k : nat) (m : nat) (gs : MuRecs k m) (h : MuRec m) (s : subst L_arith) (s' : subst L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < m -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm h)) (Imp_frm (subst_frm r' (cert_frm h)) (Eqn_frm (r m) (r' m))))
  (FUNCTIONALS : forall Gamma : ensemble (frm L_arith), forall r : subst L_arith, forall r' : subst L_arith, forall off : nat, forall off' : nat, forall bnd : nat, forall bnd' : nat, FolTheory.ofTheory PA_rec \subseteq Gamma -> (forall z : ivar, z < k -> Gamma ⊢ Eqn_frm (r z) (r' z)) -> Gamma ⊢ subst_frm r (certs_frm gs off bnd) -> Gamma ⊢ subst_frm r' (certs_frm gs off' bnd') -> forall i : nat, i < m -> Gamma ⊢ Eqn_frm (r (off + i)) (r' (off' + i)))
  (SAME : forall z : ivar, z < k -> s z = s' z)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm s (cert_frm (MR_compose gs h))) (Imp_frm (subst_frm s' (cert_frm (MR_compose gs h))) (Eqn_frm (s k) (s' k))).
Proof.
  do 2 eapply ImplicationI.
  change (PA_context [subst_frm s' (cert_frm (MR_compose gs h)); subst_frm s (cert_frm (MR_compose gs h))] ⊢ Eqn_frm (s k) (s' k)).
  eapply PA_bounded_Exs_many_subst_case with (ys := seq (k + 2) (2 * m + 1)) (s := s) (t := Succ (Var_trm (S k))) (p := Con_frm (certs_frm gs (k + 2) (k + 2 + m)) (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))).
  - eapply ConjunctionE2. simpl PA_context. eapply proves_insert. eapply proves_insert_hyp.
  - intros ps EXTENDS r OUTSIDE BODY.
    eapply PA_bounded_Exs_many_subst_case with (ys := seq (k + 2) (2 * m + 1)) (s := s') (t := Succ (Var_trm (S k))) (p := Con_frm (certs_frm gs (k + 2) (k + 2 + m)) (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))).
    + eapply ConjunctionE2. eapply extend_proves; [exact EXTENDS | ]. eapply proves_insert_hyp.
    + intros ps' EXTENDS' r' OUTSIDE' BODY'.
      assert (OUT : r k = s k).
      { eapply OUTSIDE. rewrite in_seq. lia. }
      assert (OUT' : r' k = s' k).
      { eapply OUTSIDE'. rewrite in_seq. lia. }
      rewrite <- OUT, <- OUT'.
      eapply cert_reloc_functional_apply with (p := h) (s := r) (s' := r') (ins := vars (k + 2) m) (ins' := vars (k + 2) m) (out := Var_trm k) (out' := Var_trm k) (bnd := Var_trm (k + 2 + 2 * m)) (bnd' := Var_trm (k + 2 + 2 * m)).
      * exact FUNCTIONAL.
      * eapply PA_context_extends.
      * eapply length_vars.
      * eapply length_vars.
      * intros i LT. rewrite nth_vars by exact LT. repeat rewrite subst_trm_Var.
        eapply FUNCTIONALS with (bnd := k + 2 + m) (bnd' := k + 2 + m).
        { eapply PA_context_extends. }
        { intros z IN. rewrite OUTSIDE, OUTSIDE'.
          - rewrite SAME by exact IN. eapply EquationI.
          - rewrite in_seq. lia.
          - rewrite in_seq. lia.
        }
        { eapply ConjunctionE1. eapply extend_proves; [exact EXTENDS' | exact BODY]. }
        { eapply ConjunctionE1. exact BODY'. }
        { exact LT. }
      * eapply ConjunctionE2. eapply extend_proves; [exact EXTENDS' | exact BODY].
      * eapply ConjunctionE2. exact BODY'.
Qed.

Lemma PA_certs_cons_functional (k : nat) (m : nat) (g : MuRec k) (gs : MuRecs k m) (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (s' : subst L_arith) (off : nat) (off' : nat) (bnd : nat) (bnd' : nat)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < k -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm g)) (Imp_frm (subst_frm r' (cert_frm g)) (Eqn_frm (r k) (r' k))))
  (FUNCTIONALS : forall Gamma' : ensemble (frm L_arith), forall r : subst L_arith, forall r' : subst L_arith, forall off : nat, forall off' : nat, forall bnd : nat, forall bnd' : nat, FolTheory.ofTheory PA_rec \subseteq Gamma' -> (forall z : ivar, z < k -> Gamma' ⊢ Eqn_frm (r z) (r' z)) -> Gamma' ⊢ subst_frm r (certs_frm gs off bnd) -> Gamma' ⊢ subst_frm r' (certs_frm gs off' bnd') -> forall i : nat, i < m -> Gamma' ⊢ Eqn_frm (r (off + i)) (r' (off' + i)))
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (EQUAL : forall z : ivar, z < k -> Gamma ⊢ Eqn_frm (s z) (s' z))
  (CERT : Gamma ⊢ subst_frm s (certs_frm (MRs_cons g gs) off bnd))
  (CERT' : Gamma ⊢ subst_frm s' (certs_frm (MRs_cons g gs) off' bnd'))
  : forall i : nat, i < S m -> Gamma ⊢ Eqn_frm (s (off + i)) (s' (off' + i)).
Proof.
  intros [ | i] LT.
  - rewrite Nat.add_0_r, Nat.add_0_r.
    eapply cert_reloc_functional_apply with (p := g) (s := s) (s' := s') (ins := vars 0 k) (ins' := vars 0 k) (out := Var_trm off) (out' := Var_trm off') (bnd := Var_trm bnd) (bnd' := Var_trm bnd').
    + exact FUNCTIONAL.
    + exact EXTENDS.
    + eapply length_vars.
    + eapply length_vars.
    + intros z IN. rewrite nth_vars by exact IN. rewrite Nat.add_0_l. repeat rewrite subst_trm_Var. eapply EQUAL. exact IN.
    + eapply ConjunctionE1. exact CERT.
    + eapply ConjunctionE1. exact CERT'.
  - replace (off + S i) with (S off + i) by lia. replace (off' + S i) with (S off' + i) by lia.
    eapply FUNCTIONALS with (bnd := S bnd) (bnd' := S bnd').
    + exact EXTENDS.
    + exact EQUAL.
    + eapply ConjunctionE2. exact CERT.
    + eapply ConjunctionE2. exact CERT'.
    + lia.
Qed.

Lemma for_bounded_All_subst_E (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (x : ivar) (t : trm L_arith) (p : frm L_arith) (u : trm L_arith)
  (PROVE : Gamma ⊢ subst_frm s (bounded_All x t p))
  (BOUND : Gamma ⊢ Lt u (subst_trm (cons_subst x u s) t))
  : Gamma ⊢ subst_frm (cons_subst x u s) p.
Proof.
  pose proof (for_All_subst_E Gamma s x (Imp_frm (Lt (Var_trm x) t) p) u PROVE) as INST.
  change (Gamma ⊢ Imp_frm (subst_frm (cons_subst x u s) (Lt (Var_trm x) t)) (subst_frm (cons_subst x u s) p)) in INST.
  rewrite subst_frm_Lt, subst_trm_Var, cons_subst_same in INST. eapply ImplicationE; [exact INST | exact BOUND].
Qed.

Lemma PA_cert_mu_no_lt (k : nat) (g : MuRec (S k)) (ps : list (frm L_arith)) (s : subst L_arith) (s' : subst L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < S k -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm g)) (Imp_frm (subst_frm r' (cert_frm g)) (Eqn_frm (r (S k)) (r' (S k)))))
  (EQUAL : forall z : ivar, z < k -> PA_context ps ⊢ Eqn_frm (s z) (s' z))
  (CERT : PA_context ps ⊢ subst_frm s (cert_frm (MR_mu g)))
  (CERT' : PA_context ps ⊢ subst_frm s' (cert_frm (MR_mu g)))
  (LT : PA_context ps ⊢ Lt (s k) (s' k))
  : PA_context ps ⊢ Bot_frm.
Proof.
  set (A := reloc_frm (cert_frm g) (Var_trm k :: vars 0 k) Zero (Var_trm (k + 2))).
  set (B := Con_frm (Lt Zero (Var_trm (k + 5))) (reloc_frm (cert_frm g) (Var_trm (k + 3) :: vars 0 k) (Var_trm (k + 5)) (Var_trm (k + 4)))).
  set (r' := cons_subst (k + 3) (s k) s').
  assert (ZERO : PA_context ps ⊢ subst_frm s (bounded_Exs (k + 2) (Succ (Var_trm (S k))) A)).
  { eapply ConjunctionE1. eapply ConjunctionE2. exact CERT. }
  assert (MIN : PA_context ps ⊢ subst_frm r' (bounded_Exs (k + 4) (Succ (Var_trm (S k))) (bounded_Exs (k + 5) (Succ (Var_trm (S k))) B))).
  { unfold r'. eapply for_bounded_All_subst_E.
    - eapply ConjunctionE2. eapply ConjunctionE2. exact CERT'.
    - rewrite subst_trm_Var, cons_subst_other by lia. exact LT.
  }
  eapply PA_bounded_Exs_subst_case with (s := s) (x := k + 2) (t := Succ (Var_trm (S k))) (p := A); [exact ZERO | ]. intros u.
  eapply PA_bounded_Exs_subst_case with (s := r') (x := k + 4) (t := Succ (Var_trm (S k))) (p := bounded_Exs (k + 5) (Succ (Var_trm (S k))) B).
  - eapply proves_insert. exact MIN.
  - intros u'. eapply PA_bounded_Exs_subst_case with (s := cons_subst (k + 4) u' r') (x := k + 5) (t := Succ (Var_trm (S k))) (p := B); [eapply proves_insert_hyp | ]. intros v.
    assert (EQ : PA_context (subst_frm (cons_subst (k + 5) v (cons_subst (k + 4) u' r')) B :: subst_frm (cons_subst (k + 4) u' r') (bounded_Exs (k + 5) (Succ (Var_trm (S k))) B) :: subst_frm (cons_subst (k + 2) u s) A :: ps) ⊢ Eqn_frm (subst_trm (cons_subst (k + 2) u s) Zero) (subst_trm (cons_subst (k + 5) v (cons_subst (k + 4) u' r')) (Var_trm (k + 5)))).
    { eapply cert_reloc_functional_apply with (p := g) (ins := Var_trm k :: vars 0 k) (ins' := Var_trm (k + 3) :: vars 0 k) (bnd := Var_trm (k + 2)) (bnd' := Var_trm (k + 4)).
      - exact FUNCTIONAL.
      - eapply PA_context_extends.
      - simpl. rewrite length_vars. reflexivity.
      - simpl. rewrite length_vars. reflexivity.
      - intros [ | z] IN; simpl nth.
        + repeat rewrite subst_trm_Var. unfold r'. rewrite cons_subst_other by lia. rewrite cons_subst_other by lia. rewrite cons_subst_other by lia. rewrite cons_subst_same. eapply EquationI.
        + rewrite nth_vars by lia. rewrite Nat.add_0_l. repeat rewrite subst_trm_Var. unfold r'. repeat rewrite cons_subst_other by lia.
          do 3 eapply proves_insert. eapply EQUAL. lia.
      - do 2 eapply proves_insert. eapply proves_insert_hyp.
      - eapply ConjunctionE2. eapply proves_insert_hyp.
    }
    rewrite subst_trm_numeral with (n := 0) in EQ. rewrite subst_trm_Var, cons_subst_same in EQ.
    assert (POS : PA_context (subst_frm (cons_subst (k + 5) v (cons_subst (k + 4) u' r')) B :: subst_frm (cons_subst (k + 4) u' r') (bounded_Exs (k + 5) (Succ (Var_trm (S k))) B) :: subst_frm (cons_subst (k + 2) u s) A :: ps) ⊢ subst_frm (cons_subst (k + 5) v (cons_subst (k + 4) u' r')) (Lt Zero (Var_trm (k + 5)))).
    { eapply ConjunctionE1. eapply proves_insert_hyp. }
    rewrite subst_frm_Lt in POS. rewrite subst_trm_numeral with (n := 0) in POS. rewrite subst_trm_Var, cons_subst_same in POS.
    eapply ContradictionI with (A := Lt Zero Zero).
    + eapply ImplicationE with (A := Lt Zero v).
      * eapply Lt_cong; [eapply EquationI | ]. eapply proves_symmetry. exact EQ.
      * exact POS.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_irrefl].
Qed.

Lemma PA_cert_mu_functional (k : nat) (g : MuRec (S k)) (s : subst L_arith) (s' : subst L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < S k -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm g)) (Imp_frm (subst_frm r' (cert_frm g)) (Eqn_frm (r (S k)) (r' (S k)))))
  (SAME : forall z : ivar, z < k -> s z = s' z)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm s (cert_frm (MR_mu g))) (Imp_frm (subst_frm s' (cert_frm (MR_mu g))) (Eqn_frm (s k) (s' k))).
Proof.
  do 2 eapply ImplicationI.
  eapply DisjunctionE with (A := Lt (s k) (s' k)) (B := Dis_frm (Eqn_frm (s k) (s' k)) (Lt (s' k) (s k))).
  - do 2 eapply proves_insert. eapply PA_from_Q. eapply Q9_inst.
  - eapply ContradictionE.
    change (PA_context [Lt (s k) (s' k); subst_frm s' (cert_frm (MR_mu g)); subst_frm s (cert_frm (MR_mu g))] ⊢ Bot_frm).
    eapply PA_cert_mu_no_lt with (s := s) (s' := s').
    + exact FUNCTIONAL.
    + intros z LT. rewrite SAME with (z := z) by exact LT. eapply EquationI.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
  - eapply DisjunctionE with (A := Eqn_frm (s k) (s' k)) (B := Lt (s' k) (s k)); [eapply proves_insert_hyp | | ].
    + eapply proves_insert_hyp.
    + eapply ContradictionE.
      change (PA_context [Lt (s' k) (s k); Dis_frm (Eqn_frm (s k) (s' k)) (Lt (s' k) (s k)); subst_frm s' (cert_frm (MR_mu g)); subst_frm s (cert_frm (MR_mu g))] ⊢ Bot_frm).
      eapply PA_cert_mu_no_lt with (s := s') (s' := s).
      * exact FUNCTIONAL.
      * intros z LT. rewrite SAME with (z := z) by exact LT. eapply EquationI.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert_hyp.
Qed.

Lemma cert_reloc_subst (k : nat) (p : MuRec k) (s : subst L_arith) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith)
  (LEN : length ins = k)
  : subst_frm s (reloc_frm (cert_frm p) ins out bnd) = reloc_frm (cert_frm p) (map (subst_trm s) ins) (subst_trm s out) (subst_trm s bnd).
Proof.
  unfold reloc_frm. rewrite subst_list_template.
  - rewrite map_app. reflexivity.
  - intros z FREE. obtain LE with FREE by cert_frm_free. rewrite length_app, LEN. simpl. lia.
Qed.

Lemma cert_reloc_subst_eq (k : nat) (p : MuRec k) (r : subst L_arith) (s : subst L_arith) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith)
  (LEN : length ins = k)
  (INPUTS : forall z : ivar, z < k -> r z = subst_trm s (nth z ins Zero))
  (OUTPUT : r k = subst_trm s out)
  (BOUND : r (S k) = subst_trm s bnd)
  : subst_frm r (cert_frm p) = subst_frm s (reloc_frm (cert_frm p) ins out bnd).
Proof.
  unfold reloc_frm. rewrite <- subst_compose_frm_spec.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. obtain LE with FREE by cert_frm_free.
  unfold subst_compose, list_subst. destruct (lt_dec z k) as [LT | GE].
  - rewrite app_nth1 by lia. rewrite nth_indep with (d' := Zero) by lia.
    eapply INPUTS. exact LT.
  - rewrite app_nth2 by lia. rewrite LEN. destruct (Nat.eq_dec z k) as [EQ | NE].
    + subst z. rewrite Nat.sub_diag. exact OUTPUT.
    + assert (EQ : z = S k) by lia. subst z. replace (S k - k) with 1 by lia. exact BOUND.
Qed.

Lemma cert_list_bound (k : nat) (p : MuRec k) (ins : list (trm L_arith)) (out : trm L_arith) (bnd : trm L_arith)
  (LEN : length ins = k)
  : subst_frm (cons_subst (S k) bnd (list_subst (ins ++ [out]))) (cert_frm p) = reloc_frm (cert_frm p) ins out bnd.
Proof.
  unfold reloc_frm. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. obtain LE with FREE by cert_frm_free.
  destruct (Nat.eq_dec z (S k)) as [EQ | NE].
  - subst z. rewrite cons_subst_same. unfold list_subst. rewrite app_nth2 by lia. rewrite LEN. replace (S k - k) with 1 by lia. reflexivity.
  - rewrite cons_subst_other by exact NE. unfold list_subst. destruct (lt_dec z k) as [LT | GE].
    + rewrite app_nth1 by lia. rewrite app_nth1 by lia. reflexivity.
    + assert (EQ : z = k) by lia. subst z. rewrite app_nth2 by lia. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. reflexivity.
Qed.

(** ** The beta function *)

(** Substitution into a fixed beta template keeps all quotient binders
    capture-free, including when the arguments contain arbitrary variables. *)
Definition beta_at (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [a; b; i; v]) (beta_frm 4 (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3)).

Lemma beta_template_free (z : ivar)
  (FREE : is_free_in_frm z (beta_frm 4 (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3)) = true)
  : z < 4.
Proof.
  destruct (lt_dec z 4) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z (beta_frm 4 (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3)) = false).
  { eapply beta_frm_fresh; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia. }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary beta_at_subst (s : subst L_arith) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  : subst_frm s (beta_at a b i v) = beta_at (subst_trm s a) (subst_trm s b) (subst_trm s i) (subst_trm s v).
Proof.
  unfold beta_at. rewrite subst_list_template by eapply beta_template_free. reflexivity.
Qed.

Lemma beta_at_fresh (z : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (FA : is_free_in_trm z a = false)
  (FB : is_free_in_trm z b = false)
  (FI : is_free_in_trm z i = false)
  (FV : is_free_in_trm z v = false)
  : is_free_in_frm z (beta_at a b i v) = false.
Proof.
  unfold beta_at. eapply list_template_fresh.
  - eapply beta_template_free.
  - repeat econs; assumption.
Qed.

Lemma beta_at_cong (Gamma : ensemble (frm L_arith)) (a : trm L_arith) (a' : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (i : trm L_arith) (i' : trm L_arith) (v : trm L_arith) (v' : trm L_arith)
  (EA : Gamma ⊢ Eqn_frm a a')
  (EB : Gamma ⊢ Eqn_frm b b')
  (EI : Gamma ⊢ Eqn_frm i i')
  (EV : Gamma ⊢ Eqn_frm v v')
  : Gamma ⊢ Imp_frm (beta_at a b i v) (beta_at a' b' i' v').
Proof.
  unfold beta_at. eapply proves_scoped_subst_eqn with (n := 4).
  - eapply beta_template_free.
  - intros z LT. destruct z as [ | [ | [ | [ | z]]]]; try lia; assumption.
Qed.

Lemma PA_beta_subst_intro (ps : list (frm L_arith)) (s : subst L_arith) (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) (u : trm L_arith)
  (FA : is_free_in_trm q a = false)
  (FB : is_free_in_trm q b = false)
  (FI : is_free_in_trm q i = false)
  (FV : is_free_in_trm q v = false)
  (BOUND : PA_context ps ⊢ Lt (subst_trm s v) (Succ (Mult (Succ (subst_trm s i)) (subst_trm s b))))
  (EQ : PA_context ps ⊢ Eqn_frm (subst_trm s a) (Plus (Mult u (Succ (Mult (Succ (subst_trm s i)) (subst_trm s b)))) (subst_trm s v)))
  : PA_context ps ⊢ subst_frm s (beta_frm q a b i v).
Proof.
  unfold beta_frm. eapply ConjunctionI.
  - exact BOUND.
  - eapply for_bounded_Exs_I with (s := s) (y := q) (t := Succ a) (P := Eqn_frm a (Plus (Mult (Var_trm q) (Succ (Mult (Succ i) b))) v)) (u := u).
    + rewrite is_free_in_trm_Succ. exact FA.
    + eapply ImplicationE; [ | exact EQ].
      eapply extend_proves; [eapply PA_context_extends | eapply PA_quotient_bound].
    + rewrite quotient_equation_subst_cons; [exact EQ | exact FA | | exact FV].
      unfold Succ, Mult. simpl. cbn [is_free_in_trm is_free_in_trms]. rewrite FB, FI. reflexivity.
Qed.

Corollary PA_beta_at_intro (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) (q : trm L_arith)
  (BOUND : PA_context ps ⊢ Lt v (Succ (Mult (Succ i) b)))
  (EQ : PA_context ps ⊢ Eqn_frm a (Plus (Mult q (Succ (Mult (Succ i) b))) v))
  : PA_context ps ⊢ beta_at a b i v.
Proof.
  eapply PA_beta_subst_intro with (u := q); [reflexivity | reflexivity | reflexivity | reflexivity | exact BOUND | exact EQ].
Qed.

Lemma PA_beta_subst_case (ps : list (frm L_arith)) (s : subst L_arith) (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) (C : frm L_arith)
  (FA : is_free_in_trm q a = false)
  (FB : is_free_in_trm q b = false)
  (FI : is_free_in_trm q i = false)
  (FV : is_free_in_trm q v = false)
  (CERT : PA_context ps ⊢ subst_frm s (beta_frm q a b i v))
  (CASE : forall u : trm L_arith, PA_context (Eqn_frm (subst_trm s a) (Plus (Mult u (Succ (Mult (Succ (subst_trm s i)) (subst_trm s b)))) (subst_trm s v)) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_bounded_Exs_subst_case with (s := s) (x := q) (t := Succ a) (p := Eqn_frm a (Plus (Mult (Var_trm q) (Succ (Mult (Succ i) b))) v)).
  - eapply ConjunctionE2. exact CERT.
  - intros u. rewrite quotient_equation_subst_cons; [ | exact FA | | exact FV].
    + rewrite subst_trm_Succ, subst_trm_Mult, subst_trm_Succ. eapply CASE.
    + unfold Succ, Mult. simpl. cbn [is_free_in_trm is_free_in_trms]. rewrite FB, FI. reflexivity.
Qed.

Lemma PA_beta_subst_lt (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (CERT : Gamma ⊢ subst_frm s (beta_frm q a b i v))
  : Gamma ⊢ Lt (subst_trm s v) (Succ (Mult (Succ (subst_trm s i)) (subst_trm s b))).
Proof.
  change (Gamma ⊢ subst_frm s (Lt v (Succ (Mult (Succ i) b)))).
  eapply ConjunctionE1. exact CERT.
Qed.

Lemma PA_beta_subst_at (ps : list (frm L_arith)) (s : subst L_arith) (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (FA : is_free_in_trm q a = false)
  (FB : is_free_in_trm q b = false)
  (FI : is_free_in_trm q i = false)
  (FV : is_free_in_trm q v = false)
  (CERT : PA_context ps ⊢ subst_frm s (beta_frm q a b i v))
  : PA_context ps ⊢ beta_at (subst_trm s a) (subst_trm s b) (subst_trm s i) (subst_trm s v).
Proof.
  eapply PA_beta_subst_case; [exact FA | exact FB | exact FI | exact FV | exact CERT | ].
  intros u. eapply PA_beta_at_intro with (q := u).
  - eapply proves_insert. eapply PA_beta_subst_lt. exact CERT.
  - eapply proves_insert_hyp.
Qed.

Corollary PA_beta_at_case (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) (C : frm L_arith)
  (CERT : PA_context ps ⊢ beta_at a b i v)
  (CASE : forall u : trm L_arith, PA_context (Eqn_frm a (Plus (Mult u (Succ (Mult (Succ i) b))) v) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_beta_subst_case with (s := list_subst [a; b; i; v]) (q := 4) (a := Var_trm 0) (b := Var_trm 1) (i := Var_trm 2) (v := Var_trm 3); [reflexivity | reflexivity | reflexivity | reflexivity | exact CERT | exact CASE].
Qed.

Corollary PA_beta_at_lt (Gamma : ensemble (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (CERT : Gamma ⊢ beta_at a b i v)
  : Gamma ⊢ Lt v (Succ (Mult (Succ i) b)).
Proof.
  exact (PA_beta_subst_lt Gamma (list_subst [a; b; i; v]) 4 (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) CERT).
Qed.

Theorem PA_beta_at_unique (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) (v' : trm L_arith)
  (CERT : PA_context ps ⊢ beta_at a b i v)
  (CERT' : PA_context ps ⊢ beta_at a b i v')
  : PA_context ps ⊢ Eqn_frm v v'.
Proof.
  eapply PA_beta_at_case with (CERT := CERT). intros u.
  eapply PA_beta_at_case with (a := a) (b := b) (i := i) (v := v').
  - eapply proves_insert. exact CERT'.
  - intros u'. eapply PA_remainder_unique with (a := a) (m := Succ (Mult (Succ i) b)) (q := u) (q' := u').
    + eapply PA_context_extends.
    + do 2 eapply proves_insert. eapply PA_beta_at_lt. exact CERT.
    + do 2 eapply proves_insert. eapply PA_beta_at_lt. exact CERT'.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
Qed.

Lemma PA_beta_at_bound (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (CERT : PA_context ps ⊢ beta_at a b i v)
  : PA_context ps ⊢ Le v a.
Proof.
  eapply PA_beta_at_case with (CERT := CERT). intros u.
  eapply ImplicationE with (A := Eqn_frm a (Plus (Mult u (Succ (Mult (Succ i) b))) v)).
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_remainder_bound].
  - eapply proves_insert_hyp.
Qed.

Theorem PA_beta_at_total_case (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (C : frm L_arith)
  (CASE : forall v : trm L_arith, PA_context (beta_at a b i v :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := list_subst [a; b; i]) (x := 4) (p := beta_frm 3 (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 4)).
  - eapply extend_proves; [eapply PA_context_extends | ].
    eapply PA_substitutivity. eapply PA_beta_total.
  - intros v. eapply ImplicationE with (A := beta_at a b i v).
    + eapply proves_insert. eapply ImplicationI. eapply CASE.
    + eapply PA_beta_subst_at with (s := cons_subst 4 v (list_subst [a; b; i])) (q := 3) (a := Var_trm 0) (b := Var_trm 1) (i := Var_trm 2) (v := Var_trm 4); try reflexivity.
      eapply proves_insert_hyp.
Qed.

Lemma PA_beta_at_subst (ps : list (frm L_arith)) (s : subst L_arith) (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (FA : is_free_in_trm q a = false)
  (FB : is_free_in_trm q b = false)
  (FI : is_free_in_trm q i = false)
  (FV : is_free_in_trm q v = false)
  (CERT : PA_context ps ⊢ beta_at (subst_trm s a) (subst_trm s b) (subst_trm s i) (subst_trm s v))
  : PA_context ps ⊢ subst_frm s (beta_frm q a b i v).
Proof.
  eapply PA_beta_at_case with (CERT := CERT). intros u.
  eapply PA_beta_subst_intro with (u := u); [exact FA | exact FB | exact FI | exact FV | | eapply proves_insert_hyp].
  eapply proves_insert. eapply PA_beta_at_lt. exact CERT.
Qed.
