Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoArith1.

Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.

(** Order properties used in the internal treatment of certificate bounds.
    All variables below denote object-language terms. *)
Corollary Le_cong (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith)
  (EQ : Gamma ⊢ Eqn_frm t t')
  (EQ' : Gamma ⊢ Eqn_frm u u')
  : Gamma ⊢ Imp_frm (Le t u) (Le t' u').
Proof.
  eapply Lt_cong; [exact EQ | ]. eapply Succ_cong. exact EQ'.
Qed.

Lemma PA_lt_trans (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt t t') (Imp_frm (Lt t' t'') (Lt t t'')).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (cons_subst 1 t' (one_subst 2 t''))) (Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (Imp_frm (Lt (Var_trm 1) (Var_trm 2)) (Lt (Var_trm 0) (Var_trm 2))))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 2).
  - change (FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (Imp_frm (Lt (Var_trm 1) Zero) (Lt (Var_trm 0) Zero))).
    eapply ImplicationI. eapply ImplicationI. eapply ContradictionE.
    eapply ContradictionI with (A := Lt (Var_trm 1) Zero).
    + eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply PA_from_Q. eapply Q7_inst.
  - change (E.insert (Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (Imp_frm (Lt (Var_trm 1) (Var_trm 2)) (Lt (Var_trm 0) (Var_trm 2)))) (FolTheory.ofTheory PA_rec) ⊢ Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (Imp_frm (Lt (Var_trm 1) (Succ (Var_trm 2))) (Lt (Var_trm 0) (Succ (Var_trm 2))))).
    eapply ImplicationI. eapply ImplicationI.
    eapply DisjunctionE with (A := Lt (Var_trm 1) (Var_trm 2)) (B := Eqn_frm (Var_trm 1) (Var_trm 2)).
    + eapply BiconditionalE1.
      * do 3 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
      * eapply proves_insert_hyp.
    + eapply BiconditionalE2.
      * do 4 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
      * eapply DisjunctionI1. eapply ImplicationE with (A := Lt (Var_trm 1) (Var_trm 2)).
        { eapply ImplicationE with (A := Lt (Var_trm 0) (Var_trm 1)).
          - do 3 eapply proves_insert. eapply proves_insert_hyp.
          - do 2 eapply proves_insert. eapply proves_insert_hyp.
        }
        { eapply proves_insert_hyp. }
    + eapply BiconditionalE2.
      * do 4 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
      * eapply DisjunctionI1. eapply ImplicationE with (A := Lt (Var_trm 0) (Var_trm 1)).
        { eapply Lt_cong; [eapply EquationI | eapply proves_insert_hyp]. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
Qed.

Lemma PA_le_refl (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Le t t.
Proof.
  eapply BiconditionalE2.
  - eapply PA_from_Q. eapply Q8_inst.
  - eapply DisjunctionI2. eapply EquationI.
Qed.

Lemma PA_lt_le (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt t t') (Le t t').
Proof.
  eapply ImplicationI. eapply BiconditionalE2.
  - eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
  - eapply DisjunctionI1. eapply proves_insert_hyp.
Qed.

Lemma PA_le_lt_trans (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le t t') (Imp_frm (Lt t' t'') (Lt t t'')).
Proof.
  eapply ImplicationI. eapply ImplicationI.
  eapply DisjunctionE with (A := Lt t t') (B := Eqn_frm t t').
  - eapply BiconditionalE1.
    + do 2 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply ImplicationE with (A := Lt t' t'').
    + eapply ImplicationE with (A := Lt t t').
      * do 3 eapply proves_insert. eapply PA_lt_trans.
      * eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply ImplicationE with (A := Lt t' t'').
    + eapply Lt_cong; [ | eapply EquationI]. eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_lt_le_trans (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt t t') (Imp_frm (Le t' t'') (Lt t t'')).
Proof.
  eapply ImplicationI. eapply ImplicationI.
  eapply DisjunctionE with (A := Lt t' t'') (B := Eqn_frm t' t'').
  - eapply BiconditionalE1.
    + do 2 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
    + eapply proves_insert_hyp.
  - eapply ImplicationE with (A := Lt t' t'').
    + eapply ImplicationE with (A := Lt t t').
      * do 3 eapply proves_insert. eapply PA_lt_trans.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
  - eapply ImplicationE with (A := Lt t t').
    + eapply Lt_cong; [eapply EquationI | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_le_trans (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le t t') (Imp_frm (Le t' t'') (Le t t'')).
Proof.
  eapply ImplicationI. eapply ImplicationI.
  eapply ImplicationE with (A := Le t' t'').
  - eapply ImplicationE with (A := Le t t').
    + do 2 eapply proves_insert. eapply PA_le_lt_trans.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert_hyp.
Qed.

Lemma PA_lt_irrefl (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Neg_frm (Lt t t).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (one_subst 0 t) (Neg_frm (Lt (Var_trm 0) (Var_trm 0)))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 0).
  - change (FolTheory.ofTheory PA_rec ⊢ Neg_frm (Lt Zero Zero)).
    eapply PA_from_Q. eapply Q7_inst.
  - change (E.insert (Neg_frm (Lt (Var_trm 0) (Var_trm 0))) (FolTheory.ofTheory PA_rec) ⊢ Neg_frm (Lt (Succ (Var_trm 0)) (Succ (Var_trm 0)))).
    eapply NegationI.
    eapply DisjunctionE with (A := Lt (Succ (Var_trm 0)) (Var_trm 0)) (B := Eqn_frm (Succ (Var_trm 0)) (Var_trm 0)).
    + eapply BiconditionalE1.
      * do 2 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
      * eapply proves_insert_hyp.
    + eapply ContradictionI with (A := Lt (Var_trm 0) (Var_trm 0)).
      * eapply ImplicationE with (A := Lt (Succ (Var_trm 0)) (Var_trm 0)).
        { eapply ImplicationE with (A := Lt (Var_trm 0) (Succ (Var_trm 0))).
          - do 3 eapply proves_insert. eapply PA_lt_trans.
          - do 3 eapply proves_insert. eapply PA_le_refl.
        }
        { eapply proves_insert_hyp. }
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply ContradictionI with (A := Lt (Var_trm 0) (Var_trm 0)).
      * eapply ImplicationE with (A := Lt (Var_trm 0) (Succ (Var_trm 0))).
        { eapply Lt_cong; [eapply EquationI | eapply proves_insert_hyp]. }
        { do 3 eapply proves_insert. eapply PA_le_refl. }
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_lt_asymm (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt t t') (Neg_frm (Lt t' t)).
Proof.
  eapply ImplicationI. eapply NegationI. eapply ContradictionI with (A := Lt t t).
  - eapply ImplicationE with (A := Lt t' t).
    + eapply ImplicationE with (A := Lt t t').
      * do 2 eapply proves_insert. eapply PA_lt_trans.
      * eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
  - do 2 eapply proves_insert. eapply PA_lt_irrefl.
Qed.

Lemma PA_le_add (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Le t (Plus t t').
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (one_subst 1 t')) (Le (Var_trm 0) (Plus (Var_trm 0) (Var_trm 1)))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 1).
  - change (FolTheory.ofTheory PA_rec ⊢ Lt (Var_trm 0) (Succ (Plus (Var_trm 0) Zero))).
    eapply ImplicationE with (A := Lt (Var_trm 0) (Succ (Var_trm 0))).
    + eapply Lt_cong; [eapply EquationI | ].
      eapply Succ_cong. eapply proves_symmetry. eapply PA_from_Q. eapply Q3_inst.
    + eapply PA_le_refl.
  - change (E.insert (Le (Var_trm 0) (Plus (Var_trm 0) (Var_trm 1))) (FolTheory.ofTheory PA_rec) ⊢ Lt (Var_trm 0) (Succ (Plus (Var_trm 0) (Succ (Var_trm 1))))).
    eapply ImplicationE with (A := Lt (Var_trm 0) (Succ (Succ (Plus (Var_trm 0) (Var_trm 1))))).
    + eapply Lt_cong; [eapply EquationI | ].
      eapply Succ_cong. eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
    + eapply ImplicationE with (A := Le (Var_trm 0) (Plus (Var_trm 0) (Var_trm 1))).
      * eapply proves_insert. eapply PA_lt_le.
      * eapply proves_insert_hyp.
Qed.

Lemma PA_lt_add_succ (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Lt t (Plus t (Succ t')).
Proof.
  eapply ImplicationE with (A := Le t (Plus t t')).
  - eapply Lt_cong; [eapply EquationI | ].
    eapply proves_symmetry. eapply PA_from_Q. eapply Q4_inst.
  - eapply PA_le_add.
Qed.

Lemma PA_lt_succ_le (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt t t') (Le (Succ t) t').
Proof.
  eapply ImplicationI.
  assert (BAD : E.insert (Lt t t') (FolTheory.ofTheory PA_rec) ⊢ Neg_frm (Lt t' (Succ t))).
  { eapply NegationI. eapply DisjunctionE with (A := Lt t' t) (B := Eqn_frm t' t).
    - eapply BiconditionalE1.
      + do 2 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
      + eapply proves_insert_hyp.
    - eapply ContradictionI with (A := Lt t' t).
      + eapply proves_insert_hyp.
      + eapply ImplicationE with (A := Lt t t').
        * do 3 eapply proves_insert. eapply PA_lt_asymm.
        * do 2 eapply proves_insert. eapply proves_insert_hyp.
    - eapply ContradictionI with (A := Lt t t).
      + eapply ImplicationE with (A := Lt t t').
        * eapply Lt_cong; [eapply EquationI | eapply proves_insert_hyp].
        * do 2 eapply proves_insert. eapply proves_insert_hyp.
      + do 3 eapply proves_insert. eapply PA_lt_irrefl.
  }
  eapply DisjunctionE with (A := Lt (Succ t) t') (B := Dis_frm (Eqn_frm (Succ t) t') (Lt t' (Succ t))).
  - eapply proves_insert. eapply PA_from_Q. eapply Q9_inst.
  - eapply BiconditionalE2.
    + do 2 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
    + eapply DisjunctionI1. eapply proves_insert_hyp.
  - eapply DisjunctionE with (A := Eqn_frm (Succ t) t') (B := Lt t' (Succ t)).
    + eapply proves_insert_hyp.
    + eapply BiconditionalE2.
      * do 3 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
      * eapply DisjunctionI2. eapply proves_insert_hyp.
    + eapply ContradictionE. eapply ContradictionI with (A := Lt t' (Succ t)).
      * eapply proves_insert_hyp.
      * do 2 eapply proves_insert. exact BAD.
Qed.

Lemma PA_add_lt_mono_r (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt t t') (Lt (Plus t u) (Plus t' u)).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (cons_subst 1 t' (one_subst 2 u))) (Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (Lt (Plus (Var_trm 0) (Var_trm 2)) (Plus (Var_trm 1) (Var_trm 2))))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 2).
  - change (FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (Lt (Plus (Var_trm 0) Zero) (Plus (Var_trm 1) Zero))).
    eapply ImplicationI. eapply ImplicationE with (A := Lt (Var_trm 0) (Var_trm 1)).
    + eapply Lt_cong.
      * eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q3_inst.
      * eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q3_inst.
    + eapply proves_insert_hyp.
  - change (E.insert (Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (Lt (Plus (Var_trm 0) (Var_trm 2)) (Plus (Var_trm 1) (Var_trm 2)))) (FolTheory.ofTheory PA_rec) ⊢ Imp_frm (Lt (Var_trm 0) (Var_trm 1)) (Lt (Plus (Var_trm 0) (Succ (Var_trm 2))) (Plus (Var_trm 1) (Succ (Var_trm 2))))).
    eapply ImplicationI. eapply ImplicationE with (A := Lt (Succ (Plus (Var_trm 0) (Var_trm 2))) (Succ (Plus (Var_trm 1) (Var_trm 2)))).
    + eapply Lt_cong.
      * eapply proves_symmetry. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
      * eapply proves_symmetry. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
    + eapply ImplicationE with (A := Lt (Plus (Var_trm 0) (Var_trm 2)) (Plus (Var_trm 1) (Var_trm 2))).
      * do 2 eapply proves_insert. eapply PA_lt_succ_le.
      * eapply ImplicationE with (A := Lt (Var_trm 0) (Var_trm 1)).
        { eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert_hyp. }
Qed.

Lemma PA_add_lt_mono_l (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt t t') (Lt (Plus u t) (Plus u t')).
Proof.
  eapply ImplicationI. eapply ImplicationE with (A := Lt (Plus t u) (Plus t' u)).
  - eapply Lt_cong.
    + eapply proves_insert. eapply PA_add_comm.
    + eapply proves_insert. eapply PA_add_comm.
  - eapply ImplicationE with (A := Lt t t').
    + eapply proves_insert. eapply PA_add_lt_mono_r.
    + eapply proves_insert_hyp.
Qed.

Lemma PA_zero_le (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Le Zero t.
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (one_subst 0 t) (Le Zero (Var_trm 0))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 0).
  - change (FolTheory.ofTheory PA_rec ⊢ Le Zero Zero). eapply PA_le_refl.
  - change (E.insert (Le Zero (Var_trm 0)) (FolTheory.ofTheory PA_rec) ⊢ Le Zero (Succ (Var_trm 0))).
    eapply ImplicationE with (A := Le Zero (Var_trm 0)).
    + eapply proves_insert. eapply PA_lt_le.
    + eapply proves_insert_hyp.
Qed.

Lemma PA_add_le_mono_r (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le t t') (Le (Plus t u) (Plus t' u)).
Proof.
  eapply ImplicationI. eapply ImplicationE with (A := Lt (Plus t u) (Plus (Succ t') u)).
  - eapply Lt_cong; [eapply EquationI | ]. eapply proves_insert. eapply PA_add_succ_l.
  - eapply ImplicationE with (A := Le t t').
    + eapply proves_insert. eapply PA_add_lt_mono_r.
    + eapply proves_insert_hyp.
Qed.

Lemma PA_add_le_mono_l (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le t t') (Le (Plus u t) (Plus u t')).
Proof.
  eapply ImplicationI. eapply ImplicationE with (A := Le (Plus t u) (Plus t' u)).
  - eapply Le_cong.
    + eapply proves_insert. eapply PA_add_comm.
    + eapply proves_insert. eapply PA_add_comm.
  - eapply ImplicationE with (A := Le t t').
    + eapply proves_insert. eapply PA_add_le_mono_r.
    + eapply proves_insert_hyp.
Qed.
