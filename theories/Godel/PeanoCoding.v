Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoArith2.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoRecursion.
Require Import PnV.Godel.PeanoPrograms.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** ** Coding *)

(** This is the program already selected by the primitive-recursive
    construction. Its arithmetic invariant will identify the pairing code. *)
Definition sum_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_sum_from_0_to).

Corollary sum_program_equation
  : sum_program = MR_primRec (fromPrimRec (isPR_program (isPR_const 0 0))) (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj Fin.FZ) MRs_nil) MR_succ) (MRs_cons (MR_proj (Fin.FS Fin.FZ)) MRs_nil)) (fromPrimRec (isPR_program isPR2_add))).
Proof.
  reflexivity.
Qed.

Definition triangular_frm (n : trm L_arith) (t : trm L_arith) : frm L_arith :=
  Eqn_frm (Plus t t) (Mult n (Succ n)).

Corollary triangular_subst (s : subst L_arith) (n : trm L_arith) (t : trm L_arith)
  : subst_frm s (triangular_frm n t) = triangular_frm (subst_trm s n) (subst_trm s t).
Proof.
  reflexivity.
Qed.

Corollary PA_triangular_zero
  : FolTheory.ofTheory PA_rec ⊢ triangular_frm Zero Zero.
Proof.
  unfold triangular_frm. pa_ring.
Qed.

Lemma PA_triangular_succ (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (t : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (SUM : Gamma ⊢ triangular_frm n t)
  : Gamma ⊢ triangular_frm (Succ n) (Plus (Succ n) t).
Proof.
  unfold triangular_frm in SUM |- *.
  eapply proves_transitivity with (t2 := Plus (Plus (Succ n) (Succ n)) (Plus t t)).
  - eapply extend_proves; [exact EXTENDS | pa_ring].
  - eapply proves_transitivity with (t2 := Plus (Plus (Succ n) (Succ n)) (Mult n (Succ n))).
    + eapply Plus_cong; [eapply EquationI | exact SUM].
    + eapply proves_transitivity with (t2 := Mult (Plus n (Plus (Succ Zero) (Succ Zero))) (Succ n)).
      * eapply extend_proves; [exact EXTENDS | pa_ring].
      * eapply proves_transitivity with (t2 := Mult (Succ (Succ n)) (Succ n)).
        { eapply Mult_cong; [ | eapply EquationI].
          eapply proves_transitivity with (t2 := Plus (Plus n (Succ Zero)) (Succ Zero)).
          - eapply extend_proves; [exact EXTENDS | pa_ring].
          - eapply proves_transitivity with (t2 := Plus (Succ n) (Succ Zero)).
            + eapply Plus_cong; [ | eapply EquationI]. eapply proves_symmetry. eapply extend_proves; [exact EXTENDS | eapply PA_succ_add_one].
            + eapply proves_symmetry. eapply extend_proves; [exact EXTENDS | eapply PA_succ_add_one].
        }
        { eapply extend_proves; [exact EXTENDS | eapply PA_mul_comm]. }
Qed.

Lemma PA_double_lt (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Lt t t') (Lt (Plus t t) (Plus t' t')).
Proof.
  eapply ImplicationI. eapply ImplicationE with (A := Lt (Plus t' t) (Plus t' t')).
  - eapply ImplicationE with (A := Lt (Plus t t) (Plus t' t)).
    + eapply proves_insert. eapply PA_lt_trans.
    + eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply proves_insert. eapply PA_add_lt_mono_r.
  - eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply proves_insert. eapply PA_add_lt_mono_l.
Qed.

Lemma PA_double_no_lt (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (EQUAL : Gamma ⊢ Eqn_frm (Plus t t) (Plus t' t'))
  (BOUND : Gamma ⊢ Lt t t')
  : Gamma ⊢ Bot_frm.
Proof.
  eapply ContradictionI with (A := Lt (Plus t t) (Plus t t)).
  - eapply ImplicationE with (A := Lt (Plus t t) (Plus t' t')).
    + eapply Lt_cong; [eapply EquationI | ]. eapply proves_symmetry. exact EQUAL.
    + eapply ImplicationE; [ | exact BOUND]. eapply extend_proves; [exact EXTENDS | eapply PA_double_lt].
  - eapply extend_proves; [exact EXTENDS | eapply PA_lt_irrefl].
Qed.

Lemma PA_double_cancel (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Eqn_frm (Plus t t) (Plus t' t')) (Eqn_frm t t').
Proof.
  eapply ImplicationI. eapply DisjunctionE with (A := Lt t t') (B := Dis_frm (Eqn_frm t t') (Lt t' t)).
  - eapply proves_insert. eapply PA_from_Q. eapply Q9_inst.
  - eapply ContradictionE. eapply PA_double_no_lt with (t := t) (t' := t').
    + intros p IN. do 2 (rewrite E.in_insert_iff; right). exact IN.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
  - eapply DisjunctionE with (A := Eqn_frm t t') (B := Lt t' t); [eapply proves_insert_hyp | | ].
    + eapply proves_insert_hyp.
    + eapply ContradictionE. eapply PA_double_no_lt with (t := t') (t' := t).
      * intros p IN. do 3 (rewrite E.in_insert_iff; right). exact IN.
      * eapply proves_symmetry. do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert_hyp.
Qed.

Lemma PA_triangular_unique (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (t : trm L_arith) (t' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (SUM : Gamma ⊢ triangular_frm n t)
  (SUM' : Gamma ⊢ triangular_frm n t')
  : Gamma ⊢ Eqn_frm t t'.
Proof.
  eapply ImplicationE with (A := Eqn_frm (Plus t t) (Plus t' t')).
  - eapply extend_proves; [exact EXTENDS | eapply PA_double_cancel].
  - eapply proves_transitivity with (t2 := Mult n (Succ n)); [exact SUM | ]. eapply proves_symmetry. exact SUM'.
Qed.

Lemma PA_double_le_reflect (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le (Plus t t) (Plus t' t')) (Le t t').
Proof.
  eapply ImplicationI. eapply DisjunctionE with (A := Lt t t') (B := Dis_frm (Eqn_frm t t') (Lt t' t)).
  - eapply proves_insert. eapply PA_from_Q. eapply Q9_inst.
  - eapply ImplicationE; [ | eapply proves_insert_hyp]. do 2 eapply proves_insert. eapply PA_lt_le.
  - eapply DisjunctionE with (A := Eqn_frm t t') (B := Lt t' t); [eapply proves_insert_hyp | | ].
    + eapply ImplicationE with (A := Le t t).
      * eapply Le_cong; [eapply EquationI | eapply proves_insert_hyp].
      * do 3 eapply proves_insert. eapply PA_le_refl.
    + eapply ContradictionE. eapply ContradictionI with (A := Lt (Plus t' t') (Plus t' t')).
      * eapply ImplicationE with (A := Le (Plus t t) (Plus t' t')).
        { eapply ImplicationE with (A := Lt (Plus t' t') (Plus t t)).
          - do 3 eapply proves_insert. eapply PA_lt_le_trans.
          - eapply ImplicationE; [ | eapply proves_insert_hyp]. do 3 eapply proves_insert. eapply PA_double_lt.
        }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
      * do 3 eapply proves_insert. eapply PA_lt_irrefl.
Qed.

Lemma PA_triangular_polynomial_mono (n : trm L_arith) (n' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Le n n') (Le (Mult n (Succ n)) (Mult n' (Succ n'))).
Proof.
  eapply ImplicationI.
  eapply ImplicationE with (A := Le (Mult n' (Succ n)) (Mult n' (Succ n'))).
  - eapply ImplicationE with (A := Le (Mult n (Succ n)) (Mult n' (Succ n))).
    + eapply proves_insert. eapply PA_le_trans.
    + eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply proves_insert. eapply PA_le_mul_r.
  - eapply ImplicationE with (A := Le (Mult (Succ n) n') (Mult (Succ n') n')).
    + eapply Le_cong; eapply proves_insert; eapply PA_mul_comm.
    + eapply ImplicationE with (A := Le (Succ n) (Succ n')).
      * eapply proves_insert. eapply PA_le_mul_r.
      * eapply ImplicationE with (A := Le n n').
        { eapply proves_insert. eapply PA_lt_succ_le. }
        { eapply proves_insert_hyp. }
Qed.

Lemma PA_triangular_mono (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (n' : trm L_arith) (t : trm L_arith) (t' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (SUM : Gamma ⊢ triangular_frm n t)
  (SUM' : Gamma ⊢ triangular_frm n' t')
  (BOUND : Gamma ⊢ Le n n')
  : Gamma ⊢ Le t t'.
Proof.
  eapply ImplicationE with (A := Le (Plus t t) (Plus t' t')).
  - eapply extend_proves; [exact EXTENDS | eapply PA_double_le_reflect].
  - eapply ImplicationE with (A := Le (Mult n (Succ n)) (Mult n' (Succ n'))).
    + eapply Le_cong; eapply proves_symmetry; eassumption.
    + eapply ImplicationE; [ | exact BOUND]. eapply extend_proves; [exact EXTENDS | eapply PA_triangular_polynomial_mono].
Qed.

Lemma PA_two_mul (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (numeral 2) t) (Plus t t).
Proof.
  eapply proves_transitivity with (t2 := Plus (Mult (Succ Zero) t) t).
  - eapply PA_mul_succ_l.
  - eapply Plus_cong; [eapply PA_one_mul | eapply EquationI].
Qed.

Lemma PA_triangular_ge (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (t : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (SUM : Gamma ⊢ triangular_frm n t)
  : Gamma ⊢ Le n t.
Proof.
  eapply DisjunctionE with (A := Lt n Zero) (B := Dis_frm (Eqn_frm n Zero) (Lt Zero n)).
  - eapply extend_proves; [exact EXTENDS | ]. eapply PA_from_Q. eapply Q9_inst.
  - eapply ContradictionE. eapply ContradictionI with (A := Lt n Zero).
    + eapply proves_insert_hyp.
    + eapply proves_insert. eapply extend_proves; [exact EXTENDS | ]. eapply PA_from_Q. eapply Q7_inst.
  - eapply DisjunctionE with (A := Eqn_frm n Zero) (B := Lt Zero n); [eapply proves_insert_hyp | | ].
    + eapply ImplicationE with (A := Le Zero t).
      * eapply Le_cong; [ | eapply EquationI]. eapply proves_symmetry. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_zero_le].
    + eapply ImplicationE with (A := Le (Plus n n) (Plus t t)).
      * do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_double_le_reflect].
      * eapply ImplicationE with (A := Le (Mult (numeral 2) n) (Mult (Succ n) n)).
        { eapply Le_cong.
          - do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_two_mul].
          - eapply proves_transitivity with (t2 := Mult n (Succ n)).
            + do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_mul_comm].
            + eapply proves_symmetry. do 2 eapply proves_insert. exact SUM.
        }
        { eapply ImplicationE with (A := Le (numeral 2) (Succ n)).
          - do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_le_mul_r].
          - eapply ImplicationE with (A := Le (Succ Zero) n).
            + do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_lt_succ_le].
            + eapply ImplicationE with (A := Lt Zero n).
              * do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_lt_succ_le].
              * eapply proves_insert_hyp.
        }
Qed.

Lemma PA_cantor_bound (Gamma : ensemble (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (t : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (SUM : Gamma ⊢ triangular_frm (Plus x y) t)
  : Gamma ⊢ Le (Plus x y) (Plus t y).
Proof.
  eapply ImplicationE with (A := Le t (Plus t y)).
  - eapply ImplicationE with (A := Le (Plus x y) t).
    + eapply extend_proves; [exact EXTENDS | eapply PA_le_trans].
    + eapply PA_triangular_ge; [exact EXTENDS | exact SUM].
  - eapply extend_proves; [exact EXTENDS | eapply PA_le_add].
Qed.

Lemma PA_cantor_interval (Gamma : ensemble (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (t : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  : Gamma ⊢ Lt (Plus t y) (Plus (Succ (Plus x y)) t).
Proof.
  eapply ImplicationE with (A := Lt (Plus t y) (Plus t (Succ (Plus x y)))).
  - eapply Lt_cong; [eapply EquationI | ]. eapply extend_proves; [exact EXTENDS | eapply PA_add_comm].
  - eapply ImplicationE with (A := Le y (Plus x y)).
    + eapply extend_proves; [exact EXTENDS | eapply PA_add_lt_mono_l].
    + eapply ImplicationE with (A := Le y (Plus y x)).
      * eapply Le_cong; [eapply EquationI | ]. eapply extend_proves; [exact EXTENDS | eapply PA_add_comm].
      * eapply extend_proves; [exact EXTENDS | eapply PA_le_add].
Qed.

Lemma PA_cantor_interval_min (Gamma : ensemble (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (t : trm L_arith) (i : trm L_arith) (t' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (SUM : Gamma ⊢ triangular_frm (Plus x y) t)
  (SUM' : Gamma ⊢ triangular_frm (Succ i) t')
  (BOUND : Gamma ⊢ Lt i (Plus x y))
  : Gamma ⊢ Le t' (Plus t y).
Proof.
  eapply ImplicationE with (A := Le t (Plus t y)).
  - eapply ImplicationE with (A := Le t' t).
    + eapply extend_proves; [exact EXTENDS | eapply PA_le_trans].
    + eapply PA_triangular_mono; [exact EXTENDS | exact SUM' | exact SUM | ].
      eapply ImplicationE; [ | exact BOUND]. eapply extend_proves; [exact EXTENDS | eapply PA_lt_succ_le].
  - eapply extend_proves; [exact EXTENDS | eapply PA_le_add].
Qed.

Definition pair_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_cpInv).

Corollary pair_program_equation
  : pair_program = MR_compose (MRs_cons (MR_compose (MRs_cons (fromPrimRec (isPR_program isPR2_add)) MRs_nil) sum_program) (MRs_cons (MR_proj (Fin.FS Fin.FZ)) MRs_nil)) (fromPrimRec (isPR_program isPR2_add)).
Proof.
  reflexivity.
Qed.

Definition list_cons_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_lcode_cons).

Corollary list_cons_program_equation
  : list_cons_program = MR_compose (MRs_cons pair_program MRs_nil) MR_succ.
Proof.
  reflexivity.
Qed.

Lemma PA_sum_zero (ps : list (frm L_arith))
  : PA_context ps ⊢ program_at sum_program [Zero] Zero.
Proof.
  rewrite sum_program_equation. eapply PA_program_primRec_zero; [reflexivity | ].
  change (PA_context ps ⊢ program_at (MR_compose (@MRs_nil 0) MR_zero) [] Zero).
  eapply PA_program_compose_intro with (mids := []); [reflexivity | reflexivity | eapply EquationI | ].
  eapply BiconditionalE2.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_zero].
  - eapply EquationI.
Qed.

Lemma PA_sum_succ (ps : list (frm L_arith)) (n : trm L_arith) (t : trm L_arith)
  (SUM : PA_context ps ⊢ program_at sum_program [n] t)
  : PA_context ps ⊢ program_at sum_program [Succ n] (Plus (Succ n) t).
Proof.
  rewrite sum_program_equation in SUM |- *.
  eapply PA_program_primRec_succ with (out := t); [reflexivity | exact SUM | ].
  eapply PA_program_compose_intro with (mids := [Succ n; t]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_compose_intro with (mids := [n]); [reflexivity | reflexivity | | ].
      * eapply ConjunctionI; [ | eapply EquationI]. eapply BiconditionalE2.
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_proj]. reflexivity. }
        { eapply EquationI. }
      * eapply BiconditionalE2.
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_succ]. }
        { eapply EquationI. }
    + eapply ConjunctionI; [ | eapply EquationI]. eapply BiconditionalE2.
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_proj]. reflexivity.
      * eapply EquationI.
  - eapply PA_program_add_value.
Qed.

Definition sum_witness_template : frm L_arith :=
  Exs_frm 1 (Con_frm (program_at sum_program [Var_trm 0] (Var_trm 1)) (triangular_frm (Var_trm 0) (Var_trm 1))).

Definition sum_witness (n : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [n]) sum_witness_template.

Lemma sum_witness_template_free (z : ivar)
  (FREE : is_free_in_frm z sum_witness_template = true)
  : z < 1.
Proof.
  destruct (lt_dec z 1) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z sum_witness_template = false).
  { destruct (Nat.eq_dec z 1) as [EQ | NE].
    - subst z. unfold sum_witness_template. eapply Exs_bound_closed.
    - assert (GRAPH : is_free_in_frm z (program_at sum_program [Var_trm 0] (Var_trm 1)) = false).
      { eapply program_at_fresh; [reflexivity | | ].
        - econs; [ | econs]. rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
        - rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
      }
      assert (TRIANGLE : is_free_in_frm z (triangular_frm (Var_trm 0) (Var_trm 1)) = false).
      { unfold triangular_frm, Plus, Mult, Succ. simpl. cbn [is_free_in_trm is_free_in_trms].
        rewrite !orb_false_iff, !Nat.eqb_neq. intuition lia.
      }
      change ((is_free_in_frm z (program_at sum_program [Var_trm 0] (Var_trm 1)) || is_free_in_frm z (triangular_frm (Var_trm 0) (Var_trm 1))) && negb (z =? 1) = false).
      rewrite GRAPH, TRIANGLE. reflexivity.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary sum_witness_subst (s : subst L_arith) (n : trm L_arith)
  : subst_frm s (sum_witness n) = sum_witness (subst_trm s n).
Proof.
  unfold sum_witness. rewrite subst_list_template by eapply sum_witness_template_free. reflexivity.
Qed.

Lemma PA_sum_witness_intro (ps : list (frm L_arith)) (n : trm L_arith) (t : trm L_arith)
  (GRAPH : PA_context ps ⊢ program_at sum_program [n] t)
  (TRIANGLE : PA_context ps ⊢ triangular_frm n t)
  : PA_context ps ⊢ sum_witness n.
Proof.
  unfold sum_witness, sum_witness_template. eapply for_Exs_subst_I with (t := t).
  unfold Con_frm. rewrite subst_frm_Neg, subst_frm_Imp, subst_frm_Neg.
  rewrite program_at_subst by reflexivity. rewrite triangular_subst.
  eapply ConjunctionI; [exact GRAPH | exact TRIANGLE].
Qed.

Lemma PA_sum_witness_case (ps : list (frm L_arith)) (n : trm L_arith) (C : frm L_arith)
  (WITNESS : PA_context ps ⊢ sum_witness n)
  (CASE : forall t : trm L_arith, PA_context (Con_frm (program_at sum_program [n] t) (triangular_frm n t) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold sum_witness, sum_witness_template in WITNESS.
  eapply PA_Exs_subst_case with (PROVE := WITNESS). intros t.
  unfold Con_frm. rewrite subst_frm_Neg, subst_frm_Imp, subst_frm_Neg.
  rewrite program_at_subst by reflexivity. rewrite triangular_subst. exact (CASE t).
Qed.

Theorem PA_sum_witness
  : FolTheory.ofTheory PA_rec ⊢ sum_witness (Var_trm 0).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite sum_witness_subst. change (PA_context [] ⊢ sum_witness Zero).
    eapply PA_sum_witness_intro with (t := Zero).
    + eapply PA_sum_zero.
    + eapply PA_triangular_zero.
  - rewrite sum_witness_subst. change (PA_context [sum_witness (Var_trm 0)] ⊢ sum_witness (Succ (Var_trm 0))).
    eapply PA_sum_witness_case with (n := Var_trm 0); [eapply proves_insert_hyp | ]. intros t.
    eapply PA_sum_witness_intro with (t := Plus (Succ (Var_trm 0)) t).
    + eapply PA_sum_succ. eapply ConjunctionE1. eapply proves_insert_hyp.
    + eapply PA_triangular_succ; [eapply PA_context_extends | ]. eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Lemma PA_sum_from_triangular (ps : list (frm L_arith)) (n : trm L_arith) (t : trm L_arith)
  (TRIANGLE : PA_context ps ⊢ triangular_frm n t)
  : PA_context ps ⊢ program_at sum_program [n] t.
Proof.
  eapply PA_sum_witness_case with (n := n).
  - eapply extend_proves; [eapply PA_context_extends | ].
    pose proof (PA_substitutivity (one_subst 0 n) (sum_witness (Var_trm 0)) PA_sum_witness) as INST.
    rewrite sum_witness_subst in INST. exact INST.
  - intros t'. eapply ImplicationE with (A := program_at sum_program [n] t').
    + eapply program_at_cong; [reflexivity | reflexivity | | ].
      * intros z LT. eapply EquationI.
      * eapply PA_triangular_unique with (n := n).
        { eapply PA_context_extends. }
        { eapply ConjunctionE2. eapply proves_insert_hyp. }
        { eapply proves_insert. exact TRIANGLE. }
    + eapply ConjunctionE1. eapply proves_insert_hyp.
Qed.

Lemma PA_pair_value (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (t : trm L_arith)
  (SUM : PA_context ps ⊢ program_at sum_program [Plus x y] t)
  : PA_context ps ⊢ program_at pair_program [x; y] (Plus t y).
Proof.
  rewrite pair_program_equation.
  eapply PA_program_compose_intro with (mids := [t; y]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_compose_intro with (mids := [Plus x y]); [reflexivity | reflexivity | | exact SUM].
      eapply ConjunctionI; [eapply PA_program_add_value | eapply EquationI].
    + eapply ConjunctionI; [ | eapply EquationI]. eapply BiconditionalE2.
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_proj]. reflexivity.
      * eapply EquationI.
  - eapply PA_program_add_value.
Qed.

Lemma PA_pair_case (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith) (C : frm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; y] c)
  (CASE : forall t : trm L_arith, PA_context (Eqn_frm c (Plus t y) :: triangular_frm (Plus x y) t :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_sum_witness_case with (n := Plus x y).
  - eapply extend_proves; [eapply PA_context_extends | ].
    pose proof (PA_substitutivity (one_subst 0 (Plus x y)) (sum_witness (Var_trm 0)) PA_sum_witness) as INST.
    rewrite sum_witness_subst in INST. exact INST.
  - intros t. eapply ImplicationE with (A := Eqn_frm c (Plus t y)).
    + eapply ImplicationE with (A := triangular_frm (Plus x y) t).
      * eapply proves_insert. do 2 eapply ImplicationI. exact (CASE t).
      * eapply ConjunctionE2. eapply proves_insert_hyp.
    + eapply ImplicationE with (A := program_at pair_program [x; y] (Plus t y)).
      * eapply ImplicationE with (A := program_at pair_program [x; y] c).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity. }
        { eapply proves_insert. exact PAIR. }
      * eapply PA_pair_value. eapply ConjunctionE1. eapply proves_insert_hyp.
Qed.

Lemma PA_list_cons_value (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; y] c)
  : PA_context ps ⊢ program_at list_cons_program [x; y] (Succ c).
Proof.
  rewrite list_cons_program_equation.
  eapply PA_program_compose_intro with (mids := [c]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI; [exact PAIR | eapply EquationI].
  - eapply BiconditionalE2.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_succ].
    + eapply EquationI.
Qed.

Lemma PA_pair_bound_first (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; y] c)
  : PA_context ps ⊢ Le x c.
Proof.
  eapply PA_pair_case with (PAIR := PAIR). intros t.
  eapply ImplicationE with (A := Le x (Plus t y)).
  - eapply Le_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply ImplicationE with (A := Le (Plus x y) (Plus t y)).
    + eapply ImplicationE with (A := Le x (Plus x y)).
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_le_trans].
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_le_add].
    + eapply PA_cantor_bound; [eapply PA_context_extends | ]. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_pair_bound_second (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; y] c)
  : PA_context ps ⊢ Le y c.
Proof.
  eapply PA_pair_case with (PAIR := PAIR). intros t.
  eapply ImplicationE with (A := Le y (Plus y t)).
  - eapply Le_cong; [eapply EquationI | ]. eapply proves_transitivity with (t2 := Plus t y).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_add_comm].
    + eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_le_add].
Qed.

Lemma PA_list_cons_case (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith) (C : frm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; y] c)
  (CASE : forall r : trm L_arith, PA_context (Eqn_frm c (Succ r) :: program_at pair_program [x; y] r :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [x; y]); [reflexivity | ]. intros r.
  eapply ImplicationE with (A := Eqn_frm c (Succ r)).
  - eapply ImplicationI. exact (CASE r).
  - eapply ImplicationE with (A := program_at list_cons_program [x; y] (Succ r)).
    + eapply ImplicationE with (A := program_at list_cons_program [x; y] c).
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
      * eapply proves_insert. exact CONS.
    + eapply PA_list_cons_value. eapply proves_insert_hyp.
Qed.

Lemma PA_list_cons_positive (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; y] c)
  : PA_context ps ⊢ Lt Zero c.
Proof.
  eapply PA_list_cons_case with (CONS := CONS). intros r.
  eapply ImplicationE with (A := Lt Zero (Succ r)).
  - eapply Lt_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_le].
Qed.

Lemma PA_list_cons_bound_first (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; y] c)
  : PA_context ps ⊢ Lt x c.
Proof.
  eapply PA_list_cons_case with (CONS := CONS). intros r.
  eapply ImplicationE with (A := Le x r).
  - eapply Lt_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply PA_pair_bound_first. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_list_cons_bound_second (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; y] c)
  : PA_context ps ⊢ Lt y c.
Proof.
  eapply PA_list_cons_case with (CONS := CONS). intros r.
  eapply ImplicationE with (A := Le y r).
  - eapply Lt_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply PA_pair_bound_second. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Definition cp_s_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_cp_s).

Definition cp_snd_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_cp_snd).

Definition cp_fst_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_cp_fst).

Corollary cp_snd_program_equation
  : cp_snd_program = MR_compose (MRs_cons (MR_proj Fin.FZ) (MRs_cons (MR_compose (MRs_cons cp_s_program MRs_nil) sum_program) MRs_nil)) (fromPrimRec (isPR_program isPR2_sub)).
Proof.
  reflexivity.
Qed.

Corollary cp_fst_program_equation
  : cp_fst_program = MR_compose (MRs_cons cp_s_program (MRs_cons cp_snd_program MRs_nil)) (fromPrimRec (isPR_program isPR2_sub)).
Proof.
  reflexivity.
Qed.

Definition list_hd_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_lcode_hd).

Definition list_tl_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_lcode_tl).

Corollary list_hd_program_equation
  : list_hd_program = MR_compose (MRs_cons pred_program MRs_nil) cp_fst_program.
Proof.
  reflexivity.
Qed.

Corollary list_tl_program_equation
  : list_tl_program = MR_compose (MRs_cons pred_program MRs_nil) cp_snd_program.
Proof.
  reflexivity.
Qed.

Definition list_drop_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_lcode_drop).

Definition list_nth_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_lcode_nth).

Corollary list_drop_program_equation
  : list_drop_program = MR_primRec (MR_proj Fin.FZ) (MR_compose (MRs_cons (MR_proj (Fin.FS Fin.FZ)) MRs_nil) list_tl_program).
Proof.
  reflexivity.
Qed.

Corollary list_nth_program_equation
  : list_nth_program = MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj (Fin.FS Fin.FZ)) (MRs_cons (MR_proj Fin.FZ) MRs_nil)) list_drop_program) MRs_nil) list_hd_program.
Proof.
  reflexivity.
Qed.

Lemma PA_list_drop_zero (ps : list (frm L_arith)) (c : trm L_arith)
  : PA_context ps ⊢ program_at list_drop_program [Zero; c] c.
Proof.
  rewrite list_drop_program_equation. eapply PA_program_primRec_zero; [reflexivity | ].
  eapply BiconditionalE2.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_proj]. reflexivity.
  - eapply EquationI.
Qed.

Lemma PA_list_drop_step (ps : list (frm L_arith)) (k : trm L_arith) (c : trm L_arith) (d : trm L_arith) (d' : trm L_arith)
  (DROP : PA_context ps ⊢ program_at list_drop_program [k; c] d)
  (TAIL : PA_context ps ⊢ program_at list_tl_program [d] d')
  : PA_context ps ⊢ program_at list_drop_program [Succ k; c] d'.
Proof.
  rewrite list_drop_program_equation in DROP |- *.
  eapply PA_program_primRec_succ with (out := d); [reflexivity | exact DROP | ].
  eapply PA_program_compose_intro with (mids := [d]); [reflexivity | reflexivity | | exact TAIL].
  eapply ConjunctionI; [ | eapply EquationI]. eapply BiconditionalE2.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_proj]. reflexivity.
  - eapply EquationI.
Qed.

Lemma PA_list_nth_intro (ps : list (frm L_arith)) (c : trm L_arith) (k : trm L_arith) (d : trm L_arith) (v : trm L_arith)
  (DROP : PA_context ps ⊢ program_at list_drop_program [k; c] d)
  (HEAD : PA_context ps ⊢ program_at list_hd_program [d] v)
  : PA_context ps ⊢ program_at list_nth_program [c; k] v.
Proof.
  rewrite list_nth_program_equation.
  eapply PA_program_compose_intro with (mids := [d]); [reflexivity | reflexivity | | exact HEAD].
  eapply ConjunctionI; [ | eapply EquationI].
  eapply PA_program_compose_intro with (mids := [k; c]); [reflexivity | reflexivity | | exact DROP].
  eapply ConjunctionI.
  - eapply BiconditionalE2.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_proj]. reflexivity.
    + eapply EquationI.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply BiconditionalE2.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_proj]. reflexivity.
    + eapply EquationI.
Qed.

Definition drop_shift_matrix (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith) : frm L_arith :=
  Con_frm (program_at list_drop_program [k; c'] d) (program_at list_drop_program [Succ k; c] d).

Lemma drop_shift_matrix_subst (s : subst L_arith) (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith)
  : subst_frm s (drop_shift_matrix k c c' d) = drop_shift_matrix (subst_trm s k) (subst_trm s c) (subst_trm s c') (subst_trm s d).
Proof.
  unfold drop_shift_matrix, Con_frm. rewrite subst_frm_Neg, subst_frm_Imp, subst_frm_Neg.
  rewrite !program_at_subst by reflexivity. reflexivity.
Qed.

Definition drop_shift_template : frm L_arith :=
  Exs_frm 3 (drop_shift_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3)).

Definition drop_shift_frm (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [k; c; c']) drop_shift_template.

Lemma drop_shift_template_free (z : ivar)
  (FREE : is_free_in_frm z drop_shift_template = true)
  : z < 3.
Proof.
  destruct (lt_dec z 3) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z drop_shift_template = false).
  { destruct (Nat.eq_dec z 3) as [EQ | NE].
    - subst z. unfold drop_shift_template. eapply Exs_bound_closed.
    - assert (GRAPH : is_free_in_frm z (program_at list_drop_program [Var_trm 0; Var_trm 2] (Var_trm 3)) = false).
      { eapply program_at_fresh; [reflexivity | | ].
        - repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
        - rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
      }
      assert (GRAPH' : is_free_in_frm z (program_at list_drop_program [Succ (Var_trm 0); Var_trm 1] (Var_trm 3)) = false).
      { eapply program_at_fresh; [reflexivity | | ].
        - repeat econs; rewrite ?is_free_in_trm_Succ, is_free_in_trm_Var, Nat.eqb_neq; lia.
        - rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
      }
      change ((is_free_in_frm z (program_at list_drop_program [Var_trm 0; Var_trm 2] (Var_trm 3)) || is_free_in_frm z (program_at list_drop_program [Succ (Var_trm 0); Var_trm 1] (Var_trm 3))) && negb (z =? 3) = false).
      rewrite GRAPH, GRAPH'. reflexivity.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary drop_shift_subst (s : subst L_arith) (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  : subst_frm s (drop_shift_frm k c c') = drop_shift_frm (subst_trm s k) (subst_trm s c) (subst_trm s c').
Proof.
  unfold drop_shift_frm. rewrite subst_list_template by eapply drop_shift_template_free. reflexivity.
Qed.

Lemma PA_drop_shift_intro (ps : list (frm L_arith)) (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith)
  (DROP : PA_context ps ⊢ program_at list_drop_program [k; c'] d)
  (DROP' : PA_context ps ⊢ program_at list_drop_program [Succ k; c] d)
  : PA_context ps ⊢ drop_shift_frm k c c'.
Proof.
  unfold drop_shift_frm, drop_shift_template. eapply for_Exs_subst_I with (t := d).
  rewrite drop_shift_matrix_subst. eapply ConjunctionI; [exact DROP | exact DROP'].
Qed.

Lemma PA_drop_shift_case (ps : list (frm L_arith)) (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ drop_shift_frm k c c')
  (CASE : forall d : trm L_arith, PA_context (drop_shift_matrix k c c' d :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold drop_shift_frm, drop_shift_template in PROVE.
  eapply PA_Exs_subst_case with (PROVE := PROVE). intros d.
  rewrite drop_shift_matrix_subst. exact (CASE d).
Qed.

Definition drop_shift_condition (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith) : frm L_arith :=
  Imp_frm (program_at list_tl_program [c] c') (drop_shift_frm k c c').

Lemma drop_shift_condition_subst (s : subst L_arith) (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  : subst_frm s (drop_shift_condition k c c') = drop_shift_condition (subst_trm s k) (subst_trm s c) (subst_trm s c').
Proof.
  unfold drop_shift_condition. rewrite subst_frm_Imp, program_at_subst by reflexivity.
  rewrite drop_shift_subst. reflexivity.
Qed.

Lemma PA_drop_shift_condition
  : FolTheory.ofTheory PA_rec ⊢ drop_shift_condition (Var_trm 0) (Var_trm 1) (Var_trm 2).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite drop_shift_condition_subst. eapply ImplicationI.
    change (PA_context [program_at list_tl_program [Var_trm 1] (Var_trm 2)] ⊢ drop_shift_frm Zero (Var_trm 1) (Var_trm 2)).
    eapply PA_drop_shift_intro with (d := Var_trm 2).
    + eapply PA_list_drop_zero.
    + eapply PA_list_drop_step with (d := Var_trm 1).
      * eapply PA_list_drop_zero.
      * eapply proves_insert_hyp.
  - rewrite drop_shift_condition_subst. eapply ImplicationI.
    change (PA_context [program_at list_tl_program [Var_trm 1] (Var_trm 2); drop_shift_condition (Var_trm 0) (Var_trm 1) (Var_trm 2)] ⊢ drop_shift_frm (Succ (Var_trm 0)) (Var_trm 1) (Var_trm 2)).
    eapply PA_drop_shift_case with (k := Var_trm 0) (c := Var_trm 1) (c' := Var_trm 2).
    + eapply ImplicationE with (A := program_at list_tl_program [Var_trm 1] (Var_trm 2)).
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert_hyp.
    + intros d. eapply PA_program_total_case with (p := isPR_program isPR1_lcode_tl) (ins := [d]); [reflexivity | ]. intros d'.
      eapply PA_drop_shift_intro with (d := d').
      * eapply PA_list_drop_step with (d := d).
        { eapply ConjunctionE1. eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert_hyp. }
      * eapply PA_list_drop_step with (d := d).
        { eapply ConjunctionE2. eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert_hyp. }
Qed.

Theorem PA_list_drop_shift (ps : list (frm L_arith)) (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith)
  (TAIL : PA_context ps ⊢ program_at list_tl_program [c] c')
  (DROP : PA_context ps ⊢ program_at list_drop_program [k; c'] d)
  : PA_context ps ⊢ program_at list_drop_program [Succ k; c] d.
Proof.
  eapply PA_drop_shift_case with (k := k) (c := c) (c' := c').
  - eapply ImplicationE; [ | exact TAIL].
    pose proof (PA_substitutivity (list_subst [k; c; c']) _ PA_drop_shift_condition) as INST.
    rewrite drop_shift_condition_subst in INST. eapply extend_proves; [eapply PA_context_extends | exact INST].
  - intros d'. eapply program_at_output with (out := d'); [reflexivity | | ].
    + eapply ImplicationE with (A := program_at list_drop_program [k; c'] d).
      * eapply ImplicationE with (A := program_at list_drop_program [k; c'] d').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity. }
        { eapply ConjunctionE1. eapply proves_insert_hyp. }
      * eapply proves_insert. exact DROP.
    + eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Lemma PA_list_nth_case (ps : list (frm L_arith)) (c : trm L_arith) (k : trm L_arith) (v : trm L_arith) (C : frm L_arith)
  (NTH : PA_context ps ⊢ program_at list_nth_program [c; k] v)
  (CASE : forall d : trm L_arith, PA_context (program_at list_hd_program [d] v :: program_at list_drop_program [k; c] d :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_drop) (ins := [k; c]); [reflexivity | ]. intros d.
  eapply PA_program_total_case with (p := isPR_program isPR1_lcode_hd) (ins := [d]); [reflexivity | ]. intros v'.
  assert (EQUAL : PA_context (program_at list_hd_program [d] v' :: program_at list_drop_program [k; c] d :: ps) ⊢ Eqn_frm v' v).
  { eapply ImplicationE with (A := program_at list_nth_program [c; k] v).
    - eapply ImplicationE with (A := program_at list_nth_program [c; k] v').
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
      + eapply PA_list_nth_intro with (d := d).
        * eapply proves_insert. eapply proves_insert_hyp.
        * eapply proves_insert_hyp.
    - do 2 eapply proves_insert. exact NTH.
  }
  eapply ImplicationE with (A := program_at list_hd_program [d] v).
  - eapply proves_insert. eapply ImplicationI. exact (CASE d).
  - eapply program_at_output with (out := v'); [reflexivity | exact EQUAL | eapply proves_insert_hyp].
Qed.

Theorem PA_list_nth_shift (ps : list (frm L_arith)) (k : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (v : trm L_arith)
  (TAIL : PA_context ps ⊢ program_at list_tl_program [c] c')
  (NTH : PA_context ps ⊢ program_at list_nth_program [c'; k] v)
  : PA_context ps ⊢ program_at list_nth_program [c; Succ k] v.
Proof.
  eapply PA_list_nth_case with (NTH := NTH). intros d.
  eapply PA_list_nth_intro with (d := d); [ | eapply proves_insert_hyp].
  eapply PA_list_drop_shift with (c' := c').
  - do 2 eapply proves_insert. exact TAIL.
  - eapply proves_insert. eapply proves_insert_hyp.
Qed.

(** This witness names the predicate subprogram already selected by
    isPR1_cp_s. Its connection to that factory is definitional. *)
Definition cp_s_predicate (i : nat) (xs : Vector.t nat 1) : bool :=
  Nat.ltb (xs !! Fin.FZ) (sum_from_0_to (S i)).

Lemma cp_s_predicate_PR
  : isPR 2 (fun xs : Vector.t nat 2 => Nat.b2n (cp_s_predicate (V.head xs) (V.tail xs))).
Proof.
  unfold cp_s_predicate.
  eapply isPR2_compose with (f := fun x : nat => fun y : nat => Nat.b2n (Nat.ltb x y)) (g1 := fun v : Vector.t nat 2 => V.tail v !! Fin.FZ) (g2 := fun v : Vector.t nat 2 => sum_from_0_to (S (V.head v))); [exact isPR2_ltb | eapply isPR_tail_nth | ].
  eapply isPR1_compose with (f := sum_from_0_to) (g := fun v : Vector.t nat 2 => S (V.head v)); [exact isPR1_sum_from_0_to | ].
  eapply isPR1_compose with (f := S) (g := fun v : Vector.t nat 2 => V.head v); [exact isPR1_succ | eapply isPR_head].
Defined.

Definition cp_s_predicate_program : MuRec 2 :=
  fromPrimRec (isPR_program cp_s_predicate_PR).

Corollary cp_s_predicate_equation
  : cp_s_predicate_program = MR_compose (MRs_cons (MR_proj (Fin.FS Fin.FZ)) (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj Fin.FZ) MRs_nil) MR_succ) MRs_nil) sum_program) MRs_nil)) ltb_program.
Proof.
  reflexivity.
Qed.

Corollary cp_s_program_equation
  : cp_s_program = MR_compose (MRs_cons MR_succ (MRs_cons (MR_proj Fin.FZ) MRs_nil)) (bmin_program 1 cp_s_predicate cp_s_predicate_PR).
Proof.
  reflexivity.
Qed.

Lemma PA_cp_s_predicate (ps : list (frm L_arith)) (i : trm L_arith) (c : trm L_arith) (t : trm L_arith) (out : trm L_arith)
  (SUM : PA_context ps ⊢ program_at sum_program [Succ i] t)
  (TEST : PA_context ps ⊢ program_at ltb_program [c; t] out)
  : PA_context ps ⊢ program_at cp_s_predicate_program [i; c] out.
Proof.
  rewrite cp_s_predicate_equation. eapply PA_program_compose_intro with (mids := [c; t]); [reflexivity | reflexivity | | exact TEST].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI].
    eapply PA_program_compose_intro with (mids := [Succ i]); [reflexivity | reflexivity | | exact SUM].
    eapply ConjunctionI; [ | eapply EquationI].
    eapply PA_program_compose_intro with (mids := [i]); [reflexivity | reflexivity | | ].
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
    + eapply BiconditionalE2.
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_succ].
      * eapply EquationI.
Qed.

Theorem PA_cp_s_value (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (t : trm L_arith)
  (SUM : PA_context ps ⊢ triangular_frm (Plus x y) t)
  : PA_context ps ⊢ program_at cp_s_program [Plus t y] (Plus x y).
Proof.
  rewrite cp_s_program_equation.
  eapply PA_program_compose_intro with (mids := [Succ (Plus t y); Plus t y]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply BiconditionalE2.
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_succ].
      * eapply EquationI.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
  - eapply PA_bmin_minimum; [reflexivity | | | ].
    + intros ps' EXTENDS u BOUND. eapply PA_sum_witness_case with (n := Succ u).
      * eapply extend_proves; [eapply PA_context_extends | ].
        pose proof (PA_substitutivity (one_subst 0 (Succ u)) _ PA_sum_witness) as INST.
        rewrite sum_witness_subst in INST. exact INST.
      * intros t'. eapply PA_cp_s_predicate with (t := t').
        { eapply ConjunctionE1. eapply proves_insert_hyp. }
        { eapply PA_program_ltb_le. eapply PA_cantor_interval_min.
          - eapply PA_context_extends.
          - eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact SUM].
          - eapply ConjunctionE2. eapply proves_insert_hyp.
          - eapply proves_insert. exact BOUND.
        }
    + eapply PA_cp_s_predicate with (t := Plus (Succ (Plus x y)) t).
      * eapply PA_sum_succ. eapply PA_sum_from_triangular. exact SUM.
      * eapply PA_program_ltb_true. eapply PA_cantor_interval. eapply PA_context_extends.
    + eapply PA_cantor_bound; [eapply PA_context_extends | exact SUM].
Qed.

Lemma PA_cp_snd_value (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (t : trm L_arith)
  (SUM : PA_context ps ⊢ triangular_frm (Plus x y) t)
  : PA_context ps ⊢ program_at cp_snd_program [Plus t y] y.
Proof.
  rewrite cp_snd_program_equation.
  eapply PA_program_compose_intro with (mids := [Plus t y; t]); [reflexivity | reflexivity | | eapply PA_program_sub_cancel].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI].
    eapply PA_program_compose_intro with (mids := [Plus x y]); [reflexivity | reflexivity | | ].
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_cp_s_value. exact SUM.
    + eapply PA_sum_from_triangular. exact SUM.
Qed.

Lemma PA_cp_fst_value (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (t : trm L_arith)
  (SUM : PA_context ps ⊢ triangular_frm (Plus x y) t)
  : PA_context ps ⊢ program_at cp_fst_program [Plus t y] x.
Proof.
  rewrite cp_fst_program_equation.
  eapply PA_program_compose_intro with (mids := [Plus x y; y]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_cp_s_value. exact SUM.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_cp_snd_value. exact SUM.
  - eapply program_binary_transport with (t := Plus y x) (u := y).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_add_comm].
    + eapply EquationI.
    + eapply PA_program_sub_cancel.
Qed.

Theorem PA_pair_decode (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; y] c)
  : PA_context ps ⊢ Con_frm (program_at cp_fst_program [c] x) (program_at cp_snd_program [c] y).
Proof.
  eapply PA_pair_case with (PAIR := PAIR). intros t. eapply ConjunctionI.
  - eapply ImplicationE with (A := program_at cp_fst_program [Plus t y] x).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | z] LT; [ | lia]. eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply PA_cp_fst_value. eapply proves_insert. eapply proves_insert_hyp.
  - eapply ImplicationE with (A := program_at cp_snd_program [Plus t y] y).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | z] LT; [ | lia]. eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply PA_cp_snd_value. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_list_cons_decode (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; y] c)
  : PA_context ps ⊢ Con_frm (program_at list_hd_program [c] x) (program_at list_tl_program [c] y).
Proof.
  eapply PA_list_cons_case with (CONS := CONS). intros r.
  assert (PAIR : PA_context (Eqn_frm c (Succ r) :: program_at pair_program [x; y] r :: ps) ⊢ program_at pair_program [x; y] r).
  { eapply proves_insert. eapply proves_insert_hyp. }
  obtain DECODE with PAIR by PA_pair_decode.
  assert (PRED : PA_context (Eqn_frm c (Succ r) :: program_at pair_program [x; y] r :: ps) ⊢ program_at pred_program [c] r).
  { eapply ImplicationE with (A := program_at pred_program [Succ r] r).
    - eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | z] LT; [ | lia]. eapply proves_symmetry. eapply proves_insert_hyp.
    - eapply PA_program_pred_succ.
  }
  eapply ConjunctionI.
  - rewrite list_hd_program_equation. eapply PA_program_compose_intro with (mids := [r]); [reflexivity | reflexivity | | ].
    + eapply ConjunctionI; [exact PRED | eapply EquationI].
    + eapply ConjunctionE1. exact DECODE.
  - rewrite list_tl_program_equation. eapply PA_program_compose_intro with (mids := [r]); [reflexivity | reflexivity | | ].
    + eapply ConjunctionI; [exact PRED | eapply EquationI].
    + eapply ConjunctionE2. exact DECODE.
Qed.

Lemma PA_list_nth_cons_zero (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; y] c)
  : PA_context ps ⊢ program_at list_nth_program [c; Zero] x.
Proof.
  eapply PA_list_nth_intro with (d := c); [eapply PA_list_drop_zero | ].
  eapply ConjunctionE1. eapply PA_list_cons_decode. exact CONS.
Qed.

Theorem PA_list_nth_cons_succ (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith) (k : trm L_arith) (v : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; y] c)
  (NTH : PA_context ps ⊢ program_at list_nth_program [y; k] v)
  : PA_context ps ⊢ program_at list_nth_program [c; Succ k] v.
Proof.
  eapply PA_list_nth_shift with (c' := y); [ | exact NTH].
  eapply ConjunctionE2. eapply PA_list_cons_decode. exact CONS.
Qed.

(** ** History *)

(** These are the literal history and final application subprograms selected
    by isPR_cov_rec. No external specification is reflected into arithmetic. *)
Definition cov_history_program (n : nat) (p : PrimRec (S (S n))) : PrimRec (S n) :=
  PR_primRec n (isPR_program (isPR_const n 0)) (PR_compose (S (S n)) 2 (PRs_cons (S (S n)) 1 p (PRs_cons (S (S n)) 0 (PR_proj (S (S n)) (Fin.FS Fin.FZ)) (PRs_nil (S (S n))))) (isPR_program isPR2_lcode_cons)).

Definition cov_program (n : nat) (p : PrimRec (S (S n))) : MuRec (S n) :=
  MR_compose (MRs_cons (MR_proj Fin.FZ) (MRs_cons (fromPrimRec (cov_history_program n p)) (fromPrimRecs (isPRs_program (isPRs_tail n))))) (fromPrimRec p).

Lemma cov_program_equation (n : nat) (g : nat -> nat -> Vector.t nat n -> nat) (PR_g : isPR (S (S n)) (fun xs : Vector.t nat (S (S n)) => g (xs !! Fin.FZ) (xs !! Fin.FS Fin.FZ) (V.tail (V.tail xs))))
  : fromPrimRec (isPR_program (isPR_cov_rec g PR_g)) = cov_program n (isPR_program PR_g).
Proof.
  destruct PR_g as [p SPEC]. unfold isPR_cov_rec, cov_program, cov_history_program.
  destruct (isPR_const n 0) as [p' SPEC']. destruct (isPRs_tail n) as [ps SPECS]. reflexivity.
Qed.

Lemma PA_programs_tail (ps : list (frm L_arith)) (n : nat) (k : trm L_arith) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ programs_at (fromPrimRecs (isPRs_program (isPRs_tail n))) (k :: ins) ins.
Proof.
  unfold isPRs_tail. rewrite isPRs_program_ext. eapply PA_programs_nth_map.
  - simpl. lia.
  - exact LEN.
  - intros i. reflexivity.
Qed.

Lemma PA_cov_history_zero (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (Zero :: ins) Zero.
Proof.
  unfold cov_history_program. eapply PA_program_primRec_zero; [exact LEN | ].
  eapply PA_program_const_value. exact LEN.
Qed.

Lemma PA_cov_history_succ (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (v : trm L_arith) (h' : trm L_arith)
  (LEN : length ins = n)
  (HIST : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec p) (k :: h :: ins) v)
  (CONS : PA_context ps ⊢ program_at list_cons_program [v; h] h')
  : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (Succ k :: ins) h'.
Proof.
  unfold cov_history_program in HIST |- *. eapply PA_program_primRec_succ with (out := h); [exact LEN | exact HIST | ].
  eapply PA_program_compose_intro with (mids := [v; h]); [now rewrite !length_cons, LEN | reflexivity | | exact CONS].
  eapply ConjunctionI; [exact VALUE | ]. eapply ConjunctionI; [ | eapply EquationI].
  eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). simpl. lia.
Qed.

Lemma PA_cov_intro (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (v : trm L_arith)
  (LEN : length ins = n)
  (HIST : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec p) (k :: h :: ins) v)
  : PA_context ps ⊢ program_at (cov_program n p) (k :: ins) v.
Proof.
  unfold cov_program. eapply PA_program_compose_intro with (mids := k :: h :: ins); [now rewrite !length_cons, LEN | now rewrite !length_cons, LEN | | exact VALUE].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := Fin.FZ). simpl. lia.
  - eapply ConjunctionI; [exact HIST | ]. eapply PA_programs_tail. exact LEN.
Qed.

Definition hist_get_program : MuRec 3 :=
  fromPrimRec (isPR_program isPR3_hist_get).

Corollary hist_get_program_equation
  : hist_get_program = MR_compose (MRs_cons (MR_proj Fin.FZ) (MRs_cons (MR_compose (MRs_cons (MR_proj (Fin.FS Fin.FZ)) (MRs_cons (MR_compose (MRs_cons (MR_proj (Fin.FS (Fin.FS Fin.FZ))) MRs_nil) MR_succ) MRs_nil)) sub_program) MRs_nil)) list_nth_program.
Proof.
  reflexivity.
Qed.

Lemma PA_hist_get_intro (ps : list (frm L_arith)) (h : trm L_arith) (k : trm L_arith) (i : trm L_arith) (d : trm L_arith) (v : trm L_arith)
  (GAP : PA_context ps ⊢ Eqn_frm k (Plus (Succ i) d))
  (NTH : PA_context ps ⊢ program_at list_nth_program [h; d] v)
  : PA_context ps ⊢ program_at hist_get_program [h; k; i] v.
Proof.
  rewrite hist_get_program_equation. eapply PA_program_compose_intro with (mids := [h; d]); [reflexivity | reflexivity | | exact NTH].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI].
    eapply PA_program_compose_intro with (mids := [k; Succ i]); [reflexivity | reflexivity | | ].
    + eapply ConjunctionI.
      * eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
      * eapply ConjunctionI; [ | eapply EquationI].
        eapply PA_program_compose_intro with (mids := [i]); [reflexivity | reflexivity | | ].
        { eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FS (Fin.FS Fin.FZ)). reflexivity. }
        { eapply BiconditionalE2.
          - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_succ].
          - eapply EquationI.
        }
    + eapply program_binary_transport with (t := Plus (Succ i) d) (u := Succ i).
      * eapply proves_symmetry. exact GAP.
      * eapply EquationI.
      * eapply PA_program_sub_cancel.
Qed.

Definition history_matrix (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (i : trm L_arith) (d : trm L_arith) (v : trm L_arith) : frm L_arith :=
  Imp_frm (Eqn_frm k (Plus (Succ i) d)) (Imp_frm (program_at (cov_program n p) (i :: ins) v) (program_at list_nth_program [h; d] v)).

Lemma history_matrix_subst (n : nat) (p : PrimRec (S (S n))) (s : subst L_arith) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (i : trm L_arith) (d : trm L_arith) (v : trm L_arith)
  (LEN : length ins = n)
  : subst_frm s (history_matrix n p ins k h i d v) = history_matrix n p (map (subst_trm s) ins) (subst_trm s k) (subst_trm s h) (subst_trm s i) (subst_trm s d) (subst_trm s v).
Proof.
  unfold history_matrix. rewrite !subst_frm_Imp, subst_frm_Eqn, subst_trm_Plus, subst_trm_Succ.
  rewrite program_at_subst with (p := cov_program n p) by now rewrite length_cons, LEN.
  rewrite program_at_subst by reflexivity. reflexivity.
Qed.

Definition history_property_template (n : nat) (p : PrimRec (S (S n))) : frm L_arith :=
  All_frm (n + 2) (All_frm (n + 3) (All_frm (n + 4) (history_matrix n p (vars 2 n) (Var_trm 0) (Var_trm 1) (Var_trm (n + 2)) (Var_trm (n + 3)) (Var_trm (n + 4))))).

Definition history_property (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) : frm L_arith :=
  subst_frm (list_subst (k :: h :: ins)) (history_property_template n p).

Lemma history_property_template_free (n : nat) (p : PrimRec (S (S n))) (z : ivar)
  (FREE : is_free_in_frm z (history_property_template n p) = true)
  : z < n + 2.
Proof.
  destruct (lt_dec z (n + 2)) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z (history_property_template n p) = false).
  { unfold history_property_template.
    change (((is_free_in_frm z (history_matrix n p (vars 2 n) (Var_trm 0) (Var_trm 1) (Var_trm (n + 2)) (Var_trm (n + 3)) (Var_trm (n + 4))) && negb (z =? n + 4)) && negb (z =? n + 3)) && negb (z =? n + 2) = false).
    destruct (Nat.eq_dec z (n + 2)) as [EQ | NE].
    - subst z. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
    - destruct (Nat.eq_dec z (n + 3)) as [EQ | NE'].
      + subst z. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
      + destruct (Nat.eq_dec z (n + 4)) as [EQ | NE''].
        * subst z. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
        * assert (FRESH' : is_free_in_frm z (history_matrix n p (vars 2 n) (Var_trm 0) (Var_trm 1) (Var_trm (n + 2)) (Var_trm (n + 3)) (Var_trm (n + 4))) = false).
          { unfold history_matrix. rewrite !is_free_in_frm_unfold. rewrite !orb_false_iff. splits.
            - rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
            - rewrite is_free_in_trm_Plus, is_free_in_trm_Succ, !is_free_in_trm_Var, orb_false_iff, !Nat.eqb_neq. split; lia.
            - eapply program_at_fresh.
              + simpl. rewrite length_vars. reflexivity.
              + econs.
                { rewrite is_free_in_trm_Var, Nat.eqb_neq. lia. }
                { rewrite Forall_forall. intros t IN. eapply vars_fresh with (a := 2) (k := n); [lia | exact IN]. }
              + rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
            - eapply program_at_fresh; [reflexivity | | ].
              + repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
              + rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
          }
          rewrite FRESH'. reflexivity.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma history_property_subst (n : nat) (p : PrimRec (S (S n))) (s : subst L_arith) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith)
  (LEN : length ins = n)
  : subst_frm s (history_property n p ins k h) = history_property n p (map (subst_trm s) ins) (subst_trm s k) (subst_trm s h).
Proof.
  unfold history_property. rewrite subst_list_template; [reflexivity | ].
  intros z FREE. obtain LT with FREE by history_property_template_free. simpl. lia.
Qed.

Lemma history_property_fresh (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (z : ivar)
  (LEN : length ins = n)
  (FRESH : Forall (fun t : trm L_arith => is_free_in_trm z t = false) (k :: h :: ins))
  : is_free_in_frm z (history_property n p ins k h) = false.
Proof.
  unfold history_property. eapply list_template_fresh; [ | exact FRESH].
  intros y FREE. obtain LT with FREE by history_property_template_free. simpl. lia.
Qed.

Lemma history_property_instantiate (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (i : trm L_arith) (d : trm L_arith) (v : trm L_arith)
  (LEN : length ins = n)
  : subst_frm (cons_subst (n + 4) v (cons_subst (n + 3) d (cons_subst (n + 2) i (list_subst (k :: h :: ins))))) (history_matrix n p (vars 2 n) (Var_trm 0) (Var_trm 1) (Var_trm (n + 2)) (Var_trm (n + 3)) (Var_trm (n + 4))) = history_matrix n p ins k h i d v.
Proof.
  rewrite history_matrix_subst by eapply length_vars.
  assert (INPUTS : map (subst_trm (cons_subst (n + 4) v (cons_subst (n + 3) d (cons_subst (n + 2) i (list_subst (k :: h :: ins)))))) (vars 2 n) = ins).
  { eapply subst_vars_eq; [exact LEN | ]. intros z LT.
    repeat rewrite cons_subst_other by lia. unfold list_subst. simpl nth. eapply nth_indep. lia.
  }
  rewrite INPUTS. repeat rewrite subst_trm_Var.
  repeat first [rewrite cons_subst_same | rewrite cons_subst_other by lia]. reflexivity.
Qed.

Lemma PA_history_property_intro (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith)
  (LEN : length ins = n)
  (PROVE : forall i : trm L_arith, forall d : trm L_arith, forall v : trm L_arith, PA_context ps ⊢ history_matrix n p ins k h i d v)
  : PA_context ps ⊢ history_property n p ins k h.
Proof.
  unfold history_property, history_property_template. eapply PA_All_subst_intro. intros i.
  eapply PA_All_subst_intro. intros d. eapply PA_All_subst_intro. intros v.
  rewrite history_property_instantiate by exact LEN. exact (PROVE i d v).
Qed.

Lemma PA_history_property_elim (Gamma : ensemble (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (i : trm L_arith) (d : trm L_arith) (v : trm L_arith)
  (LEN : length ins = n)
  (PROVE : Gamma ⊢ history_property n p ins k h)
  (GAP : Gamma ⊢ Eqn_frm k (Plus (Succ i) d))
  (VALUE : Gamma ⊢ program_at (cov_program n p) (i :: ins) v)
  : Gamma ⊢ program_at list_nth_program [h; d] v.
Proof.
  unfold history_property, history_property_template in PROVE.
  pose proof (for_All_subst_E Gamma _ (n + 2) _ i PROVE) as INST.
  pose proof (for_All_subst_E Gamma _ (n + 3) _ d INST) as INST'.
  pose proof (for_All_subst_E Gamma _ (n + 4) _ v INST') as INST''.
  rewrite history_property_instantiate in INST'' by exact LEN.
  eapply ImplicationE; [ | exact VALUE]. eapply ImplicationE; [exact INST'' | exact GAP].
Qed.

Definition history_witness_template (n : nat) (p : PrimRec (S (S n))) : frm L_arith :=
  Exs_frm (n + 1) (Con_frm (program_at (fromPrimRec (cov_history_program n p)) (Var_trm 0 :: vars 1 n) (Var_trm (n + 1))) (history_property n p (vars 1 n) (Var_trm 0) (Var_trm (n + 1)))).

Definition history_witness (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) : frm L_arith :=
  subst_frm (list_subst (k :: ins)) (history_witness_template n p).

Lemma history_witness_template_free (n : nat) (p : PrimRec (S (S n))) (z : ivar)
  (FREE : is_free_in_frm z (history_witness_template n p) = true)
  : z < n + 1.
Proof.
  destruct (lt_dec z (n + 1)) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z (history_witness_template n p) = false).
  { destruct (Nat.eq_dec z (n + 1)) as [EQ | NE].
    - subst z. unfold history_witness_template. eapply Exs_bound_closed.
    - assert (GRAPH : is_free_in_frm z (program_at (fromPrimRec (cov_history_program n p)) (Var_trm 0 :: vars 1 n) (Var_trm (n + 1))) = false).
      { eapply program_at_fresh.
        - now rewrite length_cons, length_vars.
        - econs.
          + eapply is_free_in_trm_Var'. lia.
          + rewrite Forall_forall. intros t IN. eapply vars_fresh with (a := 1) (k := n); [lia | exact IN].
        - eapply is_free_in_trm_Var'. lia.
      }
      assert (PROP : is_free_in_frm z (history_property n p (vars 1 n) (Var_trm 0) (Var_trm (n + 1))) = false).
      { eapply history_property_fresh; [eapply length_vars | ]. repeat econs.
        - eapply is_free_in_trm_Var'. lia.
        - eapply is_free_in_trm_Var'. lia.
        - rewrite Forall_forall. intros t IN. eapply vars_fresh with (a := 1) (k := n); [lia | exact IN].
      }
      change ((is_free_in_frm z (program_at (fromPrimRec (cov_history_program n p)) (Var_trm 0 :: vars 1 n) (Var_trm (n + 1))) || is_free_in_frm z (history_property n p (vars 1 n) (Var_trm 0) (Var_trm (n + 1)))) && negb (z =? n + 1) = false).
      rewrite GRAPH, PROP. reflexivity.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma history_witness_subst (n : nat) (p : PrimRec (S (S n))) (s : subst L_arith) (ins : list (trm L_arith)) (k : trm L_arith)
  (LEN : length ins = n)
  : subst_frm s (history_witness n p ins k) = history_witness n p (map (subst_trm s) ins) (subst_trm s k).
Proof.
  unfold history_witness. rewrite subst_list_template; [reflexivity | ].
  intros z FREE. obtain LT with FREE by history_witness_template_free. simpl. lia.
Qed.

Lemma history_witness_instantiate (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith)
  (LEN : length ins = n)
  : subst_frm (cons_subst (n + 1) h (list_subst (k :: ins))) (Con_frm (program_at (fromPrimRec (cov_history_program n p)) (Var_trm 0 :: vars 1 n) (Var_trm (n + 1))) (history_property n p (vars 1 n) (Var_trm 0) (Var_trm (n + 1)))) = Con_frm (program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h) (history_property n p ins k h).
Proof.
  unfold Con_frm. rewrite subst_frm_Neg, subst_frm_Imp, subst_frm_Neg.
  rewrite history_property_subst by eapply length_vars.
  rewrite program_at_subst by now rewrite length_cons, length_vars.
  assert (INPUTS : map (subst_trm (cons_subst (n + 1) h (list_subst (k :: ins)))) (vars 1 n) = ins).
  { eapply subst_vars_eq; [exact LEN | ]. intros z LT.
    rewrite cons_subst_other by lia. unfold list_subst. simpl nth. eapply nth_indep. lia.
  }
  simpl map. rewrite INPUTS, !subst_trm_Var, cons_subst_same, cons_subst_other by lia. reflexivity.
Qed.

Lemma PA_history_witness_intro (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith)
  (LEN : length ins = n)
  (HIST : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h)
  (PROP : PA_context ps ⊢ history_property n p ins k h)
  : PA_context ps ⊢ history_witness n p ins k.
Proof.
  unfold history_witness, history_witness_template. eapply for_Exs_subst_I with (t := h).
  rewrite history_witness_instantiate by exact LEN. eapply ConjunctionI; [exact HIST | exact PROP].
Qed.

Lemma PA_history_witness_case (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ history_witness n p ins k)
  (CASE : forall h : trm L_arith, PA_context (Con_frm (program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h) (history_property n p ins k h) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold history_witness, history_witness_template in PROVE.
  eapply PA_Exs_subst_case with (PROVE := PROVE). intros h.
  rewrite history_witness_instantiate by exact LEN. exact (CASE h).
Qed.

Lemma PA_zero_succ_case (ps : list (frm L_arith)) (t : trm L_arith) (C : frm L_arith)
  (ZERO : PA_context (Eqn_frm t Zero :: ps) ⊢ C)
  (SUCC : forall t' : trm L_arith, PA_context (Eqn_frm t (Succ t') :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply DisjunctionE with (A := Lt Zero t) (B := Eqn_frm Zero t).
  - eapply BiconditionalE1.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q8_inst.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_le].
  - change (PA_context (Lt Zero t :: ps) ⊢ C).
    eapply PA_lt_gap_case with (t := Zero) (t' := t); [eapply proves_insert_hyp | ]. intros d.
    eapply ImplicationE with (A := Eqn_frm t (Succ d)).
    + do 2 eapply proves_insert. eapply ImplicationI. exact (SUCC d).
    + eapply proves_transitivity with (t2 := Plus Zero (Succ d)); [eapply proves_insert_hyp | ].
      eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_add].
  - eapply ImplicationE with (A := Eqn_frm t Zero).
    + eapply proves_insert. eapply ImplicationI. exact ZERO.
    + eapply proves_symmetry. eapply proves_insert_hyp.
Qed.

Lemma PA_history_property_zero (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ history_property n p ins Zero Zero.
Proof.
  eapply PA_history_property_intro; [exact LEN | ]. intros i d v. unfold history_matrix. do 2 eapply ImplicationI.
  eapply ContradictionE. eapply ContradictionI with (A := Eqn_frm (Succ (Plus i d)) Zero).
  - eapply proves_transitivity with (t2 := Plus (Succ i) d).
    + eapply proves_symmetry. do 2 eapply proves_insert. eapply extend_proves; [eapply PA_context_extends | eapply PA_add_succ_l].
    + eapply proves_symmetry. eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q1_inst.
Qed.

Lemma PA_history_next_nth (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (out : trm L_arith) (h' : trm L_arith) (i : trm L_arith) (d : trm L_arith) (v : trm L_arith)
  (LEN : length ins = n)
  (HIST : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h)
  (PROP : PA_context ps ⊢ history_property n p ins k h)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec p) (k :: h :: ins) out)
  (CONS : PA_context ps ⊢ program_at list_cons_program [out; h] h')
  (GAP : PA_context ps ⊢ Eqn_frm (Succ k) (Plus (Succ i) d))
  (PROVE : PA_context ps ⊢ program_at (cov_program n p) (i :: ins) v)
  : PA_context ps ⊢ program_at list_nth_program [h'; d] v.
Proof.
  eapply PA_zero_succ_case with (t := d).
  - assert (EQUAL : PA_context (Eqn_frm d Zero :: ps) ⊢ Eqn_frm k i).
    { eapply ImplicationE with (A := Eqn_frm (Succ k) (Succ i)).
      - eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q2_inst.
      - eapply proves_transitivity with (t2 := Plus (Succ i) d).
        { eapply proves_insert. exact GAP. }
        eapply proves_transitivity with (t2 := Plus (Succ i) Zero).
        + eapply Plus_cong; [eapply EquationI | eapply proves_insert_hyp].
        + eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q3_inst.
    }
    assert (PROVE' : PA_context (Eqn_frm d Zero :: ps) ⊢ program_at (cov_program n p) (k :: ins) v).
    { eapply ImplicationE with (A := program_at (cov_program n p) (i :: ins) v).
      - eapply program_at_cong; [now rewrite length_cons, LEN | now rewrite length_cons, LEN | | eapply EquationI].
        intros [ | z] LT; simpl nth.
        + eapply proves_symmetry. exact EQUAL.
        + eapply EquationI.
      - eapply proves_insert. exact PROVE.
    }
    assert (OUTPUT : PA_context (Eqn_frm d Zero :: ps) ⊢ Eqn_frm out v).
    { eapply ImplicationE with (A := program_at (cov_program n p) (k :: ins) v); [ | exact PROVE'].
      eapply ImplicationE with (A := program_at (cov_program n p) (k :: ins) out).
      - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. now rewrite length_cons, LEN.
      - eapply PA_cov_intro with (h := h); [exact LEN | | ].
        + eapply proves_insert. exact HIST.
        + eapply proves_insert. exact VALUE.
    }
    eapply ImplicationE with (A := program_at list_nth_program [h'; Zero] out).
    + eapply program_at_cong; [reflexivity | reflexivity | | exact OUTPUT].
      intros [ | [ | z]] LT; simpl nth; [eapply EquationI | | lia]. eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply PA_list_nth_cons_zero. eapply proves_insert. exact CONS.
  - intros d'. assert (GAP' : PA_context (Eqn_frm d (Succ d') :: ps) ⊢ Eqn_frm k (Plus (Succ i) d')).
    { eapply ImplicationE with (A := Eqn_frm (Succ k) (Succ (Plus (Succ i) d'))).
      - eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q2_inst.
      - eapply proves_transitivity with (t2 := Plus (Succ i) d).
        { eapply proves_insert. exact GAP. }
        eapply proves_transitivity with (t2 := Plus (Succ i) (Succ d')).
        + eapply Plus_cong; [eapply EquationI | eapply proves_insert_hyp].
        + eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q4_inst.
    }
    eapply ImplicationE with (A := program_at list_nth_program [h'; Succ d'] v).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | [ | z]] LT; simpl nth; [eapply EquationI | | lia]. eapply proves_symmetry. eapply proves_insert_hyp.
    + eapply PA_list_nth_cons_succ with (x := out) (y := h).
      * eapply proves_insert. exact CONS.
      * eapply PA_history_property_elim with (k := k) (i := i); [exact LEN | | exact GAP' | ].
        { eapply proves_insert. exact PROP. }
        { eapply proves_insert. exact PROVE. }
Qed.

Lemma PA_history_property_succ (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (out : trm L_arith) (h' : trm L_arith)
  (LEN : length ins = n)
  (HIST : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h)
  (PROP : PA_context ps ⊢ history_property n p ins k h)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec p) (k :: h :: ins) out)
  (CONS : PA_context ps ⊢ program_at list_cons_program [out; h] h')
  : PA_context ps ⊢ history_property n p ins (Succ k) h'.
Proof.
  eapply PA_history_property_intro; [exact LEN | ]. intros i d v. unfold history_matrix. do 2 eapply ImplicationI.
  change (PA_context (program_at (cov_program n p) (i :: ins) v :: Eqn_frm (Succ k) (Plus (Succ i) d) :: ps) ⊢ program_at list_nth_program [h'; d] v).
  eapply PA_history_next_nth with (out := out) (i := i); [exact LEN | | | | | | eapply proves_insert_hyp].
  - do 2 eapply proves_insert. exact HIST.
  - do 2 eapply proves_insert. exact PROP.
  - do 2 eapply proves_insert. exact VALUE.
  - do 2 eapply proves_insert. exact CONS.
  - eapply proves_insert. eapply proves_insert_hyp.
Qed.

(** The existential history and its lookup invariant are established by PA_rec
    induction on a variable. All list entries and indices remain arbitrary. *)
Theorem PA_history_witness (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith)
  (LEN : length ins = n)
  : PA_context ps ⊢ history_witness n p ins k.
Proof.
  set (x := S (max (PA_context_last ps) (maxs (map last_ivar_trm ins)))).
  assert (FRESH : forall t : trm L_arith, In t ins -> is_free_in_trm x t = false).
  { eapply program_terms_fresh. unfold x. lia. }
  assert (SUBST : forall t : trm L_arith, subst_frm (one_subst x t) (history_witness n p ins (Var_trm x)) = history_witness n p ins t).
  { intros t. rewrite history_witness_subst by exact LEN. rewrite map_one_subst_fresh by exact FRESH.
    rewrite subst_trm_Var, one_subst_same. reflexivity.
  }
  assert (IND : PA_context ps ⊢ subst_frm (one_subst x k) (history_witness n p ins (Var_trm x))).
  { eapply PA_induction_at.
    - eapply PA_context_extends.
    - eapply PA_context_fresh. unfold x. lia.
    - rewrite SUBST. eapply PA_history_witness_intro with (h := Zero); [exact LEN | | ].
      + eapply PA_cov_history_zero. exact LEN.
      + eapply PA_history_property_zero. exact LEN.
    - rewrite SUBST. change (PA_context (history_witness n p ins (Var_trm x) :: ps) ⊢ history_witness n p ins (Succ (Var_trm x))).
      eapply PA_history_witness_case with (k := Var_trm x); [exact LEN | eapply proves_insert_hyp | ]. intros h.
      eapply PA_program_total_case with (p := p) (ins := Var_trm x :: h :: ins); [now rewrite !length_cons, LEN | ]. intros out.
      eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [out; h]); [reflexivity | ]. intros h'.
      eapply PA_history_witness_intro with (h := h'); [exact LEN | | ].
      + eapply PA_cov_history_succ with (h := h) (v := out); [exact LEN | | | eapply proves_insert_hyp].
        * eapply ConjunctionE1. do 2 eapply proves_insert. eapply proves_insert_hyp.
        * eapply proves_insert. eapply proves_insert_hyp.
      + eapply PA_history_property_succ with (h := h) (out := out); [exact LEN | | | | eapply proves_insert_hyp].
        * eapply ConjunctionE1. do 2 eapply proves_insert. eapply proves_insert_hyp.
        * eapply ConjunctionE2. do 2 eapply proves_insert. eapply proves_insert_hyp.
        * eapply proves_insert. eapply proves_insert_hyp.
  }
  rewrite SUBST in IND. exact IND.
Qed.

Theorem PA_cov_history_nth (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (i : trm L_arith) (d : trm L_arith) (v : trm L_arith)
  (LEN : length ins = n)
  (HIST : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h)
  (GAP : PA_context ps ⊢ Eqn_frm k (Plus (Succ i) d))
  (VALUE : PA_context ps ⊢ program_at (cov_program n p) (i :: ins) v)
  : PA_context ps ⊢ program_at list_nth_program [h; d] v.
Proof.
  eapply PA_history_witness_case with (k := k); [exact LEN | | ].
  - eapply PA_history_witness. exact LEN.
  - intros h'. eapply ImplicationE with (A := program_at list_nth_program [h'; d] v).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | [ | z]] LT; simpl nth; [ | eapply EquationI | lia].
      eapply ImplicationE with (A := program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h).
      * eapply ImplicationE with (A := program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. now rewrite length_cons, LEN. }
        { eapply ConjunctionE1. eapply proves_insert_hyp. }
      * eapply proves_insert. exact HIST.
    + eapply PA_history_property_elim with (k := k) (i := i); [exact LEN | | | ].
      * eapply ConjunctionE2. eapply proves_insert_hyp.
      * eapply proves_insert. exact GAP.
      * eapply proves_insert. exact VALUE.
Qed.

Theorem PA_cov_history_lookup (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (h : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (LEN : length ins = n)
  (HIST : PA_context ps ⊢ program_at (fromPrimRec (cov_history_program n p)) (k :: ins) h)
  (BOUND : PA_context ps ⊢ Lt i k)
  (VALUE : PA_context ps ⊢ program_at (cov_program n p) (i :: ins) v)
  : PA_context ps ⊢ program_at hist_get_program [h; k; i] v.
Proof.
  eapply PA_lt_gap_case with (t := i) (t' := k); [exact BOUND | ]. intros d.
  assert (GAP : PA_context (Eqn_frm k (Plus i (Succ d)) :: ps) ⊢ Eqn_frm k (Plus (Succ i) d)).
  { eapply proves_transitivity with (t2 := Plus i (Succ d)); [eapply proves_insert_hyp | ].
    eapply extend_proves; [eapply PA_context_extends | ].
    eapply proves_transitivity with (t2 := Succ (Plus i d)).
    - eapply PA_from_Q. eapply Q4_inst.
    - eapply proves_symmetry. eapply PA_add_succ_l.
  }
  eapply PA_hist_get_intro with (d := d); [exact GAP | ].
  eapply PA_cov_history_nth with (k := k) (i := i); [exact LEN | | exact GAP | ].
  - eapply proves_insert. exact HIST.
  - eapply proves_insert. exact VALUE.
Qed.

(** ** Lists *)

(** These aliases expose the subprograms already chosen by isPR_lrec. *)
Definition lrec_head_program (n : nat) : PrimRec (S (S n)) :=
  PR_compose (S (S n)) 1 (PRs_cons (S (S n)) 0 (PR_proj (S (S n)) Fin.FZ) (PRs_nil (S (S n)))) (isPR_program isPR1_lcode_hd).

Definition lrec_tail_program (n : nat) : PrimRec (S (S n)) :=
  PR_compose (S (S n)) 1 (PRs_cons (S (S n)) 0 (PR_proj (S (S n)) Fin.FZ) (PRs_nil (S (S n)))) (isPR_program isPR1_lcode_tl).

Definition lrec_get_program (n : nat) : PrimRec (S (S n)) :=
  PR_compose (S (S n)) 3 (PRs_cons (S (S n)) 2 (PR_proj (S (S n)) (Fin.FS Fin.FZ)) (PRs_cons (S (S n)) 1 (PR_proj (S (S n)) Fin.FZ) (PRs_cons (S (S n)) 0 (lrec_tail_program n) (PRs_nil (S (S n)))))) (isPR_program isPR3_hist_get).

Definition lrec_step_program (n : nat) : PrimRec (S (S (S n))) -> PrimRec (S (S n)) :=
  PR_compose (S (S n)) (S (S (S n))) (PRs_cons (S (S n)) (S (S n)) (lrec_head_program n) (PRs_cons (S (S n)) (S n) (lrec_tail_program n) (PRs_cons (S (S n)) n (lrec_get_program n) (isPRs_program (isPRs_tail2 n))))).

Definition lrec_body_program (n : nat) (p : PrimRec n) (p' : PrimRec (S (S (S n)))) : PrimRec (S (S n)) :=
  PR_compose (S (S n)) 3 (PRs_cons (S (S n)) 2 (PR_proj (S (S n)) Fin.FZ) (PRs_cons (S (S n)) 1 (PR_compose (S (S n)) n (isPRs_program (isPRs_tail2 n)) p) (PRs_cons (S (S n)) 0 (lrec_step_program n p') (PRs_nil (S (S n)))))) (isPR_program isPR3_if0).

Definition lrec_program (n : nat) (p : PrimRec n) (p' : PrimRec (S (S (S n)))) : MuRec (S n) :=
  cov_program n (lrec_body_program n p p').

Lemma lrec_program_equation (n : nat) (g : Vector.t nat n -> nat) (g' : nat -> nat -> nat -> Vector.t nat n -> nat) (PR_g : isPR n g) (PR_g' : isPR (S (S (S n))) (fun xs : Vector.t nat (S (S (S n))) => g' (xs !! Fin.FZ) (xs !! Fin.FS Fin.FZ) (xs !! Fin.FS (Fin.FS Fin.FZ)) (V.tail (V.tail (V.tail xs)))))
  : fromPrimRec (isPR_program (isPR_lrec g g' PR_g PR_g')) = lrec_program n (isPR_program PR_g) (isPR_program PR_g').
Proof.
  destruct PR_g as [p SPEC]. destruct PR_g' as [p' SPEC']. unfold isPR_lrec.
  rewrite cov_program_equation with (n := n) (g := fun c : nat => fun h : nat => fun xs : Vector.t nat n => if0 c (g xs) (g' (lcode_hd c) (lcode_tl c) (hist_get h c (lcode_tl c)) xs)).
  unfold lrec_program, lrec_body_program, lrec_step_program, lrec_head_program, lrec_tail_program, lrec_get_program.
  destruct (isPRs_tail2 n) as [ps SPECS]. reflexivity.
Qed.

Lemma PA_lrec_step (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S (S n)))) (ins : list (trm L_arith)) (c : trm L_arith) (h : trm L_arith) (x : trm L_arith) (c' : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (HEAD : PA_context ps ⊢ program_at list_hd_program [c] x)
  (TAIL : PA_context ps ⊢ program_at list_tl_program [c] c')
  (GET : PA_context ps ⊢ program_at hist_get_program [h; c; c'] v)
  (STEP : PA_context ps ⊢ program_at (fromPrimRec p) (x :: c' :: v :: ins) out)
  : PA_context ps ⊢ program_at (fromPrimRec (lrec_step_program n p)) (c :: h :: ins) out.
Proof.
  assert (LEN' : length (c :: h :: ins) = S (S n)).
  { simpl. lia. }
  assert (LEN'' : length (x :: c' :: v :: ins) = S (S (S n))).
  { simpl. lia. }
  unfold lrec_step_program. eapply PA_program_compose_intro with (mids := x :: c' :: v :: ins); [exact LEN' | exact LEN'' | | exact STEP].
  eapply ConjunctionI.
  - unfold lrec_head_program. eapply PA_program_compose_intro with (mids := [c]); [exact LEN' | reflexivity | | exact HEAD].
    eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). exact LEN'.
  - eapply ConjunctionI.
    + unfold lrec_tail_program. eapply PA_program_compose_intro with (mids := [c]); [exact LEN' | reflexivity | | exact TAIL].
      eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). exact LEN'.
    + eapply ConjunctionI.
      * unfold lrec_get_program. eapply PA_program_compose_intro with (mids := [h; c; c']); [exact LEN' | reflexivity | | exact GET].
        eapply ConjunctionI.
        { eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). exact LEN'. }
        eapply ConjunctionI.
        { eapply PA_program_proj_value with (i := Fin.FZ). exact LEN'. }
        eapply ConjunctionI; [ | eapply EquationI].
        unfold lrec_tail_program. eapply PA_program_compose_intro with (mids := [c]); [exact LEN' | reflexivity | | exact TAIL].
        eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FZ). exact LEN'.
      * eapply PA_programs_tail2. exact LEN.
Qed.

Lemma PA_lrec_body (ps : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec (S (S (S n)))) (ins : list (trm L_arith)) (c : trm L_arith) (h : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (BASE : PA_context ps ⊢ program_at (fromPrimRec p) ins v)
  (STEP : PA_context ps ⊢ program_at (fromPrimRec (lrec_step_program n p')) (c :: h :: ins) v')
  (BRANCH : PA_context ps ⊢ program_at if0_program [c; v; v'] out)
  : PA_context ps ⊢ program_at (fromPrimRec (lrec_body_program n p p')) (c :: h :: ins) out.
Proof.
  assert (LEN' : length (c :: h :: ins) = S (S n)).
  { simpl. lia. }
  unfold lrec_body_program. eapply PA_program_compose_intro with (mids := [c; v; v']); [exact LEN' | reflexivity | | exact BRANCH].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := Fin.FZ). exact LEN'.
  - eapply ConjunctionI.
    + eapply PA_program_compose_intro with (mids := ins); [exact LEN' | exact LEN | | exact BASE].
      eapply PA_programs_tail2. exact LEN.
    + eapply ConjunctionI; [exact STEP | eapply EquationI].
Qed.

Lemma PA_lrec_nil (ps : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec (S (S (S n)))) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = n)
  (BASE : PA_context ps ⊢ program_at (fromPrimRec p) ins out)
  : PA_context ps ⊢ program_at (lrec_program n p p') (Zero :: ins) out.
Proof.
  assert (LEN' : length (Zero :: Zero :: ins) = S (S n)).
  { simpl. lia. }
  eapply PA_program_total_case with (p := lrec_step_program n p') (ins := Zero :: Zero :: ins); [exact LEN' | ]. intros v.
  unfold lrec_program. eapply PA_cov_intro with (h := Zero); [exact LEN | | ].
  - eapply PA_cov_history_zero. exact LEN.
  - eapply PA_lrec_body with (v := out) (v' := v); [exact LEN | | eapply proves_insert_hyp | eapply PA_program_if0_zero].
    eapply proves_insert. exact BASE.
Qed.

Definition list_length_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_lcode_length).

Definition list_app_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_lcode_app).

Corollary list_length_program_equation
  : list_length_program = lrec_program 0 (isPR_program (isPR_const 0 0)) (PR_compose 3 1 (PRs_cons 3 0 (PR_proj 3 (Fin.FS (Fin.FS Fin.FZ))) (PRs_nil 3)) PR_succ).
Proof.
  unfold list_length_program, isPR1_lcode_length. rewrite isPR_program_ext. rewrite lrec_program_equation. reflexivity.
Qed.

Corollary list_app_program_equation
  : list_app_program = MR_compose (MRs_cons (MR_proj Fin.FZ) (MRs_cons (MR_proj (Fin.FS Fin.FZ)) MRs_nil)) (lrec_program 1 (PR_proj 1 Fin.FZ) (PR_compose 4 2 (PRs_cons 4 1 (PR_proj 4 Fin.FZ) (PRs_cons 4 0 (PR_proj 4 (Fin.FS (Fin.FS Fin.FZ))) (PRs_nil 4))) (isPR_program isPR2_lcode_cons))).
Proof.
  unfold list_app_program, isPR2_lcode_app. rewrite isPR_program_ext.
  rewrite isPR_program_compose with (n := 2) (m := 2) (gs := fun v : Vector.t nat 2 => VCons 1 (v !! Fin.FZ) (VCons 0 (v !! Fin.FS Fin.FZ) VNil)) (h := fun w : Vector.t nat 2 => lrec (n := 1) (fun v : Vector.t nat 1 => v !! Fin.FZ) (fun x : nat => fun _ : nat => fun acc : nat => fun _ : Vector.t nat 1 => lcode_cons x acc) (V.head w) (V.tail w)).
  change (fromPrimRec (PR_compose _ _ ?gs ?h)) with (MR_compose (fromPrimRecs gs) (fromPrimRec h)).
  rewrite lrec_program_equation. reflexivity.
Qed.

Corollary PA_list_length_nil (ps : list (frm L_arith))
  : PA_context ps ⊢ program_at list_length_program [Zero] Zero.
Proof.
  rewrite list_length_program_equation. eapply PA_lrec_nil; [reflexivity | ]. eapply PA_program_const_value. reflexivity.
Qed.

Lemma PA_list_app_nil (ps : list (frm L_arith)) (c : trm L_arith)
  : PA_context ps ⊢ program_at list_app_program [Zero; c] c.
Proof.
  rewrite list_app_program_equation. eapply PA_program_compose_intro with (mids := [Zero; c]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
  - eapply PA_lrec_nil; [reflexivity | ]. eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
Qed.

Lemma PA_lrec_body_cons (ps : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec (S (S (S n)))) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (h : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (GET : PA_context ps ⊢ program_at hist_get_program [h; c'; c] v)
  (STEP : PA_context ps ⊢ program_at (fromPrimRec p') (x :: c :: v :: ins) out)
  : PA_context ps ⊢ program_at (fromPrimRec (lrec_body_program n p p')) (c' :: h :: ins) out.
Proof.
  eapply PA_program_total_case with (p := p) (ins := ins); [exact LEN | ]. intros v'.
  assert (CONS' : PA_context (program_at (fromPrimRec p) ins v' :: ps) ⊢ program_at list_cons_program [x; c] c').
  { eapply proves_insert. exact CONS. }
  eapply PA_list_cons_case with (CONS := CONS'). intros r.
  eapply PA_lrec_body with (v := v') (v' := out); [exact LEN | | | ].
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_lrec_step with (x := x) (c' := c) (v := v); [exact LEN | | | | ].
    + eapply ConjunctionE1. eapply PA_list_cons_decode. do 3 eapply proves_insert. exact CONS.
    + eapply ConjunctionE2. eapply PA_list_cons_decode. do 3 eapply proves_insert. exact CONS.
    + do 3 eapply proves_insert. exact GET.
    + do 3 eapply proves_insert. exact STEP.
  - eapply ImplicationE with (A := program_at if0_program [Succ r; v'; out] out).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | [ | [ | z]]] LT; try lia.
      * eapply proves_symmetry. eapply proves_insert_hyp.
      * eapply EquationI.
      * eapply EquationI.
    + eapply PA_program_if0_succ.
Qed.

Lemma PA_program_identity_pair (ps : list (frm L_arith)) (p : MuRec 2) (t : trm L_arith) (t' : trm L_arith) (out : trm L_arith)
  : PA_context ps ⊢ Iff_frm (program_at (MR_compose (MRs_cons (@MR_proj 2 Fin.FZ) (MRs_cons (MR_proj (Fin.FS Fin.FZ)) MRs_nil)) p) [t; t'] out) (program_at p [t; t'] out).
Proof.
  eapply BiconditionalI.
  - change (PA_context (program_at (MR_compose (MRs_cons (@MR_proj 2 Fin.FZ) (MRs_cons (MR_proj (Fin.FS Fin.FZ)) MRs_nil)) p) [t; t'] out :: ps) ⊢ program_at p [t; t'] out).
    eapply PA_program_compose_case with (gs := MRs_cons (@MR_proj 2 Fin.FZ) (MRs_cons (MR_proj (Fin.FS Fin.FZ)) MRs_nil)) (h := p) (ins := [t; t']) (out := out); [reflexivity | eapply proves_insert_hyp | ].
    intros ps' EXTENDS mids LEN PROJS PROVE. destruct mids as [ | v [ | v' [ | v'' mids]]]; simpl in LEN; try lia.
    eapply ImplicationE with (A := program_at p [v; v'] out); [ | exact PROVE].
    eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
    intros [ | [ | z]] LT; [ | | lia].
    + eapply BiconditionalE1.
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := Fin.FZ) (ins := [t; t']) (out := v). reflexivity.
      * eapply ConjunctionE1. exact PROJS.
    + eapply BiconditionalE1.
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := Fin.FS Fin.FZ) (ins := [t; t']) (out := v'). reflexivity.
      * eapply ConjunctionE1. eapply ConjunctionE2. exact PROJS.
  - change (PA_context (program_at p [t; t'] out :: ps) ⊢ program_at (MR_compose (MRs_cons (@MR_proj 2 Fin.FZ) (MRs_cons (MR_proj (Fin.FS Fin.FZ)) MRs_nil)) p) [t; t'] out).
    eapply PA_program_compose_intro with (mids := [t; t']); [reflexivity | reflexivity | | eapply proves_insert_hyp].
    eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FS Fin.FZ). reflexivity.
Qed.

Lemma PA_lrec_cons (ps : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec (S (S (S n)))) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (REC : PA_context ps ⊢ program_at (lrec_program n p p') (c :: ins) v)
  (STEP : PA_context ps ⊢ program_at (fromPrimRec p') (x :: c :: v :: ins) out)
  : PA_context ps ⊢ program_at (lrec_program n p p') (c' :: ins) out.
Proof.
  assert (LEN' : length (c' :: ins) = S n).
  { simpl. lia. }
  eapply PA_program_total_case with (p := cov_history_program n (lrec_body_program n p p')) (ins := c' :: ins); [exact LEN' | ]. intros h.
  unfold lrec_program. eapply PA_cov_intro with (h := h); [exact LEN | eapply proves_insert_hyp | ].
  eapply PA_lrec_body_cons with (x := x) (c := c) (v := v); [exact LEN | | | ].
  - eapply proves_insert. exact CONS.
  - eapply PA_cov_history_lookup; [exact LEN | eapply proves_insert_hyp | | ].
    + eapply proves_insert. eapply PA_list_cons_bound_second. exact CONS.
    + eapply proves_insert. exact REC.
  - eapply proves_insert. exact STEP.
Qed.

Lemma PA_list_length_cons (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (v : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (LEN : PA_context ps ⊢ program_at list_length_program [c] v)
  : PA_context ps ⊢ program_at list_length_program [c'] (Succ v).
Proof.
  rewrite list_length_program_equation in LEN |- *.
  eapply PA_lrec_cons with (ins := []) (x := x) (c := c) (v := v); [reflexivity | exact CONS | exact LEN | ].
  eapply PA_program_compose_intro with (mids := [v]); [reflexivity | reflexivity | | eapply PA_program_succ_value].
  eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FS (Fin.FS Fin.FZ)). reflexivity.
Qed.

Lemma PA_list_app_cons (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (APP : PA_context ps ⊢ program_at list_app_program [c; d] v)
  (CONS' : PA_context ps ⊢ program_at list_cons_program [x; v] out)
  : PA_context ps ⊢ program_at list_app_program [c'; d] out.
Proof.
  rewrite list_app_program_equation in APP |- *.
  eapply BiconditionalE2; [eapply PA_program_identity_pair | ].
  eapply PA_lrec_cons with (ins := [d]) (x := x) (c := c) (v := v); [reflexivity | exact CONS | | ].
  - eapply BiconditionalE1; [eapply PA_program_identity_pair | exact APP].
  - eapply PA_program_compose_intro with (mids := [x; v]); [reflexivity | reflexivity | | exact CONS'].
    eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := Fin.FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := Fin.FS (Fin.FS Fin.FZ)). reflexivity.
Qed.

Lemma PA_list_map_nil (ps : list (frm L_arith)) (n : nat) (f : nat -> Vector.t nat n -> nat) (PR : isPR (S n) (fun xs : Vector.t nat (S n) => f (V.head xs) (V.tail xs))) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_lcode_map f PR))) (Zero :: ins) Zero.
Proof.
  unfold isPR_lcode_map. rewrite lrec_program_equation with (n := n) (g := fun _ : Vector.t nat n => 0) (g' := fun x : nat => fun _ : nat => fun acc : nat => fun xs : Vector.t nat n => lcode_cons (f x xs) acc).
  eapply PA_lrec_nil; [exact LEN | ]. eapply PA_program_const_value. exact LEN.
Qed.

Lemma PA_programs_tail3 (ps : list (frm L_arith)) (n : nat) (x : trm L_arith) (c : trm L_arith) (v : trm L_arith) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ programs_at (fromPrimRecs (isPRs_program (isPRs_tail3 n))) (x :: c :: v :: ins) ins.
Proof.
  unfold isPRs_tail3. rewrite isPRs_program_ext. eapply PA_programs_nth_map.
  - simpl. lia.
  - exact LEN.
  - intros i. reflexivity.
Qed.

Section LIST_CODES.

#[local] Opaque program_at isPR2_lcode_cons isPR2_lcode_app.

Lemma PA_list_map_cons (ps : list (frm L_arith)) (n : nat) (f : nat -> Vector.t nat n -> nat) (PR : isPR (S n) (fun xs : Vector.t nat (S n) => f (V.head xs) (V.tail xs))) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) (x :: ins) v)
  (MAP : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_lcode_map f PR))) (c :: ins) v')
  (CONS' : PA_context ps ⊢ program_at list_cons_program [v; v'] out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_lcode_map f PR))) (c' :: ins) out.
Proof.
  unfold isPR_lcode_map in MAP |- *.
  rewrite lrec_program_equation with (n := n) (g := fun _ : Vector.t nat n => 0) (g' := fun x : nat => fun _ : nat => fun acc : nat => fun xs : Vector.t nat n => lcode_cons (f x xs) acc) in MAP |- *.
  eapply PA_lrec_cons with (x := x) (c := c) (v := v'); [exact LEN | exact CONS | exact MAP | ].
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := v) (t' := v'); [now rewrite !length_cons, LEN | | | exact CONS'].
  - rewrite isPR_program_ext. destruct PR as [p SPEC].
    assert (TAIL : PA_context ps ⊢ programs_at (fromPrimRecs (isPRs_program (isPRs_tail3 n))) (x :: c :: v' :: ins) ins).
    { eapply PA_programs_tail3. exact LEN. }
    destruct (isPRs_tail3 n) as [ps' SPECS].
    eapply PA_program_compose_intro with (mids := x :: ins); [now rewrite !length_cons, LEN | now rewrite length_cons, LEN | | exact VALUE].
    eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FZ). simpl. lia.
    + exact TAIL.
  - eapply PA_program_proj_value with (i := FS (FS FZ)). simpl. lia.
Qed.

Lemma PA_list_map_encode (ps : list (frm L_arith)) (n : nat) (f : nat -> Vector.t nat n -> nat) (PR : isPR (S n) (fun xs : Vector.t nat (S n) => f (V.head xs) (V.tail xs))) (ins : list (trm L_arith)) (xs : list nat) (f' : nat -> nat)
  (LEN : length ins = n)
  (VALUE : forall x : nat, In x xs -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) (numeral x :: ins) (numeral (f' x)))
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_lcode_map f PR))) (numeral (encode_list id xs) :: ins) (numeral (encode_list id (map f' xs))).
Proof.
  induction xs as [ | x xs IH].
  - eapply PA_list_map_nil. exact LEN.
  - eapply PA_list_map_cons with (x := numeral x) (c := numeral (encode_list id xs)) (v := numeral (f' x)) (v' := numeral (encode_list id (map f' xs))); [exact LEN | | | | ].
    + eapply PA_program_numeral with (p := list_cons_program) (xs := VCons 1 x (VCons 0 (encode_list id xs) VNil)) (m := encode_list id (x :: xs)). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply VALUE. now left.
    + eapply IH. intros x' IN. eapply VALUE. now right.
    + eapply PA_program_numeral with (p := list_cons_program) (xs := VCons 1 (f' x) (VCons 0 (encode_list id (map f' xs)) VNil)) (m := encode_list id (map f' (x :: xs))). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

(** A finite list of arithmetic terms is related to its code by proofs of
    the actual list constructors. The elements and the code may be variables;
    no interpretation in the standard model is used. *)
Inductive list_code (ps : list (frm L_arith)) : list (trm L_arith) -> trm L_arith -> Prop :=
  | list_code_nil (c : trm L_arith)
    (NIL : PA_context ps ⊢ Eqn_frm c Zero)
    : list_code ps [] c
  | list_code_cons (x : trm L_arith) (xs : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith)
    (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
    (TAIL : list_code ps xs c)
    : list_code ps (x :: xs) c'.

Lemma list_code_extends (ps : list (frm L_arith)) (ps' : list (frm L_arith)) (xs : list (trm L_arith)) (c : trm L_arith)
  (EXTENDS : PA_context ps \subseteq PA_context ps')
  (CODE : list_code ps xs c)
  : list_code ps' xs c.
Proof.
  induction CODE as [c NIL | x xs c c' CONS CODE IH].
  - eapply list_code_nil. eapply extend_proves; [exact EXTENDS | exact NIL].
  - eapply list_code_cons with (c := c); [ | exact IH]. eapply extend_proves; [exact EXTENDS | exact CONS].
Qed.

Lemma list_code_eq (ps : list (frm L_arith)) (xs : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith)
  (CODE : list_code ps xs c)
  (EQ : PA_context ps ⊢ Eqn_frm c c')
  : list_code ps xs c'.
Proof.
  destruct CODE as [c NIL | x xs c c'' CONS CODE].
  - eapply list_code_nil. eapply proves_transitivity with (t2 := c); [ | exact NIL]. eapply proves_symmetry. exact EQ.
  - eapply list_code_cons with (c := c); [ | exact CODE]. eapply program_at_output; [reflexivity | exact EQ | exact CONS].
Qed.

Lemma list_code_numerals (ps : list (frm L_arith)) (xs : list nat)
  : list_code ps (map numeral xs) (numeral (encode_list id xs)).
Proof.
  induction xs as [ | x xs IH].
  - eapply list_code_nil. eapply EquationI.
  - eapply list_code_cons with (c := numeral (encode_list id xs)); [ | exact IH].
    eapply PA_program_numeral with (p := list_cons_program) (xs := VCons 1 x (VCons 0 (encode_list id xs) VNil)) (m := encode_list id (x :: xs)).
    eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Lemma PA_list_code_app_case (xs : list (trm L_arith)) (xs' : list (trm L_arith)) (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith) (C : frm L_arith)
  (CODE : list_code ps xs c)
  (CODE' : list_code ps xs' c')
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  (CASE : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> list_code ps' (xs ++ xs') out -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  revert ps c c' out CODE CODE' APP CASE. induction xs as [ | x xs IH]; intros ps c c' out CODE CODE' APP CASE.
  - inv CODE. eapply CASE with (ps' := ps); [now intros p IN | ].
    eapply list_code_eq with (c := c'); [exact CODE' | ].
    eapply ImplicationE with (A := program_at list_app_program [c; c'] out); [ | exact APP].
    eapply ImplicationE with (A := program_at list_app_program [c; c'] c').
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. reflexivity.
    + eapply program_binary_transport with (t := Zero) (u := c'); [ | eapply EquationI | eapply PA_list_app_nil]. eapply proves_symmetry. assumption.
  - inv CODE. rename c0 into c''.
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_app) (ins := [c''; c']); [reflexivity | ]. intros out'.
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [x; out']); [reflexivity | ]. intros out''.
    eapply IH with (c := c'') (c' := c') (out := out').
    + eapply list_code_extends; [ | eassumption]. intros p IN. do 2 right. exact IN.
    + eapply list_code_extends; [ | exact CODE']. intros p IN. do 2 right. exact IN.
    + eapply proves_insert. eapply proves_insert_hyp.
    + intros ps' EXTENDS CODE''.
      assert (EXTENDS' : PA_context ps \subseteq PA_context ps').
      { intros p IN. eapply EXTENDS. do 2 right. exact IN. }
      eapply CASE with (ps' := ps'); [exact EXTENDS' | ]. simpl.
      eapply list_code_eq with (c := out'').
      * eapply list_code_cons with (c := out'); [ | exact CODE''].
        eapply extend_proves; [exact EXTENDS | eapply proves_insert_hyp].
      * eapply ImplicationE with (A := program_at list_app_program [c; c'] out).
        { eapply ImplicationE with (A := program_at list_app_program [c; c'] out'').
          - eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. reflexivity.
          - eapply PA_list_app_cons with (x := x) (c := c'') (v := out').
            + eapply extend_proves; [exact EXTENDS' | eassumption].
            + eapply extend_proves; [exact EXTENDS | ]. eapply proves_insert. eapply proves_insert_hyp.
            + eapply extend_proves; [exact EXTENDS | eapply proves_insert_hyp].
        }
        { eapply extend_proves; [exact EXTENDS' | exact APP]. }
Qed.

Lemma PA_list_code_total_case (xs : list (trm L_arith)) (ps : list (frm L_arith)) (C : frm L_arith)
  (CASE : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall c : trm L_arith, list_code ps' xs c -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  revert ps CASE. induction xs as [ | x xs IH]; intros ps CASE.
  - eapply CASE with (ps' := ps) (c := Zero); [now intros p IN | ]. eapply list_code_nil. eapply EquationI.
  - eapply IH. intros ps' EXTENDS c CODE.
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [x; c]); [reflexivity | ]. intros c'.
    eapply CASE with (c := c').
    + intros p IN. right. eapply EXTENDS. exact IN.
    + eapply list_code_cons with (c := c); [eapply proves_insert_hyp | ].
      eapply list_code_extends; [ | exact CODE]. intros p IN. now right.
Qed.

Lemma PA_list_app_nil_right_code (ps : list (frm L_arith)) (xs : list (trm L_arith)) (c : trm L_arith)
  (CODE : list_code ps xs c)
  : PA_context ps ⊢ program_at list_app_program [c; Zero] c.
Proof.
  induction CODE as [c NIL | x xs c c' CONS CODE IH].
  - eapply program_binary_transport with (t := Zero) (u := Zero); [ | eapply EquationI | ].
    + eapply proves_symmetry. exact NIL.
    + eapply program_at_output with (out := Zero); [reflexivity | | eapply PA_list_app_nil]. eapply proves_symmetry. exact NIL.
  - eapply PA_list_app_cons with (x := x) (c := c) (v := c); [exact CONS | exact IH | exact CONS].
Qed.

Lemma PA_list_code_length (ps : list (frm L_arith)) (xs : list (trm L_arith)) (c : trm L_arith)
  (CODE : list_code ps xs c)
  : PA_context ps ⊢ program_at list_length_program [c] (numeral (length xs)).
Proof.
  induction CODE as [c NIL | x xs c c' CONS CODE IH].
  - eapply ImplicationE with (A := program_at list_length_program [Zero] Zero); [ | eapply PA_list_length_nil].
    eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
    eapply proves_symmetry. exact NIL.
  - simpl length. eapply PA_list_length_cons with (x := x) (c := c); [exact CONS | exact IH].
Qed.

Lemma PA_list_code_nth (ps : list (frm L_arith)) (xs : list (trm L_arith)) (c : trm L_arith) (i : nat)
  (CODE : list_code ps xs c)
  (LT : i < length xs)
  : PA_context ps ⊢ program_at list_nth_program [c; numeral i] (nth i xs Zero).
Proof.
  revert i LT. induction CODE as [c NIL | x xs c c' CONS CODE IH]; intros i LT.
  - simpl in LT. lia.
  - destruct i as [ | i].
    + eapply PA_list_nth_cons_zero. exact CONS.
    + eapply PA_list_nth_cons_succ with (x := x) (y := c); [exact CONS | ]. eapply IH. simpl in LT. lia.
Qed.

End LIST_CODES.

(** ** Nodes *)

Definition node1_program (tag : nat) : MuRec 1 :=
  fromPrimRec (isPR_program (isPR1_node1 tag)).

Definition node2_program (tag : nat) : MuRec 2 :=
  fromPrimRec (isPR_program (isPR2_node2 tag)).

Definition tag_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_res_hyps).

Definition child_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_child).

Definition arity_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_arity_of).

Definition res_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_res).

Definition res_hyps_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_res_hyps).

Definition res_concl_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_res_concl).

Definition mp_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_mp_code).

Corollary node2_program_equation (tag : nat)
  : node2_program tag = MR_compose (MRs_cons (const_program 2 tag) (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj FZ) (@MRs_nil 2)) (MR_proj FZ)) (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj (FS FZ)) (@MRs_nil 2)) (MR_proj FZ)) (MRs_cons (const_program 2 0) (@MRs_nil 2))) pair_program) (@MRs_nil 2)) MR_succ) (@MRs_nil 2))) pair_program) (@MRs_nil 2)) MR_succ) (@MRs_nil 2))) list_cons_program.
Proof.
  unfold node2_program, isPR2_node2, const_program. destruct (isPR_const 2 tag). reflexivity.
Qed.

Corollary mp_program_equation
  : mp_program = node2_program 1.
Proof.
  reflexivity.
Qed.

Lemma PA_program_id_proj (ps : list (frm L_arith)) (k : nat) (i : Fin.t k) (ins : list (trm L_arith))
  (LEN : length ins = k)
  : PA_context ps ⊢ program_at (MR_compose (MRs_cons (MR_proj i) (@MRs_nil k)) (MR_proj FZ)) ins (nth (Fin.evalFin i) ins Zero).
Proof.
  eapply PA_program_compose_intro with (mids := [nth (Fin.evalFin i) ins Zero]); [exact LEN | reflexivity | | ].
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value. exact LEN.
  - eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

(** The node factories contain successor applied to a pairing expression.
    This rule connects that exact expression to the list-cons graph. *)
Lemma PA_cons_expression (ps : list (frm L_arith)) (k : nat) (p : MuRec k) (p' : MuRec k) (ins : list (trm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (LEN : length ins = k)
  (PROVE : PA_context ps ⊢ program_at p ins x)
  (PROVE' : PA_context ps ⊢ program_at p' ins y)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; y] c)
  : PA_context ps ⊢ program_at (MR_compose (MRs_cons (MR_compose (MRs_cons p (MRs_cons p' (@MRs_nil k))) pair_program) (@MRs_nil k)) MR_succ) ins c.
Proof.
  eapply PA_list_cons_case with (CONS := CONS). intros r.
  eapply program_at_output with (out := Succ r); [exact LEN | | ].
  - eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply PA_program_compose_intro with (mids := [r]); [exact LEN | reflexivity | | eapply PA_program_succ_value].
    eapply ConjunctionI; [ | eapply EquationI].
    eapply PA_program_compose_intro with (mids := [x; y]); [exact LEN | reflexivity | | ].
    + eapply ConjunctionI.
      * do 2 eapply proves_insert. exact PROVE.
      * eapply ConjunctionI; [ | eapply EquationI]. do 2 eapply proves_insert. exact PROVE'.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_node2_intro (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (y : trm L_arith) (d : trm L_arith) (cs : trm L_arith) (c : trm L_arith)
  (TAIL : PA_context ps ⊢ program_at list_cons_program [y; Zero] d)
  (CHILDREN : PA_context ps ⊢ program_at list_cons_program [x; d] cs)
  (NODE : PA_context ps ⊢ program_at list_cons_program [numeral tag; cs] c)
  : PA_context ps ⊢ program_at (node2_program tag) [x; y] c.
Proof.
  rewrite node2_program_equation. eapply PA_program_compose_intro with (mids := [numeral tag; cs]); [reflexivity | reflexivity | | exact NODE].
  eapply ConjunctionI.
  - eapply PA_program_const_value. reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_cons_expression with (x := x) (y := d); [reflexivity | | | exact CHILDREN].
    + eapply PA_program_id_proj with (i := FZ). reflexivity.
    + eapply PA_cons_expression with (x := y) (y := Zero); [reflexivity | | | exact TAIL].
      * eapply PA_program_id_proj with (i := FS FZ). reflexivity.
      * eapply PA_program_const_value with (c := 0). reflexivity.
Qed.

Theorem PA_node2_case (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith) (C : frm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [x; y] c)
  (CASE : forall d : trm L_arith, forall cs : trm L_arith, PA_context (program_at list_cons_program [numeral tag; cs] c :: program_at list_cons_program [x; d] cs :: program_at list_cons_program [y; Zero] d :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [y; Zero]); [reflexivity | ]. intros d.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [x; d]); [reflexivity | ]. intros cs.
  eapply ImplicationE with (A := program_at list_cons_program [numeral tag; cs] c).
  - eapply ImplicationI. exact (CASE d cs).
  - eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [numeral tag; cs]); [reflexivity | ]. intros c'.
    eapply program_at_output with (out := c'); [reflexivity | | eapply proves_insert_hyp].
    eapply ImplicationE with (A := program_at (node2_program tag) [x; y] c).
    + eapply ImplicationE with (A := program_at (node2_program tag) [x; y] c').
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
      * eapply PA_node2_intro with (d := d) (cs := cs); [ | | eapply proves_insert_hyp].
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert_hyp. }
    + do 3 eapply proves_insert. exact NODE.
Qed.

Corollary child_program_equation
  : child_program = MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj FZ) (@MRs_nil 2)) list_tl_program) (MRs_cons (MR_proj (FS FZ)) (@MRs_nil 2))) list_nth_program.
Proof.
  reflexivity.
Qed.

Corollary arity_program_equation
  : arity_program = MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj FZ) (@MRs_nil 1)) list_tl_program) (@MRs_nil 1)) list_length_program.
Proof.
  reflexivity.
Qed.

Corollary PA_tag_intro (ps : list (frm L_arith)) (c : trm L_arith) (tag : trm L_arith)
  (HEAD : PA_context ps ⊢ program_at list_hd_program [c] tag)
  : PA_context ps ⊢ program_at tag_program [c] tag.
Proof.
  exact HEAD.
Qed.

Lemma PA_child_intro (ps : list (frm L_arith)) (c : trm L_arith) (cs : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (TAIL : PA_context ps ⊢ program_at list_tl_program [c] cs)
  (NTH : PA_context ps ⊢ program_at list_nth_program [cs; i] v)
  : PA_context ps ⊢ program_at child_program [c; i] v.
Proof.
  rewrite child_program_equation. eapply PA_program_compose_intro with (mids := [cs; i]); [reflexivity | reflexivity | | exact NTH].
  eapply ConjunctionI.
  - eapply PA_program_compose_intro with (mids := [c]); [reflexivity | reflexivity | | exact TAIL].
    eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS FZ). reflexivity.
Qed.

Lemma PA_arity_intro (ps : list (frm L_arith)) (c : trm L_arith) (cs : trm L_arith) (v : trm L_arith)
  (TAIL : PA_context ps ⊢ program_at list_tl_program [c] cs)
  (LEN : PA_context ps ⊢ program_at list_length_program [cs] v)
  : PA_context ps ⊢ program_at arity_program [c] v.
Proof.
  rewrite arity_program_equation. eapply PA_program_compose_intro with (mids := [cs]); [reflexivity | reflexivity | | exact LEN].
  eapply ConjunctionI; [ | eapply EquationI].
  eapply PA_program_compose_intro with (mids := [c]); [reflexivity | reflexivity | | exact TAIL].
  eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Theorem PA_node2_tag (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [x; y] c)
  : PA_context ps ⊢ program_at tag_program [c] (numeral tag).
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs.
  eapply PA_tag_intro. eapply ConjunctionE1. eapply PA_list_cons_decode. eapply proves_insert_hyp.
Qed.

Theorem PA_node2_child_zero (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [x; y] c)
  : PA_context ps ⊢ program_at child_program [c; Zero] x.
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs. eapply PA_child_intro with (cs := cs).
  - eapply ConjunctionE2. eapply PA_list_cons_decode. eapply proves_insert_hyp.
  - eapply PA_list_nth_cons_zero. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_node2_child_one (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [x; y] c)
  : PA_context ps ⊢ program_at child_program [c; Succ Zero] y.
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs. eapply PA_child_intro with (cs := cs).
  - eapply ConjunctionE2. eapply PA_list_cons_decode. eapply proves_insert_hyp.
  - eapply PA_list_nth_cons_succ.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_list_nth_cons_zero. do 2 eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_node2_arity (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [x; y] c)
  : PA_context ps ⊢ program_at arity_program [c] (numeral 2).
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs. eapply PA_arity_intro with (cs := cs).
  - eapply ConjunctionE2. eapply PA_list_cons_decode. eapply proves_insert_hyp.
  - eapply PA_list_length_cons.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_list_length_cons.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_list_length_nil.
Qed.

Theorem PA_node2_bound_first (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [x; y] c)
  : PA_context ps ⊢ Lt x c.
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs.
  eapply ImplicationE with (A := Lt cs c).
  - eapply ImplicationE with (A := Lt x cs).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_trans].
    + eapply PA_list_cons_bound_first. eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_list_cons_bound_second. eapply proves_insert_hyp.
Qed.

Theorem PA_node2_bound_second (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [x; y] c)
  : PA_context ps ⊢ Lt y c.
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs.
  eapply ImplicationE with (A := Lt cs c).
  - eapply ImplicationE with (A := Lt y cs).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_trans].
    + eapply ImplicationE with (A := Lt d cs).
      * eapply ImplicationE with (A := Lt y d).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_trans]. }
        { eapply PA_list_cons_bound_first. do 2 eapply proves_insert. eapply proves_insert_hyp. }
      * eapply PA_list_cons_bound_second. eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_list_cons_bound_second. eapply proves_insert_hyp.
Qed.

Corollary PA_res_decode (ps : list (frm L_arith)) (hs : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (RES : PA_context ps ⊢ program_at res_program [hs; c] r)
  : PA_context ps ⊢ Con_frm (program_at res_hyps_program [r] hs) (program_at res_concl_program [r] c).
Proof.
  eapply PA_list_cons_decode. exact RES.
Qed.

Corollary PA_res_positive (ps : list (frm L_arith)) (hs : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (RES : PA_context ps ⊢ program_at res_program [hs; c] r)
  : PA_context ps ⊢ Lt Zero r.
Proof.
  eapply PA_list_cons_positive. exact RES.
Qed.

Corollary node1_program_equation (tag : nat)
  : node1_program tag = MR_compose (MRs_cons (const_program 1 tag) (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj FZ) (@MRs_nil 1)) (MR_proj FZ)) (MRs_cons (const_program 1 0) (@MRs_nil 1))) pair_program) (@MRs_nil 1)) MR_succ) (@MRs_nil 1))) list_cons_program.
Proof.
  unfold node1_program, isPR1_node1, const_program. destruct (isPR_const 1 tag). reflexivity.
Qed.

Theorem PA_node1_intro (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (cs : trm L_arith) (c : trm L_arith)
  (CHILDREN : PA_context ps ⊢ program_at list_cons_program [x; Zero] cs)
  (NODE : PA_context ps ⊢ program_at list_cons_program [numeral tag; cs] c)
  : PA_context ps ⊢ program_at (node1_program tag) [x] c.
Proof.
  rewrite node1_program_equation. eapply PA_program_compose_intro with (mids := [numeral tag; cs]); [reflexivity | reflexivity | | exact NODE].
  eapply ConjunctionI.
  - eapply PA_program_const_value. reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_cons_expression with (x := x) (y := Zero); [reflexivity | | | exact CHILDREN].
    + eapply PA_program_id_proj with (i := FZ). reflexivity.
    + eapply PA_program_const_value with (c := 0). reflexivity.
Qed.

Theorem PA_node1_case (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (c : trm L_arith) (C : frm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [x] c)
  (CASE : forall cs : trm L_arith, PA_context (program_at list_cons_program [numeral tag; cs] c :: program_at list_cons_program [x; Zero] cs :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [x; Zero]); [reflexivity | ]. intros cs.
  eapply ImplicationE with (A := program_at list_cons_program [numeral tag; cs] c).
  - eapply ImplicationI. exact (CASE cs).
  - eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [numeral tag; cs]); [reflexivity | ]. intros c'.
    eapply program_at_output with (out := c'); [reflexivity | | eapply proves_insert_hyp].
    eapply ImplicationE with (A := program_at (node1_program tag) [x] c).
    + eapply ImplicationE with (A := program_at (node1_program tag) [x] c').
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
      * eapply PA_node1_intro with (cs := cs); [ | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact NODE.
Qed.

Theorem PA_node1_tag (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [x] c)
  : PA_context ps ⊢ program_at tag_program [c] (numeral tag).
Proof.
  eapply PA_node1_case with (NODE := NODE). intros cs.
  eapply PA_tag_intro. eapply ConjunctionE1. eapply PA_list_cons_decode. eapply proves_insert_hyp.
Qed.

Theorem PA_node1_child_zero (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [x] c)
  : PA_context ps ⊢ program_at child_program [c; Zero] x.
Proof.
  eapply PA_node1_case with (NODE := NODE). intros cs. eapply PA_child_intro with (cs := cs).
  - eapply ConjunctionE2. eapply PA_list_cons_decode. eapply proves_insert_hyp.
  - eapply PA_list_nth_cons_zero. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_node1_arity (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [x] c)
  : PA_context ps ⊢ program_at arity_program [c] (numeral 1).
Proof.
  eapply PA_node1_case with (NODE := NODE). intros cs. eapply PA_arity_intro with (cs := cs).
  - eapply ConjunctionE2. eapply PA_list_cons_decode. eapply proves_insert_hyp.
  - eapply PA_list_length_cons.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_list_length_nil.
Qed.

Theorem PA_node1_bound (ps : list (frm L_arith)) (tag : nat) (x : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [x] c)
  : PA_context ps ⊢ Lt x c.
Proof.
  eapply PA_node1_case with (NODE := NODE). intros cs.
  eapply ImplicationE with (A := Lt cs c).
  - eapply ImplicationE with (A := Lt x cs).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_trans].
    + eapply PA_list_cons_bound_first. eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_list_cons_bound_second. eapply proves_insert_hyp.
Qed.

Corollary PA_node_list_tag (ps : list (frm L_arith)) (tag : nat) (cs : trm L_arith) (c : trm L_arith)
  (NODE : PA_context ps ⊢ program_at list_cons_program [numeral tag; cs] c)
  : PA_context ps ⊢ program_at tag_program [c] (numeral tag).
Proof.
  eapply PA_tag_intro. eapply ConjunctionE1. eapply PA_list_cons_decode. exact NODE.
Qed.

Lemma PA_node_list_arity (ps : list (frm L_arith)) (tag : nat) (xs : list (trm L_arith)) (cs : trm L_arith) (c : trm L_arith)
  (CODE : list_code ps xs cs)
  (NODE : PA_context ps ⊢ program_at list_cons_program [numeral tag; cs] c)
  : PA_context ps ⊢ program_at arity_program [c] (numeral (length xs)).
Proof.
  eapply PA_arity_intro with (cs := cs).
  - eapply ConjunctionE2. eapply PA_list_cons_decode. exact NODE.
  - eapply PA_list_code_length. exact CODE.
Qed.

Lemma PA_node_list_child (ps : list (frm L_arith)) (tag : nat) (xs : list (trm L_arith)) (cs : trm L_arith) (c : trm L_arith) (i : nat)
  (CODE : list_code ps xs cs)
  (NODE : PA_context ps ⊢ program_at list_cons_program [numeral tag; cs] c)
  (LT : i < length xs)
  : PA_context ps ⊢ program_at child_program [c; numeral i] (nth i xs Zero).
Proof.
  eapply PA_child_intro with (cs := cs).
  - eapply ConjunctionE2. eapply PA_list_cons_decode. exact NODE.
  - eapply PA_list_code_nth; [exact CODE | exact LT].
Qed.

(** ** Coding totality *)

(** Advancing along one Cantor diagonal, or starting the next diagonal,
    produces the successor code. These are internal graph equations. *)
Lemma PA_pair_next_within (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [Succ x; y] c)
  : PA_context ps ⊢ program_at pair_program [x; Succ y] (Succ c).
Proof.
  eapply PA_pair_case with (PAIR := PAIR). intros t.
  eapply program_at_output with (out := Plus t (Succ y)); [reflexivity | | ].
  - eapply proves_transitivity with (t2 := Succ (Plus t y)).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q4_inst.
    + eapply Succ_cong. eapply proves_symmetry. eapply proves_insert_hyp.
  - eapply PA_pair_value. eapply ImplicationE with (A := program_at sum_program [Plus (Succ x) y] t).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
      eapply proves_transitivity with (t2 := Succ (Plus x y)).
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_add_succ_l].
      * eapply proves_symmetry. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q4_inst.
    + eapply PA_sum_from_triangular. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_pair_next_diagonal (ps : list (frm L_arith)) (y : trm L_arith) (c : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [Zero; y] c)
  : PA_context ps ⊢ program_at pair_program [Succ y; Zero] (Succ c).
Proof.
  eapply PA_pair_case with (PAIR := PAIR). intros t.
  eapply program_at_output with (out := Plus (Plus (Succ y) t) Zero); [reflexivity | | ].
  - eapply proves_transitivity with (t2 := Plus (Succ y) t).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q3_inst.
    + eapply proves_transitivity with (t2 := Succ (Plus y t)).
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_add_succ_l].
      * eapply Succ_cong. eapply proves_transitivity with (t2 := Plus t y).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_add_comm]. }
        { eapply proves_symmetry. eapply proves_insert_hyp. }
  - eapply PA_pair_value. eapply ImplicationE with (A := program_at sum_program [Succ y] (Plus (Succ y) t)).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
      eapply proves_symmetry. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q3_inst.
    + eapply PA_sum_succ. eapply ImplicationE with (A := program_at sum_program [Plus Zero y] t).
      * eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
        eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_add].
      * eapply PA_sum_from_triangular. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_pair_zero (ps : list (frm L_arith))
  : PA_context ps ⊢ program_at pair_program [Zero; Zero] Zero.
Proof.
  eapply program_at_output with (out := Plus Zero Zero); [reflexivity | | ].
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_add].
  - eapply PA_pair_value. eapply ImplicationE with (A := program_at sum_program [Zero] Zero).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
      eapply proves_symmetry. eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_add].
    + eapply PA_sum_zero.
Qed.

Definition pair_witness_template : frm L_arith :=
  Exs_frm 1 (Exs_frm 2 (program_at pair_program [Var_trm 1; Var_trm 2] (Var_trm 0))).

Definition pair_witness (c : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [c]) pair_witness_template.

Lemma pair_witness_template_free (z : ivar)
  (FREE : is_free_in_frm z pair_witness_template = true)
  : z < 1.
Proof.
  destruct (lt_dec z 1) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z pair_witness_template = false).
  { unfold pair_witness_template. destruct (Nat.eq_dec z 1) as [EQ | NE].
    - subst z. eapply Exs_bound_closed.
    - eapply Exs_not_free. destruct (Nat.eq_dec z 2) as [EQ | NE'].
      + subst z. eapply Exs_bound_closed.
      + eapply Exs_not_free. eapply program_at_fresh; [reflexivity | | ].
        * econs; [ | econs]; try econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
        * rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary pair_witness_subst (s : subst L_arith) (c : trm L_arith)
  : subst_frm s (pair_witness c) = pair_witness (subst_trm s c).
Proof.
  unfold pair_witness. rewrite subst_list_template by eapply pair_witness_template_free. reflexivity.
Qed.

Lemma PA_pair_witness_intro (ps : list (frm L_arith)) (c : trm L_arith) (x : trm L_arith) (y : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; y] c)
  : PA_context ps ⊢ pair_witness c.
Proof.
  unfold pair_witness, pair_witness_template. eapply for_Exs_subst_I with (t := x).
  eapply for_Exs_subst_I with (t := y). rewrite program_at_subst by reflexivity. exact PAIR.
Qed.

Lemma PA_pair_witness_case (ps : list (frm L_arith)) (c : trm L_arith) (C : frm L_arith)
  (WITNESS : PA_context ps ⊢ pair_witness c)
  (CASE : forall x : trm L_arith, forall y : trm L_arith, PA_context (program_at pair_program [x; y] c :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold pair_witness, pair_witness_template in WITNESS.
  eapply PA_Exs_subst_case with (PROVE := WITNESS). intros x.
  eapply PA_Exs_subst_case with (s := cons_subst 1 x (list_subst [c])) (x := 2) (p := program_at pair_program [Var_trm 1; Var_trm 2] (Var_trm 0)); [eapply proves_insert_hyp | ].
  intros y. rewrite program_at_subst by reflexivity.
  eapply ImplicationE with (A := program_at pair_program [x; y] c).
  - do 2 eapply proves_insert. eapply ImplicationI. exact (CASE x y).
  - eapply proves_insert_hyp.
Qed.

Theorem PA_pair_surjective
  : FolTheory.ofTheory PA_rec ⊢ pair_witness (Var_trm 0).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite pair_witness_subst. change (PA_context [] ⊢ pair_witness Zero).
    eapply PA_pair_witness_intro with (x := Zero) (y := Zero). eapply PA_pair_zero.
  - rewrite pair_witness_subst. change (PA_context [pair_witness (Var_trm 0)] ⊢ pair_witness (Succ (Var_trm 0))).
    eapply PA_pair_witness_case with (c := Var_trm 0); [eapply proves_insert_hyp | ]. intros x y.
    eapply PA_zero_succ_case with (t := x).
    + eapply PA_pair_witness_intro with (x := Succ y) (y := Zero). eapply PA_pair_next_diagonal.
      eapply program_binary_transport with (t := x) (u := y); [eapply proves_insert_hyp | eapply EquationI | ].
      eapply proves_insert. eapply proves_insert_hyp.
    + intros x'. eapply PA_pair_witness_intro with (x := x') (y := Succ y). eapply PA_pair_next_within.
      eapply program_binary_transport with (t := x) (u := y); [eapply proves_insert_hyp | eapply EquationI | ].
      eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_pair_surjective_case (ps : list (frm L_arith)) (c : trm L_arith) (C : frm L_arith)
  (CASE : forall x : trm L_arith, forall y : trm L_arith, PA_context (program_at pair_program [x; y] c :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_pair_witness_case with (c := c); [ | exact CASE].
  eapply extend_proves; [eapply PA_context_extends | ].
  pose proof (PA_substitutivity (one_subst 0 c) (pair_witness (Var_trm 0)) PA_pair_surjective) as INST.
  rewrite pair_witness_subst in INST. exact INST.
Qed.

Theorem PA_list_code_case (ps : list (frm L_arith)) (c : trm L_arith) (C : frm L_arith)
  (ZERO : PA_context (Eqn_frm c Zero :: ps) ⊢ C)
  (CONS : forall x : trm L_arith, forall y : trm L_arith, PA_context (program_at list_cons_program [x; y] c :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_zero_succ_case with (t := c); [exact ZERO | ]. intros c'.
  eapply PA_pair_surjective_case with (c := c'). intros x y.
  eapply ImplicationE with (A := program_at list_cons_program [x; y] c).
  - do 2 eapply proves_insert. eapply ImplicationI. exact (CONS x y).
  - eapply program_at_output with (out := Succ c'); [reflexivity | | ].
    + eapply proves_symmetry. eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_list_cons_value. eapply proves_insert_hyp.
Qed.

(** The least-counterexample principle gives structural induction on every
    internal list code, including lists of nonstandard length. Parameters
    are substituted only after the induction formula has been formed. *)
Theorem PA_list_code_induction (ps : list (frm L_arith)) (p : frm L_arith) (ins : list (trm L_arith)) (c : trm L_arith)
  (FREE : forall z : ivar, is_free_in_frm z p = true -> z < S (length ins))
  (ZERO : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall c' : trm L_arith, PA_context ps' ⊢ Eqn_frm c' Zero -> PA_context ps' ⊢ subst_frm (list_subst (c' :: ins)) p)
  (CONS : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall x : trm L_arith, forall c' : trm L_arith, forall c'' : trm L_arith, PA_context ps' ⊢ program_at list_cons_program [x; c'] c'' -> PA_context ps' ⊢ subst_frm (list_subst (c' :: ins)) p -> PA_context ps' ⊢ subst_frm (list_subst (c'' :: ins)) p)
  : PA_context ps ⊢ subst_frm (list_subst (c :: ins)) p.
Proof.
  set (z := S (length ins)).
  set (s := list_subst (Zero :: ins)).
  assert (FRESH : is_free_in_frm z p = false).
  { destruct (is_free_in_frm z p) eqn: TEST; [ | reflexivity]. obtain LT with TEST by FREE. unfold z in LT. lia. }
  assert (INST : forall t : trm L_arith, subst_frm (cons_subst 0 t s) p = subst_frm (list_subst (t :: ins)) p).
  { intros t. eapply equiv_subst_in_frm_implies_subst_frm_same. intros [ | y] IN.
    - rewrite cons_subst_same. reflexivity.
    - rewrite cons_subst_other by lia. reflexivity.
  }
  assert (SMALL : forall t : trm L_arith, forall t' : trm L_arith, subst_frm (cons_subst z t' (cons_subst 0 t s)) (subst_frm (one_subst 0 (Var_trm z)) p) = subst_frm (list_subst (t' :: ins)) p).
  { intros t t'. rewrite compose_one_subst_frm, subst_trm_Var, cons_subst_same.
    eapply equiv_subst_in_frm_implies_subst_frm_same. intros [ | y] IN.
    - rewrite cons_subst_same. reflexivity.
    - obtain LT with IN by FREE. rewrite cons_subst_other by lia. rewrite cons_subst_other by now unfold z; lia.
      rewrite cons_subst_other by lia. reflexivity.
  }
  set (m := Exs_frm 0 (Con_frm (Neg_frm p) (bounded_All z (Var_trm 0) (Neg_frm (subst_frm (one_subst 0 (Var_trm z)) (Neg_frm p)))))).
  assert (MIN : PA_context ps ⊢ Imp_frm (subst_frm s (Exs_frm 0 (Neg_frm p))) (subst_frm s m)).
  { rewrite <- subst_frm_Imp. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_substitutivity.
    unfold m. eapply PA_least_number.
    - unfold z. lia.
    - exact FRESH.
  }
  eapply NegationE.
  change (PA_context (Neg_frm (subst_frm (list_subst (c :: ins)) p) :: ps) ⊢ Bot_frm).
  eapply PA_Exs_subst_case with (s := s) (x := 0) (p := Con_frm (Neg_frm p) (bounded_All z (Var_trm 0) (Neg_frm (subst_frm (one_subst 0 (Var_trm z)) (Neg_frm p))))).
  - eapply ImplicationE.
    + eapply proves_insert. exact MIN.
    + eapply for_Exs_subst_I with (t := c). rewrite subst_frm_Neg, INST. eapply proves_insert_hyp.
  - intros c'. change (PA_context (Con_frm (Neg_frm (subst_frm (cons_subst 0 c' s) p)) (subst_frm (cons_subst 0 c' s) (bounded_All z (Var_trm 0) (Neg_frm (subst_frm (one_subst 0 (Var_trm z)) (Neg_frm p))))) :: Neg_frm (subst_frm (list_subst (c :: ins)) p) :: ps) ⊢ Bot_frm). rewrite INST.
    set (ps' := Con_frm (Neg_frm (subst_frm (list_subst (c' :: ins)) p)) (subst_frm (cons_subst 0 c' s) (bounded_All z (Var_trm 0) (Neg_frm (subst_frm (one_subst 0 (Var_trm z)) (Neg_frm p))))) :: Neg_frm (subst_frm (list_subst (c :: ins)) p) :: ps).
    change (PA_context ps' ⊢ Bot_frm).
    assert (EXTENDS : E.isSubsetOf (PA_context ps) (PA_context ps')).
    { intros q IN. unfold ps'. simpl. do 2 (rewrite E.in_insert_iff; right). exact IN. }
    assert (NOT : PA_context ps' ⊢ Neg_frm (subst_frm (list_subst (c' :: ins)) p)).
    { eapply ConjunctionE1. eapply proves_insert_hyp. }
    eapply ContradictionI with (A := subst_frm (list_subst (c' :: ins)) p); [ | exact NOT].
    eapply PA_list_code_case with (c := c').
    + eapply ZERO; [ | eapply proves_insert_hyp]. intros q IN. simpl. rewrite E.in_insert_iff. right. eapply EXTENDS. exact IN.
    + intros x c''. eapply CONS with (x := x) (c' := c''); [ | eapply proves_insert_hyp | ].
      * intros q IN. simpl. rewrite E.in_insert_iff. right. eapply EXTENDS. exact IN.
      * assert (BOUND : PA_context (program_at list_cons_program [x; c''] c' :: ps') ⊢ Lt c'' c').
        { eapply PA_list_cons_bound_second. eapply proves_insert_hyp. }
        assert (ALL : PA_context (program_at list_cons_program [x; c''] c' :: ps') ⊢ subst_frm (cons_subst z c'' (cons_subst 0 c' s)) (Neg_frm (subst_frm (one_subst 0 (Var_trm z)) (Neg_frm p)))).
        { eapply for_bounded_All_subst_E.
          - eapply ConjunctionE2. eapply proves_insert. eapply proves_insert_hyp.
          - rewrite subst_trm_Var, cons_subst_other by now unfold z; lia. rewrite cons_subst_same. exact BOUND.
        }
        rewrite !subst_frm_Neg, SMALL in ALL.
        eapply NegationE. eapply ContradictionI with (A := Neg_frm (subst_frm (list_subst (c'' :: ins)) p)); [eapply proves_insert_hyp | ].
        eapply proves_insert. exact ALL.
Qed.
