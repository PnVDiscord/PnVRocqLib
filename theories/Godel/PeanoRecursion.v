Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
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

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** ** Sequences *)

(** A multiple of the gap between two indices provides an explicit modular
    inverse of the larger beta modulus modulo the smaller one. *)
Corollary PA_beta_inverse_polynomial (t : trm L_arith) (d : trm L_arith) (k : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Plus (Succ Zero) (Mult (Plus t d) (Mult d k))) (Plus (Succ Zero) (Mult (Mult t (Plus t d)) k))) (Plus (Mult (Plus (Succ Zero) (Mult t (Mult d k))) (Mult (Mult (Plus t d) (Plus t d)) k)) (Succ Zero)).
Proof.
  pa_ring.
Qed.

(** Combining two equations uses only positive polynomial expressions.
    The second modulus is [Succ n], so no subtraction function is needed. *)
Definition crt_value (m : trm L_arith) (n : trm L_arith) (u : trm L_arith) (r : trm L_arith) (r' : trm L_arith) : trm L_arith :=
  Plus r (Mult m (Plus (Mult u r') (Mult (Mult n u) r))).

Definition crt_quotient (n : trm L_arith) (v : trm L_arith) (r : trm L_arith) (r' : trm L_arith) : trm L_arith :=
  Plus (Plus (Mult v r') r) (Mult (Mult n v) r).

Lemma PA_crt_value_second (Gamma : ensemble (frm L_arith)) (m : trm L_arith) (n : trm L_arith) (u : trm L_arith) (v : trm L_arith) (r : trm L_arith) (r' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (INVERSE : Gamma ⊢ Eqn_frm (Mult m u) (Plus (Mult (Succ n) v) (Succ Zero)))
  : Gamma ⊢ Eqn_frm (crt_value m n u r r') (Plus (Mult (crt_quotient n v r r') (Succ n)) r').
Proof.
  unfold crt_value, crt_quotient.
  eapply proves_transitivity with (t2 := Plus (Plus r (Mult (Mult m u) r')) (Mult n (Mult (Mult m u) r))).
  - eapply extend_proves; [exact EXTENDS | pa_ring].
  - eapply proves_transitivity with (t2 := Plus (Plus r (Mult (Plus (Mult (Succ n) v) (Succ Zero)) r')) (Mult n (Mult (Plus (Mult (Succ n) v) (Succ Zero)) r))).
    + eapply Plus_cong.
      * eapply Plus_cong; [eapply EquationI | ]. eapply Mult_cong; [exact INVERSE | eapply EquationI].
      * eapply Mult_cong; [eapply EquationI | ]. eapply Mult_cong; [exact INVERSE | eapply EquationI].
    + eapply proves_transitivity with (t2 := Plus (Mult (Succ n) (Plus (Mult v r') (Mult (Mult n v) r))) (Plus (Mult (Plus n (Succ Zero)) r) r')).
      * eapply extend_proves; [exact EXTENDS | pa_ring].
      * eapply proves_transitivity with (t2 := Plus (Mult (Succ n) (Plus (Mult v r') (Mult (Mult n v) r))) (Plus (Mult (Succ n) r) r')).
        { eapply Plus_cong; [eapply EquationI | ]. eapply Plus_cong; [ | eapply EquationI].
          eapply Mult_cong; [ | eapply EquationI]. eapply proves_symmetry. eapply extend_proves; [exact EXTENDS | eapply PA_succ_add_one].
        }
        { eapply extend_proves; [exact EXTENDS | pa_ring]. }
Qed.

Lemma PA_inverse_product (Gamma : ensemble (frm L_arith)) (m : trm L_arith) (p : trm L_arith) (p' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (v : trm L_arith) (v' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (INVERSE : Gamma ⊢ Eqn_frm (Mult p u) (Plus (Mult m v) (Succ Zero)))
  (INVERSE' : Gamma ⊢ Eqn_frm (Mult p' u') (Plus (Mult m v') (Succ Zero)))
  : Gamma ⊢ Eqn_frm (Mult (Mult p p') (Mult u u')) (Plus (Mult m (Plus (Plus (Mult m (Mult v v')) v) v')) (Succ Zero)).
Proof.
  eapply proves_transitivity with (t2 := Mult (Mult p u) (Mult p' u')).
  - eapply extend_proves; [exact EXTENDS | pa_ring].
  - eapply proves_transitivity with (t2 := Mult (Plus (Mult m v) (Succ Zero)) (Plus (Mult m v') (Succ Zero))).
    + eapply Mult_cong; [exact INVERSE | exact INVERSE'].
    + eapply extend_proves; [exact EXTENDS | pa_ring].
Qed.

Lemma PA_congruence_add_multiple (Gamma : ensemble (frm L_arith)) (a : trm L_arith) (p : trm L_arith) (t : trm L_arith) (m : trm L_arith) (q : trm L_arith) (k : trm L_arith) (r : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (EQ : Gamma ⊢ Eqn_frm a (Plus (Mult q m) r))
  (MULTIPLE : Gamma ⊢ Eqn_frm p (Mult k m))
  : Gamma ⊢ Eqn_frm (Plus a (Mult p t)) (Plus (Mult (Plus q (Mult k t)) m) r).
Proof.
  eapply proves_transitivity with (t2 := Plus (Plus (Mult q m) r) (Mult (Mult k m) t)).
  - eapply Plus_cong; [exact EQ | ]. eapply Mult_cong; [exact MULTIPLE | eapply EquationI].
  - eapply extend_proves; [exact EXTENDS | pa_ring].
Qed.

Lemma PA_beta_modulus_gt (i : trm L_arith) (b : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Lt b (Succ (Mult (Succ i) b)).
Proof.
  eapply ImplicationE with (A := Le b (Plus b (Mult i b))).
  - eapply Le_cong; [eapply EquationI | ].
    eapply proves_transitivity with (t2 := Plus (Mult i b) b).
    + eapply PA_add_comm.
    + eapply proves_symmetry. eapply PA_mul_succ_l.
  - eapply PA_le_add.
Qed.

Lemma PA_succ_one_add (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Succ t) (Plus (Succ Zero) t).
Proof.
  eapply proves_transitivity with (t2 := Plus t (Succ Zero)).
  - eapply PA_succ_add_one.
  - eapply PA_add_comm.
Qed.

Ltac sequence_equation_congruence :=
  first [eassumption | eapply EquationI | eapply Plus_cong; sequence_equation_congruence | eapply Mult_cong; sequence_equation_congruence | eapply Succ_cong; sequence_equation_congruence].

Lemma PA_affine_inverse_polynomial (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (d : trm L_arith) (b : trm L_arith) (k : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (GAP : Gamma ⊢ Eqn_frm t' (Plus t d))
  (MULTIPLE : Gamma ⊢ Eqn_frm b (Mult d k))
  : Gamma ⊢ Eqn_frm (Mult (Plus (Succ Zero) (Mult t' b)) (Plus (Succ Zero) (Mult (Mult t t') k))) (Plus (Mult (Plus (Succ Zero) (Mult t b)) (Mult (Mult t' t') k)) (Succ Zero)).
Proof.
  eapply proves_transitivity with (t2 := Mult (Plus (Succ Zero) (Mult (Plus t d) (Mult d k))) (Plus (Succ Zero) (Mult (Mult t (Plus t d)) k))).
  - sequence_equation_congruence.
  - eapply proves_transitivity with (t2 := Plus (Mult (Plus (Succ Zero) (Mult t (Mult d k))) (Mult (Mult (Plus t d) (Plus t d)) k)) (Succ Zero)).
    + eapply extend_proves; [exact EXTENDS | eapply PA_beta_inverse_polynomial].
    + eapply proves_symmetry. sequence_equation_congruence.
Qed.

Lemma PA_affine_inverse (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (d : trm L_arith) (b : trm L_arith) (k : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (GAP : Gamma ⊢ Eqn_frm t' (Plus t d))
  (MULTIPLE : Gamma ⊢ Eqn_frm b (Mult d k))
  : Gamma ⊢ Eqn_frm (Mult (Succ (Mult t' b)) (Succ (Mult (Mult t t') k))) (Plus (Mult (Succ (Mult t b)) (Mult (Mult t' t') k)) (Succ Zero)).
Proof.
  eapply proves_transitivity with (t2 := Mult (Plus (Succ Zero) (Mult t' b)) (Plus (Succ Zero) (Mult (Mult t t') k))).
  - eapply Mult_cong; eapply extend_proves; [exact EXTENDS | eapply PA_succ_one_add | exact EXTENDS | eapply PA_succ_one_add].
  - eapply proves_transitivity with (t2 := Plus (Mult (Plus (Succ Zero) (Mult t b)) (Mult (Mult t' t') k)) (Succ Zero)).
    + eapply PA_affine_inverse_polynomial; [exact EXTENDS | exact GAP | exact MULTIPLE].
    + eapply Plus_cong; [ | eapply EquationI]. eapply Mult_cong; [ | eapply EquationI].
      eapply proves_symmetry. eapply extend_proves; [exact EXTENDS | eapply PA_succ_one_add].
Qed.

(** Substitution into a fixed template makes every parameter capture-free.
    Inverse witnesses are local binders of the template. *)
Definition inverse_template : frm L_arith :=
  Exs_frm 2 (Exs_frm 3 (Eqn_frm (Mult (Var_trm 0) (Var_trm 2)) (Plus (Mult (Var_trm 1) (Var_trm 3)) (Succ Zero)))).

Definition inverse_frm (p : trm L_arith) (m : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [p; m]) inverse_template.

Corollary inverse_template_free (z : ivar)
  (FREE : is_free_in_frm z inverse_template = true)
  : z < 2.
Proof.
  destruct z as [ | [ | [ | [ | z]]]]; simpl in FREE; try discriminate FREE; lia.
Qed.

Corollary inverse_frm_subst (s : subst L_arith) (p : trm L_arith) (m : trm L_arith)
  : subst_frm s (inverse_frm p m) = inverse_frm (subst_trm s p) (subst_trm s m).
Proof.
  unfold inverse_frm. rewrite subst_list_template by eapply inverse_template_free. reflexivity.
Qed.

Lemma inverse_frm_fresh (z : ivar) (p : trm L_arith) (m : trm L_arith)
  (FP : is_free_in_trm z p = false)
  (FM : is_free_in_trm z m = false)
  : is_free_in_frm z (inverse_frm p m) = false.
Proof.
  unfold inverse_frm. eapply list_template_fresh.
  - eapply inverse_template_free.
  - repeat econs; assumption.
Qed.

Lemma PA_inverse_intro (Gamma : ensemble (frm L_arith)) (p : trm L_arith) (m : trm L_arith) (u : trm L_arith) (v : trm L_arith)
  (INVERSE : Gamma ⊢ Eqn_frm (Mult p u) (Plus (Mult m v) (Succ Zero)))
  : Gamma ⊢ inverse_frm p m.
Proof.
  unfold inverse_frm, inverse_template. eapply for_Exs_subst_I with (t := u).
  eapply for_Exs_subst_I with (t := v). exact INVERSE.
Qed.

Lemma PA_inverse_case (ps : list (frm L_arith)) (p : trm L_arith) (m : trm L_arith) (C : frm L_arith)
  (INVERSE : PA_context ps ⊢ inverse_frm p m)
  (CASE : forall u : trm L_arith, forall v : trm L_arith, PA_context (Eqn_frm (Mult p u) (Plus (Mult m v) (Succ Zero)) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold inverse_frm, inverse_template in INVERSE.
  eapply PA_Exs_subst_case with (PROVE := INVERSE). intros u.
  eapply PA_Exs_subst_case with (s := cons_subst 2 u (list_subst [p; m])) (x := 3) (p := Eqn_frm (Mult (Var_trm 0) (Var_trm 2)) (Plus (Mult (Var_trm 1) (Var_trm 3)) (Succ Zero))).
  - eapply proves_insert_hyp.
  - intros v. eapply extend_proves; [ | eapply CASE].
    intros q IN. simpl in IN |- *. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
    + rewrite E.in_insert_iff. left. exact EQ.
    + do 2 (rewrite E.in_insert_iff; right). exact IN.
Qed.

Definition inverse_prefix_template : frm L_arith :=
  bounded_All 3 (Var_trm 0) (inverse_frm (Var_trm 1) (Succ (Mult (Succ (Var_trm 3)) (Var_trm 2)))).

Definition inverse_prefix (n : trm L_arith) (p : trm L_arith) (b : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [n; p; b]) inverse_prefix_template.

Lemma inverse_prefix_template_free (z : ivar)
  (FREE : is_free_in_frm z inverse_prefix_template = true)
  : z < 3.
Proof.
  destruct (lt_dec z 3) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z inverse_prefix_template = false).
  { unfold inverse_prefix_template. eapply bounded_All_fresh. intros NE. split.
    - rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
    - eapply inverse_frm_fresh.
      + rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
      + unfold Succ, Mult. simpl. cbn [is_free_in_trm is_free_in_trms].
        rewrite !orb_false_iff, !Nat.eqb_neq. intuition lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary inverse_prefix_subst (s : subst L_arith) (n : trm L_arith) (p : trm L_arith) (b : trm L_arith)
  : subst_frm s (inverse_prefix n p b) = inverse_prefix (subst_trm s n) (subst_trm s p) (subst_trm s b).
Proof.
  unfold inverse_prefix. rewrite subst_list_template by eapply inverse_prefix_template_free. reflexivity.
Qed.

Lemma PA_inverse_prefix_intro (ps : list (frm L_arith)) (n : trm L_arith) (p : trm L_arith) (b : trm L_arith)
  (INVERSE : forall i : trm L_arith, PA_context (Lt i n :: ps) ⊢ inverse_frm p (Succ (Mult (Succ i) b)))
  : PA_context ps ⊢ inverse_prefix n p b.
Proof.
  unfold inverse_prefix, inverse_prefix_template, bounded_All.
  eapply PA_All_subst_intro. intros i. rewrite subst_frm_Imp, inverse_frm_subst.
  eapply ImplicationI. exact (INVERSE i).
Qed.

Lemma PA_inverse_prefix_elim (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (p : trm L_arith) (b : trm L_arith) (i : trm L_arith)
  (INVERSE : Gamma ⊢ inverse_prefix n p b)
  (BOUND : Gamma ⊢ Lt i n)
  : Gamma ⊢ inverse_frm p (Succ (Mult (Succ i) b)).
Proof.
  pose proof (for_bounded_All_subst_E Gamma (list_subst [n; p; b]) 3 (Var_trm 0) (inverse_frm (Var_trm 1) (Succ (Mult (Succ (Var_trm 3)) (Var_trm 2)))) i INVERSE BOUND) as INST.
  rewrite inverse_frm_subst in INST. exact INST.
Qed.

Lemma PA_inverse_prefix_product (ps : list (frm L_arith)) (n : trm L_arith) (p : trm L_arith) (p' : trm L_arith) (b : trm L_arith)
  (INVERSE : PA_context ps ⊢ inverse_prefix n p b)
  (INVERSE' : PA_context ps ⊢ inverse_prefix n p' b)
  : PA_context ps ⊢ inverse_prefix n (Mult p p') b.
Proof.
  eapply PA_inverse_prefix_intro. intros i.
  eapply PA_inverse_case with (p := p) (m := Succ (Mult (Succ i) b)).
  - eapply PA_inverse_prefix_elim.
    + eapply proves_insert. exact INVERSE.
    + eapply proves_insert_hyp.
  - intros u v. eapply PA_inverse_case with (p := p') (m := Succ (Mult (Succ i) b)).
    + eapply PA_inverse_prefix_elim.
      * do 2 eapply proves_insert. exact INVERSE'.
      * eapply proves_insert. eapply proves_insert_hyp.
    + intros u' v'. eapply PA_inverse_intro with (u := Mult u u') (v := Plus (Plus (Mult (Succ (Mult (Succ i) b)) (Mult v v')) v) v').
      eapply PA_inverse_product.
      * eapply PA_context_extends.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert_hyp.
Qed.

Lemma PA_inverse_prefix_shrink (ps : list (frm L_arith)) (n : trm L_arith) (n' : trm L_arith) (p : trm L_arith) (b : trm L_arith)
  (INVERSE : PA_context ps ⊢ inverse_prefix n' p b)
  (BOUND : PA_context ps ⊢ Le n n')
  : PA_context ps ⊢ inverse_prefix n p b.
Proof.
  eapply PA_inverse_prefix_intro. intros i. eapply PA_inverse_prefix_elim.
  - eapply proves_insert. exact INVERSE.
  - eapply ImplicationE with (A := Le n n').
    + eapply ImplicationE with (A := Lt i n).
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_le_trans].
      * eapply proves_insert_hyp.
    + eapply proves_insert. exact BOUND.
Qed.

Definition pair_inverse_template : frm L_arith :=
  bounded_All 2 (Var_trm 0) (inverse_prefix (Var_trm 2) (Succ (Mult (Succ (Var_trm 2)) (Var_trm 1))) (Var_trm 1)).

Definition pair_inverse (n : trm L_arith) (b : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [n; b]) pair_inverse_template.

Lemma PA_pair_inverse_intro (ps : list (frm L_arith)) (n : trm L_arith) (b : trm L_arith)
  (INVERSE : forall i : trm L_arith, PA_context (Lt i n :: ps) ⊢ inverse_prefix i (Succ (Mult (Succ i) b)) b)
  : PA_context ps ⊢ pair_inverse n b.
Proof.
  unfold pair_inverse, pair_inverse_template, bounded_All.
  eapply PA_All_subst_intro. intros i. rewrite subst_frm_Imp, inverse_prefix_subst.
  eapply ImplicationI. exact (INVERSE i).
Qed.

Lemma PA_pair_inverse_elim (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (b : trm L_arith) (i : trm L_arith)
  (INVERSE : Gamma ⊢ pair_inverse n b)
  (BOUND : Gamma ⊢ Lt i n)
  : Gamma ⊢ inverse_prefix i (Succ (Mult (Succ i) b)) b.
Proof.
  pose proof (for_bounded_All_subst_E Gamma (list_subst [n; b]) 2 (Var_trm 0) (inverse_prefix (Var_trm 2) (Succ (Mult (Succ (Var_trm 2)) (Var_trm 1))) (Var_trm 1)) i INVERSE BOUND) as INST.
  rewrite inverse_prefix_subst in INST. exact INST.
Qed.

Lemma PA_pair_inverse_shrink (ps : list (frm L_arith)) (n : trm L_arith) (n' : trm L_arith) (b : trm L_arith)
  (INVERSE : PA_context ps ⊢ pair_inverse n' b)
  (BOUND : PA_context ps ⊢ Le n n')
  : PA_context ps ⊢ pair_inverse n b.
Proof.
  eapply PA_pair_inverse_intro. intros i. eapply PA_pair_inverse_elim.
  - eapply proves_insert. exact INVERSE.
  - eapply ImplicationE with (A := Le n n').
    + eapply ImplicationE with (A := Lt i n).
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_le_trans].
      * eapply proves_insert_hyp.
    + eapply proves_insert. exact BOUND.
Qed.

Lemma PA_lt_gap_case (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (C : frm L_arith)
  (BOUND : PA_context ps ⊢ Lt t t')
  (CASE : forall d : trm L_arith, PA_context (Eqn_frm t' (Plus t (Succ d)) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := cons_subst 0 t (one_subst 1 t')) (x := 2) (p := Eqn_frm (Var_trm 1) (Plus (Var_trm 0) (Succ (Var_trm 2)))).
  - eapply ImplicationE with (A := Lt t t').
    + eapply extend_proves; [eapply PA_context_extends | exact (PA_lt_gap_at t t')].
    + exact BOUND.
  - intros d. exact (CASE d).
Qed.

Lemma PA_common_multiple_case (ps : list (frm L_arith)) (n : trm L_arith) (b : trm L_arith) (i : trm L_arith) (C : frm L_arith)
  (MULTIPLE : PA_context ps ⊢ subst_frm (list_subst [n; b]) (common_multiple_matrix (Var_trm 0) (Var_trm 1)))
  (BOUND : PA_context ps ⊢ Lt i n)
  (CASE : forall k : trm L_arith, PA_context (Eqn_frm b (Mult (Succ i) k) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := cons_subst 3 i (list_subst [n; b])) (x := 4) (p := Eqn_frm (Var_trm 1) (Mult (Succ (Var_trm 3)) (Var_trm 4))).
  - eapply for_bounded_All_subst_E; [exact MULTIPLE | exact BOUND].
  - intros k. exact (CASE k).
Qed.

Lemma PA_gap_index_bound (t : trm L_arith) (d : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Lt d (Plus t (Succ d)).
Proof.
  eapply ImplicationE with (A := Lt d (Plus d (Succ t))).
  - eapply Lt_cong; [eapply EquationI | ].
    eapply proves_transitivity with (t2 := Succ (Plus d t)).
    + eapply PA_from_Q. eapply Q4_inst.
    + eapply proves_transitivity with (t2 := Succ (Plus t d)).
      * eapply Succ_cong. eapply PA_add_comm.
      * eapply proves_symmetry. eapply PA_from_Q. eapply Q4_inst.
  - eapply PA_lt_add_succ.
Qed.

Theorem PA_common_multiple_pair_inverse (ps : list (frm L_arith)) (n : trm L_arith) (b : trm L_arith)
  (MULTIPLE : PA_context ps ⊢ subst_frm (list_subst [n; b]) (common_multiple_matrix (Var_trm 0) (Var_trm 1)))
  : PA_context ps ⊢ pair_inverse (Succ n) b.
Proof.
  eapply PA_pair_inverse_intro. intros i'. eapply PA_inverse_prefix_intro. intros i.
  eapply PA_lt_gap_case with (t := i) (t' := i').
  - eapply proves_insert_hyp.
  - intros d. eapply PA_common_multiple_case with (n := n) (b := b) (i := d).
    + do 3 eapply proves_insert. exact MULTIPLE.
    + eapply ImplicationE with (A := Le i' n).
      * eapply ImplicationE with (A := Lt d i').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_le_trans]. }
        { eapply ImplicationE with (A := Lt d (Plus i (Succ d))).
          - eapply Lt_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert_hyp.
          - eapply extend_proves; [eapply PA_context_extends | eapply PA_gap_index_bound].
        }
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + intros k. eapply PA_inverse_intro with (u := Succ (Mult (Mult (Succ i) (Succ i')) k)) (v := Mult (Mult (Succ i') (Succ i')) k).
      eapply PA_affine_inverse with (d := Succ d).
      * eapply PA_context_extends.
      * eapply proves_transitivity with (t2 := Succ (Plus i (Succ d))).
        { eapply Succ_cong. eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_symmetry. eapply extend_proves; [eapply PA_context_extends | eapply PA_add_succ_l]. }
      * eapply proves_insert_hyp.
Qed.

Lemma inverse_prefix_fresh (z : ivar) (n : trm L_arith) (p : trm L_arith) (b : trm L_arith)
  (FN : is_free_in_trm z n = false)
  (FP : is_free_in_trm z p = false)
  (FB : is_free_in_trm z b = false)
  : is_free_in_frm z (inverse_prefix n p b) = false.
Proof.
  unfold inverse_prefix. eapply list_template_fresh.
  - eapply inverse_prefix_template_free.
  - repeat econs; assumption.
Qed.

Lemma pair_inverse_template_free (z : ivar)
  (FREE : is_free_in_frm z pair_inverse_template = true)
  : z < 2.
Proof.
  destruct (lt_dec z 2) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z pair_inverse_template = false).
  { unfold pair_inverse_template. eapply bounded_All_fresh. intros NE. split.
    - rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
    - eapply inverse_prefix_fresh.
      + rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
      + unfold Succ, Mult. simpl. cbn [is_free_in_trm is_free_in_trms].
        rewrite !orb_false_iff, !Nat.eqb_neq. intuition lia.
      + rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary pair_inverse_subst (s : subst L_arith) (n : trm L_arith) (b : trm L_arith)
  : subst_frm s (pair_inverse n b) = pair_inverse (subst_trm s n) (subst_trm s b).
Proof.
  unfold pair_inverse. rewrite subst_list_template by eapply pair_inverse_template_free. reflexivity.
Qed.

Definition beta_prefix_template : frm L_arith :=
  bounded_All 5 (Var_trm 0) (All_frm 6 (Imp_frm (beta_at (Var_trm 1) (Var_trm 2) (Var_trm 5) (Var_trm 6)) (beta_at (Var_trm 4) (Var_trm 3) (Var_trm 5) (Var_trm 6)))).

Definition beta_prefix (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (a' : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [n; a; b; b'; a']) beta_prefix_template.

Lemma beta_prefix_template_free (z : ivar)
  (FREE : is_free_in_frm z beta_prefix_template = true)
  : z < 5.
Proof.
  destruct (lt_dec z 5) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z beta_prefix_template = false).
  { unfold beta_prefix_template. eapply bounded_All_fresh. intros NE. split.
    - rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
    - destruct (Nat.eq_dec z 6) as [EQ | NE'].
      + subst z. rewrite is_free_in_frm_unfold, Nat.eqb_refl, andb_false_r. reflexivity.
      + assert (OLD : is_free_in_frm z (beta_at (Var_trm 1) (Var_trm 2) (Var_trm 5) (Var_trm 6)) = false).
        { eapply beta_at_fresh; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia. }
        assert (NEW : is_free_in_frm z (beta_at (Var_trm 4) (Var_trm 3) (Var_trm 5) (Var_trm 6)) = false).
        { eapply beta_at_fresh; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia. }
        rewrite is_free_in_frm_unfold, is_free_in_frm_unfold, OLD, NEW. reflexivity.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary beta_prefix_subst (s : subst L_arith) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (a' : trm L_arith)
  : subst_frm s (beta_prefix n a b b' a') = beta_prefix (subst_trm s n) (subst_trm s a) (subst_trm s b) (subst_trm s b') (subst_trm s a').
Proof.
  unfold beta_prefix. rewrite subst_list_template by eapply beta_prefix_template_free. reflexivity.
Qed.

Lemma beta_prefix_fresh (z : ivar) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (a' : trm L_arith)
  (FN : is_free_in_trm z n = false)
  (FA : is_free_in_trm z a = false)
  (FB : is_free_in_trm z b = false)
  (FB' : is_free_in_trm z b' = false)
  (FA' : is_free_in_trm z a' = false)
  : is_free_in_frm z (beta_prefix n a b b' a') = false.
Proof.
  unfold beta_prefix. eapply list_template_fresh.
  - eapply beta_prefix_template_free.
  - repeat econs; assumption.
Qed.

Lemma PA_beta_prefix_intro (ps : list (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (a' : trm L_arith)
  (PREFIX : forall i : trm L_arith, forall v : trm L_arith, PA_context (beta_at a b i v :: Lt i n :: ps) ⊢ beta_at a' b' i v)
  : PA_context ps ⊢ beta_prefix n a b b' a'.
Proof.
  unfold beta_prefix, beta_prefix_template, bounded_All. eapply PA_All_subst_intro. intros i.
  rewrite subst_frm_Imp. eapply ImplicationI. eapply PA_All_subst_intro with (ps := Lt i n :: ps). intros v.
  rewrite subst_frm_Imp, !beta_at_subst. eapply ImplicationI. exact (PREFIX i v).
Qed.

Lemma PA_beta_prefix_elim (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (a' : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (PREFIX : Gamma ⊢ beta_prefix n a b b' a')
  (BOUND : Gamma ⊢ Lt i n)
  (CERT : Gamma ⊢ beta_at a b i v)
  : Gamma ⊢ beta_at a' b' i v.
Proof.
  pose proof (for_bounded_All_subst_E Gamma (list_subst [n; a; b; b'; a']) 5 (Var_trm 0) (All_frm 6 (Imp_frm (beta_at (Var_trm 1) (Var_trm 2) (Var_trm 5) (Var_trm 6)) (beta_at (Var_trm 4) (Var_trm 3) (Var_trm 5) (Var_trm 6)))) i PREFIX BOUND) as INST.
  pose proof (for_All_subst_E Gamma (cons_subst 5 i (list_subst [n; a; b; b'; a'])) 6 (Imp_frm (beta_at (Var_trm 1) (Var_trm 2) (Var_trm 5) (Var_trm 6)) (beta_at (Var_trm 4) (Var_trm 3) (Var_trm 5) (Var_trm 6))) v INST) as INST'.
  rewrite subst_frm_Imp, !beta_at_subst in INST'. eapply ImplicationE; [exact INST' | exact CERT].
Qed.

Lemma PA_beta_prefix_cong (ps : list (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (a' : trm L_arith) (a'' : trm L_arith)
  (PREFIX : PA_context ps ⊢ beta_prefix n a b b' a')
  (EQUAL : PA_context ps ⊢ Eqn_frm a' a'')
  : PA_context ps ⊢ beta_prefix n a b b' a''.
Proof.
  eapply PA_beta_prefix_intro. intros i v.
  eapply ImplicationE with (A := beta_at a' b' i v).
  - eapply beta_at_cong; try eapply EquationI. do 2 eapply proves_insert. exact EQUAL.
  - eapply PA_beta_prefix_elim.
    + do 2 eapply proves_insert. exact PREFIX.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
Qed.

Definition beta_progression_template : frm L_arith :=
  Exs_frm 6 (beta_prefix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Plus (Var_trm 4) (Mult (Var_trm 5) (Var_trm 6)))).

Definition beta_progression (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [n; a; b; b'; x; p]) beta_progression_template.

Lemma beta_progression_template_free (z : ivar)
  (FREE : is_free_in_frm z beta_progression_template = true)
  : z < 6.
Proof.
  destruct (lt_dec z 6) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z beta_progression_template = false).
  { destruct (Nat.eq_dec z 6) as [EQ | NE].
    - subst z. unfold beta_progression_template. eapply Exs_bound_closed.
    - assert (BODY : is_free_in_frm z (beta_prefix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Plus (Var_trm 4) (Mult (Var_trm 5) (Var_trm 6)))) = false).
      { eapply beta_prefix_fresh; try (rewrite is_free_in_trm_Var, Nat.eqb_neq; lia).
        unfold Plus, Mult. simpl. cbn [is_free_in_trm is_free_in_trms].
        rewrite !orb_false_iff, !Nat.eqb_neq. intuition lia.
      }
      unfold beta_progression_template, Exs_frm.
      rewrite is_free_in_frm_unfold, is_free_in_frm_unfold, is_free_in_frm_unfold, BODY. reflexivity.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary beta_progression_subst (s : subst L_arith) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith)
  : subst_frm s (beta_progression n a b b' x p) = beta_progression (subst_trm s n) (subst_trm s a) (subst_trm s b) (subst_trm s b') (subst_trm s x) (subst_trm s p).
Proof.
  unfold beta_progression. rewrite subst_list_template by eapply beta_progression_template_free. reflexivity.
Qed.

Lemma PA_beta_progression_intro (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith) (t : trm L_arith)
  (PREFIX : Gamma ⊢ beta_prefix n a b b' (Plus x (Mult p t)))
  : Gamma ⊢ beta_progression n a b b' x p.
Proof.
  unfold beta_progression, beta_progression_template. eapply for_Exs_subst_I with (t := t).
  rewrite beta_prefix_subst. exact PREFIX.
Qed.

Lemma PA_beta_progression_case (ps : list (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith) (C : frm L_arith)
  (PROGRESSION : PA_context ps ⊢ beta_progression n a b b' x p)
  (CASE : forall t : trm L_arith, PA_context (beta_prefix n a b b' (Plus x (Mult p t)) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold beta_progression, beta_progression_template in PROGRESSION.
  eapply PA_Exs_subst_case with (PROVE := PROGRESSION). intros t.
  rewrite beta_prefix_subst. exact (CASE t).
Qed.

Lemma PA_beta_prefix_succ (ps : list (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (a' : trm L_arith) (v : trm L_arith)
  (PREFIX : PA_context ps ⊢ beta_prefix n a b b' a')
  (OLD : PA_context ps ⊢ beta_at a b n v)
  (LAST : PA_context ps ⊢ beta_at a' b' n v)
  : PA_context ps ⊢ beta_prefix (Succ n) a b b' a'.
Proof.
  eapply PA_beta_prefix_intro. intros i v'.
  eapply DisjunctionE with (A := Lt i n) (B := Eqn_frm i n).
  - eapply BiconditionalE1.
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q8_inst.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_beta_prefix_elim.
    + do 3 eapply proves_insert. exact PREFIX.
    + eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply ImplicationE with (A := beta_at a' b' n v).
    + eapply beta_at_cong; try eapply EquationI.
      * eapply proves_symmetry. eapply proves_insert_hyp.
      * eapply PA_beta_at_unique with (ps := Eqn_frm i n :: beta_at a b i v' :: Lt i (Succ n) :: ps) (a := a) (b := b) (i := n).
        { do 3 eapply proves_insert. exact OLD. }
        { eapply ImplicationE with (A := beta_at a b i v').
          - eapply beta_at_cong; try eapply EquationI. eapply proves_insert_hyp.
          - eapply proves_insert. eapply proves_insert_hyp.
        }
    + do 3 eapply proves_insert. exact LAST.
Qed.

Lemma PA_beta_new_bound (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (i : trm L_arith) (v : trm L_arith)
  (BOUND : PA_context ps ⊢ Lt a b')
  (OLD : PA_context ps ⊢ beta_at a b i v)
  : PA_context ps ⊢ Lt v (Succ (Mult (Succ i) b')).
Proof.
  eapply ImplicationE with (A := Lt b' (Succ (Mult (Succ i) b'))).
  - eapply ImplicationE with (A := Lt v b').
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_trans].
    + eapply ImplicationE with (A := Lt a b').
      * eapply ImplicationE with (A := Le v a).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_le_lt_trans]. }
        { eapply PA_beta_at_bound. exact OLD. }
      * exact BOUND.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_beta_modulus_gt].
Qed.

Lemma PA_crt_progression_equation (Gamma : ensemble (frm L_arith)) (p : trm L_arith) (h : trm L_arith) (u : trm L_arith) (v : trm L_arith) (x : trm L_arith) (r : trm L_arith) (t : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (INVERSE : Gamma ⊢ Eqn_frm (Mult p u) (Plus (Mult (Succ h) v) (Succ Zero)))
  : Gamma ⊢ Eqn_frm (Plus (crt_value p h u x r) (Mult (Mult p (Succ h)) t)) (Plus (Mult (Plus (crt_quotient h v x r) (Mult p t)) (Succ h)) r).
Proof.
  eapply PA_congruence_add_multiple with (k := p).
  - exact EXTENDS.
  - eapply PA_crt_value_second; [exact EXTENDS | exact INVERSE].
  - eapply EquationI.
Qed.

Lemma pair_inverse_fresh (z : ivar) (n : trm L_arith) (b : trm L_arith)
  (FN : is_free_in_trm z n = false)
  (FB : is_free_in_trm z b = false)
  : is_free_in_frm z (pair_inverse n b) = false.
Proof.
  unfold pair_inverse. eapply list_template_fresh.
  - eapply pair_inverse_template_free.
  - repeat econs; assumption.
Qed.

Lemma beta_progression_fresh (z : ivar) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith)
  (FN : is_free_in_trm z n = false)
  (FA : is_free_in_trm z a = false)
  (FB : is_free_in_trm z b = false)
  (FB' : is_free_in_trm z b' = false)
  (FX : is_free_in_trm z x = false)
  (FP : is_free_in_trm z p = false)
  : is_free_in_frm z (beta_progression n a b b' x p) = false.
Proof.
  unfold beta_progression. eapply list_template_fresh.
  - eapply beta_progression_template_free.
  - repeat econs; assumption.
Qed.

Definition beta_progression_condition (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith) : frm L_arith :=
  Imp_frm (Lt a b') (Imp_frm (pair_inverse n b') (Imp_frm (inverse_prefix n p b') (beta_progression n a b b' x p))).

Corollary beta_progression_condition_subst (s : subst L_arith) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith)
  : subst_frm s (beta_progression_condition n a b b' x p) = beta_progression_condition (subst_trm s n) (subst_trm s a) (subst_trm s b) (subst_trm s b') (subst_trm s x) (subst_trm s p).
Proof.
  unfold beta_progression_condition. rewrite !subst_frm_Imp, subst_frm_Lt, pair_inverse_subst, inverse_prefix_subst, beta_progression_subst. reflexivity.
Qed.

Definition beta_progression_claim_template : frm L_arith :=
  All_frm 1 (All_frm 2 (All_frm 3 (All_frm 4 (All_frm 5 (beta_progression_condition (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 5)))))).

Definition beta_progression_claim (n : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [n]) beta_progression_claim_template.

Lemma beta_progression_claim_template_free (z : ivar)
  (FREE : is_free_in_frm z beta_progression_claim_template = true)
  : z < 1.
Proof.
  destruct (lt_dec z 1) as [LT | GE]; [exact LT | ].
  unfold beta_progression_claim_template in FREE. do 5 rewrite is_free_in_frm_unfold in FREE.
  rewrite !andb_true_iff, !and_assoc in FREE. destruct FREE as (BODY & NE5 & NE4 & NE3 & NE2 & NE1).
  rewrite negb_true_iff, Nat.eqb_neq in NE5, NE4, NE3, NE2, NE1.
  assert (FRESH_PAIR : is_free_in_frm z (pair_inverse (Var_trm 0) (Var_trm 3)) = false).
  { eapply pair_inverse_fresh; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia. }
  assert (FRESH_INV : is_free_in_frm z (inverse_prefix (Var_trm 0) (Var_trm 5) (Var_trm 3)) = false).
  { eapply inverse_prefix_fresh; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia. }
  assert (FRESH_PROGRESSION : is_free_in_frm z (beta_progression (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 5)) = false).
  { eapply beta_progression_fresh; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia. }
  change (is_free_in_frm z (Lt (Var_trm 1) (Var_trm 3)) || (is_free_in_frm z (pair_inverse (Var_trm 0) (Var_trm 3)) || (is_free_in_frm z (inverse_prefix (Var_trm 0) (Var_trm 5) (Var_trm 3)) || is_free_in_frm z (beta_progression (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 5)))) = true) in BODY.
  rewrite FRESH_PAIR, FRESH_INV, FRESH_PROGRESSION, is_free_in_frm_Lt, !is_free_in_trm_Var in BODY.
  assert (EQ1 : (1 =? z) = false).
  { rewrite Nat.eqb_neq. lia. }
  assert (EQ3 : (3 =? z) = false).
  { rewrite Nat.eqb_neq. lia. }
  rewrite EQ1, EQ3 in BODY. discriminate BODY.
Qed.

Corollary beta_progression_claim_subst (s : subst L_arith) (n : trm L_arith)
  : subst_frm s (beta_progression_claim n) = beta_progression_claim (subst_trm s n).
Proof.
  unfold beta_progression_claim. rewrite subst_list_template by eapply beta_progression_claim_template_free. reflexivity.
Qed.

Lemma PA_beta_progression_claim_intro (ps : list (frm L_arith)) (n : trm L_arith)
  (CLAIM : forall a : trm L_arith, forall b : trm L_arith, forall b' : trm L_arith, forall x : trm L_arith, forall p : trm L_arith, PA_context (inverse_prefix n p b' :: pair_inverse n b' :: Lt a b' :: ps) ⊢ beta_progression n a b b' x p)
  : PA_context ps ⊢ beta_progression_claim n.
Proof.
  unfold beta_progression_claim, beta_progression_claim_template.
  eapply PA_All_subst_intro. intros a. eapply PA_All_subst_intro. intros b.
  eapply PA_All_subst_intro. intros b'. eapply PA_All_subst_intro. intros x.
  eapply PA_All_subst_intro. intros p. rewrite beta_progression_condition_subst.
  change (PA_context ps ⊢ beta_progression_condition n a b b' x p).
  unfold beta_progression_condition. do 3 eapply ImplicationI. exact (CLAIM a b b' x p).
Qed.

Lemma PA_beta_progression_claim_elim (Gamma : ensemble (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith)
  (CLAIM : Gamma ⊢ beta_progression_claim n)
  (BOUND : Gamma ⊢ Lt a b')
  (PAIRS : Gamma ⊢ pair_inverse n b')
  (INVERSE : Gamma ⊢ inverse_prefix n p b')
  : Gamma ⊢ beta_progression n a b b' x p.
Proof.
  assert (INST : Gamma ⊢ subst_frm (cons_subst 5 p (cons_subst 4 x (cons_subst 3 b' (cons_subst 2 b (cons_subst 1 a (list_subst [n])))))) (beta_progression_condition (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 5))).
  { do 5 eapply for_All_subst_E. exact CLAIM. }
  rewrite beta_progression_condition_subst in INST.
  change (Gamma ⊢ beta_progression_condition n a b b' x p) in INST.
  eapply ImplicationE; [ | exact INVERSE]. eapply ImplicationE; [ | exact PAIRS].
  eapply ImplicationE; [exact INST | exact BOUND].
Qed.

Lemma PA_beta_progression_step (ps : list (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith)
  (INDUCTION : PA_context ps ⊢ beta_progression_claim n)
  (BOUND : PA_context ps ⊢ Lt a b')
  (PAIRS : PA_context ps ⊢ pair_inverse (Succ n) b')
  (INVERSE : PA_context ps ⊢ inverse_prefix (Succ n) p b')
  : PA_context ps ⊢ beta_progression (Succ n) a b b' x p.
Proof.
  eapply PA_beta_at_total_case with (a := a) (b := b) (i := n). intros r.
  eapply PA_inverse_case with (p := p) (m := Succ (Mult (Succ n) b')).
  - eapply PA_inverse_prefix_elim with (n := Succ n).
    + eapply proves_insert. exact INVERSE.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
  - intros u v.
    set (h := Mult (Succ n) b'). set (m := Succ h).
    set (c := crt_value p h u x r). set (f := Plus (Mult u r) (Mult (Mult h u) x)).
    set (ps' := Eqn_frm (Mult p u) (Plus (Mult m v) (Succ Zero)) :: beta_at a b n r :: ps).
    change (PA_context ps' ⊢ beta_progression (Succ n) a b b' x p).
    assert (BOUND_R : PA_context ps' ⊢ Lt r m).
    { eapply PA_beta_new_bound with (a := a) (b := b).
      - unfold ps'. do 2 eapply proves_insert. exact BOUND.
      - unfold ps'. eapply proves_insert. eapply proves_insert_hyp.
    }
    assert (BOUND_N : PA_context ps' ⊢ Le n (Succ n)).
    { eapply ImplicationE with (A := Lt n (Succ n)).
      - eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_le].
      - eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
    }
    assert (PAIRS_N : PA_context ps' ⊢ pair_inverse n b').
    { eapply PA_pair_inverse_shrink; [ | exact BOUND_N]. unfold ps'. do 2 eapply proves_insert. exact PAIRS. }
    assert (INVERSE_N : PA_context ps' ⊢ inverse_prefix n (Mult p m) b').
    { eapply PA_inverse_prefix_product.
      - eapply PA_inverse_prefix_shrink; [ | exact BOUND_N]. unfold ps'. do 2 eapply proves_insert. exact INVERSE.
      - eapply PA_pair_inverse_elim with (n := Succ n).
        + unfold ps'. do 2 eapply proves_insert. exact PAIRS.
        + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
    }
    assert (PREFIX : PA_context ps' ⊢ beta_progression n a b b' c (Mult p m)).
    { eapply PA_beta_progression_claim_elim.
      - unfold ps'. do 2 eapply proves_insert. exact INDUCTION.
      - unfold ps'. do 2 eapply proves_insert. exact BOUND.
      - exact PAIRS_N.
      - exact INVERSE_N.
    }
    eapply PA_beta_progression_case with (PROGRESSION := PREFIX). intros t.
    eapply PA_beta_progression_intro with (t := Plus f (Mult m t)).
    eapply PA_beta_prefix_cong with (a' := Plus c (Mult (Mult p m) t)).
    + eapply PA_beta_prefix_succ with (v := r).
      * eapply proves_insert_hyp.
      * unfold ps'. do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_beta_at_intro with (q := Plus (crt_quotient h v x r) (Mult p t)).
        { eapply proves_insert. exact BOUND_R. }
        { eapply PA_crt_progression_equation.
          - eapply PA_context_extends.
          - unfold ps'. eapply proves_insert. eapply proves_insert_hyp.
        }
    + unfold c, f, crt_value. eapply extend_proves; [eapply PA_context_extends | pa_ring].
Qed.

Theorem PA_beta_progression_claim
  : FolTheory.ofTheory PA_rec ⊢ beta_progression_claim (Var_trm 0).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite beta_progression_claim_subst. change (PA_context [] ⊢ beta_progression_claim Zero).
    eapply PA_beta_progression_claim_intro. intros a b b' x p.
    eapply PA_beta_progression_intro with (t := Zero). eapply PA_beta_prefix_intro. intros i v.
    eapply ContradictionE. eapply ContradictionI with (A := Lt i Zero).
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q7_inst.
  - rewrite beta_progression_claim_subst. change (PA_context [beta_progression_claim (Var_trm 0)] ⊢ beta_progression_claim (Succ (Var_trm 0))).
    eapply PA_beta_progression_claim_intro. intros a b b' x p.
    eapply PA_beta_progression_step.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
Qed.

Theorem PA_beta_progression (ps : list (frm L_arith)) (n : trm L_arith) (a : trm L_arith) (b : trm L_arith) (b' : trm L_arith) (x : trm L_arith) (p : trm L_arith)
  (BOUND : PA_context ps ⊢ Lt a b')
  (PAIRS : PA_context ps ⊢ pair_inverse n b')
  (INVERSE : PA_context ps ⊢ inverse_prefix n p b')
  : PA_context ps ⊢ beta_progression n a b b' x p.
Proof.
  eapply PA_beta_progression_claim_elim; [ | exact BOUND | exact PAIRS | exact INVERSE].
  eapply extend_proves; [eapply PA_context_extends | ].
  pose proof (PA_substitutivity (one_subst 0 n) (beta_progression_claim (Var_trm 0)) PA_beta_progression_claim) as INST.
  rewrite beta_progression_claim_subst in INST. exact INST.
Qed.

Corollary common_multiple_template_free (z : ivar)
  (FREE : is_free_in_frm z (common_multiple_matrix (Var_trm 0) (Var_trm 1)) = true)
  : z < 2.
Proof.
  destruct z as [ | [ | [ | [ | [ | z]]]]]; simpl in FREE; try discriminate FREE; lia.
Qed.

Lemma common_multiple_matrix_02_subst (s : subst L_arith)
  : subst_frm s (common_multiple_matrix (Var_trm 0) (Var_trm 2)) ≡ subst_frm (list_subst [s 0; s 2]) (common_multiple_matrix (Var_trm 0) (Var_trm 1)).
Proof.
  assert (RENAME : common_multiple_matrix (Var_trm 0) (Var_trm 2) ≡ subst_frm (one_subst 1 (Var_trm 2)) (common_multiple_matrix (Var_trm 0) (Var_trm 1))).
  { symmetry. rewrite common_multiple_matrix_subst by easy. reflexivity. }
  rewrite RENAME, <- subst_compose_frm_spec.
  assert (EQ : subst_frm (subst_compose (one_subst 1 (Var_trm 2)) s) (common_multiple_matrix (Var_trm 0) (Var_trm 1)) = subst_frm (list_subst [s 0; s 2]) (common_multiple_matrix (Var_trm 0) (Var_trm 1))).
  { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
    obtain LT with FREE by common_multiple_template_free.
    destruct z as [ | [ | z]]; try reflexivity; lia.
  }
  rewrite EQ. reflexivity.
Qed.

Lemma PA_common_multiple_choice (ps : list (frm L_arith)) (n : trm L_arith) (t : trm L_arith) (C : frm L_arith)
  (CASE : forall b : trm L_arith, PA_context (Con_frm (Lt t b) (subst_frm (list_subst [n; b]) (common_multiple_matrix (Var_trm 0) (Var_trm 1))) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := cons_subst 0 n (one_subst 1 t)) (x := 2) (p := Con_frm (Lt (Var_trm 1) (Var_trm 2)) (common_multiple_matrix (Var_trm 0) (Var_trm 2))).
  - eapply extend_proves; [eapply PA_context_extends | exact (PA_common_multiple_at n t)].
  - intros b. eapply ImplicationE with (A := Con_frm (Lt t b) (subst_frm (list_subst [n; b]) (common_multiple_matrix (Var_trm 0) (Var_trm 1)))).
    + eapply proves_insert. eapply ImplicationI. exact (CASE b).
    + eapply ConjunctionI.
      * eapply ConjunctionE1. eapply proves_insert_hyp.
      * eapply proves_alpha_proves with (p := subst_frm (cons_subst 2 b (cons_subst 0 n (one_subst 1 t))) (common_multiple_matrix (Var_trm 0) (Var_trm 2))).
        { eapply ConjunctionE2. eapply proves_insert_hyp. }
        { eapply common_multiple_matrix_02_subst. }
Qed.

Theorem PA_beta_append_case (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (n : trm L_arith) (y : trm L_arith) (C : frm L_arith)
  (CASE : forall a' : trm L_arith, forall b' : trm L_arith, PA_context (beta_at a' b' n y :: beta_prefix n a b b' a' :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_common_multiple_choice with (n := n) (t := Plus a y). intros b'.
  set (CHOICE := Con_frm (Lt (Plus a y) b') (subst_frm (list_subst [n; b']) (common_multiple_matrix (Var_trm 0) (Var_trm 1)))).
  change (PA_context (CHOICE :: ps) ⊢ C).
  assert (BOUND_A : PA_context (CHOICE :: ps) ⊢ Lt a b').
  { eapply ImplicationE with (A := Lt (Plus a y) b').
    - eapply ImplicationE with (A := Le a (Plus a y)).
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_lt_trans].
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_add].
    - eapply ConjunctionE1. eapply proves_insert_hyp.
  }
  assert (BOUND_Y : PA_context (CHOICE :: ps) ⊢ Lt y b').
  { eapply ImplicationE with (A := Lt (Plus a y) b').
    - eapply ImplicationE with (A := Le y (Plus a y)).
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_lt_trans].
      + eapply ImplicationE with (A := Le y (Plus y a)).
        * eapply Le_cong; [eapply EquationI | ]. eapply extend_proves; [eapply PA_context_extends | eapply PA_add_comm].
        * eapply extend_proves; [eapply PA_context_extends | eapply PA_le_add].
    - eapply ConjunctionE1. eapply proves_insert_hyp.
  }
  assert (PAIRS : PA_context (CHOICE :: ps) ⊢ pair_inverse (Succ n) b').
  { eapply PA_common_multiple_pair_inverse. eapply ConjunctionE2. eapply proves_insert_hyp. }
  set (m := Succ (Mult (Succ n) b')).
  assert (PROGRESSION : PA_context (CHOICE :: ps) ⊢ beta_progression n a b b' y m).
  { eapply PA_beta_progression; [exact BOUND_A | | ].
    - eapply PA_pair_inverse_shrink; [exact PAIRS | ].
      eapply ImplicationE with (A := Lt n (Succ n)).
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_le].
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
    - eapply PA_pair_inverse_elim; [exact PAIRS | ]. eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
  }
  eapply PA_beta_progression_case with (PROGRESSION := PROGRESSION). intros t.
  eapply ImplicationE with (A := beta_at (Plus y (Mult m t)) b' n y).
  - eapply ImplicationI. eapply extend_proves; [ | exact (CASE (Plus y (Mult m t)) b')].
    intros q IN. simpl PA_context in IN |- *. rewrite !E.in_insert_iff in IN |- *.
    destruct IN as [EQ | [EQ | IN]].
    + left. exact EQ.
    + right. left. exact EQ.
    + right. right. rewrite E.in_insert_iff. right. exact IN.
  - eapply PA_beta_at_intro with (q := t).
    + eapply ImplicationE with (A := Lt b' m).
      * eapply ImplicationE with (A := Lt y b').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_trans]. }
        { eapply proves_insert. exact BOUND_Y. }
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_beta_modulus_gt].
    + eapply extend_proves with (Gamma := FolTheory.ofTheory PA_rec).
      * eapply PA_context_extends.
      * unfold m. pa_ring.
Qed.

(** ** Traces *)

(** This rule performs an internal induction only as far as the supplied
    term. The invariant and all parameters remain object-language formulae. *)
Lemma PA_bounded_induction_at (ps : list (frm L_arith)) (x : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH : is_not_free_in_frms x (PA_context ps))
  (FRESH_t : is_free_in_trm x t = false)
  (BASE : PA_context ps ⊢ subst_frm (one_subst x Zero) p)
  (STEP : PA_context ps ⊢ Imp_frm p (Imp_frm (Lt (Var_trm x) t) (subst_frm (one_subst x (Succ (Var_trm x))) p)))
  : PA_context ps ⊢ subst_frm (one_subst x t) p.
Proof.
  assert (SUBST_t : forall u : trm L_arith, subst_trm (one_subst x u) t = t).
  { intros u. unfold one_subst. rewrite subst_trm_cons_fresh by exact FRESH_t.
    eapply subst_nil_trm. intros z _. reflexivity.
  }
  assert (SUBST_Le : forall u : trm L_arith, subst_frm (one_subst x u) (Le (Var_trm x) t) = Le u t).
  { intros u. unfold Le. rewrite subst_frm_Lt, subst_trm_Succ, subst_trm_Var, one_subst_same, SUBST_t. reflexivity. }
  assert (IND : PA_context ps ⊢ subst_frm (one_subst x t) (Imp_frm (Le (Var_trm x) t) p)).
  { eapply PA_induction_at.
    - eapply PA_context_extends.
    - exact FRESH.
    - rewrite subst_frm_Imp, SUBST_Le.
      eapply ImplicationI. eapply proves_insert. exact BASE.
    - rewrite subst_frm_Imp, SUBST_Le. eapply ImplicationI.
      set (Gamma := E.insert (Le (Succ (Var_trm x)) t) (E.insert (Imp_frm (Le (Var_trm x) t) p) (PA_context ps))).
      assert (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma).
      { intros q IN. unfold Gamma. do 2 (rewrite E.in_insert_iff; right). eapply PA_context_extends. exact IN. }
      assert (LT : Gamma ⊢ Lt (Var_trm x) t).
      { eapply ImplicationE with (A := Le (Succ (Var_trm x)) t).
        - eapply ImplicationE with (A := Lt (Var_trm x) (Succ (Var_trm x))).
          + eapply extend_proves; [exact EXTENDS | eapply PA_lt_le_trans].
          + eapply extend_proves; [exact EXTENDS | eapply PA_le_refl].
        - unfold Gamma. eapply proves_insert_hyp.
      }
      eapply ImplicationE; [ | exact LT]. eapply ImplicationE with (A := p).
      + unfold Gamma. do 2 eapply proves_insert. exact STEP.
      + eapply ImplicationE with (A := Le (Var_trm x) t).
        * unfold Gamma. eapply proves_insert. eapply proves_insert_hyp.
        * eapply ImplicationE; [ | exact LT]. eapply extend_proves; [exact EXTENDS | eapply PA_lt_le].
  }
  rewrite subst_frm_Imp, SUBST_Le in IND. eapply ImplicationE; [exact IND | ].
  eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
Qed.

Definition trace_equal_body : frm L_arith :=
  Imp_frm (beta_at (Var_trm 0) (Var_trm 1) (Var_trm 4) (Var_trm 5)) (Imp_frm (beta_at (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 6)) (Eqn_frm (Var_trm 5) (Var_trm 6))).

Definition trace_equal_template : frm L_arith :=
  All_frm 5 (All_frm 6 trace_equal_body).

(** Both value binders are introduced before substituting the parameters.
    Thus arbitrary trace terms cannot be captured by these binders. *)
Definition trace_equal (a : trm L_arith) (b : trm L_arith) (a' : trm L_arith) (b' : trm L_arith) (i : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [a; b; a'; b'; i]) trace_equal_template.

Lemma trace_equal_template_fresh (z : ivar)
  (LT : 4 < z)
  : is_free_in_frm z trace_equal_template = false.
Proof.
  unfold trace_equal_template.
  change ((is_free_in_frm z trace_equal_body && negb (z =? 6)) && negb (z =? 5) = false).
  destruct (Nat.eq_dec z 5) as [EQ | NE].
  - subst z. rewrite Nat.eqb_refl. eapply andb_false_r.
  - destruct (Nat.eq_dec z 6) as [EQ | NE'].
    + subst z. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
    + assert (FRESH : is_free_in_frm z trace_equal_body = false).
      { unfold trace_equal_body.
        change (is_free_in_frm z (beta_at (Var_trm 0) (Var_trm 1) (Var_trm 4) (Var_trm 5)) || (is_free_in_frm z (beta_at (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 6)) || (is_free_in_trm z (@Var_trm L_arith 5) || is_free_in_trm z (@Var_trm L_arith 6))) = false).
        rewrite !orb_false_iff. splits.
        - eapply beta_at_fresh; eapply is_free_in_trm_Var'; lia.
        - eapply beta_at_fresh; eapply is_free_in_trm_Var'; lia.
        - eapply is_free_in_trm_Var'. lia.
        - eapply is_free_in_trm_Var'. lia.
      }
      rewrite FRESH. reflexivity.
Qed.

Lemma trace_equal_template_free (z : ivar)
  (FREE : is_free_in_frm z trace_equal_template = true)
  : z < 5.
Proof.
  destruct (le_lt_dec 5 z) as [LE | LT]; [ | exact LT].
  assert (LT : 4 < z) by lia. obtain FRESH with LT by trace_equal_template_fresh.
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma trace_equal_subst (s : subst L_arith) (a : trm L_arith) (b : trm L_arith) (a' : trm L_arith) (b' : trm L_arith) (i : trm L_arith)
  : subst_frm s (trace_equal a b a' b' i) = trace_equal (subst_trm s a) (subst_trm s b) (subst_trm s a') (subst_trm s b') (subst_trm s i).
Proof.
  unfold trace_equal. rewrite <- subst_compose_frm_spec.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  obtain LT with FREE by trace_equal_template_free.
  destruct z as [ | z]; [reflexivity | ].
  destruct z as [ | z]; [reflexivity | ].
  destruct z as [ | z]; [reflexivity | ].
  destruct z as [ | z]; [reflexivity | ].
  destruct z as [ | z]; [reflexivity | lia].
Qed.

Lemma trace_equal_intro (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (a' : trm L_arith) (b' : trm L_arith) (i : trm L_arith)
  (PROVE : forall v : trm L_arith, forall v' : trm L_arith, PA_context ps ⊢ Imp_frm (beta_at a b i v) (Imp_frm (beta_at a' b' i v') (Eqn_frm v v')))
  : PA_context ps ⊢ trace_equal a b a' b' i.
Proof.
  unfold trace_equal, trace_equal_template. eapply PA_All_subst_intro. intros v.
  eapply PA_All_subst_intro. intros v'. unfold trace_equal_body.
  rewrite !subst_frm_Imp, !beta_at_subst, subst_frm_Eqn, !subst_trm_Var.
  change (PA_context ps ⊢ Imp_frm (beta_at a b i v) (Imp_frm (beta_at a' b' i v') (Eqn_frm v v'))).
  eapply PROVE.
Qed.

Lemma trace_equal_elim (Gamma : ensemble (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (a' : trm L_arith) (b' : trm L_arith) (i : trm L_arith) (v : trm L_arith) (v' : trm L_arith)
  (PROVE : Gamma ⊢ trace_equal a b a' b' i)
  : Gamma ⊢ Imp_frm (beta_at a b i v) (Imp_frm (beta_at a' b' i v') (Eqn_frm v v')).
Proof.
  unfold trace_equal, trace_equal_template in PROVE.
  pose proof (for_All_subst_E Gamma _ 5 (All_frm 6 trace_equal_body) v PROVE) as INST.
  pose proof (for_All_subst_E Gamma _ 6 trace_equal_body v' INST) as INST'.
  unfold trace_equal_body in INST'. rewrite !subst_frm_Imp, !beta_at_subst, subst_frm_Eqn, !subst_trm_Var in INST'.
  exact INST'.
Qed.

Lemma trace_equal_apply (Gamma : ensemble (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (a' : trm L_arith) (b' : trm L_arith) (i : trm L_arith) (v : trm L_arith) (v' : trm L_arith)
  (PROVE : Gamma ⊢ trace_equal a b a' b' i)
  (BETA : Gamma ⊢ beta_at a b i v)
  (BETA' : Gamma ⊢ beta_at a' b' i v')
  : Gamma ⊢ Eqn_frm v v'.
Proof.
  eapply ImplicationE; [ | exact BETA']. eapply ImplicationE; [ | exact BETA].
  eapply trace_equal_elim. exact PROVE.
Qed.

Lemma PA_trace_induction (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (a' : trm L_arith) (b' : trm L_arith) (n : trm L_arith)
  (BASE : PA_context ps ⊢ trace_equal a b a' b' Zero)
  (STEP : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall i : trm L_arith, PA_context ps' ⊢ Lt i n -> PA_context ps' ⊢ trace_equal a b a' b' i -> PA_context ps' ⊢ trace_equal a b a' b' (Succ i))
  : PA_context ps ⊢ trace_equal a b a' b' n.
Proof.
  set (x := S (max (PA_context_last ps) (max (last_ivar_trm n) (max (last_ivar_trm a) (max (last_ivar_trm b) (max (last_ivar_trm a') (last_ivar_trm b'))))))).
  assert (FRESH : is_not_free_in_frms x (PA_context ps)).
  { eapply PA_context_fresh. unfold x. lia. }
  assert (FRESH_n : is_free_in_trm x n = false).
  { eapply last_ivar_trm_gt. unfold x. lia. }
  assert (SUBST : forall t : trm L_arith, subst_frm (one_subst x t) (trace_equal a b a' b' (Var_trm x)) = trace_equal a b a' b' t).
  { intros t. rewrite trace_equal_subst, subst_trm_Var, one_subst_same.
    assert (FRESH_t : forall u : trm L_arith, is_free_in_trm x u = false -> subst_trm (one_subst x t) u = u).
    { intros u FREE. unfold one_subst. rewrite subst_trm_cons_fresh by exact FREE. eapply subst_nil_trm. intros z _. reflexivity. }
    rewrite FRESH_t with (u := a), FRESH_t with (u := b), FRESH_t with (u := a'), FRESH_t with (u := b'); [reflexivity | | | | ]; eapply last_ivar_trm_gt; unfold x; lia.
  }
  rewrite <- SUBST. eapply PA_bounded_induction_at; [exact FRESH | exact FRESH_n | | ].
  - rewrite SUBST. exact BASE.
  - rewrite SUBST. eapply ImplicationI. eapply ImplicationI.
    change (PA_context (Lt (Var_trm x) n :: trace_equal a b a' b' (Var_trm x) :: ps) ⊢ trace_equal a b a' b' (Succ (Var_trm x))).
    eapply STEP.
    + intros p IN. simpl. do 2 (rewrite E.in_insert_iff; right). exact IN.
    + eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma trace_equal_of_values (ps : list (frm L_arith)) (a : trm L_arith) (b : trm L_arith) (a' : trm L_arith) (b' : trm L_arith) (i : trm L_arith) (v : trm L_arith) (v' : trm L_arith)
  (BETA : PA_context ps ⊢ beta_at a b i v)
  (BETA' : PA_context ps ⊢ beta_at a' b' i v')
  (EQ : PA_context ps ⊢ Eqn_frm v v')
  : PA_context ps ⊢ trace_equal a b a' b' i.
Proof.
  eapply trace_equal_intro. intros u u'. eapply ImplicationI. eapply ImplicationI.
  change (PA_context (beta_at a' b' i u' :: beta_at a b i u :: ps) ⊢ Eqn_frm u u').
  eapply proves_transitivity with (t2 := v).
  - eapply PA_beta_at_unique.
    + eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact BETA.
  - eapply proves_transitivity with (t2 := v').
    + do 2 eapply proves_insert. exact EQ.
    + eapply PA_beta_at_unique.
      * do 2 eapply proves_insert. exact BETA'.
      * eapply proves_insert_hyp.
Qed.

Definition primRec_init_body (k : nat) (g : MuRec k) : frm L_arith :=
  Con_frm (beta_frm (k + 9) (Var_trm (k + 3)) (Var_trm (k + 4)) Zero (Var_trm (k + 7))) (reloc_frm (cert_frm g) (vars 1 k) (Var_trm (k + 7)) (Var_trm (k + 6))).

Definition primRec_init (k : nat) (g : MuRec k) : frm L_arith :=
  bounded_Exs_many [k + 6; k + 7] (Succ (Var_trm (S (S k)))) (primRec_init_body k g).

Definition primRec_step_body (k : nat) (h : MuRec (S (S k))) : frm L_arith :=
  Con_frm (Con_frm (beta_frm (k + 9) (Var_trm (k + 3)) (Var_trm (k + 4)) (Var_trm (k + 5)) (Var_trm (k + 7))) (beta_frm (k + 9) (Var_trm (k + 3)) (Var_trm (k + 4)) (Succ (Var_trm (k + 5))) (Var_trm (k + 8)))) (reloc_frm (cert_frm h) (Var_trm (k + 5) :: Var_trm (k + 7) :: vars 1 k) (Var_trm (k + 8)) (Var_trm (k + 6))).

Definition primRec_step (k : nat) (h : MuRec (S (S k))) : frm L_arith :=
  bounded_Exs_many [k + 6; k + 7; k + 8] (Succ (Var_trm (S (S k)))) (primRec_step_body k h).

Definition primRec_trace (k : nat) (g : MuRec k) (h : MuRec (S (S k))) : frm L_arith :=
  Con_frm (Con_frm (primRec_init k g) (bounded_All (k + 5) (Var_trm 0) (primRec_step k h))) (beta_frm (k + 9) (Var_trm (k + 3)) (Var_trm (k + 4)) (Var_trm 0) (Var_trm (S k))).

Lemma PA_primRec_init_equal (k : nat) (g : MuRec k) (ps : list (frm L_arith)) (s : subst L_arith) (s' : subst L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < k -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm g)) (Imp_frm (subst_frm r' (cert_frm g)) (Eqn_frm (r k) (r' k))))
  (EQUAL : forall z : ivar, z < k -> PA_context ps ⊢ Eqn_frm (s (1 + z)) (s' (1 + z)))
  (INIT : PA_context ps ⊢ subst_frm s (primRec_init k g))
  (INIT' : PA_context ps ⊢ subst_frm s' (primRec_init k g))
  : PA_context ps ⊢ trace_equal (s (k + 3)) (s (k + 4)) (s' (k + 3)) (s' (k + 4)) Zero.
Proof.
  eapply PA_bounded_Exs_many_subst_case with (ys := [k + 6; k + 7]) (s := s) (t := Succ (Var_trm (S (S k)))) (p := primRec_init_body k g); [exact INIT | ].
  intros ps' EXTENDS r OUTSIDE BODY.
  assert (LOW : forall z : ivar, z < k + 6 -> r z = s z).
  { intros z LT. eapply OUTSIDE. simpl. lia. }
  eapply PA_bounded_Exs_many_subst_case with (ys := [k + 6; k + 7]) (s := s') (t := Succ (Var_trm (S (S k)))) (p := primRec_init_body k g).
  - eapply extend_proves; [exact EXTENDS | exact INIT'].
  - intros ps'' EXTENDS' r' OUTSIDE' BODY'.
    assert (LOW' : forall z : ivar, z < k + 6 -> r' z = s' z).
    { intros z LT. eapply OUTSIDE'. simpl. lia. }
    eapply trace_equal_of_values with (v := r (k + 7)) (v' := r' (k + 7)).
    + rewrite <- LOW with (z := k + 3), <- LOW with (z := k + 4) by lia.
      change (PA_context ps'' ⊢ beta_at (subst_trm r (Var_trm (k + 3))) (subst_trm r (Var_trm (k + 4))) (subst_trm r Zero) (subst_trm r (Var_trm (k + 7)))).
      eapply PA_beta_subst_at with (q := k + 9).
      * eapply is_free_in_trm_Var'. lia.
      * eapply is_free_in_trm_Var'. lia.
      * eapply is_free_in_trm_Zero.
      * eapply is_free_in_trm_Var'. lia.
      * eapply ConjunctionE1. eapply extend_proves; [exact EXTENDS' | exact BODY].
    + rewrite <- LOW' with (z := k + 3), <- LOW' with (z := k + 4) by lia.
      change (PA_context ps'' ⊢ beta_at (subst_trm r' (Var_trm (k + 3))) (subst_trm r' (Var_trm (k + 4))) (subst_trm r' Zero) (subst_trm r' (Var_trm (k + 7)))).
      eapply PA_beta_subst_at with (q := k + 9).
      * eapply is_free_in_trm_Var'. lia.
      * eapply is_free_in_trm_Var'. lia.
      * eapply is_free_in_trm_Zero.
      * eapply is_free_in_trm_Var'. lia.
      * eapply ConjunctionE1. exact BODY'.
    + change (PA_context ps'' ⊢ Eqn_frm (subst_trm r (Var_trm (k + 7))) (subst_trm r' (Var_trm (k + 7)))).
      eapply cert_reloc_functional_apply with (p := g) (ins := vars 1 k) (ins' := vars 1 k) (bnd := Var_trm (k + 6)) (bnd' := Var_trm (k + 6)).
      * exact FUNCTIONAL.
      * eapply PA_context_extends.
      * eapply length_vars.
      * eapply length_vars.
      * intros z LT. rewrite nth_vars by exact LT. rewrite subst_trm_Var, subst_trm_Var.
        rewrite LOW, LOW' by lia. eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | ]. eapply EQUAL. exact LT.
      * eapply ConjunctionE2. eapply extend_proves; [exact EXTENDS' | exact BODY].
      * eapply ConjunctionE2. exact BODY'.
Qed.

Lemma PA_primRec_step_values (k : nat) (h : MuRec (S (S k))) (ps : list (frm L_arith)) (s : subst L_arith)
  (BODY : PA_context ps ⊢ subst_frm s (primRec_step_body k h))
  : (PA_context ps ⊢ beta_at (s (k + 3)) (s (k + 4)) (s (k + 5)) (s (k + 7))) /\ (PA_context ps ⊢ beta_at (s (k + 3)) (s (k + 4)) (Succ (s (k + 5))) (s (k + 8))).
Proof.
  split.
  - change (PA_context ps ⊢ beta_at (subst_trm s (Var_trm (k + 3))) (subst_trm s (Var_trm (k + 4))) (subst_trm s (Var_trm (k + 5))) (subst_trm s (Var_trm (k + 7)))).
    eapply PA_beta_subst_at with (q := k + 9).
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply ConjunctionE1. eapply ConjunctionE1. exact BODY.
  - change (PA_context ps ⊢ beta_at (subst_trm s (Var_trm (k + 3))) (subst_trm s (Var_trm (k + 4))) (subst_trm s (Succ (Var_trm (k + 5)))) (subst_trm s (Var_trm (k + 8)))).
    eapply PA_beta_subst_at with (q := k + 9).
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + rewrite is_free_in_trm_Succ. eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply ConjunctionE2. eapply ConjunctionE1. exact BODY.
Qed.

Lemma PA_primRec_step_equal (k : nat) (h : MuRec (S (S k))) (ps : list (frm L_arith)) (s : subst L_arith) (s' : subst L_arith) (i : trm L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < S (S k) -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm h)) (Imp_frm (subst_frm r' (cert_frm h)) (Eqn_frm (r (S (S k))) (r' (S (S k))))))
  (EQUAL : forall z : ivar, z < k -> PA_context ps ⊢ Eqn_frm (s (1 + z)) (s' (1 + z)))
  (SAME : s 0 = s' 0)
  (STEP : PA_context ps ⊢ subst_frm s (bounded_All (k + 5) (Var_trm 0) (primRec_step k h)))
  (STEP' : PA_context ps ⊢ subst_frm s' (bounded_All (k + 5) (Var_trm 0) (primRec_step k h)))
  (BOUND : PA_context ps ⊢ Lt i (s 0))
  (PREV : PA_context ps ⊢ trace_equal (s (k + 3)) (s (k + 4)) (s' (k + 3)) (s' (k + 4)) i)
  : PA_context ps ⊢ trace_equal (s (k + 3)) (s (k + 4)) (s' (k + 3)) (s' (k + 4)) (Succ i).
Proof.
  assert (INST : PA_context ps ⊢ subst_frm (cons_subst (k + 5) i s) (primRec_step k h)).
  { eapply for_bounded_All_subst_E; [exact STEP | ]. rewrite subst_trm_Var, cons_subst_other by lia. exact BOUND. }
  assert (INST' : PA_context ps ⊢ subst_frm (cons_subst (k + 5) i s') (primRec_step k h)).
  { eapply for_bounded_All_subst_E; [exact STEP' | ]. rewrite subst_trm_Var, cons_subst_other by lia. rewrite <- SAME. exact BOUND. }
  eapply PA_bounded_Exs_many_subst_case with (ys := [k + 6; k + 7; k + 8]) (s := cons_subst (k + 5) i s) (t := Succ (Var_trm (S (S k)))) (p := primRec_step_body k h); [exact INST | ].
  intros ps' EXTENDS r OUTSIDE BODY.
  assert (LOW : forall z : ivar, z < k + 5 -> r z = s z).
  { intros z LT. rewrite OUTSIDE.
    - rewrite cons_subst_other by lia. reflexivity.
    - simpl. lia.
  }
  assert (INDEX : r (k + 5) = i).
  { rewrite OUTSIDE; [eapply cons_subst_same | ]. simpl. lia. }
  eapply PA_bounded_Exs_many_subst_case with (ys := [k + 6; k + 7; k + 8]) (s := cons_subst (k + 5) i s') (t := Succ (Var_trm (S (S k)))) (p := primRec_step_body k h).
  - eapply extend_proves; [exact EXTENDS | exact INST'].
  - intros ps'' EXTENDS' r' OUTSIDE' BODY'.
    assert (LOW' : forall z : ivar, z < k + 5 -> r' z = s' z).
    { intros z LT. rewrite OUTSIDE'.
      - rewrite cons_subst_other by lia. reflexivity.
      - simpl. lia.
    }
    assert (INDEX' : r' (k + 5) = i).
    { rewrite OUTSIDE'; [eapply cons_subst_same | ]. simpl. lia. }
    obtain [BETA NEXT] with BODY by PA_primRec_step_values.
    obtain [BETA' NEXT'] with BODY' by PA_primRec_step_values.
    rewrite LOW with (z := k + 3), LOW with (z := k + 4), INDEX in BETA, NEXT by lia.
    rewrite LOW' with (z := k + 3), LOW' with (z := k + 4), INDEX' in BETA', NEXT' by lia.
    eapply trace_equal_of_values with (v := r (k + 8)) (v' := r' (k + 8)).
    + eapply extend_proves; [exact EXTENDS' | exact NEXT].
    + exact NEXT'.
    + change (PA_context ps'' ⊢ Eqn_frm (subst_trm r (Var_trm (k + 8))) (subst_trm r' (Var_trm (k + 8)))).
      eapply cert_reloc_functional_apply with (p := h) (ins := Var_trm (k + 5) :: Var_trm (k + 7) :: vars 1 k) (ins' := Var_trm (k + 5) :: Var_trm (k + 7) :: vars 1 k) (bnd := Var_trm (k + 6)) (bnd' := Var_trm (k + 6)).
      * exact FUNCTIONAL.
      * eapply PA_context_extends.
      * simpl. rewrite length_vars. reflexivity.
      * simpl. rewrite length_vars. reflexivity.
      * intros z LT. destruct z as [ | z].
        { simpl nth. rewrite subst_trm_Var, subst_trm_Var, INDEX, INDEX'. eapply EquationI. }
        { destruct z as [ | z].
          - simpl nth. rewrite subst_trm_Var, subst_trm_Var. eapply trace_equal_apply.
            + eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | exact PREV].
            + eapply extend_proves; [exact EXTENDS' | exact BETA].
            + exact BETA'.
          - simpl nth. rewrite nth_vars by lia. rewrite subst_trm_Var, subst_trm_Var.
            rewrite LOW, LOW' by lia. eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | ]. eapply EQUAL. lia.
        }
      * eapply ConjunctionE2. eapply extend_proves; [exact EXTENDS' | exact BODY].
      * eapply ConjunctionE2. exact BODY'.
Qed.

Lemma PA_primRec_trace_equal (k : nat) (g : MuRec k) (h : MuRec (S (S k))) (ps : list (frm L_arith)) (s : subst L_arith) (s' : subst L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < k -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm g)) (Imp_frm (subst_frm r' (cert_frm g)) (Eqn_frm (r k) (r' k))))
  (FUNCTIONAL' : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < S (S k) -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm h)) (Imp_frm (subst_frm r' (cert_frm h)) (Eqn_frm (r (S (S k))) (r' (S (S k))))))
  (SAME : forall z : ivar, z < S k -> s z = s' z)
  (TRACE : PA_context ps ⊢ subst_frm s (primRec_trace k g h))
  (TRACE' : PA_context ps ⊢ subst_frm s' (primRec_trace k g h))
  : PA_context ps ⊢ Eqn_frm (s (S k)) (s' (S k)).
Proof.
  assert (AGREE : PA_context ps ⊢ trace_equal (s (k + 3)) (s (k + 4)) (s' (k + 3)) (s' (k + 4)) (s 0)).
  { eapply PA_trace_induction.
    - eapply PA_primRec_init_equal with (g := g).
      + exact FUNCTIONAL.
      + intros z LT. rewrite SAME by lia. eapply EquationI.
      + eapply ConjunctionE1. eapply ConjunctionE1. exact TRACE.
      + eapply ConjunctionE1. eapply ConjunctionE1. exact TRACE'.
    - intros ps' EXTENDS i BOUND PREV. eapply PA_primRec_step_equal with (h := h).
      + exact FUNCTIONAL'.
      + intros z LT. rewrite SAME by lia. eapply EquationI.
      + eapply SAME. lia.
      + eapply ConjunctionE2. eapply ConjunctionE1. eapply extend_proves; [exact EXTENDS | exact TRACE].
      + eapply ConjunctionE2. eapply ConjunctionE1. eapply extend_proves; [exact EXTENDS | exact TRACE'].
      + exact BOUND.
      + exact PREV.
  }
  eapply trace_equal_apply; [exact AGREE | | ].
  - change (PA_context ps ⊢ beta_at (subst_trm s (Var_trm (k + 3))) (subst_trm s (Var_trm (k + 4))) (subst_trm s (Var_trm 0)) (subst_trm s (Var_trm (S k)))).
    eapply PA_beta_subst_at with (q := k + 9).
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply ConjunctionE2. exact TRACE.
  - rewrite SAME with (z := 0) by lia.
    change (PA_context ps ⊢ beta_at (subst_trm s' (Var_trm (k + 3))) (subst_trm s' (Var_trm (k + 4))) (subst_trm s' (Var_trm 0)) (subst_trm s' (Var_trm (S k)))).
    eapply PA_beta_subst_at with (q := k + 9).
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply is_free_in_trm_Var'. lia.
    + eapply ConjunctionE2. exact TRACE'.
Qed.

Theorem PA_cert_primRec_functional (k : nat) (g : MuRec k) (h : MuRec (S (S k))) (s : subst L_arith) (s' : subst L_arith)
  (FUNCTIONAL : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < k -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm g)) (Imp_frm (subst_frm r' (cert_frm g)) (Eqn_frm (r k) (r' k))))
  (FUNCTIONAL' : forall r : subst L_arith, forall r' : subst L_arith, (forall z : ivar, z < S (S k) -> r z = r' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm r (cert_frm h)) (Imp_frm (subst_frm r' (cert_frm h)) (Eqn_frm (r (S (S k))) (r' (S (S k))))))
  (SAME : forall z : ivar, z < S k -> s z = s' z)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm s (cert_frm (MR_primRec g h))) (Imp_frm (subst_frm s' (cert_frm (MR_primRec g h))) (Eqn_frm (s (S k)) (s' (S k)))).
Proof.
  do 2 eapply ImplicationI.
  change (PA_context [subst_frm s' (cert_frm (MR_primRec g h)); subst_frm s (cert_frm (MR_primRec g h))] ⊢ Eqn_frm (s (S k)) (s' (S k))).
  eapply PA_bounded_Exs_many_subst_case with (ys := [k + 3; k + 4]) (s := s) (t := Succ (Var_trm (S (S k)))) (p := primRec_trace k g h).
  - eapply ConjunctionE2. eapply proves_insert. eapply proves_insert_hyp.
  - intros ps EXTENDS r OUTSIDE TRACE.
    assert (LOW : forall z : ivar, z < k + 3 -> r z = s z).
    { intros z LT. eapply OUTSIDE. simpl. lia. }
    eapply PA_bounded_Exs_many_subst_case with (ys := [k + 3; k + 4]) (s := s') (t := Succ (Var_trm (S (S k)))) (p := primRec_trace k g h).
    + eapply ConjunctionE2. eapply extend_proves; [exact EXTENDS | eapply proves_insert_hyp].
    + intros ps' EXTENDS' r' OUTSIDE' TRACE'.
      assert (LOW' : forall z : ivar, z < k + 3 -> r' z = s' z).
      { intros z LT. eapply OUTSIDE'. simpl. lia. }
      rewrite <- LOW with (z := S k), <- LOW' with (z := S k) by lia.
      eapply PA_primRec_trace_equal with (g := g) (h := h).
      * exact FUNCTIONAL.
      * exact FUNCTIONAL'.
      * intros z LT. rewrite LOW, LOW' by lia. eapply SAME. exact LT.
      * eapply extend_proves; [exact EXTENDS' | exact TRACE].
      * exact TRACE'.
Qed.

(** ** Determinacy *)

Lemma cert_equation_proves (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (p : frm L_arith) (t : trm L_arith) (t' : trm L_arith)
  (CERT : Gamma ⊢ subst_frm s (Con_frm p (Eqn_frm t t')))
  : Gamma ⊢ Eqn_frm (subst_trm s t) (subst_trm s t').
Proof.
  change (Gamma ⊢ Con_frm (subst_frm s p) (Eqn_frm (subst_trm s t) (subst_trm s t'))) in CERT.
  eapply ConjunctionE2. exact CERT.
Qed.

(** Determinacy is proved by recursion on the program, with PA_rec induction
    inside the primitive-recursion branch for the certificate traces. *)
Fixpoint PA_cert_functional (k : nat) (p : MuRec k) {struct p}
  : forall s : subst L_arith, forall s' : subst L_arith, (forall z : ivar, z < k -> s z = s' z) -> FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm s (cert_frm p)) (Imp_frm (subst_frm s' (cert_frm p)) (Eqn_frm (s k) (s' k)))
with certs_functional_proves (k : nat) (m : nat) (gs : MuRecs k m) {struct gs}
  : forall Gamma : ensemble (frm L_arith), forall s : subst L_arith, forall s' : subst L_arith, forall off : nat, forall off' : nat, forall bnd : nat, forall bnd' : nat, FolTheory.ofTheory PA_rec \subseteq Gamma -> (forall z : ivar, z < k -> Gamma ⊢ Eqn_frm (s z) (s' z)) -> Gamma ⊢ subst_frm s (certs_frm gs off bnd) -> Gamma ⊢ subst_frm s' (certs_frm gs off' bnd') -> forall i : nat, i < m -> Gamma ⊢ Eqn_frm (s (off + i)) (s' (off' + i)).
Proof.
  - destruct p as [ | | k i | k m gs h | k g h | k g]; intros s s' SAME.
    + do 2 eapply ImplicationI.
      assert (EQ : E.insert (subst_frm s' (cert_frm MR_succ)) (E.insert (subst_frm s (cert_frm MR_succ)) (FolTheory.ofTheory PA_rec)) ⊢ Eqn_frm (subst_trm s (Var_trm 1)) (subst_trm s (Succ (Var_trm 0)))).
      { eapply cert_equation_proves. eapply proves_insert. eapply proves_insert_hyp. }
      assert (EQ' : E.insert (subst_frm s' (cert_frm MR_succ)) (E.insert (subst_frm s (cert_frm MR_succ)) (FolTheory.ofTheory PA_rec)) ⊢ Eqn_frm (subst_trm s' (Var_trm 1)) (subst_trm s' (Succ (Var_trm 0)))).
      { eapply cert_equation_proves. eapply proves_insert_hyp. }
      rewrite subst_trm_Succ in EQ, EQ'. repeat rewrite subst_trm_Var in EQ, EQ'.
      assert (IN : 0 < 1) by lia. pose proof (SAME 0 IN) as INPUT. rewrite <- INPUT in EQ'.
      eapply proves_transitivity; [exact EQ | ]. eapply proves_symmetry. exact EQ'.
    + do 2 eapply ImplicationI.
      assert (EQ : E.insert (subst_frm s' (cert_frm MR_zero)) (E.insert (subst_frm s (cert_frm MR_zero)) (FolTheory.ofTheory PA_rec)) ⊢ Eqn_frm (subst_trm s (Var_trm 0)) (subst_trm s Zero)).
      { eapply cert_equation_proves. eapply proves_insert. eapply proves_insert_hyp. }
      assert (EQ' : E.insert (subst_frm s' (cert_frm MR_zero)) (E.insert (subst_frm s (cert_frm MR_zero)) (FolTheory.ofTheory PA_rec)) ⊢ Eqn_frm (subst_trm s' (Var_trm 0)) (subst_trm s' Zero)).
      { eapply cert_equation_proves. eapply proves_insert_hyp. }
      rewrite subst_trm_numeral with (n := 0) in EQ, EQ'. rewrite subst_trm_Var in EQ, EQ'.
      eapply proves_transitivity; [exact EQ | ]. eapply proves_symmetry. exact EQ'.
    + do 2 eapply ImplicationI.
      assert (EQ : E.insert (subst_frm s' (cert_frm (MR_proj i))) (E.insert (subst_frm s (cert_frm (MR_proj i))) (FolTheory.ofTheory PA_rec)) ⊢ Eqn_frm (subst_trm s (Var_trm k)) (subst_trm s (Var_trm (Fin.evalFin i)))).
      { eapply cert_equation_proves. eapply proves_insert. eapply proves_insert_hyp. }
      assert (EQ' : E.insert (subst_frm s' (cert_frm (MR_proj i))) (E.insert (subst_frm s (cert_frm (MR_proj i))) (FolTheory.ofTheory PA_rec)) ⊢ Eqn_frm (subst_trm s' (Var_trm k)) (subst_trm s' (Var_trm (Fin.evalFin i)))).
      { eapply cert_equation_proves. eapply proves_insert_hyp. }
      repeat rewrite subst_trm_Var in EQ, EQ'. pose proof (Fin.Fin_evalFin_lt i) as IN. pose proof (SAME _ IN) as INPUT. rewrite <- INPUT in EQ'.
      eapply proves_transitivity; [exact EQ | ]. eapply proves_symmetry. exact EQ'.
    + eapply PA_cert_compose_functional; [ | | exact SAME].
      * eapply PA_cert_functional.
      * eapply certs_functional_proves.
    + eapply PA_cert_primRec_functional; [ | | exact SAME].
      * eapply PA_cert_functional.
      * eapply PA_cert_functional.
    + eapply PA_cert_mu_functional; [ | exact SAME]. eapply PA_cert_functional.
  - destruct gs as [k | k m g gs]; intros Gamma s s' off off' bnd bnd' EXTENDS EQUAL CERT CERT' i LT.
    + lia.
    + eapply PA_certs_cons_functional; try exact EXTENDS; try exact EQUAL; try exact CERT; try exact CERT'; try exact LT.
      * eapply PA_cert_functional.
      * eapply certs_functional_proves.
Qed.

Theorem PA_cert_unique (k : nat) (p : MuRec k) (s : subst L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (subst_frm s (cert_frm p)) (subst_frm s (unique_frm p)).
Proof.
  eapply ImplicationI. change (PA_context [subst_frm s (cert_frm p)] ⊢ subst_frm s (unique_frm p)).
  unfold unique_frm, bounded_All. eapply PA_All_subst_intro. intros t.
  change (PA_context [subst_frm s (cert_frm p)] ⊢ Imp_frm (subst_frm (cons_subst (k + 2) t s) (Lt (Var_trm (k + 2)) (Succ (Var_trm (S k))))) (subst_frm (cons_subst (k + 2) t s) (All_frm (k + 3) (Imp_frm (Lt (Var_trm (k + 3)) (Succ (Var_trm (k + 2)))) (Imp_frm (reloc_frm (cert_frm p) (vars 0 k) (Var_trm (k + 3)) (Var_trm (k + 2))) (Eqn_frm (Var_trm (k + 3)) (Var_trm k))))))).
  eapply ImplicationI.
  change (PA_context [subst_frm (cons_subst (k + 2) t s) (Lt (Var_trm (k + 2)) (Succ (Var_trm (S k)))); subst_frm s (cert_frm p)] ⊢ subst_frm (cons_subst (k + 2) t s) (All_frm (k + 3) (Imp_frm (Lt (Var_trm (k + 3)) (Succ (Var_trm (k + 2)))) (Imp_frm (reloc_frm (cert_frm p) (vars 0 k) (Var_trm (k + 3)) (Var_trm (k + 2))) (Eqn_frm (Var_trm (k + 3)) (Var_trm k)))))).
  eapply PA_All_subst_intro. intros t'. do 2 eapply ImplicationI.
  set (r := cons_subst (k + 3) t' (cons_subst (k + 2) t s)).
  set (ps := [subst_frm r (reloc_frm (cert_frm p) (vars 0 k) (Var_trm (k + 3)) (Var_trm (k + 2))); subst_frm r (Lt (Var_trm (k + 3)) (Succ (Var_trm (k + 2)))); subst_frm (cons_subst (k + 2) t s) (Lt (Var_trm (k + 2)) (Succ (Var_trm (S k)))); subst_frm s (cert_frm p)]).
  change (PA_context ps ⊢ Eqn_frm (subst_trm r (Var_trm (k + 3))) (subst_trm r (Var_trm k))).
  repeat rewrite subst_trm_Var. unfold r. rewrite cons_subst_same. repeat rewrite cons_subst_other by lia. fold r.
  assert (CERT : PA_context ps ⊢ subst_frm (subst_compose (list_subst (vars 0 k ++ [Var_trm (k + 3); Var_trm (k + 2)])) r) (cert_frm p)).
  { rewrite subst_compose_frm_spec. unfold ps. eapply proves_insert_hyp. }
  assert (CERT' : PA_context ps ⊢ subst_frm s (cert_frm p)).
  { unfold ps. do 3 eapply proves_insert. eapply proves_insert_hyp. }
  assert (EQUAL : forall z : ivar, z < k -> PA_context ps ⊢ Eqn_frm (subst_compose (list_subst (vars 0 k ++ [Var_trm (k + 3); Var_trm (k + 2)])) r z) (s z)).
  { intros z LT. unfold subst_compose, list_subst. rewrite app_nth1 by now rewrite length_vars. rewrite nth_vars by exact LT. rewrite Nat.add_0_l, subst_trm_Var.
    unfold r. repeat rewrite cons_subst_other by lia. eapply EquationI.
  }
  pose proof (cert_functional_apply k p (PA_context ps) _ s (PA_cert_functional k p) (PA_context_extends ps) EQUAL CERT CERT') as EQ.
  assert (LEN : length (vars 0 k) = k) by eapply length_vars.
  unfold subst_compose, list_subst in EQ. rewrite app_nth2 in EQ by lia. rewrite LEN, Nat.sub_diag in EQ. simpl nth in EQ.
  rewrite subst_trm_Var in EQ. unfold r in EQ. rewrite cons_subst_same in EQ. exact EQ.
Qed.

(** In PA_rec the bounded uniqueness conjunct is redundant. This equivalence
    concerns the original representation formula, for arbitrary input terms. *)
Theorem PA_repr_cert (k : nat) (p : MuRec k) (s : subst L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Iff_frm (subst_frm s (repr_frm p)) (subst_frm s (Exs_frm (S k) (cert_frm p))).
Proof.
  eapply BiconditionalI.
  - change (PA_context [subst_frm s (repr_frm p)] ⊢ subst_frm s (Exs_frm (S k) (cert_frm p))).
    eapply PA_Exs_subst_case with (s := s) (x := S k) (p := Con_frm (cert_frm p) (unique_frm p)); [eapply proves_insert_hyp | ]. intros t.
    eapply for_Exs_subst_I with (t := t). eapply ConjunctionE1. eapply proves_insert_hyp.
  - change (PA_context [subst_frm s (Exs_frm (S k) (cert_frm p))] ⊢ subst_frm s (repr_frm p)).
    eapply PA_Exs_subst_case with (s := s) (x := S k) (p := cert_frm p); [eapply proves_insert_hyp | ]. intros t.
    unfold repr_frm. eapply for_Exs_subst_I with (t := t). eapply ConjunctionI; [eapply proves_insert_hyp | ].
    eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_cert_unique.
Qed.

(** ** Totality *)

(** A finite sum supplies a common bound for the finitely many witnesses
    of a composition certificate. Its inequalities are proved inside PA_rec. *)
Fixpoint trms_sum (ts : list (trm L_arith)) : trm L_arith :=
  match ts with
  | [] => Zero
  | t :: ts' => Plus t (trms_sum ts')
  end.

Lemma PA_le_add_right (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Le t' (Plus t t').
Proof.
  eapply ImplicationE with (A := Le t' (Plus t' t)).
  - eapply Le_cong; [eapply EquationI | eapply PA_add_comm].
  - eapply PA_le_add.
Qed.

Lemma PA_le_trms_sum (t : trm L_arith) (ts : list (trm L_arith))
  (IN : In t ts)
  : FolTheory.ofTheory PA_rec ⊢ Le t (trms_sum ts).
Proof.
  induction ts as [ | t' ts IH]; simpl in IN |- *; [contradiction IN | ].
  destruct IN as [EQ | IN].
  - subst t'. eapply PA_le_add.
  - eapply ImplicationE; [ | eapply PA_le_add_right].
    eapply ImplicationE; [eapply PA_le_trans | ]. eapply IH. exact IN.
Qed.

Lemma for_bounded_Exs_many_subst_I (Gamma : ensemble (frm L_arith)) (ys : list ivar) (s : subst L_arith) (s' : subst L_arith) (t : trm L_arith) (p : frm L_arith)
  (FRESH : forall y : ivar, In y ys -> is_free_in_trm y t = false)
  (SAME : forall z : ivar, ~ In z ys -> s' z = s z)
  (BOUND : forall y : ivar, In y ys -> Gamma ⊢ Lt (s' y) (subst_trm s t))
  (BODY : Gamma ⊢ subst_frm s' p)
  : Gamma ⊢ subst_frm s (bounded_Exs_many ys t p).
Proof.
  revert s s' FRESH SAME BOUND BODY. induction ys as [ | y ys IH]; intros s s' FRESH SAME BOUND BODY.
  - simpl. replace (subst_frm s p) with (subst_frm s' p); [exact BODY | ].
    eapply equiv_subst_in_frm_implies_subst_frm_same. intros z _. eapply SAME. simpl. tauto.
  - eapply for_bounded_Exs_I with (u := s' y).
    + eapply FRESH. now left.
    + eapply BOUND. now left.
    + eapply IH with (s' := s'); [ | | | exact BODY].
      * intros z IN. eapply FRESH. now right.
      * intros z OUTSIDE. destruct (Nat.eq_dec z y) as [EQ | NE].
        { subst z. symmetry. eapply cons_subst_same. }
        { rewrite cons_subst_other by exact NE. eapply SAME. intros [EQ | IN]; [congruence | contradiction]. }
      * intros z IN. rewrite subst_trm_not_free.
        { eapply BOUND. now right. }
        { eapply FRESH. now left. }
Qed.

(** Totality exposes both an output and the bound of its certificate.
    The continuation may extend the finite assumptions while using them. *)
Lemma PA_cert_total_case (k : nat) (p : MuRec k) (ps : list (frm L_arith)) (s : subst L_arith) (C : frm L_arith)
  (TOTAL : forall r : subst L_arith, FolTheory.ofTheory PA_rec ⊢ subst_frm r (Exs_frm k (Exs_frm (S k) (cert_frm p))))
  (CASE : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall r : subst L_arith, (forall z : ivar, z < k -> r z = s z) -> PA_context ps' ⊢ subst_frm r (cert_frm p) -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := s) (x := k) (p := Exs_frm (S k) (cert_frm p)).
  - eapply extend_proves; [eapply PA_context_extends | eapply TOTAL].
  - intros t. eapply PA_Exs_subst_case with (s := cons_subst k t s) (x := S k) (p := cert_frm p); [eapply proves_insert_hyp | ]. intros t'.
    eapply CASE with (r := cons_subst (S k) t' (cons_subst k t s)); [ | | eapply proves_insert_hyp].
    + intros q IN. simpl. rewrite E.in_insert_iff. right. rewrite E.in_insert_iff. right. exact IN.
    + intros z LT. repeat rewrite cons_subst_other by lia. reflexivity.
Qed.

Lemma PA_cert_succ_total (s : subst L_arith)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm s (Exs_frm 1 (Exs_frm 2 (cert_frm MR_succ))).
Proof.
  eapply for_Exs_subst_I with (t := Succ (s 0)). eapply for_Exs_subst_I with (t := Succ (s 0)).
  eapply ConjunctionI.
  - change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 2 (Succ (s 0)) (cons_subst 1 (Succ (s 0)) s)) (Le (Var_trm 1) (Var_trm 2))).
    unfold Le. rewrite subst_frm_Lt, subst_trm_Succ. repeat rewrite subst_trm_Var.
    repeat first [rewrite cons_subst_same | rewrite cons_subst_other by lia]. eapply PA_le_refl.
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (subst_trm (cons_subst 2 (Succ (s 0)) (cons_subst 1 (Succ (s 0)) s)) (Var_trm 1)) (subst_trm (cons_subst 2 (Succ (s 0)) (cons_subst 1 (Succ (s 0)) s)) (Succ (Var_trm 0)))).
    rewrite subst_trm_Succ. repeat rewrite subst_trm_Var. repeat first [rewrite cons_subst_same | rewrite cons_subst_other by lia]. eapply EquationI.
Qed.

Lemma PA_cert_zero_total (s : subst L_arith)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm s (Exs_frm 0 (Exs_frm 1 (cert_frm MR_zero))).
Proof.
  eapply for_Exs_subst_I with (t := Zero). eapply for_Exs_subst_I with (t := Zero).
  eapply ConjunctionI.
  - change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 1 Zero (cons_subst 0 Zero s)) (Le (Var_trm 0) (Var_trm 1))).
    unfold Le. rewrite subst_frm_Lt, subst_trm_Succ. repeat rewrite subst_trm_Var.
    repeat first [rewrite cons_subst_same | rewrite cons_subst_other by lia]. eapply PA_le_refl.
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (subst_trm (cons_subst 1 Zero (cons_subst 0 Zero s)) (Var_trm 0)) (subst_trm (cons_subst 1 Zero (cons_subst 0 Zero s)) Zero)).
    rewrite subst_trm_numeral with (n := 0). rewrite subst_trm_Var, cons_subst_other by lia. rewrite cons_subst_same. eapply EquationI.
Qed.

Lemma PA_cert_proj_total (k : nat) (i : Fin.t k) (s : subst L_arith)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm s (Exs_frm k (Exs_frm (S k) (cert_frm (MR_proj i)))).
Proof.
  eapply for_Exs_subst_I with (t := s (Fin.evalFin i)). eapply for_Exs_subst_I with (t := s (Fin.evalFin i)).
  pose proof (Fin.Fin_evalFin_lt i) as IN. eapply ConjunctionI.
  - change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst (S k) (s (Fin.evalFin i)) (cons_subst k (s (Fin.evalFin i)) s)) (Le (Var_trm k) (Var_trm (S k)))).
    unfold Le. rewrite subst_frm_Lt, subst_trm_Succ. repeat rewrite subst_trm_Var.
    repeat first [rewrite cons_subst_same | rewrite cons_subst_other by lia]. eapply PA_le_refl.
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (subst_trm (cons_subst (S k) (s (Fin.evalFin i)) (cons_subst k (s (Fin.evalFin i)) s)) (Var_trm k)) (subst_trm (cons_subst (S k) (s (Fin.evalFin i)) (cons_subst k (s (Fin.evalFin i)) s)) (Var_trm (Fin.evalFin i)))).
    repeat rewrite subst_trm_Var. repeat first [rewrite cons_subst_same | rewrite cons_subst_other by lia]. eapply EquationI.
Qed.

Lemma cert_compose_body_fresh (k : nat) (m : nat) (gs : MuRecs k m) (h : MuRec m)
  : is_free_in_frm (S k) (Con_frm (certs_frm gs (k + 2) (k + 2 + m)) (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))) = false.
Proof.
  change (is_free_in_frm (S k) (certs_frm gs (k + 2) (k + 2 + m)) || is_free_in_frm (S k) (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m))) = false).
  rewrite orb_false_iff. split.
  - eapply certs_frm_fresh; lia.
  - eapply reloc_frm_fresh.
    + intros z LT. eapply cert_frm_fresh. exact LT.
    + eapply length_vars.
    + intros t IN. rewrite in_app_iff in IN. destruct IN as [IN | [EQ | [EQ | IN]]].
      * eapply vars_fresh; [ | exact IN]. lia.
      * subst t. eapply is_free_in_trm_Var'. lia.
      * subst t. eapply is_free_in_trm_Var'. lia.
      * contradiction IN.
Qed.

Lemma PA_cert_compose_intro (k : nat) (m : nat) (gs : MuRecs k m) (h : MuRec m) (Gamma : ensemble (frm L_arith)) (s : subst L_arith) (r : subst L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (SAME : forall z : ivar, ~ In z (seq (k + 2) (2 * m + 1)) -> r z = s z)
  (CERTS : Gamma ⊢ subst_frm r (certs_frm gs (k + 2) (k + 2 + m)))
  (CERT : Gamma ⊢ subst_frm r (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m))))
  : Gamma ⊢ subst_frm s (Exs_frm (S k) (cert_frm (MR_compose gs h))).
Proof.
  set (ys := seq (k + 2) (2 * m + 1)). set (b := Plus (s k) (trms_sum (map r ys))).
  eapply for_Exs_subst_I with (t := b). eapply ConjunctionI.
  - change (Gamma ⊢ subst_frm (cons_subst (S k) b s) (Le (Var_trm k) (Var_trm (S k)))).
    unfold Le. rewrite subst_frm_Lt, subst_trm_Succ. repeat rewrite subst_trm_Var.
    rewrite cons_subst_other by lia. rewrite cons_subst_same. unfold b. eapply extend_proves; [exact EXTENDS | eapply PA_le_add].
  - eapply for_bounded_Exs_many_subst_I with (s' := cons_subst (S k) b r).
    + intros y IN. eapply is_free_in_trm_Succ_Var. rewrite in_seq in IN. lia.
    + intros z OUTSIDE. destruct (Nat.eq_dec z (S k)) as [EQ | NE].
      * subst z. repeat rewrite cons_subst_same. reflexivity.
      * repeat rewrite cons_subst_other by exact NE. eapply SAME. exact OUTSIDE.
    + intros y IN. rewrite subst_trm_Succ, subst_trm_Var, cons_subst_same.
      assert (NE : y <> S k).
      { rewrite in_seq in IN. lia. }
      rewrite cons_subst_other by exact NE. unfold b.
      eapply ImplicationE.
      * eapply ImplicationE.
        { eapply extend_proves; [exact EXTENDS | eapply PA_le_trans]. }
        { eapply extend_proves; [exact EXTENDS | ]. eapply PA_le_trms_sum. eapply in_map. exact IN. }
      * eapply extend_proves; [exact EXTENDS | eapply PA_le_add_right].
    + set (B := Con_frm (certs_frm gs (k + 2) (k + 2 + m)) (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))).
      assert (EQ : subst_frm (cons_subst (S k) b r) B = subst_frm r B).
      { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
        destruct (Nat.eq_dec z (S k)) as [EQ | NE].
        - subst z. unfold B in FREE. rewrite cert_compose_body_fresh in FREE. discriminate FREE.
        - eapply cons_subst_other. exact NE.
      }
      change (Gamma ⊢ subst_frm (cons_subst (S k) b r) B). rewrite EQ. unfold B. eapply ConjunctionI; [exact CERTS | exact CERT].
Qed.

Lemma PA_certs_cons_total_case (k : nat) (m : nat) (g : MuRec k) (gs : MuRecs k m) (ps : list (frm L_arith)) (s : subst L_arith) (off : nat) (bnd : nat) (C : frm L_arith)
  (TOTAL : forall r : subst L_arith, FolTheory.ofTheory PA_rec ⊢ subst_frm r (Exs_frm k (Exs_frm (S k) (cert_frm g))))
  (TOTALS : forall ps' : list (frm L_arith), forall r : subst L_arith, forall off' : nat, forall bnd' : nat, forall C' : frm L_arith, k <= off' -> off' + m <= bnd' -> PA_subst_case ps' (seq off' m ++ seq bnd' m) r (certs_frm gs off' bnd') C' -> PA_context ps' ⊢ C')
  (BEFORE : k <= off)
  (SEPARATE : off + S m <= bnd)
  (CASE : PA_subst_case ps (seq off (S m) ++ seq bnd (S m)) s (certs_frm (MRs_cons g gs) off bnd) C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_cert_total_case with (p := g) (s := s); [exact TOTAL | ]. intros ps' EXTENDS r INPUTS CERT.
  set (s' := cons_subst off (r k) (cons_subst bnd (r (S k)) s)).
  eapply TOTALS with (r := s') (off' := S off) (bnd' := S bnd); [lia | lia | ].
  intros ps'' EXTENDS' r' OUTSIDE CERTS.
  assert (INPUTS' : forall z : ivar, z < k -> r z = subst_trm r' (nth z (vars 0 k) Zero)).
  { intros z LT. rewrite nth_vars by exact LT. rewrite Nat.add_0_l, subst_trm_Var. rewrite OUTSIDE.
    - unfold s'. repeat rewrite cons_subst_other by lia. eapply INPUTS. exact LT.
    - rewrite in_app_iff, in_seq, in_seq. lia.
  }
  assert (OUTPUT : r k = subst_trm r' (Var_trm off)).
  { rewrite subst_trm_Var, OUTSIDE.
    - unfold s'. rewrite cons_subst_same. reflexivity.
    - rewrite in_app_iff, in_seq, in_seq. lia.
  }
  assert (BOUND : r (S k) = subst_trm r' (Var_trm bnd)).
  { rewrite subst_trm_Var, OUTSIDE.
    - unfold s'. rewrite cons_subst_other by lia. rewrite cons_subst_same. reflexivity.
    - rewrite in_app_iff, in_seq, in_seq. lia.
  }
  assert (HEAD : PA_context ps'' ⊢ subst_frm r' (reloc_frm (cert_frm g) (vars 0 k) (Var_trm off) (Var_trm bnd))).
  { pose proof (length_vars 0 k) as LEN. pose proof (cert_reloc_subst_eq k g r r' _ _ _ LEN INPUTS' OUTPUT BOUND) as EQ.
    rewrite <- EQ. eapply extend_proves; [exact EXTENDS' | exact CERT].
  }
  eapply CASE with (r := r').
  - intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
  - intros z OUTSIDE'. rewrite OUTSIDE.
    + unfold s'. rewrite cons_subst_other.
      * rewrite cons_subst_other; [reflexivity | ]. rewrite in_app_iff, in_seq, in_seq in OUTSIDE'. lia.
      * rewrite in_app_iff, in_seq, in_seq in OUTSIDE'. lia.
    + rewrite in_app_iff, in_seq, in_seq in OUTSIDE' |- *. lia.
  - eapply ConjunctionI; [exact HEAD | exact CERTS].
Qed.

Lemma PA_cert_compose_total (k : nat) (m : nat) (gs : MuRecs k m) (h : MuRec m) (s : subst L_arith)
  (TOTAL : forall r : subst L_arith, FolTheory.ofTheory PA_rec ⊢ subst_frm r (Exs_frm m (Exs_frm (S m) (cert_frm h))))
  (TOTALS : forall ps : list (frm L_arith), forall r : subst L_arith, forall off : nat, forall bnd : nat, forall C : frm L_arith, k <= off -> off + m <= bnd -> PA_subst_case ps (seq off m ++ seq bnd m) r (certs_frm gs off bnd) C -> PA_context ps ⊢ C)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm s (Exs_frm k (Exs_frm (S k) (cert_frm (MR_compose gs h)))).
Proof.
  change (PA_context [] ⊢ subst_frm s (Exs_frm k (Exs_frm (S k) (cert_frm (MR_compose gs h))))).
  eapply TOTALS with (r := s) (off := k + 2) (bnd := k + 2 + m); [lia | lia | ].
  intros ps EXTENDS r OUTSIDE CERTS.
  eapply PA_cert_total_case with (p := h) (s := fun z : ivar => r (k + 2 + z)); [exact TOTAL | ].
  intros ps' EXTENDS' r' INPUTS CERT.
  set (r'' := cons_subst (k + 2 + 2 * m) (r' (S m)) (cons_subst k (r' m) r)).
  assert (CERTS' : PA_context ps' ⊢ subst_frm r'' (certs_frm gs (k + 2) (k + 2 + m))).
  { assert (EQ : subst_frm r'' (certs_frm gs (k + 2) (k + 2 + m)) = subst_frm r (certs_frm gs (k + 2) (k + 2 + m))).
    { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. unfold r''.
      assert (FRESH : is_free_in_frm k (certs_frm gs (k + 2) (k + 2 + m)) = false).
      { eapply certs_frm_fresh; lia. }
      assert (FRESH' : is_free_in_frm (k + 2 + 2 * m) (certs_frm gs (k + 2) (k + 2 + m)) = false).
      { eapply certs_frm_fresh; lia. }
      repeat rewrite cons_subst_other; congruence.
    }
    rewrite EQ. eapply extend_proves; [exact EXTENDS' | exact CERTS].
  }
  assert (CERT' : PA_context ps' ⊢ subst_frm r'' (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))).
  { assert (EQ : subst_frm r' (cert_frm h) = subst_frm r'' (reloc_frm (cert_frm h) (vars (k + 2) m) (Var_trm k) (Var_trm (k + 2 + 2 * m)))).
    { eapply cert_reloc_subst_eq.
      - eapply length_vars.
      - intros z LT. rewrite nth_vars by exact LT. rewrite subst_trm_Var. unfold r''. repeat rewrite cons_subst_other by lia. eapply INPUTS. exact LT.
      - rewrite subst_trm_Var. unfold r''. rewrite cons_subst_other by lia. rewrite cons_subst_same. reflexivity.
      - rewrite subst_trm_Var. unfold r''. rewrite cons_subst_same. reflexivity.
    }
    rewrite <- EQ. exact CERT.
  }
  eapply for_Exs_subst_I with (t := r' m). eapply PA_cert_compose_intro with (r := r''); [eapply PA_context_extends | | exact CERTS' | exact CERT'].
  intros z OUTSIDE'. unfold r''. rewrite cons_subst_other.
  - destruct (Nat.eq_dec z k) as [EQ | NE].
    + subst z. repeat rewrite cons_subst_same. reflexivity.
    + repeat rewrite cons_subst_other by exact NE. eapply OUTSIDE. rewrite in_seq in OUTSIDE'. rewrite in_app_iff, in_seq, in_seq. lia.
  - rewrite in_seq in OUTSIDE'. lia.
Qed.

Lemma PA_bounded_Exs_as_Exs (x : ivar) (t : trm L_arith) (p : frm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (bounded_Exs x t p) (Exs_frm x (Con_frm (Lt (Var_trm x) t) p)).
Proof.
  eapply ImplicationI. eapply bounded_Exs_E_self with (x := x) (t := t) (p := p).
  - intros q IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
    + subst q. unfold bounded_Exs. simpl. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
    + eapply GodelRosser.ofTheory_closed. exact IN.
  - eapply Exs_bound_closed.
  - eapply proves_insert_hyp.
  - eapply ExistentialI_self. eapply ConjunctionI.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
Qed.

Lemma PA_bounded_Exs_subst_case_bound (ps : list (frm L_arith)) (s : subst L_arith) (x : ivar) (t : trm L_arith) (p : frm L_arith) (C : frm L_arith)
  (FRESH : is_free_in_trm x t = false)
  (PROVE : PA_context ps ⊢ subst_frm s (bounded_Exs x t p))
  (CASE : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall u : trm L_arith, PA_context ps' ⊢ Lt u (subst_trm s t) -> PA_context ps' ⊢ subst_frm (cons_subst x u s) p -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_Exs_subst_case with (s := s) (x := x) (p := Con_frm (Lt (Var_trm x) t) p).
  - eapply ImplicationE; [ | exact PROVE]. eapply extend_proves; [eapply PA_context_extends | ].
    change (FolTheory.ofTheory PA_rec ⊢ subst_frm s (Imp_frm (bounded_Exs x t p) (Exs_frm x (Con_frm (Lt (Var_trm x) t) p)))).
    eapply PA_substitutivity. eapply PA_bounded_Exs_as_Exs.
  - intros u. eapply CASE with (u := u).
    + intros q IN. simpl. rewrite E.in_insert_iff. right. exact IN.
    + assert (BOUND : PA_context (subst_frm (cons_subst x u s) (Con_frm (Lt (Var_trm x) t) p) :: ps) ⊢ subst_frm (cons_subst x u s) (Lt (Var_trm x) t)).
      { eapply ConjunctionE1. eapply proves_insert_hyp. }
      rewrite subst_frm_Lt, subst_trm_Var, cons_subst_same in BOUND. rewrite subst_trm_not_free in BOUND by exact FRESH. exact BOUND.
    + eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Lemma PA_bounded_Exs_many_subst_case_bound (ys : list ivar) (ps : list (frm L_arith)) (s : subst L_arith) (t : trm L_arith) (p : frm L_arith) (C : frm L_arith)
  (FRESH : forall y : ivar, In y ys -> is_free_in_trm y t = false)
  (PROVE : PA_context ps ⊢ subst_frm s (bounded_Exs_many ys t p))
  (CASE : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall r : subst L_arith, (forall z : ivar, ~ In z ys -> r z = s z) -> (forall y : ivar, In y ys -> PA_context ps' ⊢ Lt (r y) (subst_trm s t)) -> PA_context ps' ⊢ subst_frm r p -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  revert ps s FRESH PROVE CASE. induction ys as [ | y ys IH]; intros ps s FRESH PROVE CASE.
  - eapply CASE with (ps' := ps) (r := s); try exact PROVE.
    + intros q IN. exact IN.
    + intros z _. reflexivity.
    + intros z IN. contradiction IN.
  - eapply PA_bounded_Exs_subst_case_bound with (s := s) (x := y) (t := t) (p := bounded_Exs_many ys t p).
    + eapply FRESH. now left.
    + exact PROVE.
    + intros ps' EXTENDS u BOUND BODY. eapply IH with (s := cons_subst y u s).
      * intros z IN. eapply FRESH. now right.
      * exact BODY.
      * intros ps'' EXTENDS' r OUTSIDE BOUNDS CERT. eapply CASE with (ps' := ps'') (r := r); [ | | | exact CERT].
        { intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
        { intros z OUTSIDE'. rewrite OUTSIDE.
          - eapply cons_subst_other. intros EQ. subst z. eapply OUTSIDE'. now left.
          - simpl in OUTSIDE'. tauto.
        }
        { intros z IN. destruct (in_dec Nat.eq_dec z ys) as [IN' | OUTSIDE'].
          - assert (FRESH' : is_free_in_trm y t = false).
            { eapply FRESH. now left. }
            rewrite <- subst_trm_not_free with (y := y) (u := u) by exact FRESH'. eapply BOUNDS. exact IN'.
          - assert (EQ : z = y).
            { destruct IN as [EQ | IN]; [congruence | contradiction]. }
            subst z. rewrite OUTSIDE by exact OUTSIDE'. rewrite cons_subst_same.
            eapply extend_proves; [exact EXTENDS' | exact BOUND].
        }
Qed.

(** ** Recursion *)

Lemma PA_beta_at_zero (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ beta_at t t Zero t.
Proof.
  eapply PA_beta_at_intro with (q := Zero).
  - eapply ImplicationE with (A := Lt t (Succ t)).
    + eapply Lt_cong; [eapply EquationI | ]. eapply Succ_cong. eapply proves_symmetry.
      eapply extend_proves; [eapply PA_context_extends | eapply PA_one_mul].
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
  - eapply extend_proves; [eapply PA_context_extends | pa_ring].
Qed.

(** The initial certificate stores its output as both beta parameters.
    Its original bound already bounds these witnesses, so no larger bound
    is required in the zero case. *)
Theorem PA_cert_primRec_zero (k : nat) (g : MuRec k) (h : MuRec (S (S k))) (ps : list (frm L_arith)) (s : subst L_arith) (s' : subst L_arith)
  (INPUTS : forall z : ivar, z < k -> s z = s' (1 + z))
  (OUTPUT : s k = s' (S k))
  (BOUND : s (S k) = s' (S (S k)))
  (ZERO : s' 0 = Zero)
  (CERT : PA_context ps ⊢ subst_frm s (cert_frm g))
  : PA_context ps ⊢ subst_frm s' (cert_frm (MR_primRec g h)).
Proof.
  set (y := s' (S k)). set (b := s' (S (S k))).
  assert (LE : PA_context ps ⊢ Le y b).
  { unfold y, b. rewrite <- OUTPUT, <- BOUND. eapply cert_frm_bound_proves. exact CERT. }
  set (r := cons_subst (k + 4) y (cons_subst (k + 3) y s')).
  assert (LOW : forall z : ivar, z < k + 3 -> r z = s' z).
  { intros z LT. unfold r. repeat rewrite cons_subst_other by lia. reflexivity. }
  assert (ALPHA : r (k + 3) = y).
  { unfold r. rewrite cons_subst_other by lia. eapply cons_subst_same. }
  assert (BETA : r (k + 4) = y).
  { unfold r. eapply cons_subst_same. }
  eapply ConjunctionI; [exact LE | ].
  change (PA_context ps ⊢ subst_frm s' (bounded_Exs_many [k + 3; k + 4] (Succ (Var_trm (S (S k)))) (primRec_trace k g h))).
  eapply for_bounded_Exs_many_subst_I with (s' := r).
  - intros z IN. simpl in IN. eapply is_free_in_trm_Succ_Var. lia.
  - intros z OUTSIDE. unfold r. rewrite cons_subst_other.
    + rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst z. eapply OUTSIDE. now left.
    + intros EQ. subst z. eapply OUTSIDE. now right; left.
  - intros z IN. rewrite subst_trm_Succ, subst_trm_Var. simpl in IN. destruct IN as [EQ | [EQ | IN]].
    + subst z. rewrite ALPHA. exact LE.
    + subst z. rewrite BETA. exact LE.
    + contradiction IN.
  - unfold primRec_trace. eapply ConjunctionI.
    + eapply ConjunctionI.
      * unfold primRec_init. set (r' := cons_subst (k + 7) y (cons_subst (k + 6) b r)).
        assert (LOW' : forall z : ivar, z < k + 6 -> r' z = r z).
        { intros z LT. unfold r'. repeat rewrite cons_subst_other by lia. reflexivity. }
        assert (VALUE : r' (k + 7) = y).
        { unfold r'. eapply cons_subst_same. }
        assert (BOUND' : r' (k + 6) = b).
        { unfold r'. rewrite cons_subst_other by lia. eapply cons_subst_same. }
        eapply for_bounded_Exs_many_subst_I with (s' := r').
        { intros z IN. simpl in IN. eapply is_free_in_trm_Succ_Var. lia. }
        { intros z OUTSIDE. unfold r'. rewrite cons_subst_other.
          - rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst z. eapply OUTSIDE. now left.
          - intros EQ. subst z. eapply OUTSIDE. now right; left.
        }
        { intros z IN. rewrite subst_trm_Succ, subst_trm_Var, LOW by lia. simpl in IN. destruct IN as [EQ | [EQ | IN]].
          - subst z. rewrite BOUND'. eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
          - subst z. rewrite VALUE. exact LE.
          - contradiction IN.
        }
        { unfold primRec_init_body. eapply ConjunctionI.
          - eapply PA_beta_at_subst.
            + eapply is_free_in_trm_Var'. lia.
            + eapply is_free_in_trm_Var'. lia.
            + eapply is_free_in_trm_Zero.
            + eapply is_free_in_trm_Var'. lia.
            + rewrite !subst_trm_Var, subst_trm_numeral with (n := 0).
              rewrite LOW' with (z := k + 3), LOW' with (z := k + 4), ALPHA, BETA, VALUE by lia. eapply PA_beta_at_zero.
          - change (PA_context ps ⊢ subst_frm r' (reloc_frm (cert_frm g) (vars 1 k) (Var_trm (k + 7)) (Var_trm (k + 6)))).
            replace (subst_frm r' (reloc_frm (cert_frm g) (vars 1 k) (Var_trm (k + 7)) (Var_trm (k + 6)))) with (subst_frm s (cert_frm g)); [exact CERT | ].
            eapply cert_reloc_subst_eq.
            + eapply length_vars.
            + intros z LT. rewrite nth_vars by exact LT. rewrite subst_trm_Var. rewrite LOW', LOW by lia. eapply INPUTS. exact LT.
            + rewrite subst_trm_Var, VALUE. exact OUTPUT.
            + rewrite subst_trm_Var, BOUND'. exact BOUND.
        }
      * unfold bounded_All. eapply PA_All_subst_intro. intros i. eapply ImplicationI. eapply ContradictionE.
        assert (LT : E.insert (subst_frm (cons_subst (k + 5) i r) (Lt (Var_trm (k + 5)) (Var_trm 0))) (PA_context ps) ⊢ Lt i Zero).
        { replace (Lt i Zero) with (subst_frm (cons_subst (k + 5) i r) (Lt (Var_trm (k + 5)) (Var_trm 0))); [eapply proves_insert_hyp | ].
          rewrite subst_frm_Lt, !subst_trm_Var, cons_subst_same, cons_subst_other by lia. rewrite LOW by lia. rewrite ZERO. reflexivity.
        }
        eapply ContradictionI; [exact LT | ]. eapply proves_insert. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q7_inst.
    + eapply PA_beta_at_subst.
      * eapply is_free_in_trm_Var'. lia.
      * eapply is_free_in_trm_Var'. lia.
      * eapply is_free_in_trm_Var'. lia.
      * eapply is_free_in_trm_Var'. lia.
      * rewrite !subst_trm_Var, ALPHA, BETA. rewrite LOW with (z := 0), LOW with (z := S k) by lia. rewrite ZERO. eapply PA_beta_at_zero.
Qed.

Lemma cert_reloc_subst_same (k : nat) (p : MuRec k) (s : subst L_arith) (s' : subst L_arith) (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (out : trm L_arith) (out' : trm L_arith) (bnd : trm L_arith) (bnd' : trm L_arith)
  (LEN : length ins = k)
  (LEN' : length ins' = k)
  (INPUTS : forall z : ivar, z < k -> subst_trm s (nth z ins Zero) = subst_trm s' (nth z ins' Zero))
  (OUTPUT : subst_trm s out = subst_trm s' out')
  (BOUND : subst_trm s bnd = subst_trm s' bnd')
  : subst_frm s (reloc_frm (cert_frm p) ins out bnd) = subst_frm s' (reloc_frm (cert_frm p) ins' out' bnd').
Proof.
  unfold reloc_frm at 1. rewrite <- subst_compose_frm_spec. eapply cert_reloc_subst_eq; [exact LEN' | | | ].
  - intros z LT. unfold subst_compose, list_subst. rewrite app_nth1 by lia.
    replace (nth z ins (Var_trm z)) with (nth z ins Zero).
    + eapply INPUTS. exact LT.
    + eapply nth_indep. lia.
  - unfold subst_compose, list_subst. rewrite app_nth2 by lia. rewrite LEN, Nat.sub_diag. exact OUTPUT.
  - unfold subst_compose, list_subst. rewrite app_nth2 by lia. rewrite LEN. replace (S k - k) with 1 by lia. exact BOUND.
Qed.

Lemma PA_bounded_All_successor_intro (ps : list (frm L_arith)) (s : subst L_arith) (x : ivar) (t : trm L_arith) (p : frm L_arith) (n : trm L_arith)
  (FRESH : is_free_in_trm x t = false)
  (BOUND : subst_trm s t = Succ n)
  (PREFIX : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall i : trm L_arith, PA_context ps' ⊢ Lt i n -> PA_context ps' ⊢ subst_frm (cons_subst x i s) p)
  (LAST : PA_context ps ⊢ subst_frm (cons_subst x n s) p)
  : PA_context ps ⊢ subst_frm s (bounded_All x t p).
Proof.
  unfold bounded_All. eapply PA_All_subst_intro. intros i.
  rewrite subst_frm_Imp, subst_frm_Lt, subst_trm_Var, cons_subst_same.
  rewrite subst_trm_cons_fresh by exact FRESH. rewrite BOUND. eapply ImplicationI.
  eapply DisjunctionE with (A := Lt i n) (B := Eqn_frm i n).
  - eapply BiconditionalE1.
    + eapply proves_insert. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q8_inst.
    + eapply proves_insert_hyp.
  - change (PA_context (Lt i n :: Lt i (Succ n) :: ps) ⊢ subst_frm (cons_subst x i s) p).
    eapply PREFIX.
    + intros q IN. simpl. do 2 (rewrite E.in_insert_iff; right). exact IN.
    + eapply proves_insert_hyp.
  - eapply ImplicationE with (A := subst_frm (cons_subst x n s) p).
    + eapply proves_cons_subst_eqn. eapply proves_symmetry. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact LAST.
Qed.

Lemma PA_primRec_init_transport (k : nat) (g : MuRec k) (ps : list (frm L_arith)) (s : subst L_arith) (s' : subst L_arith) (n : trm L_arith)
  (INPUTS : forall z : ivar, z < k -> s (1 + z) = s' (1 + z))
  (BOUND : PA_context ps ⊢ Le (s (S (S k))) (s' (S (S k))))
  (PREFIX : PA_context ps ⊢ beta_prefix (Succ n) (s (k + 3)) (s (k + 4)) (s' (k + 4)) (s' (k + 3)))
  (INIT : PA_context ps ⊢ subst_frm s (primRec_init k g))
  : PA_context ps ⊢ subst_frm s' (primRec_init k g).
Proof.
  eapply PA_bounded_Exs_many_subst_case_bound with (ys := [k + 6; k + 7]) (s := s) (t := Succ (Var_trm (S (S k)))) (p := primRec_init_body k g).
  - intros z IN. simpl in IN. eapply is_free_in_trm_Succ_Var. lia.
  - exact INIT.
  - intros ps' EXTENDS r OUTSIDE BOUNDS BODY.
    assert (LOW : forall z : ivar, z < k + 6 -> r z = s z).
    { intros z LT. eapply OUTSIDE. simpl. lia. }
    set (r' := cons_subst (k + 7) (r (k + 7)) (cons_subst (k + 6) (r (k + 6)) s')).
    assert (LOW' : forall z : ivar, z < k + 6 -> r' z = s' z).
    { intros z LT. unfold r'. repeat rewrite cons_subst_other by lia. reflexivity. }
    assert (SAME : forall z : ivar, In z [k + 6; k + 7] -> r' z = r z).
    { intros z IN. simpl in IN. destruct IN as [EQ | [EQ | IN]].
      - subst z. unfold r'. rewrite cons_subst_other by lia. eapply cons_subst_same.
      - subst z. unfold r'. eapply cons_subst_same.
      - contradiction IN.
    }
    unfold primRec_init. eapply for_bounded_Exs_many_subst_I with (s' := r').
    + intros z IN. simpl in IN. eapply is_free_in_trm_Succ_Var. lia.
    + intros z OUTSIDE'. unfold r'. rewrite cons_subst_other.
      * rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst z. eapply OUTSIDE'. now left.
      * intros EQ. subst z. eapply OUTSIDE'. now right; left.
    + intros z IN. rewrite SAME by exact IN. rewrite subst_trm_Succ, subst_trm_Var.
      eapply ImplicationE with (A := Le (s (S (S k))) (s' (S (S k)))).
      * eapply ImplicationE with (A := Le (r z) (s (S (S k)))).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_le_trans]. }
        { eapply BOUNDS. exact IN. }
      * eapply extend_proves; [exact EXTENDS | exact BOUND].
    + unfold primRec_init_body. eapply ConjunctionI.
      * eapply PA_beta_at_subst.
        { eapply is_free_in_trm_Var'. lia. }
        { eapply is_free_in_trm_Var'. lia. }
        { eapply is_free_in_trm_Zero. }
        { eapply is_free_in_trm_Var'. lia. }
        { rewrite !subst_trm_Var, subst_trm_numeral with (n := 0).
          rewrite LOW' with (z := k + 3), LOW' with (z := k + 4) by lia.
          assert (IN : In (k + 7) [k + 6; k + 7]) by now right; left.
          rewrite SAME by exact IN. eapply PA_beta_prefix_elim.
          - eapply extend_proves; [exact EXTENDS | exact PREFIX].
          - eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_le].
          - rewrite <- LOW with (z := k + 3), <- LOW with (z := k + 4) by lia.
            change (PA_context ps' ⊢ beta_at (subst_trm r (Var_trm (k + 3))) (subst_trm r (Var_trm (k + 4))) (subst_trm r Zero) (subst_trm r (Var_trm (k + 7)))).
            eapply PA_beta_subst_at with (q := k + 9).
            + eapply is_free_in_trm_Var'. lia.
            + eapply is_free_in_trm_Var'. lia.
            + eapply is_free_in_trm_Zero.
            + eapply is_free_in_trm_Var'. lia.
            + eapply ConjunctionE1. exact BODY.
        }
      * change (PA_context ps' ⊢ subst_frm r' (reloc_frm (cert_frm g) (vars 1 k) (Var_trm (k + 7)) (Var_trm (k + 6)))).
        rewrite <- cert_reloc_subst_same with (s := r) (ins := vars 1 k) (out := Var_trm (k + 7)) (bnd := Var_trm (k + 6)).
        { eapply ConjunctionE2. exact BODY. }
        { eapply length_vars. }
        { eapply length_vars. }
        { intros z LT. rewrite nth_vars by exact LT. rewrite subst_trm_Var, subst_trm_Var, LOW, LOW' by lia. eapply INPUTS. exact LT. }
        { rewrite subst_trm_Var, subst_trm_Var. symmetry. eapply SAME. now right; left. }
        { rewrite subst_trm_Var, subst_trm_Var. symmetry. eapply SAME. now left. }
Qed.

Lemma PA_trace_beta_transport (ps : list (frm L_arith)) (q : ivar) (a : trm L_arith) (b : trm L_arith) (i : trm L_arith) (v : trm L_arith) (s : subst L_arith) (s' : subst L_arith) (n : trm L_arith)
  (FA : is_free_in_trm q a = false)
  (FB : is_free_in_trm q b = false)
  (FI : is_free_in_trm q i = false)
  (FV : is_free_in_trm q v = false)
  (INDEX : subst_trm s i = subst_trm s' i)
  (VALUE : subst_trm s v = subst_trm s' v)
  (PREFIX : PA_context ps ⊢ beta_prefix n (subst_trm s a) (subst_trm s b) (subst_trm s' b) (subst_trm s' a))
  (BOUND : PA_context ps ⊢ Lt (subst_trm s i) n)
  (BETA : PA_context ps ⊢ subst_frm s (beta_frm q a b i v))
  : PA_context ps ⊢ subst_frm s' (beta_frm q a b i v).
Proof.
  eapply PA_beta_at_subst; [exact FA | exact FB | exact FI | exact FV | ].
  rewrite <- INDEX, <- VALUE. eapply PA_beta_prefix_elim; [exact PREFIX | exact BOUND | ].
  eapply PA_beta_subst_at; [exact FA | exact FB | exact FI | exact FV | exact BETA].
Qed.

Lemma PA_primRec_step_transport (k : nat) (h : MuRec (S (S k))) (ps : list (frm L_arith)) (s : subst L_arith) (s' : subst L_arith) (n : trm L_arith)
  (INPUTS : forall z : ivar, z < k -> s (1 + z) = s' (1 + z))
  (INDEX : s (k + 5) = s' (k + 5))
  (INDEX_BOUND : PA_context ps ⊢ Lt (s (k + 5)) n)
  (BOUND : PA_context ps ⊢ Le (s (S (S k))) (s' (S (S k))))
  (PREFIX : PA_context ps ⊢ beta_prefix (Succ n) (s (k + 3)) (s (k + 4)) (s' (k + 4)) (s' (k + 3)))
  (STEP : PA_context ps ⊢ subst_frm s (primRec_step k h))
  : PA_context ps ⊢ subst_frm s' (primRec_step k h).
Proof.
  eapply PA_bounded_Exs_many_subst_case_bound with (ys := [k + 6; k + 7; k + 8]) (s := s) (t := Succ (Var_trm (S (S k)))) (p := primRec_step_body k h).
  - intros z IN. simpl in IN. eapply is_free_in_trm_Succ_Var. lia.
  - exact STEP.
  - intros ps' EXTENDS r OUTSIDE BOUNDS BODY.
    assert (LOW : forall z : ivar, z < k + 6 -> r z = s z).
    { intros z LT. eapply OUTSIDE. simpl. lia. }
    set (r' := cons_subst (k + 8) (r (k + 8)) (cons_subst (k + 7) (r (k + 7)) (cons_subst (k + 6) (r (k + 6)) s'))).
    assert (LOW' : forall z : ivar, z < k + 6 -> r' z = s' z).
    { intros z LT. unfold r'. repeat rewrite cons_subst_other by lia. reflexivity. }
    assert (SAME : forall z : ivar, In z [k + 6; k + 7; k + 8] -> r' z = r z).
    { intros z IN. simpl in IN. destruct IN as [EQ | [EQ | [EQ | IN]]].
      - subst z. unfold r'. repeat rewrite cons_subst_other by lia. eapply cons_subst_same.
      - subst z. unfold r'. rewrite cons_subst_other by lia. eapply cons_subst_same.
      - subst z. unfold r'. eapply cons_subst_same.
      - contradiction IN.
    }
    assert (PREFIX' : PA_context ps' ⊢ beta_prefix (Succ n) (r (k + 3)) (r (k + 4)) (r' (k + 4)) (r' (k + 3))).
    { rewrite LOW with (z := k + 3), LOW with (z := k + 4), LOW' with (z := k + 3), LOW' with (z := k + 4) by lia.
      eapply extend_proves; [exact EXTENDS | exact PREFIX].
    }
    unfold primRec_step. eapply for_bounded_Exs_many_subst_I with (s' := r').
    + intros z IN. simpl in IN. eapply is_free_in_trm_Succ_Var. lia.
    + intros z OUTSIDE'. unfold r'. rewrite cons_subst_other.
      * rewrite cons_subst_other.
        { rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst z. eapply OUTSIDE'. now left. }
        { intros EQ. subst z. eapply OUTSIDE'. now right; left. }
      * intros EQ. subst z. eapply OUTSIDE'. now right; right; left.
    + intros z IN. rewrite SAME by exact IN. rewrite subst_trm_Succ, subst_trm_Var.
      eapply ImplicationE with (A := Le (s (S (S k))) (s' (S (S k)))).
      * eapply ImplicationE with (A := Le (r z) (s (S (S k)))).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_le_trans]. }
        { eapply BOUNDS. exact IN. }
      * eapply extend_proves; [exact EXTENDS | exact BOUND].
    + unfold primRec_step_body. eapply ConjunctionI.
      * eapply ConjunctionI.
        { eapply PA_trace_beta_transport with (s := r) (n := Succ n).
          - eapply is_free_in_trm_Var'. lia.
          - eapply is_free_in_trm_Var'. lia.
          - eapply is_free_in_trm_Var'. lia.
          - eapply is_free_in_trm_Var'. lia.
          - rewrite subst_trm_Var, subst_trm_Var, LOW, LOW' by lia. exact INDEX.
          - rewrite subst_trm_Var, subst_trm_Var. symmetry. eapply SAME. now right; left.
          - exact PREFIX'.
          - rewrite subst_trm_Var, LOW by lia. eapply ImplicationE.
            + eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_le].
            + eapply extend_proves; [exact EXTENDS | exact INDEX_BOUND].
          - eapply ConjunctionE1. eapply ConjunctionE1. exact BODY.
        }
        { eapply PA_trace_beta_transport with (s := r) (n := Succ n).
          - eapply is_free_in_trm_Var'. lia.
          - eapply is_free_in_trm_Var'. lia.
          - rewrite is_free_in_trm_Succ. eapply is_free_in_trm_Var'. lia.
          - eapply is_free_in_trm_Var'. lia.
          - rewrite subst_trm_Succ, subst_trm_Succ, subst_trm_Var, subst_trm_Var, LOW, LOW' by lia. rewrite INDEX. reflexivity.
          - rewrite subst_trm_Var, subst_trm_Var. symmetry. eapply SAME. now right; right; left.
          - exact PREFIX'.
          - rewrite subst_trm_Succ, subst_trm_Var, LOW by lia. eapply ImplicationE.
            + eapply extend_proves; [eapply PA_context_extends | eapply PA_lt_succ_le].
            + eapply extend_proves; [exact EXTENDS | exact INDEX_BOUND].
          - eapply ConjunctionE2. eapply ConjunctionE1. exact BODY.
        }
      * change (PA_context ps' ⊢ subst_frm r' (reloc_frm (cert_frm h) (Var_trm (k + 5) :: Var_trm (k + 7) :: vars 1 k) (Var_trm (k + 8)) (Var_trm (k + 6)))).
        rewrite <- cert_reloc_subst_same with (s := r) (ins := Var_trm (k + 5) :: Var_trm (k + 7) :: vars 1 k) (out := Var_trm (k + 8)) (bnd := Var_trm (k + 6)).
        { eapply ConjunctionE2. exact BODY. }
        { simpl. rewrite length_vars. reflexivity. }
        { simpl. rewrite length_vars. reflexivity. }
        { intros z LT. destruct z as [ | z].
          - simpl nth. rewrite subst_trm_Var, subst_trm_Var, LOW, LOW' by lia. exact INDEX.
          - destruct z as [ | z].
            + simpl nth. rewrite subst_trm_Var, subst_trm_Var. symmetry. eapply SAME. now right; left.
            + simpl nth. rewrite nth_vars by lia. rewrite subst_trm_Var, subst_trm_Var, LOW, LOW' by lia. eapply INPUTS. lia.
        }
        { rewrite subst_trm_Var, subst_trm_Var. symmetry. eapply SAME. now right; right; left. }
        { rewrite subst_trm_Var, subst_trm_Var. symmetry. eapply SAME. now left. }
Qed.

Lemma PA_primRec_step_intro (k : nat) (h : MuRec (S (S k))) (ps : list (frm L_arith)) (s : subst L_arith) (r : subst L_arith)
  (INDEX : r 0 = s (k + 5))
  (INPUTS : forall z : ivar, z < k -> r (2 + z) = s (1 + z))
  (BOUND : PA_context ps ⊢ Le (r (S (S (S k)))) (s (S (S k))))
  (BOUND' : PA_context ps ⊢ Le (r 1) (s (S (S k))))
  (BOUND'' : PA_context ps ⊢ Le (r (S (S k))) (s (S (S k))))
  (BETA : PA_context ps ⊢ beta_at (s (k + 3)) (s (k + 4)) (s (k + 5)) (r 1))
  (NEXT : PA_context ps ⊢ beta_at (s (k + 3)) (s (k + 4)) (Succ (s (k + 5))) (r (S (S k))))
  (CERT : PA_context ps ⊢ subst_frm r (cert_frm h))
  : PA_context ps ⊢ subst_frm s (primRec_step k h).
Proof.
  set (s' := cons_subst (k + 8) (r (S (S k))) (cons_subst (k + 7) (r 1) (cons_subst (k + 6) (r (S (S (S k)))) s))).
  assert (LOW : forall z : ivar, z < k + 6 -> s' z = s z).
  { intros z LT. unfold s'. repeat rewrite cons_subst_other by lia. reflexivity. }
  assert (VALUE : s' (k + 7) = r 1).
  { unfold s'. rewrite cons_subst_other by lia. eapply cons_subst_same. }
  assert (VALUE' : s' (k + 8) = r (S (S k))).
  { unfold s'. eapply cons_subst_same. }
  assert (LIMIT : s' (k + 6) = r (S (S (S k)))).
  { unfold s'. repeat rewrite cons_subst_other by lia. eapply cons_subst_same. }
  unfold primRec_step. eapply for_bounded_Exs_many_subst_I with (s' := s').
  - intros z IN. simpl in IN. eapply is_free_in_trm_Succ_Var. lia.
  - intros z OUTSIDE. unfold s'. rewrite cons_subst_other.
    + rewrite cons_subst_other.
      * rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst z. eapply OUTSIDE. now left.
      * intros EQ. subst z. eapply OUTSIDE. now right; left.
    + intros EQ. subst z. eapply OUTSIDE. now right; right; left.
  - intros z IN. rewrite subst_trm_Succ, subst_trm_Var. simpl in IN. destruct IN as [EQ | [EQ | [EQ | IN]]].
    + subst z. rewrite LIMIT. exact BOUND.
    + subst z. rewrite VALUE. exact BOUND'.
    + subst z. rewrite VALUE'. exact BOUND''.
    + contradiction IN.
  - unfold primRec_step_body. eapply ConjunctionI.
    + eapply ConjunctionI.
      * eapply PA_beta_at_subst.
        { eapply is_free_in_trm_Var'. lia. }
        { eapply is_free_in_trm_Var'. lia. }
        { eapply is_free_in_trm_Var'. lia. }
        { eapply is_free_in_trm_Var'. lia. }
        { rewrite !subst_trm_Var, VALUE. rewrite LOW with (z := k + 3), LOW with (z := k + 4), LOW with (z := k + 5) by lia. exact BETA. }
      * eapply PA_beta_at_subst.
        { eapply is_free_in_trm_Var'. lia. }
        { eapply is_free_in_trm_Var'. lia. }
        { rewrite is_free_in_trm_Succ. eapply is_free_in_trm_Var'. lia. }
        { eapply is_free_in_trm_Var'. lia. }
        { rewrite subst_trm_Succ, !subst_trm_Var, VALUE'. rewrite LOW with (z := k + 3), LOW with (z := k + 4), LOW with (z := k + 5) by lia. exact NEXT. }
    + change (PA_context ps ⊢ subst_frm s' (reloc_frm (cert_frm h) (Var_trm (k + 5) :: Var_trm (k + 7) :: vars 1 k) (Var_trm (k + 8)) (Var_trm (k + 6)))).
      rewrite <- cert_reloc_subst_eq with (r := r).
      * exact CERT.
      * simpl. rewrite length_vars. reflexivity.
      * intros z LT. destruct z as [ | z].
        { simpl nth. rewrite subst_trm_Var, LOW by lia. exact INDEX. }
        { destruct z as [ | z].
          - simpl nth. rewrite subst_trm_Var, VALUE. reflexivity.
          - simpl nth. rewrite nth_vars by lia. rewrite subst_trm_Var, LOW by lia. eapply INPUTS. lia.
        }
      * rewrite subst_trm_Var, VALUE'. reflexivity.
      * rewrite subst_trm_Var, LIMIT. reflexivity.
Qed.

Theorem PA_cert_primRec_succ (k : nat) (g : MuRec k) (h : MuRec (S (S k))) (ps : list (frm L_arith)) (s : subst L_arith) (r : subst L_arith) (s' : subst L_arith)
  (INPUT0 : r 0 = s 0)
  (INPUT1 : r 1 = s (S k))
  (INPUTS : forall z : ivar, z < k -> r (2 + z) = s (1 + z))
  (NEXT : s' 0 = Succ (s 0))
  (SAME : forall z : ivar, z < k -> s' (1 + z) = s (1 + z))
  (OUTPUT : s' (S k) = r (S (S k)))
  (CERT : PA_context ps ⊢ subst_frm s (cert_frm (MR_primRec g h)))
  (CERT' : PA_context ps ⊢ subst_frm r (cert_frm h))
  : PA_context ps ⊢ subst_frm s' (Exs_frm (S (S k)) (cert_frm (MR_primRec g h))).
Proof.
  eapply PA_bounded_Exs_many_subst_case with (ys := [k + 3; k + 4]) (s := s) (t := Succ (Var_trm (S (S k)))) (p := primRec_trace k g h).
  - eapply ConjunctionE2. exact CERT.
  - intros ps' EXTENDS s'' OUTSIDE TRACE.
    assert (LOW : forall z : ivar, z < k + 3 -> s'' z = s z).
    { intros z LT. eapply OUTSIDE. simpl. lia. }
    eapply PA_beta_append_case with (a := s'' (k + 3)) (b := s'' (k + 4)) (n := Succ (s 0)) (y := r (S (S k))).
    intros a b.
    set (ps'' := beta_at a b (Succ (s 0)) (r (S (S k))) :: beta_prefix (Succ (s 0)) (s'' (k + 3)) (s'' (k + 4)) b a :: ps').
    assert (EXTENDS' : PA_context ps' \subseteq PA_context ps'').
    { intros p IN. unfold ps''. simpl. do 2 (rewrite E.in_insert_iff; right). exact IN. }
    assert (PREFIX : PA_context ps'' ⊢ beta_prefix (Succ (s 0)) (s'' (k + 3)) (s'' (k + 4)) b a).
    { unfold ps''. eapply proves_insert. eapply proves_insert_hyp. }
    assert (LAST : PA_context ps'' ⊢ beta_at a b (Succ (s 0)) (r (S (S k)))).
    { unfold ps''. eapply proves_insert_hyp. }
    set (ts := [s (S (S k)); r (S (S (S k))); a; b; s (S k); r (S (S k))]).
    set (bound := trms_sum ts).
    assert (SUM : forall t : trm L_arith, In t ts -> PA_context ps'' ⊢ Le t bound).
    { intros t IN. unfold bound. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_le_trms_sum. exact IN. }
    set (r' := cons_subst (k + 4) b (cons_subst (k + 3) a (cons_subst (S (S k)) bound s'))).
    assert (SMALL : forall z : ivar, z < k + 3 -> z <> S (S k) -> r' z = s' z).
    { intros z LT NE. unfold r'. repeat rewrite cons_subst_other by lia. reflexivity. }
    assert (LIMIT : r' (S (S k)) = bound).
    { unfold r'. repeat rewrite cons_subst_other by lia. eapply cons_subst_same. }
    assert (ALPHA : r' (k + 3) = a).
    { unfold r'. rewrite cons_subst_other by lia. eapply cons_subst_same. }
    assert (BETA : r' (k + 4) = b).
    { unfold r'. eapply cons_subst_same. }
    assert (TRACE' : PA_context ps'' ⊢ subst_frm s'' (primRec_trace k g h)).
    { eapply extend_proves; [exact EXTENDS' | exact TRACE]. }
    assert (END : PA_context ps'' ⊢ beta_at a b (s 0) (s (S k))).
    { eapply PA_beta_prefix_elim; [exact PREFIX | | ].
      - eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
      - rewrite <- LOW with (z := 0), <- LOW with (z := S k) by lia.
        change (PA_context ps'' ⊢ beta_at (subst_trm s'' (Var_trm (k + 3))) (subst_trm s'' (Var_trm (k + 4))) (subst_trm s'' (Var_trm 0)) (subst_trm s'' (Var_trm (S k)))).
        eapply PA_beta_subst_at with (q := k + 9).
        + eapply is_free_in_trm_Var'. lia.
        + eapply is_free_in_trm_Var'. lia.
        + eapply is_free_in_trm_Var'. lia.
        + eapply is_free_in_trm_Var'. lia.
        + eapply ConjunctionE2. exact TRACE'.
    }
    change (PA_context ps'' ⊢ subst_frm s' (Exs_frm (S (S k)) (cert_frm (MR_primRec g h)))).
    eapply for_Exs_subst_I with (t := bound). eapply ConjunctionI.
    + change (PA_context ps'' ⊢ Le (cons_subst (S (S k)) bound s' (S k)) (cons_subst (S (S k)) bound s' (S (S k)))).
      rewrite cons_subst_same, cons_subst_other by lia. rewrite OUTPUT. eapply SUM. unfold ts. now right; right; right; right; right; left.
    + change (PA_context ps'' ⊢ subst_frm (cons_subst (S (S k)) bound s') (bounded_Exs_many [k + 3; k + 4] (Succ (Var_trm (S (S k)))) (primRec_trace k g h))).
      eapply for_bounded_Exs_many_subst_I with (s' := r').
      * intros z IN. simpl in IN. eapply is_free_in_trm_Succ_Var. lia.
      * intros z OUTSIDE'. unfold r'. rewrite cons_subst_other.
        { rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst z. eapply OUTSIDE'. now left. }
        { intros EQ. subst z. eapply OUTSIDE'. now right; left. }
      * intros z IN. rewrite subst_trm_Succ, subst_trm_Var, cons_subst_same. simpl in IN. destruct IN as [EQ | [EQ | IN]].
        { subst z. rewrite ALPHA. eapply SUM. unfold ts. now right; right; left. }
        { subst z. rewrite BETA. eapply SUM. unfold ts. now right; right; right; left. }
        { contradiction IN. }
      * unfold primRec_trace. eapply ConjunctionI.
        { eapply ConjunctionI.
          - eapply PA_primRec_init_transport with (s := s'') (n := s 0).
            + intros z LT. rewrite LOW, SMALL by lia. symmetry. eapply SAME. exact LT.
            + rewrite LOW, LIMIT by lia. eapply SUM. unfold ts. now left.
            + rewrite ALPHA, BETA. exact PREFIX.
            + eapply ConjunctionE1. eapply ConjunctionE1. exact TRACE'.
          - eapply PA_bounded_All_successor_intro with (n := s 0).
            + eapply is_free_in_trm_Var'. lia.
            + rewrite subst_trm_Var, SMALL by lia. exact NEXT.
            + intros ps''' EXTENDS'' i LT.
              eapply PA_primRec_step_transport with (s := cons_subst (k + 5) i s'') (n := s 0).
              * intros z IN. repeat rewrite cons_subst_other by lia. rewrite LOW, SMALL by lia. symmetry. eapply SAME. exact IN.
              * repeat rewrite cons_subst_same. reflexivity.
              * rewrite cons_subst_same. exact LT.
              * repeat rewrite cons_subst_other by lia. rewrite LOW, LIMIT by lia. eapply extend_proves; [exact EXTENDS'' | ]. eapply SUM. unfold ts. now left.
              * repeat rewrite cons_subst_other by lia. rewrite ALPHA, BETA. eapply extend_proves; [exact EXTENDS'' | exact PREFIX].
              * eapply for_bounded_All_subst_E.
                { eapply ConjunctionE2. eapply ConjunctionE1. eapply extend_proves; [exact EXTENDS'' | exact TRACE']. }
                { rewrite subst_trm_Var, cons_subst_other, LOW by lia. exact LT. }
            + eapply PA_primRec_step_intro with (r := r).
              * rewrite cons_subst_same. exact INPUT0.
              * intros z LT. rewrite cons_subst_other, SMALL by lia. rewrite SAME by exact LT. eapply INPUTS. exact LT.
              * rewrite cons_subst_other, LIMIT by lia. eapply SUM. unfold ts. now right; left.
              * rewrite cons_subst_other, LIMIT by lia. rewrite INPUT1. eapply SUM. unfold ts. now right; right; right; right; left.
              * rewrite cons_subst_other, LIMIT by lia. eapply SUM. unfold ts. now right; right; right; right; right; left.
              * repeat rewrite cons_subst_other by lia. rewrite cons_subst_same, ALPHA, BETA, INPUT1. exact END.
              * repeat rewrite cons_subst_other by lia. rewrite cons_subst_same, ALPHA, BETA. exact LAST.
              * eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | exact CERT'].
        }
        { eapply PA_beta_at_subst.
          - eapply is_free_in_trm_Var'. lia.
          - eapply is_free_in_trm_Var'. lia.
          - eapply is_free_in_trm_Var'. lia.
          - eapply is_free_in_trm_Var'. lia.
          - rewrite !subst_trm_Var, ALPHA, BETA. rewrite SMALL with (z := 0), SMALL with (z := S k) by lia. rewrite NEXT, OUTPUT. exact LAST.
        }
Qed.

Theorem PA_cert_primRec_total (k : nat) (g : MuRec k) (h : MuRec (S (S k))) (s : subst L_arith)
  (TOTAL : forall r : subst L_arith, FolTheory.ofTheory PA_rec ⊢ subst_frm r (Exs_frm k (Exs_frm (S k) (cert_frm g))))
  (TOTAL' : forall r : subst L_arith, FolTheory.ofTheory PA_rec ⊢ subst_frm r (Exs_frm (S (S k)) (Exs_frm (S (S (S k))) (cert_frm h))))
  : FolTheory.ofTheory PA_rec ⊢ subst_frm s (Exs_frm (S k) (Exs_frm (S (S k)) (cert_frm (MR_primRec g h)))).
Proof.
  eapply PA_substitutivity. eapply PA_induction_self with (x := 0).
  - change (PA_context [] ⊢ subst_frm (one_subst 0 Zero) (Exs_frm (S k) (Exs_frm (S (S k)) (cert_frm (MR_primRec g h))))).
    eapply PA_cert_total_case with (p := g) (s := fun z : ivar => Var_trm (1 + z)); [exact TOTAL | ].
    intros ps EXTENDS r INPUTS CERT. eapply for_Exs_subst_I with (t := r k). eapply for_Exs_subst_I with (t := r (S k)).
    eapply PA_cert_primRec_zero with (s := r).
    + intros z LT. repeat rewrite cons_subst_other by lia. unfold one_subst. rewrite cons_subst_other by lia. eapply INPUTS. exact LT.
    + rewrite cons_subst_other by lia. rewrite cons_subst_same. reflexivity.
    + rewrite cons_subst_same. reflexivity.
    + repeat rewrite cons_subst_other by lia. eapply one_subst_same.
    + exact CERT.
  - set (P := Exs_frm (S k) (Exs_frm (S (S k)) (cert_frm (MR_primRec g h)))).
    change (PA_context [P] ⊢ subst_frm (one_subst 0 (Succ (Var_trm 0))) P).
    assert (SOURCE : PA_context [P] ⊢ subst_frm nil_subst P).
    { eapply proves_alpha_proves with (p := P); [eapply proves_insert_hyp | ].
      symmetry. eapply subst_nil_frm. intros z _. reflexivity.
    }
    eapply PA_Exs_subst_case with (s := nil_subst) (x := S k) (p := Exs_frm (S (S k)) (cert_frm (MR_primRec g h))); [exact SOURCE | ]. intros y.
    eapply PA_Exs_subst_case with (s := cons_subst (S k) y nil_subst) (x := S (S k)) (p := cert_frm (MR_primRec g h)); [eapply proves_insert_hyp | ]. intros b.
    set (r := cons_subst (S (S k)) b (cons_subst (S k) y nil_subst)).
    set (ps := [subst_frm r (cert_frm (MR_primRec g h)); subst_frm (cons_subst (S k) y nil_subst) (Exs_frm (S (S k)) (cert_frm (MR_primRec g h))); P]).
    change (PA_context ps ⊢ subst_frm (one_subst 0 (Succ (Var_trm 0))) P).
    assert (CERT : PA_context ps ⊢ subst_frm r (cert_frm (MR_primRec g h))).
    { unfold ps. eapply proves_insert_hyp. }
    eapply PA_cert_total_case with (p := h) (s := fun z : ivar => match z with 0 => r 0 | 1 => r (S k) | S (S z') => r (1 + z') end); [exact TOTAL' | ].
    intros ps' EXTENDS' r' INPUTS CERT'. unfold P. eapply for_Exs_subst_I with (t := r' (S (S k))).
    eapply PA_cert_primRec_succ with (s := r) (r := r').
    + eapply INPUTS. lia.
    + eapply INPUTS. lia.
    + intros z LT. replace (2 + z) with (S (S z)) by lia. eapply INPUTS. lia.
    + rewrite cons_subst_other by lia. rewrite one_subst_same. unfold r. repeat rewrite cons_subst_other by lia. reflexivity.
    + intros z LT. rewrite cons_subst_other by lia. unfold one_subst. rewrite cons_subst_other by lia. unfold r. repeat rewrite cons_subst_other by lia. reflexivity.
    + eapply cons_subst_same.
    + eapply extend_proves; [exact EXTENDS' | exact CERT].
    + exact CERT'.
Qed.

(** ** Primitive recursion *)

(** Every primitive-recursive program has a certificate in PA_rec, including
    for the arbitrary inputs represented by free variables or terms. *)
Fixpoint PA_fromPrimRec_cert_total (k : nat) (p : PrimRec k) {struct p}
  : forall s : subst L_arith, FolTheory.ofTheory PA_rec ⊢ subst_frm s (Exs_frm k (Exs_frm (S k) (cert_frm (fromPrimRec p))))
with fromPrimRecs_total_case (k : nat) (m : nat) (gs : PrimRecs k m) {struct gs}
  : forall ps : list (frm L_arith), forall s : subst L_arith, forall off : nat, forall bnd : nat, forall C : frm L_arith, k <= off -> off + m <= bnd -> PA_subst_case ps (seq off m ++ seq bnd m) s (certs_frm (fromPrimRecs gs) off bnd) C -> PA_context ps ⊢ C.
Proof.
  - destruct p as [ | | k i | k m gs h | k g h]; intros s.
    + eapply PA_cert_succ_total.
    + eapply PA_cert_zero_total.
    + eapply PA_cert_proj_total.
    + eapply PA_cert_compose_total.
      * eapply PA_fromPrimRec_cert_total.
      * eapply fromPrimRecs_total_case.
    + eapply PA_cert_primRec_total.
      * eapply PA_fromPrimRec_cert_total.
      * eapply PA_fromPrimRec_cert_total.
  - destruct gs as [k | k m g gs]; intros ps s off bnd C BEFORE SEPARATE CASE.
    + eapply CASE with (ps' := ps) (r := s).
      * intros q IN. exact IN.
      * intros z _. reflexivity.
      * eapply EquationI.
    + eapply PA_certs_cons_total_case with (g := fromPrimRec g) (gs := fromPrimRecs gs); try exact BEFORE; try exact SEPARATE; try exact CASE.
      * eapply PA_fromPrimRec_cert_total.
      * eapply fromPrimRecs_total_case.
Qed.

Theorem PA_fromPrimRec_total (k : nat) (p : PrimRec k) (s : subst L_arith)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm s (Exs_frm k (repr_frm (fromPrimRec p))).
Proof.
  change (PA_context [] ⊢ subst_frm s (Exs_frm k (repr_frm (fromPrimRec p)))).
  eapply PA_cert_total_case with (p := fromPrimRec p) (s := s); [eapply PA_fromPrimRec_cert_total | ].
  intros ps EXTENDS r INPUTS CERT. eapply for_Exs_subst_I with (t := r k).
  eapply BiconditionalE2.
  - eapply extend_proves; [eapply PA_context_extends | eapply PA_repr_cert].
  - eapply for_Exs_subst_I with (t := r (S k)). eapply cert_subst_eqn with (s := r); [ | exact CERT].
    intros z LE. destruct (Nat.eq_dec z (S k)) as [EQ | NE].
    + subst z. rewrite cons_subst_same. eapply EquationI.
    + rewrite cons_subst_other by exact NE. destruct (Nat.eq_dec z k) as [EQ | NE'].
      * subst z. rewrite cons_subst_same. eapply EquationI.
      * rewrite cons_subst_other by exact NE'. rewrite INPUTS by lia. eapply EquationI.
Qed.
