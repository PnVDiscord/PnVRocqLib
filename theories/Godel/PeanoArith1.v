Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import Stdlib.Classes.Morphisms.
Require Import Stdlib.setoid_ring.Ring.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.Godel1.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.Godel2.
Require Import PnV.Godel.Kleene.

Import ListNotations.
Import FolNotations.
Import FolHilbert.
Import (notations) FolModel.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** * The recursive presentation of Peano arithmetic

    [PA_rec] is [Q] together with the universal closures of the induction axioms
    [Ind_frm x phi = phi[x := 0] -> (forall x, phi -> phi[x := S x]) -> forall x, phi].
    It is true in [N], and it is effectively axiomatized: the witness of an
    induction axiom carries the number of outer quantifiers, the code of [phi],
    the variable, the codes of the two instances and their substitution traces.
    So every incompleteness theorem of this development applies to [PA_rec].
    No classical axiom is used.
*)

Definition Ind_frm (x : ivar) (phi : frm L_arith) : frm L_arith :=
  Imp_frm (subst_frm (one_subst x Zero) phi) (Imp_frm (All_frm x (Imp_frm phi (subst_frm (one_subst x (Succ (Var_trm x))) phi))) (All_frm x phi)).

Definition closure (zs : list ivar) (p : frm L_arith) : frm L_arith :=
  fold_right All_frm p zs.

Variant PA_rec_axiom (p : frm L_arith) : Prop :=
  | PA_rec_axiom_Q
    (IN : In p Q_frms)
    : PA_rec_axiom p
  | PA_rec_axiom_ind (zs : list ivar) (x : ivar) (phi : frm L_arith)
    (EQ : p = closure zs (Ind_frm x phi))
    : PA_rec_axiom p.

Definition PA_rec : FolTheory.Theory L_arith :=
  fun sigma : sentence L_arith => PA_rec_axiom (proj1_sig sigma).

Lemma in_ofTheory_PA_rec_iff (p : frm L_arith)
  : p \in FolTheory.ofTheory PA_rec <-> (PA_rec_axiom p /\ L.null (fvs_frm p) = true).
Proof.
  unfold FolTheory.ofTheory. rewrite E.in_image_iff. split.
  - intros (sigma & -> & IN). split; [exact IN | exact (proj2_sig sigma)].
  - intros [AX CLOSED]. exists (@exist (frm L_arith) (fun varphi : frm L_arith => L.null (fvs_frm varphi) = true) p CLOSED). split; [reflexivity | exact AX].
Qed.

Corollary Q_subseteq_PA_rec
  : Q \subseteq PA_rec.
Proof.
  intros sigma IN. eapply PA_rec_axiom_Q. exact IN.
Qed.

(** The induction axioms are stored as sentences. Opening their universal
    closures makes induction available for formulae with parameters. *)
Lemma PA_rec_proves_Ind (x : ivar) (phi : frm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Ind_frm x phi.
Proof.
  eapply open_closed_frm. eapply ByAssumption. rewrite in_ofTheory_PA_rec_iff. split.
  - eapply PA_rec_axiom_ind with (zs := nodup ivar_hasEqDec (fvs_frm (Ind_frm x phi))) (x := x) (phi := phi).
    unfold closed_frm, closure, close_ivars. reflexivity.
  - eapply closed_frm_is_sentence.
Qed.

Lemma PA_induction (Gamma : ensemble (frm L_arith)) (x : ivar) (phi : frm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (FRESH : is_not_free_in_frms x Gamma)
  (BASE : Gamma ⊢ subst_frm (one_subst x Zero) phi)
  (STEP : E.insert phi Gamma ⊢ subst_frm (one_subst x (Succ (Var_trm x))) phi)
  : Gamma ⊢ All_frm x phi.
Proof.
  eapply ImplicationE with (A := All_frm x (Imp_frm phi (subst_frm (one_subst x (Succ (Var_trm x))) phi))).
  - eapply ImplicationE; [ | exact BASE].
    eapply extend_proves; [exact EXTENDS | eapply PA_rec_proves_Ind].
  - eapply for_All_I; [exact FRESH | ]. eapply ImplicationI. exact STEP.
Qed.

Corollary PA_induction_at (Gamma : ensemble (frm L_arith)) (x : ivar) (phi : frm L_arith) (t : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (FRESH : is_not_free_in_frms x Gamma)
  (BASE : Gamma ⊢ subst_frm (one_subst x Zero) phi)
  (STEP : E.insert phi Gamma ⊢ subst_frm (one_subst x (Succ (Var_trm x))) phi)
  : Gamma ⊢ subst_frm (one_subst x t) phi.
Proof.
  eapply UniversalE. eapply PA_induction; [exact EXTENDS | exact FRESH | exact BASE | exact STEP].
Qed.

(** Induction proves this equality internally for an arbitrary term. *)
Lemma PA_zero_add (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus Zero t) t.
Proof.
  pose proof Q_subseteq_PA_rec as EXTENDS. obtain EXT with EXTENDS by ofTheory_mono.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (one_subst 0 t) (Eqn_frm (Plus Zero (Var_trm 0)) (Var_trm 0))).
  eapply PA_induction_at.
  - intros p IN. exact IN.
  - intros p IN. eapply ofTheory_closed. exact IN.
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus Zero Zero) Zero).
    eapply extend_proves; [exact EXT | eapply Q3_inst].
  - change (E.insert (Eqn_frm (Plus Zero (Var_trm 0)) (Var_trm 0)) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Plus Zero (Succ (Var_trm 0))) (Succ (Var_trm 0))).
    eapply proves_transitivity with (t2 := Succ (Plus Zero (Var_trm 0))).
    + eapply proves_insert. eapply extend_proves; [exact EXT | eapply Q4_inst].
    + eapply Succ_cong. eapply proves_insert_hyp.
Qed.

(** Substitution preserves proofs from PA_rec because all its assumptions are
    sentences. The substituted assumptions are alpha-equivalent to them. *)
Lemma PA_substitutivity (s : subst L_arith) (p : frm L_arith)
  (PROVE : FolTheory.ofTheory PA_rec ⊢ p)
  : FolTheory.ofTheory PA_rec ⊢ subst_frm s p.
Proof.
  eapply extend_alpha_proves with (Gamma := E.image (subst_frm s) (FolTheory.ofTheory PA_rec)).
  - intros p' IN. rewrite E.in_image_iff in IN. destruct IN as (p'' & -> & IN).
    exists p''. split; [ | exact IN].
    eapply subst_closed_alpha. intros z. eapply ofTheory_closed. exact IN.
  - eapply proves_substitutivity. exact PROVE.
Qed.

Lemma PA_induction_self (x : ivar) (p : frm L_arith)
  (BASE : FolTheory.ofTheory PA_rec ⊢ subst_frm (one_subst x Zero) p)
  (STEP : E.insert p (FolTheory.ofTheory PA_rec) ⊢ subst_frm (one_subst x (Succ (Var_trm x))) p)
  : FolTheory.ofTheory PA_rec ⊢ p.
Proof.
  eapply proves_alpha_proves with (p := subst_frm (one_subst x (Var_trm x)) p).
  - eapply PA_induction_at.
    + intros p' IN. exact IN.
    + intros p' IN. eapply ofTheory_closed. exact IN.
    + exact BASE.
    + exact STEP.
  - rewrite trivial_subst. eapply subst_nil_frm. intros z FREE. reflexivity.
Qed.

Lemma PA_from_Q (p : frm L_arith)
  (PROVE : FolTheory.ofTheory Q ⊢ p)
  : FolTheory.ofTheory PA_rec ⊢ p.
Proof.
  eapply extend_proves; [ | exact PROVE].
  eapply ofTheory_mono. exact Q_subseteq_PA_rec.
Qed.

Lemma PA_add_succ_l (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus (Succ t) t') (Succ (Plus t t')).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (one_subst 1 t')) (Eqn_frm (Plus (Succ (Var_trm 0)) (Var_trm 1)) (Succ (Plus (Var_trm 0) (Var_trm 1))))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 1).
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus (Succ (Var_trm 0)) Zero) (Succ (Plus (Var_trm 0) Zero))).
    eapply proves_transitivity with (t2 := Succ (Var_trm 0)).
    + eapply PA_from_Q. eapply Q3_inst.
    + eapply proves_symmetry. eapply Succ_cong. eapply PA_from_Q. eapply Q3_inst.
  - change (E.insert (Eqn_frm (Plus (Succ (Var_trm 0)) (Var_trm 1)) (Succ (Plus (Var_trm 0) (Var_trm 1)))) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Plus (Succ (Var_trm 0)) (Succ (Var_trm 1))) (Succ (Plus (Var_trm 0) (Succ (Var_trm 1))))).
    eapply proves_transitivity with (t2 := Succ (Plus (Succ (Var_trm 0)) (Var_trm 1))).
    + eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
    + eapply proves_transitivity with (t2 := Succ (Succ (Plus (Var_trm 0) (Var_trm 1)))).
      * eapply Succ_cong. eapply proves_insert_hyp.
      * eapply proves_symmetry. eapply Succ_cong. eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
Qed.

Lemma PA_add_comm (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus t t') (Plus t' t).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (one_subst 1 t')) (Eqn_frm (Plus (Var_trm 0) (Var_trm 1)) (Plus (Var_trm 1) (Var_trm 0)))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 1).
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus (Var_trm 0) Zero) (Plus Zero (Var_trm 0))).
    eapply proves_transitivity with (t2 := Var_trm 0).
    + eapply PA_from_Q. eapply Q3_inst.
    + eapply proves_symmetry. eapply PA_zero_add.
  - change (E.insert (Eqn_frm (Plus (Var_trm 0) (Var_trm 1)) (Plus (Var_trm 1) (Var_trm 0))) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Plus (Var_trm 0) (Succ (Var_trm 1))) (Plus (Succ (Var_trm 1)) (Var_trm 0))).
    eapply proves_transitivity with (t2 := Succ (Plus (Var_trm 0) (Var_trm 1))).
    + eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
    + eapply proves_transitivity with (t2 := Succ (Plus (Var_trm 1) (Var_trm 0))).
      * eapply Succ_cong. eapply proves_insert_hyp.
      * eapply proves_symmetry. eapply proves_insert. eapply PA_add_succ_l.
Qed.

Lemma PA_add_assoc (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus (Plus t t') t'') (Plus t (Plus t' t'')).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (cons_subst 1 t' (one_subst 2 t''))) (Eqn_frm (Plus (Plus (Var_trm 0) (Var_trm 1)) (Var_trm 2)) (Plus (Var_trm 0) (Plus (Var_trm 1) (Var_trm 2))))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 2).
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus (Plus (Var_trm 0) (Var_trm 1)) Zero) (Plus (Var_trm 0) (Plus (Var_trm 1) Zero))).
    eapply proves_transitivity with (t2 := Plus (Var_trm 0) (Var_trm 1)).
    + eapply PA_from_Q. eapply Q3_inst.
    + eapply proves_symmetry. eapply Plus_cong; [eapply EquationI | ]. eapply PA_from_Q. eapply Q3_inst.
  - change (E.insert (Eqn_frm (Plus (Plus (Var_trm 0) (Var_trm 1)) (Var_trm 2)) (Plus (Var_trm 0) (Plus (Var_trm 1) (Var_trm 2)))) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Plus (Plus (Var_trm 0) (Var_trm 1)) (Succ (Var_trm 2))) (Plus (Var_trm 0) (Plus (Var_trm 1) (Succ (Var_trm 2))))).
    eapply proves_transitivity with (t2 := Succ (Plus (Plus (Var_trm 0) (Var_trm 1)) (Var_trm 2))).
    + eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
    + eapply proves_transitivity with (t2 := Succ (Plus (Var_trm 0) (Plus (Var_trm 1) (Var_trm 2)))).
      * eapply Succ_cong. eapply proves_insert_hyp.
      * eapply proves_symmetry. eapply proves_transitivity with (t2 := Plus (Var_trm 0) (Succ (Plus (Var_trm 1) (Var_trm 2)))).
        { eapply Plus_cong; [eapply EquationI | ]. eapply proves_insert. eapply PA_from_Q. eapply Q4_inst. }
        { eapply proves_insert. eapply PA_from_Q. eapply Q4_inst. }
Qed.

Lemma PA_zero_mul (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult Zero t) Zero.
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (one_subst 0 t) (Eqn_frm (Mult Zero (Var_trm 0)) Zero)).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 0).
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult Zero Zero) Zero).
    eapply PA_from_Q. eapply Q5_inst.
  - change (E.insert (Eqn_frm (Mult Zero (Var_trm 0)) Zero) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Mult Zero (Succ (Var_trm 0))) Zero).
    eapply proves_transitivity with (t2 := Plus (Mult Zero (Var_trm 0)) Zero).
    + eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
    + eapply proves_transitivity with (t2 := Mult Zero (Var_trm 0)).
      * eapply proves_insert. eapply PA_from_Q. eapply Q3_inst.
      * eapply proves_insert_hyp.
Qed.

(** Multiplication laws for arbitrary arithmetic terms. *)
Lemma PA_add_swap (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Plus (Plus t t') t'') (Plus (Plus t t'') t').
Proof.
  eapply proves_transitivity with (t2 := Plus t (Plus t' t'')).
  - eapply PA_add_assoc.
  - eapply proves_transitivity with (t2 := Plus t (Plus t'' t')).
    + eapply Plus_cong; [eapply EquationI | eapply PA_add_comm].
    + eapply proves_symmetry. eapply PA_add_assoc.
Qed.

Lemma PA_mul_succ_l (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Succ t) t') (Plus (Mult t t') t').
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (one_subst 1 t')) (Eqn_frm (Mult (Succ (Var_trm 0)) (Var_trm 1)) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 1)))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 1).
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Succ (Var_trm 0)) Zero) (Plus (Mult (Var_trm 0) Zero) Zero)).
    eapply proves_transitivity with (t2 := Zero).
    + eapply PA_from_Q. eapply Q5_inst.
    + eapply proves_symmetry. eapply proves_transitivity with (t2 := Mult (Var_trm 0) Zero).
      * eapply PA_from_Q. eapply Q3_inst.
      * eapply PA_from_Q. eapply Q5_inst.
  - change (E.insert (Eqn_frm (Mult (Succ (Var_trm 0)) (Var_trm 1)) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 1))) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Mult (Succ (Var_trm 0)) (Succ (Var_trm 1))) (Plus (Mult (Var_trm 0) (Succ (Var_trm 1))) (Succ (Var_trm 1)))).
    eapply proves_transitivity with (t2 := Plus (Mult (Succ (Var_trm 0)) (Var_trm 1)) (Succ (Var_trm 0))).
    + eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
    + eapply proves_transitivity with (t2 := Plus (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 1)) (Succ (Var_trm 0))).
      * eapply Plus_cong; [eapply proves_insert_hyp | eapply EquationI].
      * eapply proves_transitivity with (t2 := Succ (Plus (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 1)) (Var_trm 0))).
        { eapply proves_insert. eapply PA_from_Q. eapply Q4_inst. }
        { eapply proves_transitivity with (t2 := Succ (Plus (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 0)) (Var_trm 1))).
          - eapply Succ_cong. eapply proves_insert. eapply PA_add_swap.
          - eapply proves_transitivity with (t2 := Plus (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 0)) (Succ (Var_trm 1))).
            + eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
            + eapply Plus_cong; [ | eapply EquationI]. eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
        }
Qed.

Lemma PA_mul_comm (t : trm L_arith) (t' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult t t') (Mult t' t).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (one_subst 1 t')) (Eqn_frm (Mult (Var_trm 0) (Var_trm 1)) (Mult (Var_trm 1) (Var_trm 0)))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 1).
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Var_trm 0) Zero) (Mult Zero (Var_trm 0))).
    eapply proves_transitivity with (t2 := Zero).
    + eapply PA_from_Q. eapply Q5_inst.
    + eapply proves_symmetry. eapply PA_zero_mul.
  - change (E.insert (Eqn_frm (Mult (Var_trm 0) (Var_trm 1)) (Mult (Var_trm 1) (Var_trm 0))) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Mult (Var_trm 0) (Succ (Var_trm 1))) (Mult (Succ (Var_trm 1)) (Var_trm 0))).
    eapply proves_transitivity with (t2 := Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 0)).
    + eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
    + eapply proves_transitivity with (t2 := Plus (Mult (Var_trm 1) (Var_trm 0)) (Var_trm 0)).
      * eapply Plus_cong; [eapply proves_insert_hyp | eapply EquationI].
      * eapply proves_symmetry. eapply proves_insert. eapply PA_mul_succ_l.
Qed.

Lemma PA_mul_add_distr_l (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult t (Plus t' t'')) (Plus (Mult t t') (Mult t t'')).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (cons_subst 1 t' (one_subst 2 t''))) (Eqn_frm (Mult (Var_trm 0) (Plus (Var_trm 1) (Var_trm 2))) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Mult (Var_trm 0) (Var_trm 2))))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 2).
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Var_trm 0) (Plus (Var_trm 1) Zero)) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Mult (Var_trm 0) Zero))).
    eapply proves_transitivity with (t2 := Mult (Var_trm 0) (Var_trm 1)).
    + eapply Mult_cong; [eapply EquationI | ]. eapply PA_from_Q. eapply Q3_inst.
    + eapply proves_symmetry. eapply proves_transitivity with (t2 := Plus (Mult (Var_trm 0) (Var_trm 1)) Zero).
      * eapply Plus_cong; [eapply EquationI | ]. eapply PA_from_Q. eapply Q5_inst.
      * eapply PA_from_Q. eapply Q3_inst.
  - change (E.insert (Eqn_frm (Mult (Var_trm 0) (Plus (Var_trm 1) (Var_trm 2))) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Mult (Var_trm 0) (Var_trm 2)))) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Mult (Var_trm 0) (Plus (Var_trm 1) (Succ (Var_trm 2)))) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Mult (Var_trm 0) (Succ (Var_trm 2))))).
    eapply proves_transitivity with (t2 := Mult (Var_trm 0) (Succ (Plus (Var_trm 1) (Var_trm 2)))).
    + eapply Mult_cong; [eapply EquationI | ]. eapply proves_insert. eapply PA_from_Q. eapply Q4_inst.
    + eapply proves_transitivity with (t2 := Plus (Mult (Var_trm 0) (Plus (Var_trm 1) (Var_trm 2))) (Var_trm 0)).
      * eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
      * eapply proves_transitivity with (t2 := Plus (Plus (Mult (Var_trm 0) (Var_trm 1)) (Mult (Var_trm 0) (Var_trm 2))) (Var_trm 0)).
        { eapply Plus_cong; [eapply proves_insert_hyp | eapply EquationI]. }
        { eapply proves_transitivity with (t2 := Plus (Mult (Var_trm 0) (Var_trm 1)) (Plus (Mult (Var_trm 0) (Var_trm 2)) (Var_trm 0))).
          - eapply proves_insert. eapply PA_add_assoc.
          - eapply Plus_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
        }
Qed.

Lemma PA_mul_add_distr_r (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Plus t t') t'') (Plus (Mult t t'') (Mult t' t'')).
Proof.
  eapply proves_transitivity with (t2 := Mult t'' (Plus t t')).
  - eapply PA_mul_comm.
  - eapply proves_transitivity with (t2 := Plus (Mult t'' t) (Mult t'' t')).
    + eapply PA_mul_add_distr_l.
    + eapply Plus_cong; eapply PA_mul_comm.
Qed.

Lemma PA_mul_assoc (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Mult t t') t'') (Mult t (Mult t' t'')).
Proof.
  change (FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst 0 t (cons_subst 1 t' (one_subst 2 t''))) (Eqn_frm (Mult (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 2)) (Mult (Var_trm 0) (Mult (Var_trm 1) (Var_trm 2))))).
  eapply PA_substitutivity. eapply PA_induction_self with (x := 2).
  - change (FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Mult (Var_trm 0) (Var_trm 1)) Zero) (Mult (Var_trm 0) (Mult (Var_trm 1) Zero))).
    eapply proves_transitivity with (t2 := Zero).
    + eapply PA_from_Q. eapply Q5_inst.
    + eapply proves_symmetry. eapply proves_transitivity with (t2 := Mult (Var_trm 0) Zero).
      * eapply Mult_cong; [eapply EquationI | ]. eapply PA_from_Q. eapply Q5_inst.
      * eapply PA_from_Q. eapply Q5_inst.
  - change (E.insert (Eqn_frm (Mult (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 2)) (Mult (Var_trm 0) (Mult (Var_trm 1) (Var_trm 2)))) (FolTheory.ofTheory PA_rec) ⊢ Eqn_frm (Mult (Mult (Var_trm 0) (Var_trm 1)) (Succ (Var_trm 2))) (Mult (Var_trm 0) (Mult (Var_trm 1) (Succ (Var_trm 2))))).
    eapply proves_transitivity with (t2 := Plus (Mult (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 2)) (Mult (Var_trm 0) (Var_trm 1))).
    + eapply proves_insert. eapply PA_from_Q. eapply Q6_inst.
    + eapply proves_transitivity with (t2 := Plus (Mult (Var_trm 0) (Mult (Var_trm 1) (Var_trm 2))) (Mult (Var_trm 0) (Var_trm 1))).
      * eapply Plus_cong; [eapply proves_insert_hyp | eapply EquationI].
      * eapply proves_transitivity with (t2 := Mult (Var_trm 0) (Plus (Mult (Var_trm 1) (Var_trm 2)) (Var_trm 1))).
        { eapply proves_symmetry. eapply proves_insert. eapply PA_mul_add_distr_l. }
        { eapply Mult_cong; [eapply EquationI | ]. eapply proves_symmetry. eapply proves_insert. eapply PA_from_Q. eapply Q6_inst. }
Qed.

Lemma PA_mul_one (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult t (Succ Zero)) t.
Proof.
  eapply proves_transitivity with (t2 := Plus (Mult t Zero) t).
  - eapply PA_from_Q. eapply Q6_inst.
  - eapply proves_transitivity with (t2 := Plus Zero t).
    + eapply Plus_cong; [ | eapply EquationI]. eapply PA_from_Q. eapply Q5_inst.
    + eapply PA_zero_add.
Qed.

Lemma PA_one_mul (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Mult (Succ Zero) t) t.
Proof.
  eapply proves_transitivity with (t2 := Mult t (Succ Zero)).
  - eapply PA_mul_comm.
  - eapply PA_mul_one.
Qed.

(** Polynomial normalization produces Hilbert proofs of equations in PA_rec. *)
Definition PA_eq (t : trm L_arith) (t' : trm L_arith) : Prop :=
  FolTheory.ofTheory PA_rec ⊢ Eqn_frm t t'.

#[global]
Instance PA_eq_equivalence : Equivalence PA_eq.
Proof.
  econs.
  - intros t. eapply EquationI.
  - intros t t' EQ. eapply proves_symmetry. exact EQ.
  - intros t t' t'' EQ EQ'. eapply proves_transitivity; [exact EQ | exact EQ'].
Qed.

#[global]
Instance PA_eq_Plus : Proper (PA_eq ==> PA_eq ==> PA_eq) Plus.
Proof.
  intros t t' EQ t'' t''' EQ'. eapply Plus_cong; [exact EQ | exact EQ'].
Qed.

#[global]
Instance PA_eq_Mult : Proper (PA_eq ==> PA_eq ==> PA_eq) Mult.
Proof.
  intros t t' EQ t'' t''' EQ'. eapply Mult_cong; [exact EQ | exact EQ'].
Qed.

#[global]
Instance PA_eq_Succ : Proper (PA_eq ==> PA_eq) Succ.
Proof.
  intros t t' EQ. eapply Succ_cong. exact EQ.
Qed.

Lemma PA_semiring
  : semi_ring_theory Zero (Succ Zero) Plus Mult PA_eq.
Proof.
  econs.
  - intros t. eapply PA_zero_add.
  - intros t t'. eapply PA_add_comm.
  - intros t t' t''. eapply proves_symmetry. eapply PA_add_assoc.
  - intros t. eapply PA_one_mul.
  - intros t. eapply PA_zero_mul.
  - intros t t'. eapply PA_mul_comm.
  - intros t t' t''. eapply proves_symmetry. eapply PA_mul_assoc.
  - intros t t' t''. eapply PA_mul_add_distr_r.
Qed.

Add Ring PA_ring : PA_semiring.

Ltac pa_ring :=
  match goal with
  | |- FolTheory.ofTheory PA_rec ⊢ Eqn_frm ?t ?t' => change (PA_eq t t'); ring
  | |- PA_eq _ _ => ring
  end.

(** ** [N] is a model of [PA_rec] *)

Lemma interpret_closure_intro (zs : list ivar) (phi : frm L_arith) (env : ivar -> nat)
  (TRUE : forall env' : ivar -> nat, interpret_frm N_structure env' phi)
  : interpret_frm N_structure env (closure zs phi).
Proof.
  revert env. induction zs as [ | z zs IH]; intros env.
  - exact (TRUE env).
  - change (interpret_frm N_structure env (All_frm z (closure zs phi))) with (forall v : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) z v env) (closure zs phi)).
    intros v. eapply IH.
Qed.

Lemma interpret_Ind (x : ivar) (phi : frm L_arith) (env : ivar -> nat)
  : interpret_frm N_structure env (Ind_frm x phi).
Proof.
  unfold Ind_frm.
  change (interpret_frm N_structure env (Imp_frm ?psi (Imp_frm ?phi' ?psi'))) with (interpret_frm N_structure env psi -> interpret_frm N_structure env phi' -> interpret_frm N_structure env psi').
  intros BASE STEP.
  change (interpret_frm N_structure env (All_frm x (Imp_frm phi ?psi))) with (forall v : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) x v env) phi -> interpret_frm N_structure (upd_env (STRUCTURE := N_structure) x v env) psi) in STEP.
  change (interpret_frm N_structure env (All_frm x phi)) with (forall v : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) x v env) phi).
  intros v. induction v as [ | v IH].
  - rewrite interpret_subst in BASE. rewrite interpret_frm_ext with (env' := fun z : ivar => interpret_trm N_structure env (one_subst x Zero z)); [exact BASE | ].
    intros z _. destruct (Nat.eq_dec z x) as [EQ | NE].
    + subst z. rewrite upd_env_same. rewrite one_subst_same. rewrite interpret_Zero. reflexivity.
    + rewrite upd_env_other by exact NE. unfold one_subst. rewrite cons_subst_other by exact NE. unfold nil_subst. rewrite interpret_Var. reflexivity.
  - pose proof (STEP v IH) as NEXT. rewrite interpret_subst in NEXT.
    rewrite interpret_frm_ext with (env' := fun z : ivar => interpret_trm N_structure (upd_env (STRUCTURE := N_structure) x v env) (one_subst x (Succ (Var_trm x)) z)); [exact NEXT | ].
    intros z _. destruct (Nat.eq_dec z x) as [EQ | NE].
    + subst z. rewrite upd_env_same. rewrite one_subst_same. rewrite interpret_Succ. rewrite interpret_Var. rewrite upd_env_same. reflexivity.
    + rewrite upd_env_other by exact NE. unfold one_subst. rewrite cons_subst_other by exact NE. unfold nil_subst. rewrite interpret_Var. rewrite upd_env_other by exact NE. reflexivity.
Qed.

Theorem N_models_PA_rec
  : N_model ⊧ PA_rec.
Proof.
  intros env phi IN. rewrite in_ofTheory_PA_rec_iff in IN. destruct IN as [AX _]. destruct AX as [IN | zs x psi EQ].
  - eapply N_models_Q. rewrite in_ofTheory_Q_iff. exact IN.
  - subst phi. eapply interpret_closure_intro. intros env'. eapply interpret_Ind.
Qed.

(** ** The axiom checker of [PA_rec] *)

#[local] Hint Resolve isPR2_node2 isPR1_node1 isPR1_tag_of isPR2_child isPR1_arity_of isPR1_code_fvs isPR1_is_frm_code isPR4_subst_check isPR2_one_sigma' : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_])) => simple eapply isPR1_compose with (f := fun a => node tag [a]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_; _])) => simple eapply isPR2_compose with (f := fun a => fun b => node tag [a; b]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (is_frm_code _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (is_frm_code c)) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (subst_check _ _ _ _))) => simple eapply isPR4_compose with (f := fun sigma => fun c => fun r => fun tr => Nat.b2n (subst_check sigma c r tr)) : pr.

(** [strip k c] removes [k] outer universal quantifiers from the code [c]; [all_prefix k c] checks that they are there. *)

Definition strip : nat -> nat -> nat :=
  primRec2 (fun c => c) (fun _ => fun acc => fun _ => child acc 1).

Definition all_prefix (k : nat) (c : nat) : bool :=
  ball (n := 1) (fun i => fun v => tag_of (strip i (v !! FZ)) =? 9) k (VCons 0 c VNil).

Corollary strip_O (c : nat)
  : strip 0 c = c.
Proof.
  reflexivity.
Qed.

Lemma strip_S (k : nat) (c : nat)
  : strip (S k) c = strip k (child c 1).
Proof.
  induction k as [ | k IH]; [reflexivity | ].
  change (strip (S (S k)) c) with (child (strip (S k) c) 1). rewrite IH. reflexivity.
Qed.

Lemma all_prefix_S (k : nat) (c : nat)
  : all_prefix (S k) c = true <-> (tag_of c = 9 /\ all_prefix k (child c 1) = true).
Proof.
  unfold all_prefix. rewrite ball_spec. rewrite ball_spec. simpl V.nth. split.
  - intros H. split.
    + assert (LT : 0 < S k) by lia. pose proof (H 0 LT) as H0. rewrite strip_O in H0. rewrite Nat.eqb_eq in H0. exact H0.
    + intros i LT. assert (LT' : S i < S k) by lia. pose proof (H (S i) LT') as Hi. rewrite strip_S in Hi. exact Hi.
  - intros [TAG H] i LT. destruct i as [ | i].
    + rewrite strip_O. rewrite Nat.eqb_eq. exact TAG.
    + rewrite strip_S. eapply H. lia.
Qed.

Corollary isPR2_strip
  : isPR2 strip.
Proof.
  unfold strip. eapply isPR2_primRec.
  - exact isPR1_id.
  - unfold isPR3. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR2_strip : pr.

Lemma isPR2_all_prefix
  : isPR2 (fun k => fun c => Nat.b2n (all_prefix k c)).
Proof.
  unfold isPR2, all_prefix.
  eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (ball (n := 1) (fun i => fun v => tag_of (strip i (v !! FZ)) =? 9) (V.head w) (V.tail w))) (VCons 1 (v !! FZ) (VCons 0 (v !! FS FZ) VNil))).
  - eapply isPR_compose with (gs := fun v => VCons 1 (v !! FZ) (VCons 0 (v !! FS FZ) VNil)) (h := fun w => Nat.b2n (ball (n := 1) (fun i => fun v => tag_of (strip i (v !! FZ)) =? 9) (V.head w) (V.tail w))).
    + eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
    + eapply isPR_ball. cbv beta. auto 30 with pr.
  - intros v. reflexivity.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (all_prefix _ _))) => simple eapply isPR2_compose with (f := fun k => fun c => Nat.b2n (all_prefix k c)) : pr.
#[local] Hint Resolve isPR2_all_prefix : pr.

Lemma code_frm_tag9 (p : frm L_arith)
  (TAG : tag_of (code_frm p) = 9)
  : exists y : ivar, exists p1 : frm L_arith, p = All_frm y p1.
Proof.
  destruct p as [R ts | t1 t2 | p1 | p1 p2 | y p1]; cbn [code_frm] in TAG; rewrite tag_of_node in TAG; try discriminate TAG.
  exists y, p1. reflexivity.
Qed.

Lemma closure_sound (k : nat)
  : forall p : frm L_arith, forall q : frm L_arith, all_prefix k (code_frm p) = true -> strip k (code_frm p) = code_frm q -> exists zs : list ivar, List.length zs = k /\ p = closure zs q.
Proof.
  induction k as [ | k IH]; intros p q PREFIX STRIP.
  - rewrite strip_O in STRIP. apply code_frm_inj in STRIP. subst q. exists []. split; [reflexivity | reflexivity].
  - rewrite all_prefix_S in PREFIX. destruct PREFIX as [TAG PREFIX]. obtain (y & p1 & EQ) with TAG by code_frm_tag9. subst p.
    cbn [code_frm] in PREFIX, STRIP. rewrite strip_S in STRIP. rewrite child_node in PREFIX, STRIP. cbn [List.nth] in PREFIX, STRIP.
    obtain (zs & LEN & EQ) with PREFIX STRIP by IH. exists (y :: zs). split; [simpl; lia | ]. subst p1. reflexivity.
Qed.

Lemma closure_complete (zs : list ivar) (q : frm L_arith)
  : all_prefix (List.length zs) (code_frm (closure zs q)) = true /\ strip (List.length zs) (code_frm (closure zs q)) = code_frm q.
Proof.
  induction zs as [ | z zs [PREFIX STRIP]].
  - split; [reflexivity | reflexivity].
  - simpl List.length. split.
    + rewrite all_prefix_S. split.
      * cbn [closure fold_right code_frm]. rewrite tag_of_node. reflexivity.
      * cbn [closure fold_right code_frm]. rewrite child_node. cbn [List.nth]. exact PREFIX.
    + rewrite strip_S. cbn [closure fold_right code_frm]. rewrite child_node. cbn [List.nth]. exact STRIP.
Qed.

Definition zero_code : nat :=
  node 1 [].

Definition succ_var_code (x : nat) : nat :=
  node 2 [node 0 [x]].

Definition ind_code (x : nat) (cphi : nat) (c0 : nat) (c1 : nat) : nat :=
  node 8 [c0; node 8 [node 9 [x; node 8 [cphi; c1]]; node 9 [x; cphi]]].

Corollary ind_code_spec (x : ivar) (phi : frm L_arith)
  : ind_code x (code_frm phi) (code_frm (subst_frm (one_subst x Zero) phi)) (code_frm (subst_frm (one_subst x (Succ (Var_trm x))) phi)) = code_frm (Ind_frm x phi).
Proof.
  reflexivity.
Qed.

Corollary isPR1_succ_var_code
  : isPR1 succ_var_code.
Proof.
  unfold isPR1, succ_var_code. auto 30 with pr.
Defined.

Corollary isPR4_ind_code
  : isPR4 ind_code.
Proof.
  unfold isPR4, ind_code. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR1_succ_var_code isPR4_ind_code : pr.

(** The witness of an induction axiom is the list code of [k; cphi; x; c0; c1; tr0; tr1]. *)

Definition ind_check (w : nat) (c : nat) : bool :=
  is_frm_code c && (code_fvs c =? 0) && all_prefix (lcode_nth w 0) c && is_frm_code (lcode_nth w 1) && (strip (lcode_nth w 0) c =? ind_code (lcode_nth w 2) (lcode_nth w 1) (lcode_nth w 3) (lcode_nth w 4)) && subst_check (one_sigma' (lcode_nth w 2) zero_code) (lcode_nth w 1) (lcode_nth w 3) (lcode_nth w 5) && subst_check (one_sigma' (lcode_nth w 2) (succ_var_code (lcode_nth w 2))) (lcode_nth w 1) (lcode_nth w 4) (lcode_nth w 6).

Definition PA_check (w : nat) (c : nat) : bool :=
  Q_check w c || ind_check w c.

Corollary isPR2_ind_check
  : isPR2 (fun w => fun c => Nat.b2n (ind_check w c)).
Proof.
  unfold isPR2, ind_check, zero_code. auto 40 with pr.
Defined.

Corollary PA_check_isPR
  : isPR2 (fun w => fun c => Nat.b2n (PA_check w c)).
Proof.
  unfold isPR2, PA_check. eapply isPR_orb with (b1 := fun v => Q_check (v !! FZ) (v !! FS FZ)) (b2 := fun v => ind_check (v !! FZ) (v !! FS FZ)); [exact Q_check_isPR | exact isPR2_ind_check].
Defined.

Corollary encode_list_nil_inv (xs : list nat)
  (EQ : encode_list id xs = 0)
  : xs = [].
Proof.
  destruct xs as [ | x xs]; [reflexivity | ]. rewrite encode_list_cons in EQ. pose proof (lcode_cons_gt x (encode_list id xs)) as LT. lia.
Qed.

Lemma ind_check_sound (w : nat) (c : nat)
  (CHECK : ind_check w c = true)
  : exists p : frm L_arith, code_frm p = c /\ p \in FolTheory.ofTheory PA_rec.
Proof.
  unfold ind_check in CHECK. repeat rewrite andb_true_iff in CHECK. destruct CHECK as [[[[[[FRM FVS] PREFIX] FRM1] STRIP] CHECK0] CHECK1].
  rewrite is_frm_code_iff in FRM, FRM1. destruct FRM as [p EQp]. destruct FRM1 as [phi EQphi]. subst c. rewrite <- EQphi in STRIP, CHECK0, CHECK1.
  rewrite Nat.eqb_eq in FVS, STRIP. rewrite code_fvs_frm in FVS. apply encode_list_nil_inv in FVS.
  unfold zero_code in CHECK0. rewrite <- code_Zero in CHECK0. rewrite <- one_sigma_eq in CHECK0. apply subst_check_one_sound in CHECK0.
  unfold succ_var_code in CHECK1. change (node 2 [node 0 [lcode_nth w 2]]) with (code_trm (Succ (Var_trm (lcode_nth w 2)))) in CHECK1. rewrite <- one_sigma_eq in CHECK1. apply subst_check_one_sound in CHECK1.
  rewrite CHECK0 in STRIP. rewrite CHECK1 in STRIP. rewrite ind_code_spec in STRIP.
  obtain (zs & _ & EQ) with PREFIX STRIP by closure_sound. exists p. split; [reflexivity | ].
  rewrite in_ofTheory_PA_rec_iff. split.
  - eapply PA_rec_axiom_ind with (zs := zs) (x := lcode_nth w 2) (phi := phi). exact EQ.
  - rewrite L.null_spec. exact FVS.
Qed.

Lemma ind_check_complete (zs : list ivar) (x : ivar) (phi : frm L_arith)
  (CLOSED : L.null (fvs_frm (closure zs (Ind_frm x phi))) = true)
  : ind_check (encode_list id [List.length zs; code_frm phi; x; code_frm (subst_frm (one_subst x Zero) phi); code_frm (subst_frm (one_subst x (Succ (Var_trm x))) phi); encode_list id (frm_trace (one_subst x Zero) (one_sigma x Zero) phi); encode_list id (frm_trace (one_subst x (Succ (Var_trm x))) (one_sigma x (Succ (Var_trm x))) phi)]) (code_frm (closure zs (Ind_frm x phi))) = true.
Proof.
  unfold ind_check. repeat rewrite lcode_nth_encode. cbn [List.nth]. pose proof (closure_complete zs (Ind_frm x phi)) as [PREFIX STRIP].
  repeat rewrite andb_true_iff. splits.
  - rewrite is_frm_code_iff. exists (closure zs (Ind_frm x phi)). reflexivity.
  - rewrite Nat.eqb_eq. rewrite code_fvs_frm. rewrite L.null_spec in CLOSED. rewrite CLOSED. reflexivity.
  - exact PREFIX.
  - rewrite is_frm_code_iff. exists phi. reflexivity.
  - rewrite Nat.eqb_eq. rewrite STRIP. rewrite ind_code_spec. reflexivity.
  - unfold zero_code. rewrite <- code_Zero. rewrite <- one_sigma_eq. eapply subst_check_one_complete.
  - unfold succ_var_code. change (node 2 [node 0 [x]]) with (code_trm (Succ (Var_trm x))). rewrite <- one_sigma_eq. eapply subst_check_one_complete.
Qed.

Lemma PA_check_spec (c : nat)
  : (exists w : nat, PA_check w c = true) <-> (exists p : frm L_arith, code_frm p = c /\ p \in FolTheory.ofTheory PA_rec).
Proof.
  unfold PA_check. split.
  - intros [w CHECK]. rewrite orb_true_iff in CHECK. destruct CHECK as [CHECK | CHECK].
    + assert (EX : exists w : nat, Q_check w c = true) by now exists w. rewrite Q_check_spec in EX. destruct EX as (p & EQ & IN).
      exists p. split; [exact EQ | ]. rewrite in_ofTheory_Q_iff in IN. rewrite in_ofTheory_PA_rec_iff. split.
      * eapply PA_rec_axiom_Q. exact IN.
      * eapply Q_frms_closed. exact IN.
    + eapply ind_check_sound. exact CHECK.
  - intros (p & EQ & IN). subst c. rewrite in_ofTheory_PA_rec_iff in IN. destruct IN as [AX CLOSED]. destruct AX as [IN | zs x phi EQ].
    + assert (IN' : exists p' : frm L_arith, code_frm p' = code_frm p /\ p' \in FolTheory.ofTheory Q).
      { exists p. split; [reflexivity | ]. rewrite in_ofTheory_Q_iff. exact IN. }
      rewrite <- Q_check_spec in IN'. destruct IN' as [w CHECK]. exists w. rewrite orb_true_iff. left. exact CHECK.
    + subst p. eexists. rewrite orb_true_iff. right. eapply ind_check_complete. exact CLOSED.
Qed.

Definition PA_axiomatization : axiomatization PA_rec :=
  {| ax_check := PA_check; ax_check_isPR := PA_check_isPR; ax_check_spec := PA_check_spec |}.

(** ** The incompleteness theorems for [PA_rec] *)

Corollary Godel1_PA_rec
  (CONSISTENT : FolTheory.consistent PA_rec)
  : FolTheory.ofTheory PA_rec ⊬ Godel_frm PA_axiomatization.
Proof.
  eapply Godel1_unprovable; [exact Q_subseteq_PA_rec | exact CONSISTENT].
Qed.

Corollary GodelRosser_PA_rec
  (CONSISTENT : FolTheory.consistent PA_rec)
  : FolTheory.ofTheory PA_rec ⊬ Rosser_frm PA_axiomatization /\ FolTheory.ofTheory PA_rec ⊬ Neg_frm (Rosser_frm PA_axiomatization).
Proof.
  eapply GodelRosser; [exact Q_subseteq_PA_rec | exact CONSISTENT].
Qed.

Corollary Kleene_PA_rec
  (CONSISTENT : FolTheory.consistent PA_rec)
  : FolTheory.ofTheory PA_rec ⊬ Kleene_frm PA_axiomatization /\ FolTheory.ofTheory PA_rec ⊬ Neg_frm (Kleene_frm PA_axiomatization).
Proof.
  eapply Kleene_incompleteness; [exact Q_subseteq_PA_rec | exact CONSISTENT].
Qed.

Corollary Church_PA_rec (dec : MuRec 1)
  (CONSISTENT : FolTheory.consistent PA_rec)
  (TOTAL : forall c : nat, exists y : nat, MuRecSpec 1 dec (VCons 0 c VNil) y)
  (DECIDES : forall p : frm L_arith, forall y : nat, MuRecSpec 1 dec (VCons 0 (code_frm p) VNil) y -> (y = 0 <-> FolTheory.ofTheory PA_rec ⊢ p))
  : False.
Proof.
  eapply Church; [exact Q_subseteq_PA_rec | exact CONSISTENT | exact TOTAL | exact DECIDES].
Qed.

Lemma PA_succ_add_one (t : trm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Eqn_frm (Succ t) (Plus t (Succ Zero)).
Proof.
  eapply proves_symmetry. eapply proves_transitivity with (t2 := Succ (Plus t Zero)).
  - eapply PA_from_Q. eapply Q4_inst.
  - eapply Succ_cong. eapply PA_from_Q. eapply Q3_inst.
Qed.
