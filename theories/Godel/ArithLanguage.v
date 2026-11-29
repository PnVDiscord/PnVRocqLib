Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.FolEmbedding.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.

Import FolNotations.
Import FolHilbert.

Module ArithLanguage.

#[local] Infix "\in" := E.In.

Section ARITHMETIC_LANGUAGE.

Context {L : language}.
Variable E : FolEmbedding.embedding L_arith L.

(** Arithmetic proofs are transported along a signature inclusion.
    Computations about an extended language are represented in this fragment. *)
Definition numeral (n : nat) : trm L :=
  FolEmbedding.map_trm E (Arith1.numeral n).

Definition numeral_subst (env : ivar -> nat) : subst L :=
  fun x => numeral (env x).

Definition Q : FolTheory.Theory L :=
  FolEmbedding.map_theory E Arith1.Q.

Lemma Q_closed (p : frm L)
  (IN : p \in FolTheory.ofTheory Q)
  : L.null (fvs_frm p) = true.
Proof.
  unfold Q in IN. rewrite FolEmbedding.map_ofTheory in IN.
  rewrite E.in_image_iff in IN. destruct IN as (p' & -> & IN).
  rewrite FolEmbedding.map_fvs_frm. rewrite Arith1.in_ofTheory_Q_iff in IN.
  eapply Arith1.Q_frms_closed. exact IN.
Qed.

Lemma Q_is_not_free (x : ivar)
  : is_not_free_in_frms x (FolTheory.ofTheory Q).
Proof.
  intros p IN. unfold Q in IN. rewrite FolEmbedding.map_ofTheory in IN.
  rewrite E.in_image_iff in IN. destruct IN as (p' & -> & IN).
  rewrite FolEmbedding.map_is_free_in_frm. eapply Arith1.Q_is_not_free. exact IN.
Qed.

Corollary Q_proves (p : frm L_arith)
  (PROVE : FolTheory.ofTheory Arith1.Q ⊢ p)
  : FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E p.
Proof.
  eapply FolEmbedding.map_theory_proves. exact PROVE.
Qed.

Corollary numeral_closed (z : ivar) (n : nat)
  : is_free_in_trm z (numeral n) = false.
Proof.
  unfold numeral. rewrite FolEmbedding.map_is_free_in_trm. eapply Arith1.numeral_closed.
Qed.

Corollary subst_trm_numeral (s : subst L) (n : nat)
  : subst_trm s (numeral n) = numeral n.
Proof.
  eapply subst_nil_trm. intros x FREE. rewrite numeral_closed in FREE. discriminate FREE.
Qed.

Corollary map_numeral_subst_frm (env : ivar -> nat) (p : frm L_arith)
  : FolEmbedding.map_frm E (subst_frm (Arith1.numeral_subst env) p) = subst_frm (numeral_subst env) (FolEmbedding.map_frm E p).
Proof.
  eapply FolEmbedding.map_subst_frm.
Qed.

Corollary map_numeral_subst_trm (env : ivar -> nat) (t : trm L_arith)
  : FolEmbedding.map_trm E (subst_trm (Arith1.numeral_subst env) t) = subst_trm (numeral_subst env) (FolEmbedding.map_trm E t).
Proof.
  eapply FolEmbedding.map_subst_trm.
Qed.

Lemma map_cons_numeral_subst_frm (x : ivar) (y : ivar) (env : ivar -> nat) (p : frm L_arith)
  : FolEmbedding.map_frm E (subst_frm (cons_subst x (Var_trm y) (Arith1.numeral_subst env)) p) = subst_frm (cons_subst x (Var_trm y) (numeral_subst env)) (FolEmbedding.map_frm E p).
Proof.
  rewrite FolEmbedding.map_subst_frm. eapply equiv_subst_in_frm_implies_subst_frm_same.
  intros z. rewrite FolEmbedding.map_cons_subst. reflexivity.
Qed.

Definition repr_frm {k : nat} (p : MuRec k) : frm L :=
  FolEmbedding.map_frm E (Arith1.repr_frm p).

Corollary repr_frm_true (k : nat) (p : MuRec k) (env : ivar -> nat)
  (SPEC : MuRecSpec k p (vec_of_fun k env) (env k))
  : FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst env) (repr_frm p).
Proof.
  unfold repr_frm. rewrite <- map_numeral_subst_frm. eapply Q_proves.
  eapply Arith1.repr_frm_true. exact SPEC.
Qed.

Corollary repr_frm_false (k : nat) (p : MuRec k) (env : ivar -> nat) (m : nat)
  (SPEC : MuRecSpec k p (vec_of_fun k env) m)
  (NE : env k <> m)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (numeral_subst env) (repr_frm p)).
Proof.
  unfold repr_frm. rewrite <- map_numeral_subst_frm.
  change (FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E (Neg_frm (subst_frm (Arith1.numeral_subst env) (Arith1.repr_frm p)))).
  eapply Q_proves. eapply Arith1.repr_frm_false; [exact SPEC | exact NE].
Qed.

Corollary repr_frm_unique (k : nat) (p : MuRec k) (env : ivar -> nat) (m : nat) (y : ivar)
  (SPEC : MuRecSpec k p (vec_of_fun k env) m)
  : FolTheory.ofTheory Q ⊢ Imp_frm (subst_frm (cons_subst k (Var_trm y) (numeral_subst env)) (repr_frm p)) (Eqn_frm (Var_trm y) (numeral m)).
Proof.
  unfold repr_frm. rewrite <- map_cons_numeral_subst_frm.
  change (FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E (Imp_frm (subst_frm (cons_subst k (Var_trm y) (Arith1.numeral_subst env)) (Arith1.repr_frm p)) (Eqn_frm (Var_trm y) (Arith1.numeral m)))).
  eapply Q_proves. eapply Arith1.repr_frm_unique. exact SPEC.
Qed.

End ARITHMETIC_LANGUAGE.

#[global] Arguments numeral {L} (E) (n).
#[global] Arguments numeral_subst {L} (E) (env).
#[global] Arguments Q {L} (E).
#[global] Arguments repr_frm {L} (E) {k} (p).

End ArithLanguage.
