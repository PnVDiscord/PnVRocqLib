Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Diagonal.

Import FolNotations.
Import FolHilbert.

Module Lob.

#[local] Infix "\in" := E.In.

Corollary Iff_fwd {L : language} (Gamma : ensemble (frm L)) (p : frm L) (p' : frm L)
  (IFF : Gamma ⊢ Iff_frm p p')
  : Gamma ⊢ Imp_frm p p'.
Proof.
  eapply ImplicationI. eapply BiconditionalE1; [ | eapply proves_insert_hyp]. eapply proves_insert. exact IFF.
Qed.

Corollary Iff_bwd {L : language} (Gamma : ensemble (frm L)) (p : frm L) (p' : frm L)
  (IFF : Gamma ⊢ Iff_frm p p')
  : Gamma ⊢ Imp_frm p' p.
Proof.
  eapply ImplicationI. eapply BiconditionalE2; [ | eapply proves_insert_hyp]. eapply proves_insert. exact IFF.
Qed.

Lemma Bot_frm_closed {L : language} (z : ivar)
  : is_free_in_frm z (@Bot_frm L) = false.
Proof.
  unfold Bot_frm. cbn [is_free_in_frm]. rewrite !is_free_in_trm_unfold.
  rewrite Nat.eqb_sym with (x := 0) (y := z). destruct (z =? 0); reflexivity.
Qed.

Section LOB.

Context {L : language}.
Variable numeral : nat -> trm L.
Variable code_frm : frm L -> nat.
Hypothesis numeral_closed : forall n : nat, forall z : ivar, is_free_in_trm z (numeral n) = false.

Definition Prov_at (Prov : frm L) (p : frm L) : frm L :=
  subst_frm (one_subst 1 (numeral (code_frm p))) Prov.

Variant derivability_conditions (T : FolTheory.Theory L) (Prov : frm L) : Prop :=
  | derivability_conditions_intro
    (D1 : forall p : frm L, FolTheory.ofTheory T ⊢ p -> FolTheory.ofTheory T ⊢ Prov_at Prov p)
    (D2 : forall p : frm L, forall p' : frm L, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at Prov (Imp_frm p p')) (Imp_frm (Prov_at Prov p) (Prov_at Prov p')))
    (D3 : forall p : frm L, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at Prov p) (Prov_at Prov (Prov_at Prov p)))
    : derivability_conditions T Prov.

Lemma derivability_conditions_proves_iff (T : FolTheory.Theory L) (T' : FolTheory.Theory L) (Prov : frm L)
  (EQUIV : forall p : frm L, FolTheory.ofTheory T ⊢ p <-> FolTheory.ofTheory T' ⊢ p)
  : derivability_conditions T Prov <-> derivability_conditions T' Prov.
Proof.
  split; intros [D1 D2 D3]; econs.
  - intros p PROVE. apply EQUIV. apply D1. now apply EQUIV.
  - intros p p'. apply EQUIV. apply D2.
  - intros p. apply EQUIV. apply D3.
  - intros p PROVE. apply EQUIV. apply D1. now apply EQUIV.
  - intros p p'. apply EQUIV. apply D2.
  - intros p. apply EQUIV. apply D3.
Qed.

(** The consistency statement [Consis_frm Prov] says that [Bot_frm] is not provable. *)

Definition Consis_frm (Prov : frm L) : frm L :=
  Neg_frm (Prov_at Prov Bot_frm).

Corollary Prov_at_closed (Prov : frm L) (p : frm L) (z : ivar)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  : is_free_in_frm z (Prov_at Prov p) = false.
Proof.
  unfold Prov_at. eapply Diagonal.closed_subst_one; [exact FREE | ]. intros z'. eapply numeral_closed.
Qed.

Lemma Imp_Prov_free (Prov : frm L) (p : frm L) (z : ivar)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  (FREEz : is_free_in_frm z (Imp_frm Prov p) = true)
  : z = 1.
Proof.
  cbn [is_free_in_frm] in FREEz. rewrite orb_true_iff in FREEz. destruct FREEz as [FREEz | FREEz].
  - eapply FREE. exact FREEz.
  - rewrite CLOSED in FREEz. discriminate FREEz.
Qed.

(** ** Substitution into a closed formula is an α-conversion *)

Corollary subst_closed_alpha (s : subst L) (p : frm L)
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  : subst_frm s p ≡ p.
Proof.
  eapply subst_nil_frm. intros x FREEx. rewrite CLOSED in FREEx. discriminate FREEx.
Qed.

Corollary Imp_alpha (Gamma : ensemble (frm L)) (p : frm L) (p' : frm L)
  (ALPHA : p ≡ p')
  : Gamma ⊢ Imp_frm p p'.
Proof.
  eapply ImplicationI. eapply alpha_hyp with (p := p); [ | exact ALPHA]. rewrite E.in_insert_iff. now left.
Qed.

Variable T : FolTheory.Theory L.
Variable fixed_point : frm L -> frm L.
Hypothesis diagonal_lemma : forall F : frm L, (forall z : ivar, is_free_in_frm z F = true -> z = 1) -> FolTheory.ofTheory T ⊢ Iff_frm (fixed_point F) (subst_frm (one_subst 1 (numeral (code_frm (fixed_point F)))) F).

(** ** Löb's theorem *)

Theorem Lob (Prov : frm L) (p : frm L)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  (HBL : derivability_conditions T Prov)
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  (REFLECT : FolTheory.ofTheory T ⊢ Imp_frm (Prov_at Prov p) p)
  : FolTheory.ofTheory T ⊢ p.
Proof.
  destruct HBL as [D1 D2 D3].
  set (Gamma := FolTheory.ofTheory T). fold Gamma in REFLECT, D1, D2, D3.
  set (lam := fixed_point (Imp_frm Prov p)).
  set (p' := subst_frm (one_subst 1 (numeral (code_frm lam))) p).
  assert (FREE' : forall z : ivar, is_free_in_frm z (Imp_frm Prov p) = true -> z = 1).
  { intros z FREEz. eapply Imp_Prov_free; [exact FREE | exact CLOSED | exact FREEz]. }
  assert (ALPHA : p' ≡ p).
  { eapply subst_closed_alpha. exact CLOSED. }
  pose proof (diagonal_lemma (Imp_frm Prov p) FREE') as FP. fold lam in FP.
  change (subst_frm (one_subst 1 (numeral (code_frm lam))) (Imp_frm Prov p)) with (Imp_frm (Prov_at Prov lam) p') in FP.
  fold Gamma in FP.
  obtain FWD with FP by Iff_fwd. obtain BWD with FP by Iff_bwd.
  obtain BOX1 with FWD by D1.
  pose proof (D2 lam (Imp_frm (Prov_at Prov lam) p')) as D2a. obtain BOX2 with D2a BOX1 by ImplicationE.
  pose proof (D2 (Prov_at Prov lam) p') as D2b. pose proof (D3 lam) as D3a.
  assert (BOX_P' : Gamma ⊢ Imp_frm (Prov_at Prov lam) (Prov_at Prov p')).
  { eapply ImplicationI.
    assert (H0 : E.insert (Prov_at Prov lam) Gamma ⊢ Prov_at Prov lam) by eapply proves_insert_hyp.
    assert (H1 : E.insert (Prov_at Prov lam) Gamma ⊢ Prov_at Prov (Imp_frm (Prov_at Prov lam) p')).
    { eapply ImplicationE; [ | exact H0]. eapply proves_insert. exact BOX2. }
    assert (H2 : E.insert (Prov_at Prov lam) Gamma ⊢ Prov_at Prov (Prov_at Prov lam)).
    { eapply ImplicationE; [ | exact H0]. eapply proves_insert. exact D3a. }
    eapply ImplicationE; [ | exact H2]. eapply ImplicationE; [ | exact H1]. eapply proves_insert. exact D2b.
  }
  assert (P'_P : Gamma ⊢ Imp_frm p' p).
  { eapply Imp_alpha. exact ALPHA. }
  assert (P_P' : Gamma ⊢ Imp_frm p p').
  { eapply Imp_alpha. symmetry. exact ALPHA. }
  obtain BOX3 with P'_P by D1. pose proof (D2 p' p) as D2c. obtain BOX4 with D2c BOX3 by ImplicationE.
  assert (LAM_P' : Gamma ⊢ Imp_frm (Prov_at Prov lam) p').
  { eapply ImplicationI.
    assert (H0 : E.insert (Prov_at Prov lam) Gamma ⊢ Prov_at Prov lam) by eapply proves_insert_hyp.
    assert (H1 : E.insert (Prov_at Prov lam) Gamma ⊢ Prov_at Prov p').
    { eapply ImplicationE; [ | exact H0]. eapply proves_insert. exact BOX_P'. }
    assert (H2 : E.insert (Prov_at Prov lam) Gamma ⊢ Prov_at Prov p).
    { eapply ImplicationE; [ | exact H1]. eapply proves_insert. exact BOX4. }
    assert (H3 : E.insert (Prov_at Prov lam) Gamma ⊢ p).
    { eapply ImplicationE; [ | exact H2]. eapply proves_insert. exact REFLECT. }
    eapply ImplicationE; [ | exact H3]. eapply proves_insert. exact P_P'.
  }
  obtain LAM with BWD LAM_P' by ImplicationE. obtain BOX_LAM with LAM by D1.
  obtain PROVE' with LAM_P' BOX_LAM by ImplicationE.
  eapply proves_alpha_proves; [exact PROVE' | exact ALPHA].
Qed.

(** ** The abstract second incompleteness theorem *)

Theorem Godel2_abstract (Prov : frm L)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  (HBL : derivability_conditions T Prov)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Consis_frm Prov.
Proof.
  intros PROVE. apply CONSISTENT.
  eapply Lob with (Prov := Prov); [exact FREE | exact HBL | eapply Bot_frm_closed | ].
  eapply ImplicationI. eapply ContradictionI with (A := Prov_at Prov Bot_frm); [eapply proves_insert_hyp | ].
  eapply proves_insert. exact PROVE.
Qed.

End LOB.

#[global] Arguments Prov_at {L} (numeral) (code_frm) (Prov) (p).
#[global] Arguments derivability_conditions {L} (numeral) (code_frm) (T) (Prov).
#[global] Arguments derivability_conditions_intro {L} (numeral) (code_frm) (T) (Prov) (D1) (D2) (D3).
#[global] Arguments Consis_frm {L} (numeral) (code_frm) (Prov).

End Lob.
