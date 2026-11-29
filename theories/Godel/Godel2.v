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
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.Godel1.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.Lob.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** * Gödel's second incompleteness theorem

  The abstract part follows Popescu and Traytel: for a provability formula
  [Prov] with the single free variable [1] satisfying the Hilbert–Bernays–Löb
  derivability conditions, Löb's theorem and the unprovability of the
  consistency statement follow from the diagonal lemma by propositional
  reasoning. For [Prov_frm A] the first condition is proved here; the other
  two are hypotheses of the concrete theorems. No classical axiom is used.
*)

(** ** The derivability conditions *)

(** [Prov_at Prov p] is [Prov] with the numeral of the code of [p] substituted for the variable [1]. *)

Definition Prov_at (Prov : frm L_arith) (p : frm L_arith) : frm L_arith :=
  subst_frm (one_subst 1 (numeral (code_frm p))) Prov.

Variant derivability_conditions (T : FolTheory.Theory L_arith) (Prov : frm L_arith) : Prop :=
  | derivability_conditions_intro
    (D1 : forall p : frm L_arith, FolTheory.ofTheory T ⊢ p -> FolTheory.ofTheory T ⊢ Prov_at Prov p)
    (D2 : forall p : frm L_arith, forall p' : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at Prov (Imp_frm p p')) (Imp_frm (Prov_at Prov p) (Prov_at Prov p')))
    (D3 : forall p : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at Prov p) (Prov_at Prov (Prov_at Prov p)))
    : derivability_conditions T Prov.

Lemma derivability_conditions_proves_iff (T : FolTheory.Theory L_arith) (T' : FolTheory.Theory L_arith) (Prov : frm L_arith)
  (EQUIV : forall p : frm L_arith, FolTheory.ofTheory T ⊢ p <-> FolTheory.ofTheory T' ⊢ p)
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

Definition Consis_frm (Prov : frm L_arith) : frm L_arith :=
  Neg_frm (Prov_at Prov Bot_frm).

Corollary Prov_at_closed (Prov : frm L_arith) (p : frm L_arith) (z : ivar)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  : is_free_in_frm z (Prov_at Prov p) = false.
Proof.
  unfold Prov_at. eapply closed_subst_one; [exact FREE | ]. intros z'. eapply numeral_closed.
Qed.

Lemma Imp_Prov_free (Prov : frm L_arith) (p : frm L_arith) (z : ivar)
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

Corollary subst_closed_alpha (s : subst L_arith) (p : frm L_arith)
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  : subst_frm s p ≡ p.
Proof.
  eapply subst_nil_frm. intros x FREEx. rewrite CLOSED in FREEx. discriminate FREEx.
Qed.

Corollary Imp_alpha (Gamma : ensemble (frm L_arith)) (p : frm L_arith) (p' : frm L_arith)
  (ALPHA : p ≡ p')
  : Gamma ⊢ Imp_frm p p'.
Proof.
  eapply ImplicationI. eapply alpha_hyp with (p := p); [ | exact ALPHA]. rewrite E.in_insert_iff. now left.
Qed.

(** ** Löb's theorem *)

Theorem Lob (T : FolTheory.Theory L_arith) (Prov : frm L_arith) (p : frm L_arith)
  (EXTENDS : Q \subseteq T)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  (HBL : derivability_conditions T Prov)
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  (REFLECT : FolTheory.ofTheory T ⊢ Imp_frm (Prov_at Prov p) p)
  : FolTheory.ofTheory T ⊢ p.
Proof.
  eapply Lob.Lob with (numeral := numeral) (code_frm := code_frm) (fixed_point := fixed_point) (Prov := Prov).
  - intros F FREE'. eapply extend_proves with (Gamma := FolTheory.ofTheory Q).
    + eapply ofTheory_mono. exact EXTENDS.
    + eapply diagonal_lemma. exact FREE'.
  - exact FREE.
  - destruct HBL as [D1 D2 D3]. econs; [exact D1 | exact D2 | exact D3].
  - exact CLOSED.
  - exact REFLECT.
Qed.

(** ** The abstract second incompleteness theorem *)

Theorem Godel2_abstract (T : FolTheory.Theory L_arith) (Prov : frm L_arith)
  (EXTENDS : Q \subseteq T)
  (FREE : forall z : ivar, is_free_in_frm z Prov = true -> z = 1)
  (HBL : derivability_conditions T Prov)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Consis_frm Prov.
Proof.
  intros PROVE. apply CONSISTENT.
  eapply Lob with (Prov := Prov); [exact EXTENDS | exact FREE | exact HBL | eapply Bot_frm_closed | ].
  eapply ImplicationI. eapply ContradictionI with (A := Prov_at Prov Bot_frm); [eapply proves_insert_hyp | ].
  eapply proves_insert. exact PROVE.
Qed.

(** ** The first derivability condition for [Prov_frm A] *)

Corollary Prov_frm_D1 (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith)
  (EXTENDS : Q \subseteq T)
  (PROVE : FolTheory.ofTheory T ⊢ p)
  : FolTheory.ofTheory T ⊢ Prov_at (Prov_frm A) p.
Proof.
  obtain EXT with EXTENDS by ofTheory_mono. eapply extend_proves; [exact EXT | ]. eapply Prov_true. exact PROVE.
Qed.

Corollary Prov_frm_HBL (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (D2 : forall p : frm L_arith, forall p' : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm p p')) (Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) p')))
  (D3 : forall p : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) (Prov_at (Prov_frm A) p)))
  : derivability_conditions T (Prov_frm A).
Proof.
  econs; [ | exact D2 | exact D3]. intros p PROVE. eapply Prov_frm_D1; [exact EXTENDS | exact PROVE].
Qed.

(** ** The second incompleteness theorem for [Prov_frm A] *)

Theorem Lob_Prov (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith)
  (EXTENDS : Q \subseteq T)
  (D2 : forall p : frm L_arith, forall p' : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm p p')) (Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) p')))
  (D3 : forall p : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) (Prov_at (Prov_frm A) p)))
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  (REFLECT : FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) p) p)
  : FolTheory.ofTheory T ⊢ p.
Proof.
  eapply Lob with (Prov := Prov_frm A); [exact EXTENDS | eapply Prov_frm_free | | exact CLOSED | exact REFLECT].
  eapply Prov_frm_HBL; [exact EXTENDS | exact D2 | exact D3].
Qed.

Theorem Godel2 (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (D2 : forall p : frm L_arith, forall p' : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm p p')) (Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) p')))
  (D3 : forall p : frm L_arith, FolTheory.ofTheory T ⊢ Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) (Prov_at (Prov_frm A) p)))
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Consis_frm (Prov_frm A).
Proof.
  eapply Godel2_abstract; [exact EXTENDS | eapply Prov_frm_free | | exact CONSISTENT].
  eapply Prov_frm_HBL; [exact EXTENDS | exact D2 | exact D3].
Qed.

(** ** The consistency statement is equivalent to the Gödel sentence *)

Theorem Consis_iff_Godel (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (HBL : derivability_conditions T (Prov_frm A))
  : FolTheory.ofTheory T ⊢ Iff_frm (Consis_frm (Prov_frm A)) (Godel_frm A).
Proof.
  destruct HBL as [D1 D2 D3]. obtain EXT with EXTENDS by ofTheory_mono.
  set (Gamma := FolTheory.ofTheory T). fold Gamma in EXT, D1, D2, D3.
  set (Box := Prov_at (Prov_frm A)). fold Box in D1, D2, D3.
  set (G := Godel_frm A).
  pose proof (Godel_fixed_point T A) as FP_Q. obtain FP with EXT FP_Q by extend_proves.
  change (Neg_frm (Godel_Prov A)) with (Neg_frm (Box G)) in FP. fold G in FP.
  obtain FWD with FP by Iff_fwd. obtain BWD with FP by Iff_bwd.
  assert (BOX_BOX_G : Gamma ⊢ Imp_frm (Box G) (Box Bot_frm)).
  { eapply ImplicationI.
    assert (H0 : E.insert (Box G) Gamma ⊢ Box G) by eapply proves_insert_hyp.
    assert (TAUT : Gamma ⊢ Imp_frm (Neg_frm (Box G)) (Imp_frm (Box G) Bot_frm)).
    { eapply ImplicationI. eapply ImplicationI. eapply ContradictionI with (A := Box G); [eapply proves_insert_hyp | ]. eapply proves_insert. eapply proves_insert_hyp. }
    obtain BOX1 with FWD by D1. pose proof (D2 G (Neg_frm (Box G))) as D2a. obtain BOX2 with D2a BOX1 by ImplicationE.
    obtain BOX3 with TAUT by D1. pose proof (D2 (Neg_frm (Box G)) (Imp_frm (Box G) Bot_frm)) as D2b. obtain BOX4 with D2b BOX3 by ImplicationE.
    pose proof (D2 (Box G) Bot_frm) as D2c. pose proof (D3 G) as D3a.
    assert (H1 : E.insert (Box G) Gamma ⊢ Box (Neg_frm (Box G))).
    { eapply ImplicationE; [ | exact H0]. eapply proves_insert. exact BOX2. }
    assert (H2 : E.insert (Box G) Gamma ⊢ Box (Imp_frm (Box G) Bot_frm)).
    { eapply ImplicationE; [ | exact H1]. eapply proves_insert. exact BOX4. }
    assert (H3 : E.insert (Box G) Gamma ⊢ Box (Box G)).
    { eapply ImplicationE; [ | exact H0]. eapply proves_insert. exact D3a. }
    eapply ImplicationE; [ | exact H3]. eapply ImplicationE; [ | exact H2]. eapply proves_insert. exact D2c.
  }
  assert (BOX_BOT_G : Gamma ⊢ Imp_frm (Box Bot_frm) (Box G)).
  { assert (EXFALSO : Gamma ⊢ Imp_frm Bot_frm G).
    { eapply ImplicationI. eapply ContradictionE. eapply proves_insert_hyp. }
    obtain BOX1 with EXFALSO by D1. pose proof (D2 Bot_frm G) as D2a. obtain BOX2 with D2a BOX1 by ImplicationE. exact BOX2.
  }
  eapply BiconditionalI.
  - eapply ImplicationE with (A := Neg_frm (Box G)).
    + eapply proves_insert. exact BWD.
    + eapply NegationI. eapply ContradictionI with (A := Box Bot_frm).
      * eapply ImplicationE; [ | eapply proves_insert_hyp]. do 2 eapply proves_insert. exact BOX_BOX_G.
      * eapply proves_insert. eapply proves_insert_hyp.
  - eapply NegationI. eapply ContradictionI with (A := Box G).
    + eapply ImplicationE; [ | eapply proves_insert_hyp]. do 2 eapply proves_insert. exact BOX_BOT_G.
    + eapply ImplicationE with (A := G).
      * do 2 eapply proves_insert. exact FWD.
      * eapply proves_insert. eapply proves_insert_hyp.
Qed.

Corollary Godel2' (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (HBL : derivability_conditions T (Prov_frm A))
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Consis_frm (Prov_frm A).
Proof.
  intros PROVE. eapply Godel1_unprovable; [exact EXTENDS | exact CONSISTENT | ].
  eapply BiconditionalE1; [ | exact PROVE]. eapply Consis_iff_Godel; [exact EXTENDS | exact HBL].
Qed.
