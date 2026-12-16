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

Import ListNotations.
Import FolNotations.
Import FolHilbert.
Import (notations) FolModel.

(** The proofs below use the public Prf lemmas without expanding the
    checker program into its representing formula. *)
#[local] Opaque Prf_frm.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** * Gödel's first incompleteness theorem

  No classical axiom is used here. Soundness of [⊢] is carried as the
  hypothesis [SOUND] of the section [WITH_SOUNDNESS] and is discharged in
  [ClassicalGodel.v].
*)

Lemma ofTheory_mono (T : FolTheory.Theory L_arith) (T' : FolTheory.Theory L_arith)
  (SUBSET : T \subseteq T')
  : FolTheory.ofTheory T \subseteq FolTheory.ofTheory T'.
Proof.
  intros p IN. unfold FolTheory.ofTheory in IN |- *. rewrite E.in_image_iff in IN |- *.
  destruct IN as (sigma & EQ & IN). exists sigma. split; [exact EQ | ]. eapply SUBSET. exact IN.
Qed.

Corollary Iff_fwd (Gamma : ensemble (frm L_arith)) (A : frm L_arith) (B : frm L_arith)
  (IFF : Gamma ⊢ Iff_frm A B)
  : Gamma ⊢ Imp_frm A B.
Proof.
  eapply ImplicationI. eapply BiconditionalE1; [ | eapply proves_insert_hyp]. eapply proves_insert. exact IFF.
Qed.

Corollary Iff_bwd (Gamma : ensemble (frm L_arith)) (A : frm L_arith) (B : frm L_arith)
  (IFF : Gamma ⊢ Iff_frm A B)
  : Gamma ⊢ Imp_frm B A.
Proof.
  eapply ImplicationI. eapply BiconditionalE2; [ | eapply proves_insert_hyp]. eapply proves_insert. exact IFF.
Qed.

(** ** The Gödel sentence *)

Definition Godel_frm (T : FolTheory.Theory L_arith) (A : axiomatization T) : frm L_arith :=
  fixed_point (Neg_frm (Prov_frm A)).

Definition Godel_Prov (T : FolTheory.Theory L_arith) (A : axiomatization T) : frm L_arith :=
  subst_frm (one_subst 1 (numeral (code_frm (Godel_frm T A)))) (Prov_frm A).

#[global] Arguments Godel_frm {T}.
#[global] Arguments Godel_Prov {T}.

Corollary Neg_Prov_free (T : FolTheory.Theory L_arith) (A : axiomatization T) (z : ivar)
  (FREE : is_free_in_frm z (Neg_frm (Prov_frm A)) = true)
  : z = 1.
Proof.
  cbn [is_free_in_frm] in FREE. eapply Prov_frm_free. exact FREE.
Qed.

Corollary Godel_frm_closed (T : FolTheory.Theory L_arith) (A : axiomatization T) (z : ivar)
  : is_free_in_frm z (Godel_frm A) = false.
Proof.
  unfold Godel_frm. eapply fixed_point_closed. intros z' FREE. eapply Neg_Prov_free. exact FREE.
Qed.

Lemma Godel_frm_sentence (T : FolTheory.Theory L_arith) (A : axiomatization T)
  : L.null (fvs_frm (Godel_frm A)) = true.
Proof.
  destruct (fvs_frm (Godel_frm A)) as [ | z zs] eqn: E; [reflexivity | ]. exfalso.
  assert (IN : In z (fvs_frm (Godel_frm A))).
  { rewrite E. now left. }
  rewrite fv_is_free_in_frm in IN. rewrite Godel_frm_closed in IN. discriminate IN.
Qed.

Definition Godel_sentence (T : FolTheory.Theory L_arith) (A : axiomatization T) : sentence L_arith :=
  @exist (frm L_arith) (fun p : frm L_arith => L.null (fvs_frm p) = true) (Godel_frm A) (Godel_frm_sentence T A).

#[global] Arguments Godel_sentence {T}.

Corollary Godel_fixed_point (T : FolTheory.Theory L_arith) (A : axiomatization T)
  : FolTheory.ofTheory Q ⊢ Iff_frm (Godel_frm A) (Neg_frm (Godel_Prov A)).
Proof.
  exact (diagonal_lemma (Neg_frm (Prov_frm A)) (Neg_Prov_free T A)).
Qed.

Lemma Prov_true (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith)
  (PROVE : FolTheory.ofTheory T ⊢ p)
  : FolTheory.ofTheory Q ⊢ subst_frm (one_subst 1 (numeral (code_frm p))) (Prov_frm A).
Proof.
  pose proof (Prf_true T A p PROVE) as [q HQ]. rewrite Prov_subst.
  eapply ExistentialI with (t := numeral q). rewrite prov_body_inst. exact HQ.
Qed.

Corollary Prov_false (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith) (q : nat)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ p)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (one_subst (prov_chi A (code_frm p)) (numeral q)) (prov_body A (code_frm p))).
Proof.
  rewrite prov_body_inst. eapply Prf_false. exact NOT_PROVE.
Qed.

Corollary Godel_Prov_true (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (PROVE : FolTheory.ofTheory T ⊢ Godel_frm A)
  : FolTheory.ofTheory Q ⊢ Godel_Prov A.
Proof.
  eapply Prov_true. exact PROVE.
Qed.

Corollary Godel_Prov_false (T : FolTheory.Theory L_arith) (A : axiomatization T) (q : nat)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ Godel_frm A)
  : FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (one_subst (prov_chi A (code_frm (Godel_frm A))) (numeral q)) (prov_body A (code_frm (Godel_frm A)))).
Proof.
  eapply Prov_false. exact NOT_PROVE.
Qed.

(** ** The syntactic half *)

Theorem Godel1_unprovable (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Godel_frm A.
Proof.
  intros PROVE. apply CONSISTENT.
  obtain SUBSET with EXTENDS by ofTheory_mono. pose proof (Godel_fixed_point T A) as FP_Q. obtain FP with SUBSET FP_Q by extend_proves.
  eapply ContradictionI with (A := Godel_Prov A).
  - eapply extend_proves; [exact SUBSET | exact (Godel_Prov_true _ _ PROVE)].
  - eapply BiconditionalE1; [exact FP | exact PROVE].
Qed.

(** ** The ω-consistency half *)

Variant omega_consistent (T : FolTheory.Theory L_arith) : Prop :=
  | omega_consistent_intro
    (CONSISTENT : FolTheory.consistent T)
    (OMEGA : forall x : ivar, forall phi : frm L_arith, FolTheory.ofTheory T ⊢ Exs_frm x phi -> (forall k : nat, FolTheory.ofTheory T ⊢ Neg_frm (subst_frm (one_subst x (numeral k)) phi)) -> False)
    : omega_consistent T.

Theorem Godel1_omega (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (OMEGA : omega_consistent T)
  : FolTheory.ofTheory T ⊬ Neg_frm (Godel_frm A).
Proof.
  intros PROVE. destruct OMEGA as [CONSISTENT OMEGA].
  pose proof (Godel1_unprovable T A EXTENDS CONSISTENT) as NOT_G.
  obtain SUBSET with EXTENDS by ofTheory_mono. pose proof (Godel_fixed_point T A) as FP_Q. obtain FP with SUBSET FP_Q by extend_proves.
  assert (PROV : FolTheory.ofTheory T ⊢ Godel_Prov A).
  { eapply NegationE. eapply ContradictionI with (A := Godel_frm A).
    - eapply BiconditionalE2; [ | eapply proves_insert_hyp]. eapply proves_insert. exact FP.
    - eapply proves_insert. exact PROVE.
  }
  unfold Godel_Prov in PROV. rewrite Prov_subst in PROV.
  eapply OMEGA; [exact PROV | ]. intros k.
  eapply extend_proves; [exact SUBSET | exact (Godel_Prov_false _ _ _ NOT_G)].
Qed.

(** ** The semantic half, with soundness of [⊢] as a hypothesis *)

Section WITH_SOUNDNESS.

Hypothesis SOUND : forall Gamma : ensemble (frm L_arith), forall phi : frm L_arith, Gamma ⊢ phi -> Gamma ⊨ phi.

Corollary Q_sound (phi : frm L_arith) (env : ivar -> nat)
  (PROVE : FolTheory.ofTheory Q ⊢ phi)
  : interpret_frm N_structure env phi.
Proof.
  exact (SOUND _ _ PROVE N_structure env (N_models_Q env)).
Qed.

Lemma models_consistent (T : FolTheory.Theory L_arith)
  (MODEL : N_model ⊧ T)
  : FolTheory.consistent T.
Proof.
  intros PROVE. pose proof (SOUND _ _ PROVE N_structure (fun _ : ivar => 0) (MODEL (fun _ : ivar => 0))) as BOT.
  unfold satisfies_frm in BOT. unfold Bot_frm in BOT.
  change (interpret_frm N_structure (fun _ : ivar => 0) (Neg_frm (All_frm 0 (Eqn_frm (Var_trm 0) (Var_trm 0))))) with (~ forall v : nat, interpret_frm N_structure (upd_env (STRUCTURE := N_structure) 0 v (fun _ : ivar => 0)) (Eqn_frm (Var_trm 0) (Var_trm 0))) in BOT.
  apply BOT. intros v. rewrite interpret_Eqn. reflexivity.
Qed.

Lemma Prov_refuted (T : FolTheory.Theory L_arith) (A : axiomatization T) (phi : frm L_arith) (env : ivar -> nat)
  (NOT_PROVE : FolTheory.ofTheory T ⊬ phi)
  : ~ interpret_frm N_structure env (subst_frm (one_subst 1 (numeral (code_frm phi))) (Prov_frm A)).
Proof.
  rewrite Prov_subst. unfold Exs_frm.
  set (chi := prov_chi A (code_frm phi)). set (body := prov_body A (code_frm phi)).
  change (interpret_frm N_structure env (Neg_frm (All_frm chi (Neg_frm body)))) with (~ forall v : nat, ~ interpret_frm N_structure (upd_env (STRUCTURE := N_structure) chi v env) body).
  intros H. apply H. intros v BODY.
  pose proof (Q_sound _ env (Prov_false T A phi v NOT_PROVE)) as NB. fold chi in NB. fold body in NB.
  change (interpret_frm N_structure env (Neg_frm (subst_frm (one_subst chi (numeral v)) body))) with (~ interpret_frm N_structure env (subst_frm (one_subst chi (numeral v)) body)) in NB.
  apply NB. rewrite interpret_subst. rewrite interpret_frm_ext with (env' := upd_env (STRUCTURE := N_structure) chi v env); [exact BODY | ].
  intros z _. destruct (Nat.eq_dec z chi) as [EQ | NE].
  - subst z. rewrite one_subst_same. rewrite upd_env_same. eapply interpret_numeral.
  - unfold one_subst. rewrite cons_subst_other by exact NE. rewrite upd_env_other by exact NE. unfold nil_subst. eapply interpret_Var.
Qed.

Corollary Godel_Prov_refuted (T : FolTheory.Theory L_arith) (A : axiomatization T) (env : ivar -> nat)
  (NOT_G : FolTheory.ofTheory T ⊬ Godel_frm A)
  : ~ interpret_frm N_structure env (Godel_Prov A).
Proof.
  eapply Prov_refuted. exact NOT_G.
Qed.

Theorem Godel1_true (T : FolTheory.Theory L_arith) (A : axiomatization T) (env : ivar -> nat)
  (EXTENDS : Q \subseteq T)
  (MODEL : N_model ⊧ T)
  : interpret_frm N_structure env (Godel_frm A).
Proof.
  pose proof (Godel1_unprovable T A EXTENDS (models_consistent T MODEL)) as NOT_G.
  pose proof (Q_sound _ env (Iff_bwd _ _ _ (Godel_fixed_point T A))) as IMP.
  change (interpret_frm N_structure env (Imp_frm (Neg_frm (Godel_Prov A)) (Godel_frm A))) with (interpret_frm N_structure env (Neg_frm (Godel_Prov A)) -> interpret_frm N_structure env (Godel_frm A)) in IMP.
  apply IMP. change (interpret_frm N_structure env (Neg_frm (Godel_Prov A))) with (~ interpret_frm N_structure env (Godel_Prov A)).
  eapply Godel_Prov_refuted. exact NOT_G.
Qed.

Theorem Godel1_unrefutable (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (MODEL : N_model ⊧ T)
  : FolTheory.ofTheory T ⊬ Neg_frm (Godel_frm A).
Proof.
  intros PROVE. pose proof (SOUND _ _ PROVE N_structure (fun _ : ivar => 0) (MODEL (fun _ : ivar => 0))) as NEG.
  unfold satisfies_frm in NEG.
  change (interpret_frm N_structure (fun _ : ivar => 0) (Neg_frm (Godel_frm A))) with (~ interpret_frm N_structure (fun _ : ivar => 0) (Godel_frm A)) in NEG.
  apply NEG. eapply Godel1_true; [exact EXTENDS | exact MODEL].
Qed.

Theorem Godel1 (T : FolTheory.Theory L_arith) (A : axiomatization T)
  (EXTENDS : Q \subseteq T)
  (MODEL : N_model ⊧ T)
  : FolTheory.ofTheory T ⊬ Godel_frm A /\ FolTheory.ofTheory T ⊬ Neg_frm (Godel_frm A) /\ Godel_sentence A \in FolModel.Th N_model.
Proof.
  obtain CONSISTENT with MODEL by models_consistent. splits.
  - eapply Godel1_unprovable; [exact EXTENDS | exact CONSISTENT].
  - eapply Godel1_unrefutable; [exact EXTENDS | exact MODEL].
  - exists (fun _ : ivar => 0). eapply Godel1_true; [exact EXTENDS | exact MODEL].
Qed.

(** ** Tarski's theorem on the undefinability of truth *)

Theorem Tarski (Tr : frm L_arith)
  (FREE : forall z : ivar, is_free_in_frm z Tr = true -> z = 1)
  (TRUTH : forall phi : frm L_arith, (forall z : ivar, is_free_in_frm z phi = false) -> forall env : ivar -> nat, interpret_frm N_structure env phi <-> interpret_frm N_structure env (subst_frm (one_subst 1 (numeral (code_frm phi))) Tr))
  : False.
Proof.
  assert (FREE' : forall z : ivar, is_free_in_frm z (Neg_frm Tr) = true -> z = 1).
  { intros z F. cbn [is_free_in_frm] in F. exact (FREE z F). }
  set (lam := fixed_point (Neg_frm Tr)). set (env := fun _ : ivar => 0).
  obtain FP with FREE' by diagonal_lemma. fold lam in FP.
  pose proof (Q_sound _ env (Iff_fwd _ _ _ FP)) as FWD.
  pose proof (Q_sound _ env (Iff_bwd _ _ _ FP)) as BWD.
  change (interpret_frm N_structure env (Imp_frm lam (subst_frm (one_subst 1 (numeral (code_frm lam))) (Neg_frm Tr)))) with (interpret_frm N_structure env lam -> ~ interpret_frm N_structure env (subst_frm (one_subst 1 (numeral (code_frm lam))) Tr)) in FWD.
  change (interpret_frm N_structure env (Imp_frm (subst_frm (one_subst 1 (numeral (code_frm lam))) (Neg_frm Tr)) lam)) with (~ interpret_frm N_structure env (subst_frm (one_subst 1 (numeral (code_frm lam))) Tr) -> interpret_frm N_structure env lam) in BWD.
  pose proof (TRUTH lam (fun z => fixed_point_closed (Neg_frm Tr) z FREE') env) as EQ.
  assert (NP : ~ interpret_frm N_structure env lam).
  { intros P. apply FWD; [exact P | ]. apply EQ. exact P. }
  apply NP. apply BWD. intros Q'. apply NP. apply EQ. exact Q'.
Qed.

End WITH_SOUNDNESS.
