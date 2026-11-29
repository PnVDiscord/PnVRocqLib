Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Logic.FolEmbedding.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.ArithLanguage.
Require Import PnV.Godel.FolCoding.
Require Import PnV.Godel.GodelLanguage.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

Module GodelLanguageRosser.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Section LANGUAGE.

Context {L : language}.
Variable E : FolEmbedding.embedding L_arith L.
Variable C : FolCoding.syntax L.

#[local] Abbreviation numeral := (ArithLanguage.numeral E).
#[local] Abbreviation numeral_subst := (ArithLanguage.numeral_subst E).
#[local] Abbreviation Q := (ArithLanguage.Q E).
#[local] Abbreviation code_frm := (C.(FolCoding.code_frm)).
#[local] Abbreviation Prf_frm := (GodelLanguage.Prf_frm E C).
#[local] Abbreviation Prf_frm_free := (GodelLanguage.Prf_frm_free E C).
#[local] Abbreviation Prf_true := (GodelLanguage.Prf_true E C).
#[local] Abbreviation Prf_false := (GodelLanguage.Prf_false E C).
#[local] Abbreviation fixed_point := (GodelLanguage.fixed_point E C).
#[local] Abbreviation fixed_point_closed := (GodelLanguage.fixed_point_closed E C).
#[local] Abbreviation diagonal_lemma := (GodelLanguage.diagonal_lemma E C).
#[local] Abbreviation numeral_closed := (ArithLanguage.numeral_closed E).
#[local] Abbreviation subst_trm_numeral := (ArithLanguage.subst_trm_numeral E).
#[local] Abbreviation ofTheory_mono := (@GodelLanguage.ofTheory_mono L).
#[local] Abbreviation exs_chi := (@GodelLanguage.exs_chi L).
#[local] Abbreviation exs_subst := (@GodelLanguage.exs_subst L).
#[local] Abbreviation exs_body_inst := (@GodelLanguage.exs_body_inst L).
#[local] Opaque GodelLanguage.Prf_frm.

Definition Zero : trm L :=
  FolEmbedding.map_trm E Arith1.Zero.

Definition Succ (t : trm L) : trm L :=
  Fun_trm (E.(FolEmbedding.function_map) Succ_sym) (FolEmbedding.cast_trms (E.(FolEmbedding.function_arity) Succ_sym) (S_trms 0 t O_trms)).

Definition Lt (t : trm L) (t' : trm L) : frm L :=
  Rel_frm (E.(FolEmbedding.relation_map) Lt_sym) (FolEmbedding.cast_trms (E.(FolEmbedding.relation_arity) Lt_sym) (S_trms 1 t (S_trms 0 t' O_trms))).

Definition bounded_Exs (y : ivar) (t : trm L) (p : frm L) : frm L :=
  Neg_frm (All_frm y (Imp_frm (Lt (Var_trm y) t) (Neg_frm p))).

Corollary subst_trm_Var' (s : subst L) (x : ivar)
  : subst_trm s (Var_trm x) = s x.
Proof.
  rewrite subst_trm_unfold. reflexivity.
Qed.

Corollary is_free_in_trm_Var (z : ivar) (y : ivar)
  : is_free_in_trm z (@Var_trm L y) = Nat.eqb y z.
Proof.
  rewrite is_free_in_trm_unfold. reflexivity.
Qed.

Corollary is_free_in_trm_Var' (z : ivar) (y : ivar)
  (NE : z <> y)
  : is_free_in_trm z (@Var_trm L y) = false.
Proof.
  rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
Qed.

Lemma free_cast (z : ivar) (n : nat) (n' : nat) (EQ : n = n') (ts : trms L n)
  : is_free_in_trms z (FolEmbedding.cast_trms EQ ts) = is_free_in_trms z ts.
Proof.
  destruct EQ. reflexivity.
Qed.

Corollary subst_trm_Succ (s : subst L) (t : trm L)
  : subst_trm s (Succ t) = Succ (subst_trm s t).
Proof.
  unfold Succ. rewrite subst_trm_unfold, FolEmbedding.subst_cast_trms, !subst_trms_unfold. reflexivity.
Qed.

Corollary subst_frm_Lt (s : subst L) (t : trm L) (t' : trm L)
  : subst_frm s (Lt t t') = Lt (subst_trm s t) (subst_trm s t').
Proof.
  unfold Lt. rewrite subst_frm_unfold, FolEmbedding.subst_cast_trms, !subst_trms_unfold. reflexivity.
Qed.

Corollary is_free_in_trm_Succ (z : ivar) (t : trm L)
  : is_free_in_trm z (Succ t) = is_free_in_trm z t.
Proof.
  unfold Succ. rewrite is_free_in_trm_unfold, free_cast, !is_free_in_trms_unfold, orb_false_r. reflexivity.
Qed.

Corollary is_free_in_trm_Succ_Var (z : ivar) (y : ivar)
  (NE : z <> y)
  : is_free_in_trm z (Succ (Var_trm y)) = false.
Proof.
  rewrite is_free_in_trm_Succ. now apply is_free_in_trm_Var'.
Qed.

Corollary is_free_in_frm_Lt (z : ivar) (t : trm L) (t' : trm L)
  : is_free_in_frm z (Lt t t') = is_free_in_trm z t || is_free_in_trm z t'.
Proof.
  unfold Lt. rewrite is_free_in_frm_unfold, free_cast, !is_free_in_trms_unfold, orb_false_r. reflexivity.
Qed.

Lemma Q7_inst (t : trm L)
  : FolTheory.ofTheory Q ⊢ Neg_frm (Lt t Zero).
Proof.
  assert (AX : FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E Q7_frm).
  { eapply ArithLanguage.Q_proves. eapply Q_axiom. do 6 right. left. reflexivity. }
  pose proof (for_All_E 0 t _ _ AX) as H. simpl FolEmbedding.map_frm in H.
  change (FolTheory.ofTheory Q ⊢ Neg_frm (subst_frm (one_subst 0 t) (Lt (Var_trm 0) Zero))) in H.
  rewrite subst_frm_Lt, subst_trm_Var', one_subst_same in H.
  change Zero with (numeral 0) in H. now rewrite subst_trm_numeral in H.
Qed.

Corollary subst_Iff (s : subst L) (p : frm L) (p' : frm L)
  : subst_frm s (Iff_frm p p') = Iff_frm (subst_frm s p) (subst_frm s p').
Proof.
  reflexivity.
Qed.

Corollary subst_Dis (s : subst L) (p : frm L) (p' : frm L)
  : subst_frm s (Dis_frm p p') = Dis_frm (subst_frm s p) (subst_frm s p').
Proof.
  reflexivity.
Qed.

Corollary subst_Eqn (s : subst L) (t : trm L) (t' : trm L)
  : subst_frm s (Eqn_frm t t') = Eqn_frm (subst_trm s t) (subst_trm s t').
Proof.
  reflexivity.
Qed.

Lemma Q8_inst (t : trm L) (t' : trm L)
  : FolTheory.ofTheory Q ⊢ Iff_frm (Lt t (Succ t')) (Dis_frm (Lt t t') (Eqn_frm t t')).
Proof.
  assert (AX : FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E Q8_frm).
  { eapply ArithLanguage.Q_proves. eapply Q_axiom. do 7 right. left. reflexivity. }
  pose proof (for_All_E2 _ 0 1 _ t t' AX) as H.
  change (FolTheory.ofTheory Q ⊢ subst_frm (cons_subst 1 t' (one_subst 0 t)) (Iff_frm (Lt (Var_trm 0) (Succ (Var_trm 1))) (Dis_frm (Lt (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) (Var_trm 1))))) in H.
  rewrite subst_Iff, subst_Dis, subst_Eqn in H.
  rewrite !subst_frm_Lt, !subst_trm_Succ, !subst_trm_Var', !cons_subst_same in H.
  rewrite !cons_subst_other in H by lia. now rewrite !one_subst_same in H.
Qed.

Lemma Q9_inst (t : trm L) (t' : trm L)
  : FolTheory.ofTheory Q ⊢ Dis_frm (Lt t t') (Dis_frm (Eqn_frm t t') (Lt t' t)).
Proof.
  assert (AX : FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E Q9_frm).
  { eapply ArithLanguage.Q_proves. eapply Q_axiom. do 8 right. left. reflexivity. }
  pose proof (for_All_E2 _ 0 1 _ t t' AX) as H.
  change (FolTheory.ofTheory Q ⊢ subst_frm (cons_subst 1 t' (one_subst 0 t)) (Dis_frm (Lt (Var_trm 0) (Var_trm 1)) (Dis_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Lt (Var_trm 1) (Var_trm 0))))) in H.
  rewrite !subst_Dis, subst_Eqn in H. rewrite !subst_frm_Lt, !subst_trm_Var', !cons_subst_same in H.
  rewrite !cons_subst_other in H by lia. now rewrite !one_subst_same in H.
Qed.

Lemma Q_bounded_All_I (Gamma : ensemble (frm L)) (x : ivar) (n : nat) (p : frm L)
  (EXTENDS : FolTheory.ofTheory Q \subseteq Gamma)
  (INSTANCES : forall i : nat, i < n -> Gamma ⊢ subst_frm (one_subst x (numeral i)) p)
  : Gamma ⊢ Imp_frm (Lt (Var_trm x) (numeral n)) p.
Proof.
  induction n as [ | n IH].
  - eapply for_Imp_I. eapply ContradictionE. eapply ContradictionI with (A := Lt (Var_trm x) Zero).
    + eapply proves_insert_hyp.
    + eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact (Q7_inst (Var_trm x))].
  - change (numeral (S n)) with (Succ (numeral n)). eapply for_Imp_I.
    eapply DisjunctionE with (A := Lt (Var_trm x) (numeral n)) (B := Eqn_frm (Var_trm x) (numeral n)).
    + eapply BiconditionalE1.
      * eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact (Q8_inst (Var_trm x) (numeral n))].
      * eapply proves_insert_hyp.
    + eapply for_Imp_E with (p := Lt (Var_trm x) (numeral n)).
      * eapply proves_insert. eapply proves_insert. eapply IH. intros i LT. eapply INSTANCES. lia.
      * eapply proves_insert_hyp.
    + eapply proves_alpha_proves with (p := subst_frm (one_subst x (Var_trm x)) p).
      * eapply EquationE with (t1 := numeral n).
        { eapply proves_symmetry. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert. eapply INSTANCES. lia. }
      * eapply subst_nil_frm. intros z FREE. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (z = x)) as [EQ | NE].
        { subst z. reflexivity. }
        { reflexivity. }
Qed.

Lemma ofTheory_closed (T : FolTheory.Theory L) (p : frm L) (z : ivar)
  (IN : p \in FolTheory.ofTheory T)
  : is_free_in_frm z p = false.
Proof.
  unfold FolTheory.ofTheory in IN. rewrite E.in_image_iff in IN. destruct IN as (sigma & EQ & _). subst p.
  destruct sigma as [p CLOSED]. simpl. rewrite L.null_spec in CLOSED.
  destruct (is_free_in_frm z p) eqn: EQ_FREE; [ | reflexivity]. rewrite <- fv_is_free_in_frm in EQ_FREE. rewrite CLOSED in EQ_FREE. contradiction EQ_FREE.
Qed.

Lemma Bot_frm_closed (z : ivar)
  : is_free_in_frm z (@Bot_frm L) = false.
Proof.
  unfold Bot_frm. destruct (Nat.eq_dec z 0) as [EQ | NE].
  { subst z. reflexivity. }
  cbn [is_free_in_frm]. rewrite is_free_in_trm_Var' by exact NE. reflexivity.
Qed.

Corollary Exs_bound_closed (y : ivar) (F : frm L)
  : is_free_in_frm y (Exs_frm y F) = false.
Proof.
  unfold Exs_frm. cbn [is_free_in_frm]. rewrite Nat.eqb_refl. cbn [negb]. eapply andb_false_r.
Qed.

(** ** Formulae with two free variables and their instances *)

Definition inst2 (q : frm L) (t0 : trm L) (t1 : trm L) : frm L :=
  subst_frm (cons_subst 1 t1 (one_subst 0 t0)) q.

Lemma inst2_subst (q : frm L) (s : subst L) (t0 : trm L) (t1 : trm L)
  (FREE2 : forall z : ivar, is_free_in_frm z q = true -> z < 2)
  : subst_frm s (inst2 q t0 t1) = inst2 q (subst_trm s t0) (subst_trm s t1).
Proof.
  unfold inst2. rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. apply FREE2 in FREE. unfold subst_compose.
  destruct (Nat.eq_dec z 1) as [EQ | NE].
  { subst z. rewrite cons_subst_same. rewrite cons_subst_same. reflexivity. }
  assert (EQ0 : z = 0) by lia. subst z. rewrite cons_subst_other by lia. rewrite cons_subst_other by lia. rewrite one_subst_same. rewrite one_subst_same. reflexivity.
Qed.

Lemma inst2_numeral (q : frm L) (a : nat) (b : nat)
  (FREE2 : forall z : ivar, is_free_in_frm z q = true -> z < 2)
  : inst2 q (numeral a) (numeral b) = subst_frm (numeral_subst (diag_env a b)) q.
Proof.
  unfold inst2. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. apply FREE2 in FREE.
  destruct (Nat.eq_dec z 1) as [EQ | NE].
  { subst z. rewrite cons_subst_same. unfold numeral_subst, diag_env. reflexivity. }
  assert (EQ0 : z = 0) by lia. subst z. rewrite cons_subst_other by lia. rewrite one_subst_same. unfold numeral_subst, diag_env. reflexivity.
Qed.

Lemma inst2_var1 (q : frm L) (a : nat) (y : ivar)
  (FREE2 : forall z : ivar, is_free_in_frm z q = true -> z < 2)
  : inst2 q (numeral a) (Var_trm y) = subst_frm (cons_subst 1 (Var_trm y) (numeral_subst (diag_env a 0))) q.
Proof.
  unfold inst2. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. apply FREE2 in FREE.
  destruct (Nat.eq_dec z 1) as [EQ | NE].
  { subst z. rewrite cons_subst_same. rewrite cons_subst_same. reflexivity. }
  assert (EQ0 : z = 0) by lia. subst z. rewrite cons_subst_other by lia. rewrite cons_subst_other by lia. rewrite one_subst_same. unfold numeral_subst, diag_env. reflexivity.
Qed.

Lemma inst2_as_one (q : frm L) (t0 : trm L) (t1 : trm L)
  (FREE2 : forall z : ivar, is_free_in_frm z q = true -> z < 2)
  (CLOSED0 : is_free_in_trm 1 t0 = false)
  : inst2 q t0 t1 = subst_frm (one_subst 1 t1) (subst_frm (one_subst 0 t0) q).
Proof.
  unfold inst2. rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. apply FREE2 in FREE. unfold subst_compose.
  destruct (Nat.eq_dec z 1) as [EQ | NE].
  - subst z. rewrite cons_subst_same.
    assert (EQ : one_subst 0 t0 1 = Var_trm 1).
    { unfold one_subst. rewrite cons_subst_other by lia. reflexivity. }
    rewrite EQ. rewrite subst_trm_Var'. rewrite one_subst_same. reflexivity.
  - assert (EQ0 : z = 0) by lia. subst z. rewrite cons_subst_other by lia. repeat rewrite one_subst_same. symmetry. eapply subst_nil_trm.
    intros x FREEx. unfold one_subst, cons_subst, nil_subst. destruct (B.decide (x = 1)) as [EQ1 | NE1]; [ | reflexivity]. subst x. rewrite CLOSED0 in FREEx. discriminate FREEx.
Qed.

Lemma inst2_free (q : frm L) (t0 : trm L) (t1 : trm L) (z : ivar)
  (FREE2 : forall z : ivar, is_free_in_frm z q = true -> z < 2)
  (FREE : is_free_in_frm z (inst2 q t0 t1) = true)
  : is_free_in_trm z t0 = true \/ is_free_in_trm z t1 = true.
Proof.
  unfold inst2 in FREE. rewrite <- free_in_frm_wrt_iff in FREE. destruct FREE as (x & FREEx & FREEz). apply FREE2 in FREEx.
  destruct (Nat.eq_dec x 1) as [EQ | NE].
  { subst x. rewrite cons_subst_same in FREEz. right. exact FREEz. }
  assert (EQ0 : x = 0) by lia. subst x. rewrite cons_subst_other in FREEz by lia. rewrite one_subst_same in FREEz. left. exact FREEz.
Qed.

(** ** Existential quantifiers under substitution *)

Definition bexs_chi (s : subst L) (y : ivar) (t : trm L) (P : frm L) : ivar :=
  chi_frm s (All_frm y (Imp_frm (Lt (Var_trm y) t) (Neg_frm P))).

Corollary bexs_subst (s : subst L) (y : ivar) (t : trm L) (P : frm L)
  : subst_frm s (bounded_Exs y t P) = Neg_frm (All_frm (bexs_chi s y t P) (subst_frm (cons_subst y (Var_trm (bexs_chi s y t P)) s) (Imp_frm (Lt (Var_trm y) t) (Neg_frm P)))).
Proof.
  reflexivity.
Qed.

Lemma subst_trm_not_free (s : subst L) (y : ivar) (u : trm L) (t : trm L)
  (NOT_FREE : is_free_in_trm y t = false)
  : subst_trm (cons_subst y u s) t = subst_trm s t.
Proof.
  eapply equiv_subst_in_trm_implies_subst_trm_same. intros z FREE. destruct (Nat.eq_dec z y) as [EQ | NE].
  - subst z. rewrite NOT_FREE in FREE. discriminate FREE.
  - rewrite cons_subst_other by exact NE. reflexivity.
Qed.

Lemma bexs_body_inst (s : subst L) (y : ivar) (t : trm L) (P : frm L) (u : trm L)
  (NOT_FREE : is_free_in_trm y t = false)
  : subst_frm (one_subst (bexs_chi s y t P) u) (subst_frm (cons_subst y (Var_trm (bexs_chi s y t P)) s) (Imp_frm (Lt (Var_trm y) t) (Neg_frm P))) = Imp_frm (Lt u (subst_trm s t)) (Neg_frm (subst_frm (cons_subst y u s) P)).
Proof.
  unfold bexs_chi. rewrite subst_frm_cons_chi.
  change (subst_frm ?s' (Imp_frm (Lt (Var_trm y) t) (Neg_frm P))) with (Imp_frm (subst_frm s' (Lt (Var_trm y) t)) (Neg_frm (subst_frm s' P))).
  rewrite subst_frm_Lt. rewrite subst_trm_Var'. rewrite cons_subst_same. rewrite subst_trm_not_free by exact NOT_FREE. reflexivity.
Qed.

Lemma for_bounded_Exs_I (Gamma : ensemble (frm L)) (s : subst L) (y : ivar) (t : trm L) (P : frm L) (u : trm L)
  (NOT_FREE : is_free_in_trm y t = false)
  (LT : Gamma ⊢ Lt u (subst_trm s t))
  (PROVE : Gamma ⊢ subst_frm (cons_subst y u s) P)
  : Gamma ⊢ subst_frm s (bounded_Exs y t P).
Proof.
  rewrite bexs_subst. eapply NegationI. eapply ContradictionI with (A := subst_frm (cons_subst y u s) P); [exact (proves_insert _ _ _ PROVE) | ].
  pose proof (UniversalE (E.insert (All_frm (bexs_chi s y t P) (subst_frm (cons_subst y (Var_trm (bexs_chi s y t P)) s) (Imp_frm (Lt (Var_trm y) t) (Neg_frm P)))) Gamma) (bexs_chi s y t P) u (subst_frm (cons_subst y (Var_trm (bexs_chi s y t P)) s) (Imp_frm (Lt (Var_trm y) t) (Neg_frm P))) (proves_insert_hyp _ _)) as H.
  rewrite bexs_body_inst in H by exact NOT_FREE.
  eapply ImplicationE; [exact H | ]. eapply proves_insert. exact LT.
Qed.

Lemma for_bounded_Exs_E (Gamma : ensemble (frm L)) (s : subst L) (y : ivar) (t : trm L) (P : frm L) (n : nat)
  (EXTENDS : FolTheory.ofTheory Q \subseteq Gamma)
  (NOT_FREE : is_free_in_trm y t = false)
  (FRESH : forall p : frm L, p \in Gamma -> is_free_in_frm (bexs_chi s y t P) p = false)
  (BOUND : subst_trm s t = numeral n)
  (PROVE : Gamma ⊢ subst_frm s (bounded_Exs y t P))
  (INSTANCES : forall i : nat, i < n -> Gamma ⊢ Neg_frm (subst_frm (cons_subst y (numeral i) s) P))
  : Gamma ⊢ Bot_frm.
Proof.
  rewrite bexs_subst in PROVE. eapply ContradictionI; [ | exact PROVE]. eapply for_All_I; [exact FRESH | ].
  change (subst_frm ?s' (Imp_frm (Lt (Var_trm y) t) (Neg_frm P))) with (Imp_frm (subst_frm s' (Lt (Var_trm y) t)) (Neg_frm (subst_frm s' P))).
  rewrite subst_frm_Lt. rewrite subst_trm_Var'. rewrite cons_subst_same. rewrite subst_trm_not_free by exact NOT_FREE. rewrite BOUND.
  eapply Q_bounded_All_I; [exact EXTENDS | ]. intros i LT.
  change (subst_frm (one_subst ?c (numeral i)) (Neg_frm ?X)) with (Neg_frm (subst_frm (one_subst c (numeral i)) X)).
  pose proof (bexs_body_inst s y t P (numeral i) NOT_FREE) as EQ.
  change (subst_frm (one_subst (bexs_chi s y t P) (numeral i)) (subst_frm (cons_subst y (Var_trm (bexs_chi s y t P)) s) (Imp_frm (Lt (Var_trm y) t) (Neg_frm P)))) with (Imp_frm (subst_frm (one_subst (bexs_chi s y t P) (numeral i)) (subst_frm (cons_subst y (Var_trm (bexs_chi s y t P)) s) (Lt (Var_trm y) t))) (Neg_frm (subst_frm (one_subst (bexs_chi s y t P) (numeral i)) (subst_frm (cons_subst y (Var_trm (bexs_chi s y t P)) s) P)))) in EQ.
  pose proof (f_equal (fun r : frm L => match r with Imp_frm _ (Neg_frm r') => r' | _ => r end) EQ) as EQ'. cbv beta iota in EQ'. rewrite EQ'.
  eapply INSTANCES. exact LT.
Qed.

Lemma Lt_Succ_of_Lt (Gamma : ensemble (frm L)) (t : trm L) (t' : trm L)
  (EXTENDS : FolTheory.ofTheory Q \subseteq Gamma)
  (LT : Gamma ⊢ Lt t t')
  : Gamma ⊢ Lt t (Succ t').
Proof.
  eapply BiconditionalE2.
  - eapply extend_proves; [exact EXTENDS | exact (Q8_inst t t')].
  - eapply DisjunctionI1. exact LT.
Qed.

Lemma Lt_Succ_of_Eqn (Gamma : ensemble (frm L)) (t : trm L) (t' : trm L)
  (EXTENDS : FolTheory.ofTheory Q \subseteq Gamma)
  (EQ : Gamma ⊢ Eqn_frm t t')
  : Gamma ⊢ Lt t (Succ t').
Proof.
  eapply BiconditionalE2.
  - eapply extend_proves; [exact EXTENDS | exact (Q8_inst t t')].
  - eapply DisjunctionI2. exact EQ.
Qed.

(** Negation on codes is represented in arithmetic and then transported. *)
Definition neg_code (c : nat) : nat :=
  node 7 [c].

Corollary neg_code_spec (p : frm L)
  : neg_code (code_frm p) = code_frm (Neg_frm p).
Proof.
  symmetry. eapply FolCoding.code_frm_Neg.
Qed.

Corollary isPR1_neg_code
  : isPR1 neg_code.
Proof.
  exact (isPR1_node1 7).
Defined.

Definition neg_prog : PrimRec 1 :=
  isPR_program isPR1_neg_code.

Corollary neg_prog_spec (x : nat)
  : PrimRecSpec 1 neg_prog (VCons 0 x VNil) (neg_code x).
Proof.
  unfold neg_prog. destruct isPR1_neg_code as [prog SPEC]. exact (SPEC (VCons 0 x VNil)).
Qed.

Definition NegRep_arith : frm L_arith :=
  subst_frm (close_subst 2) (repr_frm (fromPrimRec neg_prog)).

Definition NegRep_frm : frm L :=
  FolEmbedding.map_frm E NegRep_arith.

Corollary NegRep_frm_free (z : ivar)
  (FREE : is_free_in_frm z NegRep_frm = true)
  : z < 2.
Proof.
  unfold NegRep_frm in FREE. rewrite FolEmbedding.map_is_free_in_frm in FREE.
  eapply GodelLanguage.close2_free. exact FREE.
Qed.

Lemma NegRep_true (p : frm L)
  : FolTheory.ofTheory Q ⊢ subst_frm (numeral_subst (diag_env (code_frm p) (code_frm (Neg_frm p)))) NegRep_frm.
Proof.
  unfold NegRep_frm. rewrite <- ArithLanguage.map_numeral_subst_frm. eapply ArithLanguage.Q_proves.
  unfold NegRep_arith. rewrite GodelLanguage.close2_subst_numeral. eapply repr_frm_true.
  cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb].
  rewrite <- neg_code_spec. eapply fromPrimRec_good. eapply neg_prog_spec.
Qed.

Lemma NegRep_unique (p : frm L) (y : ivar)
  : FolTheory.ofTheory Q ⊢ Imp_frm (subst_frm (cons_subst 1 (Var_trm y) (numeral_subst (diag_env (code_frm p) 0))) NegRep_frm) (Eqn_frm (Var_trm y) (numeral (code_frm (Neg_frm p)))).
Proof.
  unfold NegRep_frm. rewrite <- ArithLanguage.map_cons_numeral_subst_frm.
  change (FolTheory.ofTheory Q ⊢ FolEmbedding.map_frm E (Imp_frm (subst_frm (cons_subst 1 (Var_trm y) (Arith1.numeral_subst (diag_env (code_frm p) 0))) NegRep_arith) (Eqn_frm (Var_trm y) (Arith1.numeral (code_frm (Neg_frm p)))))).
  eapply ArithLanguage.Q_proves. unfold NegRep_arith. rewrite GodelLanguage.close2_subst_var. eapply repr_frm_unique.
  cbn [vec_of_fun]. unfold diag_env. cbn [Nat.ltb Nat.leb Nat.eqb].
  rewrite <- neg_code_spec. eapply fromPrimRec_good. eapply neg_prog_spec.
Qed.

(** ** The Rosser sentence

    [RosserF A] is [forall y (Prf(y, x) -> exists z <= y, exists w (NegRep(x, w) /\ Prf(z, w)))]
    with [x = 1], [y = 2], [z = 3], [w = 4].
*)

Definition RosserC (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L :=
  Con_frm (inst2 NegRep_frm (Var_trm 1) (Var_trm 4)) (inst2 (Prf_frm A) (Var_trm 3) (Var_trm 4)).

Definition RosserB (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L :=
  Imp_frm (inst2 (Prf_frm A) (Var_trm 2) (Var_trm 1)) (bounded_Exs 3 (Succ (Var_trm 2)) (Exs_frm 4 (RosserC T A))).

Definition RosserF (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L :=
  All_frm 2 (RosserB T A).

Definition Rosser_frm (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : frm L :=
  fixed_point (RosserF T A).

#[local] Arguments RosserC {T}.
#[local] Arguments RosserB {T}.
#[local] Arguments RosserF {T}.
#[local] Arguments Rosser_frm {T}.

Lemma RosserF_free (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (z : ivar)
  (FREE : is_free_in_frm z (RosserF A) = true)
  : z = 1.
Proof.
  pose proof (Prf_frm_free T A) as FREE_P. pose proof NegRep_frm_free as FREE_N.
  unfold RosserF, RosserB, bounded_Exs, Exs_frm, RosserC, Con_frm in FREE.
  set (p := Prf_frm A) in FREE, FREE_P. set (p' := NegRep_frm) in FREE, FREE_N. clearbody p p'.
  cbn [is_free_in_frm] in FREE.
  rewrite is_free_in_frm_Lt in FREE. rewrite is_free_in_trm_Succ in FREE. repeat rewrite is_free_in_trm_Var in FREE.
  repeat (rewrite andb_true_iff in FREE || rewrite orb_true_iff in FREE || rewrite negb_true_iff in FREE || rewrite Nat.eqb_neq in FREE || rewrite Nat.eqb_eq in FREE).
  decompose [and or] FREE; clear FREE;
  repeat match goal with
  | [ H : is_free_in_frm z (inst2 p _ _) = true |- _ ] => let H' := fresh "H" in obtain [H' | H'] with FREE_P H by inst2_free; clear H; rewrite is_free_in_trm_Var in H'; rewrite Nat.eqb_eq in H'
  | [ H : is_free_in_frm z (inst2 p' _ _) = true |- _ ] => let H' := fresh "H" in obtain [H' | H'] with FREE_N H by inst2_free; clear H; rewrite is_free_in_trm_Var in H'; rewrite Nat.eqb_eq in H'
  end; lia.
Qed.

Corollary Rosser_frm_closed (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (z : ivar)
  : is_free_in_frm z (Rosser_frm A) = false.
Proof.
  unfold Rosser_frm. eapply fixed_point_closed. intros z' FREE. eapply RosserF_free. exact FREE.
Qed.

Lemma Rosser_frm_sentence (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  : L.null (fvs_frm (Rosser_frm A)) = true.
Proof.
  destruct (fvs_frm (Rosser_frm A)) as [ | z zs] eqn: EQ_FREE; [reflexivity | ]. exfalso.
  assert (IN : In z (fvs_frm (Rosser_frm A))).
  { rewrite EQ_FREE. now left. }
  rewrite fv_is_free_in_frm in IN. rewrite Rosser_frm_closed in IN. discriminate IN.
Qed.

Definition Rosser_sentence (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) : sentence L :=
  @exist (frm L) (fun p : frm L => L.null (fvs_frm p) = true) (Rosser_frm A) (Rosser_frm_sentence T A).

#[local] Arguments Rosser_sentence {T}.

Corollary Rosser_fixed_point (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  : FolTheory.ofTheory Q ⊢ Iff_frm (Rosser_frm A) (subst_frm (one_subst 1 (numeral (code_frm (Rosser_frm A)))) (RosserF A)).
Proof.
  exact (diagonal_lemma (RosserF A) (RosserF_free T A)).
Qed.

(** ** Instances of the Rosser formula *)

Definition rosser_chi (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat) : ivar :=
  chi_frm (one_subst 1 (numeral n)) (RosserF A).

Definition rosser_s (n : nat) (u : trm L) : subst L :=
  cons_subst 2 u (one_subst 1 (numeral n)).

#[local] Arguments rosser_chi {T}.

Corollary RosserF_subst (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat)
  : subst_frm (one_subst 1 (numeral n)) (RosserF A) = All_frm (rosser_chi A n) (subst_frm (rosser_s n (Var_trm (rosser_chi A n))) (RosserB A)).
Proof.
  reflexivity.
Qed.

Corollary rosser_inst (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat) (u : trm L)
  : subst_frm (one_subst (rosser_chi A n) u) (subst_frm (rosser_s n (Var_trm (rosser_chi A n))) (RosserB A)) = subst_frm (rosser_s n u) (RosserB A).
Proof.
  unfold rosser_chi, rosser_s. eapply subst_frm_cons_chi.
Qed.

Corollary rosser_s_1 (n : nat) (u : trm L)
  : rosser_s n u 1 = numeral n.
Proof.
  unfold rosser_s. rewrite cons_subst_other by lia. eapply one_subst_same.
Qed.

Corollary rosser_s_2 (n : nat) (u : trm L)
  : rosser_s n u 2 = u.
Proof.
  unfold rosser_s. eapply cons_subst_same.
Qed.

Lemma RosserB_subst (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat) (u : trm L)
  : subst_frm (rosser_s n u) (RosserB A) = Imp_frm (inst2 (Prf_frm A) u (numeral n)) (subst_frm (rosser_s n u) (bounded_Exs 3 (Succ (Var_trm 2)) (Exs_frm 4 (RosserC A)))).
Proof.
  unfold RosserB. change (subst_frm ?s (Imp_frm ?a ?b)) with (Imp_frm (subst_frm s a) (subst_frm s b)).
  rewrite inst2_subst by eapply Prf_frm_free. rewrite subst_trm_Var'. rewrite subst_trm_Var'. rewrite rosser_s_2. rewrite rosser_s_1. reflexivity.
Qed.

Lemma RosserC_subst (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (n : nat) (u : trm L) (v : trm L) (w : trm L)
  : subst_frm (cons_subst 4 w (cons_subst 3 v (rosser_s n u))) (RosserC A) = Con_frm (inst2 NegRep_frm (numeral n) w) (inst2 (Prf_frm A) v w).
Proof.
  unfold RosserC. change (subst_frm ?s (Con_frm ?a ?b)) with (Con_frm (subst_frm s a) (subst_frm s b)).
  rewrite inst2_subst by eapply NegRep_frm_free. rewrite inst2_subst by eapply Prf_frm_free. repeat rewrite subst_trm_Var'.
  rewrite cons_subst_same. rewrite cons_subst_other with (z := 3) by lia. rewrite cons_subst_same.
  rewrite cons_subst_other with (z := 1) by lia. rewrite cons_subst_other with (z := 1) by lia. rewrite rosser_s_1. reflexivity.
Qed.

Corollary Prf_inst_numeral (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (a : nat) (b : nat)
  : inst2 (Prf_frm A) (numeral a) (numeral b) = subst_frm (numeral_subst (diag_env a b)) (Prf_frm A).
Proof.
  eapply inst2_numeral. eapply Prf_frm_free.
Qed.

Corollary Prf_inst_var (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T) (x : ivar) (k : nat) (n : nat)
  : subst_frm (one_subst x (numeral k)) (inst2 (Prf_frm A) (Var_trm x) (numeral n)) = inst2 (Prf_frm A) (numeral k) (numeral n).
Proof.
  rewrite inst2_subst by eapply Prf_frm_free. rewrite subst_trm_Var'. rewrite one_subst_same. rewrite subst_trm_numeral. reflexivity.
Qed.

(** ** The theorem *)

Theorem GodelRosser_unprovable (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Rosser_frm A.
Proof.
  intros PROVE. set (n := code_frm (Rosser_frm A)). set (w := code_frm (Neg_frm (Rosser_frm A))).
  obtain EXT with EXTENDS by ofTheory_mono.
  assert (NOT_NEG : FolTheory.ofTheory T ⊬ Neg_frm (Rosser_frm A)).
  { intros PROVE'. apply CONSISTENT. eapply ContradictionI; [exact PROVE | exact PROVE']. }
  pose proof (Prf_true T A (Rosser_frm A) PROVE) as [q HQ].
  pose proof (Rosser_fixed_point T A) as FP_Q. obtain FP with EXT FP_Q by extend_proves. fold n in FP.
  obtain HR with FP PROVE by BiconditionalE1. rewrite RosserF_subst in HR.
  pose proof (UniversalE _ _ (numeral q) _ HR) as HR'. rewrite rosser_inst in HR'. rewrite RosserB_subst in HR'.
  assert (PRF : FolTheory.ofTheory T ⊢ inst2 (Prf_frm A) (numeral q) (numeral n)).
  { rewrite Prf_inst_numeral. eapply extend_proves; [exact EXT | exact HQ]. }
  obtain HB with HR' PRF by ImplicationE.
  assert (NOT_FREE3 : is_free_in_trm 3 (Succ (Var_trm 2)) = false).
  { eapply is_free_in_trm_Succ_Var. lia. }
  apply CONSISTENT. eapply for_bounded_Exs_E with (n := S q) (s := rosser_s n (numeral q)) (y := 3) (t := Succ (Var_trm 2)) (P := Exs_frm 4 (RosserC A)); [exact EXT | exact NOT_FREE3 | | | exact HB | ].
  - intros p IN. eapply ofTheory_closed. exact IN.
  - rewrite subst_trm_Succ. rewrite subst_trm_Var'. rewrite rosser_s_2. reflexivity.
  - intros i LT. rewrite exs_subst. eapply NegationI.
    set (s3 := cons_subst 3 (numeral i) (rosser_s n (numeral q))). set (chi4 := exs_chi s3 4 (RosserC A)).
    eapply ExistentialE with (x := chi4) (y := chi4) (A := subst_frm (cons_subst 4 (Var_trm chi4) s3) (RosserC A)) (B := Bot_frm).
    + intros p IN. rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
      * subst p. eapply Exs_bound_closed.
      * eapply ofTheory_closed. exact IN.
    + eapply Exs_bound_closed.
    + eapply Bot_frm_closed.
    + eapply proves_insert_hyp.
    + unfold chi4. rewrite exs_body_inst. fold chi4. unfold s3. rewrite RosserC_subst.
      match goal with
      | [ |- ?G ⊢ _ ] => set (Gamma := G)
      end.
      assert (EXT' : FolTheory.ofTheory Q \subseteq Gamma).
      { intros p IN. unfold Gamma. do 2 (rewrite E.in_insert_iff; right). eapply EXT. exact IN. }
      assert (HC : Gamma ⊢ Con_frm (inst2 NegRep_frm (numeral n) (Var_trm chi4)) (inst2 (Prf_frm A) (numeral i) (Var_trm chi4))).
      { eapply ByAssumption. unfold Gamma. rewrite E.in_insert_iff. left. reflexivity. }
      obtain HN with HC by ConjunctionE1. obtain HP with HC by ConjunctionE2.
      assert (EQw : Gamma ⊢ Eqn_frm (Var_trm chi4) (numeral w)).
      { eapply ImplicationE.
        - eapply extend_proves; [exact EXT' | exact (NegRep_unique (Rosser_frm A) chi4)].
        - rewrite <- inst2_var1 by eapply NegRep_frm_free. exact HN.
      }
      rewrite inst2_as_one in HP; [ | eapply Prf_frm_free | eapply numeral_closed].
      obtain HP' with EQw HP by EquationE. rewrite <- inst2_as_one in HP'; [ | eapply Prf_frm_free | eapply numeral_closed].
      eapply ContradictionI with (A := inst2 (Prf_frm A) (numeral i) (numeral w)); [exact HP' | ].
      rewrite Prf_inst_numeral. eapply extend_proves; [exact EXT' | ]. eapply Prf_false. exact NOT_NEG.
Qed.

Theorem GodelRosser_unrefutable (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Neg_frm (Rosser_frm A).
Proof.
  intros PROVE. set (n := code_frm (Rosser_frm A)). set (w := code_frm (Neg_frm (Rosser_frm A))).
  obtain EXT with EXTENDS by ofTheory_mono.
  assert (NOT_R : FolTheory.ofTheory T ⊬ Rosser_frm A).
  { intros PROVE'. apply CONSISTENT. eapply ContradictionI; [exact PROVE' | exact PROVE]. }
  pose proof (Prf_true T A (Neg_frm (Rosser_frm A)) PROVE) as [q' HQ']. fold w in HQ'.
  pose proof (Rosser_fixed_point T A) as FP_Q. obtain FP with EXT FP_Q by extend_proves. fold n in FP.
  apply CONSISTENT. eapply ContradictionI with (A := Rosser_frm A); [ | exact PROVE].
  eapply BiconditionalE2; [exact FP | ].
  rewrite RosserF_subst. eapply for_All_I.
  { intros p IN. eapply ofTheory_closed. exact IN. }
  rewrite RosserB_subst. eapply ImplicationI.
  set (chi2 := rosser_chi A n).
  set (Gamma := E.insert (inst2 (Prf_frm A) (Var_trm chi2) (numeral n)) (FolTheory.ofTheory T)).
  assert (EXT' : FolTheory.ofTheory Q \subseteq Gamma).
  { intros p IN. unfold Gamma. rewrite E.in_insert_iff. right. eapply EXT. exact IN. }
  assert (BELOW : forall Gamma' : ensemble (frm L), FolTheory.ofTheory Q \subseteq Gamma' -> Gamma' ⊢ inst2 (Prf_frm A) (Var_trm chi2) (numeral n) -> Gamma' ⊢ Lt (Var_trm chi2) (numeral (S q')) -> Gamma' ⊢ Bot_frm).
  { intros Gamma' EXT'' HPRF HLT. eapply ContradictionI with (A := inst2 (Prf_frm A) (Var_trm chi2) (numeral n)); [exact HPRF | ].
    eapply ImplicationE with (A := Lt (Var_trm chi2) (numeral (S q'))); [ | exact HLT].
    eapply Q_bounded_All_I; [exact EXT'' | ]. intros k LT.
    change (subst_frm (one_subst chi2 (numeral k)) (Neg_frm ?X)) with (Neg_frm (subst_frm (one_subst chi2 (numeral k)) X)).
    rewrite Prf_inst_var. rewrite Prf_inst_numeral. eapply extend_proves; [exact EXT'' | ]. eapply Prf_false. exact NOT_R.
  }
  eapply DisjunctionE with (A := Lt (Var_trm chi2) (numeral q')) (B := Dis_frm (Eqn_frm (Var_trm chi2) (numeral q')) (Lt (numeral q') (Var_trm chi2))).
  - eapply extend_proves; [exact EXT' | exact (Q9_inst (Var_trm chi2) (numeral q'))].
  - eapply ContradictionE. eapply BELOW.
    + intros p IN. rewrite E.in_insert_iff. right. eapply EXT'. exact IN.
    + eapply proves_insert. eapply proves_insert_hyp.
    + change (numeral (S q')) with (Succ (numeral q')). eapply Lt_Succ_of_Lt; [ | eapply proves_insert_hyp]. intros p IN. rewrite E.in_insert_iff. right. eapply EXT'. exact IN.
  - eapply DisjunctionE with (A := Eqn_frm (Var_trm chi2) (numeral q')) (B := Lt (numeral q') (Var_trm chi2)); [eapply proves_insert_hyp | | ].
    + eapply ContradictionE. eapply BELOW.
      * intros p IN. do 2 (rewrite E.in_insert_iff; right). eapply EXT'. exact IN.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * change (numeral (S q')) with (Succ (numeral q')). eapply Lt_Succ_of_Eqn; [ | eapply proves_insert_hyp]. intros p IN. do 2 (rewrite E.in_insert_iff; right). eapply EXT'. exact IN.
    + assert (EXT''' : FolTheory.ofTheory Q \subseteq E.insert (Lt (numeral q') (Var_trm chi2)) (E.insert (Dis_frm (Eqn_frm (Var_trm chi2) (numeral q')) (Lt (numeral q') (Var_trm chi2))) Gamma)).
      { intros p IN. do 2 (rewrite E.in_insert_iff; right). eapply EXT'. exact IN. }
      assert (NOT_FREE3 : is_free_in_trm 3 (Succ (Var_trm 2)) = false).
      { eapply is_free_in_trm_Succ_Var. lia. }
      eapply for_bounded_Exs_I with (u := numeral q'); [exact NOT_FREE3 | | ].
      * rewrite subst_trm_Succ. rewrite subst_trm_Var'. rewrite rosser_s_2. eapply Lt_Succ_of_Lt; [exact EXT''' | eapply proves_insert_hyp].
      * rewrite exs_subst. eapply ExistentialI with (t := numeral w). rewrite exs_body_inst. rewrite RosserC_subst. eapply ConjunctionI.
        { rewrite inst2_numeral by eapply NegRep_frm_free. eapply extend_proves; [exact EXT''' | exact (NegRep_true (Rosser_frm A))]. }
        { rewrite Prf_inst_numeral. eapply extend_proves; [exact EXT''' | exact HQ']. }
Qed.

Corollary GodelRosser (T : FolTheory.Theory L) (A : FolCoding.axiomatization C T)
  (EXTENDS : Q \subseteq T)
  (CONSISTENT : FolTheory.consistent T)
  : FolTheory.ofTheory T ⊬ Rosser_frm A /\ FolTheory.ofTheory T ⊬ Neg_frm (Rosser_frm A).
Proof.
  split; [eapply GodelRosser_unprovable | eapply GodelRosser_unrefutable]; [exact EXTENDS | exact CONSISTENT | exact EXTENDS | exact CONSISTENT].
Qed.

End LANGUAGE.

#[global] Arguments RosserC {L} (E) (C) {T} (A).
#[global] Arguments RosserB {L} (E) (C) {T} (A).
#[global] Arguments RosserF {L} (E) (C) {T} (A).
#[global] Arguments Rosser_frm {L} (E) (C) {T} (A).
#[global] Arguments Rosser_sentence {L} (E) (C) {T} (A).
#[global] Arguments rosser_chi {L} (E) (C) {T} (A) (n).

End GodelLanguageRosser.
