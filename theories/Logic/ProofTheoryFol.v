Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.

Module FolProofTheory.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Section SUBSTITUTION.

Context {L : language}.

Corollary subst_frm_canonical (s : subst L) (p : frm L)
  : subst_frm nil_subst (subst_frm s p) = subst_frm s p.
Proof.
  symmetry. apply alpha_equiv_inv_subst. reflexivity.
Qed.

Lemma atomic_frm_canonical (p : frm L)
  (ATOM : is_atomic_frm p = true)
  : subst_frm nil_subst p = p.
Proof.
  destruct p; try discriminate; simpl.
  - now rewrite subst_nil_trms.
  - now rewrite !subst_nil_trm.
Qed.

Lemma subst_All_instance (s : subst L) (x : ivar) (p : frm L) (t : trm L)
  : let z := chi_frm s (All_frm x p) in subst_frm (one_subst z t) (subst_frm (cons_subst x (Var_trm z) s) p) = subst_frm (cons_subst x t s) p.
Proof.
  intros z. unfold one_subst. rewrite <- subst_compose_frm_spec.
  apply equiv_subst_in_frm_implies_subst_frm_same. intros y FREE.
  rewrite <- distr_compose_one with (FREE := FREE).
  - unfold cons_subst at 1 2. destruct (B.decide (y = x)); [reflexivity | ].
    unfold subst_compose. apply subst_nil_trm. reflexivity.
  - exact (chi_frm_is_fresh_in_subst (All_frm x p) s).
Qed.

Lemma alpha_All_instance (x : ivar) (x' : ivar) (p : frm L) (p' : frm L) (t : trm L)
  (ALPHA : All_frm x p ≡ All_frm x' p')
  : subst_frm (one_subst x t) p = subst_frm (one_subst x' t) p'.
Proof.
  rewrite alpha_equiv_iff_subst_nil_eq in ALPHA. simpl in ALPHA.
  unfold one_subst. rewrite <- subst_All_instance. symmetry. rewrite <- subst_All_instance.
  now injection ALPHA as -> ->.
Qed.

Lemma subst_free_cons (s : subst L) (y : ivar) (t : trm L) (p : frm L)
  (FRESH : is_free_in_frm y p = false)
  : subst_frm (cons_subst y t s) p = subst_frm s p.
Proof.
  apply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  unfold cons_subst. destruct (B.decide (z = y)); congruence.
Qed.

Lemma subst_eigen_rename (s : subst L) (x : ivar) (y : ivar) (p : frm L) (t : trm L)
  (FRESH : is_free_in_frm y (All_frm x p) = false)
  : subst_frm (cons_subst y t s) (subst_frm (one_subst x (Var_trm y)) p) = subst_frm (cons_subst x t s) p.
Proof.
  symmetry. apply cons_subst_subst_frm.
  now rewrite is_free_in_frm_unfold, andb_false_iff, negb_false_iff, Nat.eqb_eq in FRESH.
Qed.

Corollary subst_eigen_instance (x : ivar) (y : ivar) (p : frm L) (t : trm L)
  (FRESH : is_free_in_frm y (All_frm x p) = false)
  : subst_frm (one_subst y t) (subst_frm (one_subst x (Var_trm y)) p) = subst_frm (one_subst x t) p.
Proof.
  exact (subst_eigen_rename nil_subst x y p t FRESH).
Qed.

Corollary instance_rank_lt_All (x : ivar) (p : frm L) (t : trm L)
  : frm_depth (subst_frm (one_subst x t) p) < frm_depth (All_frm x p).
Proof.
  rewrite subst_preserves_rank. apply Nat.lt_succ_diag_r.
Qed.

Definition fresh_ivar (ps : list (frm L)) : ivar :=
  S (maxs (L.map last_ivar_frm ps)).

Lemma fresh_ivar_not_free (ps : list (frm L)) (p : frm L)
  (IN : L.In p ps)
  : is_free_in_frm (fresh_ivar ps) p = false.
Proof.
  apply last_ivar_frm_gt. unfold fresh_ivar, gt. rewrite Nat.lt_succ_r.
  apply in_maxs_ge. now apply L.in_map.
Qed.

End SUBSTITUTION.

Section CONTEXTS.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition subst_incl_witness (s : subst L) (Gamma' : list (frm L)) (p : frm L) : option (frm L) :=
  L.find (fun p' => Prelude.eqb (subst_frm s p) (subst_frm nil_subst p')) Gamma'.

Lemma subst_incl_witness_spec' (s : subst L) (Gamma' : list (frm L)) (p : frm L) (p' : frm L)
  (FOUND : subst_incl_witness s Gamma' p = Some p')
  : L.In p' Gamma' /\ subst_frm s p = subst_frm nil_subst p'.
Proof.
  unfold subst_incl_witness in FOUND. obtain (IN & EQ) with FOUND by L.find_some.
  rewrite Prelude.eqb_eq in EQ. now split.
Qed.

Definition subst_incl (s : subst L) (Gamma : list (frm L)) (Gamma' : list (frm L)) : bool :=
  L.forallb (fun p => B.isSome (subst_incl_witness s Gamma' p)) Gamma.

Lemma subst_incl_spec' (s : subst L) (Gamma : list (frm L)) (Gamma' : list (frm L))
  : subst_incl s Gamma Gamma' = true <-> (forall p, L.In p Gamma -> exists p', L.In p' Gamma' /\ subst_frm s p = subst_frm nil_subst p').
Proof.
  unfold subst_incl. rewrite L.forallb_forall. split.
  - intros FOUND p IN. obtain SOME with IN by FOUND.
    destruct (subst_incl_witness s Gamma' p) as [p' | ] eqn: EQ; [ | discriminate].
    exists p'. now apply subst_incl_witness_spec'.
  - intros GET p IN. obtain (p' & IN' & EQ) with IN by GET.
    unfold subst_incl_witness. destruct (L.find _ Gamma') as [ | ] eqn: FOUND; [reflexivity | ].
    obtain NONE with FOUND IN' by L.find_none. rewrite Prelude.eqb_neq in NONE. contradiction.
Qed.

Definition subst_incl_get (s : subst L) (Gamma : list (frm L)) (Gamma' : list (frm L)) (p : frm L) (INCL : subst_incl s Gamma Gamma' = true) (IN : L.In p Gamma)
  : {p' : frm L | L.In p' Gamma' /\ subst_frm s p = subst_frm nil_subst p'}.
Proof.
  destruct (subst_incl_witness s Gamma' p) as [p' | ] eqn: FOUND.
  - exists p'. now apply subst_incl_witness_spec'.
  - exfalso. unfold subst_incl in INCL. rewrite L.forallb_forall in INCL.
    obtain SOME with IN by INCL. now rewrite FOUND in SOME.
Defined.

Corollary subst_incl_nil' (Gamma : list (frm L)) (Gamma' : list (frm L))
  (INCL : L.incl Gamma Gamma')
  : subst_incl nil_subst Gamma Gamma' = true.
Proof.
  rewrite subst_incl_spec'. intros p IN. exists p. split; [now apply INCL | reflexivity].
Qed.

Lemma subst_incl_map' (s : subst L) (Gamma : list (frm L))
  : subst_incl s Gamma (L.map (subst_frm s) Gamma) = true.
Proof.
  rewrite subst_incl_spec'. intros p IN. exists (subst_frm s p).
  split; [now apply L.in_map | now rewrite subst_frm_canonical].
Qed.

Lemma subst_incl_alpha' (Gamma : list (frm L)) (Gamma' : list (frm L))
  (INCL : forall p, L.In p Gamma -> exists p', L.In p' Gamma' /\ p ≡ p')
  : subst_incl nil_subst Gamma Gamma' = true.
Proof.
  rewrite subst_incl_spec'. intros p IN. obtain (p' & IN' & ALPHA) with IN by INCL.
  rewrite alpha_equiv_iff_subst_nil_eq in ALPHA. now exists p'.
Qed.

Lemma subst_incl_cons' (s : subst L) (Gamma : list (frm L)) (Gamma' : list (frm L)) (p : frm L) (p' : frm L)
  (INCL : subst_incl s Gamma Gamma' = true)
  (EQ : subst_frm s p = subst_frm nil_subst p')
  : subst_incl s (p :: Gamma) (p' :: Gamma') = true.
Proof.
  rewrite subst_incl_spec' in INCL |- *. intros q [<- | IN].
  - exists p'. now split; [left | ].
  - obtain (q' & IN' & EQ') with IN by INCL. exists q'. now split; [right | ].
Qed.

Lemma subst_incl_fresh' (s : subst L) (Gamma : list (frm L)) (Gamma' : list (frm L)) (y : ivar) (t : trm L)
  (INCL : subst_incl s Gamma Gamma' = true)
  (FRESH : forall p, L.In p Gamma -> is_free_in_frm y p = false)
  : subst_incl (cons_subst y t s) Gamma Gamma' = true.
Proof.
  rewrite subst_incl_spec' in INCL |- *. intros p IN.
  rewrite subst_free_cons by now apply FRESH. now apply INCL.
Qed.

End CONTEXTS.

Section NATURAL_DEDUCTION.

Context {L : language}.

(** A context lists the permitted assumptions, including unused ones.
    Contradictions are pairs of derivations and need no distinguished atom. *)
Inductive nd_proof : list (frm L) -> frm L -> Type@{Set_u} :=
  | ND_HYP (Gamma : list (frm L)) (A : frm L)
    (IN : L.In A Gamma)
    : nd_proof Gamma A
  | ND_IMP_I (Gamma : list (frm L)) (A : frm L) (B : frm L)
    (PF : nd_proof (A :: Gamma) B)
    : nd_proof Gamma (Imp_frm A B)
  | ND_IMP_E (Gamma : list (frm L)) (A : frm L) (B : frm L)
    (PF : nd_proof Gamma (Imp_frm A B))
    (PF' : nd_proof Gamma A)
    : nd_proof Gamma B
  | ND_NEG_I (Gamma : list (frm L)) (A : frm L) (B : frm L)
    (PF : nd_proof (A :: Gamma) B)
    (PF' : nd_proof (A :: Gamma) (Neg_frm B))
    : nd_proof Gamma (Neg_frm A)
  | ND_NEG_E (Gamma : list (frm L)) (A : frm L) (C : frm L)
    (PF : nd_proof Gamma A)
    (PF' : nd_proof Gamma (Neg_frm A))
    : nd_proof Gamma C
  | ND_RAA (Gamma : list (frm L)) (A : frm L) (B : frm L)
    (PF : nd_proof (Neg_frm A :: Gamma) B)
    (PF' : nd_proof (Neg_frm A :: Gamma) (Neg_frm B))
    : nd_proof Gamma A
  | ND_ALL_I (Gamma : list (frm L)) (x : ivar) (y : ivar) (A : frm L)
    (FRESH : forall p, L.In p Gamma -> is_free_in_frm y p = false)
    (FREE : is_free_in_frm y (All_frm x A) = false)
    (PF : nd_proof Gamma (subst_frm (one_subst x (Var_trm y)) A))
    : nd_proof Gamma (All_frm x A)
  | ND_ALL_E (Gamma : list (frm L)) (x : ivar) (t : trm L) (A : frm L)
    (PF : nd_proof Gamma (All_frm x A))
    : nd_proof Gamma (subst_frm (one_subst x t) A)
  | ND_EQN_I (Gamma : list (frm L)) (t : trm L)
    : nd_proof Gamma (Eqn_frm t t)
  | ND_EQN_E (Gamma : list (frm L)) (x : ivar) (t : trm L) (t' : trm L) (A : frm L)
    (PF : nd_proof Gamma (Eqn_frm t t'))
    (PF' : nd_proof Gamma (subst_frm (one_subst x t) A))
    : nd_proof Gamma (subst_frm (one_subst x t') A).

Variant nd_proves (Gamma : ensemble (frm L)) (A : frm L) : Prop :=
  | nd_proves_intro (ps : list (frm L))
    (INCL : E.fromList ps \subseteq Gamma)
    (PF : nd_proof ps A).

Definition nd_cut (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : nd_proof (B :: Gamma) A) : nd_proof Gamma B -> nd_proof Gamma A :=
  ND_IMP_E Gamma B A (ND_IMP_I Gamma B A PF).

Corollary _fromList_cons_subset (Gamma : list (frm L)) (A : frm L)
  : E.fromList (A :: Gamma) \subseteq E.insert A (E.fromList Gamma).
Proof.
  intros p IN. rewrite E.in_insert_iff. rewrite E.in_fromList_iff in IN |- *. simpl in IN. intuition congruence.
Qed.

Lemma nd_proof_implies_proves (Gamma : list (frm L)) (A : frm L)
  (PF : nd_proof Gamma A)
  : E.fromList Gamma ⊢ A.
Proof.
  induction PF.
  - now apply ByAssumption.
  - apply ImplicationI. eapply extend_proves; [ | exact IHPF].
    apply _fromList_cons_subset.
  - eapply ImplicationE; [exact IHPF1 | exact IHPF2].
  - apply NegationI. eapply extend_proves with (Gamma := E.fromList (A :: Gamma)).
    + apply _fromList_cons_subset.
    + exact (ContradictionI _ _ IHPF1 IHPF2).
  - apply ContradictionE. exact (ContradictionI _ _ IHPF1 IHPF2).
  - apply NegationE. eapply extend_proves with (Gamma := E.fromList (Neg_frm A :: Gamma)).
    + apply _fromList_cons_subset.
    + exact (ContradictionI _ _ IHPF1 IHPF2).
  - exact (UniversalI _ _ _ _ FRESH FREE IHPF).
  - exact (UniversalE _ _ _ _ IHPF).
  - apply EquationI.
  - exact (EquationE _ _ _ _ _ IHPF1 IHPF2).
Qed.

Theorem nd_proves_implies_proves (Gamma : ensemble (frm L)) (A : frm L)
  (PROVE : nd_proves Gamma A)
  : Gamma ⊢ A.
Proof.
  destruct PROVE as [ps INCL PF].
  exact (extend_proves _ _ _ INCL (nd_proof_implies_proves ps A PF)).
Qed.

End NATURAL_DEDUCTION.

Section ND_TRANSPORT.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition nd_recast (Gamma : list (frm L)) (A : frm L) (A' : frm L) (EQ : A = A') (PF : nd_proof Gamma A) : nd_proof Gamma A' :=
  match B.decide (A = A') with
  | left EQ' => @eq_rect _ A (nd_proof Gamma) PF A' EQ'
  | right NE => False_rect _ (NE EQ)
  end.

Corollary _atomic_alpha_eq (A : frm L) (A' : frm L)
  (ATOM : is_atomic_frm A = true)
  (ATOM' : is_atomic_frm A' = true)
  (ALPHA : A ≡ A')
  : A = A'.
Proof.
  now rewrite alpha_equiv_iff_subst_nil_eq, atomic_frm_canonical with (ATOM := ATOM), atomic_frm_canonical with (ATOM := ATOM') in ALPHA.
Qed.

Corollary _alpha_neg (A : frm L) (A' : frm L)
  (ALPHA : Neg_frm A ≡ Neg_frm A')
  : A ≡ A'.
Proof.
  now inv ALPHA.
Qed.

Corollary _alpha_imp (A : frm L) (A' : frm L) (B : frm L) (B' : frm L)
  (ALPHA : Imp_frm A B ≡ Imp_frm A' B')
  : A ≡ A' /\ B ≡ B'.
Proof.
  inv ALPHA. now split.
Qed.

(** Reversing an implication's domain changes the input formula.
    Recurse on the common depth, with the context generalized. *)
Fixpoint _nd_alpha_hyp (n : nat) (Gamma : list (frm L)) (A : frm L) (A' : frm L) (IN : L.In A Gamma) (ALPHA : A ≡ A') (BOUND : frm_depth A < n) {struct n}
  : nd_proof Gamma A'.
Proof.
  destruct n as [ | n]; [now exfalso | ].
  destruct A as [R ts | t u | A | A B | x A], A' as [R' ts' | t' u' | A' | A' B' | x' A']; try solve [exfalso; rewrite alpha_equiv_iff_subst_nil_eq in ALPHA; discriminate].
  - apply ND_HYP. rewrite <- _atomic_alpha_eq with (ALPHA := ALPHA); [exact IN | reflexivity | reflexivity].
  - apply ND_HYP. rewrite <- _atomic_alpha_eq with (ALPHA := ALPHA); [exact IN | reflexivity | reflexivity].
  - apply ND_NEG_I with (B := A).
    + eapply _nd_alpha_hyp with (n := n) (A := A').
      * now left.
      * symmetry. now apply _alpha_neg.
      * obtain EQ with ALPHA by alpha_equiv_compath_rank. simpl in *. lia.
    + apply ND_HYP. now right.
  - apply ND_IMP_I. apply nd_cut with (B := B).
    + eapply _nd_alpha_hyp with (n := n) (A := B).
      * now left.
      * exact (proj2 (_alpha_imp A A' B B' ALPHA)).
      * simpl in BOUND. lia.
    + apply ND_IMP_E with (A := A).
      * apply ND_HYP. now right.
      * eapply _nd_alpha_hyp with (n := n) (A := A').
        { now left. }
        { symmetry. exact (proj1 (_alpha_imp A A' B B' ALPHA)). }
        { obtain EQ with ALPHA by alpha_equiv_compath_rank. simpl in *. lia. }
  - set (y := fresh_ivar (All_frm x' A' :: Gamma)).
    apply ND_ALL_I with (y := y).
    + intros p IN'. apply fresh_ivar_not_free. now right.
    + apply fresh_ivar_not_free. now left.
    + eapply nd_recast with (A := subst_frm (one_subst x (Var_trm y)) A).
      * now apply alpha_All_instance.
      * apply ND_ALL_E. now apply ND_HYP.
Defined.

Definition nd_alpha_hyp (Gamma : list (frm L)) (A : frm L) (A' : frm L) (IN : L.In A Gamma) (ALPHA : A ≡ A') : nd_proof Gamma A' :=
  _nd_alpha_hyp (S (frm_depth A)) Gamma A A' IN ALPHA (Nat.lt_succ_diag_r _).

Definition nd_alpha (Gamma : list (frm L)) (A : frm L) (A' : frm L) (ALPHA : A ≡ A') : nd_proof Gamma A -> nd_proof Gamma A' :=
  nd_cut Gamma A' A (nd_alpha_hyp (A :: Gamma) A A' (or_introl eq_refl) ALPHA).

Corollary _subst_head (s : subst L) (Gamma : list (frm L)) (Gamma' : list (frm L)) (A : frm L)
  (INCL : subst_incl s Gamma Gamma' = true)
  : subst_incl s (A :: Gamma) (subst_frm s A :: Gamma') = true.
Proof.
  apply subst_incl_cons'; [exact INCL | now rewrite subst_frm_canonical].
Qed.

Corollary _subst_instance (s : subst L) (x : ivar) (A : frm L) (t : trm L)
  : let z := chi_frm s (All_frm x A) in subst_frm (one_subst z (subst_trm s t)) (subst_frm (cons_subst x (Var_trm z) s) A) = subst_frm s (subst_frm (one_subst x t) A).
Proof.
  intros z. subst z. now rewrite subst_All_instance, compose_one_subst_frm.
Qed.

Fixpoint nd_transport (s : subst L) (Gamma : list (frm L)) (Gamma' : list (frm L)) (A : frm L) (PF : nd_proof Gamma A) (INCL : subst_incl s Gamma Gamma' = true) {struct PF}
  : nd_proof Gamma' (subst_frm s A).
Proof.
  destruct PF.
  - destruct (subst_incl_get s Gamma Gamma' A INCL IN) as [p FOUND].
    eapply nd_alpha_hyp with (A := p).
    + exact (proj1 FOUND).
    + rewrite alpha_equiv_iff_subst_nil_eq, subst_frm_canonical. symmetry. exact (proj2 FOUND).
  - apply ND_IMP_I. exact (nd_transport s _ _ _ PF (_subst_head s Gamma Gamma' A INCL)).
  - apply ND_IMP_E with (A := subst_frm s A).
    + exact (nd_transport s _ _ _ PF1 INCL).
    + exact (nd_transport s _ _ _ PF2 INCL).
  - apply ND_NEG_I with (B := subst_frm s B).
    + exact (nd_transport s _ _ _ PF1 (_subst_head s Gamma Gamma' A INCL)).
    + exact (nd_transport s _ _ _ PF2 (_subst_head s Gamma Gamma' A INCL)).
  - apply ND_NEG_E with (A := subst_frm s A).
    + exact (nd_transport s _ _ _ PF1 INCL).
    + exact (nd_transport s _ _ _ PF2 INCL).
  - apply ND_RAA with (B := subst_frm s B).
    + exact (nd_transport s _ _ _ PF1 (_subst_head s Gamma Gamma' (Neg_frm A) INCL)).
    + exact (nd_transport s _ _ _ PF2 (_subst_head s Gamma Gamma' (Neg_frm A) INCL)).
  - set (y' := fresh_ivar (subst_frm s (All_frm x A) :: Gamma')).
    apply ND_ALL_I with (y := y').
    + intros p IN. apply fresh_ivar_not_free. now right.
    + apply fresh_ivar_not_free. now left.
    + eapply nd_recast with (A := subst_frm (cons_subst y (Var_trm y') s) (subst_frm (one_subst x (Var_trm y)) A)).
      * rewrite subst_eigen_rename by exact FREE. symmetry. exact (subst_All_instance s x A (Var_trm y')).
      * exact (nd_transport _ _ _ _ PF (subst_incl_fresh' s Gamma Gamma' y (Var_trm y') INCL FRESH)).
  - set (z := chi_frm s (All_frm x A)).
    set (A' := subst_frm (cons_subst x (Var_trm z) s) A).
    exact (nd_recast Gamma' _ _ (_subst_instance s x A t) (ND_ALL_E Gamma' z (subst_trm s t) A' (nd_transport s _ _ _ PF INCL))).
  - apply ND_EQN_I.
  - eapply nd_recast with (EQ := _subst_instance s x A t').
    apply ND_EQN_E with (t := subst_trm s t).
    + exact (nd_transport s _ _ _ PF1 INCL).
    + exact (nd_recast Gamma' _ _ (eq_sym (_subst_instance s x A t)) (nd_transport s _ _ _ PF2 INCL)).
Defined.

Definition nd_weaken (Gamma : list (frm L)) (Gamma' : list (frm L)) (A : frm L) (PF : nd_proof Gamma A) (INCL : L.incl Gamma Gamma')
  : nd_proof Gamma' A.
Proof.
  apply nd_alpha with (A := subst_frm nil_subst A).
  - apply subst_nil_frm. reflexivity.
  - exact (nd_transport nil_subst _ _ _ PF (subst_incl_nil' _ _ INCL)).
Defined.

Definition nd_gen (Gamma : list (frm L)) (x : ivar) (A : frm L) (FRESH : forall p, L.In p Gamma -> is_free_in_frm x p = false) (PF : nd_proof Gamma A)
  : nd_proof Gamma (All_frm x A).
Proof.
  apply ND_ALL_I with (y := x).
  - exact FRESH.
  - rewrite is_free_in_frm_unfold, Nat.eqb_refl. apply andb_false_r.
  - apply nd_transport with (Gamma := Gamma); [exact PF | ].
    apply subst_incl_fresh'; [apply subst_incl_nil', L.incl_refl | exact FRESH].
Defined.

End ND_TRANSPORT.

Section ND_DERIVED.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition _nd_extend (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : nd_proof Gamma B) : nd_proof (A :: Gamma) B :=
  nd_weaken Gamma _ B PF (L.incl_tl A (L.incl_refl _)).

Definition _nd_head (Gamma : list (frm L)) (A : frm L) : nd_proof (A :: Gamma) A :=
  ND_HYP (A :: Gamma) A (or_introl eq_refl).

Definition nd_con_i (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : nd_proof Gamma A) (PF' : nd_proof Gamma B)
  : nd_proof Gamma (Con_frm A B).
Proof.
  apply ND_NEG_I with (B := B); [exact (_nd_extend _ _ _ PF') | ].
  apply ND_IMP_E with (A := A); [apply _nd_head | exact (_nd_extend _ _ _ PF)].
Defined.

Definition nd_con_e_l (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : nd_proof Gamma (Con_frm A B))
  : nd_proof Gamma A.
Proof.
  apply ND_RAA with (B := Imp_frm A (Neg_frm B)); [ | exact (_nd_extend _ _ _ PF)].
  apply ND_IMP_I. apply ND_NEG_E with (A := A); [apply _nd_head | ].
  apply ND_HYP. right. now left.
Defined.

Definition nd_con_e_r (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : nd_proof Gamma (Con_frm A B))
  : nd_proof Gamma B.
Proof.
  apply ND_RAA with (B := Imp_frm A (Neg_frm B)); [ | exact (_nd_extend _ _ _ PF)].
  apply ND_IMP_I. apply ND_HYP. right. now left.
Defined.

Definition nd_iff_i (Gamma : list (frm L)) (A : frm L) (B : frm L) : nd_proof Gamma (Imp_frm A B) -> nd_proof Gamma (Imp_frm B A) -> nd_proof Gamma (Iff_frm A B) :=
  nd_con_i Gamma (Imp_frm A B) (Imp_frm B A).

Definition nd_iff_e_l (Gamma : list (frm L)) (A : frm L) (B : frm L) : nd_proof Gamma (Iff_frm A B) -> nd_proof Gamma (Imp_frm A B) :=
  nd_con_e_l Gamma (Imp_frm A B) (Imp_frm B A).

Definition nd_iff_e_r (Gamma : list (frm L)) (A : frm L) (B : frm L) : nd_proof Gamma (Iff_frm A B) -> nd_proof Gamma (Imp_frm B A) :=
  nd_con_e_r Gamma (Imp_frm A B) (Imp_frm B A).

Definition nd_dis_i_l (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : nd_proof Gamma A)
  : nd_proof Gamma (Dis_frm A B).
Proof.
  apply ND_NEG_I with (B := A); [exact (_nd_extend _ _ _ PF) | ].
  apply nd_con_e_l with (B := Neg_frm B). apply _nd_head.
Defined.

Definition nd_dis_i_r (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : nd_proof Gamma B)
  : nd_proof Gamma (Dis_frm A B).
Proof.
  apply ND_NEG_I with (B := B); [exact (_nd_extend _ _ _ PF) | ].
  apply nd_con_e_r with (A := Neg_frm A). apply _nd_head.
Defined.

Definition _nd_against (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : nd_proof (A :: Gamma) B)
  : nd_proof (Neg_frm B :: Gamma) (Neg_frm A).
Proof.
  apply ND_NEG_I with (B := B).
  - eapply nd_weaken; [exact PF | ]. intros p IN. simpl in *. tauto.
  - apply ND_HYP. right. now left.
Defined.

Definition nd_dis_e (Gamma : list (frm L)) (A : frm L) (B : frm L) (C : frm L) (PF : nd_proof Gamma (Dis_frm A B)) (LEFT : nd_proof (A :: Gamma) C) (RIGHT : nd_proof (B :: Gamma) C)
  : nd_proof Gamma C.
Proof.
  apply ND_RAA with (B := Con_frm (Neg_frm A) (Neg_frm B)); [ | exact (_nd_extend _ _ _ PF)].
  apply nd_con_i; [exact (_nd_against _ _ _ LEFT) | exact (_nd_against _ _ _ RIGHT)].
Defined.

Definition nd_exs_i (Gamma : list (frm L)) (x : ivar) (t : trm L) (A : frm L) (PF : nd_proof Gamma (subst_frm (one_subst x t) A))
  : nd_proof Gamma (Exs_frm x A).
Proof.
  apply ND_NEG_I with (B := subst_frm (one_subst x t) A); [exact (_nd_extend _ _ _ PF) | ].
  exact (ND_ALL_E _ x t (Neg_frm A) (_nd_head _ _)).
Defined.

Definition nd_exs_e (Gamma : list (frm L)) (x : ivar) (y : ivar) (A : frm L) (B : frm L) (FRESH : forall p, L.In p Gamma -> is_free_in_frm y p = false) (FREE : is_free_in_frm y (Exs_frm x A) = false) (FREE' : is_free_in_frm y B = false) (PF : nd_proof Gamma (Exs_frm x A)) (CASE : nd_proof (subst_frm (one_subst x (Var_trm y)) A :: Gamma) B)
  : nd_proof Gamma B.
Proof.
  apply ND_RAA with (B := All_frm x (Neg_frm A)); [ | exact (_nd_extend _ _ _ PF)].
  apply ND_ALL_I with (y := y); [ | exact FREE | exact (_nd_against _ _ _ CASE)].
  intros p [<- | IN]; [exact FREE' | now apply FRESH].
Defined.

End ND_DERIVED.

Section COUPLES.

Context {L : language}.

#[local] Abbreviation varcouples := (varcouples (L := L)).

Definition _couple (k : nat) : frm L :=
  Eqn_frm (Var_trm (k + k)) (Var_trm (S (k + k))).

Fixpoint _couple_subst (n : nat) : subst L :=
  match n with
  | O => nil_subst
  | S n' => subst_compose (_couple_subst n') (one_subst (n' + n') (Var_trm (S (n' + n'))))
  end.

Lemma _couple_subst_even (n : nat) (k : nat)
  : _couple_subst n (k + k) = Var_trm (if (k <? n)%nat then S (k + k) else k + k).
Proof.
  induction n as [ | n IH].
  - reflexivity.
  - simpl. unfold subst_compose. rewrite IH. rewrite subst_trm_unfold. unfold one_subst, cons_subst, nil_subst.
    destruct (k <? n)%nat eqn: LT, (k <? S n)%nat eqn: LT'; destruct (B.decide _); try reflexivity; rewrite ?Nat.ltb_lt, ?Nat.ltb_ge in *; try congruence; lia.
Qed.

Lemma _couple_subst_odd (n : nat) (k : nat)
  : _couple_subst n (S (k + k)) = Var_trm (S (k + k)).
Proof.
  induction n as [ | n IH]; [reflexivity | ].
  simpl. unfold subst_compose. rewrite IH, subst_trm_unfold. unfold one_subst, cons_subst, nil_subst.
  destruct (B.decide _); [lia | reflexivity].
Qed.

Lemma _couple_subst_trms (n : nat) (m : nat)
  (LE : n <= m)
  : subst_trms (_couple_subst m) (fst (varcouples n)) = snd (varcouples n) /\ subst_trms (_couple_subst m) (snd (varcouples n)) = snd (varcouples n).
Proof.
  induction n as [ | n IH]; [now split | ].
  assert (LE' : n <= m) by lia. obtain (LEFT & RIGHT) with LE' by IH.
  assert (LT : (n <? m)%nat = true) by now rewrite Nat.ltb_lt.
  simpl varcouples. destruct (varcouples n) as [ts ts'] eqn: EQ. simpl fst in *. simpl snd in *.
  split.
  - rewrite subst_trms_unfold, subst_trm_unfold. now rewrite _couple_subst_even, LT, LEFT.
  - rewrite subst_trms_unfold, subst_trm_unfold. now rewrite _couple_subst_odd, RIGHT.
Qed.

Fixpoint _couple_ctx (n : nat) (Gamma : list (frm L)) {struct n} : list (frm L) :=
  match n with
  | O => Gamma
  | S n' => _couple_ctx n' (_couple n' :: Gamma)
  end.

Lemma _couple_ctx_incl (n : nat) (Gamma : list (frm L))
  : L.incl Gamma (_couple_ctx n Gamma).
Proof.
  revert Gamma. induction n as [ | n IH]; intros Gamma p IN; [exact IN | ].
  apply IH. now right.
Qed.

Lemma _couple_ctx_in (n : nat) (Gamma : list (frm L)) (k : nat)
  (LT : k < n)
  : L.In (_couple k) (_couple_ctx n Gamma).
Proof.
  revert Gamma. induction n as [ | n IH]; [lia | ]. intros Gamma.
  destruct (Nat.eq_dec k n) as [-> | NE].
  - apply _couple_ctx_incl with (n := n) (Gamma := _couple n :: Gamma). now left.
  - apply IH. lia.
Qed.

Section INTRO_EQNS.

Context (A : frm L).

Fixpoint _nd_eqns_imp (n : nat) (Gamma : list (frm L)) (PF : nd_proof (_couple_ctx n Gamma) A) {struct n}
  : nd_proof Gamma (eqns_imp A n).
Proof.
  destruct n as [ | n]; [exact PF | ].
  apply ND_IMP_I. apply _nd_eqns_imp. exact PF.
Defined.

End INTRO_EQNS.

Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Section ELIM_EQNS.

Context (Gamma : list (frm L)) (A : frm L) (PF : nd_proof Gamma A).

Fixpoint _nd_switch (n : nat) (IN : forall k, k < n -> L.In (_couple k) Gamma) {struct n}
  : nd_proof Gamma (subst_frm (_couple_subst n) A).
Proof.
  destruct n as [ | n].
  - apply nd_alpha with (A := A); [ | exact PF]. symmetry. apply subst_nil_frm. reflexivity.
  - set (A' := subst_frm (_couple_subst n) A).
    eapply nd_recast with (A := subst_frm (one_subst (n + n) (Var_trm (S (n + n)))) A').
    + symmetry. apply subst_compose_frm_spec.
    + apply ND_EQN_E with (t := Var_trm (n + n)).
      * apply ND_HYP. apply IN. lia.
      * eapply nd_recast with (A := A').
        { rewrite trivial_subst. symmetry. apply subst_frm_canonical. }
        { apply _nd_switch. intros k LT. apply IN. lia. }
Defined.

End ELIM_EQNS.

Lemma _couple_ctx_bounds (n : nat) (Gamma : list (frm L)) (p : frm L)
  (IN : L.In p (_couple_ctx n Gamma))
  : L.In p Gamma \/ exists k, k < n /\ p = _couple k.
Proof.
  revert Gamma IN. induction n as [ | n IH]; intros Gamma IN; [now left | ].
  obtain [IN' | (k & LT & EQ)] with IN by IH.
  - destruct IN' as [<- | IN']; [ | now left]. right. exists n. split; [lia | reflexivity].
  - right. exists k. split; [lia | exact EQ].
Qed.

Lemma _couple_ctx_fresh (n : nat) (p : frm L)
  (IN : L.In p (_couple_ctx n []))
  : is_free_in_frm (n + n) p = false.
Proof.
  obtain [IN' | (k & LT & ->)] with IN by _couple_ctx_bounds; [contradiction | ].
  unfold _couple. rewrite is_free_in_frm_unfold, orb_false_iff. split; rewrite is_free_in_trm_unfold, Nat.eqb_neq; lia.
Qed.

Lemma _couple_untouched (n : nat) (m : nat) (t : trm L)
  (LE : n <= m)
  : subst_trms (one_subst (m + m) t) (fst (varcouples n)) = fst (varcouples n) /\ subst_trms (one_subst (m + m) t) (snd (varcouples n)) = snd (varcouples n).
Proof.
  induction n as [ | n IH]; [now split | ].
  assert (LE' : n <= m) by lia. obtain (LEFT & RIGHT) with LE' by IH.
  simpl varcouples. destruct (varcouples n) as [ts ts']. simpl fst in *. simpl snd in *.
  split.
  - rewrite subst_trms_unfold, subst_trm_unfold, LEFT. unfold one_subst, cons_subst. destruct (B.decide _); [lia | reflexivity].
  - rewrite subst_trms_unfold, subst_trm_unfold, RIGHT. unfold one_subst, cons_subst. destruct (B.decide _); [lia | reflexivity].
Qed.

Corollary _fun_axm_form (f : L.(function_symbols))
  : let n := L.(function_arity_table) f in eqns_imp (Eqn_frm (Fun_trm f (fst (varcouples n))) (Fun_trm f (snd (varcouples n)))) n = Fun_eqAxm f.
Proof.
  intros n. unfold Fun_eqAxm. fold n. destruct (varcouples n). reflexivity.
Qed.

Corollary _rel_axm_form (R : L.(relation_symbols))
  : let n := L.(relation_arity_table) R in eqns_imp (Imp_frm (Rel_frm R (fst (varcouples n))) (Rel_frm R (snd (varcouples n)))) n = Rel_eqAxm R.
Proof.
  intros n. unfold Rel_eqAxm. fold n. destruct (varcouples n). reflexivity.
Qed.

Definition _nd_rel_axiom (R : L.(relation_symbols))
  : nd_proof [] (Rel_eqAxm R).
Proof.
  set (n := L.(relation_arity_table) R).
  eapply nd_recast with (EQ := _rel_axm_form R). apply _nd_eqns_imp. apply ND_IMP_I.
  eapply nd_recast with (A := subst_frm (_couple_subst n) (Rel_frm R (fst (varcouples n)))).
  - simpl. f_equal. exact (proj1 (_couple_subst_trms n n (le_n n))).
  - apply _nd_switch.
    + apply ND_HYP. now left.
    + intros k LT. right. now apply _couple_ctx_in.
Defined.

(** The placeholder at 2n is outside all n pairs. Generalize it before
    instantiating it with the original function application. *)
Definition _nd_fun_axiom (f : L.(function_symbols))
  : nd_proof [] (Fun_eqAxm f).
Proof.
  set (n := L.(function_arity_table) f).
  set (t := Fun_trm f (fst (varcouples n))).
  set (t' := Fun_trm f (snd (varcouples n))).
  set (z := n + n).
  set (A := Imp_frm (Eqn_frm (Var_trm z) t) (Eqn_frm (Var_trm z) t')).
  eapply nd_recast with (EQ := _fun_axm_form f). apply _nd_eqns_imp.
  apply ND_IMP_E with (A := Eqn_frm t t); [ | apply ND_EQN_I].
  eapply nd_recast with (A := subst_frm (one_subst z t) A).
  - unfold A. simpl. unfold z, t, t'. pose proof (_couple_untouched n n t (le_n n)) as UNTOUCHED. unfold t, n in *. rewrite !subst_trm_unfold.
    rewrite_prj1 UNTOUCHED.
    rewrite_prj2 UNTOUCHED.
    unfold one_subst, cons_subst. destruct (B.decide _); [reflexivity | contradiction].
  - apply ND_ALL_E. apply nd_gen; [apply _couple_ctx_fresh | ]. apply ND_IMP_I.
    eapply nd_recast with (A := subst_frm (_couple_subst n) (Eqn_frm (Var_trm z) t)).
    + simpl. unfold t, t', z. rewrite !subst_trm_unfold, _couple_subst_even, Nat.ltb_irrefl.
      pose proof (_couple_subst_trms n n (le_n n)) as SWITCH. unfold n in *. now rewrite_prj1 SWITCH.
    + apply _nd_switch.
      * apply ND_HYP. now left.
      * intros k LT. right. now apply _couple_ctx_in.
Defined.

End COUPLES.

#[local]
Tactic Notation "nd_assumption" :=
  apply ND_HYP; simpl; tauto.

Section HILBERT_TO_ND.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Fixpoint hilbert_to_nd (ps : list (frm L)) (p : frm L) (PF : proof ps p) {struct PF}
  : nd_proof ps p.
Proof.
  destruct PF.
  - nd_assumption.
  - apply ND_IMP_E with (A := p).
    + exact (nd_weaken _ _ _ (hilbert_to_nd _ _ PF1) (L.incl_appl _ (L.incl_refl _))).
    + exact (nd_weaken _ _ _ (hilbert_to_nd _ _ PF2) (L.incl_appr _ (L.incl_refl _))).
  - exact (nd_gen _ x _ NOT_FREE (hilbert_to_nd _ _ PF)).
  - apply ND_IMP_I. apply ND_IMP_I. nd_assumption.
  - apply ND_IMP_I. apply ND_IMP_I. apply ND_IMP_I.
    apply ND_IMP_E with (A := q).
    + apply ND_IMP_E with (A := p); nd_assumption.
    + apply ND_IMP_E with (A := p); nd_assumption.
  - apply ND_IMP_I. apply ND_IMP_I. apply ND_RAA with (B := p).
    + nd_assumption.
    + apply ND_IMP_E with (A := Neg_frm q); nd_assumption.
  - apply ND_IMP_I. apply ND_ALL_E. nd_assumption.
  - apply ND_IMP_I. apply nd_gen; [ | nd_assumption].
    intros p' [<- | IN]; [exact NOT_FREE | contradiction].
  - apply ND_IMP_I. apply ND_IMP_I. apply ND_ALL_I with (y := x).
    + intros p' [<- | [<- | IN]]; [ | | contradiction]; rewrite is_free_in_frm_unfold, Nat.eqb_refl; apply andb_false_r.
    + rewrite is_free_in_frm_unfold, Nat.eqb_refl. apply andb_false_r.
    + apply ND_IMP_E with (A := subst_frm (one_subst x (Var_trm x)) p).
      * apply ND_ALL_E with (A := Imp_frm p q) (x := x) (t := Var_trm x). nd_assumption.
      * apply ND_ALL_E. nd_assumption.
  - apply ND_EQN_I.
  - apply ND_IMP_I.
    set (A := Eqn_frm (@Var_trm L 2) (Var_trm 0)).
    eapply nd_recast with (A := subst_frm (one_subst 2 (Var_trm 1)) A).
    + vm_compute. reflexivity.
    + apply ND_EQN_E with (t := Var_trm 0); [nd_assumption | ].
      eapply nd_recast with (A := Eqn_frm (Var_trm 0) (Var_trm 0)); [ | apply ND_EQN_I].
      vm_compute. reflexivity.
  - apply ND_IMP_I. apply ND_IMP_I.
    set (A := Eqn_frm (@Var_trm L 0) (Var_trm 3)).
    eapply nd_recast with (A := subst_frm (one_subst 3 (Var_trm 2)) A).
    + vm_compute. reflexivity.
    + apply ND_EQN_E with (t := Var_trm 1); [nd_assumption | ].
      eapply nd_recast with (A := Eqn_frm (Var_trm 0) (Var_trm 1)); [ | nd_assumption].
      vm_compute. reflexivity.
  - apply _nd_fun_axiom.
  - apply _nd_rel_axiom.
Defined.

Theorem nd_proves_iff_proves' (Gamma : ensemble (frm L)) (p : frm L)
  : nd_proves Gamma p <-> Gamma ⊢ p.
Proof.
  split; [apply nd_proves_implies_proves | ].
  intros (ps & INCL & [PF]). exact (nd_proves_intro Gamma p ps INCL (hilbert_to_nd ps p PF)).
Qed.

End HILBERT_TO_ND.

Section HILBERT_COMBINATORS.

Context {L : language}.

Definition hproof (Gamma : list (frm L)) (p : frm L) : Type@{Set_u} :=
  sigT (fun ps : list (frm L) => (proof ps p * L.incl ps Gamma)%type).

Definition hproof_lift (Gamma : list (frm L)) (ps : list (frm L)) (p : frm L) (INCL : L.incl ps Gamma) (PF : proof ps p) : hproof Gamma p :=
  @existT _ _ ps (PF, INCL).

Definition hproof_axiom (Gamma : list (frm L)) (p : frm L) : proof [] p -> hproof Gamma p :=
  hproof_lift Gamma [] p (L.incl_nil_l Gamma).

Definition hproof_hyp (Gamma : list (frm L)) (p : frm L) (IN : L.In p Gamma)
  : hproof Gamma p.
Proof.
  eapply hproof_lift with (ps := [p]); [ | apply AXM].
  intros q [<- | F]; [exact IN | contradiction].
Defined.

Definition hproof_mp (Gamma : list (frm L)) (p : frm L) (p' : frm L) (PF : hproof Gamma (Imp_frm p p')) (PF' : hproof Gamma p)
  : hproof Gamma p'.
Proof.
  destruct PF as (ps & H & INCL), PF' as (ps' & H' & INCL').
  apply hproof_lift with (ps := ps ++ ps').
  - now apply L.incl_app.
  - exact (MP _ _ _ _ H H').
Defined.

Definition hproof_weaken (Gamma : list (frm L)) (Gamma' : list (frm L)) (p : frm L) (INCL : L.incl Gamma Gamma') (PF : hproof Gamma p)
  : hproof Gamma' p.
Proof.
  destruct PF as (ps & H & SUB). eapply hproof_lift; [ | exact H].
  intros q IN. apply INCL. now apply SUB.
Defined.

Definition hproof_gen (Gamma : list (frm L)) (x : ivar) (p : frm L) (FRESH : forall q, L.In q Gamma -> is_free_in_frm x q = false) (PF : hproof Gamma p)
  : hproof Gamma (All_frm x p).
Proof.
  destruct PF as (ps & H & INCL). apply hproof_lift with (ps := ps); [exact INCL | ].
  apply GEN; [ | exact H]. intros q IN. apply FRESH. now apply INCL.
Defined.

Fixpoint proof_nodes {ps : list (frm L)} {A : frm L} (PF : proof ps A) : nat :=
  match PF with
  | MP _ _ _ _ pf pf' => S (proof_nodes pf + proof_nodes pf')
  | GEN _ _ _ _ pf => S (proof_nodes pf)
  | _ => 1
  end.

Definition hproof_nodes {Gamma : list (frm L)} {A : frm L} (PF : hproof Gamma A) : nat :=
  proof_nodes (fst (projT2 PF)).

Corollary hproof_nodes_weaken (Gamma : list (frm L)) (Gamma' : list (frm L)) (A : frm L) (PF : hproof Gamma A)
  (INCL : L.incl Gamma Gamma')
  : hproof_nodes (hproof_weaken Gamma Gamma' A INCL PF) = hproof_nodes PF.
Proof.
  destruct PF as (ps & pf & SUB). reflexivity.
Qed.

Corollary hproof_nodes_axiom (Gamma : list (frm L)) (A : frm L) (PF : proof [] A)
  : hproof_nodes (hproof_axiom Gamma A PF) = proof_nodes PF.
Proof.
  reflexivity.
Qed.

Corollary hproof_nodes_hyp (Gamma : list (frm L)) (A : frm L)
  (IN : L.In A Gamma)
  : hproof_nodes (hproof_hyp Gamma A IN) = 1.
Proof.
  reflexivity.
Qed.

Corollary hproof_nodes_mp (Gamma : list (frm L)) (A : frm L) (A' : frm L) (PF : hproof Gamma (Imp_frm A A')) (PF' : hproof Gamma A)
  : hproof_nodes (hproof_mp Gamma A A' PF PF') = S (hproof_nodes PF + hproof_nodes PF').
Proof.
  destruct PF as (ps & pf & INCL), PF' as (ps' & pf' & INCL'). reflexivity.
Qed.

Corollary hproof_nodes_gen (Gamma : list (frm L)) (x : ivar) (A : frm L) (PF : hproof Gamma A)
  (FRESH : forall p : frm L, L.In p Gamma -> is_free_in_frm x p = false)
  : hproof_nodes (hproof_gen Gamma x A FRESH PF) = S (hproof_nodes PF).
Proof.
  destruct PF as (ps & pf & INCL). reflexivity.
Qed.

Definition hproof_specialize (Gamma : list (frm L)) (x : ivar) (t : trm L) (p : frm L) : hproof Gamma (All_frm x p) -> hproof Gamma (subst_frm (one_subst x t) p) :=
  hproof_mp Gamma _ _ (hproof_axiom Gamma _ (FA1 p x t)).

Definition _hproof_const (Gamma : list (frm L)) (p : frm L) (p' : frm L) : hproof Gamma p' -> hproof Gamma (Imp_frm p p') :=
  hproof_mp Gamma _ _ (hproof_axiom Gamma _ (IMP1 p' p)).

Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition hproof_recast (Gamma : list (frm L)) (A : frm L) (A' : frm L) (EQ : A = A') (PF : hproof Gamma A) : hproof Gamma A' :=
  match B.decide (A = A') with
  | left EQ' => @eq_rect _ A (hproof Gamma) PF A' EQ'
  | right NE => False_rect _ (NE EQ)
  end.

Corollary proof_nodes_id (A : frm L)
  : proof_nodes (proof_id A) = 5.
Proof.
  reflexivity.
Qed.

Corollary proof_nodes_compose (A : frm L) (B : frm L) (C : frm L)
  : proof_nodes (proof_compose A B C) = 7.
Proof.
  reflexivity.
Qed.

Lemma hproof_nodes_const (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : hproof Gamma B)
  : hproof_nodes (_hproof_const Gamma A B PF) = hproof_nodes PF + 2.
Proof.
  unfold _hproof_const. rewrite hproof_nodes_mp, hproof_nodes_axiom.
  cbn [proof_nodes]. lia.
Qed.

Corollary proof_nodes_positive (ps : list (frm L)) (A : frm L) (PF : proof ps A)
  : 1 <= proof_nodes PF.
Proof.
  destruct PF; cbn [proof_nodes]; lia.
Qed.

Lemma hproof_nodes_recast (Gamma : list (frm L)) (A : frm L) (A' : frm L) (PF : hproof Gamma A)
  (EQ : A = A')
  : hproof_nodes (hproof_recast Gamma A A' EQ PF) = hproof_nodes PF.
Proof.
  unfold hproof_recast.
  destruct (B.decide (A = A')) as [EQ' | NE].
  - destruct EQ'. reflexivity.
  - contradiction.
Qed.

Section DEDUCTION.

Context (A : frm L).

#[local] Abbreviation dec := (frm_eq_dec function_symbols_hasEqDec constant_symbols_hasEqDec relation_symbols_hasEqDec).

Lemma _discharge_subset (Gamma : list (frm L)) (ps : list (frm L))
  (INCL : L.incl ps (A :: Gamma))
  : L.incl (L.remove dec A ps) Gamma.
Proof.
  intros p IN. rewrite L.in_remove_iff in IN. destruct IN as (IN & NE).
  obtain [EQ | IN'] with IN by INCL; congruence.
Qed.

Corollary _discharge_original (ps : list (frm L))
  : L.incl ps (A :: L.remove dec A ps).
Proof.
  intros p IN. simpl. rewrite L.in_remove_iff. destruct (B.decide (p = A)); intuition congruence.
Qed.

Corollary _discharge_unused (Gamma : list (frm L)) (ps : list (frm L))
  (INCL : L.incl ps (A :: Gamma))
  (NOT_IN : ~ L.In A ps)
  : L.incl ps Gamma.
Proof.
  intros p IN. obtain [<- | IN'] with IN by INCL; [contradiction | exact IN'].
Qed.

Fixpoint _hproof_deduce (Gamma : list (frm L)) (ps : list (frm L)) (p : frm L) (PF : proof ps p) (INCL : L.incl ps (A :: Gamma)) {struct PF}
  : hproof Gamma (Imp_frm A p).
Proof.
  destruct PF.
  - destruct (B.decide (p = A)) as [EQ | NE].
    + exact (hproof_recast Gamma (Imp_frm A A) _ (f_equal (Imp_frm A) (eq_sym EQ)) (hproof_axiom Gamma _ (proof_id A))).
    + apply _hproof_const. apply hproof_hyp.
      assert (IN : L.In p [p]) by now left. obtain [EQ | IN'] with IN by INCL; congruence.
  - destruct (L.in_dec dec A (ps1 ++ ps2)) as [USED | NOT_IN].
    2: { apply _hproof_const. eapply hproof_lift with (ps := ps1 ++ ps2); [now apply _discharge_unused | exact (MP ps1 ps2 p q PF1 PF2)]. }
    apply hproof_mp with (p := Imp_frm A p).
    + apply hproof_mp with (p := Imp_frm A (Imp_frm p q)).
      * apply hproof_axiom. apply IMP2.
      * eapply _hproof_deduce; [exact PF1 | ]. intros B IN. apply INCL. rewrite L.in_app_iff. now left.
    + eapply _hproof_deduce; [exact PF2 | ]. intros B IN. apply INCL. rewrite L.in_app_iff. now right.
  - destruct (L.in_dec dec A ps) as [IN | NOT_IN].
    + apply hproof_weaken with (Gamma := L.remove dec A ps); [now apply _discharge_subset | ].
      apply hproof_mp with (p := Imp_frm A (All_frm x A)).
      * apply hproof_mp with (p := Imp_frm (All_frm x A) (All_frm x q)).
        { apply hproof_axiom. apply proof_compose. }
        { apply hproof_mp with (p := All_frm x (Imp_frm A q)).
          - apply hproof_axiom. apply FA3.
          - apply hproof_gen.
            + intros p IN'. rewrite L.in_remove_iff in IN'. apply NOT_FREE. exact (proj1 IN').
            + exact (_hproof_deduce _ ps q PF (_discharge_original ps)).
        }
      * apply hproof_axiom. apply FA2. now apply NOT_FREE.
    + apply _hproof_const. eapply hproof_lift with (ps := ps).
      * now apply _discharge_unused.
      * exact (GEN ps q x NOT_FREE PF).
  - apply _hproof_const. apply hproof_axiom. apply IMP1.
  - apply _hproof_const. apply hproof_axiom. apply IMP2.
  - apply _hproof_const. apply hproof_axiom. apply CP.
  - apply _hproof_const. apply hproof_axiom. apply FA1.
  - apply _hproof_const. apply hproof_axiom. now apply FA2.
  - apply _hproof_const. apply hproof_axiom. apply FA3.
  - apply _hproof_const. apply hproof_axiom. apply EQN_REFL.
  - apply _hproof_const. apply hproof_axiom. apply EQN_SYM.
  - apply _hproof_const. apply hproof_axiom. apply EQN_TRANS.
  - apply _hproof_const. apply hproof_axiom. apply EQN_FUN.
  - apply _hproof_const. apply hproof_axiom. apply EQN_REL.
Defined.

Fixpoint deduction_nodes {ps : list (frm L)} {B : frm L} (PF : proof ps B) : nat :=
  match PF with
  | AXM p => if B.decide (p = A) then 5 else 3
  | MP ps1 ps2 p q pf pf' => if L.in_dec dec A (ps1 ++ ps2) then deduction_nodes pf + deduction_nodes pf' + 3 else S (proof_nodes pf + proof_nodes pf') + 2
  | GEN ps q x NOT_FREE pf => if L.in_dec dec A ps then deduction_nodes pf + 13 else S (proof_nodes pf) + 2
  | _ => 3
  end.

Lemma deduction_nodes_spec (ps : list (frm L)) (B : frm L) (PF : proof ps B) (Gamma : list (frm L))
  (INCL : L.incl ps (A :: Gamma))
  : hproof_nodes (_hproof_deduce Gamma ps B PF INCL) = deduction_nodes PF.
Proof.
  revert Gamma INCL. induction PF; intros Gamma INCL; cbn [_hproof_deduce deduction_nodes].
  all: try solve [rewrite hproof_nodes_const, hproof_nodes_axiom; reflexivity].
  - destruct (B.decide (p = A)) as [EQ | NE].
    + rewrite hproof_nodes_recast, hproof_nodes_axiom, proof_nodes_id. reflexivity.
    + rewrite hproof_nodes_const, hproof_nodes_hyp. reflexivity.
  - destruct (L.in_dec dec A (ps1 ++ ps2)) as [USED | NOT_IN].
    + rewrite !hproof_nodes_mp, hproof_nodes_axiom, IHPF1, IHPF2.
      cbn [proof_nodes]. lia.
    + rewrite hproof_nodes_const. reflexivity.
  - destruct (L.in_dec dec A ps) as [USED | NOT_IN].
    + rewrite hproof_nodes_weaken, !hproof_nodes_mp, !hproof_nodes_axiom, hproof_nodes_gen, IHPF, proof_nodes_compose.
      cbn [proof_nodes]. lia.
    + rewrite hproof_nodes_const. reflexivity.
Qed.

Lemma deduction_nodes_lower (ps : list (frm L)) (B : frm L) (PF : proof ps B)
  : proof_nodes PF + 2 <= deduction_nodes PF.
Proof.
  induction PF; cbn [deduction_nodes proof_nodes]; try lia.
  - destruct (B.decide (p = A)); lia.
  - destruct (L.in_dec dec A (ps1 ++ ps2)); lia.
  - destruct (L.in_dec dec A ps); lia.
Qed.

Lemma deduction_nodes_upper (ps : list (frm L)) (B : frm L) (PF : proof ps B)
  : deduction_nodes PF + 8 <= 13 * proof_nodes PF.
Proof.
  induction PF; cbn [deduction_nodes proof_nodes]; try lia.
  - destruct (B.decide (p = A)); lia.
  - pose proof (proof_nodes_positive _ _ PF1) as POS1.
    pose proof (proof_nodes_positive _ _ PF2) as POS2.
    destruct (L.in_dec dec A (ps1 ++ ps2)); lia.
  - pose proof (proof_nodes_positive _ _ PF) as POS.
    destruct (L.in_dec dec A ps); lia.
Qed.

Lemma deduction_nodes_unused (ps : list (frm L)) (B : frm L) (PF : proof ps B)
  (NOT_IN : ~ L.In A ps)
  : deduction_nodes PF = proof_nodes PF + 2.
Proof.
  destruct PF; cbn [deduction_nodes proof_nodes]; try reflexivity.
  - destruct (B.decide (p = A)) as [EQ | NE].
    + exfalso. apply NOT_IN. simpl. now left.
    + reflexivity.
  - destruct (L.in_dec dec A (ps1 ++ ps2)) as [USED | UNUSED]; [contradiction | reflexivity].
  - destruct (L.in_dec dec A ps) as [USED | UNUSED]; [contradiction | reflexivity].
Qed.

End DEDUCTION.

Definition hproof_deduction (Gamma : list (frm L)) (A : frm L) (p : frm L) (PF : hproof (A :: Gamma) p)
  : hproof Gamma (Imp_frm A p).
Proof.
  destruct PF as (ps & H & INCL). exact (_hproof_deduce A Gamma ps p H INCL).
Defined.

Definition hproof_cut (Gamma : list (frm L)) (A : frm L) (p : frm L) (PF : hproof (A :: Gamma) p) : hproof Gamma A -> hproof Gamma p :=
  hproof_mp Gamma _ _ (hproof_deduction Gamma A p PF).

Definition hproof_deduction_nodes (A : frm L) (Gamma : list (frm L)) (B : frm L) (PF : hproof Gamma B) : nat :=
  deduction_nodes A (fst (projT2 PF)).

Corollary hproof_deduction_nodes_spec (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : hproof (A :: Gamma) B)
  : hproof_nodes (hproof_deduction Gamma A B PF) = hproof_deduction_nodes A (A :: Gamma) B PF.
Proof.
  destruct PF as (ps & pf & INCL). apply deduction_nodes_spec.
Qed.

Corollary hproof_nodes_cut (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : hproof (A :: Gamma) B) (PF' : hproof Gamma A)
  : hproof_nodes (hproof_cut Gamma A B PF PF') = hproof_deduction_nodes A (A :: Gamma) B PF + hproof_nodes PF' + 1.
Proof.
  unfold hproof_cut. rewrite hproof_nodes_mp, hproof_deduction_nodes_spec. lia.
Qed.

Corollary hproof_deduction_nodes_weaken (Gamma : list (frm L)) (Gamma' : list (frm L)) (A : frm L) (B : frm L) (PF : hproof Gamma B)
  (INCL : L.incl Gamma Gamma')
  : hproof_deduction_nodes A Gamma' B (hproof_weaken Gamma Gamma' B INCL PF) = hproof_deduction_nodes A Gamma B PF.
Proof.
  destruct PF as (ps & pf & SUB). reflexivity.
Qed.

Definition _hproof_extend (Gamma : list (frm L)) (A : frm L) (p : frm L) : hproof Gamma p -> hproof (A :: Gamma) p :=
  hproof_weaken Gamma (A :: Gamma) p (L.incl_tl _ (L.incl_refl Gamma)).

Definition _hproof_head (Gamma : list (frm L)) (A : frm L) : hproof (A :: Gamma) A :=
  hproof_hyp (A :: Gamma) A (or_introl eq_refl).

Definition _hproof_contra (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : hproof Gamma (Imp_frm A B)) : hproof Gamma (Neg_frm B) -> hproof Gamma (Neg_frm A) :=
  hproof_mp Gamma _ _ (hproof_mp Gamma _ _ (hproof_axiom Gamma _ (proof_cp1 A B)) PF).

Definition _hproof_neg (Gamma : list (frm L)) (A : frm L) (B : frm L) (PF : hproof (A :: Gamma) B) (PF' : hproof (A :: Gamma) (Neg_frm B))
  : hproof Gamma (Neg_frm A).
Proof.
  apply _hproof_contra with (B := Bot_frm).
  - apply hproof_deduction. apply hproof_mp with (p := B); [ | exact PF].
    apply hproof_mp with (p := Neg_frm B); [ | exact PF']. apply hproof_axiom. apply proof_ex_falso.
  - unfold Bot_frm. apply hproof_mp with (p := All_frm 0 (Eqn_frm (Var_trm 0) (Var_trm 0))).
    + apply hproof_axiom. apply proof_dni.
    + apply hproof_axiom. apply GEN; [easy | apply EQN_REFL].
Defined.

Fixpoint _hproof_alpha (n : nat) (Gamma : list (frm L)) (A : frm L) (A' : frm L) (ALPHA : A ≡ A') (BOUND : frm_depth A < n) (PF : hproof Gamma A) {struct n}
  : hproof Gamma A'.
Proof.
  destruct n as [ | n]; [now exfalso | ].
  destruct A as [R ts | t u | A | A B | x A], A' as [R' ts' | t' u' | A' | A' B' | x' A']; try solve [exfalso; rewrite alpha_equiv_iff_subst_nil_eq in ALPHA; discriminate].
  - eapply hproof_recast; [ | exact PF]. now apply _atomic_alpha_eq.
  - eapply hproof_recast; [ | exact PF]. now apply _atomic_alpha_eq.
  - apply _hproof_contra with (B := A); [ | exact PF].
    apply hproof_deduction. apply _hproof_alpha with (n := n) (A := A').
    + symmetry. now apply _alpha_neg.
    + obtain EQ with ALPHA by alpha_equiv_compath_rank. simpl in *. lia.
    + apply _hproof_head.
  - apply hproof_deduction. apply _hproof_alpha with (n := n) (A := B).
    + exact (proj2 (_alpha_imp A A' B B' ALPHA)).
    + simpl in BOUND. lia.
    + apply hproof_mp with (p := A).
      * now apply _hproof_extend.
      * apply _hproof_alpha with (n := n) (A := A').
        { symmetry. exact (proj1 (_alpha_imp A A' B B' ALPHA)). }
        { obtain EQ with ALPHA by alpha_equiv_compath_rank. simpl in *. lia. }
        { apply _hproof_head. }
  - apply hproof_mp with (p := All_frm x A); [ | exact PF].
    apply hproof_weaken with (Gamma := []); [apply L.incl_nil_l | ].
    apply hproof_deduction. apply hproof_gen.
    + intros q [<- | IN]; [ | contradiction]. rewrite alpha_equiv_compat_fresh with (ALPHA := ALPHA).
      rewrite is_free_in_frm_unfold, Nat.eqb_refl. apply andb_false_r.
    + eapply _hproof_alpha with (n := n) (A := subst_frm (one_subst x (Var_trm x')) A).
      * rewrite alpha_All_instance with (ALPHA := ALPHA), trivial_subst. apply subst_nil_frm. reflexivity.
      * rewrite subst_preserves_rank. simpl in BOUND. lia.
      * apply hproof_specialize. apply _hproof_head.
Defined.

Definition hproof_alpha (Gamma : list (frm L)) (A : frm L) (A' : frm L) (ALPHA : A ≡ A') : hproof Gamma A -> hproof Gamma A' :=
  _hproof_alpha (S (frm_depth A)) Gamma A A' ALPHA (Nat.lt_succ_diag_r _).

Definition hproof_all_intro (Gamma : list (frm L)) (x : ivar) (y : ivar) (A : frm L) (FRESH : forall p, L.In p Gamma -> is_free_in_frm y p = false) (FREE : is_free_in_frm y (All_frm x A) = false) (PF : hproof Gamma (subst_frm (one_subst x (Var_trm y)) A))
  : hproof Gamma (All_frm x A).
Proof.
  eapply hproof_alpha; [ | exact (hproof_gen Gamma y _ FRESH PF)].
  apply alpha_All_frm with (z := y).
  - rewrite trivial_subst, subst_frm_canonical. reflexivity.
  - rewrite is_free_in_frm_unfold, Nat.eqb_refl. apply andb_false_r.
  - exact FREE.
Defined.

End HILBERT_COMBINATORS.

Section HILBERT_SUBSTITUTION.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Lemma _subst_split (s : subst L) (x : ivar) (y : ivar) (p : frm L)
  (FRESH : is_free_in_frm y p = false)
  (FRESH' : is_free_in_frm y (subst_frm s p) = false)
  : subst_frm (one_subst y (s x)) (subst_frm (cons_subst y (Var_trm y) s) (subst_frm (one_subst x (Var_trm y)) p)) = subst_frm s p.
Proof.
  rewrite subst_eigen_rename by now rewrite is_free_in_frm_unfold, FRESH.
  rewrite <- subst_compose_frm_spec. apply equiv_subst_in_frm_implies_subst_frm_same.
  intros z FREE. unfold one_subst.
  rewrite <- distr_compose_one with (FREE := FREE).
  - unfold cons_subst. destruct (B.decide (z = x)) as [-> | NE]; [reflexivity | ].
    unfold subst_compose. apply subst_nil_trm.
    intros u IN. unfold nil_subst. destruct (B.decide (u = y)); [ | reflexivity].
    subst u. assert (FREE' : is_free_in_frm y (subst_frm s p) = true).
    { rewrite <- free_in_frm_wrt_iff. now exists z. }
    congruence.
  - change (frm_is_fresh_in_subst y s (All_frm x p) = true).
    unfold frm_is_fresh_in_subst. rewrite L.forallb_forall.
    rewrite <- frm_is_fresh_in_subst_iff in FRESH'. unfold frm_is_fresh_in_subst in FRESH'.
    rewrite L.forallb_forall in FRESH'. intros u IN. apply FRESH'. simpl in IN. now apply L.in_remove in IN.
Qed.

Lemma _subst_split_rest (s : subst L) (x : ivar) (y : ivar) (p : frm L) (xs : list ivar)
  (SAME : forall u, is_free_in_frm u p = true -> ~ L.In u (x :: xs) -> s u = Var_trm u)
  : forall u, is_free_in_frm u (subst_frm (one_subst x (Var_trm y)) p) = true -> ~ L.In u xs -> cons_subst y (Var_trm y) s u = Var_trm u.
Proof.
  intros u FREE NOT_IN. unfold cons_subst. destruct (B.decide (u = y)) as [-> | NE]; [reflexivity | ].
  rewrite <- free_in_frm_wrt_iff in FREE. destruct FREE as (z & FREE & IN).
  unfold one_subst, cons_subst, nil_subst in IN.
  destruct (B.decide (z = x)) as [EQ | NE']; rewrite is_free_in_trm_unfold, Nat.eqb_eq in IN; [congruence | ].
  subst z. apply SAME; [exact FREE | ]. simpl. intuition congruence.
Qed.

(** Rename one remaining variable away from both the source and all
    substitution images. Reinsert its image after the recursive call. *)
Fixpoint _hproof_subst (xs : list ivar) (s : subst L) (p : frm L) (PF : hproof [] p) (SAME : forall u, is_free_in_frm u p = true -> ~ L.In u xs -> s u = Var_trm u) {struct xs}
  : hproof [] (subst_frm s p).
Proof.
  destruct xs as [ | x xs].
  - eapply hproof_alpha; [ | exact PF]. symmetry. apply subst_nil_frm.
    intros u FREE. apply SAME; [exact FREE | easy].
  - set (y := fresh_ivar [p; subst_frm s p]).
    assert (FRESH : is_free_in_frm y p = false) by exact (fresh_ivar_not_free [p; subst_frm s p] p (or_introl eq_refl)).
    assert (FRESH' : is_free_in_frm y (subst_frm s p) = false).
    { apply fresh_ivar_not_free. right. now left. }
    eapply hproof_recast with (EQ := _subst_split s x y p FRESH FRESH').
    apply hproof_specialize. apply hproof_gen; [easy | ].
    apply _hproof_subst with (xs := xs).
    + apply hproof_specialize. apply hproof_gen; [easy | exact PF].
    + now apply _subst_split_rest.
Defined.

Definition hproof_subst_axiom (Gamma : list (frm L)) (s : subst L) (p : frm L) (PF : proof [] p)
  : hproof Gamma (subst_frm s p).
Proof.
  apply hproof_weaken with (Gamma := []); [apply L.incl_nil_l | ].
  apply _hproof_subst with (xs := L.nodup ivar_hasEqDec (fvs_frm p)).
  - now apply hproof_axiom.
  - intros u FREE NOT_IN. rewrite L.nodup_In, fv_is_free_in_frm in NOT_IN. contradiction.
Defined.

Definition hproof_eqn_refl (Gamma : list (frm L)) (t : trm L)
  : hproof Gamma (Eqn_frm t t).
Proof.
  destruct (B.decide (t = Var_trm 0)) as [EQ | NE].
  - eapply hproof_recast with (A := Eqn_frm (Var_trm 0) (Var_trm 0)).
    + now rewrite EQ.
    + apply hproof_axiom. apply EQN_REFL.
  - eapply hproof_recast with (A := subst_frm (one_subst 0 t) (Eqn_frm (Var_trm 0) (Var_trm 0))).
    + simpl. rewrite !subst_trm_unfold. reflexivity.
    + apply hproof_specialize. apply hproof_axiom. apply GEN; [easy | apply EQN_REFL].
Defined.

Definition _hproof_sym (Gamma : list (frm L)) (t : trm L) (t' : trm L) (PF : hproof Gamma (Eqn_frm t t'))
  : hproof Gamma (Eqn_frm t' t).
Proof.
  apply hproof_mp with (p := Eqn_frm t t'); [ | exact PF].
  set (s := fun x : ivar => match x with O => t | _ => t' end).
  eapply hproof_recast; [ | exact (hproof_subst_axiom Gamma s _ EQN_SYM)].
  simpl. rewrite !subst_trm_unfold. reflexivity.
Defined.

Definition _hproof_trans (Gamma : list (frm L)) (t : trm L) (t' : trm L) (t'' : trm L) (PF : hproof Gamma (Eqn_frm t t')) (PF' : hproof Gamma (Eqn_frm t' t''))
  : hproof Gamma (Eqn_frm t t'').
Proof.
  apply hproof_mp with (p := Eqn_frm t' t''); [ | exact PF'].
  apply hproof_mp with (p := Eqn_frm t t'); [ | exact PF].
  set (s := fun x : ivar => match x with O => t | 1 => t' | _ => t'' end).
  eapply hproof_recast; [ | exact (hproof_subst_axiom Gamma s _ EQN_TRANS)].
  simpl. rewrite !subst_trm_unfold. reflexivity.
Defined.

Section TERMS.

Context (Gamma : list (frm L)) (s : subst L) (s' : subst L).
Context (EQ : forall x, hproof Gamma (Eqn_frm (s x) (s' x))).

Definition _couple_images {n : nat} (ts : trms L n) : subst L :=
  trms_map n (subst_trms s ts) (subst_trms s' ts).

Lemma _images_head (n : nat) (t : trm L) (ts : trms L n) (u : subst L)
  (BOUND : forall z, z < S n + S n -> u z = _couple_images (S_trms n t ts) z)
  : Eqn_frm (subst_trm s t) (subst_trm s' t) = subst_frm u (_couple n).
Proof.
  unfold _couple. simpl. rewrite !subst_trm_unfold with (s := u). rewrite !BOUND by lia.
  unfold _couple_images. rewrite !subst_trms_unfold with (ts := S_trms n t ts). simpl.
  repeat destruct (B.decide _); try lia; reflexivity.
Qed.

Lemma _images_tail (n : nat) (t : trm L) (ts : trms L n) (u : subst L)
  (BOUND : forall z, z < S n + S n -> u z = _couple_images (S_trms n t ts) z)
  : forall z, z < n + n -> u z = _couple_images ts z.
Proof.
  intros z LT. rewrite BOUND by lia. unfold _couple_images. rewrite !subst_trms_unfold with (ts := S_trms n t ts). simpl.
  repeat destruct (B.decide _); try lia; reflexivity.
Qed.

Fixpoint _hproof_trm (t : trm L) {struct t}
  : hproof Gamma (Eqn_frm (subst_trm s t) (subst_trm s' t))
with _hproof_trms {n : nat} (ts : trms L n) (u : subst L) (A : frm L) (BOUND : forall z, z < n + n -> u z = _couple_images ts z) (PF : hproof Gamma (subst_frm u (eqns_imp A n))) {struct ts}
  : hproof Gamma (subst_frm u A).
Proof.
  - destruct t as [x | f ts | c].
    + eapply hproof_recast; [ | exact (EQ x)]. now rewrite !subst_trm_unfold.
    + set (n := L.(function_arity_table) f).
      set (A := Eqn_frm (Fun_trm f (fst (varcouples n))) (Fun_trm f (snd (varcouples n)))).
      eapply hproof_recast with (A := subst_frm (_couple_images ts) A).
      * unfold A, _couple_images, n. simpl. rewrite !subst_trm_unfold.
        now rewrite varcouples_subst_fst, varcouples_subst_snd.
      * apply _hproof_trms with (ts := ts); [reflexivity | ].
        eapply hproof_recast; [ | exact (hproof_subst_axiom Gamma (_couple_images ts) _ (EQN_FUN f))].
        f_equal. symmetry. apply _fun_axm_form.
    + eapply hproof_recast with (A := Eqn_frm (Con_trm c) (Con_trm c)); [ | apply hproof_eqn_refl].
      now rewrite !subst_trm_unfold.
  - destruct ts as [ | n t ts]; [exact PF | ].
    eapply _hproof_trms with (ts := ts).
    + exact (_images_tail n t ts u BOUND).
    + apply hproof_mp with (p := subst_frm u (_couple n)); [exact PF | ].
      exact (hproof_recast Gamma _ _ (_images_head n t ts u BOUND) (_hproof_trm t)).
Defined.

Definition _hproof_rel (R : L.(relation_symbols)) (ts : trms L (L.(relation_arity_table) R))
  : hproof Gamma (Imp_frm (Rel_frm R (subst_trms s ts)) (Rel_frm R (subst_trms s' ts))).
Proof.
  set (n := L.(relation_arity_table) R).
  set (A := Imp_frm (Rel_frm R (fst (varcouples n))) (Rel_frm R (snd (varcouples n)))).
  eapply hproof_recast with (A := subst_frm (_couple_images ts) A).
  - unfold A, _couple_images, n. simpl. now rewrite varcouples_subst_fst, varcouples_subst_snd.
  - apply _hproof_trms with (ts := ts); [reflexivity | ].
    eapply hproof_recast; [ | exact (hproof_subst_axiom Gamma (_couple_images ts) _ (EQN_REL R))].
    f_equal. symmetry. apply _rel_axm_form.
Defined.

End TERMS.

(** Pointwise provable equality is stable under synchronously extending
    both substitutions. This keeps the induction on the original formula. *)
Fixpoint hproof_congruence (A : frm L) (Gamma : list (frm L)) (s : subst L) (s' : subst L) (EQ : forall x, hproof Gamma (Eqn_frm (s x) (s' x))) (PF : hproof Gamma (subst_frm s A)) {struct A}
  : hproof Gamma (subst_frm s' A).
Proof.
  destruct A as [R ts | t t' | A | A B | x A].
  - exact (hproof_mp Gamma _ _ (_hproof_rel Gamma s s' EQ R ts) PF).
  - eapply _hproof_trans with (t' := subst_trm s t).
    + apply _hproof_sym. exact (_hproof_trm Gamma s s' EQ t).
    + exact (_hproof_trans Gamma _ _ _ PF (_hproof_trm Gamma s s' EQ t')).
  - apply _hproof_contra with (B := subst_frm s A); [ | exact PF].
    apply hproof_deduction. apply hproof_congruence with (s := s').
    + intros z. apply _hproof_extend. apply _hproof_sym. exact (EQ z).
    + apply _hproof_head.
  - apply hproof_deduction. apply hproof_congruence with (s := s).
    + intros z. apply _hproof_extend. exact (EQ z).
    + apply hproof_mp with (p := subst_frm s A).
      * apply _hproof_extend. exact PF.
      * apply hproof_congruence with (s := s').
        { intros z. apply _hproof_extend. apply _hproof_sym. exact (EQ z). }
        { apply _hproof_head. }
  - set (y := fresh_ivar (subst_frm s' (All_frm x A) :: Gamma)).
    apply hproof_all_intro with (y := y).
    + intros p IN. apply fresh_ivar_not_free. now right.
    + apply fresh_ivar_not_free. now left.
    + eapply hproof_recast with (EQ := eq_sym (subst_All_instance s' x A (Var_trm y))).
      apply hproof_congruence with (s := cons_subst x (Var_trm y) s).
      * intros z. unfold cons_subst. destruct (B.decide (z = x)); [apply hproof_eqn_refl | apply EQ].
      * eapply hproof_recast with (EQ := subst_All_instance s x A (Var_trm y)).
        apply hproof_specialize. exact PF.
Defined.

Definition hproof_eqn_subst (Gamma : list (frm L)) (x : ivar) (t : trm L) (t' : trm L) (A : frm L) (EQ : hproof Gamma (Eqn_frm t t')) (PF : hproof Gamma (subst_frm (one_subst x t) A))
  : hproof Gamma (subst_frm (one_subst x t') A).
Proof.
  apply hproof_congruence with (s := one_subst x t); [ | exact PF].
  intros z. unfold one_subst, cons_subst. destruct (B.decide (z = x)); [exact EQ | apply hproof_eqn_refl].
Defined.

Fixpoint nd_to_hilbert (Gamma : list (frm L)) (A : frm L) (PF : nd_proof Gamma A) {struct PF}
  : hproof Gamma A.
Proof.
  destruct PF.
  - now apply hproof_hyp.
  - exact (hproof_deduction Gamma A B (nd_to_hilbert _ _ PF)).
  - exact (hproof_mp Gamma A B (nd_to_hilbert _ _ PF1) (nd_to_hilbert _ _ PF2)).
  - exact (_hproof_neg Gamma A B (nd_to_hilbert _ _ PF1) (nd_to_hilbert _ _ PF2)).
  - apply hproof_mp with (p := A); [ | exact (nd_to_hilbert _ _ PF1)].
    apply hproof_mp with (p := Neg_frm A); [ | exact (nd_to_hilbert _ _ PF2)].
    apply hproof_axiom. apply proof_ex_falso.
  - apply hproof_mp with (p := Neg_frm (Neg_frm A)).
    + apply hproof_axiom. apply proof_dne.
    + exact (_hproof_neg Gamma (Neg_frm A) B (nd_to_hilbert _ _ PF1) (nd_to_hilbert _ _ PF2)).
  - exact (hproof_all_intro Gamma x y A FRESH FREE (nd_to_hilbert _ _ PF)).
  - exact (hproof_specialize Gamma x t A (nd_to_hilbert _ _ PF)).
  - apply hproof_eqn_refl.
  - exact (hproof_eqn_subst Gamma x t t' A (nd_to_hilbert _ _ PF1) (nd_to_hilbert _ _ PF2)).
Defined.

End HILBERT_SUBSTITUTION.

End FolProofTheory.

Module FolSequent.

Import ListNotations.
Import FolNotations.
Import FolHilbert.
Import FolProofTheory.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Variant lk_rule : Set :=
  | R_AX
  | R_NEG_L
  | R_NEG_R
  | R_IMP_L
  | R_IMP_R
  | R_ALL_L
  | R_ALL_R
  | R_CUT.

Section SEQUENTS.

Context {L : language}.

Inductive lk_proof (CUT : bool) : nat -> list (frm L) -> list (frm L) -> Type@{Set_u} :=
  | LK_AX (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (P : frm L)
    (ATOM : is_atomic_frm P = true)
    (IN_L : L.In P Gamma)
    (IN_R : L.In P Delta)
    : lk_proof CUT n Gamma Delta
  | LK_NEG_L (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L)
    (IN : L.In (Neg_frm A) Gamma)
    (PF : lk_proof CUT n Gamma (A :: Delta))
    : lk_proof CUT (S n) Gamma Delta
  | LK_NEG_R (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L)
    (IN : L.In (Neg_frm A) Delta)
    (PF : lk_proof CUT n (A :: Gamma) Delta)
    : lk_proof CUT (S n) Gamma Delta
  | LK_IMP_L (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (B : frm L)
    (IN : L.In (Imp_frm A B) Gamma)
    (PF : lk_proof CUT n Gamma (A :: Delta))
    (PF' : lk_proof CUT n (B :: Gamma) Delta)
    : lk_proof CUT (S n) Gamma Delta
  | LK_IMP_R (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (B : frm L)
    (IN : L.In (Imp_frm A B) Delta)
    (PF : lk_proof CUT n (A :: Gamma) (B :: Delta))
    : lk_proof CUT (S n) Gamma Delta
  | LK_ALL_L (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (x : ivar) (t : trm L) (A : frm L)
    (IN : L.In (All_frm x A) Gamma)
    (PF : lk_proof CUT n (subst_frm (one_subst x t) A :: Gamma) Delta)
    : lk_proof CUT (S n) Gamma Delta
  | LK_ALL_R (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (x : ivar) (y : ivar) (A : frm L)
    (IN : L.In (All_frm x A) Delta)
    (FRESH_L : forall p, L.In p Gamma -> is_free_in_frm y p = false)
    (FRESH_R : forall p, L.In p Delta -> is_free_in_frm y p = false)
    (PF : lk_proof CUT n Gamma (subst_frm (one_subst x (Var_trm y)) A :: Delta))
    : lk_proof CUT (S n) Gamma Delta
  | LK_CUT (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L)
    (CUT_OK : CUT = true)
    (PF : lk_proof CUT n Gamma (A :: Delta))
    (PF' : lk_proof CUT n (A :: Gamma) Delta)
    : lk_proof CUT (S n) Gamma Delta.

Section TREE.

Context {CUT : bool}.

Fixpoint lk_profile {n : nat} {Gamma : list (frm L)} {Delta : list (frm L)} (PF : lk_proof CUT n Gamma Delta) {struct PF} : nat * list lk_rule :=
  match PF with
  | LK_AX _ _ _ _ _ _ _ _ => (0, [R_AX])
  | LK_NEG_L _ _ _ _ _ _ pf =>
    let (k, rs) := lk_profile pf in (S k, R_NEG_L :: rs)
  | LK_NEG_R _ _ _ _ _ _ pf =>
    let (k, rs) := lk_profile pf in (S k, R_NEG_R :: rs)
  | LK_IMP_L _ _ _ _ _ _ _ pf pf' =>
    let (k, rs) := lk_profile pf in
    let (k', rs') := lk_profile pf' in (S (Nat.max k k'), R_IMP_L :: rs ++ rs')
  | LK_IMP_R _ _ _ _ _ _ _ pf =>
    let (k, rs) := lk_profile pf in (S k, R_IMP_R :: rs)
  | LK_ALL_L _ _ _ _ _ _ _ _ pf =>
    let (k, rs) := lk_profile pf in (S k, R_ALL_L :: rs)
  | LK_ALL_R _ _ _ _ _ _ _ _ _ _ pf =>
    let (k, rs) := lk_profile pf in (S k, R_ALL_R :: rs)
  | LK_CUT _ _ _ _ _ _ pf pf' =>
    let (k, rs) := lk_profile pf in
    let (k', rs') := lk_profile pf' in (S (Nat.max k k'), R_CUT :: rs ++ rs')
  end.

Fixpoint lk_formulae {n : nat} {Gamma : list (frm L)} {Delta : list (frm L)} (PF : lk_proof CUT n Gamma Delta) {struct PF} : list (frm L) :=
  match PF with
  | LK_AX _ _ Gamma Delta _ _ _ _ => Gamma ++ Delta
  | LK_NEG_L _ _ Gamma Delta _ _ pf => Gamma ++ Delta ++ lk_formulae pf
  | LK_NEG_R _ _ Gamma Delta _ _ pf => Gamma ++ Delta ++ lk_formulae pf
  | LK_IMP_L _ _ Gamma Delta _ _ _ pf pf' => Gamma ++ Delta ++ lk_formulae pf ++ lk_formulae pf'
  | LK_IMP_R _ _ Gamma Delta _ _ _ pf => Gamma ++ Delta ++ lk_formulae pf
  | LK_ALL_L _ _ Gamma Delta _ _ _ _ pf => Gamma ++ Delta ++ lk_formulae pf
  | LK_ALL_R _ _ Gamma Delta _ _ _ _ _ _ pf => Gamma ++ Delta ++ lk_formulae pf
  | LK_CUT _ _ Gamma Delta _ _ pf pf' => Gamma ++ Delta ++ lk_formulae pf ++ lk_formulae pf'
  end.

Fixpoint lk_terms {n : nat} {Gamma : list (frm L)} {Delta : list (frm L)} (PF : lk_proof CUT n Gamma Delta) {struct PF} : list (trm L) :=
  match PF with
  | LK_AX _ _ _ _ _ _ _ _ => []
  | LK_NEG_L _ _ _ _ _ _ pf => lk_terms pf
  | LK_NEG_R _ _ _ _ _ _ pf => lk_terms pf
  | LK_IMP_L _ _ _ _ _ _ _ pf pf' => lk_terms pf ++ lk_terms pf'
  | LK_IMP_R _ _ _ _ _ _ _ pf => lk_terms pf
  | LK_ALL_L _ _ _ _ _ t _ _ pf => t :: lk_terms pf
  | LK_ALL_R _ _ _ _ _ y _ _ _ _ pf => Var_trm y :: lk_terms pf
  | LK_CUT _ _ _ _ _ _ pf pf' => lk_terms pf ++ lk_terms pf'
  end.

Definition lk_height {n : nat} {Gamma : list (frm L)} {Delta : list (frm L)} (PF : lk_proof CUT n Gamma Delta) : nat :=
  fst (lk_profile PF).

Definition lk_rule_trace {n : nat} {Gamma : list (frm L)} {Delta : list (frm L)} (PF : lk_proof CUT n Gamma Delta) : list lk_rule :=
  snd (lk_profile PF).

End TREE.

End SEQUENTS.

Section TRANSPORT.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Corollary _atom_sub (s : subst L) (p : frm L)
  (ATOM : is_atomic_frm p = true)
  : is_atomic_frm (subst_frm s p) = true.
Proof.
  destruct p; simpl in *; congruence.
Qed.

Lemma _atom_in (s : subst L) (Gamma : list (frm L)) (Gamma' : list (frm L)) (p : frm L)
  (ATOM : is_atomic_frm p = true)
  (SUB : subst_incl s Gamma Gamma' = true)
  (IN : L.In p Gamma)
  : L.In (subst_frm s p) Gamma'.
Proof.
  rewrite subst_incl_spec' in SUB. obtain (q & MEM & EQ) with IN by SUB.
  assert (Q : is_atomic_frm q = true).
  { obtain ATOM' with ATOM by _atom_sub. rewrite EQ in ATOM'. destruct q; exact ATOM'. }
  now rewrite EQ, atomic_frm_canonical.
Qed.

Lemma _all_sub (s : subst L) (x : ivar) (x' : ivar) (A : frm L) (A' : frm L) (t : trm L)
  (EQ : subst_frm s (All_frm x A) = subst_frm nil_subst (All_frm x' A'))
  : subst_frm (cons_subst x t s) A = subst_frm (one_subst x' t) A'.
Proof.
  unfold one_subst. rewrite <- subst_All_instance. symmetry. rewrite <- subst_All_instance.
  simpl in EQ. now injection EQ as -> ->.
Qed.

Corollary _fresh_left (Gamma : list (frm L)) (Delta : list (frm L)) (p : frm L)
  (IN : L.In p Gamma)
  : is_free_in_frm (fresh_ivar (Gamma ++ Delta)) p = false.
Proof.
  apply fresh_ivar_not_free. now apply L.in_or_app; left.
Qed.

Corollary _fresh_right (Gamma : list (frm L)) (Delta : list (frm L)) (p : frm L)
  (IN : L.In p Delta)
  : is_free_in_frm (fresh_ivar (Gamma ++ Delta)) p = false.
Proof.
  apply fresh_ivar_not_free. now apply L.in_or_app; right.
Qed.

Section REINDEX.

Context (CUT : bool).

Definition lk_reindex (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta)
  : forall s : subst L, forall Gamma' : list (frm L), forall Delta' : list (frm L), subst_incl s Gamma Gamma' = true -> subst_incl s Delta Delta' = true -> {PF' : lk_proof CUT n Gamma' Delta' | lk_profile PF' = lk_profile PF}.
Proof.
  induction PF as [n Gamma Delta P ATOM IN_L IN_R | n Gamma Delta A IN PF IH | n Gamma Delta A IN PF IH | n Gamma Delta A B IN PF IH PF' IH' | n Gamma Delta A B IN PF IH | n Gamma Delta x t A IN PF IH | n Gamma Delta x y A IN FRESH_L FRESH_R PF IH | n Gamma Delta A CUT_OK PF IH PF' IH']; intros s G D SUB SUB'.
  - assert (IN : L.In (subst_frm s P) G) by now eapply _atom_in with (Gamma := Gamma).
    assert (IN' : L.In (subst_frm s P) D) by now eapply _atom_in with (Gamma := Delta).
    exists (LK_AX CUT n G D _ (_atom_sub s P ATOM) IN IN'). reflexivity.
  - destruct (subst_incl_get s Gamma G _ SUB IN) as (p & WITNESS).
    pose proof (proj1 WITNESS) as MEM. pose proof (proj2 WITNESS) as EQ.
    destruct p as [ | | A' | | ]; try discriminate.
    assert (LFT : subst_incl s (A :: Delta) (A' :: D) = true).
    { apply subst_incl_cons'; [exact SUB' | ]. simpl in EQ. now injection EQ. }
    destruct (IH s G _ SUB LFT) as (pf & OBS).
    exists (LK_NEG_L CUT n G D A' MEM pf). simpl. now rewrite OBS.
  - destruct (subst_incl_get s Delta D _ SUB' IN) as (p & WITNESS).
    pose proof (proj1 WITNESS) as MEM. pose proof (proj2 WITNESS) as EQ.
    destruct p as [ | | A' | | ]; try discriminate.
    assert (LFT : subst_incl s (A :: Gamma) (A' :: G) = true).
    { apply subst_incl_cons'; [exact SUB | ]. simpl in EQ. now injection EQ. }
    destruct (IH s _ D LFT SUB') as (pf & OBS).
    exists (LK_NEG_R CUT n G D A' MEM pf). simpl. now rewrite OBS.
  - destruct (subst_incl_get s Gamma G _ SUB IN) as (p & WITNESS).
    pose proof (proj1 WITNESS) as MEM. pose proof (proj2 WITNESS) as EQ.
    destruct p as [ | | | A' B' | ]; try discriminate.
    simpl in EQ. injection EQ as EA EB.
    destruct (IH s G _ SUB (subst_incl_cons' _ _ _ _ _ SUB' EA)) as (pf & OBS).
    destruct (IH' s _ D (subst_incl_cons' _ _ _ _ _ SUB EB) SUB') as (pf' & OBS').
    exists (LK_IMP_L CUT n G D A' B' MEM pf pf'). simpl. now rewrite OBS, OBS'.
  - destruct (subst_incl_get s Delta D _ SUB' IN) as (p & WITNESS).
    pose proof (proj1 WITNESS) as MEM. pose proof (proj2 WITNESS) as EQ.
    destruct p as [ | | | A' B' | ]; try discriminate.
    simpl in EQ. injection EQ as EA EB.
    destruct (IH s _ _ (subst_incl_cons' _ _ _ _ _ SUB EA) (subst_incl_cons' _ _ _ _ _ SUB' EB)) as (pf & OBS).
    exists (LK_IMP_R CUT n G D A' B' MEM pf). simpl. now rewrite OBS.
  - destruct (subst_incl_get s Gamma G _ SUB IN) as (p & WITNESS).
    pose proof (proj1 WITNESS) as MEM. pose proof (proj2 WITNESS) as EQ.
    destruct p as [ | | | | x' A' ]; try discriminate.
    assert (LFT : subst_incl s (subst_frm (one_subst x t) A :: Gamma) (subst_frm (one_subst x' (subst_trm s t)) A' :: G) = true).
    { apply subst_incl_cons'; [exact SUB | ]. rewrite subst_frm_canonical, compose_one_subst_frm.
      now apply _all_sub.
    }
    destruct (IH s _ D LFT SUB') as (pf & OBS).
    exists (LK_ALL_L CUT n G D x' _ A' MEM pf). simpl. now rewrite OBS.
  - destruct (subst_incl_get s Delta D _ SUB' IN) as (p & WITNESS).
    pose proof (proj1 WITNESS) as MEM. pose proof (proj2 WITNESS) as EQ.
    destruct p as [ | | | | x' A' ]; try discriminate.
    set (z := fresh_ivar (G ++ D)).
    assert (LFT : subst_incl (cons_subst y (Var_trm z) s) (subst_frm (one_subst x (Var_trm y)) A :: Delta) (subst_frm (one_subst x' (Var_trm z)) A' :: D) = true).
    { apply subst_incl_cons'.
      - now apply subst_incl_fresh'.
      - rewrite subst_frm_canonical, subst_eigen_rename by now apply FRESH_R. now apply _all_sub.
    }
    destruct (IH _ G _ (subst_incl_fresh' _ _ _ _ _ SUB FRESH_L) LFT) as (pf & OBS).
    exists (LK_ALL_R CUT n G D x' z A' MEM (_fresh_left G D) (_fresh_right G D) pf). simpl. now rewrite OBS.
  - destruct (IH s G _ SUB (_subst_head _ _ _ A SUB')) as (pf & OBS).
    destruct (IH' s _ D (_subst_head _ _ _ A SUB) SUB') as (pf' & OBS').
    exists (LK_CUT CUT n G D _ CUT_OK pf pf'). simpl. now rewrite OBS, OBS'.
Defined.

End REINDEX.

End TRANSPORT.

Section STRUCTURE.

Context {L : language}.

Definition lk_lift (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta)
  : forall m : nat, n <= m -> lk_proof CUT m Gamma Delta.
Proof.
  induction PF as [n Gamma Delta P ATOM IN_L IN_R | n Gamma Delta A IN PF IH | n Gamma Delta A IN PF IH | n Gamma Delta A B IN PF IH PF' IH' | n Gamma Delta A B IN PF IH | n Gamma Delta x t A IN PF IH | n Gamma Delta x y A IN FRESH_L FRESH_R PF IH | n Gamma Delta A CUT_OK PF IH PF' IH']; intros m LE.
  all: try solve [exact (LK_AX CUT m Gamma Delta P ATOM IN_L IN_R)].
  all: destruct m as [ | m]; [now exfalso | ].
  all: assert (CHILD : n <= m) by lia.
  - exact (LK_NEG_L CUT m Gamma Delta A IN (IH m CHILD)).
  - exact (LK_NEG_R CUT m Gamma Delta A IN (IH m CHILD)).
  - exact (LK_IMP_L CUT m Gamma Delta A B IN (IH m CHILD) (IH' m CHILD)).
  - exact (LK_IMP_R CUT m Gamma Delta A B IN (IH m CHILD)).
  - exact (LK_ALL_L CUT m Gamma Delta x t A IN (IH m CHILD)).
  - exact (LK_ALL_R CUT m Gamma Delta x y A IN FRESH_L FRESH_R (IH m CHILD)).
  - exact (LK_CUT CUT m Gamma Delta A CUT_OK (IH m CHILD) (IH' m CHILD)).
Defined.

Definition lk_allow_cut (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof false n Gamma Delta)
  : lk_proof true n Gamma Delta.
Proof.
  induction PF as [n Gamma Delta P ATOM IN_L IN_R | n Gamma Delta A IN PF IH | n Gamma Delta A IN PF IH | n Gamma Delta A B IN PF IH PF' IH' | n Gamma Delta A B IN PF IH | n Gamma Delta x t A IN PF IH | n Gamma Delta x y A IN FRESH_L FRESH_R PF IH | n Gamma Delta A CUT_OK PF IH PF' IH'].
  - exact (LK_AX true n Gamma Delta P ATOM IN_L IN_R).
  - exact (LK_NEG_L true n Gamma Delta A IN IH).
  - exact (LK_NEG_R true n Gamma Delta A IN IH).
  - exact (LK_IMP_L true n Gamma Delta A B IN IH IH').
  - exact (LK_IMP_R true n Gamma Delta A B IN IH).
  - exact (LK_ALL_L true n Gamma Delta x t A IN IH).
  - exact (LK_ALL_R true n Gamma Delta x y A IN FRESH_L FRESH_R IH).
  - discriminate.
Defined.

Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition lk_transport (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta) (s : subst L) (Gamma' : list (frm L)) (Delta' : list (frm L)) (SUB : subst_incl s Gamma Gamma' = true) (SUB' : subst_incl s Delta Delta' = true) : lk_proof CUT n Gamma' Delta' :=
  proj1_sig (lk_reindex CUT n Gamma Delta PF s Gamma' Delta' SUB SUB').

Corollary lk_transport_height' (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta) (s : subst L) (Gamma' : list (frm L)) (Delta' : list (frm L))
  (SUB : subst_incl s Gamma Gamma' = true)
  (SUB' : subst_incl s Delta Delta' = true)
  : lk_height (lk_transport CUT n Gamma Delta PF s Gamma' Delta' SUB SUB') = lk_height PF.
Proof.
  exact (f_equal (@fst _ _) (proj2_sig (lk_reindex CUT n Gamma Delta PF s Gamma' Delta' SUB SUB'))).
Qed.

Corollary lk_transport_trace' (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta) (s : subst L) (Gamma' : list (frm L)) (Delta' : list (frm L))
  (SUB : subst_incl s Gamma Gamma' = true)
  (SUB' : subst_incl s Delta Delta' = true)
  : lk_rule_trace (lk_transport CUT n Gamma Delta PF s Gamma' Delta' SUB SUB') = lk_rule_trace PF.
Proof.
  exact (f_equal (@snd _ _) (proj2_sig (lk_reindex CUT n Gamma Delta PF s Gamma' Delta' SUB SUB'))).
Qed.

Definition lk_weaken (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (Gamma' : list (frm L)) (Delta' : list (frm L)) (PF : lk_proof CUT n Gamma Delta) (SUB : L.incl Gamma Gamma') (SUB' : L.incl Delta Delta') : lk_proof CUT n Gamma' Delta' :=
  lk_transport CUT n Gamma Delta PF nil_subst Gamma' Delta' (subst_incl_nil' _ _ SUB) (subst_incl_nil' _ _ SUB').

Definition lk_substitute (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta) (s : subst L) : lk_proof CUT n (L.map (subst_frm s) Gamma) (L.map (subst_frm s) Delta) :=
  lk_transport CUT n Gamma Delta PF s _ _ (subst_incl_map' s Gamma) (subst_incl_map' s Delta).

Definition lk_eigen_instantiate (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (x : ivar) (y : ivar) (A : frm L) (t : trm L) (PF : lk_proof CUT n Gamma (subst_frm (one_subst x (Var_trm y)) A :: Delta)) (FRESH_L : forall p, L.In p Gamma -> is_free_in_frm y p = false) (FRESH_R : forall p, L.In p Delta -> is_free_in_frm y p = false) (FREE : is_free_in_frm y (All_frm x A) = false)
  : lk_proof CUT n Gamma (subst_frm (one_subst x t) A :: Delta).
Proof.
  eapply lk_transport with (s := one_subst y t); [exact PF | | ].
  - apply subst_incl_fresh'; [apply subst_incl_nil', L.incl_refl | exact FRESH_L].
  - apply subst_incl_cons'.
    + apply subst_incl_fresh'; [apply subst_incl_nil', L.incl_refl | exact FRESH_R].
    + now rewrite subst_frm_canonical, subst_eigen_instance.
Defined.

Definition lk_eigen_instantiate_left (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (x : ivar) (y : ivar) (A : frm L) (t : trm L) (PF : lk_proof CUT n (subst_frm (one_subst x (Var_trm y)) A :: Gamma) Delta) (FRESH_L : forall p, L.In p Gamma -> is_free_in_frm y p = false) (FRESH_R : forall p, L.In p Delta -> is_free_in_frm y p = false) (FREE : is_free_in_frm y (All_frm x A) = false)
  : lk_proof CUT n (subst_frm (one_subst x t) A :: Gamma) Delta.
Proof.
  eapply lk_transport with (s := one_subst y t); [exact PF | | ].
  - apply subst_incl_cons'.
    + apply subst_incl_fresh'; [apply subst_incl_nil', L.incl_refl | exact FRESH_L].
    + now rewrite subst_frm_canonical, subst_eigen_instance.
  - apply subst_incl_fresh'; [apply subst_incl_nil', L.incl_refl | exact FRESH_R].
Defined.

End STRUCTURE.

Section DERIVATIONS.

Context {L : language}.

Definition lk_tree (CUT : bool) (Gamma : list (frm L)) (Delta : list (frm L)) : Type@{Set_u} :=
  sigT (fun n : nat => lk_proof CUT n Gamma Delta).

Context (CUT : bool).

Definition lk_imp_l (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (B : frm L) (IN : L.In (Imp_frm A B) Gamma) (LEFT : lk_tree CUT Gamma (A :: Delta)) (RIGHT : lk_tree CUT (B :: Gamma) Delta)
  : lk_tree CUT Gamma Delta.
Proof.
  destruct LEFT as (n & pf). destruct RIGHT as (n' & pf').
  exists (S (Nat.max n n')). apply LK_IMP_L with (A := A) (B := B); [exact IN | | ].
  - exact (lk_lift CUT _ _ _ pf _ (Nat.le_max_l n n')).
  - exact (lk_lift CUT _ _ _ pf' _ (Nat.le_max_r n n')).
Defined.

Fixpoint _lk_id (r : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (IN_L : L.In A Gamma) (IN_R : L.In A Delta) (RANK : frm_depth A < r) {struct r}
  : lk_tree CUT Gamma Delta.
Proof.
  destruct r as [ | r]; [now exfalso | ].
  destruct A as [R ts | t t' | A | A B | x A].
  - exists 0. exact (LK_AX CUT 0 _ _ (Rel_frm R ts) eq_refl IN_L IN_R).
  - exists 0. exact (LK_AX CUT 0 _ _ (Eqn_frm t t') eq_refl IN_L IN_R).
  - assert (LT : frm_depth A < r) by now simpl in RANK; lia.
    destruct (_lk_id r (A :: Gamma) (A :: Delta) A (or_introl eq_refl) (or_introl eq_refl) LT) as (n & pf).
    exists (S (S n)). apply LK_NEG_R with (A := A); [exact IN_R | ].
    exact (LK_NEG_L CUT n (A :: Gamma) Delta A (or_intror IN_L) pf).
  - assert (LT : frm_depth A < r) by now simpl in RANK; lia.
    assert (LT' : frm_depth B < r) by now simpl in RANK; lia.
    pose proof (_lk_id r (A :: Gamma) (A :: B :: Delta) A (or_introl eq_refl) (or_introl eq_refl) LT) as LEFT.
    pose proof (_lk_id r (B :: A :: Gamma) (B :: Delta) B (or_introl eq_refl) (or_introl eq_refl) LT') as RIGHT.
    destruct (lk_imp_l (A :: Gamma) (B :: Delta) A B (or_intror IN_L) LEFT RIGHT) as (n & pf).
    exists (S n). exact (LK_IMP_R CUT _ _ _ A B IN_R pf).
  - set (y := fresh_ivar (Gamma ++ Delta)).
    set (B := subst_frm (one_subst x (Var_trm y)) A).
    assert (LT : frm_depth B < r).
    { unfold B. rewrite subst_preserves_rank. simpl in RANK. lia. }
    destruct (_lk_id r (B :: Gamma) (B :: Delta) B (or_introl eq_refl) (or_introl eq_refl) LT) as (n & pf).
    exists (S (S n)). apply LK_ALL_R with (x := x) (y := y) (A := A); [exact IN_R | exact (_fresh_left Gamma Delta) | exact (_fresh_right Gamma Delta) | ].
    exact (LK_ALL_L CUT _ _ _ x (Var_trm y) A IN_L pf).
Defined.

Definition lk_id (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (IN_L : L.In A Gamma) (IN_R : L.In A Delta) : lk_tree CUT Gamma Delta :=
  _lk_id (S (frm_depth A)) Gamma Delta A IN_L IN_R (Nat.lt_succ_diag_r _).

Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition lk_id_alpha (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (B : frm L) (IN_L : L.In A Gamma) (IN_R : L.In B Delta) (ALPHA : A ≡ B)
  : lk_tree CUT Gamma Delta.
Proof.
  destruct (lk_id [A] [A] A (or_introl eq_refl) (or_introl eq_refl)) as (n & pf).
  exists n. eapply lk_transport with (s := nil_subst); [exact pf | | ].
  - apply subst_incl_nil'. intros p [<- | IN]; [exact IN_L | contradiction].
  - apply subst_incl_alpha'. intros p [<- | IN]; [now exists B | contradiction].
Defined.

End DERIVATIONS.

Section REDUCTION.

Context {L : language}.

Definition fresh_on (y : ivar) (Gamma : list (frm L)) : Prop :=
  forall p, L.In p Gamma -> is_free_in_frm y p = false.

(** A principal inference contributes its premises after the residual
    occurrences of the cut formula have been eliminated. *)
Definition right_premises (C : frm L) (Gamma : list (frm L)) (Delta : list (frm L)) : Type@{Set_u} :=
  match C with
  | Neg_frm A => lk_tree false (A :: Gamma) Delta
  | Imp_frm A B => lk_tree false (A :: Gamma) (B :: Delta)
  | All_frm x A => sigT (fun y => (lk_tree false Gamma (subst_frm (one_subst x (Var_trm y)) A :: Delta) * (fresh_on y Gamma /\ fresh_on y (C :: Delta)))%type)
  | _ => Empty_set
  end.

Definition left_premises (C : frm L) (Gamma : list (frm L)) (Delta : list (frm L)) : Type@{Set_u} :=
  match C with
  | Neg_frm A => lk_tree false Gamma (A :: Delta)
  | Imp_frm A B => (lk_tree false Gamma (A :: Delta) * lk_tree false (B :: Gamma) Delta)%type
  | All_frm x A => sigT (fun t => lk_tree false (subst_frm (one_subst x t) A :: Gamma) Delta)
  | _ => Empty_set
  end.

Definition lower_height (C : frm L) (k : nat) : Type@{Set_u} :=
  forall Gamma : list (frm L), forall Delta : list (frm L), forall n : nat, forall n' : nat, n + n' < k -> lk_proof false n Gamma (C :: Delta) -> lk_proof false n' (C :: Gamma) Delta -> lk_tree false Gamma Delta.

Corollary _push (C : frm L) (Gamma : list (frm L))
  : L.incl Gamma (C :: Gamma).
Proof.
  intros p IN. now right.
Qed.

Corollary _under (A : frm L) (C : frm L) (Gamma : list (frm L))
  : L.incl (C :: Gamma) (C :: A :: Gamma).
Proof.
  intros p [<- | IN]; [now left | ]. right. now right.
Qed.

Corollary _exchange (A : frm L) (C : frm L) (Gamma : list (frm L))
  : L.incl (A :: C :: Gamma) (C :: A :: Gamma).
Proof.
  intros p IN. simpl in *. tauto.
Qed.

Corollary _contract (C : frm L) (Gamma : list (frm L))
  (IN : L.In C Gamma)
  : L.incl (C :: Gamma) Gamma.
Proof.
  intros p [<- | IN']; assumption.
Qed.

Corollary _tail (C : frm L) (A : frm L) (Gamma : list (frm L))
  (IN : L.In A (C :: Gamma))
  (OUT : ~ L.In A Gamma)
  : C = A.
Proof.
  destruct IN; tauto.
Qed.

Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition _drop (C : frm L) (A : frm L) (Gamma : list (frm L)) (IN : L.In A (C :: Gamma))
  : {L.In A Gamma} + {C = A}.
Proof.
  destruct (L.in_dec (frm_eq_dec function_symbols_hasEqDec constant_symbols_hasEqDec relation_symbols_hasEqDec) A Gamma) as [MEM | OUT].
  - now left.
  - right. exact (_tail C A Gamma IN OUT).
Defined.

Definition lk_cut_right (n : nat) (Gamma : list (frm L)) (Delta' : list (frm L)) (LEFT : lk_proof false n Gamma Delta') (C : frm L) (Delta : list (frm L)) (n' : nat) (RIGHT : lk_proof false n' (C :: Gamma) Delta) (k : nat) (REC : lower_height C k) (HEIGHT : n + n' < S k) (EQ : Delta' = C :: Delta)
  : lk_tree false Gamma Delta + right_premises C Gamma Delta.
Proof.
  destruct LEFT as [n Gamma Delta' P ATOM IN_L IN_R | n Gamma Delta' A IN PF | n Gamma Delta' A IN PF | n Gamma Delta' A B IN PF PF' | n Gamma Delta' A B IN PF | n Gamma Delta' x t A IN PF | n Gamma Delta' x y A IN FRESH_L FRESH_R PF | n Gamma Delta' A CUT_OK PF PF']; subst Delta'.
  - left. destruct (_drop C P Delta IN_R) as [MEM | SAME].
    + exists n. exact (LK_AX false n Gamma Delta P ATOM IN_L MEM).
    + assert (MEM : L.In C Gamma) by now rewrite SAME.
      exists n'. exact (lk_weaken false _ _ _ _ _ RIGHT (_contract _ _ MEM) (L.incl_refl _)).
  - left. assert (LT : n + n' < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ PF (L.incl_refl _) (_exchange _ _ _)) as pf.
    pose proof (lk_weaken false _ _ _ _ _ RIGHT (L.incl_refl _) (_push A _)) as pf'.
    destruct (REC _ _ n n' LT pf pf') as (m & child).
    exists (S m). exact (LK_NEG_L false _ _ _ A IN child).
  - assert (LT : n + n' < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ RIGHT (_under A C Gamma) (L.incl_refl _)) as pf'.
    pose proof (REC _ _ n n' LT PF pf') as NODE.
    destruct (_drop C _ Delta IN) as [MEM | SAME].
    + left. destruct NODE as (m & child). exists (S m). exact (LK_NEG_R false _ _ _ A MEM child).
    + right. destruct (B.decide (C = Neg_frm A)) as [-> | NE]; [exact NODE | contradiction].
  - left. assert (LT : n + n' < k) by lia. apply lk_imp_l with (A := A) (B := B); [exact IN | | ].
    + eapply REC with (n := n) (n' := n'); [exact LT | | ].
      * exact (lk_weaken false _ _ _ _ _ PF (L.incl_refl _) (_exchange _ _ _)).
      * exact (lk_weaken false _ _ _ _ _ RIGHT (L.incl_refl _) (_push A _)).
    + exact (REC _ _ n n' LT PF' (lk_weaken false _ _ _ _ _ RIGHT (_under B C Gamma) (L.incl_refl _))).
  - assert (LT : n + n' < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ PF (L.incl_refl _) (_exchange _ _ _)) as pf.
    pose proof (lk_weaken false _ _ _ _ _ RIGHT (_under A C Gamma) (_push B _)) as pf'.
    pose proof (REC _ _ n n' LT pf pf') as NODE.
    destruct (_drop C _ Delta IN) as [MEM | SAME].
    + left. destruct NODE as (m & child). exists (S m). exact (LK_IMP_R false _ _ _ A B MEM child).
    + right. destruct (B.decide (C = Imp_frm A B)) as [-> | NE]; [exact NODE | contradiction].
  - left. assert (LT : n + n' < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ RIGHT (_under (subst_frm (one_subst x t) A) C Gamma) (L.incl_refl _)) as pf'.
    destruct (REC _ _ n n' LT PF pf') as (m & child).
    exists (S m). exact (LK_ALL_L false _ _ _ x t A IN child).
  - assert (LT : n + n' < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ PF (L.incl_refl _) (_exchange _ _ _)) as pf.
    pose proof (lk_weaken false _ _ _ _ _ RIGHT (L.incl_refl _) (_push (subst_frm (one_subst x (Var_trm y)) A) _)) as pf'.
    pose proof (REC _ _ n n' LT pf pf') as NODE.
    destruct (_drop C _ Delta IN) as [MEM | SAME].
    + left. destruct NODE as (m & child). exists (S m). apply LK_ALL_R with (x := x) (y := y) (A := A); [exact MEM | exact FRESH_L | | exact child].
      intros p IN'. apply FRESH_R. now right.
    + right. destruct (B.decide (C = All_frm x A)) as [-> | NE]; [ | contradiction].
      exists y. exact (NODE, conj FRESH_L FRESH_R).
  - discriminate.
Defined.

Definition lk_cut_left (n : nat) (Gamma' : list (frm L)) (Delta : list (frm L)) (RIGHT : lk_proof false n Gamma' Delta) (C : frm L) (Gamma : list (frm L)) (n' : nat) (LEFT : lk_proof false n' Gamma (C :: Delta)) (k : nat) (REC : lower_height C k) (HEIGHT : n' + n < S k) (EQ : Gamma' = C :: Gamma)
  : lk_tree false Gamma Delta + left_premises C Gamma Delta.
Proof.
  destruct RIGHT as [n Gamma' Delta P ATOM IN_L IN_R | n Gamma' Delta A IN PF | n Gamma' Delta A IN PF | n Gamma' Delta A B IN PF PF' | n Gamma' Delta A B IN PF | n Gamma' Delta x t A IN PF | n Gamma' Delta x y A IN FRESH_L FRESH_R PF | n Gamma' Delta A CUT_OK PF PF']; subst Gamma'.
  - left. destruct (_drop C P Gamma IN_L) as [MEM | SAME].
    + exists n. exact (LK_AX false n Gamma Delta P ATOM MEM IN_R).
    + assert (MEM : L.In C Delta) by now rewrite SAME.
      exists n'. exact (lk_weaken false _ _ _ _ _ LEFT (L.incl_refl _) (_contract _ _ MEM)).
  - assert (LT : n' + n < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ LEFT (L.incl_refl _) (_under A C Delta)) as pf'.
    pose proof (REC _ _ n' n LT pf' PF) as NODE.
    destruct (_drop C _ Gamma IN) as [MEM | SAME].
    + left. destruct NODE as (m & child). exists (S m). exact (LK_NEG_L false _ _ _ A MEM child).
    + right. destruct (B.decide (C = Neg_frm A)) as [-> | NE]; [exact NODE | contradiction].
  - left. assert (LT : n' + n < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ PF (_exchange _ _ _) (L.incl_refl _)) as pf.
    pose proof (lk_weaken false _ _ _ _ _ LEFT (_push A _) (L.incl_refl _)) as pf'.
    destruct (REC _ _ n' n LT pf' pf) as (m & child).
    exists (S m). exact (LK_NEG_R false _ _ _ A IN child).
  - assert (LT : n' + n < k) by lia.
    pose proof (REC _ _ n' n LT (lk_weaken false _ _ _ _ _ LEFT (L.incl_refl _) (_under A C Delta)) PF) as NODE.
    pose proof (lk_weaken false _ _ _ _ _ PF' (_exchange _ _ _) (L.incl_refl _)) as pf.
    pose proof (lk_weaken false _ _ _ _ _ LEFT (_push B _) (L.incl_refl _)) as pf'.
    pose proof (REC _ _ n' n LT pf' pf) as NODE'.
    destruct (_drop C _ Gamma IN) as [MEM | SAME].
    + left. exact (lk_imp_l false _ _ A B MEM NODE NODE').
    + right. destruct (B.decide (C = Imp_frm A B)) as [-> | NE]; [exact (NODE, NODE') | contradiction].
  - left. assert (LT : n' + n < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ PF (_exchange _ _ _) (L.incl_refl _)) as pf.
    pose proof (lk_weaken false _ _ _ _ _ LEFT (_push A _) (_under B C Delta)) as pf'.
    destruct (REC _ _ n' n LT pf' pf) as (m & child).
    exists (S m). exact (LK_IMP_R false _ _ _ A B IN child).
  - assert (LT : n' + n < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ PF (_exchange _ _ _) (L.incl_refl _)) as pf.
    pose proof (lk_weaken false _ _ _ _ _ LEFT (_push (subst_frm (one_subst x t) A) _) (L.incl_refl _)) as pf'.
    pose proof (REC _ _ n' n LT pf' pf) as NODE.
    destruct (_drop C _ Gamma IN) as [MEM | SAME].
    + left. destruct NODE as (m & child). exists (S m). exact (LK_ALL_L false _ _ _ x t A MEM child).
    + right. destruct (B.decide (C = All_frm x A)) as [-> | NE]; [ | contradiction]. now exists t.
  - left. assert (LT : n' + n < k) by lia.
    pose proof (lk_weaken false _ _ _ _ _ LEFT (L.incl_refl _) (_under (subst_frm (one_subst x (Var_trm y)) A) C Delta)) as pf'.
    destruct (REC _ _ n' n LT pf' PF) as (m & child).
    exists (S m). apply LK_ALL_R with (x := x) (y := y) (A := A); [exact IN | | exact FRESH_R | exact child].
    intros p IN'. apply FRESH_L. now right.
  - discriminate.
Defined.

Definition lower_rank (r : nat) : Type@{Set_u} :=
  forall C : frm L, frm_depth C < r -> forall Gamma : list (frm L), forall Delta : list (frm L), lk_tree false Gamma (C :: Delta) -> lk_tree false (C :: Gamma) Delta -> lk_tree false Gamma Delta.

Definition _principal (r : nat) (REC : lower_rank r) (C : frm L) (Gamma : list (frm L)) (Delta : list (frm L)) (BOUND : frm_depth C <= r) (LEFT : right_premises C Gamma Delta) (RIGHT : left_premises C Gamma Delta)
  : lk_tree false Gamma Delta.
Proof.
  destruct C as [ | | A | A B | x A]; simpl in LEFT, RIGHT, BOUND.
  - destruct LEFT.
  - destruct LEFT.
  - apply REC with (C := A); [lia | exact RIGHT | exact LEFT].
  - destruct RIGHT as (NODE & NODE'). destruct NODE as (n & pf).
    apply REC with (C := B); [lia | | exact NODE'].
    apply REC with (C := A); [lia | | exact LEFT].
    exists n. exact (lk_weaken false _ _ _ _ _ pf (L.incl_refl _) (_under B A Delta)).
  - destruct LEFT as (y & (n & pf) & FRESH & FRESH').
    destruct RIGHT as (t & NODE).
    assert (LT : frm_depth (subst_frm (one_subst x t) A) < r).
    { eapply Nat.lt_le_trans; [apply instance_rank_lt_All | exact BOUND]. }
    apply REC with (C := subst_frm (one_subst x t) A); [exact LT | | exact NODE].
    exists n. apply lk_eigen_instantiate with (y := y); [exact pf | exact FRESH | | ].
    + intros p IN. apply FRESH'. now right.
    + apply FRESH'. now left.
Defined.

Section HEIGHT.

Context (r : nat) (REC : lower_rank r) (C : frm L) (BOUND : frm_depth C <= r).

Fixpoint lk_cut_height (k : nat) {struct k} : lower_height C k.
Proof.
  intros Gamma Delta n n' HEIGHT LEFT RIGHT.
  destruct k as [ | k]; [now exfalso | ].
  destruct (lk_cut_right n Gamma _ LEFT C Delta n' RIGHT k (lk_cut_height k) HEIGHT eq_refl) as [PF | R]; [exact PF | ].
  destruct (lk_cut_left n' _ Delta RIGHT C Gamma n LEFT k (lk_cut_height k) HEIGHT eq_refl) as [PF | LFT]; [exact PF | ].
  exact (_principal r REC C Gamma Delta BOUND R LFT).
Defined.

End HEIGHT.

Fixpoint lk_cut_rank (r : nat) {struct r} : lower_rank r.
Proof.
  intros C BOUND Gamma Delta LEFT RIGHT. destruct r as [ | r]; [now exfalso | ].
  destruct LEFT as (n & pf). destruct RIGHT as (n' & pf').
  eapply lk_cut_height with (r := r) (C := C) (k := S (n + n')) (n := n) (n' := n'); [exact (lk_cut_rank r) | lia | lia | exact pf | exact pf'].
Defined.

Definition lk_cut_admissible (r : nat) (k : nat) (p : frm L) (Gamma : list (frm L)) (Delta : list (frm L)) (n : nat) (n' : nat) (RANK : frm_depth p <= r) (HEIGHT : n + n' <= k) (LEFT : lk_proof false n Gamma (p :: Delta)) (RIGHT : lk_proof false n' (p :: Gamma) Delta)
  : lk_tree false Gamma Delta.
Proof.
  apply lk_cut_height with (r := r) (C := p) (k := S k) (n := n) (n' := n'); [exact (lk_cut_rank r) | exact RANK | lia | exact LEFT | exact RIGHT].
Defined.

Fixpoint lk_cut_elimination (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof true n Gamma Delta) {struct PF}
  : lk_tree false Gamma Delta.
Proof.
  destruct PF as [n Gamma Delta P ATOM IN_L IN_R | n Gamma Delta A IN PF | n Gamma Delta A IN PF | n Gamma Delta A B IN PF PF' | n Gamma Delta A B IN PF | n Gamma Delta x t A IN PF | n Gamma Delta x y A IN FRESH_L FRESH_R PF | n Gamma Delta A CUT_OK PF PF'].
  - exists n. exact (LK_AX false n Gamma Delta P ATOM IN_L IN_R).
  - destruct (lk_cut_elimination _ _ _ PF) as (m & pf). exists (S m).
    exact (LK_NEG_L false m Gamma Delta A IN pf).
  - destruct (lk_cut_elimination _ _ _ PF) as (m & pf). exists (S m).
    exact (LK_NEG_R false m Gamma Delta A IN pf).
  - exact (lk_imp_l false _ _ A B IN (lk_cut_elimination _ _ _ PF) (lk_cut_elimination _ _ _ PF')).
  - destruct (lk_cut_elimination _ _ _ PF) as (m & pf). exists (S m).
    exact (LK_IMP_R false m Gamma Delta A B IN pf).
  - destruct (lk_cut_elimination _ _ _ PF) as (m & pf). exists (S m).
    exact (LK_ALL_L false m Gamma Delta x t A IN pf).
  - destruct (lk_cut_elimination _ _ _ PF) as (m & pf). exists (S m).
    exact (LK_ALL_R false m Gamma Delta x y A IN FRESH_L FRESH_R pf).
  - destruct (lk_cut_elimination _ _ _ PF) as (m & pf).
    destruct (lk_cut_elimination _ _ _ PF') as (m' & pf').
    exact (lk_cut_admissible (frm_depth A) (m + m') A Gamma Delta m m' (le_n _) (le_n _) pf pf').
Defined.

End REDUCTION.

Section SUBFORMULAE.

Context {L : language}.

Inductive isSubformulaInstance (p : frm L) : frm L -> Prop :=
  | Sub_refl
    : isSubformulaInstance p p
  | Sub_neg (A : frm L)
    (SUB : isSubformulaInstance p A)
    : isSubformulaInstance p (Neg_frm A)
  | Sub_imp_l (A : frm L) (B : frm L)
    (SUB : isSubformulaInstance p A)
    : isSubformulaInstance p (Imp_frm A B)
  | Sub_imp_r (A : frm L) (B : frm L)
    (SUB : isSubformulaInstance p B)
    : isSubformulaInstance p (Imp_frm A B)
  | Sub_all (x : ivar) (t : trm L) (A : frm L)
    (SUB : isSubformulaInstance p (subst_frm (one_subst x t) A))
    : isSubformulaInstance p (All_frm x A).

Corollary subformula_trans (p : frm L) (q : frm L) (r : frm L)
  (SUB : isSubformulaInstance p q)
  (SUB' : isSubformulaInstance q r)
  : isSubformulaInstance p r.
Proof.
  induction SUB'; eauto using isSubformulaInstance.
Qed.

Theorem lk_cutfree_subformula_property (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof false n Gamma Delta) (p : frm L)
  (MEM : L.In p (lk_formulae PF))
  : exists q : frm L, L.In q (Gamma ++ Delta) /\ isSubformulaInstance p q.
Proof.
  induction PF as [n Gamma Delta P ATOM IN_L IN_R | n Gamma Delta A IN PF IH | n Gamma Delta A IN PF IH | n Gamma Delta A B IN PF IH PF' IH' | n Gamma Delta A B IN PF IH | n Gamma Delta x t A IN PF IH | n Gamma Delta x y A IN FRESH_L FRESH_R PF IH | n Gamma Delta A CUT_OK PF IH PF' IH']; try discriminate.
  1: { exists p. split; [exact MEM | econs]. }
  all: simpl in MEM; repeat rewrite L.in_app_iff in MEM.
  all: destruct MEM as [HERE | [HERE | BELOW]]; try solve [exists p; split; [apply L.in_or_app | econs]; auto].
  all: match goal with
       | H : L.In ?z (lk_formulae _) |- _ => idtac
       | H : _ \/ _ |- _ => destruct H as [BELOW' | BELOW']
       end.
  all: match goal with
       | H : L.In ?z (lk_formulae ?pf), IH0 : L.In ?z (lk_formulae ?pf) -> _ |- _ =>
         obtain (q & ORIGIN & SUB) with H by IH0;
         rewrite L.in_app_iff in ORIGIN; simpl in ORIGIN
       end.
  all: repeat match goal with
              | H : _ \/ _ |- _ => destruct H as [H | H]
              end; subst; eauto 9 using isSubformulaInstance, L.in_or_app.
Qed.

(** An atomic head is either a relation symbol or logical equality. Unlike
    function and constant symbols in the arguments, it survives instantiation. *)
Section HEAD.

Context (a : option L.(relation_symbols)).

Fixpoint occurs_atom_head (phi : frm L) : Prop :=
  match phi with
  | Rel_frm R _ => a = Some R
  | Eqn_frm _ _ => a = None
  | Neg_frm psi | All_frm _ psi => occurs_atom_head psi
  | Imp_frm psi psi' => occurs_atom_head psi \/ occurs_atom_head psi'
  end.

Lemma occurs_atom_head_subst (s : subst L) (phi : frm L)
  : occurs_atom_head (subst_frm s phi) <-> occurs_atom_head phi.
Proof.
  revert s. induction phi; intros s; rewrite subst_frm_unfold; simpl; try reflexivity.
  - apply IHphi.
  - now rewrite IHphi1, IHphi2.
  - apply IHphi.
Qed.

Lemma subformula_instance_occurs (phi : frm L) (psi : frm L)
  (SUB : isSubformulaInstance phi psi)
  (OCC : occurs_atom_head phi)
  : occurs_atom_head psi.
Proof.
  induction SUB; simpl; auto.
  now rewrite occurs_atom_head_subst in IHSUB.
Qed.

End HEAD.

Theorem lk_cutfree_occurs (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof false n Gamma Delta) (phi : frm L) (a : option L.(relation_symbols))
  (MEM : L.In phi (lk_formulae PF))
  (OCC : occurs_atom_head a phi)
  : exists psi : frm L, L.In psi (Gamma ++ Delta) /\ occurs_atom_head a psi.
Proof.
  obtain (psi & IN & SUB) with MEM by lk_cutfree_subformula_property.
  exists psi. split; [exact IN | now apply subformula_instance_occurs with (phi := phi)].
Qed.

Corollary lk_cutfree_equality_free (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof false n Gamma Delta)
  (FREE : forall psi, L.In psi (Gamma ++ Delta) -> ~ occurs_atom_head None psi)
  : forall phi, L.In phi (lk_formulae PF) -> ~ occurs_atom_head None phi.
Proof.
  intros phi MEM OCC. obtain (psi & IN & OCC') with MEM OCC by lk_cutfree_occurs.
  exact (FREE psi IN OCC').
Qed.

Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Corollary lk_cut_elimination_occurs (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof true n Gamma Delta) (phi : frm L) (a : option L.(relation_symbols))
  (MEM : L.In phi (lk_formulae (projT2 (lk_cut_elimination n Gamma Delta PF))))
  (OCC : occurs_atom_head a phi)
  : exists psi : frm L, L.In psi (Gamma ++ Delta) /\ occurs_atom_head a psi.
Proof.
  exact (lk_cutfree_occurs _ _ _ _ phi a MEM OCC).
Qed.

End SUBFORMULAE.

Section RAW_SEMANTICS.

Context {L : language}.

(** This induction also works for interpretations in which every equation
    is false. It uses stability, but no laws of equality. *)
Section VALUATION.

Context {X : Type} (sat : X -> frm L -> Prop).
Hypothesis STABLE : forall rho, forall p, ~ ~ sat rho p -> sat rho p.
Hypothesis NEG : forall rho, forall p, sat rho (Neg_frm p) <-> ~ sat rho p.
Hypothesis IMP : forall rho, forall p, forall q, sat rho (Imp_frm p q) <-> (sat rho p -> sat rho q).
Hypothesis INST : forall rho, forall x, forall t, forall p, sat rho (All_frm x p) -> sat rho (subst_frm (one_subst x t) p).
Hypothesis GEN : forall rho, forall x, forall y, forall p, is_free_in_frm y (All_frm x p) = false -> (forall rho', (forall q, is_free_in_frm y q = false -> (sat rho q <-> sat rho' q)) -> sat rho' (subst_frm (one_subst x (Var_trm y)) p)) -> sat rho (All_frm x p).

Theorem lk_no_counterexample (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta)
  : forall rho : X, (forall p, L.In p Gamma -> sat rho p) -> (forall p, L.In p Delta -> ~ sat rho p) -> False.
Proof.
  induction PF as [n Gamma Delta P ATOM IN_L IN_R | n Gamma Delta A IN PF IH | n Gamma Delta A IN PF IH | n Gamma Delta A B IN PF IH PF' IH' | n Gamma Delta A B IN PF IH | n Gamma Delta x t A IN PF IH | n Gamma Delta x y A IN FRESH_L FRESH_R PF IH | n Gamma Delta A CUT_OK PF IH PF' IH']; intros rho TRUE FALSE.
  - exact (FALSE _ IN_R (TRUE _ IN_L)).
  - pose proof (TRUE _ IN) as H. rewrite NEG in H. apply IH with (rho := rho); [exact TRUE | ].
    intros p [<- | MEM]; auto.
  - apply FALSE with (p := Neg_frm A); [exact IN | ]. rewrite NEG. intros H.
    apply IH with (rho := rho); [ | exact FALSE]. intros p [<- | MEM]; auto.
  - pose proof (TRUE _ IN) as STEP. rewrite IMP in STEP.
    assert (ARG : sat rho A).
    { apply STABLE. intros H. apply IH with (rho := rho); [exact TRUE | ].
      intros p [<- | MEM]; auto.
    }
    apply IH' with (rho := rho); [ | exact FALSE]. intros p [<- | MEM]; auto.
  - apply FALSE with (p := Imp_frm A B); [exact IN | ]. rewrite IMP. intros ARG.
    apply STABLE. intros H. apply IH with (rho := rho); intros p [<- | MEM]; auto.
  - apply IH with (rho := rho); [ | exact FALSE]. intros p [<- | MEM]; [ | now apply TRUE].
    now apply INST, TRUE.
  - apply FALSE with (p := All_frm x A); [exact IN | ].
    apply GEN with (y := y); [now apply FRESH_R | ]. intros rho' AGREE.
    apply STABLE. intros H. apply IH with (rho := rho').
    + intros p MEM. rewrite <- AGREE by now apply FRESH_L. now apply TRUE.
    + intros p [<- | MEM]; [exact H | ]. rewrite <- AGREE by now apply FRESH_R. now apply FALSE.
  - assert (CUT_SAT : sat rho A).
    { apply STABLE. intros H. apply IH with (rho := rho); [exact TRUE | ].
      intros p [<- | MEM]; auto.
    }
    apply IH' with (rho := rho); [ | exact FALSE]. intros p [<- | MEM]; auto.
Qed.

End VALUATION.

Fixpoint erase_atoms (p : frm L) {struct p} : bool :=
  match p with
  | Rel_frm _ _ | Eqn_frm _ _ => false
  | Neg_frm A => negb (erase_atoms A)
  | Imp_frm A B => implb (erase_atoms A) (erase_atoms B)
  | All_frm _ A => erase_atoms A
  end.

Corollary erase_atoms_subst (p : frm L) (s : subst L)
  : erase_atoms (subst_frm s p) = erase_atoms p.
Proof.
  revert s. frm_ind p; intros s; simpl; congruence || now rewrite IH1.
Qed.

Lemma erase_atoms_sound (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta)
  (TRUE : forall p, L.In p Gamma -> erase_atoms p = true)
  (FALSE : forall p, L.In p Delta -> erase_atoms p = false)
  : False.
Proof.
  eapply lk_no_counterexample with (sat := fun _ : unit => fun p => erase_atoms p = true) (rho := tt); [ | | | | | exact PF | exact TRUE | ].
  - intros _ p. destruct (erase_atoms p); intuition congruence.
  - intros _ p. simpl. destruct (erase_atoms p); simpl; intuition congruence.
  - intros _ p q. simpl. destruct (erase_atoms p), (erase_atoms q); simpl; intuition congruence.
  - intros _ x t p. now rewrite erase_atoms_subst.
  - intros _ x y p _ ALL. simpl. rewrite <- erase_atoms_subst with (s := one_subst x (Var_trm y)) (p := p). apply ALL with (rho' := tt). intros. reflexivity.
  - intros p IN. rewrite FALSE by exact IN. discriminate.
Qed.

Corollary lk_empty_sequent_underivable (CUT : bool) (n : nat)
  : ~ inhabited (@lk_proof L CUT n [] []).
Proof.
  intros [PF]. eapply erase_atoms_sound; [exact PF | | ]; intros p IN; contradiction.
Qed.

Lemma lk_bot_underivable (CUT : bool) (n : nat)
  : ~ inhabited (@lk_proof L CUT n [Bot_frm] []).
Proof.
  intros [PF]. eapply erase_atoms_sound; [exact PF | | ].
  - intros p [<- | IN]; [reflexivity | contradiction].
  - intros p IN. contradiction.
Qed.

End RAW_SEMANTICS.

Variant eq_axm (L : language) : Type@{Set_u} :=
  | EqnRefl
  | EqnSym
  | EqnTrans
  | EqnFun (f : L.(function_symbols))
  | EqnRel (R : L.(relation_symbols)).

#[global] Arguments EqnRefl {L}.
#[global] Arguments EqnSym {L}.
#[global] Arguments EqnTrans {L}.
#[global] Arguments EqnFun {L} (f).
#[global] Arguments EqnRel {L} (R).

Section AXIOMS.

Context {L : language}.

#[local] Abbreviation varcouples := (varcouples (L := L)).

Definition _eq_axm_open (c : eq_axm L) : frm L :=
  match c with
  | EqnRefl => Eqn_frm (Var_trm 0) (Var_trm 0)
  | EqnSym => Imp_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 1) (Var_trm 0))
  | EqnTrans => Imp_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Imp_frm (Eqn_frm (Var_trm 1) (Var_trm 2)) (Eqn_frm (Var_trm 0) (Var_trm 2)))
  | EqnFun f => Fun_eqAxm f
  | EqnRel R => Rel_eqAxm R
  end.

Definition eq_axm_frm (c : eq_axm L) : frm L :=
  closed_frm (_eq_axm_open c).

Variant isEqAxm (p : frm L) : Prop :=
  | isEqAxm_intro (c : eq_axm L)
    (EQ : eq_axm_frm c = p).

Variant lk_proves (Gamma : ensemble (frm L)) (A : frm L) : Prop :=
  | lk_proves_intro (n : nat) (ps : list (frm L))
    (INCL : forall p, L.In p ps -> p \in Gamma \/ isEqAxm p)
    (PF : lk_proof true n ps [A]).

Variant lk_cutfree_proves (Gamma : ensemble (frm L)) (A : frm L) : Prop :=
  | lk_cutfree_proves_intro (n : nat) (ps : list (frm L))
    (INCL : forall p, L.In p ps -> p \in Gamma \/ isEqAxm p)
    (PF : lk_proof false n ps [A]).

Section CLOSE.

Context (p : frm L) (PF : proof [] p).

Fixpoint _close_proof (xs : list ivar) : proof [] (close_ivars p xs) :=
  match xs with
  | [] => PF
  | x :: xs' => GEN [] _ x (fun _ => False_rect _) (_close_proof xs')
  end.

End CLOSE.

Definition eq_axm_proof (c : eq_axm L)
  : proof [] (eq_axm_frm c).
Proof.
  unfold eq_axm_frm, closed_frm. apply _close_proof. destruct c.
  - apply EQN_REFL.
  - apply EQN_SYM.
  - apply EQN_TRANS.
  - apply EQN_FUN.
  - apply EQN_REL.
Defined.

Lemma proof_nodes_close (A : frm L) (PF : proof [] A) (xs : list ivar)
  : proof_nodes (_close_proof A PF xs) = proof_nodes PF + L.length xs.
Proof.
  induction xs as [ | x xs IH].
  - cbn [_close_proof L.length]. now rewrite Nat.add_0_r.
  - change (S (proof_nodes (_close_proof A PF xs)) = proof_nodes PF + S (L.length xs)).
    rewrite IH. lia.
Qed.

Definition eq_axm_nodes (c : eq_axm L) : nat :=
  S (L.length (L.nodup ivar_hasEqDec (fvs_frm (_eq_axm_open c)))).

Corollary eq_axm_nodes_spec (c : eq_axm L)
  : proof_nodes (eq_axm_proof c) = eq_axm_nodes c.
Proof.
  unfold eq_axm_proof, eq_axm_frm, closed_frm. rewrite proof_nodes_close. destruct c; reflexivity.
Qed.

Corollary eq_axm_nodes_refl
  : eq_axm_nodes (@EqnRefl L) = 2.
Proof.
  reflexivity.
Qed.

Corollary eq_axm_nodes_sym
  : eq_axm_nodes (@EqnSym L) = 3.
Proof.
  reflexivity.
Qed.

Corollary eq_axm_nodes_trans
  : eq_axm_nodes (@EqnTrans L) = 4.
Proof.
  reflexivity.
Qed.

Corollary _lt_next_pair (n : nat) (x : ivar)
  : x < 2 * S n <-> (n + n = x \/ S (n + n) = x \/ x < 2 * n).
Proof.
  lia.
Qed.

Lemma _varcouples_fvs (n : nat) (x : ivar)
  : L.In x (fvs_trms (fst (varcouples n)) ++ fvs_trms (snd (varcouples n))) <-> x < 2 * n.
Proof.
  induction n as [ | n IH].
  - simpl. rewrite fvs_trms_unfold. simpl. lia.
  - rewrite _lt_next_pair. simpl. destruct (varcouples n) as [ts ts'].
    simpl in IH |- *. rewrite fvs_trms_unfold, fvs_trms_unfold with (ts := S_trms _ _ ts').
    rewrite fvs_trm_unfold, fvs_trm_unfold with (t := Var_trm (S (n + n))).
    simpl. rewrite L.in_app_iff in IH |- *. simpl. tauto.
Qed.

Lemma _eqns_imp_fvs (n : nat) (phi : frm L) (x : ivar)
  : L.In x (fvs_frm (eqns_imp phi n)) <-> (x < 2 * n \/ L.In x (fvs_frm phi)).
Proof.
  induction n as [ | n IH].
  - simpl. intuition lia.
  - rewrite _lt_next_pair. simpl. rewrite fvs_trm_unfold, fvs_trm_unfold with (t := Var_trm (S (n + n))).
    simpl in IH |- *. rewrite IH. tauto.
Qed.

Lemma _eqns_imp_count (n : nat) (phi : frm L)
  (BODY : forall x, L.In x (fvs_frm phi) <-> x < 2 * n)
  : L.length (L.nodup ivar_hasEqDec (fvs_frm (eqns_imp phi n))) = 2 * n.
Proof.
  assert (EQ : forall x, L.In x (L.nodup ivar_hasEqDec (fvs_frm (eqns_imp phi n))) <-> L.In x (L.seq 0 (2 * n))).
  { intros x. rewrite L.nodup_In, _eqns_imp_fvs, BODY, L.in_seq. lia. }
  transitivity (L.length (L.seq 0 (2 * n))); [ | apply L.length_seq].
  apply Nat.le_antisymm.
  - apply L.NoDup_incl_length; [apply L.NoDup_nodup | ].
    intros x IN. now rewrite <- EQ.
  - apply L.NoDup_incl_length; [apply L.seq_NoDup | ].
    intros x IN. now rewrite EQ.
Qed.

Corollary eq_axm_nodes_fun (f : L.(function_symbols))
  : eq_axm_nodes (EqnFun f) = S (2 * L.(function_arity_table) f).
Proof.
  unfold eq_axm_nodes. simpl. unfold Fun_eqAxm. f_equal. apply _eqns_imp_count.
  intros x. rewrite <- _varcouples_fvs. now destruct (varcouples (L.(function_arity_table) f)).
Qed.

Corollary eq_axm_nodes_rel (R : L.(relation_symbols))
  : eq_axm_nodes (EqnRel R) = S (2 * L.(relation_arity_table) R).
Proof.
  unfold eq_axm_nodes. simpl. unfold Rel_eqAxm. f_equal. apply _eqns_imp_count.
  intros x. rewrite <- _varcouples_fvs. now destruct (varcouples (L.(relation_arity_table) R)).
Qed.

Definition lk_bot_l (Gamma : list (frm L)) (Delta : list (frm L)) (BOT : L.In Bot_frm Gamma) (REFL : L.In (eq_axm_frm EqnRefl) Gamma)
  : lk_tree false Gamma Delta.
Proof.
  set (A := All_frm 0 (Eqn_frm (@Var_trm L 0) (Var_trm 0))).
  assert (IN : L.In A Gamma) by exact REFL.
  destruct (lk_id false Gamma (A :: Delta) A IN (or_introl eq_refl)) as (n & PF).
  exists (S n). exact (LK_NEG_L false n Gamma Delta A BOT PF).
Defined.

End AXIOMS.

Section LOGICAL_RULES.

Context {L : language}.

Definition _imp_r (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (B : frm L) (IN : L.In (Imp_frm A B) Delta) (PF : lk_tree true (A :: Gamma) (B :: Delta))
  : lk_tree true Gamma Delta.
Proof.
  destruct PF as (n & pf). exists (S n). exact (LK_IMP_R true n _ _ A B IN pf).
Defined.

Definition _neg_l (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (IN : L.In (Neg_frm A) Gamma) (PF : lk_tree true Gamma (A :: Delta))
  : lk_tree true Gamma Delta.
Proof.
  destruct PF as (n & pf). exists (S n). exact (LK_NEG_L true n _ _ A IN pf).
Defined.

Definition _neg_r (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (IN : L.In (Neg_frm A) Delta) (PF : lk_tree true (A :: Gamma) Delta)
  : lk_tree true Gamma Delta.
Proof.
  destruct PF as (n & pf). exists (S n). exact (LK_NEG_R true n _ _ A IN pf).
Defined.

Definition _all_l (Gamma : list (frm L)) (Delta : list (frm L)) (x : ivar) (t : trm L) (A : frm L) (IN : L.In (All_frm x A) Gamma) (PF : lk_tree true (subst_frm (one_subst x t) A :: Gamma) Delta)
  : lk_tree true Gamma Delta.
Proof.
  destruct PF as (n & pf). exists (S n). exact (LK_ALL_L true n _ _ x t A IN pf).
Defined.

Definition _all_r (Gamma : list (frm L)) (Delta : list (frm L)) (x : ivar) (A : frm L) (IN : L.In (All_frm x A) Delta) (FRESH : forall p, L.In p Gamma -> is_free_in_frm x p = false) (FRESH' : forall p, L.In p Delta -> is_free_in_frm x p = false) (PF : lk_tree true Gamma (subst_frm (one_subst x (Var_trm x)) A :: Delta))
  : lk_tree true Gamma Delta.
Proof.
  destruct PF as (n & pf). exists (S n). exact (LK_ALL_R true n _ _ x x A IN FRESH FRESH' pf).
Defined.

Definition _cut (Gamma : list (frm L)) (Delta : list (frm L)) (A : frm L) (LEFT : lk_tree true Gamma (A :: Delta)) (RIGHT : lk_tree true (A :: Gamma) Delta)
  : lk_tree true Gamma Delta.
Proof.
  destruct LEFT as (n & pf), RIGHT as (m & pf').
  exists (S (max n m)). apply LK_CUT with (A := A); [reflexivity | | ].
  - exact (lk_lift true _ _ _ pf _ (Nat.le_max_l n m)).
  - exact (lk_lift true _ _ _ pf' _ (Nat.le_max_r n m)).
Defined.

End LOGICAL_RULES.

#[local]
Tactic Notation "lk_member" :=
  simpl; tauto.

#[local]
Tactic Notation "lk_assumption" constr(p) :=
  apply lk_id with (A := p); simpl; tauto.

#[local]
Tactic Notation "lk_intro" :=
  eapply _imp_r; [now left | ].

#[local]
Tactic Notation "lk_closed_at" :=
  intros z IN; simpl in IN; repeat destruct IN as [<- | IN]; try contradiction; simpl; rewrite ?Nat.eqb_refl, ?andb_false_r; reflexivity.

Section FORWARD.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition _tree_weaken (Gamma : list (frm L)) (Delta : list (frm L)) (Gamma' : list (frm L)) (Delta' : list (frm L)) (PF : lk_tree true Gamma Delta) (SUB : L.incl Gamma Gamma') (SUB' : L.incl Delta Delta')
  : lk_tree true Gamma' Delta'.
Proof.
  destruct PF as (n & pf). exists n. exact (lk_weaken true n _ _ _ _ pf SUB SUB').
Defined.

Section OPEN.

Context (p : frm L).

Fixpoint _open (xs : list ivar) {struct xs}
  : lk_tree true [close_ivars p xs] [p].
Proof.
  destruct xs as [ | x xs].
  - apply lk_id with (A := p); now left.
  - apply _all_l with (x := x) (t := Var_trm x) (A := close_ivars p xs); [now left | ].
    destruct (_open xs) as (n & pf). exists n.
    eapply lk_transport with (s := nil_subst); [exact pf | | ].
    + apply subst_incl_alpha'. intros q [<- | IN]; [ | contradiction].
      exists (subst_frm (one_subst x (Var_trm x)) (close_ivars p xs)).
      split; [now left | ]. rewrite trivial_subst. symmetry. apply subst_nil_frm. reflexivity.
    + apply subst_incl_nil'. apply L.incl_refl.
Defined.

End OPEN.

Definition _open_axm (c : eq_axm L) : lk_tree true [eq_axm_frm c] [_eq_axm_open c] :=
  _open (_eq_axm_open c) (L.nodup ivar_hasEqDec (fvs_frm (_eq_axm_open c))).

Definition lk_proof_tree (ps : list (frm L)) (p : frm L) : Type@{Set_u} :=
  sigT (fun cs : list (eq_axm L) => lk_tree true (ps ++ L.map eq_axm_frm cs) [p]).

Corollary _support_left (ps : list (frm L)) (ps' : list (frm L)) (cs : list (eq_axm L)) (cs' : list (eq_axm L))
  : L.incl (ps ++ L.map eq_axm_frm cs) ((ps ++ ps') ++ L.map eq_axm_frm (cs ++ cs')).
Proof.
  intros p IN. rewrite L.map_app. rewrite !L.in_app_iff in *. tauto.
Qed.

Corollary _support_right (ps : list (frm L)) (ps' : list (frm L)) (cs : list (eq_axm L)) (cs' : list (eq_axm L))
  : L.incl (ps' ++ L.map eq_axm_frm cs') ((ps ++ ps') ++ L.map eq_axm_frm (cs ++ cs')).
Proof.
  intros p IN. rewrite L.map_app. rewrite !L.in_app_iff in *. tauto.
Qed.

Lemma _support_fresh (ps : list (frm L)) (cs : list (eq_axm L)) (x : ivar)
  (FRESH : forall p, L.In p ps -> is_not_free_in_frm x p)
  : forall p, L.In p (ps ++ L.map eq_axm_frm cs) -> is_free_in_frm x p = false.
Proof.
  intros p IN. rewrite L.in_app_iff, L.in_map_iff in IN. destruct IN as [IN | (c & <- & IN)].
  - now apply FRESH.
  - rewrite <- not_true_iff_false. intros FREE. exact (closed_frm_closed (_eq_axm_open c) x FREE).
Qed.

Fixpoint hilbert_to_lk (ps : list (frm L)) (A : frm L) (PF : proof ps A) {struct PF}
  : lk_proof_tree ps A.
Proof.
  destruct PF.
  - exists []. lk_assumption p.
  - destruct (hilbert_to_lk _ _ PF1) as (cs & LEFT), (hilbert_to_lk _ _ PF2) as (cs' & RIGHT).
    exists (cs ++ cs'). apply _cut with (A := Imp_frm p q).
    + eapply _tree_weaken; [exact LEFT | apply _support_left | ].
      intros r [<- | IN]; [now left | contradiction].
    + apply lk_imp_l with (A := p) (B := q); [now left | | ].
      * eapply _tree_weaken; [exact RIGHT | | ].
        { apply L.incl_tl. apply _support_right. }
        { intros r [<- | IN]; [now left | contradiction]. }
      * lk_assumption q.
  - destruct (hilbert_to_lk _ _ PF) as (cs & n & pf).
    exists cs. apply _all_r with (x := x) (A := q); [now left | now apply _support_fresh | lk_closed_at | ].
    exists n. eapply lk_transport with (s := nil_subst); [exact pf | | ].
    + apply subst_incl_nil'. apply L.incl_refl.
    + apply subst_incl_alpha'. intros p [<- | IN]; [ | contradiction].
      exists (subst_frm (one_subst x (Var_trm x)) q).
      split; [now left | ]. rewrite trivial_subst. symmetry. apply subst_nil_frm. reflexivity.
  - exists []. lk_intro. lk_intro. lk_assumption p.
  - exists []. lk_intro. lk_intro. lk_intro.
    apply lk_imp_l with (A := p) (B := Imp_frm q r); [lk_member | lk_assumption p | ].
    apply lk_imp_l with (A := q) (B := r); [now left | | lk_assumption r].
    apply lk_imp_l with (A := p) (B := q); [lk_member | lk_assumption p | lk_assumption q].
  - exists []. lk_intro. lk_intro.
    apply lk_imp_l with (A := Neg_frm q) (B := Neg_frm p).
    + right. now left.
    + apply _neg_r with (A := q); [now left | lk_assumption q].
    + apply _neg_l with (A := p); [now left | lk_assumption p].
  - exists []. lk_intro.
    apply _all_l with (x := x) (t := t) (A := p); [now left | ].
    lk_assumption (subst_frm (one_subst x t) p).
  - exists []. lk_intro.
    apply _all_r with (x := x) (A := p); [now left | | | ].
    + intros q [<- | IN]; [exact NOT_FREE | contradiction].
    + unfold is_not_free_in_frm in NOT_FREE. intros q [<- | [<- | IN]]; [ | | contradiction]; simpl; rewrite ?NOT_FREE, Nat.eqb_refl, andb_false_r; reflexivity.
    + apply lk_id_alpha with (A := p) (B := subst_frm (one_subst x (Var_trm x)) p); [assumption | assumption | assumption | now left | now left | ].
      rewrite trivial_subst. symmetry. apply subst_nil_frm. reflexivity.
  - exists []. lk_intro. lk_intro.
    apply _all_r with (x := x) (A := q); [now left | lk_closed_at | lk_closed_at | ].
    apply _all_l with (x := x) (t := Var_trm x) (A := Imp_frm p q); [lk_member | ].
    apply _all_l with (x := x) (t := Var_trm x) (A := p); [lk_member | ].
    apply lk_imp_l with (A := subst_frm (one_subst x (Var_trm x)) p) (B := subst_frm (one_subst x (Var_trm x)) q).
    + right. now left.
    + lk_assumption (subst_frm (one_subst x (Var_trm x)) p).
    + lk_assumption (subst_frm (one_subst x (Var_trm x)) q).
  - exists [EqnRefl]. exact (_open_axm EqnRefl).
  - exists [EqnSym]. exact (_open_axm EqnSym).
  - exists [EqnTrans]. exact (_open_axm EqnTrans).
  - exists [EqnFun f]. exact (_open_axm (EqnFun f)).
  - exists [EqnRel R]. exact (_open_axm (EqnRel R)).
Defined.

End FORWARD.

#[local]
Tactic Notation "lk_left_hyp" hyp(CTX) :=
  apply ND_HYP; apply CTX; rewrite L.in_app_iff; now left.

#[local]
Tactic Notation "lk_right_hyp" hyp(CTX) :=
  apply ND_HYP; apply CTX; rewrite L.in_app_iff; right; now apply L.in_map.

#[local]
Tactic Notation "lk_rec" hyp(CTX) hyp(rec) constr(pf) :=
  eapply rec; [exact pf | ]; intros p; simpl; rewrite CTX; rewrite !L.in_app_iff; simpl; tauto.

Section BACKWARD.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Definition _nd_not_bot (Gamma : list (frm L))
  : nd_proof Gamma (Neg_frm Bot_frm).
Proof.
  apply ND_NEG_I with (B := All_frm 0 (Eqn_frm (Var_trm 0) (Var_trm 0))).
  - set (y := fresh_ivar (@Bot_frm L :: Gamma)).
    apply ND_ALL_I with (y := y).
    + apply fresh_ivar_not_free.
    + exact (fresh_ivar_not_free (Bot_frm :: Gamma) Bot_frm (or_introl eq_refl)).
    + apply ND_EQN_I.
  - apply ND_HYP. now left.
Defined.

Definition _nd_of_right (ps : list (frm L)) (A : frm L) (PF : nd_proof (Neg_frm A :: ps) Bot_frm) : nd_proof ps A :=
  ND_RAA ps A Bot_frm PF (_nd_not_bot _).

Lemma _fresh_negative (Gamma : list (frm L)) (Delta : list (frm L)) (y : ivar)
  (FRESH : forall p, L.In p Gamma -> is_free_in_frm y p = false)
  (FRESH' : forall p, L.In p Delta -> is_free_in_frm y p = false)
  : forall p, L.In p (Gamma ++ L.map Neg_frm Delta) -> is_free_in_frm y p = false.
Proof.
  intros p IN. rewrite L.in_app_iff, L.in_map_iff in IN.
  destruct IN as [IN | (q & <- & IN)]; [now apply FRESH | exact (FRESH' q IN)].
Qed.

Section NEGATIVE.

Context (CUT : bool).

Fixpoint _lk_to_nd (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta) (ps : list (frm L)) (CTX : forall p, L.In p ps <-> L.In p (Gamma ++ L.map Neg_frm Delta)) {struct PF}
  : nd_proof ps Bot_frm.
Proof.
  destruct PF.
  - apply ND_NEG_E with (A := P); [lk_left_hyp CTX | lk_right_hyp CTX].
  - apply ND_NEG_E with (A := A); [ | lk_left_hyp CTX].
    apply _nd_of_right. lk_rec CTX _lk_to_nd PF.
  - apply ND_NEG_E with (A := Neg_frm A); [ | lk_right_hyp CTX].
    apply ND_NEG_I with (B := Bot_frm); [lk_rec CTX _lk_to_nd PF | apply _nd_not_bot].
  - apply nd_cut with (B := B); [lk_rec CTX _lk_to_nd PF2 | ].
    apply ND_IMP_E with (A := A); [lk_left_hyp CTX | ].
    apply _nd_of_right. lk_rec CTX _lk_to_nd PF1.
  - apply ND_NEG_E with (A := Imp_frm A B); [ | lk_right_hyp CTX].
    apply ND_IMP_I. apply _nd_of_right. lk_rec CTX _lk_to_nd PF.
  - apply nd_cut with (B := subst_frm (one_subst x t) A); [lk_rec CTX _lk_to_nd PF | ].
    apply ND_ALL_E. lk_left_hyp CTX.
  - apply ND_NEG_E with (A := All_frm x A); [ | lk_right_hyp CTX].
    apply ND_ALL_I with (y := y).
    + intros p IN'. apply _fresh_negative with (Gamma := Gamma) (Delta := Delta); [exact FRESH_L | exact FRESH_R | now apply CTX].
    + now apply FRESH_R.
    + apply _nd_of_right. lk_rec CTX _lk_to_nd PF.
  - apply nd_cut with (B := A); [lk_rec CTX _lk_to_nd PF2 | ].
    apply _nd_of_right. lk_rec CTX _lk_to_nd PF1.
Defined.

Definition lk_to_nd (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta) : nd_proof (Gamma ++ L.map Neg_frm Delta) Bot_frm :=
  _lk_to_nd n Gamma Delta PF _ (fun p => iff_refl _).

Definition lk_single_to_nd (n : nat) (ps : list (frm L)) (A : frm L) (PF : lk_proof CUT n ps [A])
  : nd_proof ps A.
Proof.
  apply _nd_of_right. eapply _lk_to_nd; [exact PF | ].
  intros p. rewrite L.in_app_iff. simpl. tauto.
Defined.

End NEGATIVE.

Section REMOVE_AXIOMS.

Context (ps : list (frm L)) (A : frm L).

Fixpoint discharge (cs : list (eq_axm L)) (PF : hproof (ps ++ L.map eq_axm_frm cs) A) {struct cs}
  : hproof ps A.
Proof.
  destruct cs as [ | c cs].
  - eapply hproof_weaken; [ | exact PF]. simpl. rewrite L.app_nil_r. apply L.incl_refl.
  - apply discharge with (cs := cs). apply hproof_cut with (A := eq_axm_frm c).
    + eapply hproof_weaken; [ | exact PF].
      intros p IN. simpl in IN |- *. rewrite L.in_app_iff in IN |- *. simpl in IN. tauto.
    + apply hproof_axiom. apply eq_axm_proof.
Defined.

End REMOVE_AXIOMS.

Definition lk_to_hilbert (CUT : bool) (n : nat) (ps : list (frm L)) (cs : list (eq_axm L)) (A : frm L) (PF : lk_proof CUT n (ps ++ L.map eq_axm_frm cs) [A]) : hproof ps A :=
  discharge ps A cs (nd_to_hilbert _ _ (lk_single_to_nd CUT n _ _ PF)).

Theorem lk_proves_iff_proves' (Gamma : ensemble (frm L)) (A : frm L)
  : lk_proves Gamma A <-> Gamma ⊢ A.
Proof.
  split.
  - intros [n ps INCL PF]. eapply proves_cut_all with (Gamma := E.fromList ps).
    + intros p IN. rewrite E.in_fromList_iff in IN. obtain [HYP | AX] with IN by INCL.
      * now apply ByAssumption.
      * destruct AX as [c <-]. exists []. split; [easy | ]. econs. apply eq_axm_proof.
    + apply nd_proof_implies_proves. exact (lk_single_to_nd true n _ _ PF).
  - intros (ps & INCL & [PF]). destruct (hilbert_to_lk ps A PF) as (cs & n & pf).
    eapply lk_proves_intro; [ | exact pf].
    intros p IN. rewrite L.in_app_iff, L.in_map_iff in IN.
    destruct IN as [IN | (c & <- & IN)].
    + left. now apply INCL.
    + right. now apply isEqAxm_intro with (c := c).
Qed.

Corollary hproof_nodes_discharge_nil (ps : list (frm L)) (A : frm L) (PF : hproof (ps ++ L.map eq_axm_frm []) A)
  : hproof_nodes (discharge ps A [] PF) = hproof_nodes PF.
Proof.
  cbn [discharge]. apply hproof_nodes_weaken.
Qed.

Corollary lk_to_hilbert_nil_nodes (CUT : bool) (n : nat) (ps : list (frm L)) (A : frm L) (PF : lk_proof CUT n (ps ++ L.map eq_axm_frm []) [A])
  : hproof_nodes (lk_to_hilbert CUT n ps [] A PF) = hproof_nodes (nd_to_hilbert _ _ (lk_single_to_nd CUT n _ _ PF)).
Proof.
  apply hproof_nodes_discharge_nil.
Qed.

Lemma lk_package_nil_nodes (CUT : bool) (ps : list (frm L)) (A : frm L) (PKG : sigT (fun cs : list (eq_axm L) => lk_tree CUT (ps ++ L.map eq_axm_frm cs) [A]))
  (NIL : projT1 PKG = [])
  : hproof_nodes (let '(@existT _ _ cs (@existT _ _ n pf)) := PKG in lk_to_hilbert CUT n ps cs A pf) = (let '(@existT _ _ cs (@existT _ _ n pf)) := PKG in hproof_nodes (nd_to_hilbert _ _ (lk_single_to_nd CUT n _ _ pf))).
Proof.
  destruct PKG as (cs & n & pf). change (cs = []) in NIL. subst cs.
  apply lk_to_hilbert_nil_nodes.
Qed.

Corollary hproof_nodes_discharge_singleton (ps : list (frm L)) (B : frm L) (c : eq_axm L) (PF : hproof (ps ++ L.map eq_axm_frm [c]) B)
  : hproof_nodes (discharge ps B [c] PF) = hproof_deduction_nodes (eq_axm_frm c) (ps ++ L.map eq_axm_frm [c]) B PF + eq_axm_nodes c + 1.
Proof.
  cbn [discharge]. rewrite hproof_nodes_weaken, hproof_nodes_cut, hproof_deduction_nodes_weaken, hproof_nodes_axiom, eq_axm_nodes_spec. reflexivity.
Qed.

Theorem hproof_nodes_discharge_lower (ps : list (frm L)) (B : frm L) (cs : list (eq_axm L)) (PF : hproof (ps ++ L.map eq_axm_frm cs) B)
  : hproof_nodes PF + L.fold_right (fun c => Nat.add (eq_axm_nodes c + 3)) 0 cs <= hproof_nodes (discharge ps B cs PF).
Proof.
  induction cs as [ | c cs IH].
  - rewrite hproof_nodes_discharge_nil. simpl. lia.
  - cbn [discharge L.fold_right]. eapply Nat.le_trans; [ | apply IH].
    rewrite hproof_nodes_cut, hproof_deduction_nodes_weaken, hproof_nodes_axiom, eq_axm_nodes_spec.
    unfold hproof_deduction_nodes, hproof_nodes.
    pose proof (deduction_nodes_lower (eq_axm_frm c) _ _ (fst (projT2 PF))) as LOWER. lia.
Qed.

Corollary hproof_nodes_discharge_singleton_lower (ps : list (frm L)) (B : frm L) (c : eq_axm L) (PF : hproof (ps ++ L.map eq_axm_frm [c]) B)
  : hproof_nodes PF + eq_axm_nodes c + 3 <= hproof_nodes (discharge ps B [c] PF).
Proof.
  pose proof (hproof_nodes_discharge_lower ps B [c] PF) as LOWER. cbn [L.fold_right] in LOWER. lia.
Qed.

Lemma hproof_nodes_discharge_singleton_upper (ps : list (frm L)) (B : frm L) (c : eq_axm L) (PF : hproof (ps ++ L.map eq_axm_frm [c]) B)
  : hproof_nodes (discharge ps B [c] PF) + 7 <= 13 * hproof_nodes PF + eq_axm_nodes c.
Proof.
  rewrite hproof_nodes_discharge_singleton.
  destruct PF as (qs & pf & INCL).
  pose proof (deduction_nodes_upper (eq_axm_frm c) qs B pf) as UPPER.
  unfold hproof_nodes, hproof_deduction_nodes. simpl. lia.
Qed.

Lemma hproof_nodes_discharge_unused (ps : list (frm L)) (B : frm L) (c : eq_axm L) (PF : hproof (ps ++ L.map eq_axm_frm [c]) B)
  (NOT_IN : ~ L.In (eq_axm_frm c) (projT1 PF))
  : hproof_nodes (discharge ps B [c] PF) = hproof_nodes PF + eq_axm_nodes c + 3.
Proof.
  rewrite hproof_nodes_discharge_singleton. unfold hproof_deduction_nodes.
  rewrite deduction_nodes_unused by exact NOT_IN. unfold hproof_nodes. lia.
Qed.

Lemma lk_package_singleton_nodes (CUT : bool) (ps : list (frm L)) (A : frm L) (c : eq_axm L) (PKG : sigT (fun cs : list (eq_axm L) => lk_tree CUT (ps ++ L.map eq_axm_frm cs) [A]))
  (SINGLETON : projT1 PKG = [c])
  : hproof_nodes (let '(@existT _ _ cs (@existT _ _ n pf)) := PKG in lk_to_hilbert CUT n ps cs A pf) = (let '(@existT _ _ cs (@existT _ _ n pf)) := PKG in hproof_deduction_nodes (eq_axm_frm c) (ps ++ L.map eq_axm_frm cs) A (nd_to_hilbert _ _ (lk_single_to_nd CUT n _ _ pf))) + eq_axm_nodes c + 1.
Proof.
  destruct PKG as (cs & n & pf). change (cs = [c]) in SINGLETON. subst cs.
  apply hproof_nodes_discharge_singleton.
Qed.

End BACKWARD.

Section CUT_FREE.

Context {L : language}.
Context {function_symbols_hasEqDec : hasEqDec L.(function_symbols)}.
Context {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)}.
Context {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

Theorem proves_iff_lk_cutfree_proves' (Gamma : ensemble (frm L)) (A : frm L)
  : Gamma ⊢ A <-> lk_cutfree_proves Gamma A.
Proof.
  rewrite <- lk_proves_iff_proves'. split.
  - intros [n ps INCL PF]. destruct (lk_cut_elimination n ps [A] PF) as (m & pf).
    exact (lk_cutfree_proves_intro Gamma A m ps INCL pf).
  - intros [n ps INCL PF]. exact (lk_proves_intro Gamma A n ps INCL (lk_allow_cut _ _ _ PF)).
Qed.

End CUT_FREE.

End FolSequent.
