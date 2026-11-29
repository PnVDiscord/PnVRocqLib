Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.System.P.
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
Require Import PnV.Godel.Godel1.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.Godel2.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith2.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoSyntaxChecking.
Require Import PnV.Godel.PeanoNumeralProofs.
Require Import PnV.Godel.PeanoProofRules.
Require Import PnV.Godel.PeanoQuotedFormulae.

Import FolNotations.
Import FolHilbert.
Import ListNotations.

#[local] Infix "\in" := E.In.

(** ** Bounded truth *)

Lemma Q_bounded_All_predecessor (x : ivar) (t : trm L_arith) (p : frm L_arith)
  : FolTheory.ofTheory Q ⊢ Imp_frm (All_frm x (Imp_frm (Lt (Var_trm x) (Succ t)) p)) (All_frm x (Imp_frm (Lt (Var_trm x) t) p)).
Proof.
  eapply ImplicationI. eapply for_All_I.
  - intros p' [EQ | IN].
    + subst p'. simpl. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
    + eapply ofTheory_closed. exact IN.
  - eapply ImplicationI. eapply ImplicationE with (A := Lt (Var_trm x) (Succ t)).
    + eapply proves_alpha_proves with (p := subst_frm (one_subst x (Var_trm x)) (Imp_frm (Lt (Var_trm x) (Succ t)) p)).
      * eapply UniversalE. eapply proves_insert. eapply proves_insert_hyp.
      * rewrite trivial_subst. eapply subst_nil_frm. intros x' FREE. reflexivity.
    + eapply Lt_Succ_of_Lt.
      * intros p' IN. right. right. exact IN.
      * eapply proves_insert_hyp.
Qed.

Lemma Q_bounded_All_last (x : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH : is_free_in_trm x t = false)
  : FolTheory.ofTheory Q ⊢ Imp_frm (All_frm x (Imp_frm (Lt (Var_trm x) (Succ t)) p)) (subst_frm (one_subst x t) p).
Proof.
  assert (TERM : subst_trm (one_subst x t) t = t).
  { eapply subst_nil_trm. intros x' FREE. unfold one_subst.
    rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst x'. rewrite FRESH in FREE. discriminate FREE.
  }
  eapply ImplicationI. eapply ImplicationE with (A := Lt t (Succ t)).
  - assert (INSTANCE : E.insert (All_frm x (Imp_frm (Lt (Var_trm x) (Succ t)) p)) (FolTheory.ofTheory Q) ⊢ subst_frm (one_subst x t) (Imp_frm (Lt (Var_trm x) (Succ t)) p)).
    { eapply UniversalE. eapply proves_insert_hyp. }
    rewrite subst_frm_Imp, subst_frm_Lt, subst_trm_Var', one_subst_same, subst_trm_Succ, TERM in INSTANCE. exact INSTANCE.
  - eapply Lt_Succ_of_Eqn.
    + intros p' IN. right. exact IN.
    + eapply EquationI.
Qed.

Lemma Q_bounded_All_congruence (x : ivar) (x' : ivar) (t : trm L_arith) (p : frm L_arith)
  (NE : x <> x')
  (FRESH : is_free_in_trm x t = false)
  (FRESH' : is_free_in_frm x' p = false)
  : FolTheory.ofTheory Q ⊢ Imp_frm (Eqn_frm t (Var_trm x')) (Imp_frm (All_frm x (Imp_frm (Lt (Var_trm x) (Var_trm x')) p)) (All_frm x (Imp_frm (Lt (Var_trm x) t) p))).
Proof.
  do 2 eapply ImplicationI.
  eapply proves_alpha_proves with (p := subst_frm (one_subst x' t) (All_frm x (Imp_frm (Lt (Var_trm x) (Var_trm x')) p))).
  - eapply EquationE with (t1 := Var_trm x').
    + eapply proves_symmetry. eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_alpha_proves with (p := All_frm x (Imp_frm (Lt (Var_trm x) (Var_trm x')) p)); [eapply proves_insert_hyp | ].
      rewrite trivial_subst. symmetry. eapply subst_nil_frm. intros z FREE. reflexivity.
  - eapply PeanoArith2._bounded_All_subst_parameter; [congruence | exact FRESH | exact FRESH'].
Qed.

(** ** Formula completeness *)

Definition quotation_complete (neg : bool) (p : frm L_arith) : Prop :=
  forall n : nat, forall env : Vector.t nat n -> ivar -> nat, forall PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x), forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall s : subst L_arith, forall c : trm L_arith, length ins = n -> (forall x : ivar, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins (s x)) -> PA_context ps ⊢ subst_frm s (formula_polarity neg p) -> PA_context ps ⊢ program_at (quoted_formula_program n env (formula_polarity neg p) PR) ins c -> PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.

Lemma PA_quotation_complete_atom (eq : bool) (t : trm L_arith) (t' : trm L_arith) (neg : bool)
  : quotation_complete neg (binary_atom eq t t').
Proof.
  intros n env PR ps ins s c LEN VALUES TRUE QUOTE.
  eapply PA_atomic_quotation; [exact LEN | exact VALUES | exact TRUE | exact QUOTE].
Qed.

Lemma PA_quotation_complete_neg (p : frm L_arith)
  (COMPLETE : forall neg : bool, quotation_complete neg p)
  : forall neg : bool, quotation_complete neg (Neg_frm p).
Proof.
  unfold quotation_complete in COMPLETE |- *. intros neg n env PR ps ins s c LEN VALUES TRUE QUOTE.
  destruct neg; simpl formula_polarity in TRUE, QUOTE |- *.
  - assert (TRUE' : PA_context ps ⊢ subst_frm s p).
    { eapply NegationE. eapply ContradictionI with (A := Neg_frm (subst_frm s p)); [eapply proves_insert_hyp | ]. eapply proves_insert. exact TRUE. }
    eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_quoted_propositional_apply with (pf := proof_dni p) (c := c'); [reflexivity | exact LEN | eapply proves_insert_hyp | | ].
    + eapply proves_insert. exact QUOTE.
    + eapply COMPLETE with (neg := false) (s := s); [exact LEN | | | eapply proves_insert_hyp].
      * intros x. eapply proves_insert. exact (VALUES x).
      * eapply proves_insert. exact TRUE'.
  - eapply COMPLETE with (neg := true) (s := s); [exact LEN | exact VALUES | exact TRUE | exact QUOTE].
Qed.

Lemma PA_quotation_complete_imp (p : frm L_arith) (p' : frm L_arith)
  (COMPLETE : forall neg : bool, quotation_complete neg p)
  (COMPLETE' : forall neg : bool, quotation_complete neg p')
  : forall neg : bool, quotation_complete neg (Imp_frm p p').
Proof.
  unfold quotation_complete in COMPLETE, COMPLETE' |- *. intros neg n env PR ps ins s c LEN VALUES TRUE QUOTE.
  destruct neg; simpl formula_polarity in TRUE, QUOTE |- *.
  - assert (TRUE' : PA_context ps ⊢ subst_frm s p).
    { eapply NegationE. eapply ContradictionI with (A := Imp_frm (subst_frm s p) (subst_frm s p')).
      - eapply ImplicationI. eapply ContradictionE. eapply ContradictionI with (A := subst_frm s p); [eapply proves_insert_hyp | ]. eapply proves_insert. eapply proves_insert_hyp.
      - eapply proves_insert. exact TRUE.
    }
    assert (FALSE' : PA_context ps ⊢ Neg_frm (subst_frm s p')).
    { eapply NegationI. eapply ContradictionI with (A := Imp_frm (subst_frm s p) (subst_frm s p')).
      - eapply ImplicationI. eapply proves_insert. eapply proves_insert_hyp.
      - eapply proves_insert. exact TRUE.
    }
    eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := Neg_frm p') (ins := ins); [exact LEN | ]. intros c''.
    eapply PA_quoted_propositional_apply2 with (pf := proof_not_imp p p') (c := c') (c' := c''); [reflexivity | exact LEN | | eapply proves_insert_hyp | | | ].
    + eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact QUOTE.
    + eapply COMPLETE with (neg := false) (s := s); [exact LEN | | | ].
      * intros x. do 2 eapply proves_insert. exact (VALUES x).
      * do 2 eapply proves_insert. exact TRUE'.
      * eapply proves_insert. eapply proves_insert_hyp.
    + eapply COMPLETE' with (neg := true) (s := s); [exact LEN | | | eapply proves_insert_hyp].
      * intros x. do 2 eapply proves_insert. exact (VALUES x).
      * do 2 eapply proves_insert. exact FALSE'.
  - eapply DisjunctionE with (A := subst_frm s p) (B := Neg_frm (subst_frm s p)).
    + eapply extend_proves; [ | eapply Law_of_Excluded_Middle]. intros p'' IN. contradiction IN.
    + eapply PA_quoted_formula_case with (ps := subst_frm s p :: ps) (n := n) (env := env) (PR := PR) (p := p') (ins := ins); [exact LEN | ]. intros c'.
      eapply PA_quoted_propositional_apply with (pf := IMP1 p' p) (c := c'); [reflexivity | exact LEN | eapply proves_insert_hyp | | ].
      * do 2 eapply proves_insert. exact QUOTE.
      * eapply COMPLETE' with (neg := false) (s := s); [exact LEN | | | eapply proves_insert_hyp].
        { intros x. do 2 eapply proves_insert. exact (VALUES x). }
        { eapply ImplicationE with (A := subst_frm s p).
          - do 2 eapply proves_insert. exact TRUE.
          - eapply proves_insert. eapply proves_insert_hyp.
        }
    + eapply PA_quoted_formula_case with (ps := Neg_frm (subst_frm s p) :: ps) (n := n) (env := env) (PR := PR) (p := Neg_frm p) (ins := ins); [exact LEN | ]. intros c'.
      eapply PA_quoted_propositional_apply with (pf := proof_ex_falso p p') (c := c'); [reflexivity | exact LEN | eapply proves_insert_hyp | | ].
      * do 2 eapply proves_insert. exact QUOTE.
      * eapply COMPLETE with (neg := true) (s := s); [exact LEN | | | eapply proves_insert_hyp].
        { intros x. do 2 eapply proves_insert. exact (VALUES x). }
        { eapply proves_insert. eapply proves_insert_hyp. }
Qed.

Lemma PA_quotation_complete_con (p : frm L_arith) (p' : frm L_arith)
  (COMPLETE : quotation_complete false p)
  (COMPLETE' : quotation_complete false p')
  : quotation_complete false (Con_frm p p').
Proof.
  unfold quotation_complete in COMPLETE, COMPLETE' |- *. intros n env PR ps ins s c LEN VALUES TRUE QUOTE.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c'.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p') (ins := ins); [exact LEN | ]. intros c''.
  eapply PA_quoted_propositional_apply2 with (pf := proof_con_intro p p') (c := c') (c' := c''); [reflexivity | exact LEN | | eapply proves_insert_hyp | | | ].
  - eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. exact QUOTE.
  - eapply COMPLETE with (s := s); [exact LEN | | | ].
    + intros x. do 2 eapply proves_insert. exact (VALUES x).
    + do 2 eapply proves_insert. eapply ConjunctionE1. exact TRUE.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply COMPLETE' with (s := s); [exact LEN | | | eapply proves_insert_hyp].
    + intros x. do 2 eapply proves_insert. exact (VALUES x).
    + do 2 eapply proves_insert. eapply ConjunctionE2. exact TRUE.
Qed.

Lemma PA_quotation_complete_dis (p : frm L_arith) (p' : frm L_arith)
  (COMPLETE : quotation_complete false p)
  (COMPLETE' : quotation_complete false p')
  : quotation_complete false (Dis_frm p p').
Proof.
  unfold quotation_complete in COMPLETE, COMPLETE' |- *. intros n env PR ps ins s c LEN VALUES TRUE QUOTE.
  eapply DisjunctionE with (A := subst_frm s p) (B := subst_frm s p'); [exact TRUE | | ].
  - eapply PA_quoted_formula_case with (ps := subst_frm s p :: ps) (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_quoted_propositional_apply with (pf := proof_dis_intro1 p p') (c := c'); [reflexivity | exact LEN | eapply proves_insert_hyp | | ].
    + do 2 eapply proves_insert. exact QUOTE.
    + eapply COMPLETE with (s := s); [exact LEN | | | eapply proves_insert_hyp].
      * intros x. do 2 eapply proves_insert. exact (VALUES x).
      * eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_quoted_formula_case with (ps := subst_frm s p' :: ps) (n := n) (env := env) (PR := PR) (p := p') (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_quoted_propositional_apply with (pf := proof_dis_intro2 p p') (c := c'); [reflexivity | exact LEN | eapply proves_insert_hyp | | ].
    + do 2 eapply proves_insert. exact QUOTE.
    + eapply COMPLETE' with (s := s); [exact LEN | | | eapply proves_insert_hyp].
      * intros x. do 2 eapply proves_insert. exact (VALUES x).
      * eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma isPR_witness_env (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  : forall z : ivar, isPR (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x (V.head xs) (env (V.tail xs)) z).
Proof.
  intros z. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. eapply isPR_ext with (f := fun xs : Vector.t nat (S n) => V.head xs).
    + eapply isPR_head.
    + intros xs. rewrite upd_env_same. reflexivity.
  - eapply isPR_ext with (f := fun xs : Vector.t nat (S n) => env (V.tail xs) z).
    + exact (isPR_shift n (fun xs : Vector.t nat n => env xs z) (PR z)).
    + intros xs. rewrite upd_env_other by exact NE. reflexivity.
Defined.

Lemma quoted_formula_witness_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (p : frm L_arith) (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  (FRESH : is_free_in_frm x p = false)
  : quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x (V.head xs) (env (V.tail xs))) p (isPR_witness_env n env x PR) = quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => env (V.tail xs)) p (fun z : ivar => isPR_shift n (fun xs : Vector.t nat n => env xs z) (PR z)).
Proof.
  unfold quoted_formula_program. f_equal. eapply isPR_code_subst_frm_program_ext.
  - intros z FREE. unfold isPR_witness_env. destruct (Nat.eq_dec z x) as [EQ | NE].
    + subst z. rewrite FRESH in FREE. discriminate FREE.
    + unfold isPR_code_numeral. destruct (isPR_shift n (fun xs : Vector.t nat n => env xs z) (PR z)) as [q SPEC], isPR1_numeral_code. reflexivity.
  - intros z FREE. reflexivity.
Qed.

Lemma PA_witness_env_values (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z)) (ins : list (trm L_arith)) (t : trm L_arith) (s : subst L_arith) (z : ivar)
  (LEN : length ins = n)
  (VALUES : forall z' : ivar, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR z'))) ins (s z'))
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_witness_env n env x PR z))) (t :: ins) (cons_subst x t s z).
Proof.
  unfold isPR_witness_env. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext, cons_subst_same. unfold isPR_head. rewrite isPR_program_ext.
    eapply PA_program_proj_value with (i := FZ). simpl. now rewrite LEN.
  - rewrite isPR_program_ext, cons_subst_other by exact NE. eapply PA_program_shift with (PR := PR z); [exact LEN | exact (VALUES z)].
Qed.

Lemma PA_quotation_complete_exs (x : ivar) (p : frm L_arith)
  (COMPLETE : quotation_complete false p)
  : quotation_complete false (Exs_frm x p).
Proof.
  unfold quotation_complete in COMPLETE |- *. intros n env PR ps ins s c LEN VALUES TRUE QUOTE. simpl formula_polarity in TRUE, QUOTE |- *.
  eapply PA_Exs_subst_case with (PROVE := TRUE). intros t.
  set (env' := fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x (V.head xs) (env (V.tail xs))).
  set (PR' := isPR_witness_env n env x PR).
  assert (LEN' : length (t :: ins) = S n) by now simpl; rewrite LEN.
  assert (QUOTE' : PA_context (subst_frm (cons_subst x t s) p :: ps) ⊢ program_at (quoted_formula_program (S n) env' (Exs_frm x p) PR') (t :: ins) c).
  { unfold env', PR'. rewrite quoted_formula_witness_program by eapply Exs_bound_closed.
    eapply PA_quoted_formula_shift; [exact LEN | ]. eapply proves_insert. exact QUOTE.
  }
  eapply PA_quoted_formula_case with (n := S n) (env := env') (PR := PR') (p := p) (ins := t :: ins); [exact LEN' | ]. intros c'.
  eapply PA_quoted_Exs_intro with (ins := t :: ins) (PR := PR') (c := c'); [exact LEN' | eapply proves_insert_hyp | | ].
  - eapply proves_insert. exact QUOTE'.
  - eapply COMPLETE with (s := cons_subst x t s); [exact LEN' | | | eapply proves_insert_hyp].
    + intros z. unfold PR'. eapply PA_witness_env_values; [exact LEN | ]. intros z'. do 2 eapply proves_insert. exact (VALUES z').
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_not_All_subst_case (ps : list (frm L_arith)) (s : subst L_arith) (x : ivar) (p : frm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ subst_frm s (Neg_frm (All_frm x p)))
  (CASE : forall t : trm L_arith, PA_context (subst_frm (cons_subst x t s) (Neg_frm p) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply NegationE. eapply ContradictionI with (A := subst_frm s (All_frm x p)).
  - eapply PA_All_subst_intro with (ps := Neg_frm C :: ps). intros t. eapply NegationE. eapply ContradictionI with (A := C).
    + eapply extend_proves with (Gamma := PA_context (subst_frm (cons_subst x t s) (Neg_frm p) :: ps)); [ | eapply CASE].
      intros q [EQ | IN].
      * left. exact EQ.
      * right. right. exact IN.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. exact PROVE.
Qed.

Lemma PA_quotation_complete_not_All (x : ivar) (p : frm L_arith)
  (COMPLETE : quotation_complete true p)
  : quotation_complete true (All_frm x p).
Proof.
  unfold quotation_complete in COMPLETE |- *. intros n env PR ps ins s c LEN VALUES TRUE QUOTE. simpl formula_polarity in TRUE, QUOTE |- *.
  eapply PA_not_All_subst_case with (PROVE := TRUE). intros t.
  set (env' := fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x (V.head xs) (env (V.tail xs))).
  set (PR' := isPR_witness_env n env x PR).
  assert (LEN' : length (t :: ins) = S n) by now simpl; rewrite LEN.
  assert (QUOTE' : PA_context (subst_frm (cons_subst x t s) (Neg_frm p) :: ps) ⊢ program_at (quoted_formula_program (S n) env' (Neg_frm (All_frm x p)) PR') (t :: ins) c).
  { unfold env', PR'. rewrite quoted_formula_witness_program.
    - eapply PA_quoted_formula_shift; [exact LEN | ]. eapply proves_insert. exact QUOTE.
    - simpl. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
  }
  eapply PA_quoted_formula_case with (n := S n) (env := env') (PR := PR') (p := Neg_frm p) (ins := t :: ins); [exact LEN' | ]. intros c'.
  eapply PA_quoted_not_All_intro with (ins := t :: ins) (PR := PR') (c := c'); [exact LEN' | eapply proves_insert_hyp | | ].
  - eapply proves_insert. exact QUOTE'.
  - eapply COMPLETE with (s := cons_subst x t s); [exact LEN' | | | eapply proves_insert_hyp].
    + intros z. unfold PR'. eapply PA_witness_env_values; [exact LEN | ]. intros z'. do 2 eapply proves_insert. exact (VALUES z').
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

(** ** Quoted theorems *)

Section QUOTED_THEOREMS.

#[local] Opaque program_at isPR1_node1 isPR2_node2 isPR2_lcode_cons.

(** This mask presents the existing partial substitution to the open
    numeral quotation factory. *)
Definition open_numeral_partial (k : nat) (x : ivar) : option ivar :=
  if x <? k then None else Some x.

Corollary open_numeral_partial_subst (env : ivar -> nat) (k : nat) (x : ivar)
  : open_numeral_subst env (open_numeral_partial k) x = partial_subst k (numeral_subst env) x.
Proof.
  unfold open_numeral_subst, open_numeral_partial, partial_subst. destruct (x <? k); reflexivity.
Qed.

Lemma open_numeral_partial_succ (env : ivar -> nat) (k : nat) (x : ivar)
  : subst_compose (open_numeral_subst env (open_numeral_partial k)) (one_subst k (numeral (env k))) x = open_numeral_subst env (open_numeral_partial (S k)) x.
Proof.
  unfold subst_compose. repeat rewrite open_numeral_partial_subst. unfold partial_subst.
  destruct (x <? k) eqn: LT.
  - rewrite Nat.ltb_lt in LT. assert (LT' : (x <? S k) = true).
    { rewrite Nat.ltb_lt. lia. }
    rewrite LT'. unfold numeral_subst. eapply subst_trm_numeral.
  - rewrite Nat.ltb_ge in LT. rewrite subst_trm_Var. destruct (Nat.eq_dec x k) as [EQ | NE].
    + subst x. rewrite one_subst_same. assert (LT' : (k <? S k) = true).
      { rewrite Nat.ltb_lt. lia. }
      rewrite LT'. reflexivity.
    + assert (LT' : (x <? S k) = false).
      { rewrite Nat.ltb_ge. lia. }
      rewrite LT'. unfold one_subst. rewrite cons_subst_other by exact NE. reflexivity.
Qed.

Lemma isPR_open_numeral_partial_succ_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (k : nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  : isPR_program (isPR_open_numeral_subst_code n env (open_numeral_partial k) k p (fun xs : Vector.t nat n => env xs k) PR (PR k)) = isPR_program (isPR_open_numeral_frm n env (open_numeral_partial (S k)) p PR).
Proof.
  unfold isPR_open_numeral_subst_code, isPR_open_numeral_frm_after, isPR_open_numeral_frm. rewrite isPR_program_ext. eapply isPR_code_subst_frm_program_ext.
  - intros x FREE. unfold isPR_open_numeral_after, isPR_open_numeral, subst_compose, open_numeral_subst, open_numeral_partial.
    destruct (x <? k) eqn: LT.
    + rewrite Nat.ltb_lt in LT. assert (LT' : (x <? S k) = true).
      { rewrite Nat.ltb_lt. lia. }
      rewrite LT'. unfold isPR_quoted_variable_after. rewrite isPR_program_ext. reflexivity.
    + rewrite Nat.ltb_ge in LT. unfold isPR_numeral_one_subst, isPR_one_subst_trm. destruct (Nat.eq_dec x k) as [EQ | NE].
      * subst x. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext.
        assert (LT' : (k <? S k) = true).
        { rewrite Nat.ltb_lt. lia. }
        rewrite LT'. reflexivity.
      * rewrite isPR_program_ext. assert (LT' : (x <? S k) = false).
        { rewrite Nat.ltb_ge. lia. }
        rewrite LT'. reflexivity.
  - intros x FREE. rewrite open_numeral_partial_succ. reflexivity.
Qed.

Lemma PA_open_numeral_partial_zero (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm n env (open_numeral_partial 0) p PR))) ins (numeral (code_frm (subst_frm nil_subst p))).
Proof.
  unfold isPR_open_numeral_frm. eapply PA_code_subst_frm_transfer with (n := 0) (ins := []) (r := fun _ : Vector.t nat 0 => nil_subst) (PR := fun x : ivar => isPR_const 0 (code_trm (@Var_trm L_arith x))) (SAME := fun _ : Vector.t nat 0 => fun x : ivar => eq_refl).
  - reflexivity.
  - exact LEN.
  - intros ps' x c VALUE. unfold isPR_open_numeral, open_numeral_subst, open_numeral_partial. simpl Nat.ltb.
    eapply PA_program_const_transfer with (k := code_trm (@Var_trm L_arith x)); [reflexivity | exact LEN | exact VALUE].
  - eapply PA_program_numeral with (xs := VNil). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

(** Each external variable is specialized by the existing checked GEN,
    FA1, and MP constructors. The numerical inputs remain arbitrary terms. *)
Theorem PA_open_numeral_partial_Q_theorem (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (k : nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (PROVE : FolTheory.ofTheory Q ⊢ p)
  (QUOTE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm n env (open_numeral_partial k) p PR))) ins c)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.
Proof.
  revert ps ins c LEN QUOTE. induction k as [ | k IH]; intros ps ins c LEN QUOTE.
  - assert (CANONICAL : FolTheory.ofTheory Q ⊢ subst_frm nil_subst p).
    { eapply proves_alpha_proves with (p := p); [exact PROVE | ]. symmetry. eapply subst_nil_frm. intros x FREE. reflexivity. }
    destruct CANONICAL as (ps' & INCL & [pf]).
    eapply PA_closed_proof_exists_transport with (c := numeral (code_frm (subst_frm nil_subst p))).
    + eapply ImplicationE; [ | exact QUOTE]. eapply ImplicationE.
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
      * eapply PA_open_numeral_partial_zero. exact LEN.
    + eapply PA_closed_proof_exists_intro with (q := numeral (code_proof (fun _ : frm L_arith => 0) pf)). eapply PA_Qproof_code_closed. eapply Qproof_code_typed.
      intros h IN. rewrite <- in_ofTheory_Q_iff. eapply INCL. exact IN.
  - eapply PA_program_total_case with (p := isPR_program (isPR_open_numeral_frm n env (open_numeral_partial k) p PR)) (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_program_total_case with (p := isPR_program (isPR2_node2 9)) (ins := [numeral k; c']); [reflexivity | ]. intros all.
    eapply PA_open_numeral_AllE_exists with (n := n) (env := env) (r := open_numeral_partial k) (x := k) (p := p) (f := fun xs : Vector.t nat n => env xs k) (PR := PR) (PR' := PR k) (ins := ins) (c := c') (all := all); [exact LEN | | | eapply proves_insert_hyp | ].
    + eapply proves_insert. eapply proves_insert_hyp.
    + rewrite isPR_open_numeral_partial_succ_program. do 2 eapply proves_insert. exact QUOTE.
    + eapply PA_closed_proof_exists_GEN with (x := numeral k) (c := c'); [ | eapply proves_insert_hyp].
      eapply IH; [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma open_numeral_partial_complete (p : frm L_arith) (x : ivar)
  (FREE : is_free_in_frm x p = true)
  : open_numeral_partial (S (last_ivar_frm p)) x = None.
Proof.
  unfold open_numeral_partial. destruct (x <? S (last_ivar_frm p)) eqn: LT; [reflexivity | ].
  rewrite Nat.ltb_ge in LT. assert (FRESH : is_free_in_frm x p = false).
  { eapply last_ivar_frm_gt. lia. }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma quoted_formula_partial_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  : fromPrimRec (isPR_program (isPR_open_numeral_frm n env (open_numeral_partial (S (last_ivar_frm p))) p PR)) = quoted_formula_program n env p PR.
Proof.
  unfold quoted_formula_program, isPR_open_numeral_frm. f_equal. eapply isPR_code_subst_frm_program_ext.
  - intros x FREE. unfold isPR_open_numeral, open_numeral_subst. rewrite open_numeral_partial_complete by exact FREE. reflexivity.
  - intros x FREE. unfold open_numeral_subst. rewrite open_numeral_partial_complete by exact FREE. reflexivity.
Qed.

Theorem PA_quoted_Q_theorem_exists (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (PROVE : FolTheory.ofTheory Q ⊢ p)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.
Proof.
  eapply PA_open_numeral_partial_Q_theorem with (k := S (last_ivar_frm p)); [exact LEN | exact PROVE | ].
  rewrite quoted_formula_partial_program. exact QUOTE.
Qed.

End QUOTED_THEOREMS.

(** This formula retains the input terms as parameters while quantifying
    over the result code, so it can occur in an internal induction. *)
Definition quoted_provable_template (n : nat) (p : MuRec n) : frm L_arith :=
  All_frm n (Imp_frm (repr_frm p) (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) (Var_trm n))).

Definition quoted_provable_at (n : nat) (p : MuRec n) (ins : list (trm L_arith)) : frm L_arith :=
  subst_frm (list_subst ins) (quoted_provable_template n p).

#[global] Arguments quoted_provable_at {n} (p) (ins).

Section QUOTED_PROVABILITY.

#[local] Opaque program_at isPR1_node1 isPR2_node2 isPR2_lcode_cons.

Lemma quoted_provable_template_free (n : nat) (p : MuRec n) (x : ivar)
  (FREE : is_free_in_frm x (quoted_provable_template n p) = true)
  : x < n.
Proof.
  unfold quoted_provable_template in FREE. change ((is_free_in_frm x (repr_frm p) || is_free_in_frm x (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) (Var_trm n))) && negb (x =? n) = true) in FREE.
  rewrite andb_true_iff, negb_true_iff, Nat.eqb_neq, orb_true_iff in FREE. destruct FREE as ([FREE | FREE] & NE).
  - obtain LE with FREE by repr_frm_free. lia.
  - assert (FRESH : is_free_in_frm x (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) (Var_trm n)) = false).
    { unfold closed_proof_exists. eapply list_template_fresh; [eapply closed_proof_exists_template_free | ].
      econs; [ | econs]. rewrite is_free_in_trm_Var, Nat.eqb_neq. congruence.
    }
    rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary quoted_provable_at_subst (n : nat) (p : MuRec n) (ins : list (trm L_arith)) (s : subst L_arith)
  (LEN : length ins = n)
  : subst_frm s (quoted_provable_at p ins) = quoted_provable_at p (map (subst_trm s) ins).
Proof.
  unfold quoted_provable_at. eapply subst_list_template. intros x FREE. rewrite LEN. eapply quoted_provable_template_free. exact FREE.
Qed.

Corollary quoted_provable_instantiate (n : nat) (p : MuRec n) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  : subst_frm (cons_subst n c (list_subst ins)) (Imp_frm (repr_frm p) (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) (Var_trm n))) = Imp_frm (program_at p ins c) (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c).
Proof.
  rewrite subst_frm_Imp, repr_list_output by exact LEN. rewrite closed_proof_exists_subst, subst_trm_Var, cons_subst_same. reflexivity.
Qed.

Lemma PA_quoted_provable_intro (ps : list (frm L_arith)) (n : nat) (p : MuRec n) (ins : list (trm L_arith))
  (LEN : length ins = n)
  (CASE : forall c : trm L_arith, PA_context (program_at p ins c :: ps) ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c)
  : PA_context ps ⊢ quoted_provable_at p ins.
Proof.
  unfold quoted_provable_at, quoted_provable_template. eapply PA_All_subst_intro. intros c.
  rewrite quoted_provable_instantiate by exact LEN. eapply ImplicationI. eapply CASE.
Qed.

Lemma PA_quoted_provable_elim (ps : list (frm L_arith)) (n : nat) (p : MuRec n) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ quoted_provable_at p ins)
  (QUOTE : PA_context ps ⊢ program_at p ins c)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.
Proof.
  eapply ImplicationE; [ | exact QUOTE]. unfold quoted_provable_at, quoted_provable_template in PROVE.
  rewrite <- quoted_provable_instantiate with (n := n) (p := p) (ins := ins) (c := c) by exact LEN.
  eapply for_All_subst_E. exact PROVE.
Qed.

Lemma PA_quoted_Q_theorem (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith))
  (LEN : length ins = n)
  (PROVE : FolTheory.ofTheory Q ⊢ p)
  : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env p PR) ins.
Proof.
  eapply PA_quoted_provable_intro; [exact LEN | ]. intros c.
  eapply PA_quoted_Q_theorem_exists; [exact LEN | exact PROVE | eapply proves_insert_hyp].
Qed.

End QUOTED_PROVABILITY.

(** ** Quoted applications *)

Lemma PA_quoted_provable_MP (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (p' : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith))
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env (Imp_frm p p') PR) ins)
  (PROVE' : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env p PR) ins)
  : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env p' PR) ins.
Proof.
  eapply PA_quoted_provable_intro; [exact LEN | ]. intros c'.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; c']); [reflexivity | ]. intros imp.
  eapply PA_closed_proof_exists_MP with (c := c) (imp := imp); [ | | eapply proves_insert_hyp].
  - eapply PA_quoted_provable_elim with (p := quoted_formula_program n env (Imp_frm p p') PR) (ins := ins); [exact LEN | | ].
    + do 3 eapply proves_insert. exact PROVE.
    + eapply PA_quoted_imp_intro; [exact LEN | | | eapply proves_insert_hyp].
      * eapply proves_insert. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_quoted_provable_elim with (p := quoted_formula_program n env p PR) (ins := ins); [exact LEN | | ].
    + do 3 eapply proves_insert. exact PROVE'.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_quoted_provable_apply2 (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (p' : frm L_arith) (p'' : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith))
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env (Imp_frm p (Imp_frm p' p'')) PR) ins)
  (PROVE' : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env p PR) ins)
  (PROVE'' : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env p' PR) ins)
  : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env p'' PR) ins.
Proof.
  eapply PA_quoted_provable_MP with (p := p'); [exact LEN | | exact PROVE''].
  eapply PA_quoted_provable_MP with (p := p); [exact LEN | exact PROVE | exact PROVE'].
Qed.

Lemma quoted_formula_witness_rename_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (x' : ivar) (p : frm L_arith) (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  (FRESH : is_free_in_frm x' p = false)
  : quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x' (V.head xs) (env (V.tail xs))) (subst_frm (one_subst x (Var_trm x')) p) (isPR_witness_env n env x' PR) = quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x (V.head xs) (env (V.tail xs))) p (isPR_witness_env n env x PR).
Proof.
  rewrite quoted_formula_one_rename_program. unfold quoted_formula_program. f_equal. eapply isPR_code_subst_frm_program_ext.
  - intros z FREE. unfold numeral_subst. cbv beta. unfold isPR_rename_env. destruct (Nat.eq_dec z x) as [EQ | NE].
    + subst z. cbn [eq_rec_r eq_rec eq_rect eq_sym]. unfold isPR_witness_env.
      destruct (Nat.eq_dec x' x') as [EQ | NE']; [ | contradiction].
      destruct (Nat.eq_dec x x) as [EQ' | NE']; [ | contradiction].
      replace EQ with (eq_refl x') by eapply eq_pirrel_fromEqDec. replace EQ' with (eq_refl x) by eapply eq_pirrel_fromEqDec.
      cbn [eq_rec_r eq_rec eq_rect eq_sym]. unfold isPR_code_numeral. destruct (isPR_head n), isPR1_numeral_code. reflexivity.
    + unfold isPR_witness_env. destruct (Nat.eq_dec z x') as [EQ | NE'].
      * subst z. rewrite FRESH in FREE. discriminate FREE.
      * destruct (Nat.eq_dec z x) as [EQ | NE'']; [contradiction | ].
        unfold isPR_code_numeral. destruct (isPR_shift n (fun xs : Vector.t nat n => env xs z) (PR z)), isPR1_numeral_code. reflexivity.
  - intros z FREE. reflexivity.
Qed.

(** ** Bounded quotation *)

Section BOUNDED_QUOTATION.

#[local] Opaque program_at isPR1_node1 isPR2_node2 isPR2_lcode_cons Name.succ_seed.

Lemma PA_program_transfer_reverse (ps : list (frm L_arith)) (n : nat) (n' : nat) (p : PrimRec n) (p' : MuRec n') (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LEN' : length ins' = n')
  (TRANSFER : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall c' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec p) ins c' -> PA_context ps' ⊢ program_at p' ins' c')
  (CODE : PA_context ps ⊢ program_at p' ins' c)
  : PA_context ps ⊢ program_at (fromPrimRec p) ins c.
Proof.
  eapply PA_program_total_case with (p := p) (ins := ins); [exact LEN | ]. intros c'.
  eapply program_at_output with (out := c'); [exact LEN | | eapply proves_insert_hyp].
  eapply ImplicationE.
  - eapply ImplicationE.
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN'.
    + eapply TRANSFER; [ | eapply proves_insert_hyp]. intros q IN. now right.
  - eapply proves_insert. exact CODE.
Qed.

Lemma PA_program_shift_inv (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (u : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_shift n f PR))) (u :: ins) c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins c.
Proof.
  eapply PA_program_transfer_reverse with (CODE := CODE); [exact LEN | | ].
  - simpl. now rewrite LEN.
  - intros ps' EXTENDS c' VALUE. eapply PA_program_shift with (PR := PR); [exact LEN | exact VALUE].
Qed.

Lemma PA_code_numeral_transfer (ps : list (frm L_arith)) (n : nat) (n' : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n' -> nat) (PR : isPR n f) (PR' : isPR n' f') (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LEN' : length ins' = n')
  (TRANSFER : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall u : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR)) ins u -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR')) ins' u)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n' f' PR'))) ins' c.
Proof.
  unfold isPR_code_numeral in CODE |- *. rewrite isPR_program_ext in CODE |- *.
  eapply PA_program_compose1_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS u VALUE NODE.
  eapply PA_program_compose1 with (t := u); [exact LEN' | | exact NODE]. eapply TRANSFER; [exact EXTENDS | exact VALUE].
Qed.

Corollary chi_frm_zero (p : frm L_arith)
  : chi_frm (fun _ : ivar => Zero) p = Name.succ_seed 0.
Proof.
  rewrite chi_frm_eq. f_equal. induction (fvs_frm p) as [ | x xs IH]; simpl; [reflexivity | exact IH].
Qed.

Lemma PA_quoted_formula_witness (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (z : ivar) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith)) (u : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR z))) ins u)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  : PA_context ps ⊢ program_at (quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) z (V.head xs) (env (V.tail xs))) p (isPR_witness_env n env z PR)) (u :: ins) c.
Proof.
  assert (LEN' : length (u :: ins) = S n) by now simpl; rewrite LEN.
  unfold quoted_formula_program in QUOTE |- *.
  eapply PA_code_subst_frm_transfer_in with (ps0 := ps) (CODE := QUOTE); [exact LEN | exact LEN' | | ].
  - intros q IN. exact IN.
  - intros ps' EXTENDS x c' CODE. unfold isPR_code_numeral in CODE |- *. rewrite isPR_program_ext in CODE |- *.
    eapply PA_program_compose1_case with (PROVE := CODE); [exact LEN | ]. intros ps'' EXTENDS' v INPUT NODE.
    eapply PA_program_compose1 with (t := v); [exact LEN' | | exact NODE].
    unfold isPR_witness_env. destruct (Nat.eq_dec x z) as [EQ | NE].
    + subst x. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext. unfold isPR_head. rewrite isPR_program_ext.
      assert (HEAD : PA_context ps'' ⊢ program_at (MR_proj (@FZ n)) (u :: ins) u).
      { eapply PA_program_proj_value with (i := FZ). exact LEN'. }
      eapply program_at_output with (out := u); [exact LEN' | | exact HEAD].
      eapply ImplicationE; [ | exact INPUT]. eapply ImplicationE.
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
      * eapply extend_proves; [ | exact VALUE]. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
    + rewrite isPR_program_ext. eapply PA_program_shift with (PR := PR x); [exact LEN | exact INPUT].
Qed.

Corollary isPR_scoped_subst (n : nat) (r : Vector.t nat n -> subst L_arith) (s : subst L_arith) (p : frm L_arith)
  (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x)))
  : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (if is_free_in_frm x p then r xs x else s x)).
Proof.
  intros x. destruct (is_free_in_frm x p); [exact (PR x) | eapply isPR_const].
Defined.

Corollary scoped_subst_last_same (n : nat) (r : Vector.t nat n -> subst L_arith) (s : subst L_arith) (p : frm L_arith)
  (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r xs x) = last_ivar_trm (s x))
  : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (if is_free_in_frm x p then r xs x else s x) = last_ivar_trm (s x).
Proof.
  intros xs x. destruct (is_free_in_frm x p); [eapply SAME | reflexivity].
Qed.

Lemma isPR_code_subst_scoped_program (n : nat) (r : Vector.t nat n -> subst L_arith) (s : subst L_arith) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x)))
  (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r xs x) = last_ivar_trm (s x))
  : isPR_program (isPR_code_subst_frm n (fun xs : Vector.t nat n => fun x : ivar => if is_free_in_frm x p then r xs x else s x) s p (isPR_scoped_subst n r s p PR) (scoped_subst_last_same n r s p SAME)) = isPR_program (isPR_code_subst_frm n r s p PR SAME).
Proof.
  eapply isPR_code_subst_frm_program_ext.
  - intros x FREE. unfold isPR_scoped_subst. rewrite FREE. reflexivity.
  - intros x FREE. reflexivity.
Qed.

Lemma PA_code_subst_frm_transfer_scoped (n : nat) (n' : nat) (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (p : frm L_arith) (r : Vector.t nat n -> subst L_arith) (r' : Vector.t nat n' -> subst L_arith) (s : subst L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n' (fun xs : Vector.t nat n' => code_trm (r' xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r xs x) = last_ivar_trm (s x)) (SAME' : forall xs : Vector.t nat n', forall x : ivar, last_ivar_trm (r' xs x) = last_ivar_trm (s x)) (ps : list (frm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LEN' : length ins' = n')
  (TRANSFER : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall x : ivar, is_free_in_frm x p = true -> forall c' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins' c')
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n r s p PR SAME))) ins c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n' r' s p PR' SAME'))) ins' c.
Proof.
  rewrite <- isPR_code_subst_scoped_program in CODE |- *.
  eapply PA_code_subst_frm_transfer_in with (ps0 := ps) (CODE := CODE); [exact LEN | exact LEN' | | ].
  - intros q IN. exact IN.
  - intros ps' EXTENDS x c' VALUE. unfold isPR_scoped_subst in VALUE |- *. destruct (is_free_in_frm x p) eqn: FREE.
    + eapply TRANSFER; [exact EXTENDS | exact FREE | exact VALUE].
    + eapply PA_program_const_transfer; [exact LEN | exact LEN' | exact VALUE].
Qed.

Section BOUNDED_TRANSFER.

Context (n : nat) (n' : nat) (env : Vector.t nat n -> ivar -> nat) (env' : Vector.t nat n' -> ivar -> nat).
Context (PR : forall y : ivar, isPR n (fun xs : Vector.t nat n => env xs y)).
Context (PR' : forall y : ivar, isPR n' (fun xs : Vector.t nat n' => env' xs y)).
Context (x : ivar) (p : frm L_arith) (t : trm L_arith) (t' : trm L_arith).

Let b : ivar :=
  Name.succ_seed 0.

Let r : Vector.t nat n -> subst L_arith :=
  fun xs : Vector.t nat n => cons_subst x (Var_trm b) (numeral_subst (env xs)).

Let r' : Vector.t nat n' -> subst L_arith :=
  fun xs : Vector.t nat n' => cons_subst x (Var_trm b) (numeral_subst (env' xs)).

Let PR_b : forall y : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs y)) :=
  isPR_bound_subst n (fun xs : Vector.t nat n => numeral_subst (env xs)) x b (fun y : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs y) (PR y)).

Let PR_b' : forall y : ivar, isPR n' (fun xs : Vector.t nat n' => code_trm (r' xs y)) :=
  isPR_bound_subst n' (fun xs : Vector.t nat n' => numeral_subst (env' xs)) x b (fun y : ivar => isPR_code_numeral n' (fun xs : Vector.t nat n' => env' xs y) (PR' y)).

Lemma PA_bounded_quotation_transfer (ps : list (frm L_arith)) (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LEN' : length ins' = n')
  (VARIABLE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall y : ivar, y <> x -> is_free_in_frm y p = true -> forall c' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n (fun xs : Vector.t nat n => env xs y) (PR y)))) ins c' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n' (fun xs : Vector.t nat n' => env' xs y) (PR' y)))) ins' c')
  (BOUND : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall c' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n r t PR_b))) ins c' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n' r' t' PR_b'))) ins' c')
  (CODE : PA_context ps ⊢ program_at (quoted_formula_program n env (All_frm x (Imp_frm (Lt (Var_trm x) t) p)) PR) ins c)
  : PA_context ps ⊢ program_at (quoted_formula_program n' env' (All_frm x (Imp_frm (Lt (Var_trm x) t') p)) PR') ins' c.
Proof.
  unfold quoted_formula_program in CODE |- *. cbn [isPR_code_subst_frm] in CODE |- *. rewrite isPR_program_ext, chi_frm_zero in CODE |- *.
  eapply PA_program_compose_const_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS d VALUE NODE.
  eapply PA_program_compose2 with (PR_f := isPR2_node2 9) (t := numeral b) (t' := d); [exact LEN' | | | exact NODE].
  - eapply PA_program_const_value. exact LEN'.
  - cbn [isPR_code_subst_frm] in VALUE |- *.
    eapply PA_program_compose2_case with (PROVE := VALUE); [exact LEN | ]. intros ps'' EXTENDS' d' d'' ATOM BODY IMP.
    eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := d') (t' := d''); [exact LEN' | | | exact IMP].
    + cbn [isPR_code_subst_frm isPR_code_subst_trms isPR_code_subst_trm] in ATOM |- *.
      eapply PA_program_compose_const_case with (PROVE := ATOM); [exact LEN | ]. intros ps''' EXTENDS'' cs TERMS REL.
      eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral 5) (t' := cs); [exact LEN' | | | exact REL].
      * eapply PA_program_const_value. exact LEN'.
      * eapply PA_program_compose2_case with (PROVE := TERMS); [exact LEN | ]. intros ps'''' EXTENDS''' a ds HEAD TAIL CONS.
        eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := a) (t' := ds); [exact LEN' | | | exact CONS].
        { unfold isPR_bound_subst in HEAD |- *. destruct (Nat.eq_dec x x) as [EQ | NE]; [ | contradiction].
          replace EQ with (eq_refl x) in * by eapply eq_pirrel_fromEqDec. cbn [eq_rec_r eq_rec eq_rect eq_sym] in HEAD |- *. rewrite isPR_program_ext in HEAD |- *.
          eapply PA_program_const_transfer with (k := code_trm (@Var_trm L_arith b)); [exact LEN | exact LEN' | exact HEAD].
        }
        { eapply PA_program_compose2_case with (PROVE := TAIL); [exact LEN | ]. intros ps''''' EXTENDS'''' a' nil LAST NIL CONS'.
          eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := a') (t' := nil); [exact LEN' | | | exact CONS'].
          - eapply BOUND; [ | exact LAST]. intros q IN. eapply EXTENDS''''. eapply EXTENDS'''. eapply EXTENDS''. eapply EXTENDS'. eapply EXTENDS. exact IN.
          - eapply PA_program_const_transfer with (k := 0); [exact LEN | exact LEN' | exact NIL].
        }
    + eapply PA_code_subst_frm_transfer_scoped with (CODE := BODY); [exact LEN | exact LEN' | ].
      intros ps''' EXTENDS'' y FREE c' VALUE'. unfold isPR_bound_subst in VALUE' |- *. destruct (Nat.eq_dec y x) as [EQ | NE].
      * subst y. cbn [eq_rec_r eq_rec eq_rect eq_sym] in VALUE' |- *. rewrite isPR_program_ext in VALUE' |- *.
        eapply PA_program_const_transfer with (k := code_trm (@Var_trm L_arith b)); [exact LEN | exact LEN' | exact VALUE'].
      * rewrite isPR_program_ext in VALUE' |- *. eapply VARIABLE; [ | exact NE | exact FREE | exact VALUE'].
        intros q IN. eapply EXTENDS''. eapply EXTENDS'. eapply EXTENDS. exact IN.
Qed.

End BOUNDED_TRANSFER.

Lemma PA_code_numeral_extract (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (u : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins u)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins c)
  : PA_context ps ⊢ program_at numeral_program [u] c.
Proof.
  eapply PA_program_transfer_reverse with (CODE := CODE); [reflexivity | exact LEN | ]. intros ps' EXTENDS c' NUMERAL.
  unfold isPR_code_numeral. rewrite isPR_program_ext. eapply PA_program_compose1 with (t := u); [exact LEN | | exact NUMERAL].
  eapply extend_proves; [exact EXTENDS | exact VALUE].
Qed.

Lemma PA_witness_head_value (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (z : ivar) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith)) (u : trm L_arith)
  (LEN : length ins = n)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_witness_env n env z PR z))) (u :: ins) u.
Proof.
  unfold isPR_witness_env. destruct (Nat.eq_dec z z) as [EQ | NE]; [ | contradiction].
  replace EQ with (eq_refl z) by eapply eq_pirrel_fromEqDec. cbn [eq_rec_r eq_rec eq_rect eq_sym].
  rewrite isPR_program_ext. unfold isPR_head. rewrite isPR_program_ext. eapply PA_program_proj_value with (i := FZ). simpl. now rewrite LEN.
Qed.

Lemma PA_bounded_quotation_zero (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (z : ivar) (p : frm L_arith) (PR : forall y : ivar, isPR n (fun xs : Vector.t nat n => env xs y)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (NE : x <> z)
  (FRESH : is_free_in_frm z p = false)
  (CODE : PA_context ps ⊢ program_at (quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) z (V.head xs) (env (V.tail xs))) (All_frm x (Imp_frm (Lt (Var_trm x) (Var_trm z)) p)) (isPR_witness_env n env z PR)) (Zero :: ins) c)
  : PA_context ps ⊢ program_at (quoted_formula_program n env (All_frm x (Imp_frm (Lt (Var_trm x) Zero) p)) PR) ins c.
Proof.
  assert (LEN' : length (Zero :: ins) = S n) by now simpl; rewrite LEN.
  eapply PA_bounded_quotation_transfer with (CODE := CODE); [exact LEN' | exact LEN | | ].
  - intros ps' EXTENDS y NE' FREE c' VALUE. eapply PA_code_numeral_transfer with (CODE := VALUE); [exact LEN' | exact LEN | ].
    intros ps'' EXTENDS' u INPUT. unfold isPR_witness_env in INPUT. destruct (Nat.eq_dec y z) as [EQ | NE''].
    + subst y. rewrite FRESH in FREE. discriminate FREE.
    + rewrite isPR_program_ext in INPUT. eapply PA_program_shift_inv with (CODE := INPUT). exact LEN.
  - intros ps' EXTENDS c' VALUE. cbn [isPR_code_subst_trm] in VALUE |- *. unfold isPR_bound_subst in VALUE.
    destruct (Nat.eq_dec z x) as [EQ | NE']; [congruence | ]. rewrite isPR_program_ext in VALUE.
    assert (NUMERAL : PA_context ps' ⊢ program_at numeral_program [Zero] c').
    { eapply PA_code_numeral_extract with (CODE := VALUE); [exact LEN' | ]. eapply PA_witness_head_value. exact LEN. }
    change (PA_context ps' ⊢ program_at (const_program n (node 1 [])) ins c').
    eapply program_at_output with (out := numeral (node 1 [])); [exact LEN | | ].
    + eapply ImplicationE; [ | exact NUMERAL]. eapply ImplicationE.
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. reflexivity.
      * eapply PA_numeral_zero.
    + eapply PA_program_const_value. exact LEN.
Qed.

Lemma PA_numeral_succ_case (ps : list (frm L_arith)) (u : trm L_arith) (c : trm L_arith) (C : frm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [Succ u] c)
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall c' : trm L_arith, PA_context ps' ⊢ program_at numeral_program [u] c' -> PA_context ps' ⊢ program_at (node1_program 2) [c'] c -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [u]); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [c']); [reflexivity | ]. intros c''.
  eapply CASE with (c' := c').
  - intros q IN. do 2 right. exact IN.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply program_at_output with (out := c''); [reflexivity | | eapply proves_insert_hyp].
    eapply ImplicationE.
    + eapply ImplicationE.
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional with (p := numeral_program) (ins := [Succ u]). reflexivity.
      * eapply PA_numeral_succ with (c := c'); [ | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact NUMERAL.
Qed.

Lemma PA_bounded_quotation_succ (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (z : ivar) (p : frm L_arith) (PR : forall y : ivar, isPR n (fun xs : Vector.t nat n => env xs y)) (ins : list (trm L_arith)) (u : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (NE : x <> z)
  (FRESH : is_free_in_frm z p = false)
  (CODE : PA_context ps ⊢ program_at (quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) z (V.head xs) (env (V.tail xs))) (All_frm x (Imp_frm (Lt (Var_trm x) (Var_trm z)) p)) (isPR_witness_env n env z PR)) (Succ u :: ins) c)
  : PA_context ps ⊢ program_at (quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) z (V.head xs) (env (V.tail xs))) (All_frm x (Imp_frm (Lt (Var_trm x) (Succ (Var_trm z))) p)) (isPR_witness_env n env z PR)) (u :: ins) c.
Proof.
  assert (LEN' : length (u :: ins) = S n) by now simpl; rewrite LEN.
  assert (LEN'' : length (Succ u :: ins) = S n) by now simpl; rewrite LEN.
  eapply PA_bounded_quotation_transfer with (CODE := CODE); [exact LEN'' | exact LEN' | | ].
  - intros ps' EXTENDS y NE' FREE c' VALUE. eapply PA_code_numeral_transfer with (CODE := VALUE); [exact LEN'' | exact LEN' | ].
    intros ps'' EXTENDS' v INPUT. unfold isPR_witness_env in INPUT |- *. destruct (Nat.eq_dec y z) as [EQ | NE''].
    + subst y. rewrite FRESH in FREE. discriminate FREE.
    + rewrite isPR_program_ext in INPUT |- *. eapply PA_program_shift with (PR := PR y); [exact LEN | ]. eapply PA_program_shift_inv with (CODE := INPUT). exact LEN.
  - intros ps' EXTENDS c' VALUE. cbn [isPR_code_subst_trm] in VALUE. unfold isPR_bound_subst in VALUE.
    destruct (Nat.eq_dec z x) as [EQ | NE']; [congruence | ]. rewrite isPR_program_ext in VALUE.
    assert (NUMERAL : PA_context ps' ⊢ program_at numeral_program [Succ u] c').
    { eapply PA_code_numeral_extract with (CODE := VALUE); [exact LEN'' | ]. eapply PA_witness_head_value. exact LEN. }
    eapply PA_numeral_succ_case with (NUMERAL := NUMERAL). intros ps'' EXTENDS' c'' NUMERAL' NODE.
    eapply PA_code_subst_succ_intro with (c := c''); [exact LEN' | | exact NODE].
    cbn [isPR_code_subst_trm]. unfold isPR_bound_subst. destruct (Nat.eq_dec z x) as [EQ | NE'']; [congruence | ]. rewrite isPR_program_ext.
    unfold isPR_code_numeral. rewrite isPR_program_ext. eapply PA_program_compose1 with (t := u); [exact LEN' | | exact NUMERAL'].
    eapply PA_witness_head_value. exact LEN.
Qed.

End BOUNDED_QUOTATION.

(** ** Bounded completeness *)

Lemma Q_bounded_All_zero (x : ivar) (p : frm L_arith)
  : FolTheory.ofTheory Q ⊢ All_frm x (Imp_frm (Lt (Var_trm x) Zero) p).
Proof.
  eapply for_All_I.
  - intros p' IN. eapply ofTheory_closed. exact IN.
  - eapply ImplicationI. eapply ContradictionE. eapply ContradictionI with (A := Lt (Var_trm x) Zero).
    + eapply proves_insert_hyp.
    + eapply proves_insert. eapply Q7_inst.
Qed.

Lemma Q_bounded_All_succ (x : ivar) (t : trm L_arith) (p : frm L_arith)
  (FRESH : is_free_in_trm x t = false)
  : FolTheory.ofTheory Q ⊢ Imp_frm (All_frm x (Imp_frm (Lt (Var_trm x) t) p)) (Imp_frm (subst_frm (one_subst x t) p) (All_frm x (Imp_frm (Lt (Var_trm x) (Succ t)) p))).
Proof.
  assert (FRESH' : is_free_in_frm x (subst_frm (one_subst x t) p) = false).
  { rewrite <- frm_is_fresh_in_subst_iff. unfold frm_is_fresh_in_subst. rewrite forallb_forall.
    intros x' FREE. unfold compose. rewrite negb_true_iff. unfold one_subst.
    destruct (Nat.eq_dec x' x) as [EQ | NE].
    - subst x'. rewrite cons_subst_same. exact FRESH.
    - rewrite cons_subst_other by exact NE. unfold nil_subst. rewrite is_free_in_trm_Var, Nat.eqb_neq. congruence.
  }
  do 2 eapply ImplicationI. eapply for_All_I.
  - intros p' [EQ | [EQ | IN]].
    + subst p'. exact FRESH'.
    + subst p'. simpl. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
    + eapply ofTheory_closed. exact IN.
  - eapply ImplicationI. eapply DisjunctionE with (A := Lt (Var_trm x) t) (B := Eqn_frm (Var_trm x) t).
    + eapply BiconditionalE1.
      * do 3 eapply proves_insert. eapply Q8_inst.
      * eapply proves_insert_hyp.
    + eapply ImplicationE with (A := Lt (Var_trm x) t); [ | eapply proves_insert_hyp].
      eapply proves_alpha_proves with (p := subst_frm (one_subst x (Var_trm x)) (Imp_frm (Lt (Var_trm x) t) p)).
      * eapply UniversalE. do 3 eapply proves_insert. eapply proves_insert_hyp.
      * rewrite trivial_subst. eapply subst_nil_frm. intros x' FREE. reflexivity.
    + eapply proves_alpha_proves with (p := subst_frm (one_subst x (Var_trm x)) p).
      * eapply EquationE with (t1 := t).
        { eapply proves_symmetry. eapply proves_insert_hyp. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
      * rewrite trivial_subst. eapply subst_nil_frm. intros x' FREE. reflexivity.
Qed.

Corollary PA_quoted_bounded_All_succ (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (t : trm L_arith) (p : frm L_arith) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (ins : list (trm L_arith))
  (LEN : length ins = n)
  (FRESH : is_free_in_trm x t = false)
  : PA_context ps ⊢ quoted_provable_at (quoted_formula_program n env (Imp_frm (All_frm x (Imp_frm (Lt (Var_trm x) t) p)) (Imp_frm (subst_frm (one_subst x t) p) (All_frm x (Imp_frm (Lt (Var_trm x) (Succ t)) p)))) PR) ins.
Proof.
  eapply PA_quoted_Q_theorem; [exact LEN | ]. eapply Q_bounded_All_succ. exact FRESH.
Qed.

Lemma subst_frm_cons_parameter (s : subst L_arith) (x : ivar) (x' : ivar) (p : frm L_arith) (t : trm L_arith)
  (FRESH : is_free_in_frm x' (subst_frm s p) = false)
  : subst_frm (one_subst x' t) (subst_frm (cons_subst x (Var_trm x') s) p) = subst_frm (cons_subst x t s) p.
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  unfold subst_compose. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. repeat rewrite cons_subst_same. rewrite subst_trm_Var, one_subst_same. reflexivity.
  - repeat rewrite cons_subst_other by exact NE.
    rewrite <- frm_is_fresh_in_subst_iff in FRESH. unfold frm_is_fresh_in_subst, compose in FRESH. rewrite forallb_forall in FRESH.
    assert (IN : In z (fvs_frm p)) by now rewrite fv_is_free_in_frm.
    obtain FRESH' with IN by FRESH. rewrite negb_true_iff in FRESH'.
    unfold one_subst. rewrite subst_trm_not_free by exact FRESH'. eapply subst_nil_trm. intros z' FREE'. reflexivity.
Qed.

Lemma bounded_All_parameter_subst (s : subst L_arith) (x : ivar) (x' : ivar) (p : frm L_arith) (t : trm L_arith)
  (NE : x <> x')
  (FRESH : is_free_in_frm x' p = false)
  (FRESH' : is_free_in_trm x t = false)
  : subst_frm s (bounded_All x t p) = subst_frm (cons_subst x' (subst_trm s t) s) (bounded_All x (Var_trm x') p).
Proof.
  rewrite <- subst_frm_compat_alpha_equiv with (p := subst_frm (one_subst x' t) (bounded_All x (Var_trm x') p)).
  - rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
    unfold subst_compose, one_subst. destruct (Nat.eq_dec z x') as [EQ | NE'].
    + subst z. repeat rewrite cons_subst_same. reflexivity.
    + repeat rewrite cons_subst_other by exact NE'. reflexivity.
  - eapply PeanoArith2._bounded_All_subst_parameter; [congruence | exact FRESH' | exact FRESH].
Qed.

Lemma bounded_All_instance_subst (s : subst L_arith) (x : ivar) (x' : ivar) (p : frm L_arith) (t : trm L_arith)
  (FRESH : is_free_in_frm x' p = false)
  : subst_frm (cons_subst x' t s) (subst_frm (one_subst x (Var_trm x')) p) = subst_frm (cons_subst x t s) p.
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  unfold subst_compose, one_subst. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. repeat rewrite cons_subst_same. rewrite subst_trm_Var, cons_subst_same. reflexivity.
  - repeat rewrite cons_subst_other by exact NE. unfold nil_subst. rewrite subst_trm_Var.
    rewrite cons_subst_other; [reflexivity | ]. intros EQ. subst z. rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma bounded_All_succ_subst (s : subst L_arith) (x : ivar) (x' : ivar) (p : frm L_arith) (t : trm L_arith)
  (NE : x <> x')
  (FRESH : is_free_in_frm x' p = false)
  : subst_frm (cons_subst x' t s) (bounded_All x (Succ (Var_trm x')) p) = subst_frm (cons_subst x' (Succ t) s) (bounded_All x (Var_trm x') p).
Proof.
  rewrite bounded_All_parameter_subst with (x' := x'); [ | exact NE | exact FRESH | ].
  - rewrite subst_trm_Succ, subst_trm_Var, cons_subst_same.
    eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
    destruct (Nat.eq_dec z x') as [EQ | NE'].
    + subst z. repeat rewrite cons_subst_same. reflexivity.
    + repeat rewrite cons_subst_other by exact NE'. reflexivity.
  - rewrite is_free_in_trm_Succ, is_free_in_trm_Var, Nat.eqb_neq. congruence.
Qed.

Section BOUNDED_COMPLETENESS.

Context (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (x' : ivar) (p : frm L_arith).
Context (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z)).

Definition bounded_quotation_program : MuRec (S n) :=
  quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x' (V.head xs) (env (V.tail xs))) (bounded_All x (Var_trm x') p) (isPR_witness_env n env x' PR).

Definition bounded_completeness_at (s : subst L_arith) (ins : list (trm L_arith)) (t : trm L_arith) : frm L_arith :=
  Imp_frm (subst_frm (cons_subst x' t s) (bounded_All x (Var_trm x') p)) (quoted_provable_at bounded_quotation_program (t :: ins)).

Lemma bounded_completeness_instantiate (s : subst L_arith) (ins : list (trm L_arith)) (z : ivar) (t : trm L_arith)
  (LEN : length ins = n)
  (FRESH : is_free_in_frm z (subst_frm s (bounded_All x (Var_trm x') p)) = false)
  (FRESH' : forall t' : trm L_arith, In t' ins -> is_free_in_trm z t' = false)
  : subst_frm (one_subst z t) (bounded_completeness_at s ins (Var_trm z)) = bounded_completeness_at s ins t.
Proof.
  unfold bounded_completeness_at. rewrite subst_frm_Imp, subst_frm_cons_parameter by exact FRESH.
  rewrite quoted_provable_at_subst by now simpl; rewrite LEN. simpl map.
  rewrite subst_trm_Var, one_subst_same, map_one_subst_fresh by exact FRESH'. reflexivity.
Qed.

Lemma PA_bounded_completeness_induction (ps : list (frm L_arith)) (s : subst L_arith) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (BASE : PA_context ps ⊢ bounded_completeness_at s ins Zero)
  (STEP : forall z : ivar, PA_context (bounded_completeness_at s ins (Var_trm z) :: ps) ⊢ bounded_completeness_at s ins (Succ (Var_trm z)))
  : PA_context ps ⊢ bounded_completeness_at s ins t.
Proof.
  set (z := S (max (PA_context_last ps) (max (last_ivar_frm (subst_frm s (bounded_All x (Var_trm x') p))) (maxs (map last_ivar_trm ins))))).
  assert (INST : forall t' : trm L_arith, subst_frm (one_subst z t') (bounded_completeness_at s ins (Var_trm z)) = bounded_completeness_at s ins t').
  { intros t'. eapply bounded_completeness_instantiate; [exact LEN | | ].
    - eapply last_ivar_frm_gt. unfold z. lia.
    - eapply program_terms_fresh. unfold z. lia.
  }
  rewrite <- INST with (t' := t). eapply PA_induction_at.
  - eapply PA_context_extends.
  - eapply PA_context_fresh. unfold z. lia.
  - rewrite INST. exact BASE.
  - rewrite INST. eapply STEP.
Qed.

Context (NE : x <> x') (FRESH : is_free_in_frm x' p = false).
Context (COMPLETE : quotation_complete false p).

Lemma PA_bounded_completeness_zero (ps : list (frm L_arith)) (s : subst L_arith) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ bounded_completeness_at s ins Zero.
Proof.
  unfold bounded_completeness_at. eapply ImplicationI.
  eapply PA_quoted_provable_intro with (ps := subst_frm (cons_subst x' Zero s) (bounded_All x (Var_trm x') p) :: ps); [now rewrite length_cons, LEN | ]. intros c.
  eapply PA_quoted_Q_theorem_exists with (p := bounded_All x Zero p) (PR := PR) (ins := ins); [exact LEN | eapply Q_bounded_All_zero | ].
  eapply PA_bounded_quotation_zero; [exact LEN | exact NE | exact FRESH | eapply proves_insert_hyp].
Qed.

Lemma PA_bounded_completeness_succ (ps : list (frm L_arith)) (s : subst L_arith) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (VALUES : forall z : ivar, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR z))) ins (s z))
  (IND : PA_context ps ⊢ bounded_completeness_at s ins t)
  : PA_context ps ⊢ bounded_completeness_at s ins (Succ t).
Proof.
  unfold bounded_completeness_at at 1. eapply ImplicationI.
  set (ps' := subst_frm (cons_subst x' (Succ t) s) (bounded_All x (Var_trm x') p) :: ps).
  change (PA_context ps' ⊢ quoted_provable_at bounded_quotation_program (Succ t :: ins)).
  assert (LEN' : length (t :: ins) = S n) by now simpl; rewrite LEN.
  assert (PRE : PA_context ps' ⊢ subst_frm (cons_subst x' t s) (bounded_All x (Var_trm x') p)).
  { pose proof (Q_bounded_All_predecessor x (Var_trm x') p) as RULE.
    assert (RULE' : FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst x' t s) (Imp_frm (bounded_All x (Succ (Var_trm x')) p) (bounded_All x (Var_trm x') p))).
    { eapply PA_substitutivity. eapply PA_from_Q. exact RULE. }
    rewrite subst_frm_Imp, bounded_All_succ_subst in RULE' by assumption.
    eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply extend_proves; [eapply PA_context_extends | exact RULE'].
  }
  assert (BODY : PA_context ps' ⊢ subst_frm (cons_subst x t s) p).
  { assert (FRESH' : is_free_in_trm x (@Var_trm L_arith x') = false).
    { rewrite is_free_in_trm_Var, Nat.eqb_neq. congruence. }
    pose proof (Q_bounded_All_last x (Var_trm x') p FRESH') as RULE.
    assert (RULE' : FolTheory.ofTheory PA_rec ⊢ subst_frm (cons_subst x' t s) (Imp_frm (bounded_All x (Succ (Var_trm x')) p) (subst_frm (one_subst x (Var_trm x')) p))).
    { eapply PA_substitutivity. eapply PA_from_Q. exact RULE. }
    rewrite subst_frm_Imp, bounded_All_succ_subst, bounded_All_instance_subst in RULE' by assumption.
    eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply extend_proves; [eapply PA_context_extends | exact RULE'].
  }
  assert (PRE_PROOF : PA_context ps' ⊢ quoted_provable_at bounded_quotation_program (t :: ins)).
  { eapply ImplicationE; [ | exact PRE]. eapply proves_insert. exact IND. }
  assert (BODY_PROOF : PA_context ps' ⊢ quoted_provable_at (quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x' (V.head xs) (env (V.tail xs))) (subst_frm (one_subst x (Var_trm x')) p) (isPR_witness_env n env x' PR)) (t :: ins)).
  { rewrite quoted_formula_witness_rename_program by exact FRESH.
    eapply PA_quoted_provable_intro; [exact LEN' | ]. intros c.
    eapply COMPLETE with (s := cons_subst x t s); [exact LEN' | | | eapply proves_insert_hyp].
    - intros z. eapply PA_witness_env_values; [exact LEN | ]. intros z'. do 2 eapply proves_insert. exact (VALUES z').
    - eapply proves_insert. exact BODY.
  }
  assert (SUCC_PROOF : PA_context ps' ⊢ quoted_provable_at (quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x' (V.head xs) (env (V.tail xs))) (bounded_All x (Succ (Var_trm x')) p) (isPR_witness_env n env x' PR)) (t :: ins)).
  { eapply PA_quoted_provable_apply2 with (p := bounded_All x (Var_trm x') p) (p' := subst_frm (one_subst x (Var_trm x')) p); [exact LEN' | | exact PRE_PROOF | exact BODY_PROOF].
    eapply PA_quoted_bounded_All_succ; [exact LEN' | ]. rewrite is_free_in_trm_Var, Nat.eqb_neq. congruence.
  }
  eapply PA_quoted_provable_intro; [now rewrite length_cons, LEN | ]. intros c.
  eapply PA_quoted_provable_elim with (p := quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x' (V.head xs) (env (V.tail xs))) (bounded_All x (Succ (Var_trm x')) p) (isPR_witness_env n env x' PR)) (ins := t :: ins); [exact LEN' | | ].
  - eapply proves_insert. exact SUCC_PROOF.
  - eapply PA_bounded_quotation_succ; [exact LEN | exact NE | exact FRESH | eapply proves_insert_hyp].
Qed.

Theorem PA_bounded_completeness (ps : list (frm L_arith)) (s : subst L_arith) (ins : list (trm L_arith)) (t : trm L_arith)
  (LEN : length ins = n)
  (VALUES : forall z : ivar, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR z))) ins (s z))
  : PA_context ps ⊢ bounded_completeness_at s ins t.
Proof.
  eapply PA_bounded_completeness_induction; [exact LEN | | ].
  - eapply PA_bounded_completeness_zero. exact LEN.
  - intros z. eapply PA_bounded_completeness_succ; [exact LEN | | eapply proves_insert_hyp].
    intros z'. eapply proves_insert. exact (VALUES z').
Qed.

End BOUNDED_COMPLETENESS.

Theorem PA_quotation_complete_bounded_variable (x : ivar) (x' : ivar) (p : frm L_arith)
  (NE : x <> x')
  (FRESH : is_free_in_frm x' p = false)
  (COMPLETE : quotation_complete false p)
  : quotation_complete false (bounded_All x (Var_trm x') p).
Proof.
  intros n env PR ps ins s c LEN VALUES TRUE QUOTE.
  assert (PROVE : PA_context ps ⊢ bounded_completeness_at n env x x' p PR s ins (s x')).
  { eapply PA_bounded_completeness; [exact NE | exact FRESH | exact COMPLETE | exact LEN | exact VALUES]. }
  unfold bounded_completeness_at in PROVE.
  assert (SAME : subst_frm (cons_subst x' (s x') s) (bounded_All x (Var_trm x') p) = subst_frm s (bounded_All x (Var_trm x') p)).
  { eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. destruct (Nat.eq_dec z x') as [EQ | NE'].
    - subst z. rewrite cons_subst_same. reflexivity.
    - rewrite cons_subst_other by exact NE'. reflexivity.
  }
  rewrite SAME in PROVE. eapply PA_quoted_provable_elim with (p := bounded_quotation_program n env x x' p PR) (ins := s x' :: ins).
  - simpl. now rewrite LEN.
  - eapply ImplicationE; [exact PROVE | exact TRUE].
  - unfold bounded_quotation_program. eapply PA_quoted_formula_witness; [exact LEN | exact (VALUES x') | exact QUOTE].
Qed.

Theorem PA_quotation_complete_bounded_All (x : ivar) (t : trm L_arith) (p : frm L_arith)
  (NOT_FREE : is_free_in_trm x t = false)
  (COMPLETE : quotation_complete false p)
  : quotation_complete false (bounded_All x t p).
Proof.
  intros n env PR ps ins s c LEN VALUES TRUE QUOTE.
  set (x' := S (max x (max (last_ivar_trm t) (last_ivar_frm p)))).
  assert (NE : x <> x') by now unfold x'; lia.
  assert (FRESH : is_free_in_frm x' p = false).
  { eapply last_ivar_frm_gt. unfold x'. lia. }
  assert (FRESH' : is_free_in_trm x' t = false).
  { eapply last_ivar_trm_gt. unfold x'. lia. }
  assert (FRESH'' : is_free_in_frm x' (bounded_All x t p) = false).
  { eapply PeanoArith2._bounded_All_not_free; [exact FRESH' | exact FRESH]. }
  set (u := subst_trm s t).
  set (env' := fun xs : Vector.t nat (S n) => upd_env (STRUCTURE := N_structure) x' (V.head xs) (env (V.tail xs))).
  set (PR' := isPR_witness_env n env x' PR).
  set (s' := cons_subst x' u s).
  assert (LEN' : length (u :: ins) = S n) by now simpl; rewrite LEN.
  assert (VALUES' : forall z : ivar, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR' z))) (u :: ins) (s' z)).
  { intros z. unfold PR', s'. eapply PA_witness_env_values; [exact LEN | exact VALUES]. }
  assert (QUOTE' : PA_context ps ⊢ program_at (quoted_formula_program (S n) env' (bounded_All x t p) PR') (u :: ins) c).
  { unfold env', PR'. rewrite quoted_formula_witness_program by exact FRESH''.
    eapply PA_quoted_formula_shift; [exact LEN | exact QUOTE].
  }
  assert (BOUND : PA_context ps ⊢ quoted_provable_at (quoted_formula_program (S n) env' (bounded_All x (Var_trm x') p) PR') (u :: ins)).
  { eapply PA_quoted_provable_intro; [exact LEN' | ]. intros c'.
    eapply PA_quotation_complete_bounded_variable with (s := s'); [exact NE | exact FRESH | exact COMPLETE | exact LEN' | | | eapply proves_insert_hyp].
    - intros z. eapply proves_insert. exact (VALUES' z).
    - unfold s', u. simpl formula_polarity. rewrite <- bounded_All_parameter_subst with (s := s) (x := x) (x' := x') (p := p) (t := t) by assumption. eapply proves_insert. exact TRUE.
  }
  assert (EQUAL : PA_context ps ⊢ quoted_provable_at (quoted_formula_program (S n) env' (Eqn_frm t (Var_trm x')) PR') (u :: ins)).
  { eapply PA_quoted_provable_intro; [exact LEN' | ]. intros c'.
    eapply PA_quotation_complete_atom with (eq := true) (t := t) (t' := Var_trm x') (neg := false) (s := s'); [exact LEN' | | | eapply proves_insert_hyp].
    - intros z. eapply proves_insert. exact (VALUES' z).
    - unfold s'. simpl formula_polarity. simpl binary_atom. rewrite subst_frm_Eqn, subst_trm_Var, cons_subst_same, subst_trm_not_free by exact FRESH'. eapply EquationI.
  }
  eapply PA_quoted_provable_elim with (p := quoted_formula_program (S n) env' (bounded_All x t p) PR') (ins := u :: ins); [exact LEN' | | exact QUOTE'].
  eapply PA_quoted_provable_apply2 with (p := Eqn_frm t (Var_trm x')) (p' := bounded_All x (Var_trm x') p); [exact LEN' | | exact EQUAL | exact BOUND].
  eapply PA_quoted_Q_theorem; [exact LEN' | ]. eapply Q_bounded_All_congruence; [exact NE | exact NOT_FREE | exact FRESH].
Qed.

Theorem PA_Delta0_quotation_complete (p : frm L_arith)
  (DELTA0 : Delta0 p)
  : forall neg : bool, quotation_complete neg p.
Proof.
  induction DELTA0 as [R ts | t t' | p DELTA0 IH | p p' DELTA0 IH DELTA0' IH' | x t p NOT_FREE DELTA0 IH]; intros neg.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. eapply PA_quotation_complete_atom with (eq := false).
  - eapply PA_quotation_complete_atom with (eq := true).
  - eapply PA_quotation_complete_neg. exact IH.
  - eapply PA_quotation_complete_imp; [exact IH | exact IH'].
  - destruct neg.
    + eapply PA_quotation_complete_not_All. eapply PA_quotation_complete_imp.
      * intros neg. eapply PA_quotation_complete_atom with (eq := false).
      * exact IH.
    + eapply PA_quotation_complete_bounded_All; [exact NOT_FREE | eapply IH].
Qed.

(** ** Derivability conditions *)

(** The positive existential closure of bounded formulae is a syntactic
    Sigma1 fragment. Internal completeness below follows its constructors
    and uses the actual quotation and proof-checking programs. *)
Inductive Sigma1 : frm L_arith -> Prop :=
  | Sigma1_Delta0 (p : frm L_arith)
    (DELTA0 : Delta0 p)
    : Sigma1 p
  | Sigma1_Exs (y : ivar) (p : frm L_arith)
    (SIGMA1 : Sigma1 p)
    : Sigma1 (Exs_frm y p)
  | Sigma1_Con (p : frm L_arith) (p' : frm L_arith)
    (SIGMA1 : Sigma1 p)
    (SIGMA1' : Sigma1 p')
    : Sigma1 (Con_frm p p')
  | Sigma1_Dis (p : frm L_arith) (p' : frm L_arith)
    (SIGMA1 : Sigma1 p)
    (SIGMA1' : Sigma1 p')
    : Sigma1 (Dis_frm p p').

Lemma Sigma1_subst (s : subst L_arith) (p : frm L_arith)
  (SIGMA1 : Sigma1 p)
  : Sigma1 (subst_frm s p).
Proof.
  revert s. induction SIGMA1 as [p DELTA0 | y p SIGMA1 IH | p p' SIGMA1 IH SIGMA1' IH' | p p' SIGMA1 IH SIGMA1' IH']; intros s.
  - eapply Sigma1_Delta0. eapply Delta0_subst. exact DELTA0.
  - rewrite exs_subst. eapply Sigma1_Exs. eapply IH.
  - change (Sigma1 (Con_frm (subst_frm s p) (subst_frm s p'))).
    eapply Sigma1_Con; [eapply IH | eapply IH'].
  - change (Sigma1 (Dis_frm (subst_frm s p) (subst_frm s p'))).
    eapply Sigma1_Dis; [eapply IH | eapply IH'].
Qed.

Corollary Delta0_repr_matrix (k : nat) (p : MuRec k)
  : Delta0 (Con_frm (cert_frm p) (unique_frm p)).
Proof.
  eapply Delta0_Con; [eapply Delta0_cert_frm | eapply Delta0_unique_frm].
Qed.

Corollary Sigma1_repr_frm (k : nat) (p : MuRec k)
  : Sigma1 (repr_frm p).
Proof.
  unfold repr_frm. eapply Sigma1_Exs. eapply Sigma1_Delta0. eapply Delta0_repr_matrix.
Qed.

Lemma Sigma1_Prf_frm (T : FolTheory.Theory L_arith) (A : axiomatization T)
  : Sigma1 (Prf_frm A).
Proof.
  unfold Prf_frm. destruct (isPR2_prf_check (ax_check A) (ax_check_isPR A)) as [prog SPEC].
  eapply Sigma1_subst. eapply Sigma1_repr_frm.
Qed.

Corollary Sigma1_Prov_frm (T : FolTheory.Theory L_arith) (A : axiomatization T)
  : Sigma1 (Prov_frm A).
Proof.
  unfold Prov_frm. eapply Sigma1_Exs. eapply Sigma1_Prf_frm.
Qed.

Corollary Sigma1_Prov_at (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith)
  : Sigma1 (Prov_at (Prov_frm A) p).
Proof.
  unfold Prov_at. eapply Sigma1_subst. eapply Sigma1_Prov_frm.
Qed.

(** Proof witnesses remain object-language terms throughout the two
    existential eliminations. Only the fixed implication formula is quoted
    by a numeralwise representation theorem. *)
Theorem PA_rec_Prov_frm_D2 (T : FolTheory.Theory L_arith) (A : axiomatization T) (p : frm L_arith) (p' : frm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Prov_at (Prov_frm A) (Imp_frm p p')) (Imp_frm (Prov_at (Prov_frm A) p) (Prov_at (Prov_frm A) p')).
Proof.
  do 2 eapply ImplicationI.
  change (PA_context [Prov_at (Prov_frm A) p; Prov_at (Prov_frm A) (Imp_frm p p')] ⊢ Prov_at (Prov_frm A) p').
  eapply PA_Prov_at_case with (p := Imp_frm p p').
  - eapply proves_insert. eapply proves_insert_hyp.
  - intros q. eapply PA_Prov_at_case with (p := p).
    + eapply proves_insert. eapply proves_insert_hyp.
    + intros q'. eapply PA_program_total_case with (p := isPR_program isPR2_mp_code) (ins := [q; q']); [reflexivity | ].
      intros q''. eapply PA_Prov_at_intro with (q := q'').
      eapply PA_prf_MP with (q := q) (q' := q') (imp := numeral (code_frm (Imp_frm p p'))).
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_program_numeral with (xs := VCons 1 (code_frm p) (VCons 0 (code_frm p') VNil)).
        unfold node2_program. eapply fromPrimRec_good. eapply isPR_program_spec.
      * eapply proves_insert_hyp.
Qed.

Lemma PA_quotation_complete_Prov_at (p : frm L_arith)
  (CLOSED : forall x : ivar, is_free_in_frm x p = false)
  (COMPLETE : quotation_complete false p)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm p (Prov_at (Prov_frm PA_axiomatization) p).
Proof.
  set (p' := subst_frm (fun _ : ivar => Zero) p).
  assert (ALPHA : p' ≡ p).
  { unfold p'. eapply subst_closed_alpha. exact CLOSED. }
  eapply ImplicationI. change (PA_context [p] ⊢ Prov_at (Prov_frm PA_axiomatization) p).
  eapply ImplicationE with (A := Prov_at (Prov_frm PA_axiomatization) p').
  - eapply ImplicationE with (A := Prov_at (Prov_frm PA_axiomatization) (Imp_frm p' p)).
    + eapply proves_insert. eapply PA_rec_Prov_frm_D2.
    + eapply proves_insert. eapply PA_from_Q. unfold Prov_at. eapply Prov_true. eapply Imp_alpha. exact ALPHA.
  - unfold Prov_at. eapply PA_closed_proof_exists_Prov.
    eapply COMPLETE with (n := 0) (env := fun _ : Vector.t nat 0 => fun _ : ivar => 0) (PR := fun _ : ivar => isPR_const 0 0) (ins := []) (s := fun _ : ivar => Zero); [reflexivity | | | ].
    + intros x. eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply proves_alpha_proves with (p := p); [eapply proves_insert_hyp | ]. symmetry. exact ALPHA.
    + unfold quoted_formula_program. eapply PA_program_numeral with (xs := VNil). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Theorem PA_rec_Sigma1_quotation_complete (p : frm L_arith)
  (SIGMA1 : Sigma1 p)
  : quotation_complete false p.
Proof.
  induction SIGMA1 as [p DELTA0 | x p SIGMA1 IH | p p' SIGMA1 IH SIGMA1' IH' | p p' SIGMA1 IH SIGMA1' IH'].
  - eapply PA_Delta0_quotation_complete. exact DELTA0.
  - eapply PA_quotation_complete_exs. exact IH.
  - eapply PA_quotation_complete_con; [exact IH | exact IH'].
  - eapply PA_quotation_complete_dis; [exact IH | exact IH'].
Qed.

Corollary PA_rec_Sigma1_complete (p : frm L_arith)
  (SIGMA1 : Sigma1 p)
  (CLOSED : forall x : ivar, is_free_in_frm x p = false)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm p (Prov_at (Prov_frm PA_axiomatization) p).
Proof.
  eapply PA_quotation_complete_Prov_at; [exact CLOSED | ]. eapply PA_rec_Sigma1_quotation_complete. exact SIGMA1.
Qed.

Corollary PA_rec_Prov_frm_D3 (p : frm L_arith)
  : FolTheory.ofTheory PA_rec ⊢ Imp_frm (Prov_at (Prov_frm PA_axiomatization) p) (Prov_at (Prov_frm PA_axiomatization) (Prov_at (Prov_frm PA_axiomatization) p)).
Proof.
  eapply PA_rec_Sigma1_complete; [eapply Sigma1_Prov_at | ]. intros x. eapply Prov_at_closed. eapply Prov_frm_free.
Qed.

Corollary PA_rec_Prov_frm_HBL
  : derivability_conditions PA_rec (Prov_frm PA_axiomatization).
Proof.
  eapply Prov_frm_HBL; [exact Q_subseteq_PA_rec | eapply PA_rec_Prov_frm_D2 | eapply PA_rec_Prov_frm_D3].
Qed.

Corollary Godel2_PA_rec
  (CONSISTENT : FolTheory.consistent PA_rec)
  : FolTheory.ofTheory PA_rec ⊬ Consis_frm (Prov_frm PA_axiomatization).
Proof.
  eapply Godel2; [exact Q_subseteq_PA_rec | eapply PA_rec_Prov_frm_D2 | eapply PA_rec_Prov_frm_D3 | exact CONSISTENT].
Qed.
