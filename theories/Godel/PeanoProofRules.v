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
Require Import PnV.Godel.PeanoArith2.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoSubstitutionChecking.
Require Import PnV.Godel.PeanoSyntaxChecking.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

(** ** Substitution traces *)

#[local] Opaque program_at.

(** A fragment is valid against every trace containing it. Both the
    fragment and the containing trace are internal list codes. *)
Definition trace_fragment_template : frm L_arith :=
  All_frm 1 (Imp_frm (list_subset_at (Var_trm 0) (Var_trm 1)) (program_at trace_loop_program [Var_trm 0; Var_trm 1] Zero)).

Definition trace_fragment_at (es : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [es]) trace_fragment_template.

Lemma trace_fragment_template_free (z : ivar)
  (FREE : is_free_in_frm z trace_fragment_template = true)
  : z < 1.
Proof.
  destruct (lt_dec z 1) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z trace_fragment_template = false).
  { unfold trace_fragment_template. destruct (Nat.eq_dec z 1) as [EQ | NE].
    - subst z. rewrite is_free_in_frm_unfold, Nat.eqb_refl, andb_false_r. reflexivity.
    - rewrite is_free_in_frm_unfold with (p := All_frm _ _), is_free_in_frm_unfold with (p := Imp_frm _ _).
      assert (SUB : is_free_in_frm z (list_subset_at (Var_trm 0) (Var_trm 1)) = false).
      { unfold list_subset_at, list_pointwise_at. eapply list_template_fresh.
        - intros x FREE'. obtain LT with FREE' by list_pointwise_template_free. simpl. lia.
        - repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
      }
      rewrite SUB, program_at_fresh; [reflexivity | reflexivity | | reflexivity].
      repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary trace_fragment_at_subst (s : subst L_arith) (es : trm L_arith)
  : subst_frm s (trace_fragment_at es) = trace_fragment_at (subst_trm s es).
Proof.
  unfold trace_fragment_at. rewrite subst_list_template by eapply trace_fragment_template_free. reflexivity.
Qed.

Lemma PA_trace_fragment_transport (ps : list (frm L_arith)) (tr : trm L_arith) (tr' : trm L_arith)
  (EQ : PA_context ps ⊢ Eqn_frm tr tr')
  (VALID : PA_context ps ⊢ trace_fragment_at tr)
  : PA_context ps ⊢ trace_fragment_at tr'.
Proof.
  assert (INST : forall t : trm L_arith, trace_fragment_at t = subst_frm (one_subst 0 t) trace_fragment_template).
  { intros t. unfold trace_fragment_at. eapply equiv_subst_in_frm_implies_subst_frm_same. intros [ | z] FREE; [reflexivity | ].
    obtain LT with FREE by trace_fragment_template_free. lia.
  }
  rewrite INST. eapply EquationE with (t1 := tr); [exact EQ | ]. rewrite <- INST. exact VALID.
Qed.

Corollary trace_fragment_instantiate (es : trm L_arith) (tr : trm L_arith)
  : subst_frm (cons_subst 1 tr (list_subst [es])) (Imp_frm (list_subset_at (Var_trm 0) (Var_trm 1)) (program_at trace_loop_program [Var_trm 0; Var_trm 1] Zero)) = Imp_frm (list_subset_at es tr) (program_at trace_loop_program [es; tr] Zero).
Proof.
  rewrite subst_frm_Imp, list_subset_at_subst, program_at_subst by reflexivity. reflexivity.
Qed.

Lemma PA_trace_fragment_intro (ps : list (frm L_arith)) (es : trm L_arith)
  (CHECK : forall tr : trm L_arith, PA_context (list_subset_at es tr :: ps) ⊢ program_at trace_loop_program [es; tr] Zero)
  : PA_context ps ⊢ trace_fragment_at es.
Proof.
  unfold trace_fragment_at, trace_fragment_template. eapply PA_All_subst_intro. intros tr.
  rewrite trace_fragment_instantiate. eapply ImplicationI. exact (CHECK tr).
Qed.

Lemma PA_trace_fragment_elim (ps : list (frm L_arith)) (es : trm L_arith) (tr : trm L_arith)
  (VALID : PA_context ps ⊢ trace_fragment_at es)
  (SUB : PA_context ps ⊢ list_subset_at es tr)
  : PA_context ps ⊢ program_at trace_loop_program [es; tr] Zero.
Proof.
  eapply ImplicationE; [ | exact SUB]. rewrite <- trace_fragment_instantiate. eapply for_All_subst_E. exact VALID.
Qed.

Corollary PA_trace_fragment_nil (ps : list (frm L_arith))
  : PA_context ps ⊢ trace_fragment_at Zero.
Proof.
  eapply PA_trace_fragment_intro. intros tr. eapply PA_trace_loop_nil.
Qed.

Lemma PA_trace_fragment_cons (ps : list (frm L_arith)) (e : trm L_arith) (es : trm L_arith) (es' : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; es] es')
  (VALID : PA_context ps ⊢ trace_fragment_at es)
  (CHECK : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall tr : trm L_arith, PA_context ps' ⊢ list_subset_at es tr -> PA_context ps' ⊢ program_at entry_check_program [tr; e] (Succ Zero))
  : PA_context ps ⊢ trace_fragment_at es'.
Proof.
  eapply PA_trace_fragment_intro. intros tr.
  assert (SUB : PA_context (list_subset_at es' tr :: ps) ⊢ list_subset_at es tr).
  { eapply PA_list_subset_tail with (x := e) (c' := es'); [ | eapply proves_insert_hyp]. eapply proves_insert. exact CONS. }
  eapply PA_trace_loop_cons with (e := e) (es := es).
  - eapply proves_insert. exact CONS.
  - eapply CHECK; [ | exact SUB]. intros p IN. simpl. rewrite E.in_insert_iff. now right.
  - eapply PA_trace_fragment_elim; [ | exact SUB]. eapply proves_insert. exact VALID.
Qed.

Lemma PA_trace_fragment_app (ps : list (frm L_arith)) (es : trm L_arith) (es' : trm L_arith) (out : trm L_arith)
  (APP : PA_context ps ⊢ program_at list_app_program [es; es'] out)
  (VALID : PA_context ps ⊢ trace_fragment_at es)
  (VALID' : PA_context ps ⊢ trace_fragment_at es')
  : PA_context ps ⊢ trace_fragment_at out.
Proof.
  eapply PA_trace_fragment_intro. intros tr.
  eapply PA_list_exists_loop_app with (ins := [tr]) (c := es) (c' := es'); [reflexivity | | | ].
  - eapply proves_insert. exact APP.
  - eapply PA_trace_fragment_elim.
    + eapply proves_insert. exact VALID.
    + eapply PA_list_subset_trans with (c' := out); [ | eapply proves_insert_hyp].
      eapply PA_list_subset_app_l with (c' := es'). eapply proves_insert. exact APP.
  - eapply PA_trace_fragment_elim.
    + eapply proves_insert. exact VALID'.
    + eapply PA_list_subset_trans with (c' := out); [ | eapply proves_insert_hyp].
      eapply PA_list_subset_app_r with (c := es). eapply proves_insert. exact APP.
Qed.

Lemma PA_trace_fragment_check (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tr : trm L_arith)
  (VALID : PA_context ps ⊢ trace_fragment_at tr)
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c; r] (Succ Zero))
  : PA_context ps ⊢ program_at subst_check_program [sigma; c; r; tr] (Succ Zero).
Proof.
  eapply PA_subst_check_intro; [ | exact ENTRY]. eapply PA_trace_check_intro.
  eapply PA_trace_fragment_elim; [exact VALID | eapply PA_list_subset_refl].
Qed.

(** Each entry is checked against any complete trace containing the fragment.
    This permits the existing concatenation of child traces without replacing
    the checker or assuming that a numerical computation has terminated. *)
Definition trace_entries_valid (ps : list (frm L_arith)) (es : list (trm L_arith)) : Prop :=
  forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall tr : trm L_arith, (forall e : trm L_arith, In e es -> PA_context ps' ⊢ program_at list_memb_program [e; tr] (Succ Zero)) -> forall e : trm L_arith, In e es -> PA_context ps' ⊢ program_at entry_check_program [tr; e] (Succ Zero).

Variant substitution_certificate (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (es : list (trm L_arith)) : Prop :=
  | substitution_certificate_intro (d : trm L_arith) (e : trm L_arith)
    (PAIR : PA_context ps ⊢ program_at pair_program [c; r] d)
    (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
    (IN : In e es)
    (VALID : trace_entries_valid ps es)
    : substitution_certificate ps sigma c r es.

Lemma trace_entries_valid_extends (ps : list (frm L_arith)) (ps' : list (frm L_arith)) (es : list (trm L_arith))
  (EXTENDS : PA_context ps \subseteq PA_context ps')
  (VALID : trace_entries_valid ps es)
  : trace_entries_valid ps' es.
Proof.
  intros ps'' EXTENDS' tr SUB e IN. eapply VALID; [ | exact SUB | exact IN].
  intros p HYP. eapply EXTENDS'. eapply EXTENDS. exact HYP.
Qed.

Lemma PA_trace_entry_intro (ps : list (frm L_arith)) (n : nat) (sigma : Vector.t nat n -> nat) (c : nat) (f : Vector.t nat n -> nat) (PR_sigma : isPR n sigma) (PR : isPR n f) (ins : list (trm L_arith)) (sigma' : trm L_arith) (r : trm L_arith) (d : trm L_arith) (e : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins r)
  (PAIR : PA_context ps ⊢ program_at pair_program [numeral c; r] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma'; d] e)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trace_entry n sigma c f PR_sigma PR))) ins e.
Proof.
  unfold isPR_trace_entry. eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := sigma') (t' := d); [exact LEN | exact SIGMA | | exact PAIR'].
  eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := numeral c) (t' := r); [exact LEN | | exact VALUE | exact PAIR].
  eapply PA_program_const_value. exact LEN.
Qed.

Lemma substitution_certificate_extends (ps : list (frm L_arith)) (ps' : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (es : list (trm L_arith))
  (EXTENDS : PA_context ps \subseteq PA_context ps')
  (CERT : substitution_certificate ps sigma c r es)
  : substitution_certificate ps' sigma c r es.
Proof.
  destruct CERT as [d e PAIR PAIR' IN VALID]. eapply substitution_certificate_intro with (d := d) (e := e); [ | | exact IN | ].
  - eapply extend_proves; [exact EXTENDS | exact PAIR].
  - eapply extend_proves; [exact EXTENDS | exact PAIR'].
  - eapply trace_entries_valid_extends; [exact EXTENDS | exact VALID].
Qed.

Lemma PA_substitution_certificate_entry (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (es : list (trm L_arith)) (tr : trm L_arith)
  (CERT : substitution_certificate ps sigma c r es)
  (SUB : forall e : trm L_arith, In e es -> PA_context ps ⊢ program_at list_memb_program [e; tr] (Succ Zero))
  : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c; r] (Succ Zero).
Proof.
  destruct CERT as [d e PAIR PAIR' IN VALID].
  eapply PA_has_entry_intro with (d := d) (e := e); [exact PAIR | exact PAIR' | ]. eapply SUB. exact IN.
Qed.

Lemma PA_trace_entries_fragment (ps : list (frm L_arith)) (es : list (trm L_arith)) (tr : trm L_arith)
  (VALID : trace_entries_valid ps es)
  (CODE : list_code ps es tr)
  : PA_context ps ⊢ trace_fragment_at tr.
Proof.
  eapply PA_trace_fragment_intro. intros tr'.
  assert (EXTENDS : PA_context ps \subseteq PA_context (list_subset_at tr tr' :: ps)).
  { intros p IN. simpl. rewrite E.in_insert_iff. now right. }
  eapply PA_list_forall_loop_code with (ins := [tr']) (xs := es); [reflexivity | | ].
  - eapply list_code_extends; [exact EXTENDS | exact CODE].
  - intros e IN. eapply PA_trace_predicate. eapply VALID; [exact EXTENDS | | exact IN].
    intros e' IN'. eapply PA_list_subset_elim with (c := tr); [eapply proves_insert_hyp | ].
    eapply proves_insert. eapply PA_list_memb_code; [exact CODE | exact IN'].
Qed.

Theorem PA_substitution_certificate_check (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (es : list (trm L_arith)) (tr : trm L_arith)
  (CERT : substitution_certificate ps sigma c r es)
  (CODE : list_code ps es tr)
  : PA_context ps ⊢ program_at subst_check_program [sigma; c; r; tr] (Succ Zero).
Proof.
  assert (SUB : forall e : trm L_arith, In e es -> PA_context ps ⊢ program_at list_memb_program [e; tr] (Succ Zero)).
  { intros e IN. eapply PA_list_memb_code; [exact CODE | exact IN]. }
  eapply PA_trace_fragment_check.
  - eapply PA_trace_entries_fragment with (es := es); [ | exact CODE]. destruct CERT as [d e PAIR PAIR' IN VALID]. exact VALID.
  - eapply PA_substitution_certificate_entry; [exact CERT | exact SUB].
Qed.

Lemma trace_entries_valid_app (ps : list (frm L_arith)) (es : list (trm L_arith)) (es' : list (trm L_arith))
  (VALID : trace_entries_valid ps es)
  (VALID' : trace_entries_valid ps es')
  : trace_entries_valid ps (es ++ es').
Proof.
  intros ps' EXTENDS tr SUB e IN. rewrite in_app_iff in IN. destruct IN as [IN | IN].
  - eapply VALID; [exact EXTENDS | | exact IN]. intros e' IN'. eapply SUB. eapply in_or_app. now left.
  - eapply VALID'; [exact EXTENDS | | exact IN]. intros e' IN'. eapply SUB. eapply in_or_app. now right.
Qed.

Lemma substitution_certificate_cons (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (d : trm L_arith) (e : trm L_arith) (es : list (trm L_arith))
  (PAIR : PA_context ps ⊢ program_at pair_program [c; r] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
  (VALID : trace_entries_valid ps es)
  (CHECK : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall tr : trm L_arith, (forall e' : trm L_arith, In e' es -> PA_context ps' ⊢ program_at list_memb_program [e'; tr] (Succ Zero)) -> PA_context ps' ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero))
  : substitution_certificate ps sigma c r (e :: es).
Proof.
  eapply substitution_certificate_intro with (d := d) (e := e); [exact PAIR | exact PAIR' | now left | ].
  intros ps' EXTENDS tr SUB e' IN. destruct IN as [EQ | IN].
  - subst e'. eapply PA_entry_check_intro with (d := d).
    + eapply extend_proves; [exact EXTENDS | exact PAIR].
    + eapply extend_proves; [exact EXTENDS | exact PAIR'].
    + eapply CHECK; [exact EXTENDS | ]. intros e' IN. eapply SUB. now right.
  - eapply VALID; [exact EXTENDS | | exact IN]. intros e'' IN'. eapply SUB. now right.
Qed.

Lemma PA_entry_check_unary_nodes (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (c' : trm L_arith) (r' : trm L_arith) (tag : nat)
  (KIND : tag = 2 \/ tag = 7)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [c'] c)
  (NODE' : PA_context ps ⊢ program_at (node1_program tag) [r'] r)
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c'; r'] (Succ Zero))
  : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero).
Proof.
  eapply PA_entry_check_unary with (c' := c') (r' := r') (tag := tag); [exact KIND | | | | | | exact ENTRY].
  - eapply PA_node1_tag. exact NODE.
  - eapply PA_node1_arity. exact NODE.
  - eapply PA_node1_child_zero. exact NODE.
  - eapply PA_node1_child_zero. exact NODE'.
  - eapply PA_result_shape_intro.
    + eapply PA_node1_case with (NODE := NODE'). intros cs. eapply PA_list_cons_positive. eapply proves_insert_hyp.
    + eapply PA_node1_tag. exact NODE'.
    + eapply PA_node1_arity. exact NODE'.
Qed.

Lemma PA_entry_check_binary_nodes (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (c' : trm L_arith) (r' : trm L_arith) (c'' : trm L_arith) (r'' : trm L_arith) (tag : nat)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [c'; c''] c)
  (NODE' : PA_context ps ⊢ program_at (node2_program tag) [r'; r''] r)
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c'; r'] (Succ Zero))
  (ENTRY' : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c''; r''] (Succ Zero))
  : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero).
Proof.
  eapply PA_entry_check_binary with (c' := c') (r' := r') (c'' := c'') (r'' := r'') (tag := tag); [exact KIND | | | | | | | | exact ENTRY | exact ENTRY'].
  - eapply PA_node2_tag. exact NODE.
  - eapply PA_node2_arity. exact NODE.
  - eapply PA_node2_child_zero. exact NODE.
  - eapply PA_node2_child_zero. exact NODE'.
  - eapply PA_node2_child_one. exact NODE.
  - eapply PA_node2_child_one. exact NODE'.
  - eapply PA_result_shape_intro.
    + eapply PA_node2_case with (NODE := NODE'). intros d cs. eapply PA_list_cons_positive. eapply proves_insert_hyp.
    + eapply PA_node2_tag. exact NODE'.
    + eapply PA_node2_arity. exact NODE'.
Qed.

Lemma PA_entry_check_all_nodes (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (sigma' : trm L_arith) (c : trm L_arith) (r : trm L_arith) (c' : trm L_arith) (r' : trm L_arith) (x : trm L_arith) (x' : trm L_arith) (v : trm L_arith) (d' : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 9) [x; c'] c)
  (NODE' : PA_context ps ⊢ program_at (node2_program 9) [x'; r'] r)
  (CHI : PA_context ps ⊢ program_at code_chi_program [sigma; c] x')
  (VAR : PA_context ps ⊢ program_at (node1_program 0) [x'] v)
  (UPDATE : PA_context ps ⊢ program_at pair_program [x; v] d')
  (CONS : PA_context ps ⊢ program_at list_cons_program [d'; sigma] sigma')
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma'; c'; r'] (Succ Zero))
  : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero).
Proof.
  eapply PA_entry_check_all with (sigma' := sigma') (c' := c') (r' := r') (x := x) (x' := x') (v := v) (d := d').
  - eapply PA_node2_tag. exact NODE.
  - eapply PA_node2_arity. exact NODE.
  - eapply PA_node2_child_zero. exact NODE.
  - eapply PA_node2_child_zero. exact NODE'.
  - eapply PA_node2_child_one. exact NODE.
  - eapply PA_node2_child_one. exact NODE'.
  - eapply PA_result_shape_intro.
    + eapply PA_node2_case with (NODE := NODE'). intros d cs. eapply PA_list_cons_positive. eapply proves_insert_hyp.
    + eapply PA_node2_tag. exact NODE'.
    + eapply PA_node2_arity. exact NODE'.
  - exact CHI.
  - exact VAR.
  - exact UPDATE.
  - exact CONS.
  - exact ENTRY.
Qed.

Variant substitution_trace_evidence (ps : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec n) (ins : list (trm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tr : trm L_arith) (es : list (trm L_arith)) : Prop :=
  | substitution_trace_evidence_intro
    (VALUE : PA_context ps ⊢ program_at (fromPrimRec p) ins r)
    (TRACE : PA_context ps ⊢ program_at (fromPrimRec p') ins tr)
    (LIST : list_code ps es tr)
    (CERT : substitution_certificate ps sigma c r es)
    : substitution_trace_evidence ps n p p' ins sigma c r tr es.

Lemma substitution_trace_evidence_extends (ps : list (frm L_arith)) (ps' : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec n) (ins : list (trm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tr : trm L_arith) (es : list (trm L_arith))
  (EXTENDS : PA_context ps \subseteq PA_context ps')
  (DATA : substitution_trace_evidence ps n p p' ins sigma c r tr es)
  : substitution_trace_evidence ps' n p p' ins sigma c r tr es.
Proof.
  destruct DATA as [VALUE TRACE LIST CERT]. econs.
  - eapply extend_proves; [exact EXTENDS | exact VALUE].
  - eapply extend_proves; [exact EXTENDS | exact TRACE].
  - eapply list_code_extends; [exact EXTENDS | exact LIST].
  - eapply substitution_certificate_extends; [exact EXTENDS | exact CERT].
Qed.

Definition substitution_trace_case (n : nat) (sigma_program : PrimRec n) (p : PrimRec n) (p' : PrimRec n) (c : nat) : Prop :=
  forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma : trm L_arith, forall C : frm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec sigma_program) ins sigma -> (forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall r : trm L_arith, forall tr : trm L_arith, forall es : list (trm L_arith), substitution_trace_evidence ps' n p p' ins sigma (numeral c) r tr es -> PA_context ps' ⊢ C) -> PA_context ps ⊢ C.

Lemma PA_substitution_trace_check (ps : list (frm L_arith)) (n : nat) (sigma_program : PrimRec n) (prog : PrimRec n) (prog' : PrimRec n) (c : nat) (ins : list (trm L_arith)) (sigma' : trm L_arith) (r : trm L_arith) (tr : trm L_arith)
  (CASE : substitution_trace_case n sigma_program prog prog' c)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec sigma_program) ins sigma')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec prog) ins r)
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec prog') ins tr)
  : PA_context ps ⊢ program_at subst_check_program [sigma'; numeral c; r; tr] (Succ Zero).
Proof.
  eapply CASE; [exact LEN | exact SIGMA | ].
  intros ps' EXTENDS r' tr' es [VALUE' TRACE' LIST CERT].
  eapply ImplicationE with (A := program_at subst_check_program [sigma'; numeral c; r'; tr'] (Succ Zero)).
  - eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
    intros [ | [ | [ | [ | z]]]] LT; try lia; try eapply EquationI.
    + eapply ImplicationE with (A := program_at (fromPrimRec (prog)) ins r).
      * eapply ImplicationE with (A := program_at (fromPrimRec (prog)) ins r'); [ | exact VALUE'].
        eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
      * eapply extend_proves; [exact EXTENDS | exact VALUE].
    + eapply ImplicationE with (A := program_at (fromPrimRec (prog')) ins tr).
      * eapply ImplicationE with (A := program_at (fromPrimRec (prog')) ins tr'); [ | exact TRACE'].
        eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
      * eapply extend_proves; [exact EXTENDS | exact TRACE].
  - eapply PA_substitution_certificate_check; [exact CERT | exact LIST].
Qed.

Lemma PA_substitution_trace_cons_case (ps : list (frm L_arith)) (n : nat) (sigma : Vector.t nat n -> nat) (c : nat) (f : Vector.t nat n -> nat) (fs : Vector.t nat n -> list nat) (PR_sigma : isPR n sigma) (PR : isPR n f) (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs))) (ins : list (trm L_arith)) (sigma' : trm L_arith) (r : trm L_arith) (tr : trm L_arith) (es : list (trm L_arith)) (C : frm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins r)
  (TAIL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PRS)) ins tr)
  (LIST : list_code ps es tr)
  (VALID : trace_entries_valid ps es)
  (CHECK : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall tr' : trm L_arith, (forall e : trm L_arith, In e es -> PA_context ps' ⊢ program_at list_memb_program [e; tr'] (Succ Zero)) -> PA_context ps' ⊢ program_at entry_check_program' [tr'; sigma'; numeral c; r] (Succ Zero))
  (CASE : forall ps' : list (frm L_arith), PA_context ps \subseteq PA_context ps' -> forall tr' : trm L_arith, forall es' : list (trm L_arith), substitution_trace_evidence ps' n (isPR_program PR) (isPR_program (isPR_encode_cons n (fun xs : Vector.t nat n => trace_entry (sigma xs) c (f xs)) fs (isPR_trace_entry n sigma c f PR_sigma PR) PRS)) ins sigma' (numeral c) r tr' es' -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [numeral c; r]); [reflexivity | ]. intros d.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [sigma'; d]); [reflexivity | ]. intros e.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [e; tr]); [reflexivity | ]. intros tr'.
  eapply CASE with (tr' := tr') (es' := e :: es).
  - intros p IN. do 3 right. exact IN.
  - econs.
    + do 3 eapply proves_insert. exact VALUE.
    + unfold isPR_encode_cons. eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := e) (t' := tr); [exact LEN | | | eapply proves_insert_hyp].
      * eapply PA_trace_entry_intro with (sigma' := sigma') (r := r) (d := d); [exact LEN | | | | ].
        { do 3 eapply proves_insert. exact SIGMA. }
        { do 3 eapply proves_insert. exact VALUE. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert_hyp. }
      * do 3 eapply proves_insert. exact TAIL.
    + eapply list_code_cons with (c := tr); [eapply proves_insert_hyp | ]. eapply list_code_extends; [ | exact LIST]. intros p IN. do 3 right. exact IN.
    + eapply substitution_certificate_cons with (d := d).
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply trace_entries_valid_extends; [ | exact VALID]. intros p IN. do 3 right. exact IN.
      * intros ps' EXTENDS tr'' SUB. eapply CHECK; [ | exact SUB]. intros p IN. eapply EXTENDS. do 3 right. exact IN.
Qed.

Lemma PA_substitution_trace_binary_case (n : nat) (sigma : Vector.t nat n -> nat) (PR_sigma : isPR n sigma) (c : nat) (c' : nat) (c'' : nat) (tag : nat) (f : Vector.t nat n -> nat) (fs : Vector.t nat n -> list nat) (PR : isPR n f) (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs))) (prog : PrimRec n) (prog' : PrimRec n) (prog'' : PrimRec n) (prog''' : PrimRec n)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (SOURCE : c = node tag [c'; c''])
  (BUILD : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall r : trm L_arith, forall r' : trm L_arith, forall r'' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec prog) ins r -> PA_context ps ⊢ program_at (fromPrimRec prog') ins r' -> PA_context ps ⊢ program_at (node2_program tag) [r; r'] r'' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins r'')
  (TAIL : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall tr : trm L_arith, forall tr' : trm L_arith, forall tr'' : trm L_arith, forall es' : list (trm L_arith), length ins = n -> PA_context ps ⊢ program_at (fromPrimRec prog'') ins tr -> PA_context ps ⊢ program_at (fromPrimRec prog''') ins tr' -> list_code ps es' tr' -> PA_context ps ⊢ program_at list_app_program [tr; tr'] tr'' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PRS)) ins tr'')
  (IH : substitution_trace_case n (isPR_program PR_sigma) prog prog'' c')
  (IH' : substitution_trace_case n (isPR_program PR_sigma) prog' prog''' c'')
  : substitution_trace_case n (isPR_program PR_sigma) (isPR_program PR) (isPR_program (isPR_encode_cons n (fun xs : Vector.t nat n => trace_entry (sigma xs) c (f xs)) fs (isPR_trace_entry n sigma c f PR_sigma PR) PRS)) c.
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply IH; [exact LEN | exact SIGMA | ]. intros ps' EXTENDS r tr es DATA.
  eapply IH'; [exact LEN | | ].
  { eapply extend_proves; [exact EXTENDS | exact SIGMA]. }
  intros ps'' EXTENDS' r' tr' es' [VALUE' TRACE' LIST' CERT'].
  obtain DATA' with EXTENDS' DATA by substitution_trace_evidence_extends. destruct DATA' as [VALUE TRACE LIST CERT].
  assert (EXTENDS'' : PA_context ps \subseteq PA_context ps'').
  { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_app) (ins := [tr; tr']); [reflexivity | ]. intros tr''.
  eapply PA_list_code_app_case with (xs := es) (xs' := es') (c := tr) (c' := tr') (out := tr'').
  - eapply list_code_extends; [ | exact LIST]. intros p IN. now right.
  - eapply list_code_extends; [ | exact LIST']. intros p IN. now right.
  - eapply proves_insert_hyp.
  - intros ps''' EXTENDS''' LIST''.
    assert (EXTENDS'''' : PA_context ps'' \subseteq PA_context ps''').
    { intros p IN. eapply EXTENDS'''. now right. }
    eapply PA_program_total_case with (p := isPR_program (isPR2_node2 tag)) (ins := [r; r']); [reflexivity | ]. intros r''.
    eapply PA_substitution_trace_cons_case with (c := c) (fs := fs) (PR_sigma := PR_sigma) (PR := PR) (PRS := PRS) (ins := ins) (sigma' := sigma') (r := r'') (tr := tr'') (es := es ++ es').
    + exact LEN.
    + eapply proves_insert. eapply extend_proves; [exact EXTENDS'''' | ]. eapply extend_proves; [exact EXTENDS'' | exact SIGMA].
    + eapply BUILD; [exact LEN | | | eapply proves_insert_hyp].
      * eapply proves_insert. eapply extend_proves; [exact EXTENDS'''' | exact VALUE].
      * eapply proves_insert. eapply extend_proves; [exact EXTENDS'''' | exact VALUE'].
    + eapply TAIL with (tr := tr) (tr' := tr') (es' := es'); [exact LEN | | | | ].
      * eapply proves_insert. eapply extend_proves; [exact EXTENDS'''' | exact TRACE].
      * eapply proves_insert. eapply extend_proves; [exact EXTENDS'''' | exact TRACE'].
      * eapply list_code_extends; [ | exact LIST']. intros p IN. right. eapply EXTENDS''''. exact IN.
      * eapply proves_insert. eapply extend_proves; [exact EXTENDS''' | eapply proves_insert_hyp].
    + eapply list_code_extends; [ | exact LIST'']. intros p IN. now right.
    + destruct CERT as [d e PAIR PAIR' IN VALID]. destruct CERT' as [d' e' PAIR'' PAIR''' IN' VALID'].
      eapply trace_entries_valid_extends.
      * intros p HYP. right. eapply EXTENDS''''. exact HYP.
      * eapply trace_entries_valid_app; [exact VALID | exact VALID'].
    + intros ps'''' EXTENDS''''' tr''' SUB.
      eapply PA_entry_check_binary_nodes with (c' := numeral c') (r' := r) (c'' := numeral c'') (r'' := r') (tag := tag); [tauto | | | | ].
      * eapply PA_program_numeral with (p := node2_program tag) (xs := VCons 1 c' (VCons 0 c'' VNil)) (m := c).
        rewrite SOURCE. eapply fromPrimRec_good. eapply isPR_program_spec.
      * eapply extend_proves; [exact EXTENDS''''' | eapply proves_insert_hyp].
      * eapply PA_substitution_certificate_entry with (es := es).
        { eapply substitution_certificate_extends; [ | exact CERT]. intros p IN. eapply EXTENDS'''''. right. eapply EXTENDS''''. exact IN. }
        { intros e IN. eapply SUB. eapply in_or_app. now left. }
      * eapply PA_substitution_certificate_entry with (es := es').
        { eapply substitution_certificate_extends; [ | exact CERT']. intros p IN. eapply EXTENDS'''''. right. eapply EXTENDS''''. exact IN. }
        { intros e IN. eapply SUB. eapply in_or_app. now right. }
    + intros ps'''' EXTENDS''''' tr''' es'' DATA''.
      eapply CASE with (r := r'') (tr := tr''') (es := es'').
      * intros p IN. eapply EXTENDS'''''. right. eapply EXTENDS''''. eapply EXTENDS''. exact IN.
      * exact DATA''.
Qed.

Section TERM_TRACES.

Context (n : nat) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))).
Context (PR_sigma : isPR n sigma).

Lemma PA_trms_trace_cons_intro (ps : list (frm L_arith)) (m : nat) (t : trm L_arith) (ts : trms L_arith m) (ins : list (trm L_arith)) (tr : trm L_arith) (tr' : trm L_arith) (tr'' : trm L_arith)
  (LEN : length ins = n)
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trm_trace n s sigma t PR PR_sigma))) ins tr)
  (TRACES : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trms_trace n s sigma m ts PR PR_sigma))) ins tr')
  (APP : PA_context ps ⊢ program_at list_app_program [tr; tr'] tr'')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trms_trace n s sigma (S m) (S_trms m t ts) PR PR_sigma))) ins tr''.
Proof.
  cbn [isPR_trms_trace]. unfold isPR_encode_app. rewrite isPR_program_ext.
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := tr) (t' := tr'); [exact LEN | exact TRACE | exact TRACES | exact APP].
Qed.

Lemma PA_trms_trace_single_intro (ps : list (frm L_arith)) (t : trm L_arith) (ins : list (trm L_arith)) (tr : trm L_arith) (es : list (trm L_arith))
  (LEN : length ins = n)
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trm_trace n s sigma t PR PR_sigma))) ins tr)
  (LIST : list_code ps es tr)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trms_trace n s sigma 1 (S_trms 0 t O_trms) PR PR_sigma))) ins tr.
Proof.
  eapply PA_trms_trace_cons_intro with (tr := tr) (tr' := Zero); [exact LEN | exact TRACE | | ].
  - eapply PA_program_const_value with (c := 0). exact LEN.
  - eapply PA_list_app_nil_right_code. exact LIST.
Qed.

Lemma PA_trms_trace_pair_intro (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (ins : list (trm L_arith)) (tr : trm L_arith) (tr' : trm L_arith) (tr'' : trm L_arith) (es' : list (trm L_arith))
  (LEN : length ins = n)
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trm_trace n s sigma t PR PR_sigma))) ins tr)
  (TRACE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trm_trace n s sigma t' PR PR_sigma))) ins tr')
  (LIST' : list_code ps es' tr')
  (APP : PA_context ps ⊢ program_at list_app_program [tr; tr'] tr'')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trms_trace n s sigma 2 (S_trms 1 t (S_trms 0 t' O_trms)) PR PR_sigma))) ins tr''.
Proof.
  eapply PA_trms_trace_cons_intro with (tr := tr) (tr' := tr'); [exact LEN | exact TRACE | | exact APP].
  eapply PA_trms_trace_single_intro; [exact LEN | exact TRACE' | exact LIST'].
Qed.

Definition trm_trace_case (t : trm L_arith) : Prop :=
  substitution_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_code_subst_trm n s t PR)) (isPR_program (isPR_trm_trace n s sigma t PR PR_sigma)) (code_trm t).

Context (LOOKUP : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall x : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins r -> PA_context ps ⊢ program_at sigma_lookup_program [sigma'; numeral x] r).

Lemma PA_trm_trace_case_var (x : ivar)
  : trm_trace_case (Var_trm x).
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply PA_program_total_case with (p := isPR_program (PR x)) (ins := ins); [exact LEN | ]. intros r.
  eapply PA_substitution_trace_cons_case with (c := code_trm (Var_trm x)) (fs := fun _ : Vector.t nat n => []) (PR_sigma := PR_sigma) (PR := PR x) (PRS := isPR_const n 0) (ins := ins) (sigma' := sigma') (r := r) (tr := Zero) (es := []).
  - exact LEN.
  - eapply proves_insert. exact SIGMA.
  - eapply proves_insert_hyp.
  - eapply PA_program_const_value with (c := 0). exact LEN.
  - eapply list_code_nil. eapply EquationI.
  - intros ps' EXTENDS tr SUB e IN. contradiction.
  - intros ps' EXTENDS tr SUB.
    assert (NODE : PA_context ps' ⊢ program_at (node1_program 0) [numeral x] (numeral (code_trm (Var_trm x)))).
    { eapply PA_program_numeral with (p := node1_program 0) (xs := VCons 0 x VNil) (m := code_trm (Var_trm x)). eapply fromPrimRec_good. eapply isPR_program_spec. }
    eapply PA_entry_check_var with (x := numeral x).
    + eapply PA_node1_tag with (tag := 0). exact NODE.
    + eapply PA_node1_child_zero. exact NODE.
    + eapply LOOKUP; [exact LEN | | ].
      * eapply extend_proves; [exact EXTENDS | ]. eapply proves_insert. exact SIGMA.
      * eapply extend_proves; [exact EXTENDS | eapply proves_insert_hyp].
  - intros ps' EXTENDS tr es DATA. eapply CASE with (r := r) (tr := tr) (es := es); [ | exact DATA].
    intros p IN. eapply EXTENDS. now right.
Qed.

Lemma PA_trm_trace_case_zero
  : trm_trace_case Zero.
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply PA_substitution_trace_cons_case with (c := code_trm Zero) (fs := fun _ : Vector.t nat n => []) (PR_sigma := PR_sigma) (PR := isPR_code_subst_trm n s Zero PR) (PRS := isPR_const n 0) (ins := ins) (sigma' := sigma') (r := numeral (code_trm Zero)) (tr := Zero) (es := []).
  - exact LEN.
  - exact SIGMA.
  - eapply PA_program_const_value with (c := code_trm Zero). exact LEN.
  - eapply PA_program_const_value with (c := 0). exact LEN.
  - eapply list_code_nil. eapply EquationI.
  - intros ps' EXTENDS tr SUB e IN. contradiction.
  - intros ps' EXTENDS tr SUB. eapply PA_entry_check_zero.
    eapply PA_program_numeral with (p := tag_program) (xs := VCons 0 (code_trm Zero) VNil) (m := 1). eapply fromPrimRec_good. eapply isPR_program_spec.
  - intros ps' EXTENDS tr es DATA. eapply CASE with (r := numeral (code_trm Zero)) (tr := tr) (es := es); [exact EXTENDS | exact DATA].
Qed.

Lemma PA_trm_trace_case_succ (t : trm L_arith)
  (IH : trm_trace_case t)
  : trm_trace_case (Succ t).
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply IH; [exact LEN | exact SIGMA | ]. intros ps' EXTENDS r tr es [VALUE TRACE LIST CERT].
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [r]); [reflexivity | ]. intros r'.
  eapply PA_substitution_trace_cons_case with (c := code_trm (Succ t)) (fs := fun xs : Vector.t nat n => trms_trace (s xs) (sigma xs) (S_trms 0 t O_trms)) (PR_sigma := PR_sigma) (PR := isPR_code_subst_trm n s (Succ t) PR) (PRS := isPR_trms_trace n s sigma 1 (S_trms 0 t O_trms) PR PR_sigma) (ins := ins) (sigma' := sigma') (r := r') (tr := tr) (es := es).
  - exact LEN.
  - eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact SIGMA].
  - eapply PA_code_subst_succ_intro with (c := r); [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. exact VALUE.
  - eapply PA_trms_trace_single_intro; [exact LEN | | ].
    + eapply proves_insert. exact TRACE.
    + eapply list_code_extends; [ | exact LIST]. intros p IN. now right.
  - eapply list_code_extends; [ | exact LIST]. intros p IN. now right.
  - destruct CERT as [d e PAIR PAIR' IN VALID]. eapply trace_entries_valid_extends; [ | exact VALID]. intros p HYP. now right.
  - intros ps'' EXTENDS' tr' SUB.
    eapply PA_entry_check_unary_nodes with (c' := numeral (code_trm t)) (r' := r) (tag := 2); [now left | | | ].
    + eapply PA_program_numeral with (p := node1_program 2) (xs := VCons 0 (code_trm t) VNil) (m := code_trm (Succ t)). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply extend_proves; [exact EXTENDS' | eapply proves_insert_hyp].
    + eapply PA_substitution_certificate_entry; [ | exact SUB]. eapply substitution_certificate_extends; [ | exact CERT].
      intros p IN. eapply EXTENDS'. now right.
  - intros ps'' EXTENDS' tr' es' DATA. eapply CASE with (r := r') (tr := tr') (es := es'); [ | exact DATA].
    intros p IN. eapply EXTENDS'. right. eapply EXTENDS. exact IN.
Qed.

Lemma PA_trm_trace_case_binary (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (tag : nat)
  (KIND : tag = 3 \/ tag = 4)
  (SOURCE : code_trm t'' = node tag [code_trm t; code_trm t'])
  (FACTORY : isPR_program (isPR_trm_trace n s sigma t'' PR PR_sigma) = isPR_program (isPR_encode_cons n (fun xs : Vector.t nat n => trace_entry (sigma xs) (code_trm t'') (code_trm (subst_trm (s xs) t''))) (fun xs : Vector.t nat n => trms_trace (s xs) (sigma xs) (S_trms 1 t (S_trms 0 t' O_trms))) (isPR_trace_entry n sigma (code_trm t'') (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) t'')) PR_sigma (isPR_code_subst_trm n s t'' PR)) (isPR_trms_trace n s sigma 2 (S_trms 1 t (S_trms 0 t' O_trms)) PR PR_sigma)))
  (BUILD : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall r : trm L_arith, forall r' : trm L_arith, forall r'' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins r -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t' PR))) ins r' -> PA_context ps ⊢ program_at (node2_program tag) [r; r'] r'' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t'' PR))) ins r'')
  (IH : trm_trace_case t)
  (IH' : trm_trace_case t')
  : trm_trace_case t''.
Proof.
  unfold trm_trace_case. rewrite FACTORY.
  eapply PA_substitution_trace_binary_case with (c' := code_trm t) (c'' := code_trm t') (tag := tag) (prog := isPR_program (isPR_code_subst_trm n s t PR)) (prog' := isPR_program (isPR_code_subst_trm n s t' PR)) (prog'' := isPR_program (isPR_trm_trace n s sigma t PR PR_sigma)) (prog''' := isPR_program (isPR_trm_trace n s sigma t' PR PR_sigma)); [tauto | exact SOURCE | exact BUILD | | exact IH | exact IH'].
  intros ps ins tr tr' tr'' es' LEN TRACE TRACE' LIST' APP. eapply PA_trms_trace_pair_intro; [exact LEN | exact TRACE | exact TRACE' | exact LIST' | exact APP].
Qed.

Lemma PA_trm_trace_case_plus (t : trm L_arith) (t' : trm L_arith)
  (IH : trm_trace_case t)
  (IH' : trm_trace_case t')
  : trm_trace_case (Plus t t').
Proof.
  eapply PA_trm_trace_case_binary with (t := t) (t' := t') (tag := 3); [now left | reflexivity | reflexivity | | exact IH | exact IH'].
  intros ps ins r r' r'' LEN VALUE VALUE' NODE. eapply PA_code_subst_plus_intro; [exact LEN | exact VALUE | exact VALUE' | exact NODE].
Qed.

Lemma PA_trm_trace_case_mult (t : trm L_arith) (t' : trm L_arith)
  (IH : trm_trace_case t)
  (IH' : trm_trace_case t')
  : trm_trace_case (Mult t t').
Proof.
  eapply PA_trm_trace_case_binary with (t := t) (t' := t') (tag := 4); [now right | reflexivity | reflexivity | | exact IH | exact IH'].
  intros ps ins r r' r'' LEN VALUE VALUE' NODE. eapply PA_code_subst_mult_intro; [exact LEN | exact VALUE | exact VALUE' | exact NODE].
Qed.

Fixpoint PA_trm_trace_case (t : trm L_arith) {struct t}
  : trm_trace_case t
with PA_trms_trace_cases (m : nat) (ts : trms L_arith m) {struct ts}
  : trms_all trm_trace_case ts.
Proof.
  - destruct t as [x | f ts | a].
    + eapply PA_trm_trace_case_var.
    + pose proof (PA_trms_trace_cases _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t EQ]. subst ts. simpl trms_all in IHts. destruct IHts as [IH _].
        eapply PA_trm_trace_case_succ. exact IH.
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        eapply PA_trm_trace_case_plus; [exact IH | exact IH'].
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        eapply PA_trm_trace_case_mult; [exact IH | exact IH'].
    + destruct a. eapply PA_trm_trace_case_zero.
  - destruct ts as [ | m t ts]; simpl trms_all.
    + exact I.
    + split; [eapply PA_trm_trace_case | eapply PA_trms_trace_cases].
Qed.

Lemma PA_code_chi_substitution_fvs (ps : list (frm L_arith)) (p : frm L_arith) (s' : subst L_arith) (ins : list (trm L_arith)) (sigma' : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (SOURCE : PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id (fvs_frm p))))
  (FVS : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall x : ivar, forall r : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins' r -> PA_context ps' ⊢ program_at code_fvs_program [r] (numeral (encode_list id (fvs_trm (s' x)))))
  : PA_context ps ⊢ program_at code_chi_program [sigma'; c] (numeral (chi_frm s' p)).
Proof.
  rewrite chi_frm_eq. eapply PA_code_chi_fvs; [exact SOURCE | ]. intros x IN.
  eapply PA_program_total_case with (p := isPR_program (PR x)) (ins := ins); [exact LEN | ]. intros r.
  eapply PA_code_chi_map_entry with (r := r).
  - eapply LOOKUP; [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. exact SIGMA.
  - eapply PA_code_last_ivar_intro with (v := numeral (encode_list id (fvs_trm (s' x)))).
    + eapply FVS; [exact LEN | eapply proves_insert_hyp].
    + eapply PA_program_numeral with (p := list_max_program) (xs := VCons 0 (encode_list id (fvs_trm (s' x))) VNil) (m := last_ivar_trm (s' x)).
      unfold list_max_program, last_ivar_trm. eapply fromPrimRec_good. rewrite <- lcode_max_encode. eapply isPR_program_spec.
Qed.

Lemma PA_code_chi_substitution (ps : list (frm L_arith)) (p : frm L_arith) (s' : subst L_arith) (ins : list (trm L_arith)) (sigma' : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (FVS : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall x : ivar, forall r : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins' r -> PA_context ps' ⊢ program_at code_fvs_program [r] (numeral (encode_list id (fvs_trm (s' x)))))
  : PA_context ps ⊢ program_at code_chi_program [sigma'; numeral (code_frm p)] (numeral (chi_frm s' p)).
Proof.
  eapply PA_code_chi_substitution_fvs; [exact LEN | exact SIGMA | | exact FVS].
  eapply PA_program_numeral with (p := code_fvs_program) (xs := VCons 0 (code_frm p) VNil) (m := encode_list id (fvs_frm p)).
  unfold code_fvs_program. eapply fromPrimRec_good. rewrite <- code_fvs_frm. eapply isPR_program_spec.
Qed.

End TERM_TRACES.

Lemma PA_one_sigma_intro_value (ps : list (frm L_arith)) (n : nat) (x : ivar) (f : Vector.t nat n -> trm L_arith) (PR : isPR n (fun xs : Vector.t nat n => code_trm (f xs))) (ins : list (trm L_arith)) (r : trm L_arith) (e : trm L_arith) (sigma : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins r)
  (PAIR : PA_context ps ⊢ program_at pair_program [numeral x; r] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; Zero] sigma)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_one_sigma n x f PR))) ins sigma.
Proof.
  unfold isPR_one_sigma. eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := e) (t' := Zero); [exact LEN | | | exact CONS].
  - eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := numeral x) (t' := r); [exact LEN | | exact VALUE | exact PAIR]. eapply PA_program_const_value. exact LEN.
  - eapply PA_program_const_value with (c := 0). exact LEN.
Qed.

Theorem PA_one_lookup (ps : list (frm L_arith)) (n : nat) (x : ivar) (f : Vector.t nat n -> trm L_arith) (PR : isPR n (fun xs : Vector.t nat n => code_trm (f xs))) (ins : list (trm L_arith)) (sigma : trm L_arith) (x' : ivar) (r : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_one_sigma n x f PR))) ins sigma)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_one_subst_trm n x f x' PR))) ins r)
  : PA_context ps ⊢ program_at sigma_lookup_program [sigma; numeral x'] r.
Proof.
  eapply PA_program_total_case with (p := isPR_program PR) (ins := ins); [exact LEN | ]. intros r'.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [numeral x; r']); [reflexivity | ]. intros e.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [e; Zero]); [reflexivity | ]. intros sigma'.
  eapply program_binary_transport with (t := sigma') (u := numeral x'); [ | eapply EquationI | ].
  - eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program (isPR_one_sigma n x f PR))) ins sigma).
    + eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program (isPR_one_sigma n x f PR))) ins sigma').
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
      * eapply PA_one_sigma_intro_value with (r := r') (e := e); [exact LEN | | | eapply proves_insert_hyp].
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert_hyp. }
    + do 3 eapply proves_insert. exact SIGMA.
  - unfold isPR_one_subst_trm in VALUE. destruct (Nat.eq_dec x' x) as [EQ | NE].
    + subst x'. cbn [eq_rec_r eq_rec eq_rect eq_sym] in VALUE. rewrite isPR_program_ext in VALUE.
      eapply program_at_output with (out := r'); [reflexivity | | ].
      * eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program PR)) ins r).
        { eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program PR)) ins r').
          - eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
          - do 2 eapply proves_insert. eapply proves_insert_hyp.
        }
        { do 3 eapply proves_insert. exact VALUE. }
      * eapply PA_sigma_lookup_same with (sigma := Zero) (e := e); [ | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp.
    + rewrite isPR_program_ext in VALUE.
      eapply program_at_output with (out := numeral (code_trm (Var_trm x'))); [reflexivity | | ].
      * eapply ImplicationE with (A := program_at (const_program n (code_trm (Var_trm x'))) ins r).
        { eapply ImplicationE with (A := program_at (const_program n (code_trm (Var_trm x'))) ins (numeral (code_trm (Var_trm x')))).
          - eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
          - eapply PA_program_const_value. exact LEN.
        }
        { do 3 eapply proves_insert. exact VALUE. }
      * eapply PA_sigma_lookup_other with (sigma := Zero) (e := e) (x := numeral x) (r := r'); [ | eapply proves_insert_hyp | | ].
        { eapply proves_insert. eapply proves_insert_hyp. }
        { eapply PA_sigma_lookup_nil. eapply PA_program_numeral with (p := node1_program 0) (xs := VCons 0 x' VNil) (m := code_trm (Var_trm x')). eapply fromPrimRec_good. eapply isPR_program_spec. }
        { eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q_numeral_neq. unfold ne. lia. }
Qed.

Corollary PA_numeral_one_sigma_intro (ps : list (frm L_arith)) (n : nat) (x : ivar) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (r : trm L_arith) (e : trm L_arith) (sigma : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins r)
  (PAIR : PA_context ps ⊢ program_at pair_program [numeral x; r] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; Zero] sigma)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_one_sigma n x f PR))) ins sigma.
Proof.
  eapply PA_one_sigma_intro_value; [exact LEN | exact VALUE | exact PAIR | exact CONS].
Qed.

Corollary PA_numeral_one_lookup (ps : list (frm L_arith)) (n : nat) (x : ivar) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (sigma : trm L_arith) (x' : ivar) (r : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_one_sigma n x f PR))) ins sigma)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_one_subst n x f PR x'))) ins r)
  : PA_context ps ⊢ program_at sigma_lookup_program [sigma; numeral x'] r.
Proof.
  eapply PA_one_lookup; [exact LEN | exact SIGMA | exact VALUE].
Qed.

Lemma PA_numeral_one_fvs (ps : list (frm L_arith)) (n : nat) (x : ivar) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (x' : ivar) (r : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_one_subst n x f PR x'))) ins r)
  : PA_context ps ⊢ program_at code_fvs_program [r] (numeral (encode_list id (fvs_trm (one_subst x Zero x')))).
Proof.
  unfold isPR_numeral_one_subst, isPR_one_subst_trm in VALUE. destruct (Nat.eq_dec x' x) as [EQ | NE].
  - subst x'. cbn [eq_rec_r eq_rec eq_rect eq_sym] in VALUE. rewrite isPR_program_ext in VALUE. rewrite one_subst_same.
    unfold isPR_code_numeral in VALUE. rewrite isPR_program_ext in VALUE.
    eapply PA_program_compose1_case with (PROVE := VALUE); [exact LEN | ]. intros ps' EXTENDS m INPUT NUMERAL.
    eapply PA_numeral_code_fvs. exact NUMERAL.
  - rewrite isPR_program_ext in VALUE. unfold one_subst. rewrite cons_subst_other by exact NE.
    eapply PA_program_result_check with (p := const_program n (code_trm (Var_trm x'))) (ins := ins) (c' := numeral (code_trm (Var_trm x'))); [exact LEN | exact VALUE | | eapply PA_code_fvs_trm].
    eapply PA_program_const_value. exact LEN.
Qed.

Lemma PA_bound_sigma_intro (ps : list (frm L_arith)) (n : nat) (sigma : Vector.t nat n -> nat) (x : ivar) (x' : ivar) (PR_sigma : isPR n sigma) (ins : list (trm L_arith)) (sigma' : trm L_arith) (sigma'' : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (CONS : PA_context ps ⊢ program_at list_cons_program [numeral (cpInv x (node 0 [x'])); sigma'] sigma'')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_bound_sigma n sigma x x' PR_sigma))) ins sigma''.
Proof.
  unfold isPR_bound_sigma. eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral (cpInv x (node 0 [x']))) (t' := sigma'); [exact LEN | | exact SIGMA | exact CONS].
  eapply PA_program_const_value. exact LEN.
Qed.

Lemma PA_bound_lookup (n : nat) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (x : ivar) (x' : ivar) (PR : forall x'' : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x''))) (PR_sigma : isPR n sigma)
  (LOOKUP : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall x'' : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x''))) ins r -> PA_context ps ⊢ program_at sigma_lookup_program [sigma'; numeral x''] r)
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall x'' : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_bound_sigma n sigma x x' PR_sigma))) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_bound_subst n s x x' PR x''))) ins r -> PA_context ps ⊢ program_at sigma_lookup_program [sigma'; numeral x''] r.
Proof.
  intros ps ins sigma' x'' r LEN SIGMA VALUE.
  eapply PA_program_total_case with (p := isPR_program PR_sigma) (ins := ins); [exact LEN | ]. intros sigma''.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [numeral (cpInv x (node 0 [x'])); sigma'']); [reflexivity | ]. intros sigma'''.
  eapply program_binary_transport with (t := sigma''') (u := numeral x''); [ | eapply EquationI | ].
  - eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program (isPR_bound_sigma n sigma x x' PR_sigma))) ins sigma').
    + eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program (isPR_bound_sigma n sigma x x' PR_sigma))) ins sigma''').
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
      * eapply PA_bound_sigma_intro with (sigma' := sigma''); [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact SIGMA.
  - unfold isPR_bound_subst in VALUE. destruct (Nat.eq_dec x'' x) as [EQ | NE].
    + subst x''. cbn [eq_rec_r eq_rec eq_rect eq_sym] in VALUE. rewrite isPR_program_ext in VALUE.
      eapply program_at_output with (out := numeral (code_trm (Var_trm x'))); [reflexivity | | ].
      * eapply ImplicationE with (A := program_at (const_program n (code_trm (Var_trm x'))) ins r).
        { eapply ImplicationE with (A := program_at (const_program n (code_trm (Var_trm x'))) ins (numeral (code_trm (Var_trm x')))).
          - eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
          - eapply PA_program_const_value. exact LEN.
        }
        { do 2 eapply proves_insert. exact VALUE. }
      * eapply PA_sigma_lookup_same with (sigma := sigma'') (e := numeral (cpInv x (node 0 [x']))); [ | eapply proves_insert_hyp].
        eapply PA_program_numeral with (p := pair_program) (xs := VCons 1 x (VCons 0 (node 0 [x']) VNil)) (m := cpInv x (node 0 [x'])). eapply fromPrimRec_good. eapply isPR_program_spec.
    + rewrite isPR_program_ext in VALUE.
      eapply PA_sigma_lookup_other with (sigma := sigma'') (e := numeral (cpInv x (node 0 [x']))) (x := numeral x) (r := numeral (node 0 [x'])); [ | eapply proves_insert_hyp | | ].
      * eapply PA_program_numeral with (p := pair_program) (xs := VCons 1 x (VCons 0 (node 0 [x']) VNil)) (m := cpInv x (node 0 [x'])). eapply fromPrimRec_good. eapply isPR_program_spec.
      * eapply LOOKUP; [exact LEN | | ].
        { eapply proves_insert. eapply proves_insert_hyp. }
        { do 2 eapply proves_insert. exact VALUE. }
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q_numeral_neq. unfold ne. lia.
Qed.

Lemma PA_bound_fvs (n : nat) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (x : ivar) (x' : ivar) (PR : forall x'' : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x'')))
  (FVS : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x'' : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x''))) ins r -> PA_context ps ⊢ program_at code_fvs_program [r] (numeral (encode_list id (fvs_trm (s' x'')))))
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x'' : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_bound_subst n s x x' PR x''))) ins r -> PA_context ps ⊢ program_at code_fvs_program [r] (numeral (encode_list id (fvs_trm (cons_subst x (Var_trm x') s' x'')))).
Proof.
  intros ps ins x'' r LEN VALUE. unfold isPR_bound_subst in VALUE. destruct (Nat.eq_dec x'' x) as [EQ | NE].
  - subst x''. cbn [eq_rec_r eq_rec eq_rect eq_sym] in VALUE. rewrite isPR_program_ext in VALUE. rewrite cons_subst_same.
    eapply PA_program_result_check with (p := const_program n (code_trm (Var_trm x'))) (ins := ins) (c' := numeral (code_trm (Var_trm x'))); [exact LEN | exact VALUE | | eapply PA_code_fvs_trm].
    eapply PA_program_const_value. exact LEN.
  - rewrite isPR_program_ext in VALUE. rewrite cons_subst_other by exact NE. eapply FVS; [exact LEN | exact VALUE].
Qed.

Section FORMULA_TRACES.

Context (n : nat) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))).
Context (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)).
Context (PR_sigma : isPR n sigma).

Definition frm_trace_case (p : frm L_arith) : Prop :=
  substitution_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_code_subst_frm n s s' p PR SAME)) (isPR_program (isPR_frm_trace n s s' sigma p PR SAME PR_sigma)) (code_frm p).

Context (LOOKUP : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall x : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins r -> PA_context ps ⊢ program_at sigma_lookup_program [sigma'; numeral x] r).
Context (FVS : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins r -> PA_context ps ⊢ program_at code_fvs_program [r] (numeral (encode_list id (fvs_trm (s' x))))).

Lemma PA_frm_trace_case_lt (t : trm L_arith) (t' : trm L_arith)
  : frm_trace_case (Lt t t').
Proof.
  unfold frm_trace_case.
  eapply PA_substitution_trace_binary_case with (c' := code_trm t) (c'' := code_trm t') (tag := 5) (prog := isPR_program (isPR_code_subst_trm n s t PR)) (prog' := isPR_program (isPR_code_subst_trm n s t' PR)) (prog'' := isPR_program (isPR_trm_trace n s sigma t PR PR_sigma)) (prog''' := isPR_program (isPR_trm_trace n s sigma t' PR PR_sigma)).
  - tauto.
  - reflexivity.
  - intros ps ins r r' r'' LEN VALUE VALUE' NODE. eapply PA_code_subst_lt_intro; [exact LEN | exact VALUE | exact VALUE' | exact NODE].
  - intros ps ins tr tr' tr'' es' LEN TRACE TRACE' LIST' APP. eapply PA_trms_trace_pair_intro; [exact LEN | exact TRACE | exact TRACE' | exact LIST' | exact APP].
  - eapply PA_trm_trace_case. exact LOOKUP.
  - eapply PA_trm_trace_case. exact LOOKUP.
Qed.

Lemma PA_frm_trace_case_eqn (t : trm L_arith) (t' : trm L_arith)
  : frm_trace_case (Eqn_frm t t').
Proof.
  unfold frm_trace_case.
  eapply PA_substitution_trace_binary_case with (c' := code_trm t) (c'' := code_trm t') (tag := 6) (prog := isPR_program (isPR_code_subst_trm n s t PR)) (prog' := isPR_program (isPR_code_subst_trm n s t' PR)) (prog'' := isPR_program (isPR_trm_trace n s sigma t PR PR_sigma)) (prog''' := isPR_program (isPR_trm_trace n s sigma t' PR PR_sigma)).
  - tauto.
  - reflexivity.
  - intros ps ins r r' r'' LEN VALUE VALUE' NODE. cbn [isPR_code_subst_frm].
    eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := r) (t' := r'); [exact LEN | exact VALUE | exact VALUE' | exact NODE].
  - intros ps ins tr tr' tr'' es' LEN TRACE TRACE' LIST' APP. unfold isPR_encode_app. rewrite isPR_program_ext.
    eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := tr) (t' := tr'); [exact LEN | exact TRACE | exact TRACE' | exact APP].
  - eapply PA_trm_trace_case. exact LOOKUP.
  - eapply PA_trm_trace_case. exact LOOKUP.
Qed.

Lemma PA_frm_trace_case_imp (p : frm L_arith) (p' : frm L_arith)
  (IH : frm_trace_case p)
  (IH' : frm_trace_case p')
  : frm_trace_case (Imp_frm p p').
Proof.
  unfold frm_trace_case.
  eapply PA_substitution_trace_binary_case with (c' := code_frm p) (c'' := code_frm p') (tag := 8) (prog := isPR_program (isPR_code_subst_frm n s s' p PR SAME)) (prog' := isPR_program (isPR_code_subst_frm n s s' p' PR SAME)) (prog'' := isPR_program (isPR_frm_trace n s s' sigma p PR SAME PR_sigma)) (prog''' := isPR_program (isPR_frm_trace n s s' sigma p' PR SAME PR_sigma)).
  - tauto.
  - reflexivity.
  - intros ps ins r r' r'' LEN VALUE VALUE' NODE. cbn [isPR_code_subst_frm].
    eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := r) (t' := r'); [exact LEN | exact VALUE | exact VALUE' | exact NODE].
  - intros ps ins tr tr' tr'' es' LEN TRACE TRACE' LIST' APP. unfold isPR_encode_app. rewrite isPR_program_ext.
    eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := tr) (t' := tr'); [exact LEN | exact TRACE | exact TRACE' | exact APP].
  - exact IH.
  - exact IH'.
Qed.

Lemma PA_frm_trace_case_neg (p : frm L_arith)
  (IH : frm_trace_case p)
  : frm_trace_case (Neg_frm p).
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply IH; [exact LEN | exact SIGMA | ]. intros ps' EXTENDS r tr es [VALUE TRACE LIST CERT].
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [r]); [reflexivity | ]. intros r'.
  eapply PA_substitution_trace_cons_case with (c := code_frm (Neg_frm p)) (fs := fun xs : Vector.t nat n => frm_trace (s xs) (sigma xs) p) (PR_sigma := PR_sigma) (PR := isPR_code_subst_frm n s s' (Neg_frm p) PR SAME) (PRS := isPR_frm_trace n s s' sigma p PR SAME PR_sigma) (ins := ins) (sigma' := sigma') (r := r') (tr := tr) (es := es).
  - exact LEN.
  - eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact SIGMA].
  - cbn [isPR_code_subst_frm]. eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := r); [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. exact VALUE.
  - eapply proves_insert. exact TRACE.
  - eapply list_code_extends; [ | exact LIST]. intros p' IN. now right.
  - destruct CERT as [d e PAIR PAIR' IN VALID]. eapply trace_entries_valid_extends; [ | exact VALID]. intros p' HYP. now right.
  - intros ps'' EXTENDS' tr' SUB.
    eapply PA_entry_check_unary_nodes with (c' := numeral (code_frm p)) (r' := r) (tag := 7); [now right | | | ].
    + eapply PA_program_numeral with (p := node1_program 7) (xs := VCons 0 (code_frm p) VNil) (m := code_frm (Neg_frm p)). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply extend_proves; [exact EXTENDS' | eapply proves_insert_hyp].
    + eapply PA_substitution_certificate_entry; [ | exact SUB]. eapply substitution_certificate_extends; [ | exact CERT].
      intros p' IN. eapply EXTENDS'. now right.
  - intros ps'' EXTENDS' tr' es' DATA. eapply CASE with (r := r') (tr := tr') (es := es'); [ | exact DATA].
    intros p' IN. eapply EXTENDS'. right. eapply EXTENDS. exact IN.
Qed.

End FORMULA_TRACES.

Lemma PA_frm_trace_case_all (n : nat) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat) (x : ivar) (p : frm L_arith) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x'))) (SAME : forall xs : Vector.t nat n, forall x' : ivar, last_ivar_trm (s xs x') = last_ivar_trm (s' x')) (PR_sigma : isPR n sigma)
  (LOOKUP : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall x' : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x'))) ins r -> PA_context ps ⊢ program_at sigma_lookup_program [sigma'; numeral x'] r)
  (FVS : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x' : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x'))) ins r -> PA_context ps ⊢ program_at code_fvs_program [r] (numeral (encode_list id (fvs_trm (s' x')))))
  (IH : frm_trace_case n (fun xs : Vector.t nat n => cons_subst x (Var_trm (chi_frm s' (All_frm x p))) (s xs)) (cons_subst x (Var_trm (chi_frm s' (All_frm x p))) s') (fun xs : Vector.t nat n => lcode_cons (cpInv x (node 0 [(chi_frm s' (All_frm x p))])) (sigma xs)) (isPR_bound_subst n s x (chi_frm s' (All_frm x p)) PR) (bound_subst_last_same n s s' x (chi_frm s' (All_frm x p)) SAME) (isPR_bound_sigma n sigma x (chi_frm s' (All_frm x p)) PR_sigma) p)
  : frm_trace_case n s s' sigma PR SAME PR_sigma (All_frm x p).
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  set (x' := chi_frm s' (All_frm x p)) in *.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [numeral (cpInv x (node 0 [x'])); sigma']); [reflexivity | ]. intros sigma''.
  eapply IH with (sigma := sigma''); [exact LEN | | ].
  { eapply PA_bound_sigma_intro with (sigma' := sigma'); [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. exact SIGMA. }
  intros ps' EXTENDS r tr es [VALUE TRACE LIST CERT].
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 9)) (ins := [numeral x'; r]); [reflexivity | ]. intros r'.
  eapply PA_substitution_trace_cons_case with (c := code_frm (All_frm x p)) (fs := fun xs : Vector.t nat n => frm_trace (cons_subst x (Var_trm x') (s xs)) (lcode_cons (cpInv x (node 0 [x'])) (sigma xs)) p) (PR_sigma := PR_sigma) (PR := isPR_code_subst_frm n s s' (All_frm x p) PR SAME) (PRS := isPR_frm_trace n (fun xs : Vector.t nat n => cons_subst x (Var_trm x') (s xs)) (cons_subst x (Var_trm x') s') (fun xs : Vector.t nat n => lcode_cons (cpInv x (node 0 [x'])) (sigma xs)) p (isPR_bound_subst n s x x' PR) (bound_subst_last_same n s s' x x' SAME) (isPR_bound_sigma n sigma x x' PR_sigma)) (ins := ins) (sigma' := sigma') (r := r') (tr := tr) (es := es).
  - exact LEN.
  - eapply proves_insert. eapply extend_proves; [exact EXTENDS | ]. eapply proves_insert. exact SIGMA.
  - cbn [isPR_code_subst_frm]. rewrite isPR_program_ext.
    eapply PA_program_compose2 with (PR_f := isPR2_node2 9) (t := numeral x') (t' := r); [exact LEN | | | eapply proves_insert_hyp].
    + eapply PA_program_const_value. exact LEN.
    + eapply proves_insert. exact VALUE.
  - eapply proves_insert. exact TRACE.
  - eapply list_code_extends; [ | exact LIST]. intros p' IN. now right.
  - destruct CERT as [d e PAIR PAIR' IN VALID]. eapply trace_entries_valid_extends; [ | exact VALID]. intros p' HYP. now right.
  - intros ps'' EXTENDS' tr' SUB.
    eapply PA_entry_check_all_nodes with (sigma' := sigma'') (c' := numeral (code_frm p)) (r' := r) (x := numeral x) (x' := numeral x') (v := numeral (node 0 [x'])) (d' := numeral (cpInv x (node 0 [x']))).
    + eapply PA_program_numeral with (p := node2_program 9) (xs := VCons 1 x (VCons 0 (code_frm p) VNil)) (m := code_frm (All_frm x p)). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply extend_proves; [exact EXTENDS' | eapply proves_insert_hyp].
    + eapply PA_code_chi_substitution with (PR := PR) (PR_sigma := PR_sigma) (ins := ins); [exact LOOKUP | exact LEN | | exact FVS].
      eapply extend_proves; [exact EXTENDS' | ]. eapply proves_insert. eapply extend_proves; [exact EXTENDS | ]. eapply proves_insert. exact SIGMA.
    + eapply PA_program_numeral with (p := node1_program 0) (xs := VCons 0 x' VNil) (m := node 0 [x']). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply PA_program_numeral with (p := pair_program) (xs := VCons 1 x (VCons 0 (node 0 [x']) VNil)) (m := cpInv x (node 0 [x'])). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply extend_proves; [exact EXTENDS' | ]. eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply proves_insert_hyp].
    + eapply PA_substitution_certificate_entry; [ | exact SUB]. eapply substitution_certificate_extends; [ | exact CERT].
      intros p' IN. eapply EXTENDS'. now right.
  - intros ps'' EXTENDS' tr' es' [VALUE' TRACE' LIST' CERT'].
    eapply CASE with (r := r') (tr := tr') (es := es').
    + intros p' IN. eapply EXTENDS'. right. eapply EXTENDS. now right.
    + econs; [exact VALUE' | | exact LIST' | exact CERT'].
      cbn [isPR_frm_trace]. rewrite isPR_encode_cons_program with (n := n) (f := fun xs : Vector.t nat n => trace_entry (sigma xs) (code_frm (All_frm x p)) (code_frm (subst_frm (s xs) (All_frm x p)))) (fs := fun xs : Vector.t nat n => frm_trace (cons_subst x (Var_trm (chi_frm (s xs) (All_frm x p))) (s xs)) (lcode_cons (cpInv x (node 0 [chi_frm (s xs) (All_frm x p)])) (sigma xs)) p).
      rewrite isPR_program_ext. rewrite isPR_encode_cons_program in TRACE'. exact TRACE'.
Qed.

Theorem PA_frm_trace_case (n : nat) (p : frm L_arith) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) (PR_sigma : isPR n sigma)
  (LOOKUP : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall x : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins r -> PA_context ps ⊢ program_at sigma_lookup_program [sigma'; numeral x] r)
  (FVS : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall r : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins r -> PA_context ps ⊢ program_at code_fvs_program [r] (numeral (encode_list id (fvs_trm (s' x)))))
  : frm_trace_case n s s' sigma PR SAME PR_sigma p.
Proof.
  revert s s' sigma PR SAME PR_sigma LOOKUP FVS. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros s s' sigma PR SAME PR_sigma LOOKUP FVS.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. eapply PA_frm_trace_case_lt. exact LOOKUP.
  - eapply PA_frm_trace_case_eqn. exact LOOKUP.
  - eapply PA_frm_trace_case_neg. eapply IH; [exact LOOKUP | exact FVS].
  - eapply PA_frm_trace_case_imp.
    + eapply IH; [exact LOOKUP | exact FVS].
    + eapply IH'; [exact LOOKUP | exact FVS].
  - eapply PA_frm_trace_case_all; [exact LOOKUP | exact FVS | ].
    eapply IH.
    + eapply PA_bound_lookup. exact LOOKUP.
    + eapply PA_bound_fvs. exact FVS.
Qed.

Corollary PA_frm_trace_check (ps : list (frm L_arith)) (n : nat) (p : frm L_arith) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) (PR_sigma : isPR n sigma) (ins : list (trm L_arith)) (sigma' : trm L_arith) (r : trm L_arith) (tr : trm L_arith)
  (LOOKUP : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall sigma'' : trm L_arith, forall x : ivar, forall r' : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins' sigma'' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins' r' -> PA_context ps' ⊢ program_at sigma_lookup_program [sigma''; numeral x] r')
  (FVS : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall x : ivar, forall r' : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins' r' -> PA_context ps' ⊢ program_at code_fvs_program [r'] (numeral (encode_list id (fvs_trm (s' x)))))
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n s s' p PR SAME))) ins r)
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_frm_trace n s s' sigma p PR SAME PR_sigma))) ins tr)
  : PA_context ps ⊢ program_at subst_check_program [sigma'; numeral (code_frm p); r; tr] (Succ Zero).
Proof.
  eapply PA_substitution_trace_check; [ | exact LEN | exact SIGMA | exact VALUE | exact TRACE]. eapply PA_frm_trace_case; [exact LOOKUP | exact FVS].
Qed.

(** The numerical input is still an object-language term. The lookup and
    free-variable premises of the general formula theorem are discharged
    for the actual single-substitution and FA1 trace factories. *)
Theorem PA_numeral_FA1_trace_check (ps : list (frm L_arith)) (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (sigma : trm L_arith) (r : trm L_arith) (tr : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_one_sigma n x f PR))) ins sigma)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins r)
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_FA1_trace n x p f PR))) ins tr)
  : PA_context ps ⊢ program_at subst_check_program [sigma; numeral (code_frm p); r; tr] (Succ Zero).
Proof.
  unfold isPR_numeral_FA1_trace in TRACE. eapply PA_frm_trace_check; [ | | exact LEN | exact SIGMA | exact VALUE | exact TRACE].
  - intros ps' ins' sigma' x' r' LEN' SIGMA' VALUE'. eapply PA_numeral_one_lookup; [exact LEN' | exact SIGMA' | exact VALUE'].
  - intros ps' ins' x' r' LEN' VALUE'. eapply PA_numeral_one_fvs; [exact LEN' | exact VALUE'].
Qed.

Lemma PA_has_entry_member (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (d : trm L_arith) (e : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [c; r] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c; r] (Succ Zero))
  : PA_context ps ⊢ program_at list_memb_program [e; tr] (Succ Zero).
Proof.
  eapply DisjunctionE with (A := program_at list_memb_loop_program [tr; e] Zero) (B := program_at list_memb_loop_program [tr; e] (Succ Zero)).
  - eapply PA_list_exists_loop_boolean with (ins := [e]). reflexivity.
  - change (PA_context (program_at list_memb_loop_program [tr; e] Zero :: ps) ⊢ program_at list_memb_program [e; tr] (Succ Zero)).
    eapply ContradictionE. eapply PA_program_boolean_contradiction with (p := has_entry_program) (ins := [tr; sigma; c; r]); [reflexivity | | ].
    + eapply proves_insert. exact ENTRY.
    + eapply PA_has_entry_intro with (d := d) (e := e).
      * eapply proves_insert. exact PAIR.
      * eapply proves_insert. exact PAIR'.
      * eapply PA_list_memb_check. eapply PA_list_exists_zero with (ins := [e]); [reflexivity | eapply proves_insert_hyp].
  - change (PA_context (program_at list_memb_loop_program [tr; e] (Succ Zero) :: ps) ⊢ program_at list_memb_program [e; tr] (Succ Zero)).
    eapply PA_list_memb_intro. eapply proves_insert_hyp.
Qed.

Lemma PA_has_entry_subset (ps : list (frm L_arith)) (tr : trm L_arith) (tr' : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (SUB : PA_context ps ⊢ list_subset_at tr tr')
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c; r] (Succ Zero))
  : PA_context ps ⊢ program_at has_entry_program [tr'; sigma; c; r] (Succ Zero).
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [c; r]); [reflexivity | ]. intros d.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [sigma; d]); [reflexivity | ]. intros e.
  eapply PA_has_entry_intro with (d := d) (e := e); [ | eapply proves_insert_hyp | ].
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_list_subset_elim with (c := tr).
    + do 2 eapply proves_insert. exact SUB.
    + eapply PA_has_entry_member with (sigma := sigma) (c := c) (r := r) (d := d); [ | eapply proves_insert_hyp | ].
      * eapply proves_insert. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. exact ENTRY.
Qed.

Lemma PA_trace_fragment_zero (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (d : trm L_arith) (e : trm L_arith) (tr : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (Succ Zero))
  (PAIR : PA_context ps ⊢ program_at pair_program [c; c] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; Zero] tr)
  : PA_context ps ⊢ trace_fragment_at tr.
Proof.
  eapply PA_trace_fragment_cons with (e := e) (es := Zero); [exact CONS | eapply PA_trace_fragment_nil | ].
  intros ps' EXTENDS tr' SUB. eapply PA_entry_check_intro with (d := d) (sigma := sigma) (c := c) (r := c).
  - eapply extend_proves; [exact EXTENDS | exact PAIR].
  - eapply extend_proves; [exact EXTENDS | exact PAIR'].
  - eapply PA_entry_check_zero. eapply extend_proves; [exact EXTENDS | exact TAG].
Qed.

Lemma PA_trace_fragment_unary (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (c' : trm L_arith) (r' : trm L_arith) (d : trm L_arith) (e : trm L_arith) (tr : trm L_arith) (tr' : trm L_arith) (tag : nat)
  (KIND : tag = 2 \/ tag = 7)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [c'] c)
  (NODE' : PA_context ps ⊢ program_at (node1_program tag) [r'] r)
  (PAIR : PA_context ps ⊢ program_at pair_program [c; r] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; tr] tr')
  (VALID : PA_context ps ⊢ trace_fragment_at tr)
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c'; r'] (Succ Zero))
  : PA_context ps ⊢ trace_fragment_at tr'.
Proof.
  eapply PA_trace_fragment_cons with (e := e) (es := tr); [exact CONS | exact VALID | ].
  intros ps' EXTENDS tr'' SUB. eapply PA_entry_check_intro with (d := d) (sigma := sigma) (c := c) (r := r).
  - eapply extend_proves; [exact EXTENDS | exact PAIR].
  - eapply extend_proves; [exact EXTENDS | exact PAIR'].
  - eapply PA_entry_check_unary_nodes with (c' := c') (r' := r') (tag := tag); [exact KIND | | | ].
    + eapply extend_proves; [exact EXTENDS | exact NODE].
    + eapply extend_proves; [exact EXTENDS | exact NODE'].
    + eapply PA_has_entry_subset with (tr := tr); [exact SUB | ]. eapply extend_proves; [exact EXTENDS | exact ENTRY].
Qed.

(** ** Proof rules *)

Definition hyps_free_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_hyps_free).

Definition rule_GEN_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_rule_GEN).

#[local] Opaque isPR3_rule_FA3 isPR1_is_frm_code.

Lemma PA_proof_body_GEN (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (h : trm L_arith) (q' : trm L_arith) (x : trm L_arith) (r : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 2))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] q')
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] x)
  (READ : PA_context ps ⊢ program_at hist_get_program [h; q; q'] r)
  (RULE : PA_context ps ⊢ program_at rule_GEN_program [r; x] out)
  : PA_context ps ⊢ program_at (proof_body_program ax PR_ax) [q; h] out.
Proof.
  unfold proof_body_program, isPR2_proof_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_l; [reflexivity | ].
    eapply PA_field_test_numeral with (p := tag_program) (n := 0) (m := 2). exact TAG.
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_l; [reflexivity | ].
      eapply PA_field_test_numeral with (p := tag_program) (n := 1) (m := 2). exact TAG.
    + eapply PA_program_if_true; [reflexivity | | ].
      * eapply PA_program_andb_true; [reflexivity | | ].
        { eapply PA_field_test_numeral with (p := tag_program) (n := 2) (m := 2). exact TAG. }
        { eapply PA_field_test_numeral with (p := arity_program) (n := 2) (m := 2). exact ARITY. }
      * eapply PA_program_compose2 with (PR_f := isPR2_rule_GEN) (t := r) (t' := x); [reflexivity | | | exact RULE].
        { eapply PA_hist_child with (i := 0) (q' := q'); [exact CHILD | exact READ]. }
        { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Succ Zero); [reflexivity | | | exact CHILD'].
          - eapply PA_program_proj_value with (i := FZ). reflexivity.
          - eapply PA_program_const_value with (c := 1). reflexivity.
        }
Qed.

Section GEN_RULE.

#[local] Opaque isPR2_proof_body.

Theorem PA_proof_check_GEN (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (q' : trm L_arith) (x : trm L_arith) (r : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 2) [q'; x] q)
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q'] r)
  (RULE : PA_context ps ⊢ program_at rule_GEN_program [r; x] out)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] out.
Proof.
  rewrite proof_check_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program (isPR2_proof_body ax PR_ax))) (ins := [q]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_proof_body_GEN with (ax := ax) (PR_ax := PR_ax) (q' := q') (x := x) (r := r).
  - eapply PA_node2_tag with (tag := 2). eapply proves_insert. exact NODE.
  - eapply PA_node2_arity. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program (isPR2_proof_body ax PR_ax)) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_first. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- proof_check_program_equation. exact CHECK.
  - eapply proves_insert. exact RULE.
Qed.

Lemma PA_rule_GEN_intro (ps : list (frm L_arith)) (r : trm L_arith) (x : trm L_arith) (hs : trm L_arith) (c : trm L_arith) (all : trm L_arith) (out : trm L_arith)
  (POS : PA_context ps ⊢ Lt Zero r)
  (HYPS : PA_context ps ⊢ program_at res_hyps_program [r] hs)
  (CONCL : PA_context ps ⊢ program_at res_concl_program [r] c)
  (FREE : PA_context ps ⊢ program_at hyps_free_program [x; hs] (Succ Zero))
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [x; c] all)
  (RES : PA_context ps ⊢ program_at res_program [hs; all] out)
  : PA_context ps ⊢ program_at rule_GEN_program [r; x] out.
Proof.
  unfold rule_GEN_program, isPR2_rule_GEN, isPR_ltb. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_compose2 with (PR_f := isPR2_ltb) (t := Zero) (t' := r); [reflexivity | | | ].
      * eapply PA_program_const_value with (c := 0). reflexivity.
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_ltb_true. exact POS.
    + eapply PA_program_compose2 with (PR_f := isPR2_hyps_free) (t := x) (t' := hs); [reflexivity | | | exact FREE].
      * eapply PA_program_proj_value with (i := FS FZ). reflexivity.
      * eapply PA_program_compose1 with (PR_f := isPR1_res_hyps) (t := r); [reflexivity | | exact HYPS].
        eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_compose2 with (PR_f := isPR2_res) (t := hs) (t' := all); [reflexivity | | | exact RES].
    + eapply PA_program_compose1 with (PR_f := isPR1_res_hyps) (t := r); [reflexivity | | exact HYPS].
      eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_node2 9) (t := x) (t' := c); [reflexivity | | | exact ALL].
      * eapply PA_program_proj_value with (i := FS FZ). reflexivity.
      * eapply PA_program_compose1 with (PR_f := isPR1_res_concl) (t := r); [reflexivity | | exact CONCL].
        eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

#[local] Opaque isPR2_rule_GEN.

(** This is the predicate subprogram selected by isPR2_hyps_free. The
    surrounding loop retains the actual list-forall implementation. *)
Definition hyps_free_predicate : PrimRec 2 :=
  PR_compose 2 2 (PRs_cons 2 1 (PR_compose 2 2 (PRs_cons 2 1 (PR_proj 2 (FS FZ)) (PRs_cons 2 0 (PR_proj 2 FZ) (PRs_nil 2))) (isPR_program isPR2_code_is_free)) (PRs_cons 2 0 (isPR_program (isPR_const 2 0)) (PRs_nil 2))) (isPR_program isPR2_eqb).

Definition hyps_free_loop_program : MuRec 2 :=
  list_exists_loop_program 1 (negb_program 2 hyps_free_predicate).

Lemma hyps_free_program_equation
  : hyps_free_program = MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj FZ) MRs_nil)) (list_forall_program 1 hyps_free_predicate).
Proof.
  unfold hyps_free_program, isPR2_hyps_free. rewrite isPR_program_ext.
  unfold isPR_lcode_forallb, isPR_lcode_existsb, isPR_lrec, isPR_cov_rec, list_forall_program, list_exists_program, list_exists_loop_program, list_exists_step_program, list_predicate_program, hyps_free_predicate, lrec_program, lrec_body_program, lrec_step_program, lrec_head_program, lrec_tail_program, lrec_get_program, cov_program, cov_history_program, negb_program, sub_program.
  destruct isPR2_code_is_free. reflexivity.
Qed.

#[local] Opaque isPR2_hyps_free.

Lemma PA_hyps_free_predicate (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith)
  (FREE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR2_code_is_free)) [x; c] Zero)
  : PA_context ps ⊢ program_at (fromPrimRec hyps_free_predicate) [c; x] (Succ Zero).
Proof.
  unfold hyps_free_predicate. eapply PA_program_compose_intro with (mids := [Zero; Zero]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_compose_intro with (mids := [x; c]); [reflexivity | reflexivity | | exact FREE].
      eapply ConjunctionI.
      * eapply PA_program_proj_value with (i := FS FZ). reflexivity.
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_const_value with (c := 0). reflexivity.
  - eapply PA_program_eqb_true. eapply EquationI.
Qed.

Corollary PA_hyps_free_loop_nil (ps : list (frm L_arith)) (x : trm L_arith)
  : PA_context ps ⊢ program_at hyps_free_loop_program [Zero; x] Zero.
Proof.
  eapply PA_list_exists_loop_nil with (ins := [x]). reflexivity.
Qed.

Lemma PA_hyps_free_intro (ps : list (frm L_arith)) (x : trm L_arith) (hs : trm L_arith)
  (LOOP : PA_context ps ⊢ program_at hyps_free_loop_program [hs; x] Zero)
  : PA_context ps ⊢ program_at hyps_free_program [x; hs] (Succ Zero).
Proof.
  rewrite hyps_free_program_equation. eapply PA_program_compose_intro with (mids := [hs; x]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_list_forall_intro with (ins := [x]); [reflexivity | exact LOOP].
Qed.

Corollary PA_hyps_free_nil (ps : list (frm L_arith)) (x : trm L_arith)
  : PA_context ps ⊢ program_at hyps_free_program [x; Zero] (Succ Zero).
Proof.
  eapply PA_hyps_free_intro. eapply PA_hyps_free_loop_nil.
Qed.

Lemma PA_hyps_free_loop (ps : list (frm L_arith)) (x : trm L_arith) (hs : trm L_arith)
  (FREE : PA_context ps ⊢ program_at hyps_free_program [x; hs] (Succ Zero))
  : PA_context ps ⊢ program_at hyps_free_loop_program [hs; x] Zero.
Proof.
  rewrite hyps_free_program_equation in FREE.
  eapply PA_program_compose_case with (PROVE := FREE); [reflexivity | ].
  intros ps' EXTENDS mids LEN PROJS FORALL. destruct mids as [ | v [ | v' [ | v'' mids]]]; simpl in LEN; try lia.
  eapply PA_list_forall_loop with (ins := [x]); [reflexivity | ].
  eapply program_binary_transport with (t := v) (u := v'); [ | | exact FORALL].
  - eapply BiconditionalE1.
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := FS FZ) (ins := [x; hs]) (out := v). reflexivity.
    + eapply ConjunctionE1. exact PROJS.
  - eapply BiconditionalE1.
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := FZ) (ins := [x; hs]) (out := v'). reflexivity.
    + eapply ConjunctionE1. eapply ConjunctionE2. exact PROJS.
Qed.

Theorem PA_hyps_free_app (ps : list (frm L_arith)) (x : trm L_arith) (hs : trm L_arith) (hs' : trm L_arith) (hs'' : trm L_arith)
  (APP : PA_context ps ⊢ program_at list_app_program [hs; hs'] hs'')
  (FREE : PA_context ps ⊢ program_at hyps_free_program [x; hs] (Succ Zero))
  (FREE' : PA_context ps ⊢ program_at hyps_free_program [x; hs'] (Succ Zero))
  : PA_context ps ⊢ program_at hyps_free_program [x; hs''] (Succ Zero).
Proof.
  eapply PA_hyps_free_intro. eapply PA_list_exists_loop_app with (ins := [x]) (c := hs) (c' := hs'); [reflexivity | exact APP | | ].
  - eapply PA_hyps_free_loop. exact FREE.
  - eapply PA_hyps_free_loop. exact FREE'.
Qed.

Theorem PA_proof_GEN_intro (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (q' : trm L_arith) (x : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (hs : trm L_arith) (c : trm L_arith) (all : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r)
  (RES : PA_context ps ⊢ program_at res_program [hs; c] r)
  (FREE : PA_context ps ⊢ program_at hyps_free_program [x; hs] (Succ Zero))
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [x; c] all)
  (NODE : PA_context ps ⊢ program_at (node2_program 2) [q; x] q')
  (RES' : PA_context ps ⊢ program_at res_program [hs; all] r')
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q'] r'.
Proof.
  eapply PA_proof_check_GEN with (ax := ax) (PR_ax := PR_ax) (q' := q) (x := x) (r := r); [exact NODE | exact CHECK | ].
  eapply PA_rule_GEN_intro with (hs := hs) (c := c) (all := all); [ | | | exact FREE | exact ALL | exact RES'].
  - eapply PA_res_positive. exact RES.
  - eapply ConjunctionE1. eapply PA_res_decode. exact RES.
  - eapply ConjunctionE2. eapply PA_res_decode. exact RES.
Qed.

End GEN_RULE.

#[local] Opaque isPR2_rule_GEN isPR2_hyps_free.

Definition rule_IMP1_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_rule_IMP1).

Definition rule_CP_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_rule_CP).

Lemma PA_proof_body_IMP1 (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (h : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 3))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] c)
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] c')
  (RULE : PA_context ps ⊢ program_at rule_IMP1_program [c; c'] out)
  : PA_context ps ⊢ program_at (proof_body_program ax PR_ax) [q; h] out.
Proof.
  unfold proof_body_program, isPR2_proof_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_l; [reflexivity | ].
    eapply PA_field_test_numeral with (p := tag_program) (n := 0) (m := 3). exact TAG.
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_l; [reflexivity | ].
      eapply PA_field_test_numeral with (p := tag_program) (n := 1) (m := 3). exact TAG.
    + eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_andb_false_l; [reflexivity | ].
        eapply PA_field_test_numeral with (p := tag_program) (n := 2) (m := 3). exact TAG.
      * eapply PA_program_if_true; [reflexivity | | ].
        { eapply PA_program_andb_true; [reflexivity | | ].
          - eapply PA_field_test_numeral with (p := tag_program) (n := 3) (m := 3). exact TAG.
          - eapply PA_field_test_numeral with (p := arity_program) (n := 2) (m := 2). exact ARITY.
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_rule_IMP1) (t := c) (t' := c'); [reflexivity | | | exact RULE].
          - eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Zero); [reflexivity | | | exact CHILD].
            + eapply PA_program_proj_value with (i := FZ). reflexivity.
            + eapply PA_program_const_value with (c := 0). reflexivity.
          - eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Succ Zero); [reflexivity | | | exact CHILD'].
            + eapply PA_program_proj_value with (i := FZ). reflexivity.
            + eapply PA_program_const_value with (c := 1). reflexivity.
        }
Qed.

Lemma PA_proof_body_CP (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (h : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 5))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] c)
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] c')
  (RULE : PA_context ps ⊢ program_at rule_CP_program [c; c'] out)
  : PA_context ps ⊢ program_at (proof_body_program ax PR_ax) [q; h] out.
Proof.
  unfold proof_body_program, isPR2_proof_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_l; [reflexivity | ].
    eapply PA_field_test_numeral with (p := tag_program) (n := 0) (m := 5). exact TAG.
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_l; [reflexivity | ].
      eapply PA_field_test_numeral with (p := tag_program) (n := 1) (m := 5). exact TAG.
    + eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_andb_false_l; [reflexivity | ].
        eapply PA_field_test_numeral with (p := tag_program) (n := 2) (m := 5). exact TAG.
      * eapply PA_program_if_false; [reflexivity | | ].
        { eapply PA_program_andb_false_l; [reflexivity | ].
          eapply PA_field_test_numeral with (p := tag_program) (n := 3) (m := 5). exact TAG.
        }
        { eapply PA_program_if_false; [reflexivity | | ].
          - eapply PA_program_andb_false_r; [reflexivity | ].
            eapply PA_field_test_numeral with (p := arity_program) (n := 3) (m := 2). exact ARITY.
          - eapply PA_program_if_true; [reflexivity | | ].
            + eapply PA_program_andb_true; [reflexivity | | ].
              * eapply PA_field_test_numeral with (p := tag_program) (n := 5) (m := 5). exact TAG.
              * eapply PA_field_test_numeral with (p := arity_program) (n := 2) (m := 2). exact ARITY.
            + eapply PA_program_compose2 with (PR_f := isPR2_rule_CP) (t := c) (t' := c'); [reflexivity | | | exact RULE].
              * eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Zero); [reflexivity | | | exact CHILD].
                { eapply PA_program_proj_value with (i := FZ). reflexivity. }
                { eapply PA_program_const_value with (c := 0). reflexivity. }
              * eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Succ Zero); [reflexivity | | | exact CHILD'].
                { eapply PA_program_proj_value with (i := FZ). reflexivity. }
                { eapply PA_program_const_value with (c := 1). reflexivity. }
        }
Qed.

Section IMP1_CP_RULES.

#[local] Opaque isPR2_proof_body.

Lemma PA_proof_check_from_body (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (out : trm L_arith)
  (BODY : forall h : trm L_arith, PA_context ps ⊢ program_at (proof_body_program ax PR_ax) [q; h] out)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] out.
Proof.
  rewrite proof_check_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program (isPR2_proof_body ax PR_ax))) (ins := [q]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply proves_insert. exact (BODY h).
Qed.

Theorem PA_proof_check_IMP1 (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 3) [c; c'] q)
  (RULE : PA_context ps ⊢ program_at rule_IMP1_program [c; c'] out)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] out.
Proof.
  eapply PA_proof_check_from_body. intros h.
  eapply PA_proof_body_IMP1 with (ax := ax) (PR_ax := PR_ax) (c := c) (c' := c'); [ | | | | exact RULE].
  - eapply PA_node2_tag with (tag := 3). exact NODE.
  - eapply PA_node2_arity. exact NODE.
  - eapply PA_node2_child_zero. exact NODE.
  - eapply PA_node2_child_one. exact NODE.
Qed.

Theorem PA_proof_check_CP (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 5) [c; c'] q)
  (RULE : PA_context ps ⊢ program_at rule_CP_program [c; c'] out)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] out.
Proof.
  eapply PA_proof_check_from_body. intros h.
  eapply PA_proof_body_CP with (ax := ax) (PR_ax := PR_ax) (c := c) (c' := c'); [ | | | | exact RULE].
  - eapply PA_node2_tag with (tag := 5). exact NODE.
  - eapply PA_node2_arity. exact NODE.
  - eapply PA_node2_child_zero. exact NODE.
  - eapply PA_node2_child_one. exact NODE.
Qed.

Lemma PA_rule_IMP1_intro (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith) (out : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at frm_check_program [c'] (Succ Zero))
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'; c] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; imp] imp')
  (RES : PA_context ps ⊢ program_at res_program [Zero; imp'] out)
  : PA_context ps ⊢ program_at rule_IMP1_program [c; c'] out.
Proof.
  unfold rule_IMP1_program, isPR2_rule_IMP1. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := c); [reflexivity | | exact VALID].
      eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := c'); [reflexivity | | exact VALID'].
      eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply PA_program_compose2 with (PR_f := isPR2_res) (t := Zero) (t' := imp'); [reflexivity | | | exact RES].
    + eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c) (t' := imp); [reflexivity | | | exact IMP'].
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c') (t' := c); [reflexivity | | | exact IMP].
        { eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
Qed.

Lemma PA_rule_CP_intro (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (neg : trm L_arith) (neg' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith) (imp'' : trm L_arith) (out : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at frm_check_program [c'] (Succ Zero))
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] neg)
  (NEG' : PA_context ps ⊢ program_at (node1_program 7) [c'] neg')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [neg'; neg] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp')
  (IMP'' : PA_context ps ⊢ program_at (node2_program 8) [imp; imp'] imp'')
  (RES : PA_context ps ⊢ program_at res_program [Zero; imp''] out)
  : PA_context ps ⊢ program_at rule_CP_program [c; c'] out.
Proof.
  unfold rule_CP_program, isPR2_rule_CP. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := c); [reflexivity | | exact VALID].
      eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := c'); [reflexivity | | exact VALID'].
      eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply PA_program_compose2 with (PR_f := isPR2_res) (t := Zero) (t' := imp''); [reflexivity | | | exact RES].
    + eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := imp) (t' := imp'); [reflexivity | | | exact IMP''].
      * eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := neg') (t' := neg); [reflexivity | | | exact IMP].
        { eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := c'); [reflexivity | | exact NEG'].
          eapply PA_program_proj_value with (i := FS FZ). reflexivity.
        }
        { eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := c); [reflexivity | | exact NEG].
          eapply PA_program_proj_value with (i := FZ). reflexivity.
        }
      * eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c) (t' := c'); [reflexivity | | | exact IMP'].
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
        { eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
Qed.

#[local] Opaque isPR2_rule_IMP1 isPR2_rule_CP.

(** The raw MP rule retains the hypothesis-list result. Subsequent GEN
    steps can therefore check the actual list assembled by the checker. *)
Theorem PA_proof_MP_intro (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (q' : trm L_arith) (q'' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (r'' : trm L_arith) (hs : trm L_arith) (hs' : trm L_arith) (hs'' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r)
  (CHECK' : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q'] r')
  (RES : PA_context ps ⊢ program_at res_program [hs; imp] r)
  (RES' : PA_context ps ⊢ program_at res_program [hs'; c] r')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  (APP : PA_context ps ⊢ program_at list_app_program [hs; hs'] hs'')
  (RES'' : PA_context ps ⊢ program_at res_program [hs''; c'] r'')
  (NODE : PA_context ps ⊢ program_at mp_program [q; q'] q'')
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q''] r''.
Proof.
  eapply PA_proof_check_MP with (ax := ax) (PR_ax := PR_ax) (q' := q) (q'' := q') (r := r) (r' := r'); [exact NODE | exact CHECK | exact CHECK' | ].
  eapply PA_rule_MP_intro with (c := c) (c' := c') (imp := imp) (hs := hs) (hs' := hs') (hs'' := hs''); [ | | | | exact IMP | | | exact APP | exact RES''].
  - eapply PA_res_positive. exact RES.
  - eapply PA_res_positive. exact RES'.
  - eapply ConjunctionE2. eapply PA_res_decode. exact RES.
  - eapply ConjunctionE2. eapply PA_res_decode. exact RES'.
  - eapply ConjunctionE1. eapply PA_res_decode. exact RES.
  - eapply ConjunctionE1. eapply PA_res_decode. exact RES'.
Qed.

End IMP1_CP_RULES.

#[local] Opaque isPR2_rule_IMP1 isPR2_rule_CP.

Definition rule_IMP2_program : MuRec 3 :=
  fromPrimRec (isPR_program isPR3_rule_IMP2).

Lemma PA_proof_body_IMP2 (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (h : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 4))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 3))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] c)
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] c')
  (CHILD'' : PA_context ps ⊢ program_at child_program [q; numeral 2] c'')
  (RULE : PA_context ps ⊢ program_at rule_IMP2_program [c; c'; c''] out)
  : PA_context ps ⊢ program_at (proof_body_program ax PR_ax) [q; h] out.
Proof.
  assert (ARITY' : PA_context ps ⊢ program_at (field_test_program arity_program 2) [q; h] Zero).
  { eapply PA_field_test_numeral with (m := 3). exact ARITY. }
  unfold proof_body_program, isPR2_proof_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_r; [reflexivity | exact ARITY'].
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_r; [reflexivity | exact ARITY'].
    + eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_andb_false_r; [reflexivity | exact ARITY'].
      * eapply PA_program_if_false; [reflexivity | | ].
        { eapply PA_program_andb_false_r; [reflexivity | exact ARITY']. }
        { eapply PA_program_if_true; [reflexivity | | ].
          - eapply PA_program_andb_true; [reflexivity | | ].
            + eapply PA_field_test_numeral with (p := tag_program) (n := 4) (m := 4). exact TAG.
            + eapply PA_field_test_numeral with (p := arity_program) (n := 3) (m := 3). exact ARITY.
          - eapply PA_program_compose3 with (PR_f := isPR3_rule_IMP2) (t := c) (t' := c') (t'' := c''); [reflexivity | | | | exact RULE].
            + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Zero); [reflexivity | | | exact CHILD].
              * eapply PA_program_proj_value with (i := FZ). reflexivity.
              * eapply PA_program_const_value with (c := 0). reflexivity.
            + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Succ Zero); [reflexivity | | | exact CHILD'].
              * eapply PA_program_proj_value with (i := FZ). reflexivity.
              * eapply PA_program_const_value with (c := 1). reflexivity.
            + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := numeral 2); [reflexivity | | | exact CHILD''].
              * eapply PA_program_proj_value with (i := FZ). reflexivity.
              * eapply PA_program_const_value with (c := 2). reflexivity.
        }
Qed.

Section IMP2_RULE.

#[local] Opaque isPR2_proof_body.

Theorem PA_proof_check_IMP2 (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 4))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 3))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] c)
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] c')
  (CHILD'' : PA_context ps ⊢ program_at child_program [q; numeral 2] c'')
  (RULE : PA_context ps ⊢ program_at rule_IMP2_program [c; c'; c''] out)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] out.
Proof.
  eapply PA_proof_check_from_body. intros h.
  eapply PA_proof_body_IMP2 with (ax := ax) (PR_ax := PR_ax) (c := c) (c' := c') (c'' := c''); [exact TAG | exact ARITY | exact CHILD | exact CHILD' | exact CHILD'' | exact RULE].
Qed.

Lemma PA_rule_IMP2_intro (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith) (imp'' : trm L_arith) (imp''' : trm L_arith) (imp'''' : trm L_arith) (imp''''' : trm L_arith) (out : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at frm_check_program [c'] (Succ Zero))
  (VALID'' : PA_context ps ⊢ program_at frm_check_program [c''] (Succ Zero))
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'; c''] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; imp] imp')
  (IMP'' : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp'')
  (IMP''' : PA_context ps ⊢ program_at (node2_program 8) [c; c''] imp''')
  (IMP'''' : PA_context ps ⊢ program_at (node2_program 8) [imp''; imp'''] imp'''')
  (IMP''''' : PA_context ps ⊢ program_at (node2_program 8) [imp'; imp''''] imp''''')
  (RES : PA_context ps ⊢ program_at res_program [Zero; imp'''''] out)
  : PA_context ps ⊢ program_at rule_IMP2_program [c; c'; c''] out.
Proof.
  unfold rule_IMP2_program, isPR3_rule_IMP2. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_andb_true; [reflexivity | | ].
      * eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := c); [reflexivity | | exact VALID].
        eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := c'); [reflexivity | | exact VALID'].
        eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := c''); [reflexivity | | exact VALID''].
      eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
  - eapply PA_program_compose2 with (PR_f := isPR2_res) (t := Zero) (t' := imp'''''); [reflexivity | | | exact RES].
    + eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := imp') (t' := imp''''); [reflexivity | | | exact IMP'''''].
      * eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c) (t' := imp); [reflexivity | | | exact IMP'].
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
        { eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c') (t' := c''); [reflexivity | | | exact IMP].
          - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
          - eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
        }
      * eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := imp'') (t' := imp'''); [reflexivity | | | exact IMP''''].
        { eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c) (t' := c'); [reflexivity | | | exact IMP''].
          - eapply PA_program_proj_value with (i := FZ). reflexivity.
          - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c) (t' := c''); [reflexivity | | | exact IMP'''].
          - eapply PA_program_proj_value with (i := FZ). reflexivity.
          - eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
        }
Qed.

End IMP2_RULE.

#[local] Opaque isPR3_rule_IMP2 isPR4_subst_check isPR1_is_trm_code.

Definition one_sigma_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_one_sigma').

Definition rule_FA1_program : MuRec 5 :=
  fromPrimRec (isPR_program isPR5_rule_FA1).

Lemma PA_proof_body_FA1 (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (h : trm L_arith) (c : trm L_arith) (x : trm L_arith) (t : trm L_arith) (c' : trm L_arith) (tr : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 6))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 5))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] c)
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] x)
  (CHILD'' : PA_context ps ⊢ program_at child_program [q; numeral 2] t)
  (CHILD''' : PA_context ps ⊢ program_at child_program [q; numeral 3] c')
  (CHILD'''' : PA_context ps ⊢ program_at child_program [q; numeral 4] tr)
  (RULE : PA_context ps ⊢ program_at rule_FA1_program [c; x; t; c'; tr] out)
  : PA_context ps ⊢ program_at (proof_body_program ax PR_ax) [q; h] out.
Proof.
  assert (ARITY' : PA_context ps ⊢ program_at (field_test_program arity_program 2) [q; h] Zero).
  { eapply PA_field_test_numeral with (m := 5). exact ARITY. }
  unfold proof_body_program, isPR2_proof_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_andb_false_r; [reflexivity | exact ARITY'].
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_andb_false_r; [reflexivity | exact ARITY'].
    + eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_andb_false_r; [reflexivity | exact ARITY'].
      * eapply PA_program_if_false; [reflexivity | | ].
        { eapply PA_program_andb_false_r; [reflexivity | exact ARITY']. }
        { eapply PA_program_if_false; [reflexivity | | ].
          - eapply PA_program_andb_false_r; [reflexivity | ].
            eapply PA_field_test_numeral with (p := arity_program) (n := 3) (m := 5). exact ARITY.
          - eapply PA_program_if_false; [reflexivity | | ].
            + eapply PA_program_andb_false_r; [reflexivity | exact ARITY'].
            + eapply PA_program_if_true; [reflexivity | | ].
              * eapply PA_program_andb_true; [reflexivity | | ].
                { eapply PA_field_test_numeral with (p := tag_program) (n := 6) (m := 6). exact TAG. }
                { eapply PA_field_test_numeral with (p := arity_program) (n := 5) (m := 5). exact ARITY. }
              * eapply PA_program_compose5 with (PR_f := isPR5_rule_FA1) (t := c) (t' := x) (t'' := t) (t''' := c') (t'''' := tr); [reflexivity | | | | | | exact RULE].
                { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Zero); [reflexivity | | | exact CHILD].
                  - eapply PA_program_proj_value with (i := FZ). reflexivity.
                  - eapply PA_program_const_value with (c := 0). reflexivity.
                }
                { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := Succ Zero); [reflexivity | | | exact CHILD'].
                  - eapply PA_program_proj_value with (i := FZ). reflexivity.
                  - eapply PA_program_const_value with (c := 1). reflexivity.
                }
                { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := numeral 2); [reflexivity | | | exact CHILD''].
                  - eapply PA_program_proj_value with (i := FZ). reflexivity.
                  - eapply PA_program_const_value with (c := 2). reflexivity.
                }
                { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := numeral 3); [reflexivity | | | exact CHILD'''].
                  - eapply PA_program_proj_value with (i := FZ). reflexivity.
                  - eapply PA_program_const_value with (c := 3). reflexivity.
                }
                { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := q) (t' := numeral 4); [reflexivity | | | exact CHILD''''].
                  - eapply PA_program_proj_value with (i := FZ). reflexivity.
                  - eapply PA_program_const_value with (c := 4). reflexivity.
                }
        }
Qed.

#[local] Opaque isPR2_proof_body.

Theorem PA_proof_check_FA1 (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (c : trm L_arith) (x : trm L_arith) (t : trm L_arith) (c' : trm L_arith) (tr : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 6))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 5))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] c)
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] x)
  (CHILD'' : PA_context ps ⊢ program_at child_program [q; numeral 2] t)
  (CHILD''' : PA_context ps ⊢ program_at child_program [q; numeral 3] c')
  (CHILD'''' : PA_context ps ⊢ program_at child_program [q; numeral 4] tr)
  (RULE : PA_context ps ⊢ program_at rule_FA1_program [c; x; t; c'; tr] out)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] out.
Proof.
  eapply PA_proof_check_from_body. intros h.
  eapply PA_proof_body_FA1 with (c := c) (x := x) (t := t) (c' := c') (tr := tr); [exact TAG | exact ARITY | exact CHILD | exact CHILD' | exact CHILD'' | exact CHILD''' | exact CHILD'''' | exact RULE].
Qed.

Lemma PA_one_sigma_intro (ps : list (frm L_arith)) (x : trm L_arith) (t : trm L_arith) (e : trm L_arith) (sigma : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; t] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; Zero] sigma)
  : PA_context ps ⊢ program_at one_sigma_program [x; t] sigma.
Proof.
  unfold one_sigma_program, isPR2_one_sigma'. eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := e) (t' := Zero); [reflexivity | | | exact CONS].
  - eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := x) (t' := t); [reflexivity | | | exact PAIR].
    + eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply PA_program_const_value with (c := 0). reflexivity.
Qed.

#[local] Opaque isPR2_one_sigma'.

Lemma PA_rule_FA1_intro (ps : list (frm L_arith)) (c : trm L_arith) (x : trm L_arith) (t : trm L_arith) (c' : trm L_arith) (tr : trm L_arith) (sigma : trm L_arith) (all : trm L_arith) (imp : trm L_arith) (out : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at trm_check_program [t] (Succ Zero))
  (SIGMA : PA_context ps ⊢ program_at one_sigma_program [x; t] sigma)
  (CHECK : PA_context ps ⊢ program_at subst_check_program [sigma; c; c'; tr] (Succ Zero))
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [x; c] all)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [all; c'] imp)
  (RES : PA_context ps ⊢ program_at res_program [Zero; imp] out)
  : PA_context ps ⊢ program_at rule_FA1_program [c; x; t; c'; tr] out.
Proof.
  unfold rule_FA1_program, isPR5_rule_FA1. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_andb_true; [reflexivity | | ].
      * eapply PA_program_compose1 with (PR_f := isPR1_is_frm_code) (t := c); [reflexivity | | exact VALID].
        eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_compose1 with (PR_f := isPR1_is_trm_code) (t := t); [reflexivity | | exact VALID'].
        eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
    + eapply PA_program_compose4 with (PR_f := isPR4_subst_check) (t := sigma) (t' := c) (t'' := c') (t''' := tr); [reflexivity | | | | | exact CHECK].
      * eapply PA_program_compose2 with (PR_f := isPR2_one_sigma') (t := x) (t' := t); [reflexivity | | | exact SIGMA].
        { eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
        { eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity. }
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
      * eapply PA_program_proj_value with (i := FS (FS (FS (FS FZ)))). reflexivity.
  - eapply PA_program_compose2 with (PR_f := isPR2_res) (t := Zero) (t' := imp); [reflexivity | | | exact RES].
    + eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := all) (t' := c'); [reflexivity | | | exact IMP].
      * eapply PA_program_compose2 with (PR_f := isPR2_node2 9) (t := x) (t' := c); [reflexivity | | | exact ALL].
        { eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
      * eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
Qed.

#[local] Opaque isPR5_rule_FA1.

Theorem PA_proof_FA1_intro (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (q : trm L_arith) (c : trm L_arith) (x : trm L_arith) (t : trm L_arith) (c' : trm L_arith) (tr : trm L_arith) (sigma : trm L_arith) (all : trm L_arith) (imp : trm L_arith) (r : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at trm_check_program [t] (Succ Zero))
  (SIGMA : PA_context ps ⊢ program_at one_sigma_program [x; t] sigma)
  (CHECK : PA_context ps ⊢ program_at subst_check_program [sigma; c; c'; tr] (Succ Zero))
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [x; c] all)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [all; c'] imp)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 6))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 5))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] c)
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] x)
  (CHILD'' : PA_context ps ⊢ program_at child_program [q; numeral 2] t)
  (CHILD''' : PA_context ps ⊢ program_at child_program [q; numeral 3] c')
  (CHILD'''' : PA_context ps ⊢ program_at child_program [q; numeral 4] tr)
  (RES : PA_context ps ⊢ program_at res_program [Zero; imp] r)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r.
Proof.
  eapply PA_proof_check_FA1 with (c := c) (x := x) (t := t) (c' := c') (tr := tr); [exact TAG | exact ARITY | exact CHILD | exact CHILD' | exact CHILD'' | exact CHILD''' | exact CHILD'''' | ].
  eapply PA_rule_FA1_intro with (sigma := sigma) (all := all) (imp := imp); [exact VALID | exact VALID' | exact SIGMA | exact CHECK | exact ALL | exact IMP | exact RES].
Qed.

Theorem PA_proof_numeral_FA1 (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (q : trm L_arith) (t : trm L_arith) (c : trm L_arith) (tr : trm L_arith) (e : trm L_arith) (sigma : trm L_arith) (all : trm L_arith) (imp : trm L_arith) (r : trm L_arith)
  (LEN : length ins = n)
  (NUMERAL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins t)
  (PAIR : PA_context ps ⊢ program_at pair_program [numeral x; t] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; Zero] sigma)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins c)
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_FA1_trace n x p f PR))) ins tr)
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [numeral x; numeral (code_frm p)] all)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [all; c] imp)
  (TAG : PA_context ps ⊢ program_at tag_program [q] (numeral 6))
  (ARITY : PA_context ps ⊢ program_at arity_program [q] (numeral 5))
  (CHILD : PA_context ps ⊢ program_at child_program [q; Zero] (numeral (code_frm p)))
  (CHILD' : PA_context ps ⊢ program_at child_program [q; Succ Zero] (numeral x))
  (CHILD'' : PA_context ps ⊢ program_at child_program [q; numeral 2] t)
  (CHILD''' : PA_context ps ⊢ program_at child_program [q; numeral 3] c)
  (CHILD'''' : PA_context ps ⊢ program_at child_program [q; numeral 4] tr)
  (RES : PA_context ps ⊢ program_at res_program [Zero; imp] r)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r.
Proof.
  eapply PA_proof_FA1_intro with (c := numeral (code_frm p)) (x := numeral x) (t := t) (c' := c) (tr := tr) (sigma := sigma) (all := all); [ | | | | exact ALL | exact IMP | exact TAG | exact ARITY | exact CHILD | exact CHILD' | exact CHILD'' | exact CHILD''' | exact CHILD'''' | exact RES].
  - eapply PA_program_numeral with (p := frm_check_program) (xs := VCons 0 (code_frm p) VNil) (m := 1).
    change (MuRecSpec 1 frm_check_program (VCons 0 (code_frm p) VNil) (Nat.b2n true)). rewrite <- is_frm_code_complete with (p := p).
    unfold frm_check_program. eapply fromPrimRec_good. eapply isPR_program_spec.
  - unfold isPR_code_numeral in NUMERAL. rewrite isPR_program_ext in NUMERAL.
    eapply PA_program_compose1_case with (PROVE := NUMERAL); [exact LEN | ]. intros ps' EXTENDS m INPUT NUMERAL'. eapply PA_numeral_code_valid. exact NUMERAL'.
  - eapply PA_one_sigma_intro; [exact PAIR | exact CONS].
  - eapply PA_numeral_FA1_trace_check with (ins := ins) (f := f) (PR := PR); [exact LEN | | exact VALUE | exact TRACE].
    eapply PA_numeral_one_sigma_intro; [exact LEN | exact NUMERAL | exact PAIR | exact CONS].
Qed.

#[local] Opaque isPR2_code_is_free isPR2_rule_FA2.

Lemma PA_hyps_free_code (ps : list (frm L_arith)) (x : trm L_arith) (es : list (trm L_arith)) (hs : trm L_arith)
  (CODE : list_code ps es hs)
  (FREE : forall c : trm L_arith, In c es -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR2_code_is_free)) [x; c] Zero)
  : PA_context ps ⊢ program_at hyps_free_program [x; hs] (Succ Zero).
Proof.
  eapply PA_hyps_free_intro. eapply PA_list_forall_loop_code with (xs := es); [reflexivity | exact CODE | ].
  intros c IN. eapply PA_hyps_free_predicate. eapply FREE. exact IN.
Qed.

#[local] Opaque isPR2_rule_AXM.

(** Closed hypothesis lists allow the existing GEN rule at any variable.
    This formula uses the actual hypothesis-list checker. *)
Definition closed_hyps_template : frm L_arith :=
  All_frm 1 (program_at hyps_free_program [Var_trm 1; Var_trm 0] (Succ Zero)).

Definition closed_hyps_at (hs : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [hs]) closed_hyps_template.

Lemma closed_hyps_template_free (z : ivar)
  (FREE : is_free_in_frm z closed_hyps_template = true)
  : z < 1.
Proof.
  destruct (lt_dec z 1) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z closed_hyps_template = false).
  { unfold closed_hyps_template. destruct (Nat.eq_dec z 1) as [EQ | NE].
    - subst z. rewrite is_free_in_frm_unfold, Nat.eqb_refl, andb_false_r. reflexivity.
    - rewrite is_free_in_frm_unfold. rewrite program_at_fresh; [reflexivity | reflexivity | | reflexivity]. repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary closed_hyps_at_subst (s : subst L_arith) (hs : trm L_arith)
  : subst_frm s (closed_hyps_at hs) = closed_hyps_at (subst_trm s hs).
Proof.
  unfold closed_hyps_at. rewrite subst_list_template by eapply closed_hyps_template_free. reflexivity.
Qed.

Corollary closed_hyps_instantiate (hs : trm L_arith) (x : trm L_arith)
  : subst_frm (cons_subst 1 x (list_subst [hs])) (program_at hyps_free_program [Var_trm 1; Var_trm 0] (Succ Zero)) = program_at hyps_free_program [x; hs] (Succ Zero).
Proof.
  rewrite program_at_subst by reflexivity. reflexivity.
Qed.

Corollary PA_closed_hyps_intro (ps : list (frm L_arith)) (hs : trm L_arith)
  (FREE : forall x : trm L_arith, PA_context ps ⊢ program_at hyps_free_program [x; hs] (Succ Zero))
  : PA_context ps ⊢ closed_hyps_at hs.
Proof.
  unfold closed_hyps_at, closed_hyps_template. eapply PA_All_subst_intro. intros x. rewrite closed_hyps_instantiate. exact (FREE x).
Qed.

Corollary PA_closed_hyps_elim (ps : list (frm L_arith)) (hs : trm L_arith) (x : trm L_arith)
  (CLOSED : PA_context ps ⊢ closed_hyps_at hs)
  : PA_context ps ⊢ program_at hyps_free_program [x; hs] (Succ Zero).
Proof.
  rewrite <- closed_hyps_instantiate. eapply for_All_subst_E. exact CLOSED.
Qed.

Corollary PA_closed_hyps_nil (ps : list (frm L_arith))
  : PA_context ps ⊢ closed_hyps_at Zero.
Proof.
  eapply PA_closed_hyps_intro. intros x. eapply PA_hyps_free_nil.
Qed.

Lemma PA_closed_hyps_app (ps : list (frm L_arith)) (hs : trm L_arith) (hs' : trm L_arith) (hs'' : trm L_arith)
  (APP : PA_context ps ⊢ program_at list_app_program [hs; hs'] hs'')
  (CLOSED : PA_context ps ⊢ closed_hyps_at hs)
  (CLOSED' : PA_context ps ⊢ closed_hyps_at hs')
  : PA_context ps ⊢ closed_hyps_at hs''.
Proof.
  eapply PA_closed_hyps_intro. intros x. eapply PA_hyps_free_app; [exact APP | | ].
  - eapply PA_closed_hyps_elim. exact CLOSED.
  - eapply PA_closed_hyps_elim. exact CLOSED'.
Qed.

Corollary closed_hyps_at_fresh (z : ivar) (hs : trm L_arith)
  (FRESH : is_free_in_trm z hs = false)
  : is_free_in_frm z (closed_hyps_at hs) = false.
Proof.
  unfold closed_hyps_at. eapply list_template_fresh; [eapply closed_hyps_template_free | ]. econs; [exact FRESH | econs].
Qed.

#[local] Opaque closed_hyps_at.

Section CLOSED_PROOFS.

Context (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))).

(** This strengthens checker acceptance with its actual result and closed
    hypotheses, so later proof constructors retain the GEN side condition. *)
Definition closed_proof_matrix (q : trm L_arith) (c : trm L_arith) (hs : trm L_arith) (r : trm L_arith) : frm L_arith :=
  Con_frm (program_at (proof_check_program ax PR_ax) [q] r) (Con_frm (program_at res_program [hs; c] r) (closed_hyps_at hs)).

Lemma closed_proof_matrix_subst (s : subst L_arith) (q : trm L_arith) (c : trm L_arith) (hs : trm L_arith) (r : trm L_arith)
  : subst_frm s (closed_proof_matrix q c hs r) = closed_proof_matrix (subst_trm s q) (subst_trm s c) (subst_trm s hs) (subst_trm s r).
Proof.
  unfold closed_proof_matrix, Con_frm. repeat first [rewrite subst_frm_Neg | rewrite subst_frm_Imp].
  rewrite !program_at_subst by reflexivity. rewrite closed_hyps_at_subst. reflexivity.
Qed.

Lemma closed_proof_matrix_fresh (z : ivar) (q : trm L_arith) (c : trm L_arith) (hs : trm L_arith) (r : trm L_arith)
  (FRESH : Forall (fun t : trm L_arith => is_free_in_trm z t = false) [q; c; hs; r])
  : is_free_in_frm z (closed_proof_matrix q c hs r) = false.
Proof.
  repeat rewrite Forall_cons_iff in FRESH. destruct FRESH as (FRESH & FRESH' & FRESH'' & FRESH''' & NIL).
  assert (CLOSED : is_free_in_frm z (closed_hyps_at hs) = false).
  { eapply closed_hyps_at_fresh. exact FRESH''. }
  assert (CHECK : is_free_in_frm z (program_at (proof_check_program ax PR_ax) [q] r) = false).
  { eapply program_at_fresh; [reflexivity | | exact FRESH''']. econs; [exact FRESH | econs]. }
  assert (RES : is_free_in_frm z (program_at res_program [hs; c] r) = false).
  { eapply program_at_fresh; [reflexivity | | exact FRESH''']. repeat econs; assumption. }
  change ((is_free_in_frm z (program_at (proof_check_program ax PR_ax) [q] r) || (is_free_in_frm z (program_at res_program [hs; c] r) || is_free_in_frm z (closed_hyps_at hs))) = false).
  rewrite CHECK, RES, CLOSED. reflexivity.
Qed.

Definition closed_proof_template : frm L_arith :=
  Exs_frm 2 (Exs_frm 3 (closed_proof_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3))).

Definition closed_proof_at (q : trm L_arith) (c : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [q; c]) closed_proof_template.

Lemma closed_proof_template_free (z : ivar)
  (FREE : is_free_in_frm z closed_proof_template = true)
  : z < 2.
Proof.
  destruct (lt_dec z 2) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z closed_proof_template = false).
  { unfold closed_proof_template. destruct (Nat.eq_dec z 2) as [EQ | NE].
    - subst z. eapply Exs_bound_closed.
    - eapply Exs_not_free. destruct (Nat.eq_dec z 3) as [EQ | NE'].
      + subst z. eapply Exs_bound_closed.
      + eapply Exs_not_free. eapply closed_proof_matrix_fresh. repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary closed_proof_at_subst (s : subst L_arith) (q : trm L_arith) (c : trm L_arith)
  : subst_frm s (closed_proof_at q c) = closed_proof_at (subst_trm s q) (subst_trm s c).
Proof.
  unfold closed_proof_at. rewrite subst_list_template by eapply closed_proof_template_free. reflexivity.
Qed.

Corollary closed_proof_instantiate (q : trm L_arith) (c : trm L_arith) (hs : trm L_arith) (r : trm L_arith)
  : subst_frm (cons_subst 3 r (cons_subst 2 hs (list_subst [q; c]))) (closed_proof_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3)) = closed_proof_matrix q c hs r.
Proof.
  rewrite closed_proof_matrix_subst. reflexivity.
Qed.

Lemma PA_closed_proof_intro (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (hs : trm L_arith) (r : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r)
  (RES : PA_context ps ⊢ program_at res_program [hs; c] r)
  (CLOSED : PA_context ps ⊢ closed_hyps_at hs)
  : PA_context ps ⊢ closed_proof_at q c.
Proof.
  unfold closed_proof_at, closed_proof_template. eapply for_Exs_subst_I with (t := hs). eapply for_Exs_subst_I with (t := r).
  rewrite closed_proof_instantiate. eapply ConjunctionI; [exact CHECK | ]. eapply ConjunctionI; [exact RES | exact CLOSED].
Qed.

Lemma PA_closed_proof_case (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_at q c)
  (CASE : forall hs : trm L_arith, forall r : trm L_arith, PA_context (closed_proof_matrix q c hs r :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold closed_proof_at, closed_proof_template in PROVE. eapply PA_Exs_subst_case with (PROVE := PROVE). intros hs.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros r. rewrite closed_proof_instantiate.
  eapply ImplicationE with (A := closed_proof_matrix q c hs r); [ | eapply proves_insert_hyp].
  do 2 eapply proves_insert. eapply ImplicationI. exact (CASE hs r).
Qed.

Lemma PA_closed_proof_transport (ps : list (frm L_arith)) (q : trm L_arith) (q' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (EQ : PA_context ps ⊢ Eqn_frm q q')
  (EQ' : PA_context ps ⊢ Eqn_frm c c')
  (PROVE : PA_context ps ⊢ closed_proof_at q c)
  : PA_context ps ⊢ closed_proof_at q' c'.
Proof.
  eapply PA_closed_proof_case with (PROVE := PROVE). intros hs r.
  eapply PA_closed_proof_intro with (hs := hs) (r := r).
  - eapply ImplicationE with (A := program_at (proof_check_program ax PR_ax) [q] r).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia]. eapply proves_insert. exact EQ.
    + eapply ConjunctionE1. eapply proves_insert_hyp.
  - eapply program_binary_transport with (t := hs) (u := c); [eapply EquationI | | ].
    + eapply proves_insert. exact EQ'.
    + eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
  - do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Theorem PA_closed_proof_MP (ps : list (frm L_arith)) (q : trm L_arith) (q' : trm L_arith) (q'' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_at q imp)
  (PROVE' : PA_context ps ⊢ closed_proof_at q' c)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  (NODE : PA_context ps ⊢ program_at (node2_program 1) [q; q'] q'')
  : PA_context ps ⊢ closed_proof_at q'' c'.
Proof.
  eapply PA_closed_proof_case with (PROVE := PROVE). intros hs r.
  eapply PA_closed_proof_case with (q := q') (c := c); [ | ].
  { eapply proves_insert. exact PROVE'. }
  intros hs' r'.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_app) (ins := [hs; hs']); [reflexivity | ]. intros hs''.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [hs''; c']); [reflexivity | ]. intros r''.
  set (ps' := program_at res_program [hs''; c'] r'' :: program_at list_app_program [hs; hs'] hs'' :: closed_proof_matrix q' c hs' r' :: closed_proof_matrix q imp hs r :: ps).
  change (PA_context ps' ⊢ closed_proof_at q'' c').
  assert (FIRST : PA_context ps' ⊢ closed_proof_matrix q imp hs r).
  { do 3 eapply proves_insert. eapply proves_insert_hyp. }
  assert (SECOND : PA_context ps' ⊢ closed_proof_matrix q' c hs' r').
  { do 2 eapply proves_insert. eapply proves_insert_hyp. }
  eapply PA_closed_proof_intro with (hs := hs'') (r := r'').
  - eapply PA_proof_MP_intro with (q := q) (q' := q') (r := r) (r' := r') (hs := hs) (hs' := hs') (hs'' := hs'') (c := c) (c' := c') (imp := imp).
    + eapply ConjunctionE1. exact FIRST.
    + eapply ConjunctionE1. exact SECOND.
    + eapply ConjunctionE1. eapply ConjunctionE2. exact FIRST.
    + eapply ConjunctionE1. eapply ConjunctionE2. exact SECOND.
    + do 4 eapply proves_insert. exact IMP.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
    + do 4 eapply proves_insert. exact NODE.
  - eapply proves_insert_hyp.
  - eapply PA_closed_hyps_app with (hs := hs) (hs' := hs').
    + eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply ConjunctionE2. exact FIRST.
    + do 2 eapply ConjunctionE2. exact SECOND.
Qed.

Theorem PA_closed_proof_GEN (ps : list (frm L_arith)) (q : trm L_arith) (q' : trm L_arith) (x : trm L_arith) (c : trm L_arith) (all : trm L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_at q c)
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [x; c] all)
  (NODE : PA_context ps ⊢ program_at (node2_program 2) [q; x] q')
  : PA_context ps ⊢ closed_proof_at q' all.
Proof.
  eapply PA_closed_proof_case with (PROVE := PROVE). intros hs r.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [hs; all]); [reflexivity | ]. intros r'.
  eapply PA_closed_proof_intro with (hs := hs) (r := r').
  - eapply PA_proof_GEN_intro with (q := q) (r := r) (hs := hs) (c := c) (x := x) (all := all).
    + eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
    + eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
    + eapply PA_closed_hyps_elim. eapply proves_insert. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact ALL.
    + do 2 eapply proves_insert. exact NODE.
    + eapply proves_insert_hyp.
  - eapply proves_insert_hyp.
  - eapply proves_insert. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

End CLOSED_PROOFS.

Lemma PA_closed_proof_prf (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (q : trm L_arith) (c : trm L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_at (ax_check A) (ax_check_isPR A) q c)
  : PA_context ps ⊢ program_at (prf_program A) [q; c] (Succ Zero).
Proof.
  eapply PA_closed_proof_case with (PROVE := PROVE). intros hs r.
  eapply PA_prf_intro with (r := r).
  - eapply ConjunctionE1. eapply proves_insert_hyp.
  - eapply PA_res_positive. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
  - eapply ConjunctionE2. eapply PA_res_decode. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Lemma PA_closed_hyps_code (ps : list (frm L_arith)) (hs : list (frm L_arith))
  (CLOSED : forall p : frm L_arith, In p hs -> forall z : ivar, is_free_in_frm z p = false)
  : PA_context ps ⊢ closed_hyps_at (numeral (encode_list id (map code_frm hs))).
Proof.
  eapply PA_closed_hyps_intro. intros x. eapply PA_hyps_free_code with (es := map numeral (map code_frm hs)); [eapply list_code_numerals | ].
  intros c IN. rewrite in_map_iff in IN. destruct IN as (c' & <- & IN). rewrite in_map_iff in IN. destruct IN as (p & <- & IN).
  eapply PA_code_free_closed. intros z. eapply CLOSED. exact IN.
Qed.

Section CLOSED_PROOF_EXISTENCE.

Context (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))).

Definition closed_proof_exists_template : frm L_arith :=
  Exs_frm 1 (closed_proof_at ax PR_ax (Var_trm 1) (Var_trm 0)).

Definition closed_proof_exists (c : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [c]) closed_proof_exists_template.

Lemma closed_proof_exists_template_free (z : ivar)
  (FREE : is_free_in_frm z closed_proof_exists_template = true)
  : z < 1.
Proof.
  destruct (lt_dec z 1) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z closed_proof_exists_template = false).
  { unfold closed_proof_exists_template. destruct (Nat.eq_dec z 1) as [EQ | NE].
    - subst z. eapply Exs_bound_closed.
    - eapply Exs_not_free. unfold closed_proof_at. eapply list_template_fresh; [eapply closed_proof_template_free | ].
      repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary closed_proof_exists_subst (s : subst L_arith) (c : trm L_arith)
  : subst_frm s (closed_proof_exists c) = closed_proof_exists (subst_trm s c).
Proof.
  unfold closed_proof_exists. rewrite subst_list_template by eapply closed_proof_exists_template_free. reflexivity.
Qed.

Corollary closed_proof_exists_instantiate (c : trm L_arith) (q : trm L_arith)
  : subst_frm (cons_subst 1 q (list_subst [c])) (closed_proof_at ax PR_ax (Var_trm 1) (Var_trm 0)) = closed_proof_at ax PR_ax q c.
Proof.
  rewrite closed_proof_at_subst. reflexivity.
Qed.

Lemma PA_closed_proof_exists_intro (ps : list (frm L_arith)) (q : trm L_arith) (c : trm L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_at ax PR_ax q c)
  : PA_context ps ⊢ closed_proof_exists c.
Proof.
  unfold closed_proof_exists, closed_proof_exists_template. eapply for_Exs_subst_I with (t := q).
  rewrite closed_proof_exists_instantiate. exact PROVE.
Qed.

Lemma PA_closed_proof_exists_case (ps : list (frm L_arith)) (c : trm L_arith) (C : frm L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_exists c)
  (CASE : forall q : trm L_arith, PA_context (closed_proof_at ax PR_ax q c :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold closed_proof_exists, closed_proof_exists_template in PROVE.
  eapply PA_Exs_subst_case with (PROVE := PROVE). intros q. rewrite closed_proof_exists_instantiate. exact (CASE q).
Qed.

Lemma PA_closed_proof_exists_transport (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith)
  (EQ : PA_context ps ⊢ Eqn_frm c c')
  (PROVE : PA_context ps ⊢ closed_proof_exists c)
  : PA_context ps ⊢ closed_proof_exists c'.
Proof.
  eapply PA_closed_proof_exists_case with (PROVE := PROVE). intros q.
  eapply PA_closed_proof_exists_intro with (q := q). eapply PA_closed_proof_transport with (q := q) (c := c); [eapply EquationI | | eapply proves_insert_hyp].
  eapply proves_insert. exact EQ.
Qed.

Theorem PA_closed_proof_exists_MP (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_exists imp)
  (PROVE' : PA_context ps ⊢ closed_proof_exists c)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  : PA_context ps ⊢ closed_proof_exists c'.
Proof.
  eapply PA_closed_proof_exists_case with (PROVE := PROVE). intros q.
  eapply PA_closed_proof_exists_case with (c := c).
  - eapply proves_insert. exact PROVE'.
  - intros q'. eapply PA_program_total_case with (p := isPR_program (isPR2_node2 1)) (ins := [q; q']); [reflexivity | ]. intros q''.
    eapply PA_closed_proof_exists_intro with (q := q''). eapply PA_closed_proof_MP with (q := q) (q' := q') (c := c) (imp := imp); [ | | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
    + do 3 eapply proves_insert. exact IMP.
Qed.

Theorem PA_closed_proof_exists_GEN (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (all : trm L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_exists c)
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [x; c] all)
  : PA_context ps ⊢ closed_proof_exists all.
Proof.
  eapply PA_closed_proof_exists_case with (PROVE := PROVE). intros q.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 2)) (ins := [q; x]); [reflexivity | ]. intros q'.
  eapply PA_closed_proof_exists_intro with (q := q'). eapply PA_closed_proof_GEN with (q := q) (x := x) (c := c); [ | | eapply proves_insert_hyp].
  - eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. exact ALL.
Qed.

End CLOSED_PROOF_EXISTENCE.

Lemma PA_closed_proof_exists_Prov (ps : list (frm L_arith)) (T : FolTheory.Theory L_arith) (A : axiomatization T) (s : subst L_arith)
  (PROVE : PA_context ps ⊢ closed_proof_exists (ax_check A) (ax_check_isPR A) (s 1))
  : PA_context ps ⊢ subst_frm s (Prov_frm A).
Proof.
  eapply PA_closed_proof_exists_case with (PROVE := PROVE). intros q.
  eapply PA_Prov_intro with (q := q). eapply PA_closed_proof_prf. eapply proves_insert_hyp.
Qed.
