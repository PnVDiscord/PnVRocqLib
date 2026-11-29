Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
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
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoSyntaxChecking.
Require Import PnV.Godel.PeanoSubstitutionChecking.
Require Import PnV.Godel.PeanoNumeralProofs.
Require Import PnV.Godel.PeanoNumeralEvaluation.
Require Import PnV.Godel.PeanoProofRules.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.

(** ** Term evaluation *)

(** The value component uses the existing interpretation function.
    Its constructor programs are verified inside PA_rec below. *)
Lemma isPR_N_fun (f : arith_function_symbols)
  : isPR (arith_function_arity f) (N_fun f).
Proof.
  destruct f.
  - eapply isPR_ext; [exact isPR1_succ | ].
    introVCons x xs. revert xs. introVNil. reflexivity.
  - eapply isPR_ext; [exact isPR2_add | ].
    introVCons x xs. revert xs. introVCons x' xs. revert xs. introVNil. reflexivity.
  - eapply isPR_ext; [exact isPR2_mul | ].
    introVCons x xs. revert xs. introVCons x' xs. revert xs. introVNil. reflexivity.
Defined.

Fixpoint isPR_interpret_trm (n : nat) (env : Vector.t nat n -> ivar -> nat) (t : trm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) {struct t}
  : isPR n (fun xs : Vector.t nat n => interpret_trm N_structure (env xs) t)
with isPR_interpret_trms (n : nat) (env : Vector.t nat n -> ivar -> nat) (m : nat) (ts : trms L_arith m) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) {struct ts}
  : isPRs n m (fun xs : Vector.t nat n => interpret_trms N_structure (env xs) ts).
Proof.
  - destruct t as [x | f ts | c].
    + exact (PR x).
    + eapply isPR_compose with (h := N_fun f).
      * eapply isPR_interpret_trms. exact PR.
      * eapply isPR_N_fun.
    + destruct c. exact (isPR_const n 0).
  - destruct ts as [ | m t ts].
    + eapply isPRs_nil.
    + eapply isPRs_cons.
      * eapply isPR_interpret_trm. exact PR.
      * eapply isPR_interpret_trms. exact PR.
Defined.

Section EVALUATION_PROGRAMS.

Context (n : nat) (env : Vector.t nat n -> ivar -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)).

Lemma interpret_succ_program (t : trm L_arith)
  : fromPrimRec (isPR_program (isPR_interpret_trm n env (Succ t) PR)) = MR_compose (MRs_cons (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) MRs_nil) MR_succ.
Proof.
  cbv beta iota zeta delta [Succ isPR_interpret_trm isPR_interpret_trms].
  fold isPR_interpret_trm. destruct (isPR_interpret_trm n env t PR). reflexivity.
Qed.

Lemma interpret_plus_program (t : trm L_arith) (t' : trm L_arith)
  : fromPrimRec (isPR_program (isPR_interpret_trm n env (Plus t t') PR)) = MR_compose (MRs_cons (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) (MRs_cons (fromPrimRec (isPR_program (isPR_interpret_trm n env t' PR))) MRs_nil)) (fromPrimRec (isPR_program isPR2_add)).
Proof.
  cbv beta iota zeta delta [Plus isPR_interpret_trm isPR_interpret_trms].
  fold isPR_interpret_trm. destruct (isPR_interpret_trm n env t PR), (isPR_interpret_trm n env t' PR).
  cbv beta iota zeta delta [isPR_N_fun]. destruct isPR2_add. reflexivity.
Qed.

Lemma interpret_mult_program (t : trm L_arith) (t' : trm L_arith)
  : fromPrimRec (isPR_program (isPR_interpret_trm n env (Mult t t') PR)) = MR_compose (MRs_cons (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) (MRs_cons (fromPrimRec (isPR_program (isPR_interpret_trm n env t' PR))) MRs_nil)) (fromPrimRec (isPR_program isPR2_mul)).
Proof.
  cbv beta iota zeta delta [Mult isPR_interpret_trm isPR_interpret_trms].
  fold isPR_interpret_trm. destruct (isPR_interpret_trm n env t PR), (isPR_interpret_trm n env t' PR).
  cbv beta iota zeta delta [isPR_N_fun]. destruct isPR2_mul. reflexivity.
Qed.

#[local] Opaque program_at.

Lemma PA_interpret_succ (ps : list (frm L_arith)) (ins : list (trm L_arith)) (t : trm L_arith) (u : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins u)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env (Succ t) PR))) ins (Succ u).
Proof.
  rewrite interpret_succ_program. eapply PA_program_compose_intro with (mids := [u]); [exact LEN | reflexivity | | eapply PA_program_succ_value].
  eapply ConjunctionI; [exact VALUE | eapply EquationI].
Qed.

Lemma PA_interpret_plus (ps : list (frm L_arith)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins u)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t' PR))) ins u')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env (Plus t t') PR))) ins (Plus u u').
Proof.
  rewrite interpret_plus_program. eapply PA_program_compose_intro with (mids := [u; u']); [exact LEN | reflexivity | | eapply PA_program_add_value].
  eapply ConjunctionI; [exact VALUE | ]. eapply ConjunctionI; [exact VALUE' | eapply EquationI].
Qed.

Lemma PA_interpret_mult (ps : list (frm L_arith)) (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins u)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t' PR))) ins u')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env (Mult t t') PR))) ins (Mult u u').
Proof.
  rewrite interpret_mult_program. eapply PA_program_compose_intro with (mids := [u; u']); [exact LEN | reflexivity | | eapply PA_program_mul_value].
  eapply ConjunctionI; [exact VALUE | ]. eapply ConjunctionI; [exact VALUE' | eapply EquationI].
Qed.

End EVALUATION_PROGRAMS.

Section TERM_VALUES.

Context (n : nat) (env : Vector.t nat n -> ivar -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)).
Context (ps : list (frm L_arith)) (ins : list (trm L_arith)) (s : subst L_arith).
Context (LEN : length ins = n).
Context (VALUES : forall x : ivar, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins (s x)).

#[local] Opaque program_at.

Fixpoint PA_interpret_subst (t : trm L_arith) {struct t}
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins (subst_trm s t)
with PA_interpret_substs (a : nat) (ts : trms L_arith a) {struct ts}
  : trms_all (fun t : trm L_arith => PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins (subst_trm s t)) ts.
Proof.
  - destruct t as [x | f ts | a].
    + exact (VALUES x).
    + pose proof (PA_interpret_substs _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t EQ]. subst ts. simpl trms_all in IHts. destruct IHts as [IH _].
        eapply PA_interpret_succ with (t := t) (u := subst_trm s t); [exact LEN | exact IH].
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        eapply PA_interpret_plus with (t := t) (t' := t') (u := subst_trm s t) (u' := subst_trm s t'); [exact LEN | exact IH | exact IH'].
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        eapply PA_interpret_mult with (t := t) (t' := t') (u := subst_trm s t) (u' := subst_trm s t'); [exact LEN | exact IH | exact IH'].
    + destruct a. change (PA_context ps ⊢ program_at (const_program n 0) ins Zero). eapply PA_program_const_value. exact LEN.
  - destruct ts as [ | a t ts]; simpl trms_all.
    + exact I.
    + split; [eapply PA_interpret_subst | eapply PA_interpret_substs].
Qed.

End TERM_VALUES.

(** Each substituted term has its own environment, so an original term
    and the numeral of its computed value can occur in the same instance. *)
Definition quoted_term_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (t : trm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) : MuRec n :=
  fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x)))).

Section FAMILY_RULES.

Context (ps : list (frm L_arith)) (n : nat) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat).
Context (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x)).
Context (ins : list (trm L_arith)) (LEN : length ins = n).

Theorem PA_quoted_family_transitivity_exists (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 0) (ts 0) (PR 0)) ins u)
  (VALUE' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 1) (ts 1) (PR 1)) ins u')
  (VALUE'' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 2) (ts 2) (PR 2)) ins u'')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u'; u''] c')
  (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [u; u''] c'')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'; c''] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; imp] imp')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) imp'.
Proof.
  eapply PA_quoted_family_instance_exists with (k := 3) (p := transitivity_template) (ts := ts) (env := env) (PR := PR) (q := node 11 []) (QFREE := eq_refl); [exact LEN | | ].
  - eapply Qproof_code_empty with (pf := EQN_TRANS).
  - unfold quoted_term_program in *. cbn [isPR_quantifier_free_subst transitivity_template isPR_code_subst_trm isPR_partial_subst partial_subst nth Nat.ltb Nat.leb].
    eapply PA_node_pair_factory_intro with (t := c) (t' := imp); [exact LEN | | | exact IMP'].
    + eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := c') (t' := c''); [exact LEN | | | exact IMP].
      * eapply PA_node_pair_factory_intro with (t := u') (t' := u''); [exact LEN | exact VALUE' | exact VALUE'' | exact EQN'].
      * eapply PA_node_pair_factory_intro with (t := u) (t' := u''); [exact LEN | exact VALUE | exact VALUE'' | exact EQN''].
Qed.

Theorem PA_quoted_family_succ_cong_exists (u : trm L_arith) (u' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 0) (ts 0) (PR 0)) ins u)
  (VALUE' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 1) (ts 1) (PR 1)) ins u')
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u] v)
  (SUCC' : PA_context ps ⊢ program_at (node1_program 2) [u'] v')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [v; v'] c')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) imp.
Proof.
  eapply PA_quoted_family_instance_exists with (k := 2) (p := Fun_eqAxm (L := L_arith) Succ_sym) (ts := ts) (env := env) (PR := PR) (q := node 12 [0]) (QFREE := eq_refl); [exact LEN | | ].
  - eapply Qproof_code_empty with (pf := EQN_FUN (L := L_arith) Succ_sym).
  - unfold quoted_term_program in *. cbn [isPR_quantifier_free_subst Fun_eqAxm isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst nth Nat.ltb Nat.leb].
    eapply PA_node_pair_factory_intro with (t := c) (t' := c'); [exact LEN | | | exact IMP].
    + eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := v) (t' := v'); [exact LEN | | | exact EQN'].
      * eapply PA_node_single_factory_intro with (t := u); [exact LEN | exact VALUE | exact SUCC].
      * eapply PA_node_single_factory_intro with (t := u'); [exact LEN | exact VALUE' | exact SUCC'].
Qed.

Theorem PA_quoted_family_binary_cong_exists (mul : bool) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (u''' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 2) (ts 2) (PR 2)) ins u)
  (VALUE' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 3) (ts 3) (PR 3)) ins u')
  (VALUE'' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 0) (ts 0) (PR 0)) ins u'')
  (VALUE''' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 1) (ts 1) (PR 1)) ins u''')
  (PLUS : PA_context ps ⊢ program_at (node2_program (if mul then 4 else 3)) [u; u''] v)
  (PLUS' : PA_context ps ⊢ program_at (node2_program (if mul then 4 else 3)) [u'; u'''] v')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u''; u'''] c')
  (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [v; v'] c'')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'; c''] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; imp] imp')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) imp'.
Proof.
  destruct mul; [eapply PA_quoted_family_instance_exists with (k := 4) (p := Fun_eqAxm (L := L_arith) Mult_sym) (ts := ts) (env := env) (PR := PR) (q := node 12 [2]) (QFREE := eq_refl) | eapply PA_quoted_family_instance_exists with (k := 4) (p := Fun_eqAxm (L := L_arith) Plus_sym) (ts := ts) (env := env) (PR := PR) (q := node 12 [1]) (QFREE := eq_refl)].
  1, 4: exact LEN.
  1: eapply Qproof_code_empty with (pf := EQN_FUN (L := L_arith) Mult_sym).
  2: eapply Qproof_code_empty with (pf := EQN_FUN (L := L_arith) Plus_sym).
  all: unfold quoted_term_program in *; cbn [isPR_quantifier_free_subst Fun_eqAxm isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst Nat.ltb Nat.leb].
  all: eapply PA_node_pair_factory_intro with (t := c) (t' := imp); [exact LEN | | | exact IMP'].
  1, 3: eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact EQN].
  all: eapply PA_node_pair_factory_intro with (t := c') (t' := c''); [exact LEN | | | exact IMP].
  1, 3: eapply PA_node_pair_factory_intro with (t := u'') (t' := u'''); [exact LEN | exact VALUE'' | exact VALUE''' | exact EQN'].
  all: eapply PA_node_pair_factory_intro with (t := v) (t' := v'); [exact LEN | | | exact EQN''].
  1, 3: eapply PA_node_pair_factory_intro with (t := u) (t' := u''); [exact LEN | exact VALUE | exact VALUE'' | exact PLUS].
  all: eapply PA_node_pair_factory_intro with (t := u') (t' := u'''); [exact LEN | exact VALUE' | exact VALUE''' | exact PLUS'].
Qed.

End FAMILY_RULES.

Section FAMILY_DERIVED_RULES.

Context (ps : list (frm L_arith)) (n : nat) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat).
Context (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x)).
Context (ins : list (trm L_arith)) (LEN : length ins = n).

Theorem PA_quoted_family_transitivity_apply (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 0) (ts 0) (PR 0)) ins u)
  (VALUE' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 1) (ts 1) (PR 1)) ins u')
  (VALUE'' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 2) (ts 2) (PR 2)) ins u'')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u'; u''] c')
  (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [u; u''] c'')
  (PROVE : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c)
  (PROVE' : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c''.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'; c'']); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; imp]); [reflexivity | ]. intros imp'.
  eapply PA_closed_proof_exists_MP with (c := c') (imp := imp).
  - eapply PA_closed_proof_exists_MP with (c := c) (imp := imp'); [ | | eapply proves_insert_hyp].
    + eapply PA_quoted_family_transitivity_exists with (ts := ts) (env := env) (PR := PR) (ins := ins) (u := u) (u' := u') (u'' := u'') (c := c) (c' := c') (c'' := c'') (imp := imp); [exact LEN | | | | | | | | ].
      * do 2 eapply proves_insert. exact VALUE.
      * do 2 eapply proves_insert. exact VALUE'.
      * do 2 eapply proves_insert. exact VALUE''.
      * do 2 eapply proves_insert. exact EQN.
      * do 2 eapply proves_insert. exact EQN'.
      * do 2 eapply proves_insert. exact EQN''.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact PROVE.
  - do 2 eapply proves_insert. exact PROVE'.
  - eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_quoted_family_binary_cong_apply (mul : bool) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (u''' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 2) (ts 2) (PR 2)) ins u)
  (VALUE' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 3) (ts 3) (PR 3)) ins u')
  (VALUE'' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 0) (ts 0) (PR 0)) ins u'')
  (VALUE''' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 1) (ts 1) (PR 1)) ins u''')
  (PLUS : PA_context ps ⊢ program_at (node2_program (if mul then 4 else 3)) [u; u''] v)
  (PLUS' : PA_context ps ⊢ program_at (node2_program (if mul then 4 else 3)) [u'; u'''] v')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u''; u'''] c')
  (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [v; v'] c'')
  (PROVE : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c)
  (PROVE' : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c''.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'; c'']); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; imp]); [reflexivity | ]. intros imp'.
  eapply PA_closed_proof_exists_MP with (c := c') (imp := imp).
  - eapply PA_closed_proof_exists_MP with (c := c) (imp := imp'); [ | | eapply proves_insert_hyp].
    + eapply PA_quoted_family_binary_cong_exists with (ts := ts) (env := env) (PR := PR) (ins := ins) (mul := mul) (u := u) (u' := u') (u'' := u'') (u''' := u''') (v := v) (v' := v') (c := c) (c' := c') (c'' := c'') (imp := imp); [exact LEN | | | | | | | | | | | ].
      * do 2 eapply proves_insert. exact VALUE.
      * do 2 eapply proves_insert. exact VALUE'.
      * do 2 eapply proves_insert. exact VALUE''.
      * do 2 eapply proves_insert. exact VALUE'''.
      * do 2 eapply proves_insert. exact PLUS.
      * do 2 eapply proves_insert. exact PLUS'.
      * do 2 eapply proves_insert. exact EQN.
      * do 2 eapply proves_insert. exact EQN'.
      * do 2 eapply proves_insert. exact EQN''.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact PROVE.
  - do 2 eapply proves_insert. exact PROVE'.
  - eapply proves_insert. eapply proves_insert_hyp.
Qed.

End FAMILY_DERIVED_RULES.

Section TERM_EVALUATION.

Context (n : nat) (env : Vector.t nat n -> ivar -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)).

#[local] Opaque numeral_program isPR_code_numeral numeral_binary_witness isPR2_numeral_add_code isPR2_numeral_mul_code.

Definition term_evaluation_at (t : trm L_arith) (ins : list (trm L_arith)) (m : trm L_arith) (u : trm L_arith) (v : trm L_arith) (c : trm L_arith) : frm L_arith :=
  Con_frm (program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins m) (Con_frm (program_at (quoted_term_program n env t PR) ins u) (Con_frm (program_at numeral_program [m] v) (Con_frm (program_at (node2_program 6) [u; v] c) (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c)))).

Lemma PA_term_evaluation_intro (ps : list (frm L_arith)) (t : trm L_arith) (ins : list (trm L_arith)) (m : trm L_arith) (u : trm L_arith) (v : trm L_arith) (c : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins m)
  (QUOTE : PA_context ps ⊢ program_at (quoted_term_program n env t PR) ins u)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [m] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; v] c)
  (PROVE : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c)
  : PA_context ps ⊢ term_evaluation_at t ins m u v c.
Proof.
  unfold term_evaluation_at. eapply ConjunctionI; [exact VALUE | ]. eapply ConjunctionI; [exact QUOTE | ].
  eapply ConjunctionI; [exact NUMERAL | ]. eapply ConjunctionI; [exact EQN | exact PROVE].
Qed.

Lemma PA_term_evaluation_var (ps : list (frm L_arith)) (x : ivar) (ins : list (trm L_arith)) (m : trm L_arith) (u : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins m)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [m] u)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u] c)
  : PA_context ps ⊢ term_evaluation_at (Var_trm x) ins m u u c.
Proof.
  eapply PA_term_evaluation_intro; [exact VALUE | | exact NUMERAL | exact EQN | ].
  - unfold quoted_term_program. simpl isPR_code_subst_trm. eapply PA_code_numeral_intro with (ps := ps) (n := n) (f := fun xs : Vector.t nat n => env xs x) (PR := PR x) (ins := ins) (t := m) (c := u); [exact LEN | exact VALUE | exact NUMERAL].
  - eapply PA_numeral_refl_exists with (t := m) (u := u); [exact NUMERAL | exact EQN].
Qed.

Lemma PA_term_evaluation_zero (ps : list (frm L_arith)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [numeral (node 1 []); numeral (node 1 [])] c)
  : PA_context ps ⊢ term_evaluation_at Zero ins Zero (numeral (node 1 [])) (numeral (node 1 [])) c.
Proof.
  eapply PA_term_evaluation_intro; [ | | eapply PA_numeral_zero | exact EQN | ].
  - change (PA_context ps ⊢ program_at (const_program n 0) ins Zero). eapply PA_program_const_value. exact LEN.
  - change (PA_context ps ⊢ program_at (const_program n (node 1 [])) ins (numeral (node 1 []))). eapply PA_program_const_value. exact LEN.
  - eapply PA_numeral_refl_exists with (t := Zero) (u := numeral (node 1 [])); [eapply PA_numeral_zero | exact EQN].
Qed.

Lemma PA_term_evaluation_succ (ps : list (frm L_arith)) (t : trm L_arith) (ins : list (trm L_arith)) (m : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (EVAL : PA_context ps ⊢ term_evaluation_at t ins m u v c)
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u] u')
  (SUCC' : PA_context ps ⊢ program_at (node1_program 2) [v] v')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u'; v'] c')
  : PA_context ps ⊢ term_evaluation_at (Succ t) ins (Succ m) u' v' c'.
Proof.
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins m).
  { eapply ConjunctionE1. exact EVAL. }
  assert (QUOTE : PA_context ps ⊢ program_at (quoted_term_program n env t PR) ins u).
  { eapply ConjunctionE1. eapply ConjunctionE2. exact EVAL. }
  assert (NUMERAL : PA_context ps ⊢ program_at numeral_program [m] v).
  { eapply ConjunctionE1. do 2 eapply ConjunctionE2. exact EVAL. }
  eapply PA_term_evaluation_intro; [ | | | exact EQN | ].
  - eapply PA_interpret_succ with (u := m); [exact LEN | exact VALUE].
  - unfold quoted_term_program. eapply PA_code_subst_succ_intro with (c := u); [exact LEN | exact QUOTE | exact SUCC].
  - eapply PA_numeral_succ with (c := v); [exact NUMERAL | exact SUCC'].
  - eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; c']); [reflexivity | ]. intros imp.
    eapply PA_closed_proof_exists_MP with (c := c) (imp := imp); [ | | eapply proves_insert_hyp].
    + eapply PA_quoted_family_succ_cong_exists with (ts := fun z : ivar => match z with O => t | S _ => Var_trm 0 end) (env := fun xs : Vector.t nat n => fun z : ivar => fun x : ivar => match z with O => env xs x | S _ => interpret_trm N_structure (env xs) t end) (PR := fun z : ivar => match z as z' return forall x : ivar, isPR n (fun xs : Vector.t nat n => match z' with O => env xs x | S _ => interpret_trm N_structure (env xs) t end) with O => PR | S _ => fun _ : ivar => isPR_interpret_trm n env t PR end) (u := u) (u' := v) (v := u') (v' := v') (c := c) (c' := c'); [exact LEN | | | | | | | eapply proves_insert_hyp].
      * eapply proves_insert. exact QUOTE.
      * unfold quoted_term_program. simpl isPR_code_subst_trm. eapply PA_code_numeral_intro with (n := n) (f := fun xs : Vector.t nat n => interpret_trm N_structure (env xs) t) (PR := isPR_interpret_trm n env t PR) (ins := ins) (t := m) (c := v); [exact LEN | | ].
        { eapply proves_insert. exact VALUE. }
        { eapply proves_insert. exact NUMERAL. }
      * eapply proves_insert. exact SUCC.
      * eapply proves_insert. exact SUCC'.
      * eapply proves_insert. eapply ConjunctionE1. do 3 eapply ConjunctionE2. exact EVAL.
      * eapply proves_insert. exact EQN.
    + eapply proves_insert. do 4 eapply ConjunctionE2. exact EVAL.
Qed.

Lemma PA_term_evaluation_binary_cong (ps : list (frm L_arith)) (mul : bool) (t : trm L_arith) (t' : trm L_arith) (ins : list (trm L_arith)) (m : trm L_arith) (m' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (v'' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (LEN : length ins = n)
  (EVAL : PA_context ps ⊢ term_evaluation_at t ins m u v c)
  (EVAL' : PA_context ps ⊢ term_evaluation_at t' ins m' u' v' c')
  (BINARY : PA_context ps ⊢ program_at (node2_program (if mul then 4 else 3)) [u; u'] u'')
  (BINARY' : PA_context ps ⊢ program_at (node2_program (if mul then 4 else 3)) [v; v'] v'')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u''; v''] c'')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c''.
Proof.
  eapply PA_quoted_family_binary_cong_apply with (mul := mul) (ts := fun z : ivar => nth z [t'; Var_trm 0; t; Var_trm 0] (Var_trm 0)) (env := fun xs : Vector.t nat n => fun z : ivar => fun x : ivar => match z with 0 => env xs x | 1 => interpret_trm N_structure (env xs) t' | 2 => env xs x | _ => interpret_trm N_structure (env xs) t end) (PR := fun z : ivar => fun x : ivar => match z as z' return isPR n (fun xs : Vector.t nat n => match z' with 0 => env xs x | 1 => interpret_trm N_structure (env xs) t' | 2 => env xs x | _ => interpret_trm N_structure (env xs) t end) with 0 => PR x | 1 => isPR_interpret_trm n env t' PR | 2 => PR x | _ => isPR_interpret_trm n env t PR end) (ins := ins) (u := u) (u' := v) (u'' := u') (u''' := v') (v := u'') (v' := v'') (c := c) (c' := c'); [exact LEN | | | | | exact BINARY | exact BINARY' | | | exact EQN | | ].
  - eapply ConjunctionE1. eapply ConjunctionE2. exact EVAL.
  - unfold quoted_term_program. simpl isPR_code_subst_trm.
    eapply PA_code_numeral_intro with (n := n) (f := fun xs : Vector.t nat n => interpret_trm N_structure (env xs) t) (PR := isPR_interpret_trm n env t PR) (ins := ins) (t := m) (c := v); [exact LEN | | ].
    + eapply ConjunctionE1. exact EVAL.
    + eapply ConjunctionE1. do 2 eapply ConjunctionE2. exact EVAL.
  - eapply ConjunctionE1. eapply ConjunctionE2. exact EVAL'.
  - unfold quoted_term_program. simpl isPR_code_subst_trm.
    eapply PA_code_numeral_intro with (n := n) (f := fun xs : Vector.t nat n => interpret_trm N_structure (env xs) t') (PR := isPR_interpret_trm n env t' PR) (ins := ins) (t := m') (c := v'); [exact LEN | | ].
    + eapply ConjunctionE1. exact EVAL'.
    + eapply ConjunctionE1. do 2 eapply ConjunctionE2. exact EVAL'.
  - eapply ConjunctionE1. do 3 eapply ConjunctionE2. exact EVAL.
  - eapply ConjunctionE1. do 3 eapply ConjunctionE2. exact EVAL'.
  - do 4 eapply ConjunctionE2. exact EVAL.
  - do 4 eapply ConjunctionE2. exact EVAL'.
Qed.

Lemma PA_term_evaluation_binary (ps : list (frm L_arith)) (mul : bool) (t : trm L_arith) (t' : trm L_arith) (ins : list (trm L_arith)) (m : trm L_arith) (m' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (v'' : trm L_arith) (v''' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (LEN : length ins = n)
  (EVAL : PA_context ps ⊢ term_evaluation_at t ins m u v c)
  (EVAL' : PA_context ps ⊢ term_evaluation_at t' ins m' u' v' c')
  (BINARY : PA_context ps ⊢ program_at (node2_program (if mul then 4 else 3)) [u; u'] u'')
  (BINARY' : PA_context ps ⊢ program_at (node2_program (if mul then 4 else 3)) [v; v'] v'')
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [(if mul then Mult else Plus) m m'] v''')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u''; v'''] c'')
  : PA_context ps ⊢ term_evaluation_at ((if mul then Mult else Plus) t t') ins ((if mul then Mult else Plus) m m') u'' v''' c''.
Proof.
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env ((if mul then Mult else Plus) t t') PR))) ins ((if mul then Mult else Plus) m m')).
  { destruct mul; [eapply PA_interpret_mult | eapply PA_interpret_plus]; [exact LEN | | | exact LEN | | ].
    1, 3: eapply ConjunctionE1; exact EVAL.
    all: eapply ConjunctionE1; exact EVAL'.
  }
  assert (QUOTE : PA_context ps ⊢ program_at (quoted_term_program n env ((if mul then Mult else Plus) t t') PR) ins u'').
  { unfold quoted_term_program. destruct mul; [eapply PA_code_subst_mult_intro with (c := u) (c' := u') | eapply PA_code_subst_plus_intro with (c := u) (c' := u')]; [exact LEN | | | exact BINARY | exact LEN | | | exact BINARY].
    1, 3: eapply ConjunctionE1; eapply ConjunctionE2; exact EVAL.
    all: eapply ConjunctionE1; eapply ConjunctionE2; exact EVAL'.
  }
  eapply PA_term_evaluation_intro; [exact VALUE | exact QUOTE | exact NUMERAL | exact EQN | ].
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u''; v'']); [reflexivity | ]. intros d.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v''; v''']); [reflexivity | ]. intros d'.
  eapply PA_quoted_family_transitivity_apply with (ts := fun z : ivar => match z with 0 => (if mul then Mult else Plus) t t' | 1 => (if mul then Mult else Plus) (Var_trm 0) (Var_trm 1) | _ => Var_trm 0 end) (env := fun xs : Vector.t nat n => fun z : ivar => fun x : ivar => match z with 0 => env xs x | 1 => match x with O => interpret_trm N_structure (env xs) t | S _ => interpret_trm N_structure (env xs) t' end | _ => interpret_trm N_structure (env xs) ((if mul then Mult else Plus) t t') end) (PR := fun z : ivar => fun x : ivar => match z as z' return isPR n (fun xs : Vector.t nat n => match z' with 0 => env xs x | 1 => match x with O => interpret_trm N_structure (env xs) t | S _ => interpret_trm N_structure (env xs) t' end | _ => interpret_trm N_structure (env xs) ((if mul then Mult else Plus) t t') end) with 0 => PR x | 1 => match x as x' return isPR n (fun xs : Vector.t nat n => match x' with O => interpret_trm N_structure (env xs) t | S _ => interpret_trm N_structure (env xs) t' end) with O => isPR_interpret_trm n env t PR | S _ => isPR_interpret_trm n env t' PR end | _ => isPR_interpret_trm n env ((if mul then Mult else Plus) t t') PR end) (ins := ins) (u := u'') (u' := v'') (u'' := v''') (c := d) (c' := d'); [exact LEN | | | | | eapply proves_insert_hyp | | | ].
  - do 2 eapply proves_insert. exact QUOTE.
  - unfold quoted_term_program. destruct mul; [eapply PA_code_subst_mult_intro with (c := v) (c' := v') | eapply PA_code_subst_plus_intro with (c := v) (c' := v')]; [exact LEN | | | | exact LEN | | | ].
    3, 6: do 2 eapply proves_insert; exact BINARY'.
    1, 3: eapply PA_code_numeral_intro with (n := n) (f := fun xs : Vector.t nat n => interpret_trm N_structure (env xs) t) (PR := isPR_interpret_trm n env t PR) (ins := ins) (t := m) (c := v); [exact LEN | | ].
    1, 3: do 2 eapply proves_insert; eapply ConjunctionE1; exact EVAL.
    1, 2: do 2 eapply proves_insert; eapply ConjunctionE1; do 2 eapply ConjunctionE2; exact EVAL.
    all: eapply PA_code_numeral_intro with (n := n) (f := fun xs : Vector.t nat n => interpret_trm N_structure (env xs) t') (PR := isPR_interpret_trm n env t' PR) (ins := ins) (t := m') (c := v'); [exact LEN | | ].
    1, 3: do 2 eapply proves_insert; eapply ConjunctionE1; exact EVAL'.
    all: do 2 eapply proves_insert; eapply ConjunctionE1; do 2 eapply ConjunctionE2; exact EVAL'.
  - unfold quoted_term_program. simpl isPR_code_subst_trm.
    eapply PA_code_numeral_intro with (n := n) (f := fun xs : Vector.t nat n => interpret_trm N_structure (env xs) ((if mul then Mult else Plus) t t')) (PR := isPR_interpret_trm n env ((if mul then Mult else Plus) t t') PR) (ins := ins) (t := (if mul then Mult else Plus) m m') (c := v'''); [exact LEN | | ].
    + do 2 eapply proves_insert. exact VALUE.
    + do 2 eapply proves_insert. exact NUMERAL.
  - eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. exact EQN.
  - eapply PA_term_evaluation_binary_cong with (mul := mul) (t := t) (t' := t') (ins := ins) (m := m) (m' := m') (u := u) (u' := u') (u'' := u'') (v := v) (v' := v') (v'' := v'') (c := c) (c' := c'); [exact LEN | | | | | ].
    + do 2 eapply proves_insert. exact EVAL.
    + do 2 eapply proves_insert. exact EVAL'.
    + do 2 eapply proves_insert. exact BINARY.
    + do 2 eapply proves_insert. exact BINARY'.
    + eapply proves_insert. eapply proves_insert_hyp.
  - destruct mul; [eapply PA_numeral_binary_exists with (p := isPR_program isPR2_numeral_mul_code) (tag := 4) (op := Mult) (t := m) (t' := m') (u := v) (u' := v') (u'' := v''') (v := v'') | eapply PA_numeral_binary_exists with (p := isPR_program isPR2_numeral_add_code) (tag := 3) (op := Plus) (t := m) (t' := m') (u := v) (u' := v') (u'' := v''') (v := v'')].
    1: exact subst_trm_Mult.
    1: fold numeral_mul_program.
    1: fold numeral_mul_witness.
    1: eapply PA_numeral_mul_witness_at with (t := m) (t' := m').
    6: exact subst_trm_Plus.
    6: fold numeral_add_program.
    6: fold numeral_add_witness.
    6: eapply PA_numeral_add_witness_at with (t := m) (t' := m').
    1, 6: do 2 eapply proves_insert; eapply ConjunctionE1; do 2 eapply ConjunctionE2; exact EVAL.
    1, 5: do 2 eapply proves_insert; eapply ConjunctionE1; do 2 eapply ConjunctionE2; exact EVAL'.
    1, 4: do 2 eapply proves_insert; exact NUMERAL.
    1, 3: do 2 eapply proves_insert; exact BINARY'.
    all: eapply proves_insert_hyp.
Qed.

Lemma PA_term_evaluation_binary_case (ps : list (frm L_arith)) (mul : bool) (t : trm L_arith) (t' : trm L_arith) (ins : list (trm L_arith)) (C : frm L_arith)
  (LEN : length ins = n)
  (FIRST : forall ps' : list (frm L_arith), forall C' : frm L_arith, (forall m : trm L_arith, forall u : trm L_arith, forall v : trm L_arith, forall c : trm L_arith, PA_context (term_evaluation_at t ins m u v c :: ps') ⊢ C') -> PA_context ps' ⊢ C')
  (SECOND : forall ps' : list (frm L_arith), forall C' : frm L_arith, (forall m : trm L_arith, forall u : trm L_arith, forall v : trm L_arith, forall c : trm L_arith, PA_context (term_evaluation_at t' ins m u v c :: ps') ⊢ C') -> PA_context ps' ⊢ C')
  (CASE : forall m : trm L_arith, forall u : trm L_arith, forall v : trm L_arith, forall c : trm L_arith, PA_context (term_evaluation_at ((if mul then Mult else Plus) t t') ins m u v c :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply FIRST. intros m u v c. eapply SECOND. intros m' u' v' c'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 (if mul then 4 else 3))) (ins := [u; u']); [reflexivity | ]. intros u''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 (if mul then 4 else 3))) (ins := [v; v']); [reflexivity | ]. intros v''.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [(if mul then Mult else Plus) m m']); [reflexivity | ]. intros v'''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u''; v''']); [reflexivity | ]. intros c''.
  eapply ImplicationE with (A := term_evaluation_at ((if mul then Mult else Plus) t t') ins ((if mul then Mult else Plus) m m') u'' v''' c'').
  - do 6 eapply proves_insert. eapply ImplicationI. exact (CASE ((if mul then Mult else Plus) m m') u'' v''' c'').
  - eapply PA_term_evaluation_binary with (m := m) (m' := m') (u := u) (u' := u') (v := v) (v' := v') (v'' := v'') (c := c) (c' := c'); [exact LEN | | | | | | eapply proves_insert_hyp].
    + do 5 eapply proves_insert. eapply proves_insert_hyp.
    + do 4 eapply proves_insert. eapply proves_insert_hyp.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

(** Structural recursion is on the fixed arithmetic syntax. Every numeric
    value and every proof code is quantified within the PA_rec derivation. *)
Fixpoint PA_term_evaluation_case (t : trm L_arith) {struct t}
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall C : frm L_arith, length ins = n -> (forall m : trm L_arith, forall u : trm L_arith, forall v : trm L_arith, forall c : trm L_arith, PA_context (term_evaluation_at t ins m u v c :: ps) ⊢ C) -> PA_context ps ⊢ C
with PA_term_evaluations_case (a : nat) (ts : trms L_arith a) {struct ts}
  : trms_all (fun t : trm L_arith => forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall C : frm L_arith, length ins = n -> (forall m : trm L_arith, forall u : trm L_arith, forall v : trm L_arith, forall c : trm L_arith, PA_context (term_evaluation_at t ins m u v c :: ps) ⊢ C) -> PA_context ps ⊢ C) ts.
Proof.
  - destruct t as [x | f ts | a]; intros ps ins C LEN CASE.
    + eapply PA_program_total_case with (p := isPR_program (PR x)) (ins := ins); [exact LEN | ]. intros m.
      eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [m]); [reflexivity | ]. intros u.
      eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u; u]); [reflexivity | ]. intros c.
      eapply ImplicationE with (A := term_evaluation_at (Var_trm x) ins m u u c).
      * do 3 eapply proves_insert. eapply ImplicationI. exact (CASE m u u c).
      * eapply PA_term_evaluation_var; [exact LEN | | | eapply proves_insert_hyp].
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert_hyp. }
    + pose proof (PA_term_evaluations_case _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t EQ]. subst ts. simpl trms_all in IHts. destruct IHts as [IH _].
        eapply IH with (ins := ins); [exact LEN | ]. intros m u v c. change (PA_context (term_evaluation_at t ins m u v c :: ps) ⊢ C).
        eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u]); [reflexivity | ]. intros u'.
        eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [v]); [reflexivity | ]. intros v'.
        eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u'; v']); [reflexivity | ]. intros c'.
        eapply ImplicationE with (A := term_evaluation_at (Succ t) ins (Succ m) u' v' c').
        { do 4 eapply proves_insert. eapply ImplicationI. exact (CASE (Succ m) u' v' c'). }
        { eapply PA_term_evaluation_succ with (u := u) (v := v) (c := c); [exact LEN | | | | eapply proves_insert_hyp].
          - do 3 eapply proves_insert. eapply proves_insert_hyp.
          - do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply proves_insert. eapply proves_insert_hyp.
        }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        eapply PA_term_evaluation_binary_case with (mul := false); [exact LEN | | | exact CASE].
        { intros ps' C' CASE'. eapply IH; [exact LEN | exact CASE']. }
        { intros ps' C' CASE'. eapply IH'; [exact LEN | exact CASE']. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        eapply PA_term_evaluation_binary_case with (mul := true); [exact LEN | | | exact CASE].
        { intros ps' C' CASE'. eapply IH; [exact LEN | exact CASE']. }
        { intros ps' C' CASE'. eapply IH'; [exact LEN | exact CASE']. }
    + destruct a. eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [numeral (node 1 []); numeral (node 1 [])]); [reflexivity | ]. intros c.
      eapply ImplicationE with (A := term_evaluation_at Zero ins Zero (numeral (node 1 [])) (numeral (node 1 [])) c).
      * eapply proves_insert. eapply ImplicationI. exact (CASE Zero (numeral (node 1 [])) (numeral (node 1 [])) c).
      * eapply PA_term_evaluation_zero; [exact LEN | eapply proves_insert_hyp].
  - destruct ts as [ | a t ts]; simpl trms_all.
    + exact I.
    + split; [eapply PA_term_evaluation_case | eapply PA_term_evaluations_case].
Qed.

Theorem PA_term_evaluation_proof (ps : list (frm L_arith)) (t : trm L_arith) (ins : list (trm L_arith)) (m : trm L_arith) (u : trm L_arith) (v : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins m)
  (QUOTE : PA_context ps ⊢ program_at (quoted_term_program n env t PR) ins u)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [m] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; v] c)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.
Proof.
  eapply PA_term_evaluation_case with (t := t) (ins := ins); [exact LEN | ]. intros m' u' v' c'.
  set (ps' := term_evaluation_at t ins m' u' v' c' :: ps).
  assert (SAME : PA_context ps' ⊢ Eqn_frm m' m).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact VALUE. }
    eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins m').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
    - eapply ConjunctionE1. eapply proves_insert_hyp.
  }
  assert (SAME' : PA_context ps' ⊢ Eqn_frm u' u).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact QUOTE. }
    eapply ImplicationE with (A := program_at (quoted_term_program n env t PR) ins u').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
    - eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  assert (SAME'' : PA_context ps' ⊢ Eqn_frm v' v).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact NUMERAL. }
    eapply ImplicationE with (A := program_at numeral_program [m] v').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply ImplicationE with (A := program_at numeral_program [m'] v').
      + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
        intros z LT. destruct z; [exact SAME | lia].
      + eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  assert (SAME''' : PA_context ps' ⊢ Eqn_frm c' c).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact EQN. }
    eapply ImplicationE with (A := program_at (node2_program 6) [u; v] c').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply program_binary_transport with (t := u') (u := v'); [exact SAME' | exact SAME'' | ].
      eapply ConjunctionE1. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  eapply PA_closed_proof_exists_transport with (c := c'); [exact SAME''' | ]. do 4 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

End TERM_EVALUATION.

(** ** Atomic completeness *)

Definition binary_atom (eq : bool) (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  if eq then Eqn_frm t t' else Lt t t'.

Definition formula_polarity (neg : bool) (p : frm L_arith) : frm L_arith :=
  if neg then Neg_frm p else p.

Corollary binary_atom_quantifier_free (eq : bool) (t : trm L_arith) (t' : trm L_arith)
  : quantifier_free (binary_atom eq t t') = true.
Proof.
  destruct eq; reflexivity.
Qed.

Corollary binary_atom_subst (s : subst L_arith) (eq : bool) (t : trm L_arith) (t' : trm L_arith)
  : subst_frm s (binary_atom eq t t') = binary_atom eq (subst_trm s t) (subst_trm s t').
Proof.
  destruct eq; reflexivity.
Qed.

Corollary formula_polarity_subst (s : subst L_arith) (neg : bool) (p : frm L_arith)
  : subst_frm s (formula_polarity neg p) = formula_polarity neg (subst_frm s p).
Proof.
  destruct neg; reflexivity.
Qed.

Lemma binary_atom_cong (Gamma : ensemble (frm L_arith)) (eq : bool) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith)
  (EQ : Gamma ⊢ Eqn_frm t t')
  (EQ' : Gamma ⊢ Eqn_frm u u')
  : Gamma ⊢ Imp_frm (binary_atom eq t u) (binary_atom eq t' u').
Proof.
  destruct eq; simpl binary_atom.
  - eapply ImplicationI. eapply proves_transitivity with (t2 := t).
    + eapply proves_insert. eapply proves_symmetry. exact EQ.
    + eapply proves_transitivity with (t2 := u); [eapply proves_insert_hyp | ]. eapply proves_insert. exact EQ'.
  - eapply Lt_cong; [exact EQ | exact EQ'].
Qed.

Definition atom_congruence_template (eq : bool) (neg : bool) : frm L_arith :=
  Imp_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Imp_frm (Eqn_frm (Var_trm 2) (Var_trm 3)) (Imp_frm (formula_polarity neg (binary_atom eq (Var_trm 1) (Var_trm 3))) (formula_polarity neg (binary_atom eq (Var_trm 0) (Var_trm 2))))).

Corollary atom_congruence_quantifier_free (eq : bool) (neg : bool)
  : quantifier_free (atom_congruence_template eq neg) = true.
Proof.
  destruct eq, neg; reflexivity.
Qed.

Lemma Q_atom_congruence (eq : bool) (neg : bool)
  : FolTheory.ofTheory Q ⊢ atom_congruence_template eq neg.
Proof.
  unfold atom_congruence_template. do 2 eapply ImplicationI. destruct neg; simpl formula_polarity.
  - eapply for_CP1. eapply binary_atom_cong.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
  - eapply binary_atom_cong.
    + eapply proves_symmetry. eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_symmetry. eapply proves_insert_hyp.
Qed.

Section ATOM_FACTORIES.

Context (ps : list (frm L_arith)) (n : nat) (r : Vector.t nat n -> subst L_arith).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))).
Context (ins : list (trm L_arith)) (LEN : length ins = n).

#[local] Opaque program_at isPR1_node1 isPR2_node2.

Lemma PA_quantifier_free_atom (eq : bool) (t : trm L_arith) (t' : trm L_arith) (QFREE : quantifier_free (binary_atom eq t t') = true) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n r t PR))) ins u)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n r t' PR))) ins u')
  (ATOM : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u; u'] c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n r (binary_atom eq t t') QFREE PR))) ins c.
Proof.
  destruct eq; cbn [binary_atom isPR_quantifier_free_subst Lt isPR_code_subst_trms].
  all: eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact ATOM].
Qed.

Lemma PA_quantifier_free_polarity (neg : bool) (p : frm L_arith) (QFREE : quantifier_free p = true) (QFREE' : quantifier_free (formula_polarity neg p) = true) (c : trm L_arith) (c' : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n r p QFREE PR))) ins c)
  (POLARITY : PA_context ps ⊢ comparison_polarity_at neg c c')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n r (formula_polarity neg p) QFREE' PR))) ins c'.
Proof.
  destruct neg; simpl formula_polarity.
  - cbn [isPR_quantifier_free_subst]. eapply PA_node_single_factory_intro with (t := c); [exact LEN | | exact POLARITY].
    replace QFREE' with QFREE by eapply eq_pirrel_fromEqDec. exact VALUE.
  - replace QFREE' with QFREE by eapply eq_pirrel_fromEqDec. eapply program_at_output; [exact LEN | exact POLARITY | exact VALUE].
Qed.

End ATOM_FACTORIES.

Section ATOM_CONGRUENCE.

Context (ps : list (frm L_arith)) (n : nat) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat).
Context (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x)).
Context (ins : list (trm L_arith)) (LEN : length ins = n).

#[local] Opaque program_at isPR1_node1 isPR2_node2.

Theorem PA_quoted_family_atom_cong_exists (eq : bool) (neg : bool) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (u''' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith) (d' : trm L_arith) (d'' : trm L_arith) (d''' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith) (imp'' : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 0) (ts 0) (PR 0)) ins u)
  (VALUE' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 1) (ts 1) (PR 1)) ins u')
  (VALUE'' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 2) (ts 2) (PR 2)) ins u'')
  (VALUE''' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 3) (ts 3) (PR 3)) ins u''')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u''; u'''] c')
  (ATOM : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u'; u'''] d)
  (ATOM' : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u; u''] d')
  (POLARITY : PA_context ps ⊢ comparison_polarity_at neg d d'')
  (POLARITY' : PA_context ps ⊢ comparison_polarity_at neg d' d''')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [d''; d'''] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c'; imp] imp')
  (IMP'' : PA_context ps ⊢ program_at (node2_program 8) [c; imp'] imp'')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) imp''.
Proof.
  eapply PA_quoted_family_theorem_exists with (k := 4) (p := atom_congruence_template eq neg) (ts := ts) (env := env) (PR := PR) (QFREE := atom_congruence_quantifier_free eq neg); [exact LEN | eapply Q_atom_congruence | ].
  cbn [isPR_quantifier_free_subst atom_congruence_template isPR_code_subst_trm isPR_partial_subst partial_subst Nat.ltb Nat.leb].
  eapply PA_node_pair_factory_intro with (t := c) (t' := imp'); [exact LEN | | | exact IMP''].
  - eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact EQN].
  - eapply PA_node_pair_factory_intro with (t := c') (t' := imp); [exact LEN | | | exact IMP'].
    + eapply PA_node_pair_factory_intro with (t := u'') (t' := u'''); [exact LEN | exact VALUE'' | exact VALUE''' | exact EQN'].
    + eapply PA_node_pair_factory_intro with (t := d'') (t' := d'''); [exact LEN | | | exact IMP].
      * eapply PA_quantifier_free_polarity with (QFREE := binary_atom_quantifier_free eq (Var_trm 1) (Var_trm 3)) (c := d); [exact LEN | | exact POLARITY].
        eapply PA_quantifier_free_atom with (u := u') (u' := u'''); [exact LEN | exact VALUE' | exact VALUE''' | exact ATOM].
      * eapply PA_quantifier_free_polarity with (QFREE := binary_atom_quantifier_free eq (Var_trm 0) (Var_trm 2)) (c := d'); [exact LEN | | exact POLARITY'].
        eapply PA_quantifier_free_atom with (u := u) (u' := u''); [exact LEN | exact VALUE | exact VALUE'' | exact ATOM'].
Qed.

End ATOM_CONGRUENCE.

Section ATOM_CONGRUENCE_APPLICATION.

Context (ps : list (frm L_arith)) (n : nat) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat).
Context (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x)).
Context (ins : list (trm L_arith)) (LEN : length ins = n).

#[local] Opaque program_at isPR1_node1 isPR2_node2.

Theorem PA_quoted_family_atom_cong_apply (eq : bool) (neg : bool) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (u''' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith) (d' : trm L_arith) (d'' : trm L_arith) (d''' : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 0) (ts 0) (PR 0)) ins u)
  (VALUE' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 1) (ts 1) (PR 1)) ins u')
  (VALUE'' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 2) (ts 2) (PR 2)) ins u'')
  (VALUE''' : PA_context ps ⊢ program_at (quoted_term_program n (fun xs : Vector.t nat n => env xs 3) (ts 3) (PR 3)) ins u''')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u''; u'''] c')
  (ATOM : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u'; u'''] d)
  (ATOM' : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u; u''] d')
  (POLARITY : PA_context ps ⊢ comparison_polarity_at neg d d'')
  (POLARITY' : PA_context ps ⊢ comparison_polarity_at neg d' d''')
  (PROVE : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c)
  (PROVE' : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c')
  (PROVE'' : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) d'')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) d'''.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [d''; d''']); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'; imp]); [reflexivity | ]. intros imp'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; imp']); [reflexivity | ]. intros imp''.
  eapply PA_closed_proof_exists_MP with (c := d'') (imp := imp).
  - eapply PA_closed_proof_exists_MP with (c := c') (imp := imp').
    + eapply PA_closed_proof_exists_MP with (c := c) (imp := imp''); [ | | eapply proves_insert_hyp].
      * eapply PA_quoted_family_atom_cong_exists with (ts := ts) (env := env) (PR := PR) (ins := ins) (eq := eq) (neg := neg) (u := u) (u' := u') (u'' := u'') (u''' := u''') (c := c) (c' := c') (d := d) (d' := d') (d'' := d'') (d''' := d''') (imp := imp) (imp' := imp'); [exact LEN | | | | | | | | | | | | | eapply proves_insert_hyp].
        { do 3 eapply proves_insert. exact VALUE. }
        { do 3 eapply proves_insert. exact VALUE'. }
        { do 3 eapply proves_insert. exact VALUE''. }
        { do 3 eapply proves_insert. exact VALUE'''. }
        { do 3 eapply proves_insert. exact EQN. }
        { do 3 eapply proves_insert. exact EQN'. }
        { do 3 eapply proves_insert. exact ATOM. }
        { do 3 eapply proves_insert. exact ATOM'. }
        { do 3 eapply proves_insert. exact POLARITY. }
        { do 3 eapply proves_insert. exact POLARITY'. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert_hyp. }
      * do 3 eapply proves_insert. exact PROVE.
    + do 3 eapply proves_insert. exact PROVE'.
    + eapply proves_insert. eapply proves_insert_hyp.
  - do 3 eapply proves_insert. exact PROVE''.
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
Qed.

End ATOM_CONGRUENCE_APPLICATION.

Lemma PA_comparison_polarity_case (ps : list (frm L_arith)) (neg : bool) (c : trm L_arith) (C : frm L_arith)
  (CASE : forall c' : trm L_arith, PA_context (comparison_polarity_at neg c c' :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  destruct neg.
  - eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [c]); [reflexivity | exact CASE].
  - eapply ImplicationE with (A := Eqn_frm c c); [ | eapply EquationI]. eapply ImplicationI. exact (CASE c).
Qed.

Lemma PA_numeral_atom_proof (ps : list (frm L_arith)) (eq : bool) (neg : bool) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (d : trm L_arith)
  (TRUE : PA_context ps ⊢ formula_polarity neg (binary_atom eq t t'))
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (ATOM : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u; u'] c)
  (POLARITY : PA_context ps ⊢ comparison_polarity_at neg c d)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) d.
Proof.
  eapply PA_numeral_comparison_proof with (tag := if eq then 6 else 5) (neg := neg) (t := t) (t' := t') (u := u) (u' := u') (c := c); [ | exact NUMERAL | exact NUMERAL' | exact ATOM | exact POLARITY].
  destruct eq, neg.
  - eapply PA_numeral_not_eq. exact TRUE.
  - eapply PA_numeral_eq. exact TRUE.
  - eapply PA_numeral_not_lt. exact TRUE.
  - eapply PA_numeral_lt. exact TRUE.
Qed.

(** Truth and falsity of an atomic instance yield an internally checked
    proof of its quotation. The input environment and all output codes
    remain arbitrary object-language terms. *)
Theorem PA_atomic_completeness (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith)) (s : subst L_arith) (eq : bool) (neg : bool) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (d : trm L_arith)
  (LEN : length ins = n)
  (VALUES : forall x : ivar, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins (s x))
  (TRUE : PA_context ps ⊢ formula_polarity neg (binary_atom eq (subst_trm s t) (subst_trm s t')))
  (QUOTE : PA_context ps ⊢ program_at (quoted_term_program n env t PR) ins u)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_term_program n env t' PR) ins u')
  (ATOM : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u; u'] c)
  (POLARITY : PA_context ps ⊢ comparison_polarity_at neg c d)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) d.
Proof.
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t PR))) ins (subst_trm s t)).
  { eapply PA_interpret_subst; [exact LEN | exact VALUES]. }
  assert (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_interpret_trm n env t' PR))) ins (subst_trm s t')).
  { eapply PA_interpret_subst; [exact LEN | exact VALUES]. }
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [subst_trm s t]); [reflexivity | ]. intros v.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [subst_trm s t']); [reflexivity | ]. intros v'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u; v]); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u'; v']); [reflexivity | ]. intros c''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 (if eq then 6 else 5))) (ins := [v; v']); [reflexivity | ]. intros c'''.
  eapply PA_comparison_polarity_case with (neg := neg) (c := c'''). intros d'.
  eapply PA_quoted_family_atom_cong_apply with (ts := fun z : ivar => match z with 0 => t | 1 => Var_trm 0 | 2 => t' | _ => Var_trm 0 end) (env := fun xs : Vector.t nat n => fun z : ivar => fun x : ivar => match z with 0 => env xs x | 1 => interpret_trm N_structure (env xs) t | 2 => env xs x | _ => interpret_trm N_structure (env xs) t' end) (PR := fun z : ivar => fun x : ivar => match z as z' return isPR n (fun xs : Vector.t nat n => match z' with 0 => env xs x | 1 => interpret_trm N_structure (env xs) t | 2 => env xs x | _ => interpret_trm N_structure (env xs) t' end) with 0 => PR x | 1 => isPR_interpret_trm n env t PR | 2 => PR x | _ => isPR_interpret_trm n env t' PR end) (ins := ins) (eq := eq) (neg := neg) (u := u) (u' := v) (u'' := u') (u''' := v') (c := c') (c' := c'') (d := c''') (d' := c) (d'' := d'); [exact LEN | | | | | | | | | | | | | ].
  - do 6 eapply proves_insert. exact QUOTE.
  - unfold quoted_term_program. simpl isPR_code_subst_trm.
    eapply PA_code_numeral_intro with (n := n) (f := fun xs : Vector.t nat n => interpret_trm N_structure (env xs) t) (PR := isPR_interpret_trm n env t PR) (ins := ins) (t := subst_trm s t) (c := v); [exact LEN | | ].
    + do 6 eapply proves_insert. exact VALUE.
    + do 5 eapply proves_insert. eapply proves_insert_hyp.
  - do 6 eapply proves_insert. exact QUOTE'.
  - unfold quoted_term_program. simpl isPR_code_subst_trm.
    eapply PA_code_numeral_intro with (n := n) (f := fun xs : Vector.t nat n => interpret_trm N_structure (env xs) t') (PR := isPR_interpret_trm n env t' PR) (ins := ins) (t := subst_trm s t') (c := v'); [exact LEN | | ].
    + do 6 eapply proves_insert. exact VALUE'.
    + do 4 eapply proves_insert. eapply proves_insert_hyp.
  - do 3 eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - do 6 eapply proves_insert. exact ATOM.
  - eapply proves_insert_hyp.
  - do 6 eapply proves_insert. exact POLARITY.
  - eapply PA_term_evaluation_proof with (n := n) (env := env) (PR := PR) (t := t) (ins := ins) (m := subst_trm s t) (u := u) (v := v); [exact LEN | | | | ].
    + do 6 eapply proves_insert. exact VALUE.
    + do 6 eapply proves_insert. exact QUOTE.
    + do 5 eapply proves_insert. eapply proves_insert_hyp.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_term_evaluation_proof with (n := n) (env := env) (PR := PR) (t := t') (ins := ins) (m := subst_trm s t') (u := u') (v := v'); [exact LEN | | | | ].
    + do 6 eapply proves_insert. exact VALUE'.
    + do 6 eapply proves_insert. exact QUOTE'.
    + do 4 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_atom_proof with (eq := eq) (neg := neg) (t := subst_trm s t) (t' := subst_trm s t') (u := v) (u' := v') (c := c''').
    + do 6 eapply proves_insert. exact TRUE.
    + do 5 eapply proves_insert. eapply proves_insert_hyp.
    + do 4 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert_hyp.
Qed.

Definition quoted_formula_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) : MuRec n :=
  fromPrimRec (isPR_program (isPR_code_subst_frm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (fun _ : ivar => Zero) p (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x)) (fun xs : Vector.t nat n => fun x : ivar => last_ivar_numeral (env xs x)))).

Section ATOMIC_QUOTATION.

Context (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)).
Context (ins : list (trm L_arith)) (LEN : length ins = n).

#[local] Opaque program_at isPR1_node1 isPR2_node2.

Lemma PA_quoted_atom_intro (eq : bool) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith)
  (QUOTE : PA_context ps ⊢ program_at (quoted_term_program n env t PR) ins u)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_term_program n env t' PR) ins u')
  (ATOM : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u; u'] c)
  : PA_context ps ⊢ program_at (quoted_formula_program n env (binary_atom eq t t') PR) ins c.
Proof.
  unfold quoted_formula_program. destruct eq; simpl binary_atom.
  - cbn [isPR_code_subst_frm]. eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := u) (t' := u'); [exact LEN | exact QUOTE | exact QUOTE' | exact ATOM].
  - eapply PA_code_subst_lt_intro with (c := u) (c' := u'); [exact LEN | exact QUOTE | exact QUOTE' | exact ATOM].
Qed.

Lemma PA_quoted_polarity_intro (neg : bool) (p : frm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  (POLARITY : PA_context ps ⊢ comparison_polarity_at neg c c')
  : PA_context ps ⊢ program_at (quoted_formula_program n env (formula_polarity neg p) PR) ins c'.
Proof.
  destruct neg; simpl formula_polarity.
  - unfold quoted_formula_program. cbn [isPR_code_subst_frm].
    eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := c); [exact LEN | exact QUOTE | exact POLARITY].
  - eapply program_at_output; [exact LEN | exact POLARITY | exact QUOTE].
Qed.

End ATOMIC_QUOTATION.

Theorem PA_atomic_quotation (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith)) (s : subst L_arith) (eq : bool) (neg : bool) (t : trm L_arith) (t' : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUES : forall x : ivar, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins (s x))
  (TRUE : PA_context ps ⊢ subst_frm s (formula_polarity neg (binary_atom eq t t')))
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env (formula_polarity neg (binary_atom eq t t')) PR) ins c)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.
Proof.
  rewrite formula_polarity_subst, binary_atom_subst in TRUE.
  eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x)))) (ins := ins); [exact LEN | ]. intros u.
  eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x)))) (ins := ins); [exact LEN | ]. intros u'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 (if eq then 6 else 5))) (ins := [u; u']); [reflexivity | ]. intros c'.
  eapply PA_comparison_polarity_case with (neg := neg) (c := c'). intros d.
  eapply PA_closed_proof_exists_transport with (c := d).
  - eapply ImplicationE.
    2: { do 4 eapply proves_insert. exact QUOTE. }
    eapply ImplicationE with (A := program_at (quoted_formula_program n env (formula_polarity neg (binary_atom eq t t')) PR) ins d).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
    + eapply PA_quoted_polarity_intro with (c := c'); [exact LEN | | eapply proves_insert_hyp].
      eapply PA_quoted_atom_intro with (u := u) (u' := u'); [exact LEN | | | ].
      * do 3 eapply proves_insert. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_atomic_completeness with (n := n) (env := env) (PR := PR) (ins := ins) (s := s) (eq := eq) (neg := neg) (t := t) (t' := t') (u := u) (u' := u') (c := c'); [exact LEN | | | | | | eapply proves_insert_hyp].
    + intros x. do 4 eapply proves_insert. exact (VALUES x).
    + do 4 eapply proves_insert. exact TRUE.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

(** ** Propositional proofs *)

#[local] Opaque isPR1_node1 isPR2_node2 isPR2_lcode_cons.

Section PROPOSITIONAL_PROOFS.

#[local] Opaque program_at isPR2_res.

Section PROPOSITIONAL_AXIOMS.

Context (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))).

Theorem PA_closed_proof_exists_IMP1 (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at frm_check_program [c'] (Succ Zero))
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'; c] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; imp] imp')
  : PA_context ps ⊢ closed_proof_exists ax PR_ax imp'.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 3)) (ins := [c; c']); [reflexivity | ]. intros q.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [Zero; imp']); [reflexivity | ]. intros r.
  eapply PA_closed_proof_exists_intro with (q := q). eapply PA_closed_proof_intro with (hs := Zero) (r := r); [ | eapply proves_insert_hyp | eapply PA_closed_hyps_nil].
  eapply PA_proof_check_IMP1 with (c := c) (c' := c').
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_rule_IMP1_intro with (imp := imp) (imp' := imp'); [ | | | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. exact VALID.
    + do 2 eapply proves_insert. exact VALID'.
    + do 2 eapply proves_insert. exact IMP.
    + do 2 eapply proves_insert. exact IMP'.
Qed.

Theorem PA_closed_proof_exists_CP (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (neg : trm L_arith) (neg' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith) (imp'' : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at frm_check_program [c'] (Succ Zero))
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] neg)
  (NEG' : PA_context ps ⊢ program_at (node1_program 7) [c'] neg')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [neg'; neg] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp')
  (IMP'' : PA_context ps ⊢ program_at (node2_program 8) [imp; imp'] imp'')
  : PA_context ps ⊢ closed_proof_exists ax PR_ax imp''.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 5)) (ins := [c; c']); [reflexivity | ]. intros q.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [Zero; imp'']); [reflexivity | ]. intros r.
  eapply PA_closed_proof_exists_intro with (q := q). eapply PA_closed_proof_intro with (hs := Zero) (r := r); [ | eapply proves_insert_hyp | eapply PA_closed_hyps_nil].
  eapply PA_proof_check_CP with (c := c) (c' := c').
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_rule_CP_intro with (neg := neg) (neg' := neg') (imp := imp) (imp' := imp') (imp'' := imp''); [ | | | | | | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. exact VALID.
    + do 2 eapply proves_insert. exact VALID'.
    + do 2 eapply proves_insert. exact NEG.
    + do 2 eapply proves_insert. exact NEG'.
    + do 2 eapply proves_insert. exact IMP.
    + do 2 eapply proves_insert. exact IMP'.
    + do 2 eapply proves_insert. exact IMP''.
Qed.

Theorem PA_closed_proof_exists_IMP2 (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith) (imp'' : trm L_arith) (imp''' : trm L_arith) (imp'''' : trm L_arith) (imp''''' : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at frm_check_program [c'] (Succ Zero))
  (VALID'' : PA_context ps ⊢ program_at frm_check_program [c''] (Succ Zero))
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'; c''] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; imp] imp')
  (IMP'' : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp'')
  (IMP''' : PA_context ps ⊢ program_at (node2_program 8) [c; c''] imp''')
  (IMP'''' : PA_context ps ⊢ program_at (node2_program 8) [imp''; imp'''] imp'''')
  (IMP''''' : PA_context ps ⊢ program_at (node2_program 8) [imp'; imp''''] imp''''')
  : PA_context ps ⊢ closed_proof_exists ax PR_ax imp'''''.
Proof.
  eapply PA_list_code_total_case with (xs := [c; c'; c'']). intros ps' EXTENDS cs FIELDS.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [numeral 4; cs]); [reflexivity | ]. intros q.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [Zero; imp''''']); [reflexivity | ]. intros r.
  set (ps'' := program_at res_program [Zero; imp'''''] r :: program_at list_cons_program [numeral 4; cs] q :: ps').
  change (PA_context ps'' ⊢ closed_proof_exists ax PR_ax imp''''').
  assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
  { intros p IN. do 2 right. eapply EXTENDS. exact IN. }
  assert (FIELDS' : list_code ps'' [c; c'; c''] cs).
  { eapply list_code_extends; [ | exact FIELDS]. intros p IN. do 2 right. exact IN. }
  assert (NODE : PA_context ps'' ⊢ program_at list_cons_program [numeral 4; cs] q).
  { eapply proves_insert. eapply proves_insert_hyp. }
  eapply PA_closed_proof_exists_intro with (q := q). eapply PA_closed_proof_intro with (hs := Zero) (r := r); [ | eapply proves_insert_hyp | eapply PA_closed_hyps_nil].
  eapply PA_proof_check_IMP2 with (c := c) (c' := c') (c'' := c'').
  - eapply PA_node_list_tag. exact NODE.
  - eapply PA_node_list_arity with (xs := [c; c'; c'']) (cs := cs); [exact FIELDS' | exact NODE].
  - eapply PA_node_list_child with (tag := 4) (xs := [c; c'; c'']) (cs := cs) (i := 0); [exact FIELDS' | exact NODE | repeat econs].
  - eapply PA_node_list_child with (tag := 4) (xs := [c; c'; c'']) (cs := cs) (i := 1); [exact FIELDS' | exact NODE | repeat econs].
  - eapply PA_node_list_child with (tag := 4) (xs := [c; c'; c'']) (cs := cs) (i := 2); [exact FIELDS' | exact NODE | repeat econs].
  - eapply PA_rule_IMP2_intro with (imp := imp) (imp' := imp') (imp'' := imp'') (imp''' := imp''') (imp'''' := imp'''') (imp''''' := imp'''''); [ | | | | | | | | | eapply proves_insert_hyp].
    + eapply extend_proves; [exact LIFT | exact VALID].
    + eapply extend_proves; [exact LIFT | exact VALID'].
    + eapply extend_proves; [exact LIFT | exact VALID''].
    + eapply extend_proves; [exact LIFT | exact IMP].
    + eapply extend_proves; [exact LIFT | exact IMP'].
    + eapply extend_proves; [exact LIFT | exact IMP''].
    + eapply extend_proves; [exact LIFT | exact IMP'''].
    + eapply extend_proves; [exact LIFT | exact IMP''''].
    + eapply extend_proves; [exact LIFT | exact IMP'''''].
Qed.

End PROPOSITIONAL_AXIOMS.

(** Recognize the propositional fragment of the existing typed Hilbert
    proof syntax. No second proof language or proof compiler is introduced. *)
Fixpoint propositional_proof {L : language} (ps : list (frm L)) (p : frm L) (pf : proof ps p) : bool :=
  match pf with
  | MP _ _ _ _ pf pf' => propositional_proof _ _ pf && propositional_proof _ _ pf'
  | IMP1 _ _ => true
  | IMP2 _ _ _ => true
  | CP _ _ => true
  | _ => false
  end.

Section FORMULA_QUOTATION.

Context (n : nat) (env : Vector.t nat n -> ivar -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)).

Lemma PA_quoted_formula_case (ps : list (frm L_arith)) (p : frm L_arith) (ins : list (trm L_arith)) (C : frm L_arith)
  (LEN : length ins = n)
  (CASE : forall c : trm L_arith, PA_context (program_at (quoted_formula_program n env p PR) ins c :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold quoted_formula_program in CASE. eapply PA_program_total_case; [exact LEN | exact CASE].
Qed.

Lemma PA_quoted_formula_valid (ps : list (frm L_arith)) (p : frm L_arith) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero).
Proof.
  eapply PA_frm_check_intro. unfold quoted_formula_program in QUOTE.
  eapply PA_code_subst_frm_valid; [ | exact LEN | exact QUOTE].
  intros ps' ins' x c' LEN' VALUE. cbv beta in VALUE. unfold isPR_code_numeral in VALUE. rewrite isPR_program_ext in VALUE.
  eapply PA_program_compose1_case with (PROVE := VALUE); [exact LEN' | ]. intros ps'' EXTENDS t INPUT NUMERAL.
  eapply PA_numeral_code_value. exact NUMERAL.
Qed.

Corollary PA_quoted_imp_intro (ps : list (frm L_arith)) (p : frm L_arith) (p' : frm L_arith) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_formula_program n env p' PR) ins c')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  : PA_context ps ⊢ program_at (quoted_formula_program n env (Imp_frm p p') PR) ins imp.
Proof.
  unfold quoted_formula_program. cbn [isPR_code_subst_frm]. eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c) (t' := c'); [exact LEN | exact QUOTE | exact QUOTE' | exact IMP].
Qed.

End FORMULA_QUOTATION.

Section QUOTED_PROOFS.

Context (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))).
Context (n : nat) (env : Vector.t nat n -> ivar -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)).

Lemma PA_quoted_proof_result (ps : list (frm L_arith)) (p : frm L_arith) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c')
  (PROVE : PA_context ps ⊢ closed_proof_exists ax PR_ax c')
  : PA_context ps ⊢ closed_proof_exists ax PR_ax c.
Proof.
  eapply PA_closed_proof_exists_transport with (c := c'); [ | exact PROVE].
  eapply ImplicationE; [ | exact QUOTE]. eapply ImplicationE; [ | exact QUOTE'].
  eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
Qed.

Lemma PA_quoted_IMP1 (ps : list (frm L_arith)) (p : frm L_arith) (p' : frm L_arith) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env (Imp_frm p (Imp_frm p' p)) PR) ins out)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax out.
Proof.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p') (ins := ins); [exact LEN | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'; c]); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; imp]); [reflexivity | ]. intros imp'.
  eapply PA_quoted_proof_result with (p := Imp_frm p (Imp_frm p' p)) (ins := ins) (c' := imp'); [exact LEN | | | ].
  - do 4 eapply proves_insert. exact QUOTE.
  - eapply PA_quoted_imp_intro with (c := c) (c' := imp); [exact LEN | | | eapply proves_insert_hyp].
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_quoted_imp_intro with (c := c') (c' := c); [exact LEN | | | ].
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_closed_proof_exists_IMP1 with (c := c) (c' := c') (imp := imp); [ | | | eapply proves_insert_hyp].
    + eapply PA_quoted_formula_valid with (p := p) (ins := ins); [exact LEN | ]. do 3 eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_quoted_formula_valid with (p := p') (ins := ins); [exact LEN | ]. do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_quoted_CP (ps : list (frm L_arith)) (p : frm L_arith) (p' : frm L_arith) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env (Imp_frm (Imp_frm (Neg_frm p') (Neg_frm p)) (Imp_frm p p')) PR) ins out)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax out.
Proof.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p') (ins := ins); [exact LEN | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [c]); [reflexivity | ]. intros neg.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [c']); [reflexivity | ]. intros neg'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [neg'; neg]); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; c']); [reflexivity | ]. intros imp'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [imp; imp']); [reflexivity | ]. intros imp''.
  eapply PA_quoted_proof_result with (p := Imp_frm (Imp_frm (Neg_frm p') (Neg_frm p)) (Imp_frm p p')) (ins := ins) (c' := imp''); [exact LEN | | | ].
  - do 7 eapply proves_insert. exact QUOTE.
  - eapply PA_quoted_imp_intro with (c := imp) (c' := imp'); [exact LEN | | | eapply proves_insert_hyp].
    + eapply PA_quoted_imp_intro with (c := neg') (c' := neg); [exact LEN | | | ].
      * eapply PA_quoted_polarity_intro with (neg := true) (c := c'); [exact LEN | | ].
        { do 5 eapply proves_insert. eapply proves_insert_hyp. }
        { do 3 eapply proves_insert. eapply proves_insert_hyp. }
      * eapply PA_quoted_polarity_intro with (neg := true) (c := c); [exact LEN | | ].
        { do 6 eapply proves_insert. eapply proves_insert_hyp. }
        { do 4 eapply proves_insert. eapply proves_insert_hyp. }
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_quoted_imp_intro with (c := c) (c' := c'); [exact LEN | | | ].
      * do 6 eapply proves_insert. eapply proves_insert_hyp.
      * do 5 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_closed_proof_exists_CP with (c := c) (c' := c') (neg := neg) (neg' := neg') (imp := imp) (imp' := imp'); [ | | | | | | eapply proves_insert_hyp].
    + eapply PA_quoted_formula_valid with (p := p) (ins := ins); [exact LEN | ]. do 6 eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_quoted_formula_valid with (p := p') (ins := ins); [exact LEN | ]. do 5 eapply proves_insert. eapply proves_insert_hyp.
    + do 4 eapply proves_insert. eapply proves_insert_hyp.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_quoted_IMP2 (ps : list (frm L_arith)) (p : frm L_arith) (p' : frm L_arith) (p'' : frm L_arith) (ins : list (trm L_arith)) (out : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env (Imp_frm (Imp_frm p (Imp_frm p' p'')) (Imp_frm (Imp_frm p p') (Imp_frm p p''))) PR) ins out)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax out.
Proof.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p') (ins := ins); [exact LEN | ]. intros c'.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p'') (ins := ins); [exact LEN | ]. intros c''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'; c'']); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; imp]); [reflexivity | ]. intros imp'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; c']); [reflexivity | ]. intros imp''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; c'']); [reflexivity | ]. intros imp'''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [imp''; imp''']); [reflexivity | ]. intros imp''''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [imp'; imp'''']); [reflexivity | ]. intros imp'''''.
  eapply PA_quoted_proof_result with (p := Imp_frm (Imp_frm p (Imp_frm p' p'')) (Imp_frm (Imp_frm p p') (Imp_frm p p''))) (ins := ins) (c' := imp'''''); [exact LEN | | | ].
  - do 9 eapply proves_insert. exact QUOTE.
  - eapply PA_quoted_imp_intro with (c := imp') (c' := imp''''); [exact LEN | | | eapply proves_insert_hyp].
    + eapply PA_quoted_imp_intro with (c := c) (c' := imp); [exact LEN | | | ].
      * do 8 eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_quoted_imp_intro with (c := c') (c' := c''); [exact LEN | | | ].
        { do 7 eapply proves_insert. eapply proves_insert_hyp. }
        { do 6 eapply proves_insert. eapply proves_insert_hyp. }
        { do 5 eapply proves_insert. eapply proves_insert_hyp. }
      * do 4 eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_quoted_imp_intro with (c := imp'') (c' := imp'''); [exact LEN | | | ].
      * eapply PA_quoted_imp_intro with (c := c) (c' := c'); [exact LEN | | | ].
        { do 8 eapply proves_insert. eapply proves_insert_hyp. }
        { do 7 eapply proves_insert. eapply proves_insert_hyp. }
        { do 3 eapply proves_insert. eapply proves_insert_hyp. }
      * eapply PA_quoted_imp_intro with (c := c) (c' := c''); [exact LEN | | | ].
        { do 8 eapply proves_insert. eapply proves_insert_hyp. }
        { do 6 eapply proves_insert. eapply proves_insert_hyp. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
      * eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_closed_proof_exists_IMP2 with (c := c) (c' := c') (c'' := c'') (imp := imp) (imp' := imp') (imp'' := imp'') (imp''' := imp''') (imp'''' := imp''''); [ | | | | | | | | eapply proves_insert_hyp].
    + eapply PA_quoted_formula_valid with (p := p) (ins := ins); [exact LEN | ]. do 8 eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_quoted_formula_valid with (p := p') (ins := ins); [exact LEN | ]. do 7 eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_quoted_formula_valid with (p := p'') (ins := ins); [exact LEN | ]. do 6 eapply proves_insert. eapply proves_insert_hyp.
    + do 5 eapply proves_insert. eapply proves_insert_hyp.
    + do 4 eapply proves_insert. eapply proves_insert_hyp.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_quoted_propositional_proof (ps : list (frm L_arith)) (p : frm L_arith) (pf : proof ps p)
  (PROP : propositional_proof ps p pf = true)
  : forall ps' : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, length ins = n -> PA_context ps' ⊢ program_at (quoted_formula_program n env p PR) ins c -> PA_context ps' ⊢ closed_proof_exists ax PR_ax c.
Proof.
  revert PROP. induction pf; intros PROP ps' ins c LEN QUOTE; simpl propositional_proof in PROP; try discriminate PROP.
  - rewrite andb_true_iff in PROP. destruct PROP as [PROP PROP'].
    eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'; c]); [reflexivity | ]. intros imp.
    eapply PA_closed_proof_exists_MP with (c := c') (imp := imp); [ | | eapply proves_insert_hyp].
    + eapply IHpf1; [exact PROP | exact LEN | ]. eapply PA_quoted_imp_intro with (c := c') (c' := c); [exact LEN | | | eapply proves_insert_hyp].
      * eapply proves_insert. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. exact QUOTE.
    + eapply IHpf2; [exact PROP' | exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_quoted_IMP1; [exact LEN | exact QUOTE].
  - eapply PA_quoted_IMP2; [exact LEN | exact QUOTE].
  - eapply PA_quoted_CP; [exact LEN | exact QUOTE].
Qed.

End QUOTED_PROOFS.

Section PROPOSITIONAL_APPLICATION.

Context (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))).
Context (n : nat) (env : Vector.t nat n -> ivar -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)).

Lemma PA_quoted_propositional_apply (ps : list (frm L_arith)) (p : frm L_arith) (p' : frm L_arith) (pf : proof [] (Imp_frm p p')) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith)
  (PROP : propositional_proof [] (Imp_frm p p') pf = true)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_formula_program n env p' PR) ins c')
  (PROVE : PA_context ps ⊢ closed_proof_exists ax PR_ax c)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax c'.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; c']); [reflexivity | ]. intros imp.
  eapply PA_closed_proof_exists_MP with (c := c) (imp := imp); [ | | eapply proves_insert_hyp].
  - eapply PA_quoted_propositional_proof with (pf := pf); [exact PROP | exact LEN | ].
    eapply PA_quoted_imp_intro with (c := c) (c' := c'); [exact LEN | | | eapply proves_insert_hyp].
    + eapply proves_insert. exact QUOTE.
    + eapply proves_insert. exact QUOTE'.
  - eapply proves_insert. exact PROVE.
Qed.

Lemma PA_quoted_propositional_apply2 (ps : list (frm L_arith)) (p : frm L_arith) (p' : frm L_arith) (p'' : frm L_arith) (pf : proof [] (Imp_frm p (Imp_frm p' p''))) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (PROP : propositional_proof [] (Imp_frm p (Imp_frm p' p'')) pf = true)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_formula_program n env p' PR) ins c')
  (QUOTE'' : PA_context ps ⊢ program_at (quoted_formula_program n env p'' PR) ins c'')
  (PROVE : PA_context ps ⊢ closed_proof_exists ax PR_ax c)
  (PROVE' : PA_context ps ⊢ closed_proof_exists ax PR_ax c')
  : PA_context ps ⊢ closed_proof_exists ax PR_ax c''.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'; c'']); [reflexivity | ]. intros imp.
  eapply PA_closed_proof_exists_MP with (c := c') (imp := imp); [ | | eapply proves_insert_hyp].
  - eapply PA_quoted_propositional_apply with (pf := pf) (c := c); [exact PROP | exact LEN | | | ].
    + eapply proves_insert. exact QUOTE.
    + eapply PA_quoted_imp_intro with (c := c') (c' := c''); [exact LEN | | | eapply proves_insert_hyp].
      * eapply proves_insert. exact QUOTE'.
      * eapply proves_insert. exact QUOTE''.
    + eapply proves_insert. exact PROVE.
  - eapply proves_insert. exact PROVE'.
Qed.

End PROPOSITIONAL_APPLICATION.

End PROPOSITIONAL_PROOFS.

(** ** Quoted quantifiers *)

Section QUOTED_QUANTIFIERS.

#[local] Opaque program_at.

Lemma PA_substituted_formula_chi (ps : list (frm L_arith)) (n : nat) (r : Vector.t nat n -> subst L_arith) (r' : subst L_arith) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r xs x) = last_ivar_trm (r' x)) (PR_sigma : isPR n sigma) (ins : list (trm L_arith)) (sigma' : trm L_arith) (c : trm L_arith)
  (LOOKUP : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall sigma'' : trm L_arith, forall x : ivar, forall t : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins' sigma'' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins' t -> PA_context ps' ⊢ program_at sigma_lookup_program [sigma''; numeral x] t)
  (FVS : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall x : ivar, forall t : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins' t -> PA_context ps' ⊢ program_at code_fvs_program [t] (numeral (encode_list id (fvs_trm (r' x)))))
  (FVS' : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall x : ivar, forall t : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins' t -> PA_context ps' ⊢ program_at code_fvs_program [t] (numeral (encode_list id (fvs_trm (s' x)))))
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n r r' p PR SAME))) ins c)
  : PA_context ps ⊢ program_at code_chi_program [sigma'; c] (numeral (chi_frm s' (subst_frm r' p))).
Proof.
  eapply PA_code_chi_substitution_fvs with (PR := PR') (PR_sigma := PR_sigma) (ins := ins); [exact LOOKUP | exact LEN | exact SIGMA | | exact FVS'].
  eapply PA_code_subst_frm_fvs; [exact FVS | exact LEN | exact SOURCE].
Qed.

(** A binder keeps a variable in the quotation environment. All other
    entries use the existing numeral substitution and trace generators. *)
Definition open_numeral_subst (env : ivar -> nat) (r : ivar -> option ivar) : subst L_arith :=
  fun x : ivar => match r x with Some x' => Var_trm x' | None => numeral_subst env x end.

Corollary open_numeral_last_same (env : ivar -> nat) (r : ivar -> option ivar) (x : ivar)
  : last_ivar_trm (open_numeral_subst env r x) = last_ivar_trm (open_numeral_subst (fun _ : ivar => 0) r x).
Proof.
  unfold open_numeral_subst. destruct (r x) as [x' | ]; [reflexivity | ]. unfold numeral_subst. rewrite last_ivar_numeral. reflexivity.
Qed.

Lemma isPR_open_numeral (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar)
  (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (open_numeral_subst (env xs) r x)).
Proof.
  intros x. unfold open_numeral_subst. destruct (r x) as [x' | ].
  - eapply isPR_const.
  - eapply isPR_code_numeral. exact (PR x).
Defined.

Lemma isPR_open_numeral_after (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith)
  (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x)))
  : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) (open_numeral_subst (env xs) r x))).
Proof.
  intros x. unfold open_numeral_subst. destruct (r x) as [x' | ].
  - exact (PR' x').
  - eapply isPR_quoted_variable_after. exact PR.
Defined.

Lemma isPR_open_numeral_trace (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat)
  (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x)))
  (PR_sigma : isPR n sigma)
  : forall x : ivar, isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (open_numeral_subst (env xs) r x))).
Proof.
  intros x. unfold open_numeral_subst. destruct (r x) as [x' | ].
  - eapply isPR_trm_trace; [exact PR' | exact PR_sigma].
  - eapply isPR_quoted_variable_trace; [exact PR | exact PR_sigma].
Defined.

Lemma open_numeral_after_last_same (env : ivar -> nat) (r : ivar -> option ivar) (s : subst L_arith) (s' : subst L_arith) (x : ivar)
  (SAME : forall x' : ivar, last_ivar_trm (s x') = last_ivar_trm (s' x'))
  : last_ivar_trm (subst_compose (open_numeral_subst env r) s x) = last_ivar_trm (subst_compose (open_numeral_subst (fun _ : ivar => 0) r) s' x).
Proof.
  unfold subst_compose, open_numeral_subst. destruct (r x) as [x' | ].
  - exact (SAME x').
  - unfold numeral_subst. repeat rewrite subst_trm_numeral. rewrite last_ivar_numeral. reflexivity.
Qed.

Definition isPR_open_numeral_frm (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) : isPR n (fun xs : Vector.t nat n => code_frm (subst_frm (open_numeral_subst (env xs) r) p)) :=
  isPR_code_subst_frm n (fun xs : Vector.t nat n => open_numeral_subst (env xs) r) (open_numeral_subst (fun _ : ivar => 0) r) p (isPR_open_numeral n env r PR) (fun xs : Vector.t nat n => open_numeral_last_same (env xs) r).

Lemma isPR_open_numeral_frm_after (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (p : frm L_arith)
  (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x)))
  (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x))
  : isPR n (fun xs : Vector.t nat n => code_frm (subst_frm (s xs) (subst_frm (open_numeral_subst (env xs) r) p))).
Proof.
  eapply isPR_ext.
  - exact (isPR_code_subst_frm n (fun xs : Vector.t nat n => subst_compose (open_numeral_subst (env xs) r) (s xs)) (subst_compose (open_numeral_subst (fun _ : ivar => 0) r) s') p (isPR_open_numeral_after n env r s PR PR') (fun xs : Vector.t nat n => fun x : ivar => open_numeral_after_last_same (env xs) r (s xs) s' x (SAME xs))).
  - intros xs. cbv beta. rewrite subst_compose_frm_spec. reflexivity.
Defined.

Lemma PA_open_numeral_fvs (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (x : ivar) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral n env r PR x))) ins c)
  : PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id (fvs_trm (open_numeral_subst (fun _ : ivar => 0) r x)))).
Proof.
  unfold isPR_open_numeral, open_numeral_subst in CODE |- *. destruct (r x) as [x' | ].
  - eapply PA_program_result_check with (p := const_program n (code_trm (Var_trm x'))) (ins := ins) (c' := numeral (code_trm (Var_trm x'))); [exact LEN | exact CODE | | eapply PA_code_fvs_trm].
    eapply PA_program_const_value. exact LEN.
  - unfold isPR_code_numeral in CODE. rewrite isPR_program_ext in CODE.
    eapply PA_program_compose1_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS t VALUE NUMERAL.
    eapply PA_numeral_code_fvs. exact NUMERAL.
Qed.

Definition open_numeral_bound (r : ivar -> option ivar) (x : ivar) (x' : ivar) : ivar -> option ivar :=
  fun x'' : ivar => if Nat.eq_dec x'' x then Some x' else r x''.

Lemma open_numeral_bound_subst (env : ivar -> nat) (r : ivar -> option ivar) (x : ivar) (x' : ivar) (x'' : ivar)
  : open_numeral_subst env (open_numeral_bound r x x') x'' = cons_subst x (Var_trm x') (open_numeral_subst env r) x''.
Proof.
  unfold open_numeral_subst, open_numeral_bound. destruct (Nat.eq_dec x'' x) as [EQ | NE].
  - subst x''. rewrite cons_subst_same. reflexivity.
  - rewrite cons_subst_other by exact NE. reflexivity.
Qed.

Lemma isPR_open_numeral_bound_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (x : ivar) (x' : ivar) (x'' : ivar)
  : isPR_program (isPR_open_numeral n env (open_numeral_bound r x x') PR x'') = isPR_program (isPR_bound_subst n (fun xs : Vector.t nat n => open_numeral_subst (env xs) r) x x' (isPR_open_numeral n env r PR) x'').
Proof.
  unfold isPR_open_numeral, open_numeral_subst, open_numeral_bound, isPR_bound_subst. destruct (Nat.eq_dec x'' x) as [EQ | NE].
  - subst x''. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext. reflexivity.
  - rewrite isPR_program_ext. reflexivity.
Qed.

Lemma open_numeral_chi_fresh (r : ivar -> option ivar) (x : ivar) (p : frm L_arith) (x' : ivar)
  (FREE : is_free_in_frm x' (All_frm x p) = true)
  : r x' <> Some (chi_frm (open_numeral_subst (fun _ : ivar => 0) r) (All_frm x p)).
Proof.
  intros EQ. pose proof (chi_frm_not_free (open_numeral_subst (fun _ : ivar => 0) r) (All_frm x p) x' FREE) as FRESH.
  unfold open_numeral_subst in FRESH. rewrite EQ in FRESH. rewrite is_free_in_trm_unfold, Nat.eqb_refl in FRESH. discriminate FRESH.
Qed.

Lemma chi_frm_compose_all (r : subst L_arith) (s : subst L_arith) (x : ivar) (p : frm L_arith)
  : chi_frm (subst_compose r s) (All_frm x p) = chi_frm s (subst_frm r (All_frm x p)).
Proof.
  pose proof (subst_compose_frm_spec (All_frm x p) r s) as EQ.
  rewrite subst_frm_All in EQ. rewrite subst_frm_All with (s := r) in EQ. rewrite subst_frm_All with (s := s) in EQ.
  injection EQ as EQ EQ'. exact EQ.
Qed.

Corollary open_numeral_bound_frm (env : ivar -> nat) (r : ivar -> option ivar) (x : ivar) (x' : ivar) (p : frm L_arith)
  : subst_frm (open_numeral_subst env (open_numeral_bound r x x')) p = subst_frm (cons_subst x (Var_trm x') (open_numeral_subst env r)) p.
Proof.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros x'' FREE. eapply open_numeral_bound_subst.
Qed.

Corollary open_numeral_chi_after (env : ivar -> nat) (r : ivar -> option ivar) (s : subst L_arith) (s' : subst L_arith) (x : ivar) (p : frm L_arith)
  (SAME : forall x' : ivar, last_ivar_trm (s x') = last_ivar_trm (s' x'))
  : chi_frm s (subst_frm (open_numeral_subst env r) (All_frm x p)) = chi_frm (subst_compose (open_numeral_subst (fun _ : ivar => 0) r) s') (All_frm x p).
Proof.
  rewrite <- chi_frm_compose_all. eapply chi_frm_last_same. intros x'. eapply open_numeral_after_last_same. exact SAME.
Qed.

Corollary frm_trace_substituted_all (r : subst L_arith) (s : subst L_arith) (sigma : nat) (x : ivar) (p : frm L_arith)
  : frm_trace s sigma (subst_frm r (All_frm x p)) = trace_entry sigma (code_frm (subst_frm r (All_frm x p))) (code_frm (subst_frm s (subst_frm r (All_frm x p)))) :: frm_trace (cons_subst (chi_frm r (All_frm x p)) (Var_trm (chi_frm s (subst_frm r (All_frm x p)))) s) (lcode_cons (cpInv (chi_frm r (All_frm x p)) (node 0 [chi_frm s (subst_frm r (All_frm x p))])) sigma) (subst_frm (cons_subst x (Var_trm (chi_frm r (All_frm x p))) r) p).
Proof.
  rewrite subst_frm_All. reflexivity.
Qed.

Lemma open_numeral_after_bound_subst (env : ivar -> nat) (r : ivar -> option ivar) (s : subst L_arith) (x : ivar) (x' : ivar) (x'' : ivar) (p : frm L_arith) (z : ivar)
  (FRESH : forall z' : ivar, is_free_in_frm z' (All_frm x p) = true -> r z' <> Some x')
  (FREE : is_free_in_frm z p = true)
  : subst_compose (open_numeral_subst env (open_numeral_bound r x x')) (cons_subst x' (Var_trm x'') s) z = cons_subst x (Var_trm x'') (subst_compose (open_numeral_subst env r) s) z.
Proof.
  unfold subst_compose. rewrite open_numeral_bound_subst. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. repeat rewrite cons_subst_same. rewrite subst_trm_Var, cons_subst_same. reflexivity.
  - repeat rewrite cons_subst_other by exact NE. unfold open_numeral_subst. destruct (r z) as [z' | ] eqn: VAR.
    + assert (NE' : z' <> x').
      { intros EQ. subst z'. eapply FRESH; [ | exact VAR]. rewrite is_free_in_frm_unfold, andb_true_iff, negb_true_iff, Nat.eqb_neq. now split. }
      repeat rewrite subst_trm_Var. rewrite cons_subst_other by exact NE'. reflexivity.
    + unfold numeral_subst. repeat rewrite subst_trm_numeral. reflexivity.
Qed.

Lemma isPR_open_numeral_after_bound_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (x : ivar) (x' : ivar) (x'' : ivar) (p : frm L_arith) (z : ivar)
  (FRESH : forall z' : ivar, is_free_in_frm z' (All_frm x p) = true -> r z' <> Some x')
  (FREE : is_free_in_frm z p = true)
  : isPR_program (isPR_open_numeral_after n env (open_numeral_bound r x x') (fun xs : Vector.t nat n => cons_subst x' (Var_trm x'') (s xs)) PR (isPR_bound_subst n s x' x'' PR') z) = isPR_program (isPR_bound_subst n (fun xs : Vector.t nat n => subst_compose (open_numeral_subst (env xs) r) (s xs)) x x'' (isPR_open_numeral_after n env r s PR PR') z).
Proof.
  unfold isPR_open_numeral_after, open_numeral_subst, open_numeral_bound, isPR_bound_subst, subst_compose. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. cbn [eq_rec_r eq_rec eq_rect eq_sym]. destruct (Nat.eq_dec x' x') as [EQ | NE]; [ | contradiction].
    replace EQ with (eq_refl x') by eapply eq_pirrel_fromEqDec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. repeat rewrite isPR_program_ext. reflexivity.
  - rewrite isPR_program_ext. destruct (r z) as [z' | ] eqn: VAR.
    + destruct (Nat.eq_dec z' x') as [EQ | NE'].
      * subst z'. exfalso. eapply FRESH; [ | exact VAR]. rewrite is_free_in_frm_unfold, andb_true_iff, negb_true_iff, Nat.eqb_neq. now split.
      * rewrite isPR_program_ext. reflexivity.
    + unfold isPR_quoted_variable_after. repeat rewrite isPR_program_ext. reflexivity.
Qed.

Lemma isPR_open_numeral_frm_bound_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (x : ivar) (x' : ivar)
  : isPR_program (isPR_open_numeral_frm n env (open_numeral_bound r x x') p PR) = isPR_program (isPR_code_subst_frm n (fun xs : Vector.t nat n => cons_subst x (Var_trm x') (open_numeral_subst (env xs) r)) (cons_subst x (Var_trm x') (open_numeral_subst (fun _ : ivar => 0) r)) p (isPR_bound_subst n (fun xs : Vector.t nat n => open_numeral_subst (env xs) r) x x' (isPR_open_numeral n env r PR)) (bound_subst_last_same n (fun xs : Vector.t nat n => open_numeral_subst (env xs) r) (open_numeral_subst (fun _ : ivar => 0) r) x x' (fun xs : Vector.t nat n => open_numeral_last_same (env xs) r))).
Proof.
  unfold isPR_open_numeral_frm. eapply isPR_code_subst_frm_program_ext.
  - intros z FREE. eapply isPR_open_numeral_bound_program.
  - intros z FREE. rewrite open_numeral_bound_subst. reflexivity.
Qed.

Lemma isPR_open_numeral_frm_after_bound_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) (x : ivar) (x' : ivar) (x'' : ivar)
  (FRESH : forall z : ivar, is_free_in_frm z (All_frm x p) = true -> r z <> Some x')
  : isPR_program (isPR_open_numeral_frm_after n env (open_numeral_bound r x x') (fun xs : Vector.t nat n => cons_subst x' (Var_trm x'') (s xs)) (cons_subst x' (Var_trm x'') s') p PR (isPR_bound_subst n s x' x'' PR') (bound_subst_last_same n s s' x' x'' SAME)) = isPR_program (isPR_code_subst_frm n (fun xs : Vector.t nat n => cons_subst x (Var_trm x'') (subst_compose (open_numeral_subst (env xs) r) (s xs))) (cons_subst x (Var_trm x'') (subst_compose (open_numeral_subst (fun _ : ivar => 0) r) s')) p (isPR_bound_subst n (fun xs : Vector.t nat n => subst_compose (open_numeral_subst (env xs) r) (s xs)) x x'' (isPR_open_numeral_after n env r s PR PR')) (bound_subst_last_same n (fun xs : Vector.t nat n => subst_compose (open_numeral_subst (env xs) r) (s xs)) (subst_compose (open_numeral_subst (fun _ : ivar => 0) r) s') x x'' (fun xs : Vector.t nat n => fun z : ivar => open_numeral_after_last_same (env xs) r (s xs) s' z (SAME xs)))).
Proof.
  unfold isPR_open_numeral_frm_after. rewrite isPR_program_ext. eapply isPR_code_subst_frm_program_ext.
  - intros z FREE. eapply isPR_open_numeral_after_bound_program; [exact FRESH | exact FREE].
  - intros z FREE. rewrite open_numeral_after_bound_subst with (p := p); [reflexivity | exact FRESH | exact FREE].
Qed.

Fixpoint isPR_open_numeral_frm_trace (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) (PR_sigma : isPR n sigma) {struct p}
  : isPR n (fun xs : Vector.t nat n => encode_list id (frm_trace (s xs) (sigma xs) (subst_frm (open_numeral_subst (env xs) r) p))).
Proof.
  destruct p as [R ts | t t' | p | p p' | x p].
  - eapply isPR_encode_cons.
    + eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
      * exact (isPR_open_numeral_frm n env r (Rel_frm R ts) PR).
      * exact (isPR_open_numeral_frm_after n env r s s' (Rel_frm R ts) PR PR' SAME).
    + eapply isPR_substituted_trms_trace.
      * exact (isPR_open_numeral n env r PR).
      * exact (isPR_open_numeral_after n env r s PR PR').
      * exact (isPR_open_numeral_trace n env r s sigma PR PR' PR_sigma).
      * exact PR_sigma.
  - eapply isPR_encode_cons.
    + eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
      * exact (isPR_open_numeral_frm n env r (Eqn_frm t t') PR).
      * exact (isPR_open_numeral_frm_after n env r s s' (Eqn_frm t t') PR PR' SAME).
    + eapply isPR_encode_app; eapply isPR_substituted_trm_trace; [exact (isPR_open_numeral n env r PR) | exact (isPR_open_numeral_after n env r s PR PR') | exact (isPR_open_numeral_trace n env r s sigma PR PR' PR_sigma) | exact PR_sigma | exact (isPR_open_numeral n env r PR) | exact (isPR_open_numeral_after n env r s PR PR') | exact (isPR_open_numeral_trace n env r s sigma PR PR' PR_sigma) | exact PR_sigma].
  - eapply isPR_encode_cons.
    + eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
      * exact (isPR_open_numeral_frm n env r (Neg_frm p) PR).
      * exact (isPR_open_numeral_frm_after n env r s s' (Neg_frm p) PR PR' SAME).
    + eapply isPR_open_numeral_frm_trace; [exact PR | exact PR' | exact SAME | exact PR_sigma].
  - eapply isPR_encode_cons.
    + eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
      * exact (isPR_open_numeral_frm n env r (Imp_frm p p') PR).
      * exact (isPR_open_numeral_frm_after n env r s s' (Imp_frm p p') PR PR' SAME).
    + eapply isPR_encode_app; eapply isPR_open_numeral_frm_trace; [exact PR | exact PR' | exact SAME | exact PR_sigma | exact PR | exact PR' | exact SAME | exact PR_sigma].
  - set (x' := chi_frm (open_numeral_subst (fun _ : ivar => 0) r) (All_frm x p)).
    set (x'' := chi_frm (subst_compose (open_numeral_subst (fun _ : ivar => 0) r) s') (All_frm x p)).
    eapply isPR_ext with (f := fun xs : Vector.t nat n => encode_list id (trace_entry (sigma xs) (code_frm (subst_frm (open_numeral_subst (env xs) r) (All_frm x p))) (code_frm (subst_frm (s xs) (subst_frm (open_numeral_subst (env xs) r) (All_frm x p)))) :: frm_trace (cons_subst x' (Var_trm x'') (s xs)) (lcode_cons (cpInv x' (node 0 [x''])) (sigma xs)) (subst_frm (open_numeral_subst (env xs) (open_numeral_bound r x x')) p))).
    + eapply isPR_encode_cons.
      * eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
        { exact (isPR_open_numeral_frm n env r (All_frm x p) PR). }
        { exact (isPR_open_numeral_frm_after n env r s s' (All_frm x p) PR PR' SAME). }
      * eapply isPR_open_numeral_frm_trace with (s' := cons_subst x' (Var_trm x'') s').
        { exact PR. }
        { exact (isPR_bound_subst n s x' x'' PR'). }
        { eapply bound_subst_last_same. exact SAME. }
        { exact (isPR_bound_sigma n sigma x' x'' PR_sigma). }
    + intros xs. rewrite frm_trace_substituted_all.
      assert (CHI : chi_frm (open_numeral_subst (env xs) r) (All_frm x p) = x').
      { eapply chi_frm_last_same. eapply open_numeral_last_same. }
      assert (CHI' : chi_frm (s xs) (subst_frm (open_numeral_subst (env xs) r) (All_frm x p)) = x'').
      { eapply open_numeral_chi_after. exact (SAME xs). }
      rewrite CHI, CHI', open_numeral_bound_frm. reflexivity.
Defined.

Theorem PA_open_numeral_trace_case (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (PR_sigma : isPR n sigma) (x : ivar)
  (LOOKUP : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall x' : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR' x'))) ins c -> PA_context ps ⊢ program_at sigma_lookup_program [sigma'; numeral x'] c)
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_open_numeral n env r PR x)) (isPR_program (isPR_open_numeral_after n env r s PR PR' x)) (isPR_program (isPR_open_numeral_trace n env r s sigma PR PR' PR_sigma x)).
Proof.
  unfold isPR_open_numeral, isPR_open_numeral_after, isPR_open_numeral_trace, open_numeral_subst. destruct (r x) as [x' | ].
  - eapply PA_substituted_trace_static_case with (c := code_trm (Var_trm x')).
    eapply PA_trm_trace_case with (t := Var_trm x'); [exact LOOKUP].
  - unfold isPR_quoted_variable_after, isPR_quoted_variable_trace. repeat rewrite isPR_program_ext. eapply PA_numeral_trace_case.
Qed.

(** The source of the quantifier is itself computed. The chosen binder is
    checked against the actual code_chi program before the entry is added
    to the same substitution trace used by the proof checker. *)
Lemma PA_substituted_trace_all_case (n : nat) (sigma : Vector.t nat n -> nat) (PR_sigma : isPR n sigma) (x : ivar) (x' : ivar) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (fs : Vector.t nat n -> list nat) (PR : isPR n f) (PR' : isPR n f') (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs))) (p : PrimRec n) (p' : PrimRec n) (p'' : PrimRec n)
  (BUILD : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, forall c' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p) ins c -> PA_context ps ⊢ program_at (node2_program 9) [numeral x; c] c' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins c')
  (BUILD' : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall r : trm L_arith, forall r' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p') ins r -> PA_context ps ⊢ program_at (node2_program 9) [numeral x'; r] r' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins r')
  (CHI : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins c -> PA_context ps ⊢ program_at code_chi_program [sigma'; c] (numeral x'))
  (TAIL : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall tr : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p'') ins tr -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PRS)) ins tr)
  (IH : substituted_trace_case n (isPR_program (isPR_bound_sigma n sigma x x' PR_sigma)) p p' p'')
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program PR) (isPR_program PR') (isPR_program (isPR_encode_cons n (fun xs : Vector.t nat n => trace_entry (sigma xs) (f xs) (f' xs)) fs (isPR_trace_entry_dynamic n sigma f f' PR_sigma PR PR') PRS)).
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [numeral (cpInv x (node 0 [x'])); sigma']); [reflexivity | ]. intros sigma''.
  eapply IH with (sigma := sigma''); [exact LEN | | ].
  { eapply PA_bound_sigma_intro with (sigma' := sigma'); [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. exact SIGMA. }
  intros ps' EXTENDS c r tr [SOURCE VALUE TRACE ENTRY VALID].
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 9)) (ins := [numeral x; c]); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 9)) (ins := [numeral x'; r]); [reflexivity | ]. intros r'.
  set (ps'' := program_at (node2_program 9) [numeral x'; r] r' :: program_at (node2_program 9) [numeral x; c] c' :: ps').
  assert (SIGMA' : PA_context ps'' ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma').
  { do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | ]. eapply proves_insert. exact SIGMA. }
  assert (SOURCE' : PA_context ps'' ⊢ program_at (fromPrimRec (isPR_program PR)) ins c').
  { eapply BUILD with (c := c); [exact LEN | | ].
    - do 2 eapply proves_insert. exact SOURCE.
    - eapply proves_insert. eapply proves_insert_hyp.
  }
  eapply PA_substituted_trace_cons_case with (sigma' := sigma') (c := c') (r := r') (tr := tr) (PR := PR) (PR' := PR') (PRS := PRS) (PR_sigma := PR_sigma); [exact LEN | exact SIGMA' | exact SOURCE' | | | | | ].
  - eapply BUILD' with (r := r); [exact LEN | | eapply proves_insert_hyp]. do 2 eapply proves_insert. exact VALUE.
  - eapply TAIL; [exact LEN | ]. do 2 eapply proves_insert. exact TRACE.
  - do 2 eapply proves_insert. exact VALID.
  - intros ps''' EXTENDS' tr' SUB.
    eapply PA_entry_check_all_nodes with (sigma' := sigma'') (c' := c) (r' := r) (x := numeral x) (x' := numeral x') (v := numeral (node 0 [x'])) (d' := numeral (cpInv x (node 0 [x']))).
    + eapply extend_proves; [exact EXTENDS' | ]. eapply proves_insert. eapply proves_insert_hyp.
    + eapply extend_proves; [exact EXTENDS' | eapply proves_insert_hyp].
    + eapply CHI with (ins := ins); [exact LEN | | ].
      * eapply extend_proves; [exact EXTENDS' | exact SIGMA'].
      * eapply extend_proves; [exact EXTENDS' | exact SOURCE'].
    + eapply PA_program_numeral with (p := node1_program 0) (xs := VCons 0 x' VNil) (m := node 0 [x']). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply PA_program_numeral with (p := pair_program) (xs := VCons 1 x (VCons 0 (node 0 [x']) VNil)) (m := cpInv x (node 0 [x'])). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply extend_proves; [exact EXTENDS' | ]. do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply proves_insert_hyp].
    + eapply PA_has_entry_subset with (tr := tr); [exact SUB | ]. eapply extend_proves; [exact EXTENDS' | ]. do 2 eapply proves_insert. exact ENTRY.
  - intros ps''' EXTENDS' tr' DATA. eapply CASE with (c := c') (r := r') (tr := tr'); [ | exact DATA].
    intros q IN. eapply EXTENDS'. do 2 right. eapply EXTENDS. now right.
Qed.

Theorem PA_open_numeral_frm_trace_case (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) (PR_sigma : isPR n sigma)
  (LOOKUP : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma' : trm L_arith, forall x : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins c -> PA_context ps ⊢ program_at sigma_lookup_program [sigma'; numeral x] c)
  (FVS : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins c -> PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id (fvs_trm (s' x)))))
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_open_numeral_frm n env r p PR)) (isPR_program (isPR_open_numeral_frm_after n env r s s' p PR PR' SAME)) (isPR_program (isPR_open_numeral_frm_trace n env r s s' sigma p PR PR' SAME PR_sigma)).
Proof.
  revert r s s' sigma PR' SAME PR_sigma LOOKUP FVS.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros r s s' sigma PR' SAME PR_sigma LOOKUP FVS.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. cbn [isPR_open_numeral_frm_trace].
    eapply PA_substituted_trace_binary_case with (tag := 5); [tauto | | | | | ].
    + intros ps ins c c' c'' LEN SOURCE SOURCE' NODE. unfold isPR_open_numeral_frm.
      eapply PA_code_subst_lt_intro with (t := t) (t' := t'); [exact LEN | exact SOURCE | exact SOURCE' | exact NODE].
    + intros ps ins c c' c'' LEN VALUE VALUE' NODE. unfold isPR_open_numeral_frm_after. rewrite isPR_program_ext.
      eapply PA_code_subst_lt_intro with (t := t) (t' := t'); [exact LEN | exact VALUE | exact VALUE' | exact NODE].
    + intros ps ins tr tr' tr'' LEN TRACE TRACE' APP. eapply PA_substituted_trms_trace_pair_intro; [exact LEN | exact TRACE | exact TRACE' | exact APP].
    + eapply PA_substituted_trm_trace_case. intros z. eapply PA_open_numeral_trace_case. exact LOOKUP.
    + eapply PA_substituted_trm_trace_case. intros z. eapply PA_open_numeral_trace_case. exact LOOKUP.
  - cbn [isPR_open_numeral_frm_trace]. eapply PA_substituted_trace_binary_case with (tag := 6); [tauto | | | | | ].
    + intros ps ins c c' c'' LEN SOURCE SOURCE' NODE. unfold isPR_open_numeral_frm. cbn [isPR_code_subst_frm].
      eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := c) (t' := c'); [exact LEN | exact SOURCE | exact SOURCE' | exact NODE].
    + intros ps ins c c' c'' LEN VALUE VALUE' NODE. unfold isPR_open_numeral_frm_after. rewrite isPR_program_ext. cbn [isPR_code_subst_frm].
      eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := c) (t' := c'); [exact LEN | exact VALUE | exact VALUE' | exact NODE].
    + intros ps ins tr tr' tr'' LEN TRACE TRACE' APP. unfold isPR_encode_app. rewrite isPR_program_ext.
      eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := tr) (t' := tr'); [exact LEN | exact TRACE | exact TRACE' | exact APP].
    + eapply PA_substituted_trm_trace_case. intros z. eapply PA_open_numeral_trace_case. exact LOOKUP.
    + eapply PA_substituted_trm_trace_case. intros z. eapply PA_open_numeral_trace_case. exact LOOKUP.
  - cbn [isPR_open_numeral_frm_trace]. eapply PA_substituted_trace_unary_case with (tag := 7); [now right | | | | ].
    + intros ps ins c c' LEN SOURCE NODE. unfold isPR_open_numeral_frm. cbn [isPR_code_subst_frm].
      eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := c); [exact LEN | exact SOURCE | exact NODE].
    + intros ps ins c c' LEN VALUE NODE. unfold isPR_open_numeral_frm_after. rewrite isPR_program_ext. cbn [isPR_code_subst_frm].
      eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := c); [exact LEN | exact VALUE | exact NODE].
    + intros ps ins tr LEN TRACE. exact TRACE.
    + unfold isPR_open_numeral_frm, isPR_open_numeral_frm_after in IH. setoid_rewrite isPR_program_ext in IH. eapply IH; [exact LOOKUP | exact FVS].
  - cbn [isPR_open_numeral_frm_trace]. eapply PA_substituted_trace_binary_case with (tag := 8); [tauto | | | | | ].
    + intros ps ins c c' c'' LEN SOURCE SOURCE' NODE. unfold isPR_open_numeral_frm. cbn [isPR_code_subst_frm].
      eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c) (t' := c'); [exact LEN | exact SOURCE | exact SOURCE' | exact NODE].
    + intros ps ins c c' c'' LEN VALUE VALUE' NODE. unfold isPR_open_numeral_frm_after. rewrite isPR_program_ext. cbn [isPR_code_subst_frm].
      eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c) (t' := c'); [exact LEN | exact VALUE | exact VALUE' | exact NODE].
    + intros ps ins tr tr' tr'' LEN TRACE TRACE' APP. unfold isPR_encode_app. rewrite isPR_program_ext.
      eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := tr) (t' := tr'); [exact LEN | exact TRACE | exact TRACE' | exact APP].
    + unfold isPR_open_numeral_frm, isPR_open_numeral_frm_after in IH. setoid_rewrite isPR_program_ext in IH. eapply IH; [exact LOOKUP | exact FVS].
    + unfold isPR_open_numeral_frm, isPR_open_numeral_frm_after in IH'. setoid_rewrite isPR_program_ext in IH'. eapply IH'; [exact LOOKUP | exact FVS].
  - cbn [isPR_open_numeral_frm_trace]. rewrite isPR_program_ext.
    set (x' := chi_frm (open_numeral_subst (fun _ : ivar => 0) r) (All_frm x p)).
    set (x'' := chi_frm (subst_compose (open_numeral_subst (fun _ : ivar => 0) r) s') (All_frm x p)).
    eapply PA_substituted_trace_all_case with (x := x') (x' := x''); [ | | | | ].
    + intros ps ins c c' LEN SOURCE NODE. unfold isPR_open_numeral_frm. cbn [isPR_code_subst_frm]. rewrite isPR_program_ext.
      eapply PA_program_compose2 with (PR_f := isPR2_node2 9) (t := numeral x') (t' := c); [exact LEN | | | exact NODE].
      * eapply PA_program_const_value. exact LEN.
      * rewrite <- isPR_open_numeral_frm_bound_program. exact SOURCE.
    + intros ps ins c c' LEN VALUE NODE. unfold isPR_open_numeral_frm_after. rewrite isPR_program_ext. cbn [isPR_code_subst_frm]. rewrite isPR_program_ext.
      eapply PA_program_compose2 with (PR_f := isPR2_node2 9) (t := numeral x'') (t' := c); [exact LEN | | | exact NODE].
      * eapply PA_program_const_value. exact LEN.
      * rewrite <- isPR_open_numeral_frm_after_bound_program with (x' := x'); [exact VALUE | ]. eapply open_numeral_chi_fresh.
    + intros ps ins sigma' c LEN SIGMA SOURCE. unfold x''. rewrite chi_frm_compose_all.
      eapply PA_substituted_formula_chi with (PR := isPR_open_numeral n env r PR) (PR' := PR') (PR_sigma := PR_sigma) (ins := ins); [exact LOOKUP | | exact FVS | exact LEN | exact SIGMA | exact SOURCE].
      intros ps' ins' z c' LEN' CODE. eapply PA_open_numeral_fvs; [exact LEN' | exact CODE].
    + intros ps ins tr LEN TRACE. exact TRACE.
    + eapply IH.
      * eapply PA_bound_lookup. exact LOOKUP.
      * eapply PA_bound_fvs. exact FVS.
Qed.

Theorem PA_open_numeral_frm_trace_check (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (sigma : Vector.t nat n -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x)) (PR_sigma : isPR n sigma) (ins : list (trm L_arith)) (sigma' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (tr : trm L_arith)
  (LOOKUP : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall sigma'' : trm L_arith, forall x : ivar, forall c'' : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins' sigma'' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins' c'' -> PA_context ps' ⊢ program_at sigma_lookup_program [sigma''; numeral x] c'')
  (FVS : forall ps' : list (frm L_arith), forall ins' : list (trm L_arith), forall x : ivar, forall c'' : trm L_arith, length ins' = n -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins' c'' -> PA_context ps' ⊢ program_at code_fvs_program [c''] (numeral (encode_list id (fvs_trm (s' x)))))
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm n env r p PR))) ins c)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm_after n env r s s' p PR PR' SAME))) ins c')
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm_trace n env r s s' sigma p PR PR' SAME PR_sigma))) ins tr)
  : PA_context ps ⊢ program_at subst_check_program [sigma'; c; c'; tr] (Succ Zero).
Proof.
  assert (PROPERTIES : PA_context ps ⊢ Con_frm (program_at has_entry_program [tr; sigma'; c; c'] (Succ Zero)) (trace_fragment_at tr)).
  { eapply PA_substituted_trace_properties; [ | exact LEN | exact SIGMA | exact SOURCE | exact VALUE | exact TRACE]. eapply PA_open_numeral_frm_trace_case; [exact LOOKUP | exact FVS]. }
  eapply PA_trace_fragment_check.
  - eapply ConjunctionE2. exact PROPERTIES.
  - eapply ConjunctionE1. exact PROPERTIES.
Qed.

Definition isPR_open_numeral_subst_code (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (PR' : isPR n f) : isPR n (fun xs : Vector.t nat n => code_frm (subst_frm (one_subst x (numeral (f xs))) (subst_frm (open_numeral_subst (env xs) r) p))) :=
  isPR_open_numeral_frm_after n env r (fun xs : Vector.t nat n => one_subst x (numeral (f xs))) (one_subst x Zero) p PR (isPR_numeral_one_subst n x f PR') (fun xs : Vector.t nat n => fun x' : ivar => last_ivar_one_subst_numeral x x' (f xs)).

Definition isPR_open_numeral_FA1_trace (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (PR' : isPR n f) : isPR n (fun xs : Vector.t nat n => encode_list id (frm_trace (one_subst x (numeral (f xs))) (one_sigma x (numeral (f xs))) (subst_frm (open_numeral_subst (env xs) r) p))) :=
  isPR_open_numeral_frm_trace n env r (fun xs : Vector.t nat n => one_subst x (numeral (f xs))) (one_subst x Zero) (fun xs : Vector.t nat n => one_sigma x (numeral (f xs))) p PR (isPR_numeral_one_subst n x f PR') (fun xs : Vector.t nat n => fun x' : ivar => last_ivar_one_subst_numeral x x' (f xs)) (isPR_numeral_one_sigma n x f PR').

Theorem PA_open_numeral_FA1_trace_check (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (PR' : isPR n f) (ins : list (trm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (tr : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_one_sigma n x f PR'))) ins sigma)
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm n env r p PR))) ins c)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_subst_code n env r x p f PR PR'))) ins c')
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_FA1_trace n env r x p f PR PR'))) ins tr)
  : PA_context ps ⊢ program_at subst_check_program [sigma; c; c'; tr] (Succ Zero).
Proof.
  eapply PA_open_numeral_frm_trace_check; [ | | exact LEN | exact SIGMA | exact SOURCE | exact VALUE | exact TRACE].
  - intros ps' ins' sigma' x' c'' LEN' SIGMA' VALUE'. eapply PA_numeral_one_lookup; [exact LEN' | exact SIGMA' | exact VALUE'].
  - intros ps' ins' x' c'' LEN' VALUE'. eapply PA_numeral_one_fvs; [exact LEN' | exact VALUE'].
Qed.

Lemma PA_open_numeral_frm_valid (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm n env r p PR))) ins c)
  : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero).
Proof.
  eapply PA_frm_check_intro. unfold isPR_open_numeral_frm in SOURCE.
  eapply PA_code_subst_frm_valid; [ | exact LEN | exact SOURCE]. intros ps' ins' x c' LEN' VALUE.
  unfold isPR_open_numeral, open_numeral_subst in VALUE. destruct (r x) as [x' | ].
  - eapply PA_program_result_check with (p := const_program n (code_trm (Var_trm x'))) (ins := ins') (c' := numeral (code_trm (Var_trm x'))); [exact LEN' | exact VALUE | | ].
    + eapply PA_program_const_value. exact LEN'.
    + eapply PA_trm_value_var with (x := numeral x'). eapply PA_program_numeral with (p := node1_program 0) (xs := VCons 0 x' VNil) (m := code_trm (Var_trm x')). eapply fromPrimRec_good. eapply isPR_program_spec.
  - unfold isPR_code_numeral in VALUE. rewrite isPR_program_ext in VALUE.
    eapply PA_program_compose1_case with (PROVE := VALUE); [exact LEN' | ]. intros ps'' EXTENDS t INPUT NUMERAL. eapply PA_numeral_code_value. exact NUMERAL.
Qed.

Theorem PA_closed_proof_exists_FA1 (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (c : trm L_arith) (x : trm L_arith) (t : trm L_arith) (c' : trm L_arith) (tr : trm L_arith) (sigma : trm L_arith) (all : trm L_arith) (imp : trm L_arith)
  (VALID : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero))
  (VALID' : PA_context ps ⊢ program_at trm_check_program [t] (Succ Zero))
  (SIGMA : PA_context ps ⊢ program_at one_sigma_program [x; t] sigma)
  (CHECK : PA_context ps ⊢ program_at subst_check_program [sigma; c; c'; tr] (Succ Zero))
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [x; c] all)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [all; c'] imp)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax imp.
Proof.
  eapply PA_list_code_total_case with (xs := [c; x; t; c'; tr]). intros ps' EXTENDS cs FIELDS.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [numeral 6; cs]); [reflexivity | ]. intros q.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [Zero; imp]); [reflexivity | ]. intros out.
  set (ps'' := program_at res_program [Zero; imp] out :: program_at list_cons_program [numeral 6; cs] q :: ps').
  change (PA_context ps'' ⊢ closed_proof_exists ax PR_ax imp).
  assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
  { intros p IN. do 2 right. eapply EXTENDS. exact IN. }
  assert (FIELDS' : list_code ps'' [c; x; t; c'; tr] cs).
  { eapply list_code_extends; [ | exact FIELDS]. intros p IN. do 2 right. exact IN. }
  assert (NODE : PA_context ps'' ⊢ program_at list_cons_program [numeral 6; cs] q).
  { eapply proves_insert. eapply proves_insert_hyp. }
  eapply PA_closed_proof_exists_intro with (q := q). eapply PA_closed_proof_intro with (hs := Zero) (r := out); [ | eapply proves_insert_hyp | eapply PA_closed_hyps_nil].
  eapply PA_proof_FA1_intro with (c := c) (x := x) (t := t) (c' := c') (tr := tr) (sigma := sigma) (all := all) (imp := imp).
  - eapply extend_proves; [exact LIFT | exact VALID].
  - eapply extend_proves; [exact LIFT | exact VALID'].
  - eapply extend_proves; [exact LIFT | exact SIGMA].
  - eapply extend_proves; [exact LIFT | exact CHECK].
  - eapply extend_proves; [exact LIFT | exact ALL].
  - eapply extend_proves; [exact LIFT | exact IMP].
  - eapply PA_node_list_tag. exact NODE.
  - eapply PA_node_list_arity with (xs := [c; x; t; c'; tr]) (cs := cs); [exact FIELDS' | exact NODE].
  - eapply PA_node_list_child with (tag := 6) (xs := [c; x; t; c'; tr]) (cs := cs) (i := 0); [exact FIELDS' | exact NODE | repeat econs].
  - eapply PA_node_list_child with (tag := 6) (xs := [c; x; t; c'; tr]) (cs := cs) (i := 1); [exact FIELDS' | exact NODE | repeat econs].
  - eapply PA_node_list_child with (tag := 6) (xs := [c; x; t; c'; tr]) (cs := cs) (i := 2); [exact FIELDS' | exact NODE | repeat econs].
  - eapply PA_node_list_child with (tag := 6) (xs := [c; x; t; c'; tr]) (cs := cs) (i := 3); [exact FIELDS' | exact NODE | repeat econs].
  - eapply PA_node_list_child with (tag := 6) (xs := [c; x; t; c'; tr]) (cs := cs) (i := 4); [exact FIELDS' | exact NODE | repeat econs].
  - eapply proves_insert_hyp.
Qed.

Theorem PA_open_numeral_FA1_exists (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (PR' : isPR n f) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (all : trm L_arith) (imp : trm L_arith)
  (LEN : length ins = n)
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm n env r p PR))) ins c)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_subst_code n env r x p f PR PR'))) ins c')
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [numeral x; c] all)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [all; c'] imp)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax imp.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR_code_numeral n f PR')) (ins := ins); [exact LEN | ]. intros t.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [numeral x; t]); [reflexivity | ]. intros e.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [e; Zero]); [reflexivity | ]. intros sigma.
  eapply PA_program_total_case with (p := isPR_program (isPR_open_numeral_FA1_trace n env r x p f PR PR')) (ins := ins); [exact LEN | ]. intros tr.
  set (ps' := program_at (fromPrimRec (isPR_program (isPR_open_numeral_FA1_trace n env r x p f PR PR'))) ins tr :: program_at list_cons_program [e; Zero] sigma :: program_at pair_program [numeral x; t] e :: program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR'))) ins t :: ps).
  change (PA_context ps' ⊢ closed_proof_exists ax PR_ax imp).
  assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps')).
  { intros q IN. do 4 right. exact IN. }
  assert (NUMERAL : PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR'))) ins t).
  { do 3 eapply proves_insert. eapply proves_insert_hyp. }
  assert (PAIR : PA_context ps' ⊢ program_at pair_program [numeral x; t] e).
  { do 2 eapply proves_insert. eapply proves_insert_hyp. }
  assert (CONS : PA_context ps' ⊢ program_at list_cons_program [e; Zero] sigma).
  { eapply proves_insert. eapply proves_insert_hyp. }
  eapply PA_closed_proof_exists_FA1 with (c := c) (x := numeral x) (t := t) (c' := c') (tr := tr) (sigma := sigma) (all := all).
  - eapply PA_open_numeral_frm_valid with (ins := ins); [exact LEN | ]. eapply extend_proves; [exact LIFT | exact SOURCE].
  - unfold isPR_code_numeral in NUMERAL. rewrite isPR_program_ext in NUMERAL.
    eapply PA_program_compose1_case with (PROVE := NUMERAL); [exact LEN | ]. intros ps'' EXTENDS m INPUT NUMERAL'. eapply PA_numeral_code_valid. exact NUMERAL'.
  - eapply PeanoProofRules.PA_one_sigma_intro; [exact PAIR | exact CONS].
  - eapply PA_open_numeral_FA1_trace_check with (ins := ins) (f := f) (PR := PR) (PR' := PR'); [exact LEN | | | | eapply proves_insert_hyp].
    + eapply PA_numeral_one_sigma_intro; [exact LEN | exact NUMERAL | exact PAIR | exact CONS].
    + eapply extend_proves; [exact LIFT | exact SOURCE].
    + eapply extend_proves; [exact LIFT | exact VALUE].
  - eapply extend_proves; [exact LIFT | exact ALL].
  - eapply extend_proves; [exact LIFT | exact IMP].
Qed.

Theorem PA_open_numeral_AllE_exists (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (env : Vector.t nat n -> ivar -> nat) (r : ivar -> option ivar) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (PR' : isPR n f) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (all : trm L_arith)
  (LEN : length ins = n)
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm n env r p PR))) ins c)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_subst_code n env r x p f PR PR'))) ins c')
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [numeral x; c] all)
  (PROVE : PA_context ps ⊢ closed_proof_exists ax PR_ax all)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax c'.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [all; c']); [reflexivity | ]. intros imp.
  eapply PA_closed_proof_exists_MP with (c := all) (imp := imp); [ | | eapply proves_insert_hyp].
  - eapply PA_open_numeral_FA1_exists with (ins := ins) (f := f) (PR := PR) (PR' := PR'); [exact LEN | | | | eapply proves_insert_hyp].
    + eapply proves_insert. exact SOURCE.
    + eapply proves_insert. exact VALUE.
    + eapply proves_insert. exact ALL.
  - eapply proves_insert. exact PROVE.
Qed.

Lemma quoted_formula_open_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  : quoted_formula_program n env p PR = fromPrimRec (isPR_program (isPR_open_numeral_frm n env (fun _ : ivar => None) p PR)).
Proof.
  unfold quoted_formula_program, isPR_open_numeral_frm. f_equal. eapply isPR_code_subst_frm_program_ext.
  - intros x FREE. reflexivity.
  - intros x FREE. reflexivity.
Qed.

Lemma quoted_formula_instance_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (x : ivar) (x' : ivar)
  : fromPrimRec (isPR_program (isPR_open_numeral_subst_code n env (open_numeral_bound (fun _ : ivar => None) x x') x' p (fun xs : Vector.t nat n => env xs x) PR (PR x))) = quoted_formula_program n env p PR.
Proof.
  unfold isPR_open_numeral_subst_code, isPR_open_numeral_frm_after, quoted_formula_program. rewrite isPR_program_ext. f_equal. eapply isPR_code_subst_frm_program_ext.
  - intros z FREE. unfold isPR_open_numeral_after, open_numeral_subst, open_numeral_bound, subst_compose. destruct (Nat.eq_dec z x) as [EQ | NE].
    + subst z. unfold isPR_numeral_one_subst, isPR_one_subst_trm. destruct (Nat.eq_dec x' x') as [EQ | NE]; [ | contradiction].
      replace EQ with (eq_refl x') by eapply eq_pirrel_fromEqDec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext. reflexivity.
    + unfold isPR_quoted_variable_after. rewrite isPR_program_ext. reflexivity.
  - intros z FREE. unfold subst_compose, open_numeral_subst, open_numeral_bound. destruct (Nat.eq_dec z x) as [EQ | NE].
    + rewrite subst_trm_Var, one_subst_same. reflexivity.
    + reflexivity.
Qed.

Lemma PA_quoted_all_case (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (p : frm L_arith) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (ins : list (trm L_arith)) (all : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env (All_frm x p) PR) ins all)
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall c : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_open_numeral_frm n env (open_numeral_bound (fun _ : ivar => None) x (chi_frm (fun _ : ivar => Zero) (All_frm x p))) p PR))) ins c -> PA_context ps' ⊢ program_at (node2_program 9) [numeral (chi_frm (fun _ : ivar => Zero) (All_frm x p)); c] all -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  rewrite quoted_formula_open_program in QUOTE. unfold isPR_open_numeral_frm in QUOTE. cbn [isPR_code_subst_frm] in QUOTE. rewrite isPR_program_ext in QUOTE.
  eapply PA_program_compose_const_case with (PROVE := QUOTE); [exact LEN | ]. intros ps' EXTENDS c VALUE NODE.
  eapply CASE with (c := c); [exact EXTENDS | | exact NODE]. rewrite isPR_open_numeral_frm_bound_program. exact VALUE.
Qed.

Theorem PA_quoted_FA1_exists (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (p : frm L_arith) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (ins : list (trm L_arith)) (c : trm L_arith) (all : trm L_arith) (imp : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env (All_frm x p) PR) ins all)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [all; c] imp)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax imp.
Proof.
  eapply PA_quoted_all_case with (QUOTE := QUOTE); [exact LEN | ]. intros ps' EXTENDS c' SOURCE ALL.
  eapply PA_open_numeral_FA1_exists with (ins := ins) (f := fun xs : Vector.t nat n => env xs x) (PR := PR) (PR' := PR x); [exact LEN | exact SOURCE | | exact ALL | ].
  - rewrite quoted_formula_instance_program. eapply extend_proves; [exact EXTENDS | exact QUOTE'].
  - eapply extend_proves; [exact EXTENDS | exact IMP].
Qed.

Theorem PA_quoted_not_All_intro (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (p : frm L_arith) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env (Neg_frm p) PR) ins c)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_formula_program n env (Neg_frm (All_frm x p)) PR) ins c')
  (PROVE : PA_context ps ⊢ closed_proof_exists ax PR_ax c)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax c'.
Proof.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := All_frm x p) (ins := ins); [exact LEN | ]. intros all.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := p) (ins := ins); [exact LEN | ]. intros c''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [all; c'']); [reflexivity | ]. intros imp.
  eapply PA_quoted_propositional_apply2 with (pf := proof_cp1 (All_frm x p) p) (ins := ins) (PR := PR) (c := imp) (c' := c); [reflexivity | exact LEN | | | | | ].
  - eapply PA_quoted_imp_intro; [exact LEN | | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
  - do 3 eapply proves_insert. exact QUOTE.
  - do 3 eapply proves_insert. exact QUOTE'.
  - eapply PA_quoted_FA1_exists with (ins := ins) (x := x) (p := p) (PR := PR); [exact LEN | | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
  - do 3 eapply proves_insert. exact PROVE.
Qed.

Theorem PA_quoted_Exs_intro (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (p : frm L_arith) (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x')) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  (QUOTE' : PA_context ps ⊢ program_at (quoted_formula_program n env (Exs_frm x p) PR) ins c')
  (PROVE : PA_context ps ⊢ closed_proof_exists ax PR_ax c)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax c'.
Proof.
  eapply PA_quoted_formula_case with (n := n) (env := env) (PR := PR) (p := Neg_frm (Neg_frm p)) (ins := ins); [exact LEN | ]. intros c''.
  eapply PA_quoted_not_All_intro with (ins := ins) (PR := PR) (c := c''); [exact LEN | eapply proves_insert_hyp | | ].
  - eapply proves_insert. exact QUOTE'.
  - eapply PA_quoted_propositional_apply with (pf := proof_dni p) (ins := ins) (PR := PR) (c := c); [reflexivity | exact LEN | | eapply proves_insert_hyp | ].
    + eapply proves_insert. exact QUOTE.
    + eapply proves_insert. exact PROVE.
Qed.

End QUOTED_QUANTIFIERS.

(** ** Quotation transfer *)

Section QUOTATION_TRANSFER.

#[local] Opaque program_at.

Lemma PA_program_shift (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (t : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_shift n f PR))) (t :: ins) out.
Proof.
  unfold isPR_shift. rewrite isPR_program_compose. simpl fromPrimRec.
  eapply PA_program_compose_intro with (mids := ins); [ | exact LEN | | exact PROVE].
  - simpl. now rewrite LEN.
  - eapply PA_programs_tail. exact LEN.
Qed.

Lemma PA_program_const_transfer (ps : list (frm L_arith)) (n : nat) (n' : nat) (k : nat) (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LEN' : length ins' = n')
  (CODE : PA_context ps ⊢ program_at (const_program n k) ins c)
  : PA_context ps ⊢ program_at (const_program n' k) ins' c.
Proof.
  eapply program_at_output with (out := numeral k); [exact LEN' | | ].
  - eapply proves_symmetry. eapply PA_program_const_result; [exact LEN | exact CODE].
  - eapply PA_program_const_value. exact LEN'.
Qed.

(** Transfer the actual factory graphs while keeping their computed outputs.
    The variable programs may have different input arities. *)
Section TERM_TRANSFER.

Context (n : nat) (n' : nat) (r : Vector.t nat n -> subst L_arith) (r' : Vector.t nat n' -> subst L_arith).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))).
Context (PR' : forall x : ivar, isPR n' (fun xs : Vector.t nat n' => code_trm (r' xs x))).
Context (ins : list (trm L_arith)) (ins' : list (trm L_arith)).
Context (LEN : length ins = n) (LEN' : length ins' = n').
Context (ps0 : list (frm L_arith)).
Context (TRANSFER : forall ps : list (frm L_arith), E.isSubsetOf (PA_context ps0) (PA_context ps) -> forall x : ivar, forall c : trm L_arith, PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins' c).

Fixpoint PA_code_subst_trm_transfer_in (t : trm L_arith) (ps : list (frm L_arith)) (c : trm L_arith) (EXTENDS : E.isSubsetOf (PA_context ps0) (PA_context ps)) (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n r t PR))) ins c) {struct t}
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n' r' t PR'))) ins' c
with PA_code_subst_trms_transfer_in (m : nat) (ts : trms L_arith m) (ps : list (frm L_arith)) (c : trm L_arith) (EXTENDS : E.isSubsetOf (PA_context ps0) (PA_context ps)) (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trms n r m ts PR))) ins c) {struct ts}
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trms n' r' m ts PR'))) ins' c.
Proof.
  - destruct t as [x | f ts | k]; cbn [isPR_code_subst_trm] in CODE |- *.
    + eapply TRANSFER with (x := x); [exact EXTENDS | exact CODE].
    + eapply PA_program_compose_const_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS' c' VALUE NODE.
      eapply PA_program_compose2 with (t := numeral (fun_tag f)) (t' := c'); [exact LEN' | | | exact NODE].
      * eapply PA_program_const_value. exact LEN'.
      * eapply PA_code_subst_trms_transfer_in; [ | exact VALUE]. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
    + eapply PA_program_const_transfer with (k := node 1 []); [exact LEN | exact LEN' | exact CODE].
  - destruct ts as [ | m t ts]; cbn [isPR_code_subst_trms] in CODE |- *.
    + eapply PA_program_const_transfer with (k := 0); [exact LEN | exact LEN' | exact CODE].
    + eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS' c' c'' VALUE VALUE' NODE.
      eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c') (t' := c''); [exact LEN' | | | exact NODE].
      * eapply PA_code_subst_trm_transfer_in; [ | exact VALUE]. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
      * eapply PA_code_subst_trms_transfer_in; [ | exact VALUE']. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
Qed.

End TERM_TRANSFER.

Lemma PA_code_subst_frm_transfer_in (n : nat) (n' : nat) (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (p : frm L_arith) (r : Vector.t nat n -> subst L_arith) (r' : Vector.t nat n' -> subst L_arith) (s : subst L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n' (fun xs : Vector.t nat n' => code_trm (r' xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r xs x) = last_ivar_trm (s x)) (SAME' : forall xs : Vector.t nat n', forall x : ivar, last_ivar_trm (r' xs x) = last_ivar_trm (s x)) (ps0 : list (frm L_arith)) (ps : list (frm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LEN' : length ins' = n')
  (EXTENDS : E.isSubsetOf (PA_context ps0) (PA_context ps))
  (TRANSFER : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps0) (PA_context ps') -> forall x : ivar, forall c' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins' c')
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n r s p PR SAME))) ins c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n' r' s p PR' SAME'))) ins' c.
Proof.
  revert r r' s PR PR' SAME SAME' ps c EXTENDS TRANSFER CODE.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros r r' s PR PR' SAME SAME' ps c EXTENDS TRANSFER CODE; cbn [isPR_code_subst_frm] in CODE |- *.
  - eapply PA_program_compose_const_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS' c' VALUE NODE.
    eapply PA_program_compose2 with (t := numeral 5) (t' := c'); [exact LEN' | | | exact NODE].
    + eapply PA_program_const_value. exact LEN'.
    + eapply PA_code_subst_trms_transfer_in; [exact LEN | exact LEN' | exact TRANSFER | | exact VALUE]. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
  - eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS' c' c'' VALUE VALUE' NODE.
    eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := c') (t' := c''); [exact LEN' | | | exact NODE].
    + eapply PA_code_subst_trm_transfer_in; [exact LEN | exact LEN' | exact TRANSFER | | exact VALUE]. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
    + eapply PA_code_subst_trm_transfer_in; [exact LEN | exact LEN' | exact TRANSFER | | exact VALUE']. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
  - eapply PA_program_compose1_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS' c' VALUE NODE.
    eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := c'); [exact LEN' | | exact NODE]. eapply IH; [ | exact TRANSFER | exact VALUE]. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
  - eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS' c' c'' VALUE VALUE' NODE.
    eapply PA_program_compose2 with (PR_f := isPR2_node2 8) (t := c') (t' := c''); [exact LEN' | | | exact NODE].
    + eapply IH; [ | exact TRANSFER | exact VALUE]. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
    + eapply IH'; [ | exact TRANSFER | exact VALUE']. intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
  - rewrite isPR_program_ext in CODE |- *.
    eapply PA_program_compose_const_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS' c' VALUE NODE.
    eapply PA_program_compose2 with (PR_f := isPR2_node2 9) (t := numeral (chi_frm s (All_frm x p))) (t' := c'); [exact LEN' | | | exact NODE].
    + eapply PA_program_const_value. exact LEN'.
    + eapply IH; [ | | exact VALUE].
      * intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
      * intros ps'' EXTENDS'' x' c'' VALUE'.
        unfold isPR_bound_subst in VALUE' |- *. destruct (Nat.eq_dec x' x) as [EQ | NE].
        { subst x'. cbn [eq_rec_r eq_rec eq_rect eq_sym] in VALUE' |- *. rewrite isPR_program_ext in VALUE' |- *.
          eapply PA_program_const_transfer with (k := code_trm (Var_trm (chi_frm s (All_frm x p)))); [exact LEN | exact LEN' | exact VALUE'].
        }
        { rewrite isPR_program_ext in VALUE' |- *. eapply TRANSFER; [exact EXTENDS'' | exact VALUE']. }
Qed.

Lemma PA_code_subst_frm_transfer (n : nat) (n' : nat) (ins : list (trm L_arith)) (ins' : list (trm L_arith)) (p : frm L_arith) (r : Vector.t nat n -> subst L_arith) (r' : Vector.t nat n' -> subst L_arith) (s : subst L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n' (fun xs : Vector.t nat n' => code_trm (r' xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r xs x) = last_ivar_trm (s x)) (SAME' : forall xs : Vector.t nat n', forall x : ivar, last_ivar_trm (r' xs x) = last_ivar_trm (s x)) (ps : list (frm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LEN' : length ins' = n')
  (TRANSFER : forall ps' : list (frm L_arith), forall x : ivar, forall c' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c' -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR' x))) ins' c')
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n r s p PR SAME))) ins c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n' r' s p PR' SAME'))) ins' c.
Proof.
  eapply PA_code_subst_frm_transfer_in with (ps0 := ps); [exact LEN | exact LEN' | | | exact CODE].
  - intros q IN. exact IN.
  - intros ps' EXTENDS x c' VALUE. eapply TRANSFER. exact VALUE.
Qed.

Lemma PA_quoted_formula_shift (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (ins : list (trm L_arith)) (t : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (QUOTE : PA_context ps ⊢ program_at (quoted_formula_program n env p PR) ins c)
  : PA_context ps ⊢ program_at (quoted_formula_program (S n) (fun xs : Vector.t nat (S n) => env (V.tail xs)) p (fun x : ivar => isPR_shift n (fun xs : Vector.t nat n => env xs x) (PR x))) (t :: ins) c.
Proof.
  unfold quoted_formula_program in QUOTE |- *.
  eapply PA_code_subst_frm_transfer with (CODE := QUOTE); [exact LEN | | ].
  - simpl. now rewrite LEN.
  - intros ps' x c' VALUE. unfold isPR_code_numeral in VALUE |- *. rewrite isPR_program_ext in VALUE |- *.
    eapply PA_program_compose1_case with (PROVE := VALUE); [exact LEN | ]. intros ps'' EXTENDS c'' VALUE' NODE.
    eapply PA_program_compose1 with (t := c''); [ | | exact NODE].
    + simpl. now rewrite LEN.
    + eapply PA_program_shift with (PR := PR x); [exact LEN | exact VALUE'].
Qed.

End QUOTATION_TRANSFER.

(** ** Quotation renaming *)

Section TERM_RENAMING.

Context (n : nat) (rho : ivar -> ivar) (r : Vector.t nat n -> subst L_arith).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))).

Fixpoint isPR_code_subst_trm_rename_program (t : trm L_arith) {struct t}
  : isPR_program (isPR_code_subst_trm n r (subst_trm (fun x : ivar => Var_trm (rho x)) t) PR) = isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) t (fun x : ivar => PR (rho x)))
with isPR_code_subst_trms_rename_program (m : nat) (ts : trms L_arith m) {struct ts}
  : isPR_program (isPR_code_subst_trms n r m (subst_trms (fun x : ivar => Var_trm (rho x)) ts) PR) = isPR_program (isPR_code_subst_trms n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) m ts (fun x : ivar => PR (rho x))).
Proof.
  - destruct t as [x | f ts | c]; cbn [subst_trm isPR_code_subst_trm]; [reflexivity | | reflexivity].
    pose proof (isPR_code_subst_trms_rename_program _ ts) as EQ.
    clear isPR_code_subst_trm_rename_program isPR_code_subst_trms_rename_program.
    destruct (isPR_code_subst_trms n r _ (subst_trms (fun x : ivar => Var_trm (rho x)) ts) PR) as [q SPEC], (isPR_code_subst_trms n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) _ ts (fun x : ivar => PR (rho x))) as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_const n (fun_tag f)). reflexivity.
  - destruct ts as [ | m t ts]; cbn [subst_trms isPR_code_subst_trms]; [reflexivity | ].
    pose proof (isPR_code_subst_trm_rename_program t) as EQ.
    pose proof (isPR_code_subst_trms_rename_program m ts) as EQ'.
    clear isPR_code_subst_trm_rename_program isPR_code_subst_trms_rename_program.
    destruct (isPR_code_subst_trm n r (subst_trm (fun x : ivar => Var_trm (rho x)) t) PR) as [q SPEC], (isPR_code_subst_trm n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) t (fun x : ivar => PR (rho x))) as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_code_subst_trms n r m (subst_trms (fun x : ivar => Var_trm (rho x)) ts) PR) as [q' SPEC''], (isPR_code_subst_trms n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) m ts (fun x : ivar => PR (rho x))) as [q'' SPEC''']. simpl in EQ'. subst q''. reflexivity.
Qed.

End TERM_RENAMING.

Lemma subst_frm_bound_rename (rho : ivar -> ivar) (x : ivar) (x' : ivar) (p : frm L_arith)
  : subst_frm (cons_subst x (Var_trm x') (fun z : ivar => Var_trm (rho z))) p = subst_frm (fun z : ivar => Var_trm (upd_env (STRUCTURE := N_structure) x x' rho z)) p.
Proof.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE.
  destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. rewrite cons_subst_same, upd_env_same. reflexivity.
  - rewrite cons_subst_other, upd_env_other by exact NE. reflexivity.
Qed.

Lemma rename_chi_fresh (rho : ivar -> ivar) (p : frm L_arith) (x : ivar)
  (FREE : is_free_in_frm x p = true)
  : rho x <> chi_frm (fun z : ivar => Var_trm (rho z)) p.
Proof.
  intros EQ. assert (FRESH : is_free_in_trm (chi_frm (fun z : ivar => Var_trm (rho z)) p) (@Var_trm L_arith (rho x)) = false).
  { eapply chi_frm_not_free with (s := fun z : ivar => Var_trm (rho z)) (x := x). exact FREE. }
  rewrite EQ, is_free_in_trm_unfold, Nat.eqb_refl in FRESH. discriminate FRESH.
Qed.

(** A variable renaming preserves the factory constructors. Under a binder,
    freshness makes the two bound-variable updates agree on the body. *)
Lemma isPR_code_subst_frm_rename_program (n : nat) (rho : ivar -> ivar) (p : frm L_arith) (r : Vector.t nat n -> subst L_arith) (s : subst L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x)))
  (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (r xs x) = last_ivar_trm (s x))
  : isPR_program (isPR_code_subst_frm n r s (subst_frm (fun x : ivar => Var_trm (rho x)) p) PR SAME) = isPR_program (isPR_code_subst_frm n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) (fun x : ivar => s (rho x)) p (fun x : ivar => PR (rho x)) (fun xs : Vector.t nat n => fun x : ivar => SAME xs (rho x))).
Proof.
  revert rho r s PR SAME. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros rho r s PR SAME.
  - cbn [subst_frm isPR_code_subst_frm]. pose proof (isPR_code_subst_trms_rename_program n rho r PR _ ts) as EQ.
    destruct (isPR_code_subst_trms n r _ (subst_trms (fun x : ivar => Var_trm (rho x)) ts) PR) as [q SPEC], (isPR_code_subst_trms n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) _ ts (fun x : ivar => PR (rho x))) as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_const n 5), isPR2_lcode_cons. reflexivity.
  - cbn [subst_frm isPR_code_subst_frm]. pose proof (isPR_code_subst_trm_rename_program n rho r PR t) as EQ. pose proof (isPR_code_subst_trm_rename_program n rho r PR t') as EQ'.
    destruct (isPR_code_subst_trm n r (subst_trm (fun x : ivar => Var_trm (rho x)) t) PR) as [q SPEC], (isPR_code_subst_trm n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) t (fun x : ivar => PR (rho x))) as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_code_subst_trm n r (subst_trm (fun x : ivar => Var_trm (rho x)) t') PR) as [q' SPEC''], (isPR_code_subst_trm n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) t' (fun x : ivar => PR (rho x))) as [q'' SPEC''']. simpl in EQ'. subst q''.
    destruct (isPR2_node2 6). reflexivity.
  - cbn [subst_frm isPR_code_subst_frm]. pose proof (IH rho r s PR SAME) as EQ.
    destruct (isPR_code_subst_frm n r s (subst_frm (fun x : ivar => Var_trm (rho x)) p) PR SAME) as [q SPEC], (isPR_code_subst_frm n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) (fun x : ivar => s (rho x)) p (fun x : ivar => PR (rho x)) (fun xs : Vector.t nat n => fun x : ivar => SAME xs (rho x))) as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR1_node1 7). reflexivity.
  - cbn [subst_frm isPR_code_subst_frm]. pose proof (IH rho r s PR SAME) as EQ. pose proof (IH' rho r s PR SAME) as EQ'.
    destruct (isPR_code_subst_frm n r s (subst_frm (fun x : ivar => Var_trm (rho x)) p) PR SAME) as [q SPEC], (isPR_code_subst_frm n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) (fun x : ivar => s (rho x)) p (fun x : ivar => PR (rho x)) (fun xs : Vector.t nat n => fun x : ivar => SAME xs (rho x))) as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_code_subst_frm n r s (subst_frm (fun x : ivar => Var_trm (rho x)) p') PR SAME) as [q' SPEC''], (isPR_code_subst_frm n (fun xs : Vector.t nat n => fun x : ivar => r xs (rho x)) (fun x : ivar => s (rho x)) p' (fun x : ivar => PR (rho x)) (fun xs : Vector.t nat n => fun x : ivar => SAME xs (rho x))) as [q'' SPEC''']. simpl in EQ'. subst q''.
    destruct (isPR2_node2 8). reflexivity.
  - set (x' := chi_frm (fun z : ivar => Var_trm (rho z)) (All_frm x p)).
    set (x'' := chi_frm (fun z : ivar => s (rho z)) (All_frm x p)).
    assert (CHI : chi_frm s (subst_frm (fun z : ivar => Var_trm (rho z)) (All_frm x p)) = x'').
    { rewrite <- chi_frm_compose_all. reflexivity. }
    cbn [subst_frm] in CHI. fold x' in CHI.
    cbn [subst_frm isPR_code_subst_frm]. repeat rewrite isPR_program_ext. fold x' x''. rewrite CHI.
    rewrite subst_frm_bound_rename.
    set (rho' := upd_env (STRUCTURE := N_structure) x x' rho).
    set (r' := fun xs : Vector.t nat n => cons_subst x' (Var_trm x'') (r xs)).
    set (s' := cons_subst x' (Var_trm x'') s).
    set (PR' := isPR_bound_subst n r x' x'' PR).
    set (SAME' := bound_subst_last_same n r s x' x'' SAME).
    assert (EQ : isPR_program (isPR_code_subst_frm n r' s' (subst_frm (fun z : ivar => Var_trm (rho' z)) p) PR' SAME') = isPR_program (isPR_code_subst_frm n (fun xs : Vector.t nat n => cons_subst x (Var_trm x'') (fun z : ivar => r xs (rho z))) (cons_subst x (Var_trm x'') (fun z : ivar => s (rho z))) p (isPR_bound_subst n (fun xs : Vector.t nat n => fun z : ivar => r xs (rho z)) x x'' (fun z : ivar => PR (rho z))) (bound_subst_last_same n (fun xs : Vector.t nat n => fun z : ivar => r xs (rho z)) (fun z : ivar => s (rho z)) x x'' (fun xs : Vector.t nat n => fun z : ivar => SAME xs (rho z))))).
    { rewrite IH. eapply isPR_code_subst_frm_program_ext.
      - intros z FREE. unfold rho'. destruct (Nat.eq_dec z x) as [EQ | NE].
        + subst z. rewrite upd_env_same. unfold PR', isPR_bound_subst. destruct (Nat.eq_dec x' x') as [EQ | NE]; [ | contradiction].
          destruct (Nat.eq_dec x x) as [EQ' | NE']; [ | contradiction].
          replace EQ with (eq_refl x') by eapply eq_pirrel_fromEqDec. replace EQ' with (eq_refl x) by eapply eq_pirrel_fromEqDec.
          cbn [eq_rec_r eq_rec eq_rect eq_sym]. repeat rewrite isPR_program_ext. reflexivity.
        + rewrite upd_env_other by exact NE. assert (NE' : rho z <> x').
          { unfold x'. eapply rename_chi_fresh. rewrite is_free_in_frm_unfold, andb_true_iff, negb_true_iff, Nat.eqb_neq. now split. }
          unfold PR', isPR_bound_subst. destruct (Nat.eq_dec (rho z) x') as [EQ | NE'']; [contradiction | ].
          destruct (Nat.eq_dec z x) as [EQ | NE''']; [contradiction | ]. repeat rewrite isPR_program_ext. reflexivity.
      - intros z FREE. unfold rho', s'. destruct (Nat.eq_dec z x) as [EQ | NE].
        + subst z. rewrite upd_env_same. repeat rewrite cons_subst_same. reflexivity.
        + rewrite upd_env_other by exact NE. assert (NE' : rho z <> x').
          { unfold x'. eapply rename_chi_fresh. rewrite is_free_in_frm_unfold, andb_true_iff, negb_true_iff, Nat.eqb_neq. now split. }
          repeat rewrite cons_subst_other by assumption. reflexivity.
    }
    fold rho' r' s' PR' SAME'.
    destruct (isPR_code_subst_frm n r' s' (subst_frm (fun z : ivar => Var_trm (rho' z)) p) PR' SAME') as [q SPEC], (isPR_code_subst_frm n (fun xs : Vector.t nat n => cons_subst x (Var_trm x'') (fun z : ivar => r xs (rho z))) (cons_subst x (Var_trm x'') (fun z : ivar => s (rho z))) p (isPR_bound_subst n (fun xs : Vector.t nat n => fun z : ivar => r xs (rho z)) x x'' (fun z : ivar => PR (rho z))) (bound_subst_last_same n (fun xs : Vector.t nat n => fun z : ivar => r xs (rho z)) (fun z : ivar => s (rho z)) x x'' (fun xs : Vector.t nat n => fun z : ivar => SAME xs (rho z)))) as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_const n x''), (isPR2_node2 9). reflexivity.
Qed.

Corollary quoted_formula_rename_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (rho : ivar -> ivar) (p : frm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  : quoted_formula_program n env (subst_frm (fun x : ivar => Var_trm (rho x)) p) PR = quoted_formula_program n (fun xs : Vector.t nat n => fun x : ivar => env xs (rho x)) p (fun x : ivar => PR (rho x)).
Proof.
  unfold quoted_formula_program. f_equal. eapply isPR_code_subst_frm_rename_program.
Qed.

Lemma isPR_rename_env (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (x' : ivar)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  : forall z : ivar, isPR n (fun xs : Vector.t nat n => upd_env (STRUCTURE := N_structure) x (env xs x') (env xs) z).
Proof.
  intros z. destruct (Nat.eq_dec z x) as [EQ | NE].
  - subst z. eapply isPR_ext; [exact (PR x') | ]. intros xs. rewrite upd_env_same. reflexivity.
  - eapply isPR_ext; [exact (PR z) | ]. intros xs. rewrite upd_env_other by exact NE. reflexivity.
Defined.

Lemma quoted_formula_one_rename_program (n : nat) (env : Vector.t nat n -> ivar -> nat) (x : ivar) (x' : ivar) (p : frm L_arith) (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  : quoted_formula_program n env (subst_frm (one_subst x (Var_trm x')) p) PR = quoted_formula_program n (fun xs : Vector.t nat n => upd_env (STRUCTURE := N_structure) x (env xs x') (env xs)) p (isPR_rename_env n env x x' PR).
Proof.
  unfold one_subst, nil_subst. rewrite subst_frm_bound_rename, quoted_formula_rename_program.
  unfold quoted_formula_program. f_equal. eapply isPR_code_subst_frm_program_ext.
  - intros z FREE. unfold numeral_subst. destruct (Nat.eq_dec z x) as [EQ | NE].
    + subst z.
      rewrite upd_env_same with (y := x) (v := x') (env := fun z : ivar => z).
      unfold isPR_rename_env. destruct (Nat.eq_dec x x) as [EQ' | NE']; [ | contradiction].
      replace EQ' with (eq_refl x) by eapply eq_pirrel_fromEqDec.
      cbn [eq_rec_r eq_rec eq_rect eq_sym].
      unfold isPR_code_numeral. destruct (PR x'), isPR1_numeral_code. reflexivity.
    + rewrite upd_env_other with (y := x) (v := x') (env := fun z : ivar => z) by exact NE.
      unfold isPR_rename_env. destruct (Nat.eq_dec z x) as [EQ' | NE']; [contradiction | ].
      unfold isPR_code_numeral. destruct (PR z), isPR1_numeral_code. reflexivity.
  - intros z FREE. reflexivity.
Qed.
