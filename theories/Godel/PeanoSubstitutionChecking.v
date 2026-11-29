Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoSyntaxChecking.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

(** ** List predicates *)

#[local] Opaque program_at.

(** These programs are the subprograms of isPR_lcode_existsb. The routing
    skips the tail and accumulator slots before evaluating its predicate. *)
Definition list_predicate_program (n : nat) : PrimRec (S n) -> PrimRec (S (S (S n))) :=
  PR_compose (S (S (S n))) (S n) (PRs_cons (S (S (S n))) n (PR_proj (S (S (S n))) FZ) (isPRs_program (isPRs_tail3 n))).

Definition list_exists_step_program (n : nat) (p : PrimRec (S n)) : PrimRec (S (S (S n))) :=
  PR_compose (S (S (S n))) 3 (PRs_cons (S (S (S n))) 2 (list_predicate_program n p) (PRs_cons (S (S (S n))) 1 (PR_proj (S (S (S n))) (FS (FS FZ))) (PRs_cons (S (S (S n))) 0 (isPR_program (isPR_const (S (S (S n))) 1)) (PRs_nil (S (S (S n))))))) (isPR_program isPR3_if0).

Definition list_exists_loop_program (n : nat) (p : PrimRec (S n)) : MuRec (S n) :=
  lrec_program n (isPR_program (isPR_const n 0)) (list_exists_step_program n p).

Definition list_exists_program (n : nat) (p : PrimRec (S n)) : MuRec (S n) :=
  MR_compose (MRs_cons (const_program (S n) 0) (MRs_cons (list_exists_loop_program n p) MRs_nil)) ltb_program.

(** The totality of the existing course-of-values wrapper follows by
    evaluating its history and its final primitive-recursive body. *)
Lemma PA_cov_total_case (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S (S n))) (ins : list (trm L_arith)) (k : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (CASE : forall out : trm L_arith, PA_context (program_at (cov_program n p) (k :: ins) out :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := cov_history_program n p) (ins := k :: ins); [now rewrite length_cons, LEN | ]. intros h.
  eapply PA_program_total_case with (p := p) (ins := k :: h :: ins); [now rewrite !length_cons, LEN | ]. intros out.
  eapply ImplicationE with (A := program_at (cov_program n p) (k :: ins) out).
  - do 2 eapply proves_insert. eapply ImplicationI. exact (CASE out).
  - eapply PA_cov_intro with (h := h); [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Corollary PA_lrec_total_case (ps : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec (S (S (S n)))) (ins : list (trm L_arith)) (c : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (CASE : forall out : trm L_arith, PA_context (program_at (lrec_program n p p') (c :: ins) out :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_cov_total_case; [exact LEN | exact CASE].
Qed.

Lemma PA_list_predicate (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) out)
  : PA_context ps ⊢ program_at (fromPrimRec (list_predicate_program n p)) (x :: c :: v :: ins) out.
Proof.
  unfold list_predicate_program. eapply PA_program_compose_intro with (mids := x :: ins); [now rewrite !length_cons, LEN | now rewrite length_cons, LEN | | exact PROVE].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := FZ). simpl. lia.
  - eapply PA_programs_tail3. exact LEN.
Qed.

Lemma PA_list_exists_step (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (v : trm L_arith) (b : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) b)
  (BRANCH : PA_context ps ⊢ program_at if0_program [b; v; Succ Zero] out)
  : PA_context ps ⊢ program_at (fromPrimRec (list_exists_step_program n p)) (x :: c :: v :: ins) out.
Proof.
  unfold list_exists_step_program. eapply PA_program_compose_intro with (mids := [b; v; Succ Zero]); [now rewrite !length_cons, LEN | reflexivity | | exact BRANCH].
  eapply ConjunctionI.
  - eapply PA_list_predicate; [exact LEN | exact PROVE].
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FS (FS FZ)). simpl. lia.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_const_value with (c := 1). simpl. lia.
Qed.

Lemma PA_list_exists_loop_nil (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ program_at (list_exists_loop_program n p) (Zero :: ins) Zero.
Proof.
  unfold list_exists_loop_program. eapply PA_lrec_nil; [exact LEN | ]. eapply PA_program_const_value. exact LEN.
Qed.

Lemma PA_list_exists_loop_cons_false (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) Zero)
  (TAIL : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) out)
  : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c' :: ins) out.
Proof.
  unfold list_exists_loop_program in TAIL |- *. eapply PA_lrec_cons with (x := x) (c := c) (v := out); [exact LEN | exact CONS | exact TAIL | ].
  eapply PA_list_exists_step with (b := Zero); [exact LEN | exact PROVE | eapply PA_program_if0_zero].
Qed.

Lemma PA_list_exists_loop_cons_true (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (v : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) (Succ Zero))
  (TAIL : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) v)
  : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c' :: ins) (Succ Zero).
Proof.
  unfold list_exists_loop_program in TAIL |- *.
  eapply PA_lrec_cons with (x := x) (c := c) (v := v); [exact LEN | exact CONS | exact TAIL | ].
  eapply PA_list_exists_step with (b := Succ Zero); [exact LEN | exact PROVE | eapply PA_program_if0_succ].
Qed.

Lemma PA_list_exists_intro (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (LOOP : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) v)
  (TEST : PA_context ps ⊢ program_at ltb_program [Zero; v] out)
  : PA_context ps ⊢ program_at (list_exists_program n p) (c :: ins) out.
Proof.
  unfold list_exists_program. eapply PA_program_compose_intro with (mids := [Zero; v]); [now rewrite length_cons, LEN | reflexivity | | exact TEST].
  eapply ConjunctionI.
  - eapply PA_program_const_value. simpl. lia.
  - eapply ConjunctionI; [exact LOOP | eapply EquationI].
Qed.

Lemma PA_list_exists_loop_head (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) (Succ Zero))
  : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c' :: ins) (Succ Zero).
Proof.
  eapply PA_lrec_total_case with (p := isPR_program (isPR_const n 0)) (p' := list_exists_step_program n p) (ins := ins) (c := c); [exact LEN | ]. intros v.
  eapply PA_list_exists_loop_cons_true with (v := v); [exact LEN | | | eapply proves_insert_hyp].
  - eapply proves_insert. exact CONS.
  - eapply proves_insert. exact PROVE.
Qed.

Lemma PA_program_if0_same (ps : list (frm L_arith)) (b : trm L_arith) (t : trm L_arith)
  : PA_context ps ⊢ program_at if0_program [b; t; t] t.
Proof.
  eapply PA_zero_succ_case with (t := b).
  - eapply ImplicationE with (A := program_at if0_program [Zero; t; t] t).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | [ | [ | z]]] LT; try lia.
      * eapply proves_symmetry. eapply proves_insert_hyp.
      * eapply EquationI.
      * eapply EquationI.
    + eapply PA_program_if0_zero.
  - intros b'. eapply ImplicationE with (A := program_at if0_program [Succ b'; t; t] t).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | [ | [ | z]]] LT; try lia.
      * eapply proves_symmetry. eapply proves_insert_hyp.
      * eapply EquationI.
      * eapply EquationI.
    + eapply PA_program_if0_succ.
Qed.

Lemma PA_list_exists_loop_tail (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (TAIL : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) (Succ Zero))
  : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c' :: ins) (Succ Zero).
Proof.
  eapply PA_program_total_case with (p := p) (ins := x :: ins); [now rewrite length_cons, LEN | ]. intros b.
  unfold list_exists_loop_program. eapply PA_lrec_cons with (x := x) (c := c) (v := Succ Zero); [exact LEN | | | ].
  - eapply proves_insert. exact CONS.
  - eapply proves_insert. exact TAIL.
  - eapply PA_list_exists_step with (b := b); [exact LEN | eapply proves_insert_hyp | eapply PA_program_if0_same].
Qed.

Lemma PA_list_exists_zero (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LOOP : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) Zero)
  : PA_context ps ⊢ program_at (list_exists_program n p) (c :: ins) Zero.
Proof.
  eapply PA_list_exists_intro with (v := Zero); [exact LEN | exact LOOP | ].
  eapply PA_program_ltb_le. eapply extend_proves; [eapply PA_context_extends | eapply PA_le_refl].
Qed.

Lemma PA_list_exists_one (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LOOP : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) (Succ Zero))
  : PA_context ps ⊢ program_at (list_exists_program n p) (c :: ins) (Succ Zero).
Proof.
  eapply PA_list_exists_intro with (v := Succ Zero); [exact LEN | exact LOOP | ].
  eapply PA_program_ltb_true. eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_le].
Qed.

Definition negb_program (n : nat) (p : PrimRec n) : PrimRec n :=
  PR_compose n 2 (PRs_cons n 1 (isPR_program (isPR_const n 1)) (PRs_cons n 0 p (PRs_nil n))) (isPR_program isPR2_sub).

Lemma PA_negb_one (ps : list (frm L_arith)) (n : nat) (p : PrimRec n) (ins : list (trm L_arith))
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec p) ins (Succ Zero))
  : PA_context ps ⊢ program_at (fromPrimRec (negb_program n p)) ins Zero.
Proof.
  unfold negb_program. eapply PA_program_compose_intro with (mids := [Succ Zero; Succ Zero]); [exact LEN | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_const_value with (c := 1). exact LEN.
    + eapply ConjunctionI; [exact PROVE | eapply EquationI].
  - eapply PA_program_numeral with (p := fromPrimRec (isPR_program isPR2_sub)) (xs := VCons 1 1 (VCons 0 1 VNil)) (m := 0). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Definition list_forall_program (n : nat) (p : PrimRec (S n)) : MuRec (S n) :=
  MR_compose (MRs_cons (const_program (S n) 1) (MRs_cons (list_exists_program n (negb_program (S n) p)) MRs_nil)) sub_program.

Lemma PA_list_forall_intro (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (LOOP : PA_context ps ⊢ program_at (list_exists_loop_program n (negb_program (S n) p)) (c :: ins) Zero)
  : PA_context ps ⊢ program_at (list_forall_program n p) (c :: ins) (Succ Zero).
Proof.
  unfold list_forall_program. eapply PA_program_compose_intro with (mids := [Succ Zero; Zero]); [now rewrite length_cons, LEN | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_const_value with (c := 1). simpl. lia.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_list_exists_zero; [exact LEN | exact LOOP].
  - eapply PA_program_numeral with (p := fromPrimRec (isPR_program isPR2_sub)) (xs := VCons 1 1 (VCons 0 0 VNil)) (m := 1). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Lemma PA_list_forall_loop_cons (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) (Succ Zero))
  (TAIL : PA_context ps ⊢ program_at (list_exists_loop_program n (negb_program (S n) p)) (c :: ins) Zero)
  : PA_context ps ⊢ program_at (list_exists_loop_program n (negb_program (S n) p)) (c' :: ins) Zero.
Proof.
  eapply PA_list_exists_loop_cons_false with (x := x) (c := c); [exact LEN | exact CONS | | exact TAIL].
  eapply PA_negb_one; [now rewrite length_cons, LEN | exact PROVE].
Qed.

(** These aliases expose the equality test and loop of the existing
    membership checker. The loop uses [list code; searched value]. *)
Definition list_memb_predicate : PrimRec 2 :=
  PR_compose 2 2 (PRs_cons 2 1 (PR_proj 2 FZ) (PRs_cons 2 0 (PR_proj 2 (FS FZ)) (PRs_nil 2))) (isPR_program isPR2_eqb).

Definition list_memb_loop_program : MuRec 2 :=
  list_exists_loop_program 1 list_memb_predicate.

Definition list_memb_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_lcode_memb).

Lemma list_memb_program_equation
  : list_memb_program = MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj FZ) MRs_nil)) (list_exists_program 1 list_memb_predicate).
Proof.
  unfold list_memb_program, isPR2_lcode_memb. rewrite isPR_program_ext.
  unfold isPR_lcode_existsb, isPR_lrec, isPR_cov_rec, list_exists_program, list_exists_loop_program, list_exists_step_program, list_predicate_program, list_memb_predicate, lrec_program, lrec_body_program, lrec_step_program, lrec_head_program, lrec_tail_program, lrec_get_program, cov_program, cov_history_program.
  reflexivity.
Qed.

Lemma PA_list_memb_predicate (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (out : trm L_arith)
  (TEST : PA_context ps ⊢ program_at eqb_program [x; y] out)
  : PA_context ps ⊢ program_at (fromPrimRec list_memb_predicate) [x; y] out.
Proof.
  unfold list_memb_predicate. eapply PA_program_compose_intro with (mids := [x; y]); [reflexivity | reflexivity | | exact TEST].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS FZ). reflexivity.
Qed.

Lemma PA_list_memb_loop_head (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  : PA_context ps ⊢ program_at list_memb_loop_program [c'; x] (Succ Zero).
Proof.
  eapply PA_list_exists_loop_head with (ins := [x]) (x := x) (c := c); [reflexivity | exact CONS | ].
  eapply PA_list_memb_predicate. eapply PA_program_eqb_true. eapply EquationI.
Qed.

Corollary PA_list_memb_loop_tail (ps : list (frm L_arith)) (x : trm L_arith) (y : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [y; c] c')
  (TAIL : PA_context ps ⊢ program_at list_memb_loop_program [c; x] (Succ Zero))
  : PA_context ps ⊢ program_at list_memb_loop_program [c'; x] (Succ Zero).
Proof.
  eapply PA_list_exists_loop_tail with (ins := [x]) (x := y) (c := c); [reflexivity | exact CONS | exact TAIL].
Qed.

Lemma PA_list_memb_check (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (out : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at (list_exists_program 1 list_memb_predicate) [c; x] out)
  : PA_context ps ⊢ program_at list_memb_program [x; c] out.
Proof.
  rewrite list_memb_program_equation. eapply PA_program_compose_intro with (mids := [c; x]); [reflexivity | reflexivity | | exact CHECK].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Corollary PA_list_memb_intro (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith)
  (LOOP : PA_context ps ⊢ program_at list_memb_loop_program [c; x] (Succ Zero))
  : PA_context ps ⊢ program_at list_memb_program [x; c] (Succ Zero).
Proof.
  eapply PA_list_memb_check. eapply PA_list_exists_one with (ins := [x]); [reflexivity | exact LOOP].
Qed.

Corollary PA_list_memb_head (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  : PA_context ps ⊢ program_at list_memb_program [x; c'] (Succ Zero).
Proof.
  eapply PA_list_memb_intro. eapply PA_list_memb_loop_head with (c := c). exact CONS.
Qed.

Lemma PA_list_memb_loop_code (ps : list (frm L_arith)) (xs : list (trm L_arith)) (c : trm L_arith) (x : trm L_arith)
  (CODE : list_code ps xs c)
  (IN : In x xs)
  : PA_context ps ⊢ program_at list_memb_loop_program [c; x] (Succ Zero).
Proof.
  induction CODE as [c NIL | x' xs c c' CONS CODE IH]; [contradiction | ].
  destruct IN as [EQ | IN].
  - subst x'. eapply PA_list_memb_loop_head. exact CONS.
  - eapply PA_list_memb_loop_tail with (y := x') (c := c); [exact CONS | ]. eapply IH. exact IN.
Qed.

Corollary PA_list_memb_code (ps : list (frm L_arith)) (xs : list (trm L_arith)) (c : trm L_arith) (x : trm L_arith)
  (CODE : list_code ps xs c)
  (IN : In x xs)
  : PA_context ps ⊢ program_at list_memb_program [x; c] (Succ Zero).
Proof.
  eapply PA_list_memb_intro. eapply PA_list_memb_loop_code; [exact CODE | exact IN].
Qed.

Lemma PA_list_forall_loop_code (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (xs : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : list_code ps xs c)
  (VALUE : forall x : trm L_arith, In x xs -> PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) (Succ Zero))
  : PA_context ps ⊢ program_at (list_exists_loop_program n (negb_program (S n) p)) (c :: ins) Zero.
Proof.
  induction CODE as [c NIL | x xs c c' CONS CODE IH].
  - eapply ImplicationE with (A := program_at (list_exists_loop_program n (negb_program (S n) p)) (Zero :: ins) Zero).
    + eapply program_at_cong; [now rewrite length_cons, LEN | now rewrite length_cons, LEN | | eapply EquationI].
      intros [ | z] LT; [ | eapply EquationI]. eapply proves_symmetry. exact NIL.
    + eapply PA_list_exists_loop_nil. exact LEN.
  - eapply PA_list_forall_loop_cons with (x := x) (c := c); [exact LEN | exact CONS | | ].
    + eapply VALUE. now left.
    + eapply IH. intros x' IN. eapply VALUE. now right.
Qed.

Lemma PA_list_exists_loop_cons_zero (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (LOOP : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c' :: ins) Zero)
  : PA_context ps ⊢ Con_frm (program_at (fromPrimRec p) (x :: ins) Zero) (program_at (list_exists_loop_program n p) (c :: ins) Zero).
Proof.
  eapply PA_program_total_case with (p := p) (ins := x :: ins); [now rewrite length_cons, LEN | ]. intros b.
  eapply PA_lrec_total_case with (p := isPR_program (isPR_const n 0)) (p' := list_exists_step_program n p) (ins := ins) (c := c); [exact LEN | ]. intros v.
  eapply PA_zero_succ_case with (t := b).
  - assert (HEAD : PA_context (Eqn_frm b Zero :: program_at (list_exists_loop_program n p) (c :: ins) v :: program_at (fromPrimRec p) (x :: ins) b :: ps) ⊢ program_at (fromPrimRec p) (x :: ins) Zero).
    { eapply program_at_output with (out := b); [now rewrite length_cons, LEN | eapply proves_insert_hyp | ]. do 2 eapply proves_insert. eapply proves_insert_hyp. }
    eapply ConjunctionI; [exact HEAD | ].
    assert (TAIL : PA_context (Eqn_frm b Zero :: program_at (list_exists_loop_program n p) (c :: ins) v :: program_at (fromPrimRec p) (x :: ins) b :: ps) ⊢ program_at (list_exists_loop_program n p) (c :: ins) v).
    { eapply proves_insert. eapply proves_insert_hyp. }
    eapply program_at_output with (out := v); [now rewrite length_cons, LEN | | exact TAIL].
    eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (c' :: ins) Zero).
    + eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (c' :: ins) v).
      * eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. now rewrite length_cons, LEN.
      * eapply PA_list_exists_loop_cons_false with (x := x) (c := c); [exact LEN | | exact HEAD | ].
        { do 3 eapply proves_insert. exact CONS. }
        { eapply proves_insert. eapply proves_insert_hyp. }
    + do 3 eapply proves_insert. exact LOOP.
  - intros b'. eapply ContradictionE. eapply ContradictionI with (A := Eqn_frm (Succ Zero) Zero).
    + eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (c' :: ins) Zero).
      * eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (c' :: ins) (Succ Zero)).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. now rewrite length_cons, LEN. }
        unfold list_exists_loop_program. eapply PA_lrec_cons with (x := x) (c := c) (v := v); [exact LEN | | | ].
        { do 3 eapply proves_insert. exact CONS. }
        { eapply proves_insert. eapply proves_insert_hyp. }
        { eapply PA_list_exists_step with (b := Succ b'); [exact LEN | | eapply PA_program_if0_succ].
          eapply program_at_output with (out := b); [now rewrite length_cons, LEN | eapply proves_insert_hyp | ].
          do 2 eapply proves_insert. eapply proves_insert_hyp.
        }
      * do 3 eapply proves_insert. exact LOOP.
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q1_inst.
Qed.

Definition list_exists_append_matrix (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith) : frm L_arith :=
  Imp_frm (program_at (list_exists_loop_program n p) (c :: ins) Zero) (Imp_frm (program_at list_app_program [c; c'] out) (program_at (list_exists_loop_program n p) (out :: ins) Zero)).

Lemma list_exists_append_matrix_subst (n : nat) (p : PrimRec (S n)) (s : subst L_arith) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  : subst_frm s (list_exists_append_matrix n p ins c c' out) = list_exists_append_matrix n p (map (subst_trm s) ins) (subst_trm s c) (subst_trm s c') (subst_trm s out).
Proof.
  unfold list_exists_append_matrix. rewrite !subst_frm_Imp.
  rewrite !program_at_subst by now simpl; lia. reflexivity.
Qed.

Definition list_exists_append_template (n : nat) (p : PrimRec (S n)) : frm L_arith :=
  All_frm (n + 2) (list_exists_append_matrix n p (vars 2 n) (Var_trm 0) (Var_trm 1) (Var_trm (n + 2))).

Lemma list_exists_append_template_free (n : nat) (p : PrimRec (S n)) (z : ivar)
  (FREE : is_free_in_frm z (list_exists_append_template n p) = true)
  : z < n + 2.
Proof.
  destruct (lt_dec z (n + 2)) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z (list_exists_append_template n p) = false).
  { unfold list_exists_append_template. destruct (Nat.eq_dec z (n + 2)) as [EQ | NE].
    - subst z. rewrite is_free_in_frm_unfold, Nat.eqb_refl, andb_false_r. reflexivity.
    - assert (ARGS : Forall (fun t : trm L_arith => is_free_in_trm z t = false) (vars 2 n)).
      { rewrite Forall_forall. intros t IN. eapply vars_fresh with (a := 2) (k := n); [lia | exact IN]. }
      unfold list_exists_append_matrix. rewrite is_free_in_frm_unfold with (p := All_frm _ _). rewrite !is_free_in_frm_unfold with (p := Imp_frm _ _).
      assert (LOOP : forall k : nat, k = 0 \/ k = n + 2 -> is_free_in_frm z (program_at (list_exists_loop_program n p) (Var_trm k :: vars 2 n) Zero) = false).
      { intros k EQ. eapply program_at_fresh.
        - simpl. rewrite length_vars. reflexivity.
        - econs; [ | exact ARGS]. rewrite is_free_in_trm_Var, Nat.eqb_neq. destruct EQ; lia.
        - reflexivity.
      }
      rewrite LOOP by now left. rewrite LOOP by now right.
      rewrite program_at_fresh with (p := list_app_program); [reflexivity | reflexivity | | ].
      + repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
      + rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma list_exists_append_instantiate (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  : subst_frm (cons_subst (n + 2) out (list_subst (c :: c' :: ins))) (list_exists_append_matrix n p (vars 2 n) (Var_trm 0) (Var_trm 1) (Var_trm (n + 2))) = list_exists_append_matrix n p ins c c' out.
Proof.
  rewrite list_exists_append_matrix_subst by eapply length_vars.
  assert (ARGS : map (subst_trm (cons_subst (n + 2) out (list_subst (c :: c' :: ins)))) (vars 2 n) = ins).
  { eapply subst_vars_eq; [exact LEN | ]. intros z LT. rewrite cons_subst_other by lia. unfold list_subst. simpl nth. eapply nth_indep. lia. }
  rewrite ARGS. repeat rewrite subst_trm_Var. rewrite cons_subst_same. repeat rewrite cons_subst_other by lia. reflexivity.
Qed.

Lemma PA_list_exists_append_elim (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (PROP : PA_context ps ⊢ subst_frm (list_subst (c :: c' :: ins)) (list_exists_append_template n p))
  (LOOP : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) Zero)
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  : PA_context ps ⊢ program_at (list_exists_loop_program n p) (out :: ins) Zero.
Proof.
  eapply ImplicationE; [ | exact APP]. eapply ImplicationE; [ | exact LOOP].
  change (PA_context ps ⊢ list_exists_append_matrix n p ins c c' out).
  rewrite <- list_exists_append_instantiate by exact LEN.
  eapply for_All_subst_E. exact PROP.
Qed.

Theorem PA_list_exists_loop_app (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  (LOOP : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) Zero)
  (LOOP' : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c' :: ins) Zero)
  : PA_context ps ⊢ program_at (list_exists_loop_program n p) (out :: ins) Zero.
Proof.
  eapply PA_list_exists_append_elim with (c := c) (c' := c'); [exact LEN | | exact LOOP | exact APP].
  eapply PA_list_code_induction with (ins := c' :: ins).
  - intros z FREE. obtain LT with FREE by list_exists_append_template_free. simpl. lia.
  - intros ps' EXTENDS c'' ZERO. unfold list_exists_append_template. eapply PA_All_subst_intro. intros out'.
    rewrite list_exists_append_instantiate by exact LEN. unfold list_exists_append_matrix. do 2 eapply ImplicationI.
    change (PA_context (program_at list_app_program [c''; c'] out' :: program_at (list_exists_loop_program n p) (c'' :: ins) Zero :: ps') ⊢ program_at (list_exists_loop_program n p) (out' :: ins) Zero).
    eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (c' :: ins) Zero).
    + eapply program_at_cong; [now rewrite length_cons, LEN | now rewrite length_cons, LEN | | eapply EquationI].
      intros [ | z] LT; [ | eapply EquationI].
      eapply ImplicationE with (A := program_at list_app_program [Zero; c'] out').
      * eapply ImplicationE with (A := program_at list_app_program [Zero; c'] c').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity. }
        { eapply PA_list_app_nil. }
      * eapply program_binary_transport with (t := c'') (u := c'); [ | eapply EquationI | eapply proves_insert_hyp].
        do 2 eapply proves_insert. exact ZERO.
    + do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact LOOP'].
  - intros ps' EXTENDS x c'' c''' CONS PROP. unfold list_exists_append_template. eapply PA_All_subst_intro. intros out'.
    rewrite list_exists_append_instantiate by exact LEN. unfold list_exists_append_matrix. do 2 eapply ImplicationI.
    change (PA_context (program_at list_app_program [c'''; c'] out' :: program_at (list_exists_loop_program n p) (c''' :: ins) Zero :: ps') ⊢ program_at (list_exists_loop_program n p) (out' :: ins) Zero).
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_app) (ins := [c''; c']); [reflexivity | ]. intros v.
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [x; v]); [reflexivity | ]. intros out''.
    eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (out'' :: ins) Zero).
    + eapply program_at_cong; [now rewrite length_cons, LEN | now rewrite length_cons, LEN | | eapply EquationI].
      intros [ | z] LT; [ | eapply EquationI].
      eapply ImplicationE with (A := program_at list_app_program [c'''; c'] out').
      * eapply ImplicationE with (A := program_at list_app_program [c'''; c'] out'').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity. }
        eapply PA_list_app_cons with (x := x) (c := c'') (v := v); [ | | eapply proves_insert_hyp].
        { do 4 eapply proves_insert. exact CONS. }
        { eapply proves_insert. eapply proves_insert_hyp. }
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + assert (PARTS : PA_context (program_at list_cons_program [x; v] out'' :: program_at list_app_program [c''; c'] v :: program_at list_app_program [c'''; c'] out' :: program_at (list_exists_loop_program n p) (c''' :: ins) Zero :: ps') ⊢ Con_frm (program_at (fromPrimRec p) (x :: ins) Zero) (program_at (list_exists_loop_program n p) (c'' :: ins) Zero)).
      { eapply PA_list_exists_loop_cons_zero with (c' := c'''); [exact LEN | | ].
        - do 4 eapply proves_insert. exact CONS.
        - do 3 eapply proves_insert. eapply proves_insert_hyp.
      }
      eapply PA_list_exists_loop_cons_false with (x := x) (c := v); [exact LEN | eapply proves_insert_hyp | | ].
      * eapply ConjunctionE1. exact PARTS.
      * eapply PA_list_exists_append_elim with (c := c'') (c' := c'); [exact LEN | | | ].
        { do 4 eapply proves_insert. exact PROP. }
        { eapply ConjunctionE2. exact PARTS. }
        { eapply proves_insert. eapply proves_insert_hyp. }
Qed.

Lemma PA_list_forall_loop (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (list_forall_program n p) (c :: ins) (Succ Zero))
  : PA_context ps ⊢ program_at (list_exists_loop_program n (negb_program (S n) p)) (c :: ins) Zero.
Proof.
  eapply PA_lrec_total_case with (p := isPR_program (isPR_const n 0)) (p' := list_exists_step_program n (negb_program (S n) p)) (ins := ins) (c := c); [exact LEN | ]. intros v.
  eapply PA_zero_succ_case with (t := v).
  - eapply program_at_output with (out := v); [now rewrite length_cons, LEN | eapply proves_insert_hyp | ].
    eapply proves_insert. eapply proves_insert_hyp.
  - intros v'. eapply ContradictionE. eapply ContradictionI with (A := Eqn_frm (Succ Zero) Zero).
    + eapply ImplicationE with (A := program_at (list_forall_program n p) (c :: ins) Zero).
      * eapply ImplicationE with (A := program_at (list_forall_program n p) (c :: ins) (Succ Zero)).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. now rewrite length_cons, LEN. }
        { do 2 eapply proves_insert. exact PROVE. }
      * unfold list_forall_program. eapply PA_program_compose_intro with (mids := [Succ Zero; Succ Zero]); [now rewrite length_cons, LEN | reflexivity | | ].
        { eapply ConjunctionI.
          - eapply PA_program_const_value with (c := 1). now rewrite length_cons, LEN.
          - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_list_exists_intro with (v := Succ v'); [exact LEN | | ].
            + eapply program_at_output with (out := v); [now rewrite length_cons, LEN | eapply proves_insert_hyp | ].
              eapply proves_insert. eapply proves_insert_hyp.
            + eapply PA_program_ltb_true. eapply extend_proves; [eapply PA_context_extends | eapply PA_zero_le].
        }
        { eapply PA_program_numeral with (p := fromPrimRec (isPR_program isPR2_sub)) (xs := VCons 1 1 (VCons 0 1 VNil)) (m := 0).
          eapply fromPrimRec_good. eapply isPR_program_spec.
        }
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q1_inst.
Qed.

(** The actual loop is boolean even when the predicate returns arbitrary
    numbers. This induction ranges over internal list codes. *)
Theorem PA_list_exists_loop_boolean (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  : PA_context ps ⊢ Dis_frm (program_at (list_exists_loop_program n p) (c :: ins) Zero) (program_at (list_exists_loop_program n p) (c :: ins) (Succ Zero)).
Proof.
  set (phi := Dis_frm (program_at (list_exists_loop_program n p) (Var_trm 0 :: vars 1 n) Zero) (program_at (list_exists_loop_program n p) (Var_trm 0 :: vars 1 n) (Succ Zero))).
  assert (INST : forall c' : trm L_arith, subst_frm (list_subst (c' :: ins)) phi = Dis_frm (program_at (list_exists_loop_program n p) (c' :: ins) Zero) (program_at (list_exists_loop_program n p) (c' :: ins) (Succ Zero))).
  { intros c'. unfold phi, Dis_frm, Con_frm. rewrite !subst_frm_Neg, subst_frm_Imp, !subst_frm_Neg.
    rewrite !program_at_subst by now simpl; try rewrite length_vars.
    assert (ARGS : map (subst_trm (list_subst (c' :: ins))) (vars 1 n) = ins).
    { eapply subst_vars_eq; [exact LEN | ]. intros z LT. unfold list_subst. simpl nth. eapply nth_indep. lia. }
    simpl map. rewrite ARGS. reflexivity.
  }
  rewrite <- INST. eapply PA_list_code_induction with (ins := ins).
  - intros z FREE. destruct (lt_dec z (S (length ins))) as [LT | GE]; [exact LT | ].
    assert (FRESH : is_free_in_frm z phi = false).
    { unfold phi, Dis_frm, Con_frm. rewrite !is_free_in_frm_unfold with (p := Neg_frm _), is_free_in_frm_unfold with (p := Imp_frm _ _), !is_free_in_frm_unfold with (p := Neg_frm _).
      assert (ARGS : Forall (fun t : trm L_arith => is_free_in_trm z t = false) (Var_trm 0 :: vars 1 n)).
      { econs.
        - rewrite is_free_in_trm_Var, Nat.eqb_neq. lia.
        - rewrite Forall_forall. intros t IN. eapply vars_fresh with (a := 1) (k := n); [lia | exact IN].
      }
      rewrite !program_at_fresh; try reflexivity; try exact ARGS; simpl; rewrite length_vars; reflexivity.
    }
    rewrite FRESH in FREE. discriminate FREE.
  - intros ps' EXTENDS c' ZERO. rewrite INST. eapply DisjunctionI1.
    eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (Zero :: ins) Zero).
    + eapply program_at_cong; [now rewrite length_cons, LEN | now rewrite length_cons, LEN | | eapply EquationI].
      intros [ | z] LT; [ | eapply EquationI]. eapply proves_symmetry. exact ZERO.
    + eapply PA_list_exists_loop_nil. exact LEN.
  - intros ps' EXTENDS x c' c'' CONS PROP. rewrite INST in PROP |- *.
    eapply PA_program_total_case with (p := p) (ins := x :: ins); [now rewrite length_cons, LEN | ]. intros b.
    eapply PA_zero_succ_case with (t := b).
    + assert (HEAD : PA_context (Eqn_frm b Zero :: program_at (fromPrimRec p) (x :: ins) b :: ps') ⊢ program_at (fromPrimRec p) (x :: ins) Zero).
      { eapply program_at_output with (out := b); [now rewrite length_cons, LEN | eapply proves_insert_hyp | ]. eapply proves_insert. eapply proves_insert_hyp. }
      eapply DisjunctionE with (A := program_at (list_exists_loop_program n p) (c' :: ins) Zero) (B := program_at (list_exists_loop_program n p) (c' :: ins) (Succ Zero)).
      * do 2 eapply proves_insert. exact PROP.
      * change (PA_context (program_at (list_exists_loop_program n p) (c' :: ins) Zero :: Eqn_frm b Zero :: program_at (fromPrimRec p) (x :: ins) b :: ps') ⊢ Dis_frm (program_at (list_exists_loop_program n p) (c'' :: ins) Zero) (program_at (list_exists_loop_program n p) (c'' :: ins) (Succ Zero))).
        eapply DisjunctionI1. eapply PA_list_exists_loop_cons_false with (x := x) (c := c'); [exact LEN | | | eapply proves_insert_hyp].
        { do 3 eapply proves_insert. exact CONS. }
        { eapply proves_insert. exact HEAD. }
      * change (PA_context (program_at (list_exists_loop_program n p) (c' :: ins) (Succ Zero) :: Eqn_frm b Zero :: program_at (fromPrimRec p) (x :: ins) b :: ps') ⊢ Dis_frm (program_at (list_exists_loop_program n p) (c'' :: ins) Zero) (program_at (list_exists_loop_program n p) (c'' :: ins) (Succ Zero))).
        eapply DisjunctionI2. eapply PA_list_exists_loop_tail with (x := x) (c := c'); [exact LEN | | eapply proves_insert_hyp].
        do 3 eapply proves_insert. exact CONS.
    + intros b'. eapply DisjunctionI2.
      eapply PA_lrec_total_case with (p := isPR_program (isPR_const n 0)) (p' := list_exists_step_program n p) (ins := ins) (c := c'); [exact LEN | ]. intros v.
      unfold list_exists_loop_program. eapply PA_lrec_cons with (x := x) (c := c') (v := v); [exact LEN | | eapply proves_insert_hyp | ].
      * do 3 eapply proves_insert. exact CONS.
      * eapply PA_list_exists_step with (b := Succ b'); [exact LEN | | eapply PA_program_if0_succ].
        eapply program_at_output with (out := b); [now rewrite length_cons, LEN | | ].
        { eapply proves_insert. eapply proves_insert_hyp. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
Qed.

Lemma PA_list_memb_loop (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith)
  (MEMB : PA_context ps ⊢ program_at list_memb_program [x; c] (Succ Zero))
  : PA_context ps ⊢ program_at list_memb_loop_program [c; x] (Succ Zero).
Proof.
  eapply DisjunctionE with (A := program_at list_memb_loop_program [c; x] Zero) (B := program_at list_memb_loop_program [c; x] (Succ Zero)); [ | | eapply proves_insert_hyp].
  - eapply PA_list_exists_loop_boolean with (ins := [x]). reflexivity.
  - change (PA_context (program_at list_memb_loop_program [c; x] Zero :: ps) ⊢ program_at list_memb_loop_program [c; x] (Succ Zero)).
    eapply ContradictionE. eapply PA_program_boolean_contradiction with (p := list_memb_program) (ins := [x; c]); [reflexivity | | ].
    + eapply proves_insert. exact MEMB.
    + eapply PA_list_memb_check. eapply PA_list_exists_zero with (ins := [x]); [reflexivity | eapply proves_insert_hyp].
Qed.

Corollary PA_list_memb_tail (ps : list (frm L_arith)) (x : trm L_arith) (x' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x'; c] c')
  (MEMB : PA_context ps ⊢ program_at list_memb_program [x; c] (Succ Zero))
  : PA_context ps ⊢ program_at list_memb_program [x; c'] (Succ Zero).
Proof.
  eapply PA_list_memb_intro. eapply PA_list_memb_loop_tail; [exact CONS | ]. eapply PA_list_memb_loop. exact MEMB.
Qed.

Lemma PA_list_exists_loop_cons_false_elim (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (HEAD : PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) Zero)
  (LOOP : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c' :: ins) out)
  : PA_context ps ⊢ program_at (list_exists_loop_program n p) (c :: ins) out.
Proof.
  eapply PA_lrec_total_case with (p := isPR_program (isPR_const n 0)) (p' := list_exists_step_program n p) (ins := ins) (c := c); [exact LEN | ]. intros v.
  eapply program_at_output with (out := v); [now rewrite length_cons, LEN | | eapply proves_insert_hyp].
  eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (c' :: ins) out).
  - eapply ImplicationE with (A := program_at (list_exists_loop_program n p) (c' :: ins) v).
    + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. now rewrite length_cons, LEN.
    + eapply PA_list_exists_loop_cons_false with (x := x) (c := c); [exact LEN | | | eapply proves_insert_hyp].
      * eapply proves_insert. exact CONS.
      * eapply proves_insert. exact HEAD.
  - eapply proves_insert. exact LOOP.
Qed.

Lemma PA_list_memb_cons_case (ps : list (frm L_arith)) (x : trm L_arith) (x' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (C : frm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x'; c] c')
  (MEMB : PA_context ps ⊢ program_at list_memb_program [x; c'] (Succ Zero))
  (HEAD : PA_context (Eqn_frm x' x :: ps) ⊢ C)
  (TAIL : PA_context (program_at list_memb_program [x; c] (Succ Zero) :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply DisjunctionE with (A := Eqn_frm x' x) (B := Neg_frm (Eqn_frm x' x)); [ | exact HEAD | ].
  - eapply extend_proves; [ | eapply Law_of_Excluded_Middle]. intros q IN. contradiction.
  - change (PA_context (Neg_frm (Eqn_frm x' x) :: ps) ⊢ C).
    eapply ImplicationE with (A := program_at list_memb_program [x; c] (Succ Zero)).
    + eapply proves_insert. eapply ImplicationI. exact TAIL.
    + eapply PA_list_memb_intro. eapply PA_list_exists_loop_cons_false_elim with (ins := [x]) (x := x') (c' := c'); [reflexivity | | | ].
      * eapply proves_insert. exact CONS.
      * eapply PA_list_memb_predicate. eapply PA_program_eqb_false. eapply proves_insert_hyp.
      * eapply PA_list_memb_loop. eapply proves_insert. exact MEMB.
Qed.

Corollary PA_list_memb_nil (ps : list (frm L_arith)) (x : trm L_arith)
  : PA_context ps ⊢ program_at list_memb_program [x; Zero] Zero.
Proof.
  eapply PA_list_memb_check. eapply PA_list_exists_zero with (ins := [x]); [reflexivity | ]. eapply PA_list_exists_loop_nil. reflexivity.
Qed.

Definition list_memb_append_matrix (c : trm L_arith) (c' : trm L_arith) (x : trm L_arith) (out : trm L_arith) : frm L_arith :=
  Imp_frm (program_at list_app_program [c; c'] out) (Imp_frm (Dis_frm (program_at list_memb_program [x; c] (Succ Zero)) (program_at list_memb_program [x; c'] (Succ Zero))) (program_at list_memb_program [x; out] (Succ Zero))).

Lemma list_memb_append_matrix_subst (s : subst L_arith) (c : trm L_arith) (c' : trm L_arith) (x : trm L_arith) (out : trm L_arith)
  : subst_frm s (list_memb_append_matrix c c' x out) = list_memb_append_matrix (subst_trm s c) (subst_trm s c') (subst_trm s x) (subst_trm s out).
Proof.
  unfold list_memb_append_matrix, Dis_frm, Con_frm. rewrite !subst_frm_Imp, !subst_frm_Neg, subst_frm_Imp, !subst_frm_Neg.
  rewrite !program_at_subst by reflexivity. reflexivity.
Qed.

Definition list_memb_append_template : frm L_arith :=
  All_frm 3 (list_memb_append_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3)).

Lemma list_memb_append_template_free (z : ivar)
  (FREE : is_free_in_frm z list_memb_append_template = true)
  : z < 3.
Proof.
  destruct (lt_dec z 3) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z list_memb_append_template = false).
  { unfold list_memb_append_template. destruct (Nat.eq_dec z 3) as [EQ | NE].
    - subst z. rewrite is_free_in_frm_unfold, Nat.eqb_refl, andb_false_r. reflexivity.
    - unfold list_memb_append_matrix, Dis_frm, Con_frm.
      rewrite is_free_in_frm_unfold with (p := All_frm _ _).
      repeat first [rewrite is_free_in_frm_unfold with (p := Imp_frm _ _) | rewrite is_free_in_frm_unfold with (p := Neg_frm _)].
      rewrite !program_at_fresh; try reflexivity; repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary list_memb_append_instantiate (c : trm L_arith) (c' : trm L_arith) (x : trm L_arith) (out : trm L_arith)
  : subst_frm (cons_subst 3 out (list_subst [c; c'; x])) (list_memb_append_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3)) = list_memb_append_matrix c c' x out.
Proof.
  rewrite list_memb_append_matrix_subst. reflexivity.
Qed.

Lemma PA_list_memb_append_elim (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (x : trm L_arith) (out : trm L_arith)
  (PROP : PA_context ps ⊢ subst_frm (list_subst [c; c'; x]) list_memb_append_template)
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  (MEMB : PA_context ps ⊢ Dis_frm (program_at list_memb_program [x; c] (Succ Zero)) (program_at list_memb_program [x; c'] (Succ Zero)))
  : PA_context ps ⊢ program_at list_memb_program [x; out] (Succ Zero).
Proof.
  eapply ImplicationE; [ | exact MEMB]. eapply ImplicationE; [ | exact APP].
  change (PA_context ps ⊢ list_memb_append_matrix c c' x out).
  rewrite <- list_memb_append_instantiate. eapply for_All_subst_E. exact PROP.
Qed.

Theorem PA_list_memb_app (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (x : trm L_arith) (out : trm L_arith)
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  (MEMB : PA_context ps ⊢ Dis_frm (program_at list_memb_program [x; c] (Succ Zero)) (program_at list_memb_program [x; c'] (Succ Zero)))
  : PA_context ps ⊢ program_at list_memb_program [x; out] (Succ Zero).
Proof.
  eapply PA_list_memb_append_elim with (c := c) (c' := c'); [ | exact APP | exact MEMB].
  eapply PA_list_code_induction with (ins := [c'; x]); [eapply list_memb_append_template_free | | ].
  - intros ps' EXTENDS c'' ZERO. unfold list_memb_append_template. eapply PA_All_subst_intro. intros out'.
    rewrite list_memb_append_instantiate. unfold list_memb_append_matrix. do 2 eapply ImplicationI.
    change (PA_context (Dis_frm (program_at list_memb_program [x; c''] (Succ Zero)) (program_at list_memb_program [x; c'] (Succ Zero)) :: program_at list_app_program [c''; c'] out' :: ps') ⊢ program_at list_memb_program [x; out'] (Succ Zero)).
    eapply DisjunctionE; [eapply proves_insert_hyp | | ].
    + change (PA_context (program_at list_memb_program [x; c''] (Succ Zero) :: Dis_frm (program_at list_memb_program [x; c''] (Succ Zero)) (program_at list_memb_program [x; c'] (Succ Zero)) :: program_at list_app_program [c''; c'] out' :: ps') ⊢ program_at list_memb_program [x; out'] (Succ Zero)).
      eapply ContradictionE. eapply PA_program_boolean_contradiction with (p := list_memb_program) (ins := [x; c'']); [reflexivity | eapply proves_insert_hyp | ].
      eapply program_binary_transport with (t := x) (u := Zero); [eapply EquationI | | eapply PA_list_memb_nil].
      eapply proves_symmetry. do 3 eapply proves_insert. exact ZERO.
    + change (PA_context (program_at list_memb_program [x; c'] (Succ Zero) :: Dis_frm (program_at list_memb_program [x; c''] (Succ Zero)) (program_at list_memb_program [x; c'] (Succ Zero)) :: program_at list_app_program [c''; c'] out' :: ps') ⊢ program_at list_memb_program [x; out'] (Succ Zero)).
      eapply program_binary_transport with (t := x) (u := c'); [eapply EquationI | | eapply proves_insert_hyp].
      eapply ImplicationE with (A := program_at list_app_program [Zero; c'] out').
      * eapply ImplicationE with (A := program_at list_app_program [Zero; c'] c').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity. }
        { eapply PA_list_app_nil. }
      * eapply program_binary_transport with (t := c'') (u := c'); [ | eapply EquationI | ].
        { do 3 eapply proves_insert. exact ZERO. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
  - intros ps' EXTENDS x' c'' c''' CONS PROP. unfold list_memb_append_template. eapply PA_All_subst_intro. intros out'.
    rewrite list_memb_append_instantiate. unfold list_memb_append_matrix. do 2 eapply ImplicationI.
    change (PA_context (Dis_frm (program_at list_memb_program [x; c'''] (Succ Zero)) (program_at list_memb_program [x; c'] (Succ Zero)) :: program_at list_app_program [c'''; c'] out' :: ps') ⊢ program_at list_memb_program [x; out'] (Succ Zero)).
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_app) (ins := [c''; c']); [reflexivity | ]. intros v.
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [x'; v]); [reflexivity | ]. intros out''.
    set (ps'' := program_at list_cons_program [x'; v] out'' :: program_at list_app_program [c''; c'] v :: Dis_frm (program_at list_memb_program [x; c'''] (Succ Zero)) (program_at list_memb_program [x; c'] (Succ Zero)) :: program_at list_app_program [c'''; c'] out' :: ps').
    change (PA_context ps'' ⊢ program_at list_memb_program [x; out'] (Succ Zero)).
    eapply program_binary_transport with (t := x) (u := out''); [eapply EquationI | | ].
    + eapply ImplicationE with (A := program_at list_app_program [c'''; c'] out').
      * eapply ImplicationE with (A := program_at list_app_program [c'''; c'] out'').
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity. }
        eapply PA_list_app_cons with (x := x') (c := c'') (v := v); [ | | eapply proves_insert_hyp].
        { do 4 eapply proves_insert. exact CONS. }
        { eapply proves_insert. eapply proves_insert_hyp. }
      * do 3 eapply proves_insert. eapply proves_insert_hyp.
    + eapply DisjunctionE with (A := program_at list_memb_program [x; c'''] (Succ Zero)) (B := program_at list_memb_program [x; c'] (Succ Zero)).
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * change (PA_context (program_at list_memb_program [x; c'''] (Succ Zero) :: ps'') ⊢ program_at list_memb_program [x; out''] (Succ Zero)).
        eapply PA_list_memb_cons_case with (x := x) (x' := x') (c := c'') (c' := c'''); [ | eapply proves_insert_hyp | | ].
        { do 5 eapply proves_insert. exact CONS. }
        { eapply program_binary_transport with (t := x') (u := out''); [eapply proves_insert_hyp | eapply EquationI | ].
          eapply PA_list_memb_head with (c := v). do 2 eapply proves_insert. eapply proves_insert_hyp.
        }
        { eapply PA_list_memb_tail with (x' := x') (c := v).
          - do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply PA_list_memb_append_elim with (c := c'') (c' := c').
            + do 6 eapply proves_insert. exact PROP.
            + do 3 eapply proves_insert. eapply proves_insert_hyp.
            + eapply DisjunctionI1. eapply proves_insert_hyp.
        }
      * change (PA_context (program_at list_memb_program [x; c'] (Succ Zero) :: ps'') ⊢ program_at list_memb_program [x; out''] (Succ Zero)).
        eapply PA_list_memb_tail with (x' := x') (c := v).
        { eapply proves_insert. eapply proves_insert_hyp. }
        eapply PA_list_memb_append_elim with (c := c'') (c' := c').
        { do 5 eapply proves_insert. exact PROP. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply DisjunctionI2. eapply proves_insert_hyp. }
Qed.

Corollary PA_list_memb_app_l (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (x : trm L_arith) (out : trm L_arith)
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  (MEMB : PA_context ps ⊢ program_at list_memb_program [x; c] (Succ Zero))
  : PA_context ps ⊢ program_at list_memb_program [x; out] (Succ Zero).
Proof.
  eapply PA_list_memb_app; [exact APP | ]. eapply DisjunctionI1. exact MEMB.
Qed.

Corollary PA_list_memb_app_r (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (x : trm L_arith) (out : trm L_arith)
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  (MEMB : PA_context ps ⊢ program_at list_memb_program [x; c'] (Succ Zero))
  : PA_context ps ⊢ program_at list_memb_program [x; out] (Succ Zero).
Proof.
  eapply PA_list_memb_app; [exact APP | ]. eapply DisjunctionI2. exact MEMB.
Qed.

(** This formula quantifies over the members of an internal list. Its
    bound is independent of the length represented by the list code. *)
Definition list_pointwise_template (n : nat) (p : PrimRec (S n)) : frm L_arith :=
  All_frm (S n) (Imp_frm (program_at list_memb_program [Var_trm (S n); Var_trm 0] (Succ Zero)) (program_at (fromPrimRec p) (Var_trm (S n) :: vars 1 n) (Succ Zero))).

Definition list_pointwise_at (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith) : frm L_arith :=
  subst_frm (list_subst (c :: ins)) (list_pointwise_template n p).

Lemma list_pointwise_template_free (n : nat) (p : PrimRec (S n)) (z : ivar)
  (FREE : is_free_in_frm z (list_pointwise_template n p) = true)
  : z < S n.
Proof.
  destruct (lt_dec z (S n)) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z (list_pointwise_template n p) = false).
  { unfold list_pointwise_template. destruct (Nat.eq_dec z (S n)) as [EQ | NE].
    - subst z. rewrite is_free_in_frm_unfold, Nat.eqb_refl, andb_false_r. reflexivity.
    - rewrite is_free_in_frm_unfold with (p := All_frm _ _), is_free_in_frm_unfold with (p := Imp_frm _ _).
      rewrite program_at_fresh with (p := list_memb_program); [ | reflexivity | | reflexivity].
      + rewrite program_at_fresh with (p := fromPrimRec p); [reflexivity | now rewrite length_cons, length_vars | | reflexivity].
        econs.
        * rewrite is_free_in_trm_Var, Nat.eqb_neq. congruence.
        * rewrite Forall_forall. intros t IN. eapply vars_fresh with (a := 1) (k := n); [lia | exact IN].
      + repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Lemma list_pointwise_at_subst (n : nat) (p : PrimRec (S n)) (s : subst L_arith) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  : subst_frm s (list_pointwise_at n p ins c) = list_pointwise_at n p (map (subst_trm s) ins) (subst_trm s c).
Proof.
  unfold list_pointwise_at. rewrite subst_list_template; [reflexivity | ]. intros z FREE. obtain LT with FREE by list_pointwise_template_free. simpl. lia.
Qed.

Lemma list_pointwise_instantiate (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith) (x : trm L_arith)
  (LEN : length ins = n)
  : subst_frm (cons_subst (S n) x (list_subst (c :: ins))) (Imp_frm (program_at list_memb_program [Var_trm (S n); Var_trm 0] (Succ Zero)) (program_at (fromPrimRec p) (Var_trm (S n) :: vars 1 n) (Succ Zero))) = Imp_frm (program_at list_memb_program [x; c] (Succ Zero)) (program_at (fromPrimRec p) (x :: ins) (Succ Zero)).
Proof.
  rewrite subst_frm_Imp. rewrite !program_at_subst by now simpl; try rewrite length_vars.
  assert (ARGS : map (subst_trm (cons_subst (S n) x (list_subst (c :: ins)))) (vars 1 n) = ins).
  { eapply subst_vars_eq; [exact LEN | ]. intros z LT. rewrite cons_subst_other by lia. unfold list_subst. simpl nth. eapply nth_indep. lia. }
  simpl map. rewrite ARGS. repeat rewrite subst_trm_Var. rewrite cons_subst_same, cons_subst_other by lia. reflexivity.
Qed.

Lemma PA_list_pointwise_intro (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : forall x : trm L_arith, PA_context (program_at list_memb_program [x; c] (Succ Zero) :: ps) ⊢ program_at (fromPrimRec p) (x :: ins) (Succ Zero))
  : PA_context ps ⊢ list_pointwise_at n p ins c.
Proof.
  unfold list_pointwise_at, list_pointwise_template. eapply PA_All_subst_intro. intros x.
  rewrite list_pointwise_instantiate by exact LEN. eapply ImplicationI. exact (VALUE x).
Qed.

Lemma PA_list_pointwise_elim (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (c : trm L_arith) (x : trm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ list_pointwise_at n p ins c)
  (MEMB : PA_context ps ⊢ program_at list_memb_program [x; c] (Succ Zero))
  : PA_context ps ⊢ program_at (fromPrimRec p) (x :: ins) (Succ Zero).
Proof.
  eapply ImplicationE; [ | exact MEMB]. rewrite <- list_pointwise_instantiate by exact LEN.
  eapply for_All_subst_E. exact PROVE.
Qed.

Lemma PA_list_pointwise_tail (ps : list (frm L_arith)) (n : nat) (p : PrimRec (S n)) (ins : list (trm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (PROVE : PA_context ps ⊢ list_pointwise_at n p ins c')
  : PA_context ps ⊢ list_pointwise_at n p ins c.
Proof.
  eapply PA_list_pointwise_intro; [exact LEN | ]. intros x'.
  eapply PA_list_pointwise_elim with (c := c'); [exact LEN | | ].
  - eapply proves_insert. exact PROVE.
  - eapply PA_list_memb_tail with (x' := x) (c := c); [ | eapply proves_insert_hyp]. eapply proves_insert. exact CONS.
Qed.

Section LIST_SUBSET.

#[local] Opaque isPR2_lcode_memb.

Definition list_subset_at (c : trm L_arith) (c' : trm L_arith) : frm L_arith :=
  list_pointwise_at 1 (isPR_program isPR2_lcode_memb) [c'] c.

Corollary list_subset_at_subst (s : subst L_arith) (c : trm L_arith) (c' : trm L_arith)
  : subst_frm s (list_subset_at c c') = list_subset_at (subst_trm s c) (subst_trm s c').
Proof.
  unfold list_subset_at. rewrite list_pointwise_at_subst by reflexivity. reflexivity.
Qed.

Corollary PA_list_subset_intro (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith)
  (MEMB : forall x : trm L_arith, PA_context (program_at list_memb_program [x; c] (Succ Zero) :: ps) ⊢ program_at list_memb_program [x; c'] (Succ Zero))
  : PA_context ps ⊢ list_subset_at c c'.
Proof.
  unfold list_subset_at. eapply PA_list_pointwise_intro; [reflexivity | exact MEMB].
Qed.

Corollary PA_list_subset_elim (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (x : trm L_arith)
  (SUB : PA_context ps ⊢ list_subset_at c c')
  (MEMB : PA_context ps ⊢ program_at list_memb_program [x; c] (Succ Zero))
  : PA_context ps ⊢ program_at list_memb_program [x; c'] (Succ Zero).
Proof.
  eapply PA_list_pointwise_elim; [reflexivity | exact SUB | exact MEMB].
Qed.

Corollary PA_list_subset_refl (ps : list (frm L_arith)) (c : trm L_arith)
  : PA_context ps ⊢ list_subset_at c c.
Proof.
  eapply PA_list_subset_intro. intros x. eapply proves_insert_hyp.
Qed.

Lemma PA_list_subset_trans (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (SUB : PA_context ps ⊢ list_subset_at c c')
  (SUB' : PA_context ps ⊢ list_subset_at c' c'')
  : PA_context ps ⊢ list_subset_at c c''.
Proof.
  eapply PA_list_subset_intro. intros x.
  eapply PA_list_subset_elim with (c := c').
  - eapply proves_insert. exact SUB'.
  - eapply PA_list_subset_elim with (c := c); [ | eapply proves_insert_hyp]. eapply proves_insert. exact SUB.
Qed.

Corollary PA_list_subset_tail (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [x; c] c')
  (SUB : PA_context ps ⊢ list_subset_at c' c'')
  : PA_context ps ⊢ list_subset_at c c''.
Proof.
  unfold list_subset_at in SUB |- *. eapply PA_list_pointwise_tail with (x := x) (c' := c'); [reflexivity | exact CONS | exact SUB].
Qed.

Corollary PA_list_subset_app_l (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  : PA_context ps ⊢ list_subset_at c out.
Proof.
  eapply PA_list_subset_intro. intros x. eapply PA_list_memb_app_l with (c := c) (c' := c'); [ | eapply proves_insert_hyp]. eapply proves_insert. exact APP.
Qed.

Corollary PA_list_subset_app_r (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith)
  (APP : PA_context ps ⊢ program_at list_app_program [c; c'] out)
  : PA_context ps ⊢ list_subset_at c' out.
Proof.
  eapply PA_list_subset_intro. intros x. eapply PA_list_memb_app_r with (c := c) (c' := c'); [ | eapply proves_insert_hyp]. eapply proves_insert. exact APP.
Qed.

Theorem PA_list_app_nil_right (ps : list (frm L_arith)) (c : trm L_arith)
  : PA_context ps ⊢ program_at list_app_program [c; Zero] c.
Proof.
  set (phi := program_at list_app_program [Var_trm 0; Zero] (Var_trm 0)).
  assert (INST : forall c' : trm L_arith, subst_frm (list_subst [c']) phi = program_at list_app_program [c'; Zero] c').
  { intros c'. unfold phi. rewrite program_at_subst by reflexivity. reflexivity. }
  rewrite <- INST. eapply PA_list_code_induction with (ins := []).
  - intros z FREE. destruct z as [ | z]; [simpl; lia | ].
    assert (FRESH : is_free_in_frm (S z) phi = false).
    { unfold phi. eapply program_at_fresh; [reflexivity | | reflexivity]. repeat econs. }
    rewrite FRESH in FREE. discriminate FREE.
  - intros ps' EXTENDS c' ZERO. rewrite INST.
    eapply program_at_output with (out := Zero); [reflexivity | | ].
    + eapply proves_symmetry. exact ZERO.
    + eapply program_binary_transport with (t := Zero) (u := Zero); [ | eapply EquationI | eapply PA_list_app_nil]. eapply proves_symmetry. exact ZERO.
  - intros ps' EXTENDS x c' c'' CONS PROP. rewrite INST in PROP |- *.
    eapply PA_list_app_cons with (x := x) (c := c') (v := c'); [exact CONS | exact PROP | exact CONS].
Qed.

End LIST_SUBSET.

(** ** Substitution checking *)

#[local] Opaque isPR1_tag_of isPR1_arity_of isPR2_child.

Section SUBSTITUTION_CHECKING.

#[local] Opaque isPR2_lcode_memb isPR2_cpInv isPR2_code_chi.

Definition has_entry_program : MuRec 4 :=
  fromPrimRec (isPR_program isPR4_has_entry).

Definition entry_check_program' : MuRec 4 :=
  fromPrimRec (isPR_program isPR4_entry_ok').

Definition entry_check_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_entry_ok).

Definition trace_check_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_trace_ok).

Definition subst_check_program : MuRec 4 :=
  fromPrimRec (isPR_program isPR4_subst_check).

Definition result_shape_program : MuRec 3 :=
  fromPrimRec (isPR_program isPR3_result_shape).

Lemma PA_has_entry_intro (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (d : trm L_arith) (e : trm L_arith) (out : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [c; r] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
  (MEMB : PA_context ps ⊢ program_at list_memb_program [e; tr] out)
  : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c; r] out.
Proof.
  unfold has_entry_program, isPR4_has_entry.
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_memb) (t := e) (t' := tr); [reflexivity | | | exact MEMB].
  - eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := sigma) (t' := d); [reflexivity | | | exact PAIR'].
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := c) (t' := r); [reflexivity | | | exact PAIR].
      * eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
      * eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
  - eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

#[local] Opaque isPR4_has_entry.

Lemma PA_entry_check_intro (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (d : trm L_arith) (e : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [c; r] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
  (CHECK : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero))
  : PA_context ps ⊢ program_at entry_check_program [tr; e] (Succ Zero).
Proof.
  unfold entry_check_program, isPR2_entry_ok.
  eapply PA_program_compose4 with (PR_f := isPR4_entry_ok') (t := tr) (t' := sigma) (t'' := c) (t''' := r); [reflexivity | | | | | exact CHECK].
  - eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_compose1 with (PR_f := isPR1_entry_sigma) (t := e); [reflexivity | | ].
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + unfold isPR1_entry_sigma. eapply PA_program_compose1 with (PR_f := isPR1_cp_fst) (t := e); [reflexivity | | ].
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply ConjunctionE1. eapply PA_pair_decode. exact PAIR'.
  - eapply PA_program_compose1 with (PR_f := isPR1_entry_c) (t := e); [reflexivity | | ].
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + unfold isPR1_entry_c. eapply PA_program_compose1 with (PR_f := isPR1_cp_fst) (t := d); [reflexivity | | ].
      * eapply PA_program_compose1 with (PR_f := isPR1_cp_snd) (t := e); [reflexivity | | ].
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
        { eapply ConjunctionE2. eapply PA_pair_decode. exact PAIR'. }
      * eapply ConjunctionE1. eapply PA_pair_decode. exact PAIR.
  - eapply PA_program_compose1 with (PR_f := isPR1_entry_r) (t := e); [reflexivity | | ].
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + unfold isPR1_entry_r. eapply PA_program_compose1 with (PR_f := isPR1_cp_snd) (t := d); [reflexivity | | ].
      * eapply PA_program_compose1 with (PR_f := isPR1_cp_snd) (t := e); [reflexivity | | ].
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
        { eapply ConjunctionE2. eapply PA_pair_decode. exact PAIR'. }
      * eapply ConjunctionE2. eapply PA_pair_decode. exact PAIR.
Qed.

#[local] Opaque isPR2_entry_ok.

(** The trace loop checks every entry against the same complete trace.
    Its first input is the remaining list and its second is that trace. *)
Definition trace_predicate : PrimRec 2 :=
  PR_compose 2 2 (PRs_cons 2 1 (PR_proj 2 (FS FZ)) (PRs_cons 2 0 (PR_proj 2 FZ) (PRs_nil 2))) (isPR_program isPR2_entry_ok).

Definition trace_loop_program : MuRec 2 :=
  list_exists_loop_program 1 (negb_program 2 trace_predicate).

Lemma trace_check_program_equation
  : trace_check_program = MR_compose (MRs_cons (MR_proj FZ) (MRs_cons (MR_proj FZ) MRs_nil)) (list_forall_program 1 trace_predicate).
Proof.
  unfold trace_check_program, isPR1_trace_ok. rewrite isPR_program_ext.
  unfold isPR_lcode_forallb, isPR_lcode_existsb, isPR_lrec, isPR_cov_rec, list_forall_program, list_exists_program, list_exists_loop_program, list_exists_step_program, list_predicate_program, trace_predicate, lrec_program, lrec_body_program, lrec_step_program, lrec_head_program, lrec_tail_program, lrec_get_program, cov_program, cov_history_program, negb_program, sub_program.
  destruct isPR2_entry_ok. reflexivity.
Qed.

#[local] Opaque isPR1_trace_ok.

Lemma PA_trace_predicate (ps : list (frm L_arith)) (tr : trm L_arith) (e : trm L_arith)
  (CHECK : PA_context ps ⊢ program_at entry_check_program [tr; e] (Succ Zero))
  : PA_context ps ⊢ program_at (fromPrimRec trace_predicate) [e; tr] (Succ Zero).
Proof.
  unfold trace_predicate. eapply PA_program_compose_intro with (mids := [tr; e]); [reflexivity | reflexivity | | exact CHECK].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Corollary PA_trace_loop_nil (ps : list (frm L_arith)) (tr : trm L_arith)
  : PA_context ps ⊢ program_at trace_loop_program [Zero; tr] Zero.
Proof.
  eapply PA_list_exists_loop_nil with (ins := [tr]). reflexivity.
Qed.

Lemma PA_trace_loop_cons (ps : list (frm L_arith)) (tr : trm L_arith) (e : trm L_arith) (es : trm L_arith) (es' : trm L_arith)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; es] es')
  (CHECK : PA_context ps ⊢ program_at entry_check_program [tr; e] (Succ Zero))
  (TAIL : PA_context ps ⊢ program_at trace_loop_program [es; tr] Zero)
  : PA_context ps ⊢ program_at trace_loop_program [es'; tr] Zero.
Proof.
  eapply PA_list_forall_loop_cons with (ins := [tr]) (x := e) (c := es); [reflexivity | exact CONS | | exact TAIL].
  eapply PA_trace_predicate. exact CHECK.
Qed.

Lemma PA_trace_check_intro (ps : list (frm L_arith)) (tr : trm L_arith)
  (LOOP : PA_context ps ⊢ program_at trace_loop_program [tr; tr] Zero)
  : PA_context ps ⊢ program_at trace_check_program [tr] (Succ Zero).
Proof.
  rewrite trace_check_program_equation. eapply PA_program_compose_intro with (mids := [tr; tr]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_list_forall_intro with (ins := [tr]); [reflexivity | exact LOOP].
Qed.

Lemma PA_subst_check_intro (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tr : trm L_arith)
  (TRACE : PA_context ps ⊢ program_at trace_check_program [tr] (Succ Zero))
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c; r] (Succ Zero))
  : PA_context ps ⊢ program_at subst_check_program [sigma; c; r; tr] (Succ Zero).
Proof.
  unfold subst_check_program, isPR4_subst_check. eapply PA_program_andb_true; [reflexivity | | ].
  - eapply PA_program_compose1 with (PR_f := isPR1_trace_ok) (t := tr); [reflexivity | | exact TRACE].
    eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
  - eapply PA_program_compose4 with (PR_f := isPR4_has_entry) (t := tr) (t' := sigma) (t'' := c) (t''' := r); [reflexivity | | | | | exact ENTRY].
    + eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
    + eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
Qed.

#[local] Opaque isPR4_subst_check.

Lemma PA_result_shape_intro (ps : list (frm L_arith)) (r : trm L_arith) (tag : trm L_arith) (ar : trm L_arith)
  (POS : PA_context ps ⊢ Lt Zero r)
  (TAG : PA_context ps ⊢ program_at tag_program [r] tag)
  (ARITY : PA_context ps ⊢ program_at arity_program [r] ar)
  : PA_context ps ⊢ program_at result_shape_program [r; tag; ar] (Succ Zero).
Proof.
  unfold result_shape_program, isPR3_result_shape, isPR_ltb, isPR_eqb.
  eapply PA_program_andb_true; [reflexivity | | ].
  - eapply PA_program_andb_true; [reflexivity | | ].
    + eapply PA_program_compose2 with (PR_f := isPR2_ltb) (t := Zero) (t' := r); [reflexivity | | | ].
      * eapply PA_program_const_value with (c := 0). reflexivity.
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_ltb_true. exact POS.
    + eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := tag) (t' := tag); [reflexivity | | | ].
      * eapply PA_program_compose1 with (PR_f := isPR1_tag_of) (t := r); [reflexivity | | ].
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
        { eapply PA_syntax_tag. exact TAG. }
      * eapply PA_program_proj_value with (i := FS FZ). reflexivity.
      * eapply PA_program_eqb_true. eapply EquationI.
  - eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := ar) (t' := ar); [reflexivity | | | ].
    + eapply PA_program_compose1 with (PR_f := isPR1_arity_of) (t := r); [reflexivity | | exact ARITY].
      eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
    + eapply PA_program_eqb_true. eapply EquationI.
Qed.

#[local] Opaque isPR3_result_shape.

Definition sigma_lookup_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_sigma_lookup).

Lemma PA_entry_check_var (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (x : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] Zero)
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] x)
  (LOOKUP : PA_context ps ⊢ program_at sigma_lookup_program [sigma; x] r)
  : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero).
Proof.
  unfold entry_check_program', isPR4_entry_ok', isPR_b2n_if. rewrite isPR_program_ext.
  eapply PA_program_if_true; [reflexivity | | ].
  - unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := Zero) (t' := Zero); [reflexivity | | | ].
    + eapply PA_program_compose1 with (PR_f := isPR1_tag_of) (t := c); [reflexivity | | ].
      * eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
      * eapply PA_syntax_tag. exact TAG.
    + eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply PA_program_eqb_true. eapply EquationI.
  - unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := r) (t' := r); [reflexivity | | | ].
    + eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_sigma_lookup) (t := sigma) (t' := x); [reflexivity | | | exact LOOKUP].
      * eapply PA_program_proj_value with (i := FS FZ). reflexivity.
      * eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Zero); [reflexivity | | | exact CHILD].
        { eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity. }
        { eapply PA_program_const_value with (c := 0). reflexivity. }
    + eapply PA_program_eqb_true. eapply EquationI.
Qed.

Lemma PA_entry_check_zero (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (Succ Zero))
  : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; c] (Succ Zero).
Proof.
  unfold entry_check_program', isPR4_entry_ok', isPR_b2n_if. rewrite isPR_program_ext.
  eapply PA_program_if_false; [reflexivity | | ].
  - unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := Succ Zero) (t' := Zero); [reflexivity | | | ].
    + eapply PA_program_compose1 with (PR_f := isPR1_tag_of) (t := c); [reflexivity | | ].
      * eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
      * eapply PA_syntax_tag. exact TAG.
    + eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply PA_program_numeral with (p := eqb_program) (xs := VCons 1 1 (VCons 0 0 VNil)) (m := 0). eapply fromPrimRec_good. eapply isPR_program_spec.
  - rewrite isPR_program_ext. eapply PA_program_if_true; [reflexivity | | ].
    + unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := Succ Zero) (t' := Succ Zero); [reflexivity | | | ].
      * eapply PA_program_compose1 with (PR_f := isPR1_tag_of) (t := c); [reflexivity | | ].
        { eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity. }
        { eapply PA_syntax_tag. exact TAG. }
      * eapply PA_program_const_value with (c := 1). reflexivity.
      * eapply PA_program_eqb_true. eapply EquationI.
    + unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := c) (t' := c); [reflexivity | | | ].
      * eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
      * eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
      * eapply PA_program_eqb_true. eapply EquationI.
Qed.

(** This is the tag test subprogram in entry_ok', with the code in the
    third input slot. Its argument is the fixed tag being tested. *)
Definition entry_tag_test_program (n : nat) : MuRec 4 :=
  MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj (FS (FS FZ))) MRs_nil) syntax_tag_program) (MRs_cons (const_program 4 n) MRs_nil)) eqb_program.

Lemma PA_entry_tag_test (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tag : nat) (n : nat)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  : PA_context ps ⊢ program_at (entry_tag_test_program n) [tr; sigma; c; r] (numeral (Nat.b2n (tag =? n))).
Proof.
  unfold entry_tag_test_program. eapply PA_program_compose_intro with (mids := [numeral tag; numeral n]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_compose_intro with (mids := [c]); [reflexivity | reflexivity | | ].
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
      * eapply PA_syntax_tag. exact TAG.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_const_value. reflexivity.
  - eapply PA_program_numeral with (p := eqb_program) (xs := VCons 1 tag (VCons 0 n VNil)) (m := Nat.b2n (tag =? n)). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Lemma PA_entry_check_unary (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (c' : trm L_arith) (r' : trm L_arith) (tag : nat)
  (KIND : tag = 2 \/ tag = 7)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (Succ Zero))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (CHILD' : PA_context ps ⊢ program_at child_program [r; Zero] r')
  (SHAPE : PA_context ps ⊢ program_at result_shape_program [r; numeral tag; Succ Zero] (Succ Zero))
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c'; r'] (Succ Zero))
  : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero).
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (entry_tag_test_program n) [tr; sigma; c; r] (numeral (Nat.b2n (tag =? n)))).
  { intros n. eapply PA_entry_tag_test. exact TAG. }
  unfold entry_check_program', isPR4_entry_ok', isPR_b2n_if. rewrite isPR_program_ext.
  eapply PA_program_if_false; [reflexivity | | ].
  - destruct KIND as [-> | ->]; exact (TEST 0).
  - rewrite isPR_program_ext. eapply PA_program_if_false; [reflexivity | | ].
    + destruct KIND as [-> | ->]; exact (TEST 1).
    + rewrite isPR_program_ext. eapply PA_program_if_true; [reflexivity | | ].
      * assert (EQ : Nat.max (Nat.b2n (tag =? 2)) (Nat.b2n (tag =? 7)) = 1) by now destruct KIND as [-> | ->].
        replace (Succ Zero) with (numeral (Nat.max (Nat.b2n (tag =? 2)) (Nat.b2n (tag =? 7)))) by now rewrite EQ.
        eapply PA_program_orb with (m := Nat.b2n (tag =? 2)) (m' := Nat.b2n (tag =? 7)); [reflexivity | exact (TEST 2) | exact (TEST 7)].
      * eapply PA_program_andb_true; [reflexivity | | ].
        { eapply PA_program_andb_true; [reflexivity | | ].
          - eapply PA_program_eqb_numerals with (m := 1) (m' := 1); [reflexivity | | ].
            + eapply PA_program_compose1 with (PR_f := isPR1_arity_of) (t := c); [reflexivity | | exact ARITY].
              eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
            + eapply PA_program_const_value with (c := 1). reflexivity.
          - eapply PA_program_compose3 with (PR_f := isPR3_result_shape) (t := r) (t' := numeral tag) (t'' := Succ Zero); [reflexivity | | | | exact SHAPE].
            + eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
            + eapply PA_program_compose1 with (PR_f := isPR1_tag_of) (t := c); [reflexivity | | ].
              * eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
              * eapply PA_syntax_tag. exact TAG.
            + eapply PA_program_const_value with (c := 1). reflexivity.
        }
        { eapply PA_program_compose4 with (PR_f := isPR4_has_entry) (t := tr) (t' := sigma) (t'' := c') (t''' := r'); [reflexivity | | | | | exact ENTRY].
          - eapply PA_program_proj_value with (i := FZ). reflexivity.
          - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
          - eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Zero); [reflexivity | | | exact CHILD].
            + eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
            + eapply PA_program_const_value with (c := 0). reflexivity.
          - eapply PA_program_compose2 with (PR_f := isPR2_child) (t := r) (t' := Zero); [reflexivity | | | exact CHILD'].
            + eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
            + eapply PA_program_const_value with (c := 0). reflexivity.
        }
Qed.

Lemma PA_entry_check_binary (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (c' : trm L_arith) (r' : trm L_arith) (c'' : trm L_arith) (r'' : trm L_arith) (tag : nat)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (CHILD' : PA_context ps ⊢ program_at child_program [r; Zero] r')
  (CHILD'' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c'')
  (CHILD''' : PA_context ps ⊢ program_at child_program [r; Succ Zero] r'')
  (SHAPE : PA_context ps ⊢ program_at result_shape_program [r; numeral tag; numeral 2] (Succ Zero))
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c'; r'] (Succ Zero))
  (ENTRY' : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c''; r''] (Succ Zero))
  : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero).
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (entry_tag_test_program n) [tr; sigma; c; r] (numeral (Nat.b2n (tag =? n)))).
  { intros n. eapply PA_entry_tag_test. exact TAG. }
  unfold entry_check_program', isPR4_entry_ok', isPR_b2n_if. rewrite isPR_program_ext.
  eapply PA_program_if_false; [reflexivity | | ].
  - destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 0).
  - rewrite isPR_program_ext. eapply PA_program_if_false; [reflexivity | | ].
    + destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 1).
    + rewrite isPR_program_ext. eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | ].
        { destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 2). }
        { destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 7). }
      * rewrite isPR_program_ext. eapply PA_program_if_true; [reflexivity | | ].
        { assert (EQ : Nat.max (Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (Nat.b2n (tag =? 8)) = 1) by now destruct KIND as [-> | [-> | [-> | [-> | ->]]]].
          replace (Succ Zero) with (numeral (Nat.max (Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (Nat.b2n (tag =? 8)))) by now rewrite EQ.
          eapply PA_program_orb with (m := Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (m' := Nat.b2n (tag =? 8)); [reflexivity | | exact (TEST 8)].
          eapply PA_program_orb with (m := Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (m' := Nat.b2n (tag =? 6)); [reflexivity | | exact (TEST 6)].
          eapply PA_program_orb with (m := Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (m' := Nat.b2n (tag =? 5)); [reflexivity | | exact (TEST 5)].
          eapply PA_program_orb with (m := Nat.b2n (tag =? 3)) (m' := Nat.b2n (tag =? 4)); [reflexivity | exact (TEST 3) | exact (TEST 4)].
        }
        { eapply PA_program_andb_true; [reflexivity | | ].
          - eapply PA_program_andb_true; [reflexivity | | ].
            + eapply PA_program_andb_true; [reflexivity | | ].
              * eapply PA_program_eqb_numerals with (m := 2) (m' := 2); [reflexivity | | ].
                { eapply PA_program_compose1 with (PR_f := isPR1_arity_of) (t := c); [reflexivity | | exact ARITY].
                  eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
                }
                { eapply PA_program_const_value with (c := 2). reflexivity. }
              * eapply PA_program_compose3 with (PR_f := isPR3_result_shape) (t := r) (t' := numeral tag) (t'' := numeral 2); [reflexivity | | | | exact SHAPE].
                { eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity. }
                { eapply PA_program_compose1 with (PR_f := isPR1_tag_of) (t := c); [reflexivity | | ].
                  - eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
                  - eapply PA_syntax_tag. exact TAG.
                }
                { eapply PA_program_const_value with (c := 2). reflexivity. }
            + eapply PA_program_compose4 with (PR_f := isPR4_has_entry) (t := tr) (t' := sigma) (t'' := c') (t''' := r'); [reflexivity | | | | | exact ENTRY].
              * eapply PA_program_proj_value with (i := FZ). reflexivity.
              * eapply PA_program_proj_value with (i := FS FZ). reflexivity.
              * eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Zero); [reflexivity | | | exact CHILD].
                { eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity. }
                { eapply PA_program_const_value with (c := 0). reflexivity. }
              * eapply PA_program_compose2 with (PR_f := isPR2_child) (t := r) (t' := Zero); [reflexivity | | | exact CHILD'].
                { eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity. }
                { eapply PA_program_const_value with (c := 0). reflexivity. }
          - eapply PA_program_compose4 with (PR_f := isPR4_has_entry) (t := tr) (t' := sigma) (t'' := c'') (t''' := r''); [reflexivity | | | | | exact ENTRY'].
            + eapply PA_program_proj_value with (i := FZ). reflexivity.
            + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
            + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Succ Zero); [reflexivity | | | exact CHILD''].
              * eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
              * eapply PA_program_const_value with (c := 1). reflexivity.
            + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := r) (t' := Succ Zero); [reflexivity | | | exact CHILD'''].
              * eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
              * eapply PA_program_const_value with (c := 1). reflexivity.
        }
Qed.

Definition code_chi_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_code_chi).

Lemma PA_entry_check_all (ps : list (frm L_arith)) (tr : trm L_arith) (sigma : trm L_arith) (sigma' : trm L_arith) (c : trm L_arith) (r : trm L_arith) (c' : trm L_arith) (r' : trm L_arith) (x : trm L_arith) (x' : trm L_arith) (v : trm L_arith) (d : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral 9))
  (ARITY : PA_context ps ⊢ program_at arity_program [c] (numeral 2))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] x)
  (CHILD' : PA_context ps ⊢ program_at child_program [r; Zero] x')
  (CHILD'' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c')
  (CHILD''' : PA_context ps ⊢ program_at child_program [r; Succ Zero] r')
  (SHAPE : PA_context ps ⊢ program_at result_shape_program [r; numeral 9; numeral 2] (Succ Zero))
  (CHI : PA_context ps ⊢ program_at code_chi_program [sigma; c] x')
  (VAR : PA_context ps ⊢ program_at (node1_program 0) [x'] v)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; v] d)
  (CONS : PA_context ps ⊢ program_at list_cons_program [d; sigma] sigma')
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma'; c'; r'] (Succ Zero))
  : PA_context ps ⊢ program_at entry_check_program' [tr; sigma; c; r] (Succ Zero).
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (entry_tag_test_program n) [tr; sigma; c; r] (numeral (Nat.b2n (9 =? n)))).
  { intros n. eapply PA_entry_tag_test. exact TAG. }
  unfold entry_check_program', isPR4_entry_ok', isPR_b2n_if. rewrite isPR_program_ext.
  eapply PA_program_if_false; [reflexivity | exact (TEST 0) | ].
  rewrite isPR_program_ext. eapply PA_program_if_false; [reflexivity | exact (TEST 1) | ].
  rewrite isPR_program_ext. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | exact (TEST 2) | exact (TEST 7)].
  - rewrite isPR_program_ext. eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 8)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 6)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 5)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | exact (TEST 3) | exact (TEST 4)].
    + rewrite isPR_program_ext. eapply PA_program_if_true; [reflexivity | exact (TEST 9) | ].
      eapply PA_program_andb_true; [reflexivity | | ].
      * eapply PA_program_andb_true; [reflexivity | | ].
        { eapply PA_program_andb_true; [reflexivity | | ].
          - eapply PA_program_eqb_numerals with (m := 2) (m' := 2); [reflexivity | | ].
            + eapply PA_program_compose1 with (PR_f := isPR1_arity_of) (t := c); [reflexivity | | exact ARITY].
              eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
            + eapply PA_program_const_value with (c := 2). reflexivity.
          - eapply PA_program_compose3 with (PR_f := isPR3_result_shape) (t := r) (t' := numeral 9) (t'' := numeral 2); [reflexivity | | | | exact SHAPE].
            + eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
            + eapply PA_program_const_value with (c := 9). reflexivity.
            + eapply PA_program_const_value with (c := 2). reflexivity.
        }
        { unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := x') (t' := x'); [reflexivity | | | ].
          - eapply PA_program_compose2 with (PR_f := isPR2_child) (t := r) (t' := Zero); [reflexivity | | | exact CHILD'].
            + eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
            + eapply PA_program_const_value with (c := 0). reflexivity.
          - eapply PA_program_compose2 with (PR_f := isPR2_code_chi) (t := sigma) (t' := c); [reflexivity | | | exact CHI].
            + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
            + eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
          - eapply PA_program_eqb_true. eapply EquationI.
        }
      * eapply PA_program_compose4 with (PR_f := isPR4_has_entry) (t := tr) (t' := sigma') (t'' := c') (t''' := r'); [reflexivity | | | | | exact ENTRY].
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
        { eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := d) (t' := sigma); [reflexivity | | | exact CONS].
          - eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := x) (t' := v); [reflexivity | | | exact PAIR].
            + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Zero); [reflexivity | | | exact CHILD].
              * eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
              * eapply PA_program_const_value with (c := 0). reflexivity.
            + eapply PA_program_compose1 with (PR_f := isPR1_node1 0) (t := x'); [reflexivity | | exact VAR].
              eapply PA_program_compose2 with (PR_f := isPR2_child) (t := r) (t' := Zero); [reflexivity | | | exact CHILD'].
              * eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
              * eapply PA_program_const_value with (c := 0). reflexivity.
          - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Succ Zero); [reflexivity | | | exact CHILD''].
          - eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
          - eapply PA_program_const_value with (c := 1). reflexivity.
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_child) (t := r) (t' := Succ Zero); [reflexivity | | | exact CHILD'''].
          - eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
          - eapply PA_program_const_value with (c := 1). reflexivity.
        }
Qed.

#[local] Opaque isPR4_entry_ok'.

(** The lookup aliases are the base and step chosen by isPR2_sigma_lookup.
    They retain the existing list recursion and its first-match behavior. *)
Definition sigma_lookup_base : PrimRec 1 :=
  PR_compose 1 2 (PRs_cons 1 1 (isPR_program (isPR_const 1 0)) (PRs_cons 1 0 (PR_compose 1 1 (PRs_cons 1 0 (PR_compose 1 2 (PRs_cons 1 1 (PR_proj 1 FZ) (PRs_cons 1 0 (isPR_program (isPR_const 1 0)) (PRs_nil 1))) (isPR_program isPR2_cpInv)) (PRs_nil 1)) PR_succ) (PRs_nil 1))) (isPR_program isPR2_lcode_cons).

Definition sigma_lookup_step : PrimRec 4 :=
  PR_compose 4 3 (PRs_cons 4 2 (PR_compose 4 2 (PRs_cons 4 1 (PR_compose 4 1 (PRs_cons 4 0 (PR_proj 4 FZ) (PRs_nil 4)) (isPR_program isPR1_cp_fst)) (PRs_cons 4 0 (PR_proj 4 (FS (FS (FS FZ)))) (PRs_nil 4))) (isPR_program isPR2_eqb)) (PRs_cons 4 1 (PR_proj 4 (FS (FS FZ))) (PRs_cons 4 0 (PR_compose 4 1 (PRs_cons 4 0 (PR_proj 4 FZ) (PRs_nil 4)) (isPR_program isPR1_cp_snd)) (PRs_nil 4)))) (isPR_program isPR3_if0).

Definition sigma_lookup_loop_program : MuRec 2 :=
  lrec_program 1 sigma_lookup_base sigma_lookup_step.

Lemma sigma_lookup_program_equation
  : sigma_lookup_program = MR_compose (MRs_cons (MR_proj FZ) (MRs_cons (MR_proj (FS FZ)) MRs_nil)) sigma_lookup_loop_program.
Proof.
  unfold sigma_lookup_program, isPR2_sigma_lookup. rewrite isPR_program_ext.
  unfold sigma_lookup_loop_program, sigma_lookup_base, sigma_lookup_step, isPR_lrec, isPR_cov_rec, lrec_program, lrec_body_program, lrec_step_program, lrec_head_program, lrec_tail_program, lrec_get_program, cov_program, cov_history_program.
  reflexivity.
Qed.

#[local] Opaque isPR2_sigma_lookup.

Lemma PA_sigma_lookup_base (ps : list (frm L_arith)) (x : trm L_arith) (r : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program 0) [x] r)
  : PA_context ps ⊢ program_at (fromPrimRec sigma_lookup_base) [x] r.
Proof.
  eapply PA_node1_case with (NODE := NODE). intros cs.
  unfold sigma_lookup_base. eapply PA_program_compose_intro with (mids := [Zero; cs]); [reflexivity | reflexivity | | eapply proves_insert_hyp].
  eapply ConjunctionI.
  - eapply PA_program_const_value with (c := 0). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_cons_expression with (x := x) (y := Zero); [reflexivity | | | ].
    + eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_sigma_lookup_step (ps : list (frm L_arith)) (e : trm L_arith) (sigma : trm L_arith) (v : trm L_arith) (x : trm L_arith) (x' : trm L_arith) (r : trm L_arith) (b : trm L_arith) (out : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; r] e)
  (TEST : PA_context ps ⊢ program_at eqb_program [x; x'] b)
  (BRANCH : PA_context ps ⊢ program_at if0_program [b; v; r] out)
  : PA_context ps ⊢ program_at (fromPrimRec sigma_lookup_step) [e; sigma; v; x'] out.
Proof.
  unfold sigma_lookup_step. eapply PA_program_compose_intro with (mids := [b; v; r]); [reflexivity | reflexivity | | exact BRANCH].
  eapply ConjunctionI.
  - eapply PA_program_compose_intro with (mids := [x; x']); [reflexivity | reflexivity | | exact TEST].
    eapply ConjunctionI.
    + eapply PA_program_compose_intro with (mids := [e]); [reflexivity | reflexivity | | ].
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply ConjunctionE1. eapply PA_pair_decode. exact PAIR.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS (FS (FS FZ))). reflexivity.
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI].
      eapply PA_program_compose_intro with (mids := [e]); [reflexivity | reflexivity | | ].
      * eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply ConjunctionE2. eapply PA_pair_decode. exact PAIR.
Qed.

Corollary PA_sigma_lookup_intro (ps : list (frm L_arith)) (sigma : trm L_arith) (x : trm L_arith) (r : trm L_arith)
  (LOOP : PA_context ps ⊢ program_at sigma_lookup_loop_program [sigma; x] r)
  : PA_context ps ⊢ program_at sigma_lookup_program [sigma; x] r.
Proof.
  rewrite sigma_lookup_program_equation. eapply BiconditionalE2; [ | exact LOOP]. eapply PA_program_identity_pair.
Qed.

Corollary PA_sigma_lookup_loop (ps : list (frm L_arith)) (sigma : trm L_arith) (x : trm L_arith) (r : trm L_arith)
  (LOOKUP : PA_context ps ⊢ program_at sigma_lookup_program [sigma; x] r)
  : PA_context ps ⊢ program_at sigma_lookup_loop_program [sigma; x] r.
Proof.
  rewrite sigma_lookup_program_equation in LOOKUP. eapply BiconditionalE1; [ | exact LOOKUP]. eapply PA_program_identity_pair.
Qed.

Corollary PA_sigma_lookup_nil (ps : list (frm L_arith)) (x : trm L_arith) (r : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program 0) [x] r)
  : PA_context ps ⊢ program_at sigma_lookup_program [Zero; x] r.
Proof.
  eapply PA_sigma_lookup_intro. eapply PA_lrec_nil with (ins := [x]); [reflexivity | ]. eapply PA_sigma_lookup_base. exact NODE.
Qed.

Lemma PA_sigma_lookup_cons (ps : list (frm L_arith)) (sigma : trm L_arith) (sigma' : trm L_arith) (e : trm L_arith) (x : trm L_arith) (x' : trm L_arith) (r : trm L_arith) (v : trm L_arith) (b : trm L_arith) (out : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; r] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; sigma] sigma')
  (LOOKUP : PA_context ps ⊢ program_at sigma_lookup_program [sigma; x'] v)
  (TEST : PA_context ps ⊢ program_at eqb_program [x; x'] b)
  (BRANCH : PA_context ps ⊢ program_at if0_program [b; v; r] out)
  : PA_context ps ⊢ program_at sigma_lookup_program [sigma'; x'] out.
Proof.
  eapply PA_sigma_lookup_intro. eapply PA_lrec_cons with (ins := [x']) (x := e) (c := sigma) (v := v); [reflexivity | exact CONS | | ].
  - eapply PA_sigma_lookup_loop. exact LOOKUP.
  - eapply PA_sigma_lookup_step with (x := x) (r := r) (b := b); [exact PAIR | exact TEST | exact BRANCH].
Qed.

Theorem PA_sigma_lookup_same (ps : list (frm L_arith)) (sigma : trm L_arith) (sigma' : trm L_arith) (e : trm L_arith) (x : trm L_arith) (r : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; r] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; sigma] sigma')
  : PA_context ps ⊢ program_at sigma_lookup_program [sigma'; x] r.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_sigma_lookup) (ins := [sigma; x]); [reflexivity | ]. intros v.
  eapply PA_sigma_lookup_cons with (sigma := sigma) (e := e) (x := x) (r := r) (v := v) (b := Succ Zero); [ | | eapply proves_insert_hyp | | eapply PA_program_if0_succ].
  - eapply proves_insert. exact PAIR.
  - eapply proves_insert. exact CONS.
  - eapply PA_program_eqb_true. eapply EquationI.
Qed.

Lemma PA_sigma_lookup_other (ps : list (frm L_arith)) (sigma : trm L_arith) (sigma' : trm L_arith) (e : trm L_arith) (x : trm L_arith) (x' : trm L_arith) (r : trm L_arith) (v : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [x; r] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; sigma] sigma')
  (LOOKUP : PA_context ps ⊢ program_at sigma_lookup_program [sigma; x'] v)
  (NE : PA_context ps ⊢ Neg_frm (Eqn_frm x x'))
  : PA_context ps ⊢ program_at sigma_lookup_program [sigma'; x'] v.
Proof.
  eapply PA_sigma_lookup_cons with (sigma := sigma) (e := e) (x := x) (r := r) (v := v) (b := Zero); [exact PAIR | exact CONS | exact LOOKUP | | eapply PA_program_if0_zero].
  eapply PA_program_eqb_false. exact NE.
Qed.

End SUBSTITUTION_CHECKING.

(** ** Free variables *)

#[local] Opaque isPR2_lcode_cons isPR2_lcode_app isPR2_lcode_remove isPR1_lcode_max.

Definition fvs_body_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_fvs_body).

Definition code_fvs_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_code_fvs).

Definition code_last_ivar_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_code_last_ivar).

Definition list_remove_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_lcode_remove).

Definition list_max_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_lcode_max).

Lemma code_fvs_program_equation
  : code_fvs_program = cov_program 0 (isPR_program isPR2_fvs_body).
Proof.
  unfold code_fvs_program, isPR1_code_fvs, isPR1_cov_rec0.
  rewrite isPR_program_ext, cov_program_equation, isPR_program_ext. reflexivity.
Qed.

Lemma PA_fvs_body_unary (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (c' : trm L_arith) (out : trm L_arith) (tag : nat)
  (KIND : tag = 2 \/ tag = 7)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] out)
  : PA_context ps ⊢ program_at fvs_body_program [c; h] out.
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (field_test_program syntax_tag_program n) [c; h] (numeral (Nat.b2n (tag =? n)))).
  { intros n. eapply PA_field_test_numeral. eapply PA_syntax_tag. exact TAG. }
  unfold fvs_body_program, isPR2_fvs_body. eapply PA_program_if_false; [reflexivity | | ].
  - destruct KIND as [-> | ->]; exact (TEST 0).
  - eapply PA_program_if_false; [reflexivity | | ].
    + destruct KIND as [-> | ->]; exact (TEST 1).
    + eapply PA_program_if_true; [reflexivity | | ].
      * assert (EQ : Nat.max (Nat.b2n (tag =? 2)) (Nat.b2n (tag =? 7)) = 1) by now destruct KIND as [-> | ->].
        replace (Succ Zero) with (numeral (Nat.max (Nat.b2n (tag =? 2)) (Nat.b2n (tag =? 7)))) by now rewrite EQ.
        eapply PA_program_orb with (m := Nat.b2n (tag =? 2)) (m' := Nat.b2n (tag =? 7)); [reflexivity | exact (TEST 2) | exact (TEST 7)].
      * eapply PA_hist_child with (i := 0) (q' := c'); [exact CHILD | exact READ].
Qed.

Lemma PA_fvs_body_binary (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (out : trm L_arith) (tag : nat)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (CHILD' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c'')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] v)
  (READ' : PA_context ps ⊢ program_at hist_get_program [h; c; c''] v')
  (APP : PA_context ps ⊢ program_at list_app_program [v; v'] out)
  : PA_context ps ⊢ program_at fvs_body_program [c; h] out.
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (field_test_program syntax_tag_program n) [c; h] (numeral (Nat.b2n (tag =? n)))).
  { intros n. eapply PA_field_test_numeral. eapply PA_syntax_tag. exact TAG. }
  unfold fvs_body_program, isPR2_fvs_body. eapply PA_program_if_false; [reflexivity | | ].
  - destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 0).
  - eapply PA_program_if_false; [reflexivity | | ].
    + destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 1).
    + eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | ].
        { destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 2). }
        { destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 7). }
      * eapply PA_program_if_true; [reflexivity | | ].
        { assert (EQ : Nat.max (Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (Nat.b2n (tag =? 8)) = 1) by now destruct KIND as [-> | [-> | [-> | [-> | ->]]]].
          replace (Succ Zero) with (numeral (Nat.max (Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (Nat.b2n (tag =? 8)))) by now rewrite EQ.
          eapply PA_program_orb with (m := Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (m' := Nat.b2n (tag =? 8)); [reflexivity | | exact (TEST 8)].
          eapply PA_program_orb with (m := Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (m' := Nat.b2n (tag =? 6)); [reflexivity | | exact (TEST 6)].
          eapply PA_program_orb with (m := Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (m' := Nat.b2n (tag =? 5)); [reflexivity | | exact (TEST 5)].
          eapply PA_program_orb with (m := Nat.b2n (tag =? 3)) (m' := Nat.b2n (tag =? 4)); [reflexivity | exact (TEST 3) | exact (TEST 4)].
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := v) (t' := v'); [reflexivity | | | exact APP].
          - eapply PA_hist_child with (i := 0) (q' := c'); [exact CHILD | exact READ].
          - eapply PA_hist_child with (i := 1) (q' := c''); [exact CHILD' | exact READ'].
        }
Qed.

Lemma PA_fvs_body_all (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (x : trm L_arith) (c' : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral 9))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] x)
  (CHILD' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] v)
  (REMOVE : PA_context ps ⊢ program_at list_remove_program [x; v] out)
  : PA_context ps ⊢ program_at fvs_body_program [c; h] out.
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (field_test_program syntax_tag_program n) [c; h] (numeral (Nat.b2n (9 =? n)))).
  { intros n. eapply PA_field_test_numeral. eapply PA_syntax_tag. exact TAG. }
  unfold fvs_body_program, isPR2_fvs_body. eapply PA_program_if_false; [reflexivity | exact (TEST 0) | ].
  eapply PA_program_if_false; [reflexivity | exact (TEST 1) | ].
  eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | exact (TEST 2) | exact (TEST 7)].
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 8)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 6)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 5)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | exact (TEST 3) | exact (TEST 4)].
    + eapply PA_program_if_true; [reflexivity | exact (TEST 9) | ].
      eapply PA_program_compose2 with (PR_f := isPR2_lcode_remove) (t := x) (t' := v); [reflexivity | | | exact REMOVE].
      * eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Zero); [reflexivity | | | exact CHILD].
        { eapply PA_program_proj_value with (i := FZ). reflexivity. }
        { eapply PA_program_const_value with (c := 0). reflexivity. }
      * eapply PA_hist_child with (i := 1) (q' := c'); [exact CHILD' | exact READ].
Qed.

#[local] Opaque isPR2_fvs_body.

Theorem PA_code_fvs_unary (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith) (tag : nat)
  (KIND : tag = 2 \/ tag = 7)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [c'] c)
  (VALUE : PA_context ps ⊢ program_at code_fvs_program [c'] out)
  : PA_context ps ⊢ program_at code_fvs_program [c] out.
Proof.
  rewrite code_fvs_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_fvs_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_fvs_body_unary with (c' := c') (tag := tag); [exact KIND | | | ].
  - eapply PA_node1_tag. eapply proves_insert. exact NODE.
  - eapply PA_node1_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_fvs_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node1_bound. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- code_fvs_program_equation. exact VALUE.
Qed.

Theorem PA_code_fvs_binary (ps : list (frm L_arith)) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (out : trm L_arith) (tag : nat)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [c'; c''] c)
  (VALUE : PA_context ps ⊢ program_at code_fvs_program [c'] v)
  (VALUE' : PA_context ps ⊢ program_at code_fvs_program [c''] v')
  (APP : PA_context ps ⊢ program_at list_app_program [v; v'] out)
  : PA_context ps ⊢ program_at code_fvs_program [c] out.
Proof.
  rewrite code_fvs_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_fvs_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_fvs_body_binary with (c' := c') (c'' := c'') (v := v) (v' := v') (tag := tag); [exact KIND | | | | | | ].
  - eapply PA_node2_tag. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_fvs_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_first. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- code_fvs_program_equation. exact VALUE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_fvs_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- code_fvs_program_equation. exact VALUE'.
  - eapply proves_insert. exact APP.
Qed.

Theorem PA_code_fvs_all (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node2_program 9) [x; c'] c)
  (VALUE : PA_context ps ⊢ program_at code_fvs_program [c'] v)
  (REMOVE : PA_context ps ⊢ program_at list_remove_program [x; v] out)
  : PA_context ps ⊢ program_at code_fvs_program [c] out.
Proof.
  rewrite code_fvs_program_equation. eapply PA_program_total_case with (p := cov_history_program 0 (isPR_program isPR2_fvs_body)) (ins := [c]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_fvs_body_all with (x := x) (c' := c') (v := v).
  - eapply PA_node2_tag. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR2_fvs_body) (ins := []); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. exact NODE.
    + eapply proves_insert. rewrite <- code_fvs_program_equation. exact VALUE.
  - eapply proves_insert. exact REMOVE.
Qed.

Lemma PA_code_fvs_zero (ps : list (frm L_arith))
  : PA_context ps ⊢ program_at code_fvs_program [numeral (node 1 [])] Zero.
Proof.
  assert (VALUE : code_fvs (node 1 []) = 0).
  { rewrite code_fvs_node. reflexivity. }
  eapply PA_program_numeral with (p := code_fvs_program) (xs := VCons 0 (node 1 []) VNil) (m := 0).
  rewrite <- VALUE. unfold code_fvs_program. eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Theorem PA_numeral_code_fvs (ps : list (frm L_arith)) (n : trm L_arith) (c : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [n] c)
  : PA_context ps ⊢ program_at code_fvs_program [c] Zero.
Proof.
  eapply PA_numeral_code_property with (n := n) (m := 0); [eapply PA_code_fvs_zero | | exact NUMERAL].
  intros ps' c' c'' NODE VALUE. eapply PA_code_fvs_unary with (c' := c') (tag := 2); [now left | exact NODE | exact VALUE].
Qed.

#[local] Opaque isPR1_code_fvs.

Lemma PA_code_last_ivar_intro (ps : list (frm L_arith)) (c : trm L_arith) (v : trm L_arith) (out : trm L_arith)
  (FVS : PA_context ps ⊢ program_at code_fvs_program [c] v)
  (MAX : PA_context ps ⊢ program_at list_max_program [v] out)
  : PA_context ps ⊢ program_at code_last_ivar_program [c] out.
Proof.
  unfold code_last_ivar_program, isPR1_code_last_ivar.
  eapply PA_program_compose1 with (PR_f := isPR1_lcode_max) (t := v); [reflexivity | | exact MAX].
  eapply PA_program_compose1 with (PR_f := isPR1_code_fvs) (t := c); [reflexivity | | exact FVS].
  eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_list_app_encode (ps : list (frm L_arith)) (xs : list nat) (xs' : list nat)
  : PA_context ps ⊢ program_at list_app_program [numeral (encode_list id xs); numeral (encode_list id xs')] (numeral (encode_list id (xs ++ xs'))).
Proof.
  eapply PA_program_numeral with (p := list_app_program) (xs := VCons 1 (encode_list id xs) (VCons 0 (encode_list id xs') VNil)) (m := encode_list id (xs ++ xs')).
  unfold list_app_program. eapply fromPrimRec_good. rewrite <- lcode_app_encode. eapply isPR_program_spec.
Qed.

Lemma PA_list_remove_encode (ps : list (frm L_arith)) (x : ivar) (xs : list ivar)
  : PA_context ps ⊢ program_at list_remove_program [numeral x; numeral (encode_list id xs)] (numeral (encode_list id (remove ivar_hasEqDec x xs))).
Proof.
  eapply PA_program_numeral with (p := list_remove_program) (xs := VCons 1 x (VCons 0 (encode_list id xs) VNil)) (m := encode_list id (remove ivar_hasEqDec x xs)).
  unfold list_remove_program. eapply fromPrimRec_good. rewrite <- lcode_remove_encode with (eq_dec := ivar_hasEqDec). eapply isPR_program_spec.
Qed.

Lemma PA_code_fvs_trm (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ program_at code_fvs_program [numeral (code_trm t)] (numeral (encode_list id (fvs_trm t))).
Proof.
  eapply PA_program_numeral with (p := code_fvs_program) (xs := VCons 0 (code_trm t) VNil) (m := encode_list id (fvs_trm t)).
  unfold code_fvs_program. eapply fromPrimRec_good. rewrite <- code_fvs_trm. eapply isPR_program_spec.
Qed.

Section SUBSTITUTION_FVS.

Context (n : nat).
Context (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))).
Context (FVS : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c -> PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id (fvs_trm (s' x))))).

Fixpoint PA_code_subst_trm_fvs (t : trm L_arith) {struct t}
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins c -> PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id (fvs_trm (subst_trm s' t))))
with PA_code_subst_trms_fvs (m : nat) (ts : trms L_arith m) {struct ts}
  : trms_all (fun t : trm L_arith => forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n s t PR))) ins c -> PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id (fvs_trm (subst_trm s' t))))) ts.
Proof.
  - destruct t as [x | f ts | a]; intros ps ins c LEN CODE.
    + rewrite subst_trm_Var'. eapply FVS with (x := x); [exact LEN | exact CODE].
    + pose proof (PA_code_subst_trms_fvs _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t EQ]. subst ts. simpl trms_all in IHts. destruct IHts as [IH _].
        fold (Succ t). rewrite subst_trm_Succ, fvs_trm_Succ.
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t PR)) (ins := ins); [exact LEN | ]. intros c'.
        eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [c']); [reflexivity | ]. intros c''.
        eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_code_subst_trm n s (Succ t) PR))) (ins := ins) (c' := c''); [exact LEN | | | ].
        { do 2 eapply proves_insert. exact CODE. }
        { eapply PA_code_subst_succ_intro with (c := c'); [exact LEN | | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp. }
        { eapply PA_code_fvs_unary with (c' := c') (tag := 2); [now left | eapply proves_insert_hyp | ]. eapply IH; [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        fold (Plus t t'). rewrite subst_trm_Plus, fvs_trm_Plus.
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t PR)) (ins := ins); [exact LEN | ]. intros c'.
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t' PR)) (ins := ins); [exact LEN | ]. intros c''.
        eapply PA_program_total_case with (p := isPR_program (isPR2_node2 3)) (ins := [c'; c'']); [reflexivity | ]. intros c'''.
        eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_code_subst_trm n s (Plus t t') PR))) (ins := ins) (c' := c'''); [exact LEN | | | ].
        { do 3 eapply proves_insert. exact CODE. }
        { eapply PA_code_subst_plus_intro with (c := c') (c' := c''); [exact LEN | | | eapply proves_insert_hyp].
          - do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply proves_insert. eapply proves_insert_hyp.
        }
        { eapply PA_code_fvs_binary with (tag := 3) (c' := c') (c'' := c'') (v := numeral (encode_list id (fvs_trm (subst_trm s' t)))) (v' := numeral (encode_list id (fvs_trm (subst_trm s' t')))); [now left | eapply proves_insert_hyp | | | eapply PA_list_app_encode].
          - eapply IH; [exact LEN | ]. do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply IH'; [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp.
        }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        fold (Mult t t'). rewrite subst_trm_Mult, fvs_trm_Mult.
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t PR)) (ins := ins); [exact LEN | ]. intros c'.
        eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t' PR)) (ins := ins); [exact LEN | ]. intros c''.
        eapply PA_program_total_case with (p := isPR_program (isPR2_node2 4)) (ins := [c'; c'']); [reflexivity | ]. intros c'''.
        eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_code_subst_trm n s (Mult t t') PR))) (ins := ins) (c' := c'''); [exact LEN | | | ].
        { do 3 eapply proves_insert. exact CODE. }
        { eapply PA_code_subst_mult_intro with (c := c') (c' := c''); [exact LEN | | | eapply proves_insert_hyp].
          - do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply proves_insert. eapply proves_insert_hyp.
        }
        { eapply PA_code_fvs_binary with (tag := 4) (c' := c') (c'' := c'') (v := numeral (encode_list id (fvs_trm (subst_trm s' t)))) (v' := numeral (encode_list id (fvs_trm (subst_trm s' t')))); [auto | eapply proves_insert_hyp | | | eapply PA_list_app_encode].
          - eapply IH; [exact LEN | ]. do 2 eapply proves_insert. eapply proves_insert_hyp.
          - eapply IH'; [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp.
        }
    + destruct a. rewrite subst_trm_Con, fvs_trm_Con.
      eapply PA_program_result_check with (p := const_program n (node 1 [])) (ins := ins) (c' := numeral (node 1 [])); [exact LEN | exact CODE | | eapply PA_code_fvs_zero].
      eapply PA_program_const_value. exact LEN.
  - destruct ts as [ | m t ts]; simpl trms_all.
    + exact I.
    + split; [eapply PA_code_subst_trm_fvs | eapply PA_code_subst_trms_fvs].
Qed.

End SUBSTITUTION_FVS.

Lemma PA_code_subst_frm_fvs (n : nat) (p : frm L_arith) (s : Vector.t nat n -> subst L_arith) (s' : subst L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x))) (SAME : forall xs : Vector.t nat n, forall x : ivar, last_ivar_trm (s xs x) = last_ivar_trm (s' x))
  (FVS : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c -> PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id (fvs_trm (s' x)))))
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_frm n s s' p PR SAME))) ins c -> PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id (fvs_frm (subst_frm s' p)))).
Proof.
  revert s s' PR SAME FVS. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros s s' PR SAME FVS ps ins c LEN CODE.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. fold (Lt t t'). rewrite subst_frm_Lt, fvs_frm_Lt.
    eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t PR)) (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_program_total_case with (p := isPR_program (isPR_code_subst_trm n s t' PR)) (ins := ins); [exact LEN | ]. intros c''.
    eapply PA_program_total_case with (p := isPR_program (isPR2_node2 5)) (ins := [c'; c'']); [reflexivity | ]. intros c'''.
    eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_code_subst_frm n s s' (Lt t t') PR SAME))) (ins := ins) (c' := c'''); [exact LEN | | | ].
    + do 3 eapply proves_insert. exact CODE.
    + eapply PA_code_subst_lt_intro with (c := c') (c' := c''); [exact LEN | | | eapply proves_insert_hyp].
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_code_fvs_binary with (tag := 5) (c' := c') (c'' := c'') (v := numeral (encode_list id (fvs_trm (subst_trm s' t)))) (v' := numeral (encode_list id (fvs_trm (subst_trm s' t')))); [auto | eapply proves_insert_hyp | | | eapply PA_list_app_encode].
      * eapply PA_code_subst_trm_fvs with (FVS := FVS); [exact LEN | ]. do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_code_subst_trm_fvs with (FVS := FVS); [exact LEN | ]. eapply proves_insert. eapply proves_insert_hyp.
  - rewrite subst_frm_Eqn. cbn [isPR_code_subst_frm] in CODE.
    eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' c'' CODE' CODE'' NODE.
    eapply PA_code_fvs_binary with (tag := 6) (c' := c') (c'' := c'') (v := numeral (encode_list id (fvs_trm (subst_trm s' t)))) (v' := numeral (encode_list id (fvs_trm (subst_trm s' t')))); [auto | exact NODE | | | eapply PA_list_app_encode].
    + eapply PA_code_subst_trm_fvs with (FVS := FVS); [exact LEN | exact CODE'].
    + eapply PA_code_subst_trm_fvs with (FVS := FVS); [exact LEN | exact CODE''].
  - rewrite subst_frm_Neg. cbn [isPR_code_subst_frm] in CODE.
    eapply PA_program_compose1_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' CODE' NODE.
    eapply PA_code_fvs_unary with (c' := c') (tag := 7); [now right | exact NODE | ]. eapply IH; [exact FVS | exact LEN | exact CODE'].
  - rewrite subst_frm_Imp. cbn [isPR_code_subst_frm] in CODE.
    eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' c'' CODE' CODE'' NODE.
    eapply PA_code_fvs_binary with (tag := 8) (c' := c') (c'' := c'') (v := numeral (encode_list id (fvs_frm (subst_frm s' p)))) (v' := numeral (encode_list id (fvs_frm (subst_frm s' p')))); [auto | exact NODE | | | eapply PA_list_app_encode].
    + eapply IH; [exact FVS | exact LEN | exact CODE'].
    + eapply IH'; [exact FVS | exact LEN | exact CODE''].
  - rewrite subst_frm_All. cbn [isPR_code_subst_frm] in CODE. rewrite isPR_program_ext in CODE.
    eapply PA_program_compose2_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS y c' BINDER CODE' NODE.
    eapply PA_code_fvs_all with (x := y) (c' := c') (v := numeral (encode_list id (fvs_frm (subst_frm (cons_subst x (Var_trm (chi_frm s' (All_frm x p))) s') p)))); [exact NODE | | ].
    + eapply IH; [ | exact LEN | exact CODE'].
      intros ps'' ins' z c'' LEN' VALUE. cbv beta in VALUE. unfold isPR_bound_subst in VALUE. destruct (Nat.eq_dec z x) as [EQ | NE].
      * subst z. cbn [eq_rec_r eq_rec eq_rect eq_sym] in VALUE. rewrite isPR_program_ext in VALUE. rewrite cons_subst_same.
        eapply PA_program_result_check with (p := const_program n (code_trm (Var_trm (chi_frm s' (All_frm x p))))) (ins := ins') (c' := numeral (code_trm (Var_trm (chi_frm s' (All_frm x p))))); [exact LEN' | exact VALUE | | eapply PA_code_fvs_trm].
        eapply PA_program_const_value. exact LEN'.
      * rewrite isPR_program_ext in VALUE. rewrite cons_subst_other by exact NE. eapply FVS; [exact LEN' | exact VALUE].
    + eapply program_binary_transport with (t := numeral (chi_frm s' (All_frm x p))) (u := numeral (encode_list id (fvs_frm (subst_frm (cons_subst x (Var_trm (chi_frm s' (All_frm x p))) s') p)))); [ | eapply EquationI | eapply PA_list_remove_encode].
      eapply ImplicationE with (A := program_at (const_program n (chi_frm s' (All_frm x p))) ins y); [ | exact BINDER].
      eapply ImplicationE with (A := program_at (const_program n (chi_frm s' (All_frm x p))) ins (numeral (chi_frm s' (All_frm x p)))).
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_functional. exact LEN.
      * eapply PA_program_const_value. exact LEN.
Qed.

#[local] Opaque isPR1_code_last_ivar isPR2_sigma_lookup.

Lemma code_chi_map_factory
  : isPR 2 (fun xs : Vector.t nat 2 => code_last_ivar (sigma_lookup (V.head (V.tail xs)) (V.head xs))).
Proof.
  eapply isPR1_compose with (f := code_last_ivar); [exact isPR1_code_last_ivar | ].
  eapply isPR2_compose with (f := sigma_lookup); [exact isPR2_sigma_lookup | eapply isPR_tail_head | eapply isPR_head].
Defined.

Definition code_chi_map_program : MuRec 2 :=
  fromPrimRec (isPR_program (isPR_lcode_map (fun z : nat => fun xs : Vector.t nat 1 => code_last_ivar (sigma_lookup (V.head xs) z)) code_chi_map_factory)).

Definition succ_seed_program : MuRec 1 :=
  fromPrimRec (isPR_program isPR1_succ_seed).

Lemma code_chi_program_equation
  : code_chi_program = MR_compose (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_compose (MRs_cons (MR_proj (FS FZ)) MRs_nil) code_fvs_program) (MRs_cons (MR_proj FZ) MRs_nil)) code_chi_map_program) MRs_nil) list_max_program) MRs_nil) succ_seed_program.
Proof.
  unfold code_chi_program, isPR2_code_chi, code_chi_map_program, code_chi_map_factory, code_fvs_program, list_max_program, succ_seed_program.
  destruct isPR1_code_fvs, isPR1_code_last_ivar, isPR2_sigma_lookup, isPR1_lcode_max, isPR1_succ_seed. reflexivity.
Qed.

Lemma PA_code_chi_intro (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (m : trm L_arith) (out : trm L_arith)
  (FVS : PA_context ps ⊢ program_at code_fvs_program [c] v)
  (MAP : PA_context ps ⊢ program_at code_chi_map_program [v; sigma] v')
  (MAX : PA_context ps ⊢ program_at list_max_program [v'] m)
  (SEED : PA_context ps ⊢ program_at succ_seed_program [m] out)
  : PA_context ps ⊢ program_at code_chi_program [sigma; c] out.
Proof.
  rewrite code_chi_program_equation. eapply PA_program_compose_intro with (mids := [m]); [reflexivity | reflexivity | | exact SEED].
  eapply ConjunctionI; [ | eapply EquationI].
  eapply PA_program_compose_intro with (mids := [v']); [reflexivity | reflexivity | | exact MAX].
  eapply ConjunctionI; [ | eapply EquationI].
  eapply PA_program_compose_intro with (mids := [v; sigma]); [reflexivity | reflexivity | | exact MAP].
  eapply ConjunctionI.
  - eapply PA_program_compose_intro with (mids := [c]); [reflexivity | reflexivity | | exact FVS].
    eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_code_chi_map_entry (ps : list (frm L_arith)) (sigma : trm L_arith) (x : trm L_arith) (r : trm L_arith) (m : trm L_arith)
  (LOOKUP : PA_context ps ⊢ program_at sigma_lookup_program [sigma; x] r)
  (LAST : PA_context ps ⊢ program_at code_last_ivar_program [r] m)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program code_chi_map_factory)) [x; sigma] m.
Proof.
  unfold code_chi_map_factory. eapply PA_program_compose1 with (PR_f := isPR1_code_last_ivar) (t := r); [reflexivity | | exact LAST].
  eapply PA_program_compose2 with (PR_f := isPR2_sigma_lookup) (t := sigma) (t' := x); [reflexivity | | | exact LOOKUP].
  - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_code_chi_fvs (ps : list (frm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (xs : list ivar) (f : ivar -> nat)
  (FVS : PA_context ps ⊢ program_at code_fvs_program [c] (numeral (encode_list id xs)))
  (VALUE : forall x : ivar, In x xs -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program code_chi_map_factory)) [numeral x; sigma] (numeral (f x)))
  : PA_context ps ⊢ program_at code_chi_program [sigma; c] (numeral (Name.succ_seed (maxs (map f xs)))).
Proof.
  eapply PA_code_chi_intro with (v := numeral (encode_list id xs)) (v' := numeral (encode_list id (map f xs))) (m := numeral (maxs (map f xs))); [exact FVS | | | ].
  - eapply PA_list_map_encode with (ins := [sigma]); [reflexivity | exact VALUE].
  - eapply PA_program_numeral with (p := list_max_program) (xs := VCons 0 (encode_list id (map f xs)) VNil) (m := maxs (map f xs)).
    unfold list_max_program. eapply fromPrimRec_good. rewrite <- lcode_max_encode. eapply isPR_program_spec.
  - eapply PA_program_numeral with (p := succ_seed_program) (xs := VCons 0 (maxs (map f xs)) VNil) (m := Name.succ_seed (maxs (map f xs))).
    eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Definition free_body_program : MuRec 3 :=
  fromPrimRec (isPR_program isPR3_free_body).

Definition code_free_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_code_is_free).

Lemma code_free_program_equation
  : code_free_program = MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj FZ) MRs_nil)) (cov_program 1 (isPR_program isPR3_free_body)).
Proof.
  unfold code_free_program, isPR2_code_is_free, isPR2_swap, isPR2_compose. rewrite isPR_program_ext.
  unfold isPR2_cov_rec1. repeat rewrite isPR_program_ext.
  unfold cov_program, cov_history_program, isPR_cov_rec. destruct isPR3_free_body. reflexivity.
Qed.

Lemma PA_code_free_intro (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (out : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at (cov_program 1 (isPR_program isPR3_free_body)) [c; x] out)
  : PA_context ps ⊢ program_at code_free_program [x; c] out.
Proof.
  rewrite code_free_program_equation. eapply PA_program_compose_intro with (mids := [c; x]); [reflexivity | reflexivity | | exact VALUE].
  eapply ConjunctionI.
  - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Lemma PA_code_free_case (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (out : trm L_arith)
  (VALUE : PA_context ps ⊢ program_at code_free_program [x; c] out)
  : PA_context ps ⊢ program_at (cov_program 1 (isPR_program isPR3_free_body)) [c; x] out.
Proof.
  rewrite code_free_program_equation in VALUE.
  eapply PA_program_compose_case with (PROVE := VALUE); [reflexivity | ]. intros ps' EXTENDS mids LEN INPUTS RESULT.
  destruct mids as [ | c' [ | x' mids]]; simpl in LEN; try discriminate LEN. destruct mids; [ | discriminate LEN].
  eapply program_binary_transport with (t := c') (u := x'); [ | | exact RESULT].
  - eapply BiconditionalE1.
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := FS FZ) (ins := [x; c]). reflexivity.
    + eapply ConjunctionE1. exact INPUTS.
  - eapply BiconditionalE1.
    + eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := FZ) (ins := [x; c]). reflexivity.
    + eapply ConjunctionE1. eapply ConjunctionE2. exact INPUTS.
Qed.

Lemma PA_free_body_var (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (x : trm L_arith) (x' : trm L_arith) (out : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] Zero)
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] x')
  (TEST : PA_context ps ⊢ program_at eqb_program [x'; x] out)
  : PA_context ps ⊢ program_at free_body_program [c; h; x] out.
Proof.
  unfold free_body_program, isPR3_free_body. eapply PA_program_if_true; [reflexivity | | ].
  - eapply PA_field_test_numeral_at with (p := syntax_tag_program) (n := 0) (m := 0); [reflexivity | ]. eapply PA_syntax_tag. exact TAG.
  - unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := x') (t' := x); [reflexivity | | | exact TEST].
    + eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Zero); [reflexivity | | | exact CHILD].
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_const_value with (c := 0). reflexivity.
    + eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
Qed.

Lemma PA_free_body_zero (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (x : trm L_arith)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (Succ Zero))
  : PA_context ps ⊢ program_at free_body_program [c; h; x] Zero.
Proof.
  unfold free_body_program, isPR3_free_body. eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_field_test_numeral_at with (p := syntax_tag_program) (n := 0) (m := 1); [reflexivity | ]. eapply PA_syntax_tag. exact TAG.
  - eapply PA_program_if_true; [reflexivity | | ].
    + eapply PA_field_test_numeral_at with (p := syntax_tag_program) (n := 1) (m := 1); [reflexivity | ]. eapply PA_syntax_tag. exact TAG.
    + eapply PA_program_const_value with (c := 0). reflexivity.
Qed.

Lemma PA_free_body_read (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (x : trm L_arith) (c' : trm L_arith) (out : trm L_arith) (i : nat)
  (CHILD : PA_context ps ⊢ program_at child_program [c; numeral i] c')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] out)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR3_compose 3 hist_get (fun xs : Vector.t nat 3 => xs !! FS FZ) (fun xs : Vector.t nat 3 => xs !! FZ) (fun xs : Vector.t nat 3 => child (xs !! FZ) i) isPR3_hist_get (isPR_proj 3 (FS FZ)) (isPR_proj 3 FZ) (isPR2_compose 3 child (fun xs : Vector.t nat 3 => xs !! FZ) (fun _ : Vector.t nat 3 => i) isPR2_child (isPR_proj 3 FZ) (isPR_const 3 i))))) [c; h; x] out.
Proof.
  eapply PA_program_compose3 with (PR_f := isPR3_hist_get) (t := h) (t' := c) (t'' := c'); [reflexivity | | | | exact READ].
  - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
  - eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := numeral i); [reflexivity | | | exact CHILD].
    + eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_const_value with (c := i). reflexivity.
Qed.

Lemma PA_free_body_unary (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (x : trm L_arith) (c' : trm L_arith) (out : trm L_arith) (tag : nat)
  (KIND : tag = 2 \/ tag = 7)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] out)
  : PA_context ps ⊢ program_at free_body_program [c; h; x] out.
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (field_test_program_at 2 syntax_tag_program n) [c; h; x] (numeral (Nat.b2n (tag =? n)))).
  { intros n. eapply PA_field_test_numeral_at; [reflexivity | ]. eapply PA_syntax_tag. exact TAG. }
  unfold free_body_program, isPR3_free_body. eapply PA_program_if_false; [reflexivity | | ].
  - destruct KIND as [-> | ->]; exact (TEST 0).
  - eapply PA_program_if_false; [reflexivity | | ].
    + destruct KIND as [-> | ->]; exact (TEST 1).
    + eapply PA_program_if_true; [reflexivity | | ].
      * assert (EQ : Nat.max (Nat.b2n (tag =? 2)) (Nat.b2n (tag =? 7)) = 1) by now destruct KIND as [-> | ->].
        replace (Succ Zero) with (numeral (Nat.max (Nat.b2n (tag =? 2)) (Nat.b2n (tag =? 7)))) by now rewrite EQ.
        eapply PA_program_orb with (m := Nat.b2n (tag =? 2)) (m' := Nat.b2n (tag =? 7)); [reflexivity | exact (TEST 2) | exact (TEST 7)].
      * eapply PA_free_body_read with (i := 0) (c' := c'); [exact CHILD | exact READ].
Qed.

Lemma PA_free_body_binary (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (x : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (out : trm L_arith) (tag : nat)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral tag))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] c')
  (CHILD' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c'')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] v)
  (READ' : PA_context ps ⊢ program_at hist_get_program [h; c; c''] v')
  (MAX : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR2_max)) [v; v'] out)
  : PA_context ps ⊢ program_at free_body_program [c; h; x] out.
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (field_test_program_at 2 syntax_tag_program n) [c; h; x] (numeral (Nat.b2n (tag =? n)))).
  { intros n. eapply PA_field_test_numeral_at; [reflexivity | ]. eapply PA_syntax_tag. exact TAG. }
  unfold free_body_program, isPR3_free_body. eapply PA_program_if_false; [reflexivity | | ].
  - destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 0).
  - eapply PA_program_if_false; [reflexivity | | ].
    + destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 1).
    + eapply PA_program_if_false; [reflexivity | | ].
      * eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | ].
        { destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 2). }
        { destruct KIND as [-> | [-> | [-> | [-> | ->]]]]; exact (TEST 7). }
      * eapply PA_program_if_true; [reflexivity | | ].
        { assert (EQ : Nat.max (Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (Nat.b2n (tag =? 8)) = 1) by now destruct KIND as [-> | [-> | [-> | [-> | ->]]]].
          replace (Succ Zero) with (numeral (Nat.max (Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (Nat.b2n (tag =? 8)))) by now rewrite EQ.
          eapply PA_program_orb with (m := Nat.max (Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (Nat.b2n (tag =? 6))) (m' := Nat.b2n (tag =? 8)); [reflexivity | | exact (TEST 8)].
          eapply PA_program_orb with (m := Nat.max (Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (Nat.b2n (tag =? 5))) (m' := Nat.b2n (tag =? 6)); [reflexivity | | exact (TEST 6)].
          eapply PA_program_orb with (m := Nat.max (Nat.b2n (tag =? 3)) (Nat.b2n (tag =? 4))) (m' := Nat.b2n (tag =? 5)); [reflexivity | | exact (TEST 5)].
          eapply PA_program_orb with (m := Nat.b2n (tag =? 3)) (m' := Nat.b2n (tag =? 4)); [reflexivity | exact (TEST 3) | exact (TEST 4)].
        }
        { eapply PA_program_compose2 with (PR_f := isPR2_max) (t := v) (t' := v'); [reflexivity | | | exact MAX].
          - eapply PA_free_body_read with (i := 0) (c' := c'); [exact CHILD | exact READ].
          - eapply PA_free_body_read with (i := 1) (c' := c''); [exact CHILD' | exact READ'].
        }
Qed.

Lemma PA_free_body_all (ps : list (frm L_arith)) (c : trm L_arith) (h : trm L_arith) (x : trm L_arith) (x' : trm L_arith) (c' : trm L_arith) (v : trm L_arith) (out : trm L_arith) (m : nat)
  (TAG : PA_context ps ⊢ program_at tag_program [c] (numeral 9))
  (CHILD : PA_context ps ⊢ program_at child_program [c; Zero] x')
  (CHILD' : PA_context ps ⊢ program_at child_program [c; Succ Zero] c')
  (READ : PA_context ps ⊢ program_at hist_get_program [h; c; c'] v)
  (EQUAL : PA_context ps ⊢ program_at eqb_program [x; x'] (numeral m))
  (MUL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR2_mul)) [v; numeral (1 - m)] out)
  : PA_context ps ⊢ program_at free_body_program [c; h; x] out.
Proof.
  assert (TEST : forall n : nat, PA_context ps ⊢ program_at (field_test_program_at 2 syntax_tag_program n) [c; h; x] (numeral (Nat.b2n (9 =? n)))).
  { intros n. eapply PA_field_test_numeral_at; [reflexivity | ]. eapply PA_syntax_tag. exact TAG. }
  unfold free_body_program, isPR3_free_body. eapply PA_program_if_false; [reflexivity | exact (TEST 0) | ].
  eapply PA_program_if_false; [reflexivity | exact (TEST 1) | ].
  eapply PA_program_if_false; [reflexivity | | ].
  - eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | exact (TEST 2) | exact (TEST 7)].
  - eapply PA_program_if_false; [reflexivity | | ].
    + eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 8)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 6)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | | exact (TEST 5)].
      eapply PA_program_orb with (m := 0) (m' := 0); [reflexivity | exact (TEST 3) | exact (TEST 4)].
    + eapply PA_program_if_true; [reflexivity | exact (TEST 9) | ].
      eapply PA_program_compose2 with (PR_f := isPR2_mul) (t := v) (t' := numeral (1 - m)); [reflexivity | | | exact MUL].
      * eapply PA_free_body_read with (i := 1) (c' := c'); [exact CHILD' | exact READ].
      * unfold isPR_negb. rewrite isPR_program_ext.
        eapply PA_program_compose2 with (PR_f := isPR2_sub) (t := Succ Zero) (t' := numeral m); [reflexivity | | | ].
        { eapply PA_program_const_value with (c := 1). reflexivity. }
        { unfold isPR_eqb. eapply PA_program_compose2 with (PR_f := isPR2_eqb) (t := x) (t' := x'); [reflexivity | | | exact EQUAL].
          - eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
          - eapply PA_program_compose2 with (PR_f := isPR2_child) (t := c) (t' := Zero); [reflexivity | | | exact CHILD].
            + eapply PA_program_proj_value with (i := FZ). reflexivity.
            + eapply PA_program_const_value with (c := 0). reflexivity.
        }
        { eapply PA_program_numeral with (p := fromPrimRec (isPR_program isPR2_sub)) (xs := VCons 1 1 (VCons 0 m VNil)) (m := 1 - m). eapply fromPrimRec_good. eapply isPR_program_spec. }
Qed.

Theorem PA_code_free_unary (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (out : trm L_arith) (tag : nat)
  (KIND : tag = 2 \/ tag = 7)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [c'] c)
  (VALUE : PA_context ps ⊢ program_at code_free_program [x; c'] out)
  : PA_context ps ⊢ program_at code_free_program [x; c] out.
Proof.
  eapply PA_code_free_intro. eapply PA_program_total_case with (p := cov_history_program 1 (isPR_program isPR3_free_body)) (ins := [c; x]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_free_body_unary with (c' := c') (tag := tag); [exact KIND | | | ].
  - eapply PA_node1_tag. eapply proves_insert. exact NODE.
  - eapply PA_node1_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR3_free_body) (ins := [x]); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node1_bound. eapply proves_insert. exact NODE.
    + eapply PA_code_free_case. eapply proves_insert. exact VALUE.
Qed.

Theorem PA_code_free_binary (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (out : trm L_arith) (tag : nat)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [c'; c''] c)
  (VALUE : PA_context ps ⊢ program_at code_free_program [x; c'] v)
  (VALUE' : PA_context ps ⊢ program_at code_free_program [x; c''] v')
  (MAX : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR2_max)) [v; v'] out)
  : PA_context ps ⊢ program_at code_free_program [x; c] out.
Proof.
  eapply PA_code_free_intro. eapply PA_program_total_case with (p := cov_history_program 1 (isPR_program isPR3_free_body)) (ins := [c; x]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_free_body_binary with (c' := c') (c'' := c'') (v := v) (v' := v') (tag := tag); [exact KIND | | | | | | ].
  - eapply PA_node2_tag. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR3_free_body) (ins := [x]); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_first. eapply proves_insert. exact NODE.
    + eapply PA_code_free_case. eapply proves_insert. exact VALUE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR3_free_body) (ins := [x]); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. exact NODE.
    + eapply PA_code_free_case. eapply proves_insert. exact VALUE'.
  - eapply proves_insert. exact MAX.
Qed.

Lemma PA_code_free_var (ps : list (frm L_arith)) (x : trm L_arith) (x' : trm L_arith) (c : trm L_arith) (out : trm L_arith)
  (NODE : PA_context ps ⊢ program_at (node1_program 0) [x'] c)
  (TEST : PA_context ps ⊢ program_at eqb_program [x'; x] out)
  : PA_context ps ⊢ program_at code_free_program [x; c] out.
Proof.
  eapply PA_code_free_intro. eapply PA_program_total_case with (p := cov_history_program 1 (isPR_program isPR3_free_body)) (ins := [c; x]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_free_body_var with (x' := x').
  - eapply PA_node1_tag with (tag := 0). eapply proves_insert. exact NODE.
  - eapply PA_node1_child_zero. eapply proves_insert. exact NODE.
  - eapply proves_insert. exact TEST.
Qed.

Lemma PA_code_free_zero (ps : list (frm L_arith)) (x : trm L_arith)
  : PA_context ps ⊢ program_at code_free_program [x; numeral (node 1 [])] Zero.
Proof.
  eapply PA_code_free_intro. eapply PA_program_total_case with (p := cov_history_program 1 (isPR_program isPR3_free_body)) (ins := [numeral (node 1 []); x]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_free_body_zero. eapply PA_program_numeral with (p := tag_program) (xs := VCons 0 (node 1 []) VNil) (m := 1). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Theorem PA_code_free_all (ps : list (frm L_arith)) (x : trm L_arith) (x' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (v : trm L_arith) (out : trm L_arith) (m : nat)
  (NODE : PA_context ps ⊢ program_at (node2_program 9) [x'; c'] c)
  (VALUE : PA_context ps ⊢ program_at code_free_program [x; c'] v)
  (EQUAL : PA_context ps ⊢ program_at eqb_program [x; x'] (numeral m))
  (MUL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR2_mul)) [v; numeral (1 - m)] out)
  : PA_context ps ⊢ program_at code_free_program [x; c] out.
Proof.
  eapply PA_code_free_intro. eapply PA_program_total_case with (p := cov_history_program 1 (isPR_program isPR3_free_body)) (ins := [c; x]); [reflexivity | ]. intros h.
  eapply PA_cov_intro with (h := h); [reflexivity | eapply proves_insert_hyp | ].
  eapply PA_free_body_all with (x' := x') (c' := c') (v := v) (m := m).
  - eapply PA_node2_tag. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_zero. eapply proves_insert. exact NODE.
  - eapply PA_node2_child_one. eapply proves_insert. exact NODE.
  - eapply PA_cov_history_lookup with (p := isPR_program isPR3_free_body) (ins := [x]); [reflexivity | eapply proves_insert_hyp | | ].
    + eapply PA_node2_bound_second. eapply proves_insert. exact NODE.
    + eapply PA_code_free_case. eapply proves_insert. exact VALUE.
  - eapply proves_insert. exact EQUAL.
  - eapply proves_insert. exact MUL.
Qed.

Lemma PA_code_free_binary_numerals (ps : list (frm L_arith)) (x : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (m : nat) (m' : nat) (tag : nat)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [c'; c''] c)
  (VALUE : PA_context ps ⊢ program_at code_free_program [x; c'] (numeral m))
  (VALUE' : PA_context ps ⊢ program_at code_free_program [x; c''] (numeral m'))
  : PA_context ps ⊢ program_at code_free_program [x; c] (numeral (Nat.max m m')).
Proof.
  eapply PA_code_free_binary with (v := numeral m) (v' := numeral m'); [exact KIND | exact NODE | exact VALUE | exact VALUE' | ].
  eapply PA_program_numeral with (p := fromPrimRec (isPR_program isPR2_max)) (xs := VCons 1 m (VCons 0 m' VNil)) (m := Nat.max m m'). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

(** The tested variable is an arithmetic term. Only the syntax tree is
    fixed; the freshness hypotheses are proofs inside PA_rec. *)
Fixpoint PA_code_free_trm_disjoint (t : trm L_arith) {struct t}
  : forall ps : list (frm L_arith), forall x : trm L_arith, (forall z : ivar, is_free_in_trm z t = true -> PA_context ps ⊢ Neg_frm (Eqn_frm (numeral z) x)) -> PA_context ps ⊢ program_at code_free_program [x; numeral (code_trm t)] Zero
with PA_code_free_trms_disjoint (m : nat) (ts : trms L_arith m) {struct ts}
  : trms_all (fun t : trm L_arith => forall ps : list (frm L_arith), forall x : trm L_arith, (forall z : ivar, is_free_in_trm z t = true -> PA_context ps ⊢ Neg_frm (Eqn_frm (numeral z) x)) -> PA_context ps ⊢ program_at code_free_program [x; numeral (code_trm t)] Zero) ts.
Proof.
  - destruct t as [y | f ts | a]; intros ps x FRESH.
    + eapply PA_code_free_var with (x' := numeral y).
      * eapply PA_program_numeral with (p := node1_program 0) (xs := VCons 0 y VNil) (m := code_trm (Var_trm y)). eapply fromPrimRec_good. eapply isPR_program_spec.
      * eapply PA_program_eqb_false. eapply FRESH. rewrite is_free_in_trm_Var, Nat.eqb_refl. reflexivity.
    + pose proof (PA_code_free_trms_disjoint _ ts) as IH. destruct f.
      * pose proof (trms1_inv ts) as (t & EQ). subst ts. simpl trms_all in IH. destruct IH as [IH _].
        eapply PA_code_free_unary with (tag := 2) (c' := numeral (code_trm t)); [now left | | ].
        { eapply PA_program_numeral with (p := node1_program 2) (xs := VCons 0 (code_trm t) VNil) (m := code_trm (Succ t)). eapply fromPrimRec_good. eapply isPR_program_spec. }
        { eapply IH. intros z FREE. eapply FRESH. change ((is_free_in_trm z t || false) = true). now rewrite FREE. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IH. destruct IH as (IH & IH' & _).
        eapply PA_code_free_binary_numerals with (tag := 3) (m := 0) (m' := 0) (c' := numeral (code_trm t)) (c'' := numeral (code_trm t')); [tauto | | | ].
        { eapply PA_program_numeral with (p := node2_program 3) (xs := VCons 1 (code_trm t) (VCons 0 (code_trm t') VNil)) (m := code_trm (Plus t t')). eapply fromPrimRec_good. eapply isPR_program_spec. }
        { eapply IH. intros z FREE. eapply FRESH. change ((is_free_in_trm z t || (is_free_in_trm z t' || false)) = true). now rewrite FREE. }
        { eapply IH'. intros z FREE. eapply FRESH. change ((is_free_in_trm z t || (is_free_in_trm z t' || false)) = true). now rewrite FREE, orb_true_r. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IH. destruct IH as (IH & IH' & _).
        eapply PA_code_free_binary_numerals with (tag := 4) (m := 0) (m' := 0) (c' := numeral (code_trm t)) (c'' := numeral (code_trm t')); [tauto | | | ].
        { eapply PA_program_numeral with (p := node2_program 4) (xs := VCons 1 (code_trm t) (VCons 0 (code_trm t') VNil)) (m := code_trm (Mult t t')). eapply fromPrimRec_good. eapply isPR_program_spec. }
        { eapply IH. intros z FREE. eapply FRESH. change ((is_free_in_trm z t || (is_free_in_trm z t' || false)) = true). now rewrite FREE. }
        { eapply IH'. intros z FREE. eapply FRESH. change ((is_free_in_trm z t || (is_free_in_trm z t' || false)) = true). now rewrite FREE, orb_true_r. }
    + destruct a. eapply PA_code_free_zero.
  - destruct ts as [ | m t ts]; simpl trms_all; [exact I | ]. split; [eapply PA_code_free_trm_disjoint | eapply PA_code_free_trms_disjoint].
Qed.

Lemma PA_code_free_frm_disjoint (p : frm L_arith) (ps : list (frm L_arith)) (x : trm L_arith)
  (FRESH : forall z : ivar, is_free_in_frm z p = true -> PA_context ps ⊢ Neg_frm (Eqn_frm (numeral z) x))
  : PA_context ps ⊢ program_at code_free_program [x; numeral (code_frm p)] Zero.
Proof.
  revert ps x FRESH. induction p as [R ts | t t' | p IH | p IH p' IH' | y p IH]; intros ps x FRESH.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts.
    eapply PA_code_free_binary_numerals with (tag := 5) (m := 0) (m' := 0) (c' := numeral (code_trm t)) (c'' := numeral (code_trm t')); [tauto | | | ].
    + eapply PA_program_numeral with (p := node2_program 5) (xs := VCons 1 (code_trm t) (VCons 0 (code_trm t') VNil)) (m := code_frm (Lt t t')). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply PA_code_free_trm_disjoint. intros z FREE. eapply FRESH. change ((is_free_in_trm z t || (is_free_in_trm z t' || false)) = true). now rewrite FREE.
    + eapply PA_code_free_trm_disjoint. intros z FREE. eapply FRESH. change ((is_free_in_trm z t || (is_free_in_trm z t' || false)) = true). now rewrite FREE, orb_true_r.
  - eapply PA_code_free_binary_numerals with (tag := 6) (m := 0) (m' := 0) (c' := numeral (code_trm t)) (c'' := numeral (code_trm t')); [tauto | | | ].
    + eapply PA_program_numeral with (p := node2_program 6) (xs := VCons 1 (code_trm t) (VCons 0 (code_trm t') VNil)) (m := code_frm (Eqn_frm t t')). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply PA_code_free_trm_disjoint. intros z FREE. eapply FRESH. rewrite is_free_in_frm_unfold, FREE. reflexivity.
    + eapply PA_code_free_trm_disjoint. intros z FREE. eapply FRESH. rewrite is_free_in_frm_unfold, FREE, orb_true_r. reflexivity.
  - eapply PA_code_free_unary with (tag := 7) (c' := numeral (code_frm p)); [now right | | ].
    + eapply PA_program_numeral with (p := node1_program 7) (xs := VCons 0 (code_frm p) VNil) (m := code_frm (Neg_frm p)). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply IH. intros z FREE. eapply FRESH. rewrite is_free_in_frm_unfold. exact FREE.
  - eapply PA_code_free_binary_numerals with (tag := 8) (m := 0) (m' := 0) (c' := numeral (code_frm p)) (c'' := numeral (code_frm p')); [tauto | | | ].
    + eapply PA_program_numeral with (p := node2_program 8) (xs := VCons 1 (code_frm p) (VCons 0 (code_frm p') VNil)) (m := code_frm (Imp_frm p p')). eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply IH. intros z FREE. eapply FRESH. rewrite is_free_in_frm_unfold, FREE. reflexivity.
    + eapply IH'. intros z FREE. eapply FRESH. rewrite is_free_in_frm_unfold, FREE, orb_true_r. reflexivity.
  - assert (NODE : PA_context ps ⊢ program_at (node2_program 9) [numeral y; numeral (code_frm p)] (numeral (code_frm (All_frm y p)))).
    { eapply PA_program_numeral with (p := node2_program 9) (xs := VCons 1 y (VCons 0 (code_frm p) VNil)) (m := code_frm (All_frm y p)). eapply fromPrimRec_good. eapply isPR_program_spec. }
    eapply DisjunctionE with (A := Eqn_frm (numeral y) x) (B := Neg_frm (Eqn_frm (numeral y) x)).
    + eapply extend_proves; [ | eapply Law_of_Excluded_Middle]. intros p' [].
    + change (PA_context (Eqn_frm (numeral y) x :: ps) ⊢ program_at code_free_program [x; numeral (code_frm (All_frm y p))] Zero).
      eapply PA_program_total_case with (p := isPR_program isPR2_code_is_free) (ins := [x; numeral (code_frm p)]); [reflexivity | ]. intros v.
      eapply PA_code_free_all with (x' := numeral y) (c' := numeral (code_frm p)) (v := v) (m := 1).
      * do 2 eapply proves_insert. exact NODE.
      * eapply proves_insert_hyp.
      * eapply PA_program_eqb_true. eapply proves_symmetry. eapply proves_insert. eapply proves_insert_hyp.
      * eapply program_at_output with (out := Mult v Zero); [reflexivity | | eapply PA_program_mul_value]. eapply extend_proves; [eapply PA_context_extends | eapply PA_from_Q]. eapply Q5_inst.
    + change (PA_context (Neg_frm (Eqn_frm (numeral y) x) :: ps) ⊢ program_at code_free_program [x; numeral (code_frm (All_frm y p))] Zero).
      eapply PA_code_free_all with (x' := numeral y) (c' := numeral (code_frm p)) (v := Zero) (m := 0).
      * eapply proves_insert. exact NODE.
      * eapply IH. intros z FREE. destruct (Nat.eq_dec z y) as [EQ | NE].
        { subst z. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply FRESH. rewrite is_free_in_frm_unfold, FREE. rewrite andb_true_l, negb_true_iff, Nat.eqb_neq. congruence. }
      * eapply PA_program_eqb_false. eapply NegationI. eapply ContradictionI with (A := Eqn_frm (numeral y) x).
        { eapply proves_symmetry. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert_hyp. }
      * eapply PA_program_numeral with (xs := VCons 1 0 (VCons 0 1 VNil)) (m := 0). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Corollary PA_code_free_closed (ps : list (frm L_arith)) (p : frm L_arith) (x : trm L_arith)
  (CLOSED : forall z : ivar, is_free_in_frm z p = false)
  : PA_context ps ⊢ program_at code_free_program [x; numeral (code_frm p)] Zero.
Proof.
  eapply PA_code_free_frm_disjoint. intros z FREE. rewrite CLOSED in FREE. discriminate FREE.
Qed.
