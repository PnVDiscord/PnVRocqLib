Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.MuRec.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith2.
Require Import PnV.Godel.PeanoSyntaxChecking.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoProofRules.
Require Import PnV.Godel.PeanoSubstitutionChecking.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.

(** The code generators below are functions on numbers. Their correctness
    witnesses retain actual typed Hilbert proofs with hypotheses from Q.
    No witness is extracted from a proposition to define a generator. *)
Variant Qproof_code (q : nat) (p : frm L_arith) : Prop :=
| Qproof_code_intro (ps : list (frm L_arith)) (pf : proof ps p)
  (AXIOMS : forall h : frm L_arith, In h ps -> In h Q_frms)
  (CODE : code_proof (fun _ : frm L_arith => 0) pf = q).

Lemma Qproof_code_typed (ps : list (frm L_arith)) (p : frm L_arith) (pf : proof ps p)
  (AXIOMS : forall h : frm L_arith, In h ps -> In h Q_frms)
  : Qproof_code (code_proof (fun _ : frm L_arith => 0) pf) p.
Proof.
  econs; [exact AXIOMS | reflexivity].
Qed.

Lemma Qproof_code_empty (p : frm L_arith) (pf : proof [] p)
  : Qproof_code (code_proof (fun _ : frm L_arith => 0) pf) p.
Proof.
  eapply Qproof_code_typed. intros h [].
Qed.

Lemma Qproof_code_axiom (p : frm L_arith)
  (AXIOM : In p Q_frms)
  : Qproof_code (node 0 [code_frm p; 0]) p.
Proof.
  eapply Qproof_code_typed with (pf := AXM p). intros h [<- | IN]; [exact AXIOM | contradiction IN].
Qed.

Lemma Qproof_code_mp (q : nat) (q' : nat) (p : frm L_arith) (p' : frm L_arith)
  (PROOF : Qproof_code q (Imp_frm p p'))
  (PROOF' : Qproof_code q' p)
  : Qproof_code (mp_code q q') p'.
Proof.
  destruct PROOF as [ps pf AXIOMS CODE], PROOF' as [ps' pf' AXIOMS' CODE'].
  eapply Qproof_code_intro with (pf := MP ps ps' p p' pf pf').
  - intros h IN. rewrite in_app_iff in IN. destruct IN as [IN | IN]; [eapply AXIOMS | eapply AXIOMS']; exact IN.
  - simpl code_proof. rewrite CODE, CODE'. reflexivity.
Qed.

Definition FA1_code (x : ivar) (p : frm L_arith) (t : trm L_arith) : nat :=
  code_proof (fun _ : frm L_arith => 0) (FA1 p x t).

Definition AllE_code (x : ivar) (p : frm L_arith) (t : trm L_arith) : nat -> nat :=
  mp_code (FA1_code x p t).

Definition specialize_code (x : ivar) (p : frm L_arith) (t : trm L_arith) (q : nat) : nat :=
  AllE_code x p t (node 2 [q; x]).

Lemma Qproof_code_AllE (q : nat) (x : ivar) (p : frm L_arith) (t : trm L_arith)
  (PROOF : Qproof_code q (All_frm x p))
  : Qproof_code (AllE_code x p t q) (subst_frm (one_subst x t) p).
Proof.
  unfold AllE_code. eapply Qproof_code_mp; [ | exact PROOF]. eapply Qproof_code_empty.
Qed.

Corollary isPR_node (n : nat) (tag : nat) (cs : Vector.t nat n -> list nat)
  (PR : isPR n (fun xs : Vector.t nat n => encode_list id (cs xs)))
  : isPR n (fun xs : Vector.t nat n => node tag (cs xs)).
Proof.
  unfold node. eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | eapply isPR_const | exact PR].
Defined.

Lemma isPR_numeral_FA1_code (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat)
  (PR : isPR n f)
  : isPR n (fun xs : Vector.t nat n => FA1_code x p (numeral (f xs))).
Proof.
  unfold FA1_code. simpl code_proof. eapply isPR_node.
  eapply isPR_encode_cons; [eapply isPR_const | ]. eapply isPR_encode_cons; [eapply isPR_const | ].
  eapply isPR_encode_cons.
  - eapply isPR_code_numeral. exact PR.
  - eapply isPR_encode_cons.
    + eapply isPR_numeral_subst_code. exact PR.
    + eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_numeral_FA1_trace. exact PR.
Defined.

Lemma isPR_numeral_AllE_code (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (q : Vector.t nat n -> nat)
  (PR : isPR n f)
  (PR_q : isPR n q)
  : isPR n (fun xs : Vector.t nat n => AllE_code x p (numeral (f xs)) (q xs)).
Proof.
  unfold AllE_code, mp_code. eapply isPR_node. eapply isPR_encode_cons.
  - eapply isPR_numeral_FA1_code. exact PR.
  - eapply isPR_encode_cons; [exact PR_q | eapply isPR_const].
Defined.

Lemma isPR_numeral_specialize_code (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (q : Vector.t nat n -> nat)
  (PR : isPR n f)
  (PR_q : isPR n q)
  : isPR n (fun xs : Vector.t nat n => specialize_code x p (numeral (f xs)) (q xs)).
Proof.
  unfold specialize_code. eapply isPR_numeral_AllE_code; [exact PR | ].
  eapply isPR_node. eapply isPR_encode_cons; [exact PR_q | ]. eapply isPR_encode_cons; eapply isPR_const.
Defined.

Definition numeral_refl_code (n : nat) : nat :=
  specialize_code 0 (Eqn_frm (Var_trm 0) (Var_trm 0)) (numeral n) (node 9 []).

Corollary isPR1_numeral_refl_code
  : isPR1 numeral_refl_code.
Proof.
  unfold isPR1, numeral_refl_code. eapply isPR_numeral_specialize_code; [eapply isPR_proj | eapply isPR_const].
Defined.

Definition numeral_add_zero_code (n : nat) : nat :=
  AllE_code 0 (Eqn_frm (Plus (Var_trm 0) Zero) (Var_trm 0)) (numeral n) (node 0 [code_frm Q3_frm; 0]).

Corollary isPR1_numeral_add_zero_code
  : isPR1 numeral_add_zero_code.
Proof.
  unfold isPR1, numeral_add_zero_code. eapply isPR_numeral_AllE_code; [eapply isPR_proj | eapply isPR_const].
Defined.

Definition numeral_mul_zero_code (n : nat) : nat :=
  AllE_code 0 (Eqn_frm (Mult (Var_trm 0) Zero) Zero) (numeral n) (node 0 [code_frm Q5_frm; 0]).

Corollary isPR1_numeral_mul_zero_code
  : isPR1 numeral_mul_zero_code.
Proof.
  unfold isPR1, numeral_mul_zero_code. eapply isPR_numeral_AllE_code; [eapply isPR_proj | eapply isPR_const].
Defined.

Definition numeral_succ_not_zero_code (n : nat) : nat :=
  AllE_code 0 (Neg_frm (Eqn_frm (Succ (Var_trm 0)) Zero)) (numeral n) (node 0 [code_frm Q1_frm; 0]).

Corollary isPR1_numeral_succ_not_zero_code
  : isPR1 numeral_succ_not_zero_code.
Proof.
  unfold isPR1, numeral_succ_not_zero_code. eapply isPR_numeral_AllE_code; [eapply isPR_proj | eapply isPR_const].
Defined.

Definition numeral_not_lt_zero_code (n : nat) : nat :=
  AllE_code 0 (Neg_frm (Lt (Var_trm 0) Zero)) (numeral n) (node 0 [code_frm Q7_frm; 0]).

Corollary isPR1_numeral_not_lt_zero_code
  : isPR1 numeral_not_lt_zero_code.
Proof.
  unfold isPR1, numeral_not_lt_zero_code. eapply isPR_numeral_AllE_code; [eapply isPR_proj | eapply isPR_const].
Defined.

(** A later specialization traverses the numerals inserted by earlier
    specializations. This is the existing trace algorithm on numerals. *)
Definition numeral_trace_code (n : nat) (sigma : nat) : nat :=
  encode_list id (trm_trace nil_subst sigma (numeral n)).

Lemma trm_trace_numeral (s : subst L_arith) (sigma : nat) (n : nat)
  : trm_trace s sigma (numeral n) = trm_trace nil_subst sigma (numeral n).
Proof.
  induction n as [ | n IH]; [reflexivity | ]. change (trm_trace s sigma (Succ (numeral n)) = trm_trace nil_subst sigma (Succ (numeral n))).
  repeat rewrite trm_trace_Succ. repeat rewrite subst_trm_numeral with (n := S n). rewrite IH. reflexivity.
Qed.

Corollary numeral_trace_code_zero (sigma : nat)
  : numeral_trace_code 0 sigma = lcode_cons (trace_entry sigma (code_trm Zero) (code_trm Zero)) 0.
Proof.
  reflexivity.
Qed.

Lemma numeral_trace_code_succ (n : nat) (sigma : nat)
  : numeral_trace_code (S n) sigma = lcode_cons (trace_entry sigma (numeral_code (S n)) (numeral_code (S n))) (numeral_trace_code n sigma).
Proof.
  unfold numeral_trace_code. change (numeral (S n)) with (Succ (numeral n)).
  rewrite trm_trace_Succ, encode_list_cons. repeat rewrite numeral_code_spec. rewrite subst_trm_numeral with (n := S n). reflexivity.
Qed.

Lemma isPR_trace_entry_dynamic (n : nat) (sigma : Vector.t nat n -> nat) (c : Vector.t nat n -> nat) (c' : Vector.t nat n -> nat)
  (PR_sigma : isPR n sigma)
  (PR : isPR n c)
  (PR' : isPR n c')
  : isPR n (fun xs : Vector.t nat n => trace_entry (sigma xs) (c xs) (c' xs)).
Proof.
  unfold trace_entry. eapply isPR2_compose with (f := cpInv); [exact isPR2_cpInv | exact PR_sigma | ].
  eapply isPR2_compose with (f := cpInv); [exact isPR2_cpInv | exact PR | exact PR'].
Defined.

Lemma isPR2_numeral_trace_code
  : isPR2 numeral_trace_code.
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun xs : Vector.t nat 2 => primRec2 (fun sigma : nat => lcode_cons (trace_entry sigma (code_trm Zero) (code_trm Zero)) 0) (fun n : nat => fun acc : nat => fun sigma : nat => lcode_cons (trace_entry sigma (numeral_code (S n)) (numeral_code (S n))) acc) (xs !! FZ) (xs !! FS FZ)).
  - eapply isPR2_primRec.
    + unfold isPR1. eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | | eapply isPR_const].
      eapply isPR_trace_entry_dynamic; [eapply isPR_proj | eapply isPR_const | eapply isPR_const].
    + unfold isPR3. eapply isPR2_compose with (f := lcode_cons); [exact isPR2_lcode_cons | | eapply isPR_proj].
      eapply isPR_trace_entry_dynamic; [eapply isPR_proj | | ].
      * eapply isPR1_compose with (f := numeral_code); [exact isPR1_numeral_code | ]. eapply isPR1_compose with (f := S); [exact isPR1_succ | eapply isPR_proj].
      * eapply isPR1_compose with (f := numeral_code); [exact isPR1_numeral_code | ]. eapply isPR1_compose with (f := S); [exact isPR1_succ | eapply isPR_proj].
  - intros xs. induction (xs !! FZ) as [ | n IH]; simpl in *.
    + symmetry. eapply numeral_trace_code_zero.
    + rewrite IH. symmetry. eapply numeral_trace_code_succ.
Defined.

Fixpoint quantifier_free (p : frm L_arith) : bool :=
  match p with
  | Rel_frm _ _ => true
  | Eqn_frm _ _ => true
  | Neg_frm p => quantifier_free p
  | Imp_frm p p' => quantifier_free p && quantifier_free p'
  | All_frm _ _ => false
  end.

Lemma quantifier_free_subst_nil (p : frm L_arith)
  (QFREE : quantifier_free p = true)
  : subst_frm nil_subst p = p.
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; simpl in QFREE.
  - rewrite subst_frm_unfold. simpl. f_equal. eapply subst_nil_trms. intros z FREE. reflexivity.
  - rewrite subst_frm_Eqn. f_equal; eapply subst_nil_trm; intros z FREE; reflexivity.
  - rewrite subst_frm_Neg. f_equal. eapply IH. exact QFREE.
  - rewrite andb_true_iff in QFREE. destruct QFREE as [QFREE QFREE']. rewrite subst_frm_Imp. f_equal; [eapply IH | eapply IH']; assumption.
  - discriminate QFREE.
Qed.

Corollary quantifier_free_imp_l (p : frm L_arith) (p' : frm L_arith)
  (QFREE : quantifier_free (Imp_frm p p') = true)
  : quantifier_free p = true.
Proof.
  simpl in QFREE. rewrite andb_true_iff in QFREE. tauto.
Qed.

Corollary quantifier_free_imp_r (p : frm L_arith) (p' : frm L_arith)
  (QFREE : quantifier_free (Imp_frm p p') = true)
  : quantifier_free p' = true.
Proof.
  simpl in QFREE. rewrite andb_true_iff in QFREE. tauto.
Qed.

Fixpoint isPR_quantifier_free_subst (n : nat) (r : Vector.t nat n -> subst L_arith) (p : frm L_arith) (QFREE : quantifier_free p = true) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) {struct p}
  : isPR n (fun xs : Vector.t nat n => code_frm (subst_frm (r xs) p)).
Proof.
  destruct p as [R ts | t t' | p | p p' | x p].
  - change (isPR n (fun xs : Vector.t nat n => node 5 (code_trms (subst_trms (r xs) ts)))).
    eapply isPR_node. eapply isPR_code_subst_trms. exact PR.
  - change (isPR n (fun xs : Vector.t nat n => node 6 [code_trm (subst_trm (r xs) t); code_trm (subst_trm (r xs) t')])).
    eapply isPR_node. eapply isPR_encode_cons.
    + eapply isPR_code_subst_trm. exact PR.
    + eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_code_subst_trm. exact PR.
  - change (isPR n (fun xs : Vector.t nat n => node 7 [code_frm (subst_frm (r xs) p)])).
    eapply isPR_node. eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_quantifier_free_subst; [exact QFREE | exact PR].
  - change (isPR n (fun xs : Vector.t nat n => node 8 [code_frm (subst_frm (r xs) p); code_frm (subst_frm (r xs) p')])).
    eapply isPR_node. eapply isPR_encode_cons.
    + eapply isPR_quantifier_free_subst; [ | exact PR]. eapply quantifier_free_imp_l. exact QFREE.
    + eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_quantifier_free_subst; [ | exact PR]. eapply quantifier_free_imp_r. exact QFREE.
  - discriminate QFREE.
Defined.

Fixpoint isPR_substituted_trm_trace (n : nat) (r : Vector.t nat n -> subst L_arith) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (t : trm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) (r xs x)))) (TRACE : forall x : ivar, isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (r xs x)))) (PR_sigma : isPR n sigma) {struct t}
  : isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (subst_trm (r xs) t)))
with isPR_substituted_trms_trace (n : nat) (r : Vector.t nat n -> subst L_arith) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (m : nat) (ts : trms L_arith m) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) (r xs x)))) (TRACE : forall x : ivar, isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (r xs x)))) (PR_sigma : isPR n sigma) {struct ts}
  : isPR n (fun xs : Vector.t nat n => encode_list id (trms_trace (s xs) (sigma xs) (subst_trms (r xs) ts))).
Proof.
  - destruct t as [x | f ts | c].
    + eapply isPR_ext; [exact (TRACE x) | ]. intros xs. rewrite subst_trm_Var. reflexivity.
    + eapply isPR_ext with (f := fun xs : Vector.t nat n => encode_list id (trace_entry (sigma xs) (code_trm (subst_trm (r xs) (Fun_trm f ts))) (code_trm (subst_trm (subst_compose (r xs) (s xs)) (Fun_trm f ts))) :: trms_trace (s xs) (sigma xs) (subst_trms (r xs) ts))).
      * eapply isPR_encode_cons.
        { eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ]; eapply isPR_code_subst_trm; [exact PR | exact PR']. }
        { eapply isPR_substituted_trms_trace; [exact PR | exact PR' | exact TRACE | exact PR_sigma]. }
      * intros xs. rewrite subst_compose_trm_spec. rewrite subst_trm_Fun. reflexivity.
    + eapply isPR_ext with (f := fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (Con_trm c))).
      * eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_trace_entry_dynamic; [exact PR_sigma | eapply isPR_const | ].
        eapply isPR_ext with (f := fun _ : Vector.t nat n => code_trm (Con_trm c)); [eapply isPR_const | ]. intros xs. rewrite subst_trm_Con. reflexivity.
      * intros xs. rewrite subst_trm_Con. reflexivity.
  - destruct ts as [ | m t ts].
    + change (isPR n (fun _ : Vector.t nat n => 0)). eapply isPR_const.
    + eapply isPR_ext with (f := fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (subst_trm (r xs) t) ++ trms_trace (s xs) (sigma xs) (subst_trms (r xs) ts))).
      * eapply isPR_encode_app.
        { eapply isPR_substituted_trm_trace; [exact PR | exact PR' | exact TRACE | exact PR_sigma]. }
        { eapply isPR_substituted_trms_trace; [exact PR | exact PR' | exact TRACE | exact PR_sigma]. }
      * intros xs. rewrite subst_trms_S. reflexivity.
Defined.

Lemma isPR_substituted_frm_result (n : nat) (r : Vector.t nat n -> subst L_arith) (s : Vector.t nat n -> subst L_arith) (p : frm L_arith)
  (QFREE : quantifier_free p = true)
  (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) (r xs x))))
  : isPR n (fun xs : Vector.t nat n => code_frm (subst_frm (s xs) (subst_frm (r xs) p))).
Proof.
  eapply isPR_ext; [exact (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => subst_compose (r xs) (s xs)) p QFREE PR) | ].
  intros xs. cbn beta. rewrite subst_compose_frm_spec. reflexivity.
Defined.

Fixpoint isPR_substituted_frm_trace (n : nat) (r : Vector.t nat n -> subst L_arith) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (p : frm L_arith) (QFREE : quantifier_free p = true) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) (r xs x)))) (TRACE : forall x : ivar, isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (r xs x)))) (PR_sigma : isPR n sigma) {struct p}
  : isPR n (fun xs : Vector.t nat n => encode_list id (frm_trace (s xs) (sigma xs) (subst_frm (r xs) p))).
Proof.
  destruct p as [R ts | t t' | p | p p' | x p].
  - eapply isPR_encode_cons.
    + eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
      * exact (isPR_quantifier_free_subst n r (Rel_frm R ts) eq_refl PR).
      * exact (isPR_substituted_frm_result n r s (Rel_frm R ts) eq_refl PR').
    + eapply isPR_substituted_trms_trace; [exact PR | exact PR' | exact TRACE | exact PR_sigma].
  - eapply isPR_encode_cons.
    + eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
      * exact (isPR_quantifier_free_subst n r (Eqn_frm t t') eq_refl PR).
      * exact (isPR_substituted_frm_result n r s (Eqn_frm t t') eq_refl PR').
    + eapply isPR_encode_app; eapply isPR_substituted_trm_trace; [exact PR | exact PR' | exact TRACE | exact PR_sigma | exact PR | exact PR' | exact TRACE | exact PR_sigma].
  - eapply isPR_encode_cons.
    + eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
      * exact (isPR_quantifier_free_subst n r (Neg_frm p) QFREE PR).
      * exact (isPR_substituted_frm_result n r s (Neg_frm p) QFREE PR').
    + eapply isPR_substituted_frm_trace; [exact QFREE | exact PR | exact PR' | exact TRACE | exact PR_sigma].
  - eapply isPR_encode_cons.
    + eapply isPR_trace_entry_dynamic; [exact PR_sigma | | ].
      * exact (isPR_quantifier_free_subst n r (Imp_frm p p') QFREE PR).
      * exact (isPR_substituted_frm_result n r s (Imp_frm p p') QFREE PR').
    + eapply isPR_encode_app.
      * eapply isPR_substituted_frm_trace; [ | exact PR | exact PR' | exact TRACE | exact PR_sigma]. eapply quantifier_free_imp_l. exact QFREE.
      * eapply isPR_substituted_frm_trace; [ | exact PR | exact PR' | exact TRACE | exact PR_sigma]. eapply quantifier_free_imp_r. exact QFREE.
  - discriminate QFREE.
Defined.

Lemma isPR_quoted_variable_after (n : nat) (env : Vector.t nat n -> ivar -> nat) (s : Vector.t nat n -> subst L_arith) (x : ivar)
  (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x'))
  : isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) (numeral_subst (env xs) x))).
Proof.
  eapply isPR_ext; [exact (isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x)) | ].
  intros xs. unfold numeral_subst. rewrite subst_trm_numeral. reflexivity.
Defined.

Lemma isPR_quoted_variable_trace (n : nat) (env : Vector.t nat n -> ivar -> nat) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (x : ivar)
  (PR : forall x' : ivar, isPR n (fun xs : Vector.t nat n => env xs x'))
  (PR_sigma : isPR n sigma)
  : isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (numeral_subst (env xs) x))).
Proof.
  eapply isPR_ext with (f := fun xs : Vector.t nat n => numeral_trace_code (env xs x) (sigma xs)).
  - eapply isPR2_compose with (f := numeral_trace_code); [exact isPR2_numeral_trace_code | exact (PR x) | exact PR_sigma].
  - intros xs. unfold numeral_trace_code, numeral_subst. rewrite trm_trace_numeral with (s := s xs). reflexivity.
Defined.

Lemma isPR_quoted_trm_trace (n : nat) (env : Vector.t nat n -> ivar -> nat) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (t : trm L_arith)
  (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x))
  (PR_sigma : isPR n sigma)
  : isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (subst_trm (numeral_subst (env xs)) t))).
Proof.
  eapply isPR_substituted_trm_trace.
  - intros x. eapply isPR_code_numeral. exact (PR x).
  - intros x. eapply isPR_quoted_variable_after. exact PR.
  - intros x. eapply isPR_quoted_variable_trace; [exact PR | exact PR_sigma].
  - exact PR_sigma.
Defined.

Definition partial_subst (k : nat) (s : subst L_arith) : subst L_arith :=
  fun x : ivar => if x <? k then s x else Var_trm x.

Fixpoint instantiate_code (k : nat) (p : frm L_arith) (s : subst L_arith) (q : nat) : nat :=
  match k with
  | 0 => q
  | S k => specialize_code k (subst_frm (partial_subst k s) p) (s k) (instantiate_code k p s q)
  end.

Lemma partial_subst_succ (k : nat) (s : subst L_arith) (p : frm L_arith)
  (CLOSED : forall x : ivar, forall r : subst L_arith, subst_trm r (s x) = s x)
  : subst_frm (one_subst k (s k)) (subst_frm (partial_subst k s) p) = subst_frm (partial_subst (S k) s) p.
Proof.
  rewrite <- subst_compose_frm_spec. eapply equiv_subst_in_frm_implies_subst_frm_same. intros x FREE.
  unfold subst_compose, partial_subst. destruct (x <? k) eqn: LT.
  - rewrite Nat.ltb_lt in LT. assert (LT' : (x <? S k) = true).
    { rewrite Nat.ltb_lt. lia. }
    rewrite LT'. eapply CLOSED.
  - rewrite Nat.ltb_ge in LT. rewrite subst_trm_Var. destruct (Nat.eq_dec x k) as [EQ | NE].
    + subst x. rewrite one_subst_same. assert (LT' : (k <? S k) = true).
      { rewrite Nat.ltb_lt. lia. }
      rewrite LT'. reflexivity.
    + assert (LT' : (x <? S k) = false).
      { rewrite Nat.ltb_ge. lia. }
      rewrite LT'. unfold one_subst. rewrite cons_subst_other by exact NE. reflexivity.
Qed.

Corollary isPR_partial_subst (n : nat) (k : nat) (s : Vector.t nat n -> subst L_arith) (x : ivar)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs z)))
  : isPR n (fun xs : Vector.t nat n => code_trm (partial_subst k (s xs) x)).
Proof.
  unfold partial_subst. destruct (x <? k); [exact (PR x) | eapply isPR_const].
Defined.

Lemma isPR_partial_subst_after (n : nat) (k : nat) (s : Vector.t nat n -> subst L_arith) (x : ivar)
  (CLOSED : forall xs : Vector.t nat n, forall z : ivar, forall r : subst L_arith, subst_trm r (s xs z) = s xs z)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs z)))
  : isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (one_subst k (s xs k)) (partial_subst k (s xs) x))).
Proof.
  unfold partial_subst. destruct (x <? k).
  - eapply isPR_ext; [exact (PR x) | ]. intros xs. rewrite CLOSED. reflexivity.
  - eapply isPR_ext; [exact (isPR_one_subst_trm n k (fun xs : Vector.t nat n => s xs k) x (PR k)) | ]. intros xs. rewrite subst_trm_Var. reflexivity.
Defined.

Lemma isPR_partial_subst_trace (n : nat) (k : nat) (s : Vector.t nat n -> subst L_arith) (x : ivar)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs z)))
  (TRACE : forall z : ivar, forall r : Vector.t nat n -> subst L_arith, forall sigma : Vector.t nat n -> nat, isPR n sigma -> isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (r xs) (sigma xs) (s xs z))))
  : isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (one_subst k (s xs k)) (one_sigma k (s xs k)) (partial_subst k (s xs) x))).
Proof.
  unfold partial_subst. destruct (x <? k).
  - eapply TRACE. eapply isPR_one_sigma. exact (PR k).
  - eapply isPR_trm_trace.
    + intros z. eapply isPR_one_subst_trm. exact (PR k).
    + eapply isPR_one_sigma. exact (PR k).
Defined.

Lemma isPR_FA1_partial_code (n : nat) (k : nat) (p : frm L_arith) (s : Vector.t nat n -> subst L_arith)
  (QFREE : quantifier_free p = true)
  (CLOSED : forall xs : Vector.t nat n, forall z : ivar, forall r : subst L_arith, subst_trm r (s xs z) = s xs z)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs z)))
  (TRACE : forall z : ivar, forall r : Vector.t nat n -> subst L_arith, forall sigma : Vector.t nat n -> nat, isPR n sigma -> isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (r xs) (sigma xs) (s xs z))))
  : isPR n (fun xs : Vector.t nat n => FA1_code k (subst_frm (partial_subst k (s xs)) p) (s xs k)).
Proof.
  unfold FA1_code. simpl code_proof. eapply isPR_node. eapply isPR_encode_cons.
  - eapply isPR_quantifier_free_subst; [exact QFREE | ]. intros z. eapply isPR_partial_subst. exact PR.
  - eapply isPR_encode_cons; [eapply isPR_const | ]. eapply isPR_encode_cons; [exact (PR k) | ]. eapply isPR_encode_cons.
    + eapply isPR_ext with (f := fun xs : Vector.t nat n => code_frm (subst_frm (partial_subst (S k) (s xs)) p)).
      * eapply isPR_quantifier_free_subst; [exact QFREE | ]. intros z. eapply isPR_partial_subst. exact PR.
      * intros xs. rewrite partial_subst_succ by exact (CLOSED xs). reflexivity.
    + eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_substituted_frm_trace.
      * exact QFREE.
      * intros z. eapply isPR_partial_subst. exact PR.
      * intros z. eapply isPR_partial_subst_after; [exact CLOSED | exact PR].
      * intros z. eapply isPR_partial_subst_trace; [exact PR | exact TRACE].
      * eapply isPR_one_sigma. exact (PR k).
Defined.

Fixpoint isPR_instantiate_code (n : nat) (k : nat) (p : frm L_arith) (s : Vector.t nat n -> subst L_arith) (q : Vector.t nat n -> nat) (QFREE : quantifier_free p = true) (CLOSED : forall xs : Vector.t nat n, forall z : ivar, forall r : subst L_arith, subst_trm r (s xs z) = s xs z) (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs z))) (TRACE : forall z : ivar, forall r : Vector.t nat n -> subst L_arith, forall sigma : Vector.t nat n -> nat, isPR n sigma -> isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (r xs) (sigma xs) (s xs z)))) (PR_q : isPR n q) {struct k}
  : isPR n (fun xs : Vector.t nat n => instantiate_code k p (s xs) (q xs)).
Proof.
  destruct k as [ | k]; simpl instantiate_code; [exact PR_q | ].
  unfold specialize_code, AllE_code, mp_code. eapply isPR_node. eapply isPR_encode_cons.
  - eapply isPR_FA1_partial_code; [exact QFREE | exact CLOSED | exact PR | exact TRACE].
  - eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_node. eapply isPR_encode_cons.
    + eapply isPR_instantiate_code; [exact QFREE | exact CLOSED | exact PR | exact TRACE | exact PR_q].
    + eapply isPR_encode_cons; eapply isPR_const.
Defined.

Definition quoted_family_instance_code (k : nat) (p : frm L_arith) (ts : ivar -> trm L_arith) (env : ivar -> ivar -> nat) : nat -> nat :=
  instantiate_code k p (fun z : ivar => subst_trm (numeral_subst (env z)) (ts z)).

Lemma isPR_quoted_family_instance_code (n : nat) (k : nat) (p : frm L_arith) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat) (q : Vector.t nat n -> nat)
  (QFREE : quantifier_free p = true)
  (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x))
  (PR_q : isPR n q)
  : isPR n (fun xs : Vector.t nat n => quoted_family_instance_code k p ts (env xs) (q xs)).
Proof.
  unfold quoted_family_instance_code. eapply isPR_instantiate_code.
  - exact QFREE.
  - intros xs z r. eapply subst_trm_numeral_subst.
  - intros z. eapply isPR_code_subst_trm. intros x. eapply isPR_code_numeral. exact (PR z x).
  - intros z r sigma PR_sigma. eapply isPR_quoted_trm_trace; [exact (PR z) | exact PR_sigma].
  - exact PR_q.
Defined.

Definition quoted_instance_code (k : nat) (p : frm L_arith) (ts : list (trm L_arith)) (env : ivar -> nat) : nat -> nat :=
  quoted_family_instance_code k p (fun z : ivar => nth z ts Zero) (fun _ : ivar => env).

Corollary isPR_quoted_instance_code (n : nat) (k : nat) (p : frm L_arith) (ts : list (trm L_arith)) (env : Vector.t nat n -> ivar -> nat) (q : Vector.t nat n -> nat)
  (QFREE : quantifier_free p = true)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  (PR_q : isPR n q)
  : isPR n (fun xs : Vector.t nat n => quoted_instance_code k p ts (env xs) (q xs)).
Proof.
  exact (isPR_quoted_family_instance_code n k p (fun z : ivar => nth z ts Zero) (fun xs : Vector.t nat n => fun _ : ivar => env xs) q QFREE (fun _ : ivar => PR) PR_q).
Defined.

Lemma one_subst_var_self (x : ivar) (z : ivar)
  : @one_subst L_arith x (Var_trm x) z = Var_trm z.
Proof.
  unfold one_subst, cons_subst, nil_subst. destruct (B.decide (z = x)) as [EQ | NE]; [now subst z | reflexivity].
Qed.

Lemma subst_frm_var_self (x : ivar) (p : frm L_arith)
  : subst_frm (one_subst x (Var_trm x)) p = subst_frm nil_subst p.
Proof.
  eapply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. eapply one_subst_var_self.
Qed.

(** Open a fixed two-variable universal axiom once. The fresh name is the
    one chosen by the existing substitution implementation. *)
Definition open2_code (x : ivar) (y : ivar) (p : frm L_arith) (q : nat) : nat :=
  let z := chi_frm nil_subst (All_frm y p) in AllE_code z (subst_frm (one_subst y (Var_trm z)) p) (Var_trm y) (AllE_code x (All_frm y p) (Var_trm x) q).

Lemma Qproof_code_open2 (x : ivar) (y : ivar) (p : frm L_arith) (q : nat)
  (QFREE : quantifier_free p = true)
  (PROOF : Qproof_code q (All_frm x (All_frm y p)))
  : Qproof_code (open2_code x y p q) p.
Proof.
  set (z := chi_frm nil_subst (All_frm y p)).
  assert (FIRST : Qproof_code (AllE_code x (All_frm y p) (Var_trm x) q) (All_frm z (subst_frm (one_subst y (Var_trm z)) p))).
  { replace (All_frm z (subst_frm (one_subst y (Var_trm z)) p)) with (subst_frm (one_subst x (Var_trm x)) (All_frm y p)).
    - eapply Qproof_code_AllE. exact PROOF.
    - rewrite subst_frm_var_self, subst_frm_All. reflexivity.
  }
  assert (RESTORE : subst_frm (one_subst z (Var_trm y)) (subst_frm (one_subst y (Var_trm z)) p) = p).
  { rewrite <- subst_compose_frm_spec. rewrite <- quantifier_free_subst_nil with (p := p) at 2 by exact QFREE.
    eapply equiv_subst_in_frm_implies_subst_frm_same. intros u FREE. unfold subst_compose.
    destruct (Nat.eq_dec u y) as [EQ | NE].
    - subst u. rewrite one_subst_same, subst_trm_Var, one_subst_same. reflexivity.
    - assert (FREE' : is_free_in_frm u (All_frm y p) = true).
      { rewrite is_free_in_frm_unfold, FREE. rewrite andb_true_l, negb_true_iff, Nat.eqb_neq. congruence. }
      pose proof (chi_frm_not_free nil_subst (All_frm y p) u FREE') as FRESH.
      assert (FRESH' : u <> z).
      { unfold z. change (is_free_in_trm (chi_frm nil_subst (All_frm y p)) (@Var_trm L_arith u) = false) in FRESH.
        rewrite is_free_in_trm_Var, Nat.eqb_neq in FRESH. congruence.
      }
      unfold one_subst. rewrite cons_subst_other with (y := y) by exact NE.
      change (cons_subst z (@Var_trm L_arith y) nil_subst u = nil_subst u).
      rewrite cons_subst_other by exact FRESH'. reflexivity.
  }
  pose proof (Qproof_code_AllE (AllE_code x (All_frm y p) (Var_trm x) q) z (subst_frm (one_subst y (Var_trm z)) p) (Var_trm y) FIRST) as SECOND.
  rewrite RESTORE in SECOND. exact SECOND.
Qed.

#[local] Opaque program_at.

(** Decode the exact factory already used by the numerical proof generator.
    Every computed field remains an arithmetic term in an extended context. *)
Lemma PA_numeral_FA1_fields (ps : list (frm L_arith)) (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (q : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_FA1_code n x p f PR))) ins q)
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall t : trm L_arith, forall c : trm L_arith, forall tr : trm L_arith, forall cs : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins t -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins c -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_FA1_trace n x p f PR))) ins tr -> list_code ps' [numeral (code_frm p); numeral x; t; c; tr] cs -> PA_context ps' ⊢ program_at list_cons_program [numeral 6; cs] q -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold isPR_numeral_FA1_code, isPR_node, isPR_encode_cons in CODE.
  eapply PA_program_compose_const_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS cs REST NODE.
  eapply PA_program_compose_const_case with (PROVE := REST); [exact LEN | ]. intros ps'' EXTENDS' cs' REST' CONS.
  eapply PA_program_compose_const_case with (PROVE := REST'); [exact LEN | ]. intros ps''' EXTENDS'' cs'' REST'' CONS'.
  eapply PA_program_compose2_case with (PROVE := REST''); [exact LEN | ]. intros ps'''' EXTENDS''' t cs''' NUMERAL REST''' CONS''.
  eapply PA_program_compose2_case with (PROVE := REST'''); [exact LEN | ]. intros ps''''' EXTENDS'''' c cs'''' VALUE REST'''' CONS'''.
  eapply PA_program_compose2_case with (PROVE := REST''''); [exact LEN | ]. intros ps'''''' EXTENDS''''' tr cs''''' TRACE NIL CONS''''.
  assert (LIFT : E.isSubsetOf (PA_context ps'''') (PA_context ps'''''')).
  { intros p' IN. eapply EXTENDS'''''. eapply EXTENDS''''. exact IN. }
  assert (LIFT' : E.isSubsetOf (PA_context ps''') (PA_context ps'''''')).
  { intros p' IN. eapply LIFT. eapply EXTENDS'''. exact IN. }
  assert (LIFT'' : E.isSubsetOf (PA_context ps'') (PA_context ps'''''')).
  { intros p' IN. eapply LIFT'. eapply EXTENDS''. exact IN. }
  assert (LIFT''' : E.isSubsetOf (PA_context ps') (PA_context ps'''''')).
  { intros p' IN. eapply LIFT''. eapply EXTENDS'. exact IN. }
  eapply CASE with (t := t) (c := c) (tr := tr) (cs := cs).
  - intros p' IN. eapply LIFT'''. eapply EXTENDS. exact IN.
  - eapply extend_proves; [exact LIFT | exact NUMERAL].
  - eapply extend_proves; [exact EXTENDS''''' | exact VALUE].
  - exact TRACE.
  - eapply list_code_cons with (c := cs').
    + eapply extend_proves; [exact LIFT'' | exact CONS].
    + eapply list_code_cons with (c := cs'').
      * eapply extend_proves; [exact LIFT' | exact CONS'].
      * eapply list_code_cons with (c := cs''').
        { eapply extend_proves; [exact LIFT | exact CONS'']. }
        eapply list_code_cons with (c := cs'''').
        { eapply extend_proves; [exact EXTENDS''''' | exact CONS''']. }
        eapply list_code_cons with (c := cs'''''); [exact CONS'''' | ]. eapply list_code_nil.
        eapply PA_program_const_result with (c := 0); [exact LEN | exact NIL].
  - eapply extend_proves; [exact LIFT''' | exact NODE].
Qed.

Theorem PA_numeral_FA1_code_proof (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (q : trm L_arith) (c : trm L_arith) (imp : trm L_arith) (r : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_FA1_code n x p f PR))) ins q)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins c)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [numeral (code_frm (All_frm x p)); c] imp)
  (RES : PA_context ps ⊢ program_at res_program [Zero; imp] r)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r.
Proof.
  eapply PA_numeral_FA1_fields with (CODE := CODE); [exact LEN | ]. intros ps' EXTENDS t c' tr cs NUMERAL VALUE' TRACE FIELDS NODE.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [numeral x; t]); [reflexivity | ]. intros e.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [e; Zero]); [reflexivity | ]. intros sigma.
  set (ps'' := program_at list_cons_program [e; Zero] sigma :: program_at pair_program [numeral x; t] e :: ps').
  assert (LIFT : E.isSubsetOf (PA_context ps') (PA_context ps'')).
  { intros p' IN. unfold ps''. simpl. do 2 (rewrite E.in_insert_iff; right). exact IN. }
  assert (LIFT' : E.isSubsetOf (PA_context ps) (PA_context ps'')).
  { intros p' IN. eapply LIFT. eapply EXTENDS. exact IN. }
  assert (FIELDS' : list_code ps'' [numeral (code_frm p); numeral x; t; c'; tr] cs).
  { eapply list_code_extends; [exact LIFT | exact FIELDS]. }
  assert (NODE' : PA_context ps'' ⊢ program_at list_cons_program [numeral 6; cs] q).
  { eapply extend_proves; [exact LIFT | exact NODE]. }
  eapply PA_proof_numeral_FA1 with (n := n) (x := x) (p := p) (f := f) (PR := PR) (ins := ins) (t := t) (c := c') (tr := tr) (e := e) (sigma := sigma) (all := numeral (code_frm (All_frm x p))); [exact LEN | | | | | | | | | | | | | | | ].
  - eapply extend_proves; [exact LIFT | exact NUMERAL].
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert_hyp.
  - eapply extend_proves; [exact LIFT | exact VALUE'].
  - eapply extend_proves; [exact LIFT | exact TRACE].
  - eapply PA_program_numeral with (xs := VCons 1 x (VCons 0 (code_frm p) VNil)).
    unfold node2_program. eapply fromPrimRec_good. eapply isPR_program_spec.
  - eapply program_binary_transport with (t := numeral (code_frm (All_frm x p))) (u := c); [eapply EquationI | | ].
    + eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins c').
      * eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins c).
        { eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN. }
        { eapply extend_proves; [exact LIFT' | exact VALUE]. }
      * eapply extend_proves; [exact LIFT | exact VALUE'].
    + eapply extend_proves; [exact LIFT' | exact IMP].
  - eapply PA_node_list_tag. exact NODE'.
  - eapply PA_node_list_arity with (xs := [numeral (code_frm p); numeral x; t; c'; tr]); [exact FIELDS' | exact NODE'].
  - eapply PA_node_list_child with (xs := [numeral (code_frm p); numeral x; t; c'; tr]) (i := 0); [exact FIELDS' | exact NODE' | ]. simpl. lia.
  - eapply PA_node_list_child with (xs := [numeral (code_frm p); numeral x; t; c'; tr]) (i := 1); [exact FIELDS' | exact NODE' | ]. simpl. lia.
  - eapply PA_node_list_child with (xs := [numeral (code_frm p); numeral x; t; c'; tr]) (i := 2); [exact FIELDS' | exact NODE' | ]. simpl. lia.
  - eapply PA_node_list_child with (xs := [numeral (code_frm p); numeral x; t; c'; tr]) (i := 3); [exact FIELDS' | exact NODE' | ]. simpl. lia.
  - eapply PA_node_list_child with (xs := [numeral (code_frm p); numeral x; t; c'; tr]) (i := 4); [exact FIELDS' | exact NODE' | ]. simpl. lia.
  - eapply extend_proves; [exact LIFT' | exact RES].
Qed.

Lemma PA_node_pair_factory_intro (ps : list (frm L_arith)) (n : nat) (tag : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins t)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins t')
  (NODE : PA_context ps ⊢ program_at (node2_program tag) [t; t'] c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_node n tag (fun xs : Vector.t nat n => [f xs; f' xs]) (isPR_encode_cons n f (fun xs : Vector.t nat n => [f' xs]) PR (isPR_encode_cons n f' (fun _ : Vector.t nat n => []) PR' (isPR_const n 0)))))) ins c.
Proof.
  eapply PA_node2_case with (NODE := NODE). intros d cs. unfold isPR_node, isPR_encode_cons.
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral tag) (t' := cs); [exact LEN | | | eapply proves_insert_hyp].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := t) (t' := d); [exact LEN | | | ].
    + do 3 eapply proves_insert. exact VALUE.
    + eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := t') (t' := Zero); [exact LEN | | | ].
      * do 3 eapply proves_insert. exact VALUE'.
      * eapply PA_program_const_value with (c := 0). exact LEN.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_node_pair_factory_case (ps : list (frm L_arith)) (n : nat) (tag : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (c : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_node n tag (fun xs : Vector.t nat n => [f xs; f' xs]) (isPR_encode_cons n f (fun xs : Vector.t nat n => [f' xs]) PR (isPR_encode_cons n f' (fun _ : Vector.t nat n => []) PR' (isPR_const n 0)))))) ins c)
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall t : trm L_arith, forall t' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR)) ins t -> PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR')) ins t' -> PA_context ps' ⊢ program_at (node2_program tag) [t; t'] c -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold isPR_node, isPR_encode_cons in PROVE.
  eapply PA_program_compose_const_case with (PROVE := PROVE); [exact LEN | ]. intros ps' EXTENDS cs REST NODE.
  eapply PA_program_compose2_case with (PROVE := REST); [exact LEN | ]. intros ps'' EXTENDS' t cs' VALUE REST' CONS.
  eapply PA_program_compose2_case with (PROVE := REST'); [exact LEN | ]. intros ps''' EXTENDS'' t' cs'' VALUE' NIL CONS'.
  eapply CASE with (t := t) (t' := t').
  - intros p IN. eapply EXTENDS''. eapply EXTENDS'. eapply EXTENDS. exact IN.
  - eapply extend_proves; [exact EXTENDS'' | exact VALUE].
  - exact VALUE'.
  - eapply PA_node2_intro with (d := cs') (cs := cs).
    + eapply program_binary_transport with (t := t') (u := cs''); [eapply EquationI | | exact CONS'].
      eapply PA_program_const_result with (c := 0); [exact LEN | exact NIL].
    + eapply extend_proves; [exact EXTENDS'' | exact CONS].
    + eapply extend_proves; [exact EXTENDS'' | ]. eapply extend_proves; [exact EXTENDS' | exact NODE].
Qed.

Theorem PA_numeral_AllE_code_proof (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (hs : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_AllE_code n x p f f' PR PR'))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins q')
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q'] r)
  (RES : PA_context ps ⊢ program_at res_program [hs; numeral (code_frm (All_frm x p))] r)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins c)
  (RES' : PA_context ps ⊢ program_at res_program [hs; c] r')
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r'.
Proof.
  unfold isPR_numeral_AllE_code in CODE. eapply PA_node_pair_factory_case with (PROVE := CODE); [exact LEN | ].
  intros ps' EXTENDS q'' q''' FA1 INPUT' NODE.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [numeral (code_frm (All_frm x p)); c]); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [Zero; imp]); [reflexivity | ]. intros r''.
  assert (LIFT : E.isSubsetOf (PA_context ps') (PA_context (program_at res_program [Zero; imp] r'' :: program_at (node2_program 8) [numeral (code_frm (All_frm x p)); c] imp :: ps'))).
  { intros p' IN. simpl. do 2 (rewrite E.in_insert_iff; right). exact IN. }
  assert (LIFT' : E.isSubsetOf (PA_context ps) (PA_context (program_at res_program [Zero; imp] r'' :: program_at (node2_program 8) [numeral (code_frm (All_frm x p)); c] imp :: ps'))).
  { intros p' IN. eapply LIFT. eapply EXTENDS. exact IN. }
  eapply PA_proof_MP_intro with (q := q'') (q' := q''') (r := r'') (r' := r) (hs := Zero) (hs' := hs) (hs'' := hs) (c := numeral (code_frm (All_frm x p))) (c' := c) (imp := imp).
  - eapply PA_numeral_FA1_code_proof with (n := n) (x := x) (p := p) (f := f) (PR := PR) (ins := ins) (c := c); [exact LEN | | | | eapply proves_insert_hyp].
    + eapply extend_proves; [exact LIFT | exact FA1].
    + eapply extend_proves; [exact LIFT' | exact VALUE].
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_program_result_check with (p := fromPrimRec (isPR_program PR')) (ins := ins) (c' := q'); [exact LEN | | | ].
    + eapply extend_proves; [exact LIFT | exact INPUT'].
    + eapply extend_proves; [exact LIFT' | exact INPUT].
    + eapply extend_proves; [exact LIFT' | exact CHECK].
  - eapply proves_insert_hyp.
  - eapply extend_proves; [exact LIFT' | exact RES].
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_list_app_nil.
  - eapply extend_proves; [exact LIFT' | exact RES'].
  - eapply extend_proves; [exact LIFT | exact NODE].
Qed.

Theorem PA_numeral_specialize_code_proof (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (hs : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_specialize_code n x p f f' PR PR'))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins q')
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q'] r)
  (RES : PA_context ps ⊢ program_at res_program [hs; numeral (code_frm p)] r)
  (FREE : PA_context ps ⊢ program_at hyps_free_program [numeral x; hs] (Succ Zero))
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins c)
  (RES' : PA_context ps ⊢ program_at res_program [hs; c] r')
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r'.
Proof.
  unfold isPR_numeral_specialize_code in CODE.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 2)) (ins := [q'; numeral x]); [reflexivity | ]. intros q''.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [hs; numeral (code_frm (All_frm x p))]); [reflexivity | ]. intros r''.
  eapply PA_numeral_AllE_code_proof with (q' := q'') (r := r'') (hs := hs) (n := n) (x := x) (p := p) (f := f) (PR := PR) (ins := ins); [exact LEN | | | | eapply proves_insert_hyp | | ].
  - do 2 eapply proves_insert. exact CODE.
  - eapply PA_node_pair_factory_intro with (t := q') (t' := numeral x); [exact LEN | | | ].
    + do 2 eapply proves_insert. exact INPUT.
    + eapply PA_program_const_value. exact LEN.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_proof_GEN_intro with (q := q') (r := r) (hs := hs) (c := numeral (code_frm p)) (x := numeral x); [ | | | | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. exact CHECK.
    + do 2 eapply proves_insert. exact RES.
    + do 2 eapply proves_insert. exact FREE.
    + eapply PA_program_numeral with (xs := VCons 1 x (VCons 0 (code_frm p) VNil)).
      unfold node2_program. eapply fromPrimRec_good. eapply isPR_program_spec.
    + eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. exact VALUE.
  - do 2 eapply proves_insert. exact RES'.
Qed.

Lemma PA_fixed_proof_code (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (wit : frm L_arith -> nat) (hs : list (frm L_arith)) (p : frm L_arith) (pf : proof hs p)
  (AXIOMS : forall h : frm L_arith, In h hs -> ax (wit h) (code_frm h) = true)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [numeral (code_proof wit pf)] (numeral (res (encode_list id (map code_frm hs)) (code_frm p))).
Proof.
  eapply PA_program_numeral with (xs := VCons 0 (code_proof wit pf) VNil).
  rewrite <- code_proof_spec with (axiom_check := ax) (wit := wit) (pf := pf) by exact AXIOMS.
  unfold proof_check_program. eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

#[local] Opaque isPR_numeral_specialize_code.

Theorem PA_numeral_refl_code_proof (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (t : trm L_arith) (q : trm L_arith) (c : trm L_arith) (r : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR1_numeral_refl_code)) [t] q)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code 1 0 (Eqn_frm (Var_trm 0) (Var_trm 0)) (fun xs : Vector.t nat 1 => xs !! FZ) (isPR_proj 1 FZ)))) [t] c)
  (RES : PA_context ps ⊢ program_at res_program [Zero; c] r)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r.
Proof.
  unfold isPR1_numeral_refl_code in CODE.
  eapply PA_numeral_specialize_code_proof with (q' := numeral (node 9 [])) (r := numeral (res 0 K_refl)) (hs := Zero); [reflexivity | exact CODE | | | | | exact VALUE | exact RES].
  - eapply PA_program_const_value. reflexivity.
  - eapply PA_fixed_proof_code with (wit := fun _ : frm L_arith => 0) (pf := EQN_REFL). intros h IN. contradiction IN.
  - eapply PA_program_numeral with (xs := VCons 1 0 (VCons 0 K_refl VNil)).
    unfold res_program. eapply fromPrimRec_good. eapply isPR_program_spec.
  - eapply PA_hyps_free_nil.
Qed.

Lemma PA_code_numeral_intro (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (t : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins t)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins c.
Proof.
  unfold isPR_code_numeral. rewrite isPR_program_ext.
  eapply PA_program_compose1 with (PR_f := isPR1_numeral_code) (t := t); [exact LEN | exact INPUT | exact NUMERAL].
Qed.

Lemma PA_code_numeral_value (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (t : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins t)
  (NUMERAL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins c)
  : PA_context ps ⊢ program_at numeral_program [t] c.
Proof.
  unfold isPR_code_numeral in NUMERAL. rewrite isPR_program_ext in NUMERAL.
  eapply PA_program_compose1_case with (PROVE := NUMERAL); [exact LEN | ]. intros ps' EXTENDS t' INPUT' VALUE.
  eapply ImplicationE with (A := program_at numeral_program [t'] c); [ | exact VALUE].
  eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
  eapply ImplicationE with (A := program_at (fromPrimRec (isPR_program PR)) ins t).
  - eapply ImplicationE; [ | exact INPUT']. eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
  - eapply extend_proves; [exact EXTENDS | exact INPUT].
Qed.

Lemma PA_numeral_refl_formula (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (t : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (NUMERAL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins t)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [t; t] c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n 0 (Eqn_frm (Var_trm 0) (Var_trm 0)) f PR))) ins c.
Proof.
  unfold isPR_numeral_subst_code. cbn [isPR_code_subst_frm isPR_code_subst_trm].
  eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := t) (t' := t); [exact LEN | | | exact EQN].
  - unfold isPR_numeral_one_subst, isPR_one_subst_trm. simpl Nat.eq_dec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext. exact NUMERAL.
  - unfold isPR_numeral_one_subst, isPR_one_subst_trm. simpl Nat.eq_dec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext. exact NUMERAL.
Qed.

Section NUMERAL_TRACES.

#[local] Opaque isPR_numeral_subst_code.

Definition numeral_trace_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_numeral_trace_code).

Lemma PA_trace_entry_dynamic (ps : list (frm L_arith)) (n : nat) (sigma : Vector.t nat n -> nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR_sigma : isPR n sigma) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (sigma' : trm L_arith) (c : trm L_arith) (r : trm L_arith) (d : trm L_arith) (e : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins c)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins r)
  (PAIR : PA_context ps ⊢ program_at pair_program [c; r] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma'; d] e)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_trace_entry_dynamic n sigma f f' PR_sigma PR PR'))) ins e.
Proof.
  unfold isPR_trace_entry_dynamic. eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := sigma') (t' := d); [exact LEN | exact SIGMA | | exact PAIR'].
  eapply PA_program_compose2 with (PR_f := isPR2_cpInv) (t := c) (t' := r); [exact LEN | exact VALUE | exact VALUE' | exact PAIR].
Qed.

Lemma PA_numeral_trace_zero (ps : list (frm L_arith)) (sigma : trm L_arith) (d : trm L_arith) (e : trm L_arith) (tr : trm L_arith)
  (PAIR : PA_context ps ⊢ program_at pair_program [numeral (code_trm Zero); numeral (code_trm Zero)] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; Zero] tr)
  : PA_context ps ⊢ program_at numeral_trace_program [Zero; sigma] tr.
Proof.
  unfold numeral_trace_program, isPR2_numeral_trace_code. rewrite isPR_program_ext.
  unfold isPR2_primRec. rewrite isPR_program_ext.
  eapply PA_program_primRec_factory_zero with (ins := [sigma]); [reflexivity | ].
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := e) (t' := Zero); [reflexivity | | | exact CONS].
  - eapply PA_trace_entry_dynamic with (sigma' := sigma) (c := numeral (code_trm Zero)) (r := numeral (code_trm Zero)) (d := d); [reflexivity | | | | exact PAIR | exact PAIR'].
    + eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_const_value. reflexivity.
    + eapply PA_program_const_value. reflexivity.
  - eapply PA_program_const_value with (c := 0). reflexivity.
Qed.

Lemma PA_numeral_trace_succ (ps : list (frm L_arith)) (n : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (d : trm L_arith) (e : trm L_arith) (tr : trm L_arith) (tr' : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [Succ n] c)
  (TRACE : PA_context ps ⊢ program_at numeral_trace_program [n; sigma] tr)
  (PAIR : PA_context ps ⊢ program_at pair_program [c; c] d)
  (PAIR' : PA_context ps ⊢ program_at pair_program [sigma; d] e)
  (CONS : PA_context ps ⊢ program_at list_cons_program [e; tr] tr')
  : PA_context ps ⊢ program_at numeral_trace_program [Succ n; sigma] tr'.
Proof.
  unfold numeral_trace_program, isPR2_numeral_trace_code in TRACE |- *. rewrite isPR_program_ext in TRACE |- *.
  unfold isPR2_primRec in TRACE |- *. rewrite isPR_program_ext in TRACE |- *.
  eapply PA_program_primRec_factory_succ with (ins := [sigma]) (out := tr); [reflexivity | exact TRACE | ].
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := e) (t' := tr); [reflexivity | | | exact CONS].
  - eapply PA_trace_entry_dynamic with (sigma' := sigma) (c := c) (r := c) (d := d); [reflexivity | | | | exact PAIR | exact PAIR'].
    + eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
    + eapply PA_program_compose1 with (PR_f := isPR1_numeral_code) (t := Succ n); [reflexivity | | exact NUMERAL].
      eapply PA_program_compose1 with (PR_f := isPR1_succ) (t := n); [reflexivity | | eapply PA_program_succ_value].
      eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_compose1 with (PR_f := isPR1_numeral_code) (t := Succ n); [reflexivity | | exact NUMERAL].
      eapply PA_program_compose1 with (PR_f := isPR1_succ) (t := n); [reflexivity | | eapply PA_program_succ_value].
      eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_proj_value with (i := FS FZ). reflexivity.
Qed.

#[local] Opaque numeral_trace_program numeral_program.

Definition numeral_trace_matrix (n : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (tr : trm L_arith) : frm L_arith :=
  Con_frm (program_at numeral_program [n] c) (Con_frm (program_at numeral_trace_program [n; sigma] tr) (Con_frm (program_at has_entry_program [tr; sigma; c; c] (Succ Zero)) (trace_fragment_at tr))).

Lemma numeral_trace_matrix_subst (s : subst L_arith) (n : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (tr : trm L_arith)
  : subst_frm s (numeral_trace_matrix n sigma c tr) = numeral_trace_matrix (subst_trm s n) (subst_trm s sigma) (subst_trm s c) (subst_trm s tr).
Proof.
  unfold numeral_trace_matrix, Con_frm.
  repeat first [rewrite subst_frm_Neg | rewrite subst_frm_Imp].
  rewrite !program_at_subst by reflexivity. rewrite trace_fragment_at_subst. reflexivity.
Qed.

Lemma numeral_trace_matrix_fresh (z : ivar) (n : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (tr : trm L_arith)
  (FRESH : Forall (fun t : trm L_arith => is_free_in_trm z t = false) [n; sigma; c; tr])
  : is_free_in_frm z (numeral_trace_matrix n sigma c tr) = false.
Proof.
  repeat rewrite Forall_cons_iff in FRESH. destruct FRESH as (FRESH & FRESH' & FRESH'' & FRESH''' & NIL).
  assert (FRAGMENT : is_free_in_frm z (trace_fragment_at tr) = false).
  { unfold trace_fragment_at. eapply list_template_fresh; [eapply trace_fragment_template_free | ]. econs; [assumption | econs]. }
  unfold numeral_trace_matrix, Con_frm.
  repeat first [rewrite is_free_in_frm_unfold with (p := Neg_frm _) | rewrite is_free_in_frm_unfold with (p := Imp_frm _ _)].
  rewrite FRAGMENT. rewrite !program_at_fresh; try reflexivity; repeat econs; assumption.
Qed.

Definition numeral_trace_witness_template : frm L_arith :=
  Exs_frm 2 (Exs_frm 3 (numeral_trace_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3))).

Definition numeral_trace_witness (n : trm L_arith) (sigma : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [n; sigma]) numeral_trace_witness_template.

Lemma numeral_trace_witness_template_free (z : ivar)
  (FREE : is_free_in_frm z numeral_trace_witness_template = true)
  : z < 2.
Proof.
  destruct (lt_dec z 2) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z numeral_trace_witness_template = false).
  { unfold numeral_trace_witness_template. destruct (Nat.eq_dec z 2) as [EQ | NE].
    - subst z. eapply Exs_bound_closed.
    - eapply Exs_not_free. destruct (Nat.eq_dec z 3) as [EQ | NE'].
      + subst z. eapply Exs_bound_closed.
      + eapply Exs_not_free. eapply numeral_trace_matrix_fresh. repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary numeral_trace_witness_subst (s : subst L_arith) (n : trm L_arith) (sigma : trm L_arith)
  : subst_frm s (numeral_trace_witness n sigma) = numeral_trace_witness (subst_trm s n) (subst_trm s sigma).
Proof.
  unfold numeral_trace_witness. rewrite subst_list_template by eapply numeral_trace_witness_template_free. reflexivity.
Qed.

Corollary numeral_trace_witness_instantiate (n : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (tr : trm L_arith)
  : subst_frm (cons_subst 3 tr (cons_subst 2 c (list_subst [n; sigma]))) (numeral_trace_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3)) = numeral_trace_matrix n sigma c tr.
Proof.
  rewrite numeral_trace_matrix_subst. reflexivity.
Qed.

Lemma PA_numeral_trace_witness_intro (ps : list (frm L_arith)) (n : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (tr : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [n] c)
  (TRACE : PA_context ps ⊢ program_at numeral_trace_program [n; sigma] tr)
  (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c; c] (Succ Zero))
  (VALID : PA_context ps ⊢ trace_fragment_at tr)
  : PA_context ps ⊢ numeral_trace_witness n sigma.
Proof.
  unfold numeral_trace_witness, numeral_trace_witness_template. eapply for_Exs_subst_I with (t := c). eapply for_Exs_subst_I with (t := tr).
  rewrite numeral_trace_witness_instantiate. eapply ConjunctionI; [exact NUMERAL | ]. eapply ConjunctionI; [exact TRACE | ]. eapply ConjunctionI; [exact ENTRY | exact VALID].
Qed.

Lemma PA_numeral_trace_witness_case (ps : list (frm L_arith)) (n : trm L_arith) (sigma : trm L_arith) (C : frm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_trace_witness n sigma)
  (CASE : forall c : trm L_arith, forall tr : trm L_arith, PA_context (numeral_trace_matrix n sigma c tr :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold numeral_trace_witness, numeral_trace_witness_template in WITNESS.
  eapply PA_Exs_subst_case with (PROVE := WITNESS). intros c.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros tr.
  rewrite numeral_trace_witness_instantiate.
  eapply ImplicationE with (A := numeral_trace_matrix n sigma c tr); [ | eapply proves_insert_hyp].
  do 2 eapply proves_insert. eapply ImplicationI. exact (CASE c tr).
Qed.

Theorem PA_numeral_trace_witness
  : FolTheory.ofTheory PA_rec ⊢ numeral_trace_witness (Var_trm 0) (Var_trm 1).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite numeral_trace_witness_subst. change (PA_context [] ⊢ numeral_trace_witness Zero (Var_trm 1)).
    eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [numeral (code_trm Zero); numeral (code_trm Zero)]); [reflexivity | ]. intros d.
    eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [Var_trm 1; d]); [reflexivity | ]. intros e.
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [e; Zero]); [reflexivity | ]. intros tr.
    eapply PA_numeral_trace_witness_intro with (c := numeral (code_trm Zero)) (tr := tr).
    + eapply PA_numeral_zero.
    + eapply PA_numeral_trace_zero with (d := d) (e := e); [ | | eapply proves_insert_hyp].
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_has_entry_intro with (d := d) (e := e).
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_list_memb_head with (c := Zero). eapply proves_insert_hyp.
    + eapply PA_trace_fragment_zero with (sigma := Var_trm 1) (c := numeral (code_trm Zero)) (d := d) (e := e); [ | | | eapply proves_insert_hyp].
      * eapply PA_program_numeral with (p := tag_program) (xs := VCons 0 (code_trm Zero) VNil) (m := 1). eapply fromPrimRec_good. eapply isPR_program_spec.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
  - rewrite numeral_trace_witness_subst. change (PA_context [numeral_trace_witness (Var_trm 0) (Var_trm 1)] ⊢ numeral_trace_witness (Succ (Var_trm 0)) (Var_trm 1)).
    eapply PA_numeral_trace_witness_case with (n := Var_trm 0) (sigma := Var_trm 1); [eapply proves_insert_hyp | ]. intros c tr.
    eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [c]); [reflexivity | ]. intros c'.
    eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [c'; c']); [reflexivity | ]. intros d.
    eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [Var_trm 1; d]); [reflexivity | ]. intros e.
    eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [e; tr]); [reflexivity | ]. intros tr'.
    set (ps := [program_at list_cons_program [e; tr] tr'; program_at pair_program [Var_trm 1; d] e; program_at pair_program [c'; c'] d; program_at (node1_program 2) [c] c'; numeral_trace_matrix (Var_trm 0) (Var_trm 1) c tr; numeral_trace_witness (Var_trm 0) (Var_trm 1)]).
    change (PA_context ps ⊢ numeral_trace_witness (Succ (Var_trm 0)) (Var_trm 1)).
    assert (NUMERAL : PA_context ps ⊢ program_at numeral_program [Succ (Var_trm 0)] c').
    { eapply PA_numeral_succ with (c := c).
      - do 4 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
      - do 3 eapply proves_insert. eapply proves_insert_hyp.
    }
    eapply PA_numeral_trace_witness_intro with (c := c') (tr := tr'); [exact NUMERAL | | | ].
    + eapply PA_numeral_trace_succ with (d := d) (e := e) (tr := tr); [exact NUMERAL | | | | eapply proves_insert_hyp].
      * do 4 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_has_entry_intro with (d := d) (e := e).
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_list_memb_head with (c := tr). eapply proves_insert_hyp.
    + eapply PA_trace_fragment_unary with (sigma := Var_trm 1) (c := c') (r := c') (c' := c) (r' := c) (d := d) (e := e) (tr := tr) (tag := 2); [now left | | | | | eapply proves_insert_hyp | | ].
      * do 3 eapply proves_insert. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
      * do 4 eapply proves_insert. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
      * do 4 eapply proves_insert. eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Lemma PA_numeral_trace_witness_at (ps : list (frm L_arith)) (n : trm L_arith) (sigma : trm L_arith)
  : PA_context ps ⊢ numeral_trace_witness n sigma.
Proof.
  assert (WITNESS : FolTheory.ofTheory PA_rec ⊢ subst_frm (list_subst [n; sigma]) (numeral_trace_witness (Var_trm 0) (Var_trm 1))).
  { eapply PA_substitutivity. exact PA_numeral_trace_witness. }
  rewrite numeral_trace_witness_subst in WITNESS. eapply extend_proves; [eapply PA_context_extends | exact WITNESS].
Qed.

(** Both program inputs and both result codes are arbitrary arithmetic
    terms. Functionality identifies them with the internal witnesses. *)
Theorem PA_numeral_trace_properties (ps : list (frm L_arith)) (n : trm L_arith) (sigma : trm L_arith) (c : trm L_arith) (tr : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [n] c)
  (TRACE : PA_context ps ⊢ program_at numeral_trace_program [n; sigma] tr)
  : PA_context ps ⊢ Con_frm (program_at has_entry_program [tr; sigma; c; c] (Succ Zero)) (trace_fragment_at tr).
Proof.
  eapply PA_numeral_trace_witness_case with (n := n) (sigma := sigma); [eapply PA_numeral_trace_witness_at | ]. intros c' tr'.
  assert (EQ : PA_context (numeral_trace_matrix n sigma c' tr' :: ps) ⊢ Eqn_frm c' c).
  { eapply ImplicationE with (A := program_at numeral_program [n] c).
    - eapply ImplicationE with (A := program_at numeral_program [n] c').
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
      + eapply ConjunctionE1. eapply proves_insert_hyp.
    - eapply proves_insert. exact NUMERAL.
  }
  assert (EQ' : PA_context (numeral_trace_matrix n sigma c' tr' :: ps) ⊢ Eqn_frm tr' tr).
  { eapply ImplicationE with (A := program_at numeral_trace_program [n; sigma] tr).
    - eapply ImplicationE with (A := program_at numeral_trace_program [n; sigma] tr').
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
      + eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
    - eapply proves_insert. exact TRACE.
  }
  eapply ConjunctionI.
  - eapply ImplicationE with (A := program_at has_entry_program [tr'; sigma; c'; c'] (Succ Zero)).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
      intros [ | [ | [ | [ | z]]]] LT; try lia; try exact EQ; [exact EQ' | eapply EquationI].
    + eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
  - eapply PA_trace_fragment_transport with (tr := tr'); [exact EQ' | ]. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Variant substituted_trace_evidence (ps : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec n) (p'' : PrimRec n) (ins : list (trm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tr : trm L_arith) : Prop :=
  | substituted_trace_evidence_intro
    (SOURCE : PA_context ps ⊢ program_at (fromPrimRec p) ins c)
    (VALUE : PA_context ps ⊢ program_at (fromPrimRec p') ins r)
    (TRACE : PA_context ps ⊢ program_at (fromPrimRec p'') ins tr)
    (ENTRY : PA_context ps ⊢ program_at has_entry_program [tr; sigma; c; r] (Succ Zero))
    (VALID : PA_context ps ⊢ trace_fragment_at tr)
    : substituted_trace_evidence ps n p p' p'' ins sigma c r tr.

Lemma substituted_trace_evidence_extends (ps : list (frm L_arith)) (ps' : list (frm L_arith)) (n : nat) (p : PrimRec n) (p' : PrimRec n) (p'' : PrimRec n) (ins : list (trm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tr : trm L_arith)
  (EXTENDS : E.isSubsetOf (PA_context ps) (PA_context ps'))
  (DATA : substituted_trace_evidence ps n p p' p'' ins sigma c r tr)
  : substituted_trace_evidence ps' n p p' p'' ins sigma c r tr.
Proof.
  destruct DATA as [SOURCE VALUE TRACE ENTRY VALID]. econs.
  - eapply extend_proves; [exact EXTENDS | exact SOURCE].
  - eapply extend_proves; [exact EXTENDS | exact VALUE].
  - eapply extend_proves; [exact EXTENDS | exact TRACE].
  - eapply extend_proves; [exact EXTENDS | exact ENTRY].
  - eapply extend_proves; [exact EXTENDS | exact VALID].
Qed.

Definition substituted_trace_case (n : nat) (sigma_program : PrimRec n) (p : PrimRec n) (p' : PrimRec n) (p'' : PrimRec n) : Prop :=
  forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall sigma : trm L_arith, forall C : frm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec sigma_program) ins sigma -> (forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall c : trm L_arith, forall r : trm L_arith, forall tr : trm L_arith, substituted_trace_evidence ps' n p p' p'' ins sigma c r tr -> PA_context ps' ⊢ C) -> PA_context ps ⊢ C.

Lemma PA_substituted_trace_properties (ps : list (frm L_arith)) (n : nat) (sigma_program : PrimRec n) (p : PrimRec n) (p' : PrimRec n) (p'' : PrimRec n) (ins : list (trm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tr : trm L_arith)
  (CASE : substituted_trace_case n sigma_program p p' p'')
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec sigma_program) ins sigma)
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec p) ins c)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec p') ins r)
  (TRACE : PA_context ps ⊢ program_at (fromPrimRec p'') ins tr)
  : PA_context ps ⊢ Con_frm (program_at has_entry_program [tr; sigma; c; r] (Succ Zero)) (trace_fragment_at tr).
Proof.
  eapply CASE; [exact LEN | exact SIGMA | ]. intros ps' EXTENDS c' r' tr' [SOURCE' VALUE' TRACE' ENTRY VALID].
  assert (EQ : PA_context ps' ⊢ Eqn_frm c' c).
  { eapply ImplicationE with (A := program_at (fromPrimRec p) ins c).
    - eapply ImplicationE with (A := program_at (fromPrimRec p) ins c'); [ | exact SOURCE'].
      eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
    - eapply extend_proves; [exact EXTENDS | exact SOURCE].
  }
  assert (EQ' : PA_context ps' ⊢ Eqn_frm r' r).
  { eapply ImplicationE with (A := program_at (fromPrimRec p') ins r).
    - eapply ImplicationE with (A := program_at (fromPrimRec p') ins r'); [ | exact VALUE'].
      eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
    - eapply extend_proves; [exact EXTENDS | exact VALUE].
  }
  assert (EQ'' : PA_context ps' ⊢ Eqn_frm tr' tr).
  { eapply ImplicationE with (A := program_at (fromPrimRec p'') ins tr).
    - eapply ImplicationE with (A := program_at (fromPrimRec p'') ins tr'); [ | exact TRACE'].
      eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
    - eapply extend_proves; [exact EXTENDS | exact TRACE].
  }
  eapply ConjunctionI.
  - eapply ImplicationE; [ | exact ENTRY]. eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI].
    intros [ | [ | [ | [ | z]]]] LT; try lia; [exact EQ'' | eapply EquationI | exact EQ | exact EQ'].
  - eapply PA_trace_fragment_transport; [exact EQ'' | exact VALID].
Qed.

Lemma PA_substituted_trace_cons_case (ps : list (frm L_arith)) (n : nat) (sigma : Vector.t nat n -> nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (fs : Vector.t nat n -> list nat) (PR_sigma : isPR n sigma) (PR : isPR n f) (PR' : isPR n f') (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs))) (ins : list (trm L_arith)) (sigma' : trm L_arith) (c : trm L_arith) (r : trm L_arith) (tr : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_sigma)) ins sigma')
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins c)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins r)
  (TAIL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PRS)) ins tr)
  (VALID : PA_context ps ⊢ trace_fragment_at tr)
  (CHECK : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall tr' : trm L_arith, PA_context ps' ⊢ list_subset_at tr tr' -> PA_context ps' ⊢ program_at entry_check_program' [tr'; sigma'; c; r] (Succ Zero))
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall tr' : trm L_arith, substituted_trace_evidence ps' n (isPR_program PR) (isPR_program PR') (isPR_program (isPR_encode_cons n (fun xs : Vector.t nat n => trace_entry (sigma xs) (f xs) (f' xs)) fs (isPR_trace_entry_dynamic n sigma f f' PR_sigma PR PR') PRS)) ins sigma' c r tr' -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [c; r]); [reflexivity | ]. intros d.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [sigma'; d]); [reflexivity | ]. intros e.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [e; tr]); [reflexivity | ]. intros tr'.
  eapply CASE with (tr' := tr').
  - intros p IN. do 3 right. exact IN.
  - econs.
    + do 3 eapply proves_insert. exact SOURCE.
    + do 3 eapply proves_insert. exact VALUE.
    + unfold isPR_encode_cons. eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := e) (t' := tr); [exact LEN | | | eapply proves_insert_hyp].
      * eapply PA_trace_entry_dynamic with (sigma' := sigma') (c := c) (r := r) (d := d); [exact LEN | | | | | ].
        { do 3 eapply proves_insert. exact SIGMA. }
        { do 3 eapply proves_insert. exact SOURCE. }
        { do 3 eapply proves_insert. exact VALUE. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert_hyp. }
      * do 3 eapply proves_insert. exact TAIL.
    + eapply PA_has_entry_intro with (d := d) (e := e).
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
      * eapply PA_list_memb_head with (c := tr). eapply proves_insert_hyp.
    + eapply PA_trace_fragment_cons with (e := e) (es := tr); [eapply proves_insert_hyp | | ].
      * do 3 eapply proves_insert. exact VALID.
      * intros ps' EXTENDS tr'' SUB. eapply PA_entry_check_intro with (d := d) (sigma := sigma') (c := c) (r := r).
        { eapply extend_proves; [exact EXTENDS | ]. do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply extend_proves; [exact EXTENDS | ]. eapply proves_insert. eapply proves_insert_hyp. }
        { eapply CHECK; [ | exact SUB]. intros p IN. eapply EXTENDS. do 3 right. exact IN. }
Qed.

Lemma PA_substituted_trace_unary_case (n : nat) (sigma : Vector.t nat n -> nat) (PR_sigma : isPR n sigma) (tag : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (fs : Vector.t nat n -> list nat) (PR : isPR n f) (PR' : isPR n f') (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs))) (p : PrimRec n) (p' : PrimRec n) (p'' : PrimRec n)
  (KIND : tag = 2 \/ tag = 7)
  (BUILD : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, forall c' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p) ins c -> PA_context ps ⊢ program_at (node1_program tag) [c] c' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins c')
  (BUILD' : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall r : trm L_arith, forall r' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p') ins r -> PA_context ps ⊢ program_at (node1_program tag) [r] r' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins r')
  (TAIL : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall tr : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p'') ins tr -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PRS)) ins tr)
  (IH : substituted_trace_case n (isPR_program PR_sigma) p p' p'')
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program PR) (isPR_program PR') (isPR_program (isPR_encode_cons n (fun xs : Vector.t nat n => trace_entry (sigma xs) (f xs) (f' xs)) fs (isPR_trace_entry_dynamic n sigma f f' PR_sigma PR PR') PRS)).
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply IH; [exact LEN | exact SIGMA | ]. intros ps' EXTENDS c r tr [SOURCE VALUE TRACE ENTRY VALID].
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 tag)) (ins := [c]); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 tag)) (ins := [r]); [reflexivity | ]. intros r'.
  eapply PA_substituted_trace_cons_case with (sigma' := sigma') (c := c') (r := r') (tr := tr) (PR := PR) (PR' := PR') (PRS := PRS) (PR_sigma := PR_sigma); [exact LEN | | | | | | | ].
  - do 2 eapply proves_insert. eapply extend_proves; [exact EXTENDS | exact SIGMA].
  - eapply BUILD with (c := c); [exact LEN | | ].
    + do 2 eapply proves_insert. exact SOURCE.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply BUILD' with (r := r); [exact LEN | | eapply proves_insert_hyp]. do 2 eapply proves_insert. exact VALUE.
  - eapply TAIL; [exact LEN | ]. do 2 eapply proves_insert. exact TRACE.
  - do 2 eapply proves_insert. exact VALID.
  - intros ps'' EXTENDS' tr' SUB. eapply PA_entry_check_unary_nodes with (c' := c) (r' := r) (tag := tag); [exact KIND | | | ].
    + eapply extend_proves; [exact EXTENDS' | ]. eapply proves_insert. eapply proves_insert_hyp.
    + eapply extend_proves; [exact EXTENDS' | eapply proves_insert_hyp].
    + eapply PA_has_entry_subset with (tr := tr); [exact SUB | ]. eapply extend_proves; [exact EXTENDS' | ]. do 2 eapply proves_insert. exact ENTRY.
  - intros ps'' EXTENDS' tr' DATA. eapply CASE with (c := c') (r := r') (tr := tr'); [ | exact DATA].
    intros q IN. eapply EXTENDS'. do 2 right. eapply EXTENDS. exact IN.
Qed.

Lemma PA_substituted_trace_binary_case (n : nat) (sigma : Vector.t nat n -> nat) (PR_sigma : isPR n sigma) (tag : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (fs : Vector.t nat n -> list nat) (PR : isPR n f) (PR' : isPR n f') (PRS : isPR n (fun xs : Vector.t nat n => encode_list id (fs xs))) (p : PrimRec n) (p' : PrimRec n) (p'' : PrimRec n) (p''' : PrimRec n) (p'''' : PrimRec n) (p''''' : PrimRec n)
  (KIND : tag = 3 \/ tag = 4 \/ tag = 5 \/ tag = 6 \/ tag = 8)
  (BUILD : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, forall c' : trm L_arith, forall c'' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p) ins c -> PA_context ps ⊢ program_at (fromPrimRec p') ins c' -> PA_context ps ⊢ program_at (node2_program tag) [c; c'] c'' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins c'')
  (BUILD' : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall r : trm L_arith, forall r' : trm L_arith, forall r'' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p'') ins r -> PA_context ps ⊢ program_at (fromPrimRec p''') ins r' -> PA_context ps ⊢ program_at (node2_program tag) [r; r'] r'' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins r'')
  (TAIL : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall tr : trm L_arith, forall tr' : trm L_arith, forall tr'' : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec p'''') ins tr -> PA_context ps ⊢ program_at (fromPrimRec p''''') ins tr' -> PA_context ps ⊢ program_at list_app_program [tr; tr'] tr'' -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program PRS)) ins tr'')
  (IH : substituted_trace_case n (isPR_program PR_sigma) p p'' p'''')
  (IH' : substituted_trace_case n (isPR_program PR_sigma) p' p''' p''''')
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program PR) (isPR_program PR') (isPR_program (isPR_encode_cons n (fun xs : Vector.t nat n => trace_entry (sigma xs) (f xs) (f' xs)) fs (isPR_trace_entry_dynamic n sigma f f' PR_sigma PR PR') PRS)).
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply IH; [exact LEN | exact SIGMA | ]. intros ps' EXTENDS c r tr DATA.
  eapply IH'; [exact LEN | | ].
  { eapply extend_proves; [exact EXTENDS | exact SIGMA]. }
  intros ps'' EXTENDS' c' r' tr' [SOURCE' VALUE' TRACE' ENTRY' VALID'].
  obtain DATA' with EXTENDS' DATA by substituted_trace_evidence_extends. destruct DATA' as [SOURCE VALUE TRACE ENTRY VALID].
  assert (EXTENDS'' : E.isSubsetOf (PA_context ps) (PA_context ps'')).
  { intros q IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 tag)) (ins := [c; c']); [reflexivity | ]. intros c''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 tag)) (ins := [r; r']); [reflexivity | ]. intros r''.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_app) (ins := [tr; tr']); [reflexivity | ]. intros tr''.
  eapply PA_substituted_trace_cons_case with (sigma' := sigma') (c := c'') (r := r'') (tr := tr'') (PR := PR) (PR' := PR') (PRS := PRS) (PR_sigma := PR_sigma); [exact LEN | | | | | | | ].
  - do 3 eapply proves_insert. eapply extend_proves; [exact EXTENDS'' | exact SIGMA].
  - eapply BUILD with (c := c) (c' := c'); [exact LEN | | | ].
    + do 3 eapply proves_insert. exact SOURCE.
    + do 3 eapply proves_insert. exact SOURCE'.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply BUILD' with (r := r) (r' := r'); [exact LEN | | | ].
    + do 3 eapply proves_insert. exact VALUE.
    + do 3 eapply proves_insert. exact VALUE'.
    + eapply proves_insert. eapply proves_insert_hyp.
  - eapply TAIL with (tr := tr) (tr' := tr'); [exact LEN | | | eapply proves_insert_hyp].
    + do 3 eapply proves_insert. exact TRACE.
    + do 3 eapply proves_insert. exact TRACE'.
  - eapply PA_trace_fragment_app with (es := tr) (es' := tr'); [eapply proves_insert_hyp | | ].
    + do 3 eapply proves_insert. exact VALID.
    + do 3 eapply proves_insert. exact VALID'.
  - intros ps''' EXTENDS''' tr''' SUB. eapply PA_entry_check_binary_nodes with (c' := c) (r' := r) (c'' := c') (r'' := r') (tag := tag); [exact KIND | | | | ].
    + eapply extend_proves; [exact EXTENDS''' | ]. do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply extend_proves; [exact EXTENDS''' | ]. eapply proves_insert. eapply proves_insert_hyp.
    + eapply PA_has_entry_subset with (tr := tr).
      * eapply PA_list_subset_trans with (c' := tr''); [ | exact SUB]. eapply PA_list_subset_app_l with (c' := tr').
        eapply extend_proves; [exact EXTENDS''' | eapply proves_insert_hyp].
      * eapply extend_proves; [exact EXTENDS''' | ]. do 3 eapply proves_insert. exact ENTRY.
    + eapply PA_has_entry_subset with (tr := tr').
      * eapply PA_list_subset_trans with (c' := tr''); [ | exact SUB]. eapply PA_list_subset_app_r with (c := tr).
        eapply extend_proves; [exact EXTENDS''' | eapply proves_insert_hyp].
      * eapply extend_proves; [exact EXTENDS''' | ]. do 3 eapply proves_insert. exact ENTRY'.
  - intros ps''' EXTENDS''' tr''' DATA'. eapply CASE with (c := c'') (r := r'') (tr := tr'''); [ | exact DATA'].
    intros q IN. eapply EXTENDS'''. do 3 right. eapply EXTENDS''. exact IN.
Qed.

Section SUBSTITUTED_TERM_TRACES.

Context (n : nat) (r : Vector.t nat n -> subst L_arith) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat).
Context (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))).
Context (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) (r xs x)))).
Context (TRACE : forall x : ivar, isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (r xs x)))).
Context (PR_sigma : isPR n sigma).

Lemma PA_substituted_trms_trace_cons_intro (ps : list (frm L_arith)) (m : nat) (t : trm L_arith) (ts : trms L_arith m) (ins : list (trm L_arith)) (tr : trm L_arith) (tr' : trm L_arith) (tr'' : trm L_arith)
  (LEN : length ins = n)
  (TRACE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_trm_trace n r s sigma t PR PR' TRACE PR_sigma))) ins tr)
  (TRACES : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_trms_trace n r s sigma m ts PR PR' TRACE PR_sigma))) ins tr')
  (APP : PA_context ps ⊢ program_at list_app_program [tr; tr'] tr'')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_trms_trace n r s sigma (S m) (S_trms m t ts) PR PR' TRACE PR_sigma))) ins tr''.
Proof.
  cbn [isPR_substituted_trms_trace]. rewrite isPR_program_ext. unfold isPR_encode_app. rewrite isPR_program_ext.
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := tr) (t' := tr'); [exact LEN | exact TRACE' | exact TRACES | exact APP].
Qed.

Lemma PA_substituted_trms_trace_single_intro (ps : list (frm L_arith)) (t : trm L_arith) (ins : list (trm L_arith)) (tr : trm L_arith)
  (LEN : length ins = n)
  (TRACE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_trm_trace n r s sigma t PR PR' TRACE PR_sigma))) ins tr)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_trms_trace n r s sigma 1 (S_trms 0 t O_trms) PR PR' TRACE PR_sigma))) ins tr.
Proof.
  eapply PA_substituted_trms_trace_cons_intro with (tr := tr) (tr' := Zero); [exact LEN | exact TRACE' | | eapply PA_list_app_nil_right].
  eapply PA_program_const_value with (c := 0). exact LEN.
Qed.

Corollary PA_substituted_trms_trace_pair_intro (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (ins : list (trm L_arith)) (tr : trm L_arith) (tr' : trm L_arith) (tr'' : trm L_arith)
  (LEN : length ins = n)
  (TRACE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_trm_trace n r s sigma t PR PR' TRACE PR_sigma))) ins tr)
  (TRACE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_trm_trace n r s sigma t' PR PR' TRACE PR_sigma))) ins tr')
  (APP : PA_context ps ⊢ program_at list_app_program [tr; tr'] tr'')
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_trms_trace n r s sigma 2 (S_trms 1 t (S_trms 0 t' O_trms)) PR PR' TRACE PR_sigma))) ins tr''.
Proof.
  eapply PA_substituted_trms_trace_cons_intro with (tr := tr) (tr' := tr'); [exact LEN | exact TRACE' | | exact APP]. eapply PA_substituted_trms_trace_single_intro; [exact LEN | exact TRACE''].
Qed.

Context (VARIABLE : forall x : ivar, substituted_trace_case n (isPR_program PR_sigma) (isPR_program (PR x)) (isPR_program (PR' x)) (isPR_program (TRACE x))).

Fixpoint PA_substituted_trm_trace_case (t : trm L_arith) {struct t}
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_code_subst_trm n r t PR)) (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => subst_compose (r xs) (s xs)) t PR')) (isPR_program (isPR_substituted_trm_trace n r s sigma t PR PR' TRACE PR_sigma))
with PA_substituted_trms_trace_case (m : nat) (ts : trms L_arith m) {struct ts}
  : trms_all (fun t : trm L_arith => substituted_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_code_subst_trm n r t PR)) (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => subst_compose (r xs) (s xs)) t PR')) (isPR_program (isPR_substituted_trm_trace n r s sigma t PR PR' TRACE PR_sigma))) ts.
Proof.
  - destruct t as [x | f ts | a].
    + cbn [isPR_code_subst_trm isPR_substituted_trm_trace]. rewrite isPR_program_ext. exact (VARIABLE x).
    + pose proof (PA_substituted_trms_trace_case _ ts) as IHts. destruct f.
      * pose proof (trms1_inv ts) as [t EQ]. subst ts. simpl trms_all in IHts. destruct IHts as [IH _].
        cbn [isPR_substituted_trm_trace]. rewrite isPR_program_ext.
        eapply PA_substituted_trace_unary_case with (tag := 2); [now left | | | | exact IH].
        { intros ps ins c c' LEN SOURCE NODE. eapply PA_code_subst_succ_intro; [exact LEN | exact SOURCE | exact NODE]. }
        { intros ps ins c c' LEN VALUE NODE. eapply PA_code_subst_succ_intro; [exact LEN | exact VALUE | exact NODE]. }
        { intros ps ins tr LEN TRACE'. eapply PA_substituted_trms_trace_single_intro; [exact LEN | exact TRACE']. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        cbn [isPR_substituted_trm_trace]. rewrite isPR_program_ext.
        eapply PA_substituted_trace_binary_case with (tag := 3); [now left | | | | exact IH | exact IH'].
        { intros ps ins c c' c'' LEN SOURCE SOURCE' NODE. eapply PA_code_subst_plus_intro; [exact LEN | exact SOURCE | exact SOURCE' | exact NODE]. }
        { intros ps ins c c' c'' LEN VALUE VALUE' NODE. eapply PA_code_subst_plus_intro; [exact LEN | exact VALUE | exact VALUE' | exact NODE]. }
        { intros ps ins tr tr' tr'' LEN TRACE' TRACE'' APP. eapply PA_substituted_trms_trace_pair_intro; [exact LEN | exact TRACE' | exact TRACE'' | exact APP]. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IHts. destruct IHts as (IH & IH' & _).
        cbn [isPR_substituted_trm_trace]. rewrite isPR_program_ext.
        eapply PA_substituted_trace_binary_case with (tag := 4); [tauto | | | | exact IH | exact IH'].
        { intros ps ins c c' c'' LEN SOURCE SOURCE' NODE. eapply PA_code_subst_mult_intro; [exact LEN | exact SOURCE | exact SOURCE' | exact NODE]. }
        { intros ps ins c c' c'' LEN VALUE VALUE' NODE. eapply PA_code_subst_mult_intro; [exact LEN | exact VALUE | exact VALUE' | exact NODE]. }
        { intros ps ins tr tr' tr'' LEN TRACE' TRACE'' APP. eapply PA_substituted_trms_trace_pair_intro; [exact LEN | exact TRACE' | exact TRACE'' | exact APP]. }
    + destruct a. intros ps ins sigma' C LEN SIGMA CASE.
      eapply PA_substituted_trace_cons_case with (PR_sigma := PR_sigma) (PR := isPR_const n (code_trm Zero)) (PR' := isPR_const n (code_trm Zero)) (fs := fun _ : Vector.t nat n => []) (PRS := isPR_const n 0) (ins := ins) (sigma' := sigma') (c := numeral (code_trm Zero)) (r := numeral (code_trm Zero)) (tr := Zero); [exact LEN | exact SIGMA | | | | eapply PA_trace_fragment_nil | | ].
      * eapply PA_program_const_value. exact LEN.
      * eapply PA_program_const_value. exact LEN.
      * eapply PA_program_const_value with (c := 0). exact LEN.
      * intros ps' EXTENDS tr SUB. eapply PA_entry_check_zero. eapply PA_program_numeral with (p := tag_program) (xs := VCons 0 (code_trm Zero) VNil) (m := 1). eapply fromPrimRec_good. eapply isPR_program_spec.
      * intros ps' EXTENDS tr DATA. eapply CASE with (c := numeral (code_trm Zero)) (r := numeral (code_trm Zero)) (tr := tr); [exact EXTENDS | ].
        clear PA_substituted_trm_trace_case PA_substituted_trms_trace_case VARIABLE. destruct PR_sigma as [p SPEC]. exact DATA.
  - destruct ts as [ | m t ts]; simpl trms_all.
    + exact I.
    + split; [eapply PA_substituted_trm_trace_case | eapply PA_substituted_trms_trace_case].
Qed.

End SUBSTITUTED_TERM_TRACES.

End NUMERAL_TRACES.

Section INSTANCE_CODE_PROOFS.

#[local] Opaque isPR_numeral_subst_code.

Lemma PA_numeral_trace_case (n : nat) (sigma : Vector.t nat n -> nat) (f : Vector.t nat n -> nat) (PR_sigma : isPR n sigma) (PR : isPR n f)
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_code_numeral n f PR)) (isPR_program (isPR_code_numeral n f PR)) (isPR_program (isPR2_compose n numeral_trace_code f sigma isPR2_numeral_trace_code PR PR_sigma)).
Proof.
  intros ps ins sigma' C LEN SIGMA CASE.
  eapply PA_program_total_case with (p := isPR_program PR) (ins := ins); [exact LEN | ]. intros t.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [t]); [reflexivity | ]. intros c.
  eapply PA_program_total_case with (p := isPR_program isPR2_numeral_trace_code) (ins := [t; sigma']); [reflexivity | ]. intros tr.
  set (ps' := program_at numeral_trace_program [t; sigma'] tr :: program_at numeral_program [t] c :: program_at (fromPrimRec (isPR_program PR)) ins t :: ps).
  change (PA_context ps' ⊢ C).
  assert (CODE : PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins c).
  { unfold isPR_code_numeral. rewrite isPR_program_ext.
    eapply PA_program_compose1 with (PR_f := isPR1_numeral_code) (t := t); [exact LEN | | ].
    - do 2 eapply proves_insert. eapply proves_insert_hyp.
    - eapply proves_insert. eapply proves_insert_hyp.
  }
  assert (PROPERTIES : PA_context ps' ⊢ Con_frm (program_at has_entry_program [tr; sigma'; c; c] (Succ Zero)) (trace_fragment_at tr)).
  { eapply PA_numeral_trace_properties with (n := t); [ | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp. }
  eapply CASE with (c := c) (r := c) (tr := tr).
  - intros p IN. do 3 right. exact IN.
  - econs; [exact CODE | exact CODE | | | ].
    + eapply PA_program_compose2 with (PR_f := isPR2_numeral_trace_code) (t := t) (t' := sigma'); [exact LEN | | | eapply proves_insert_hyp].
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. exact SIGMA.
    + eapply ConjunctionE1. exact PROPERTIES.
    + eapply ConjunctionE2. exact PROPERTIES.
Qed.

Theorem PA_quoted_trm_trace_case (n : nat) (env : Vector.t nat n -> ivar -> nat) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (t : trm L_arith) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs x)) (PR_sigma : isPR n sigma)
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x)))) (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x)))) (isPR_program (isPR_quoted_trm_trace n env s sigma t PR PR_sigma)).
Proof.
  assert (EQ : isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => subst_compose (numeral_subst (env xs)) (s xs)) t (fun x : ivar => isPR_quoted_variable_after n env s x PR)) = isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x)))).
  { eapply isPR_code_subst_trm_program_ext. intros x. unfold isPR_quoted_variable_after. rewrite isPR_program_ext. reflexivity. }
  rewrite <- EQ at 2. unfold isPR_quoted_trm_trace. eapply PA_substituted_trm_trace_case. intros x.
  unfold isPR_quoted_variable_after, isPR_quoted_variable_trace. rewrite !isPR_program_ext. eapply PA_numeral_trace_case.
Qed.

Lemma PA_node_single_factory_intro (ps : list (frm L_arith)) (n : nat) (tag : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (t : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR)) ins t)
  (NODE : PA_context ps ⊢ program_at (node1_program tag) [t] c)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_node n tag (fun xs : Vector.t nat n => [f xs]) (isPR_encode_cons n f (fun _ : Vector.t nat n => []) PR (isPR_const n 0))))) ins c.
Proof.
  eapply PA_node1_case with (NODE := NODE). intros cs. unfold isPR_node, isPR_encode_cons.
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral tag) (t' := cs); [exact LEN | | | eapply proves_insert_hyp].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := t) (t' := Zero); [exact LEN | | | ].
    + do 2 eapply proves_insert. exact VALUE.
    + eapply PA_program_const_value with (c := 0). exact LEN.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_substituted_frm_trace_case (n : nat) (r : Vector.t nat n -> subst L_arith) (s : Vector.t nat n -> subst L_arith) (sigma : Vector.t nat n -> nat) (p : frm L_arith) (QFREE : quantifier_free p = true) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (subst_trm (s xs) (r xs x)))) (TRACE : forall x : ivar, isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (s xs) (sigma xs) (r xs x)))) (PR_sigma : isPR n sigma)
  (VARIABLE : forall x : ivar, substituted_trace_case n (isPR_program PR_sigma) (isPR_program (PR x)) (isPR_program (PR' x)) (isPR_program (TRACE x)))
  : substituted_trace_case n (isPR_program PR_sigma) (isPR_program (isPR_quantifier_free_subst n r p QFREE PR)) (isPR_program (isPR_substituted_frm_result n r s p QFREE PR')) (isPR_program (isPR_substituted_frm_trace n r s sigma p QFREE PR PR' TRACE PR_sigma)).
Proof.
  revert QFREE. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros QFREE.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. cbn [isPR_substituted_frm_trace].
    eapply PA_substituted_trace_binary_case with (tag := 5); [tauto | | | | | ].
    + intros ps ins c c' c'' LEN SOURCE SOURCE' NODE. cbn [isPR_quantifier_free_subst isPR_code_subst_trms].
      eapply PA_node_pair_factory_intro; [exact LEN | exact SOURCE | exact SOURCE' | exact NODE].
    + intros ps ins c c' c'' LEN VALUE VALUE' NODE. unfold isPR_substituted_frm_result. rewrite isPR_program_ext. cbn [isPR_quantifier_free_subst isPR_code_subst_trms].
      eapply PA_node_pair_factory_intro; [exact LEN | exact VALUE | exact VALUE' | exact NODE].
    + intros ps ins tr tr' tr'' LEN TRACE' TRACE'' APP. eapply PA_substituted_trms_trace_pair_intro; [exact LEN | exact TRACE' | exact TRACE'' | exact APP].
    + eapply PA_substituted_trm_trace_case. exact VARIABLE.
    + eapply PA_substituted_trm_trace_case. exact VARIABLE.
  - cbn [isPR_substituted_frm_trace]. eapply PA_substituted_trace_binary_case with (tag := 6); [tauto | | | | | ].
    + intros ps ins c c' c'' LEN SOURCE SOURCE' NODE. cbn [isPR_quantifier_free_subst].
      eapply PA_node_pair_factory_intro; [exact LEN | exact SOURCE | exact SOURCE' | exact NODE].
    + intros ps ins c c' c'' LEN VALUE VALUE' NODE. unfold isPR_substituted_frm_result. rewrite isPR_program_ext. cbn [isPR_quantifier_free_subst].
      eapply PA_node_pair_factory_intro; [exact LEN | exact VALUE | exact VALUE' | exact NODE].
    + intros ps ins tr tr' tr'' LEN TRACE' TRACE'' APP. unfold isPR_encode_app. rewrite isPR_program_ext.
      eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := tr) (t' := tr'); [exact LEN | exact TRACE' | exact TRACE'' | exact APP].
    + eapply PA_substituted_trm_trace_case. exact VARIABLE.
    + eapply PA_substituted_trm_trace_case. exact VARIABLE.
  - cbn [isPR_substituted_frm_trace]. eapply PA_substituted_trace_unary_case with (tag := 7); [now right | | | | eapply IH].
    + intros ps ins c c' LEN SOURCE NODE. cbn [isPR_quantifier_free_subst].
      eapply PA_node_single_factory_intro; [exact LEN | exact SOURCE | exact NODE].
    + intros ps ins c c' LEN VALUE NODE. unfold isPR_substituted_frm_result in VALUE |- *. rewrite isPR_program_ext in VALUE |- *. cbn [isPR_quantifier_free_subst].
      eapply PA_node_single_factory_intro; [exact LEN | exact VALUE | exact NODE].
    + intros ps ins tr LEN TRACE'. exact TRACE'.
  - cbn [isPR_substituted_frm_trace]. eapply PA_substituted_trace_binary_case with (tag := 8); [tauto | | | | eapply IH | eapply IH'].
    + intros ps ins c c' c'' LEN SOURCE SOURCE' NODE. cbn [isPR_quantifier_free_subst].
      eapply PA_node_pair_factory_intro; [exact LEN | exact SOURCE | exact SOURCE' | exact NODE].
    + intros ps ins c c' c'' LEN VALUE VALUE' NODE. unfold isPR_substituted_frm_result in VALUE, VALUE' |- *. rewrite isPR_program_ext in VALUE, VALUE' |- *. cbn [isPR_quantifier_free_subst].
      eapply PA_node_pair_factory_intro; [exact LEN | exact VALUE | exact VALUE' | exact NODE].
    + intros ps ins tr tr' tr'' LEN TRACE' TRACE'' APP. unfold isPR_encode_app. rewrite isPR_program_ext.
      eapply PA_program_compose2 with (PR_f := isPR2_lcode_app) (t := tr) (t' := tr'); [exact LEN | exact TRACE' | exact TRACE'' | exact APP].
  - discriminate QFREE.
Qed.

Lemma PA_substituted_trace_static_case (n : nat) (sigma_program : PrimRec n) (p : PrimRec n) (p' : PrimRec n) (c : nat)
  (STATIC : substitution_trace_case n sigma_program p p' c)
  : substituted_trace_case n sigma_program (isPR_program (isPR_const n c)) p p'.
Proof.
  intros ps ins sigma C LEN SIGMA CASE. eapply STATIC; [exact LEN | exact SIGMA | ].
  intros ps' EXTENDS c' tr es [VALUE TRACE LIST CERT]. eapply CASE with (c := numeral c) (r := c') (tr := tr); [exact EXTENDS | ].
  econs; [ | exact VALUE | exact TRACE | | ].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_substitution_certificate_entry with (es := es); [exact CERT | ]. intros e IN. eapply PA_list_memb_code; [exact LIST | exact IN].
  - eapply PA_trace_entries_fragment with (es := es); [ | exact LIST]. destruct CERT as [d e PAIR PAIR' IN VALID]. exact VALID.
Qed.

Theorem PA_partial_subst_variable_case (n : nat) (k : nat) (s : Vector.t nat n -> subst L_arith) (x : ivar) (CLOSED : forall xs : Vector.t nat n, forall z : ivar, forall r : subst L_arith, subst_trm r (s xs z) = s xs z) (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs z))) (TRACE : forall z : ivar, forall r : Vector.t nat n -> subst L_arith, forall sigma : Vector.t nat n -> nat, isPR n sigma -> isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (r xs) (sigma xs) (s xs z))))
  (VARIABLE : forall z : ivar, forall r : Vector.t nat n -> subst L_arith, forall sigma : Vector.t nat n -> nat, forall PR_sigma : isPR n sigma, substituted_trace_case n (isPR_program PR_sigma) (isPR_program (PR z)) (isPR_program (PR z)) (isPR_program (TRACE z r sigma PR_sigma)))
  : substituted_trace_case n (isPR_program (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k))) (isPR_program (isPR_partial_subst n k s x PR)) (isPR_program (isPR_partial_subst_after n k s x CLOSED PR)) (isPR_program (isPR_partial_subst_trace n k s x PR TRACE)).
Proof.
  unfold isPR_partial_subst, isPR_partial_subst_after, isPR_partial_subst_trace, partial_subst. destruct (x <? k); rewrite isPR_program_ext.
  - eapply VARIABLE.
  - eapply PA_substituted_trace_static_case with (c := code_trm (Var_trm x)).
    eapply PA_trm_trace_case with (s := fun xs : Vector.t nat n => one_subst k (s xs k)) (sigma := fun xs : Vector.t nat n => one_sigma k (s xs k)) (PR := fun z : ivar => isPR_one_subst_trm n k (fun xs : Vector.t nat n => s xs k) z (PR k)) (PR_sigma := isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k)) (t := Var_trm x).
    intros ps ins sigma x' c LEN SIGMA VALUE. eapply PA_one_lookup; [exact LEN | exact SIGMA | exact VALUE].
Qed.

Lemma isPR_quantifier_free_subst_program_ext (n : nat) (r : Vector.t nat n -> subst L_arith) (r' : Vector.t nat n -> subst L_arith) (p : frm L_arith) (QFREE : quantifier_free p = true) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r xs x))) (PR' : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (r' xs x)))
  (SAME : forall x : ivar, isPR_program (PR x) = isPR_program (PR' x))
  : isPR_program (isPR_quantifier_free_subst n r p QFREE PR) = isPR_program (isPR_quantifier_free_subst n r' p QFREE PR').
Proof.
  revert QFREE. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros QFREE; cbn [isPR_quantifier_free_subst].
  - assert (EQ : isPR_program (isPR_code_subst_trms n r _ ts PR) = isPR_program (isPR_code_subst_trms n r' _ ts PR')) by now eapply isPR_code_subst_trms_program_ext.
    destruct (isPR_code_subst_trms n r _ ts PR) as [q SPEC], (isPR_code_subst_trms n r' _ ts PR') as [q' SPEC']. simpl in EQ. subst q'.
    unfold isPR_node. destruct (isPR_const n 5), isPR2_lcode_cons. reflexivity.
  - assert (EQ : isPR_program (isPR_code_subst_trm n r t PR) = isPR_program (isPR_code_subst_trm n r' t PR')) by now eapply isPR_code_subst_trm_program_ext.
    assert (EQ' : isPR_program (isPR_code_subst_trm n r t' PR) = isPR_program (isPR_code_subst_trm n r' t' PR')) by now eapply isPR_code_subst_trm_program_ext.
    destruct (isPR_code_subst_trm n r t PR) as [q SPEC], (isPR_code_subst_trm n r' t PR') as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_code_subst_trm n r t' PR) as [q' SPEC''], (isPR_code_subst_trm n r' t' PR') as [q'' SPEC''']. simpl in EQ'. subst q''.
    unfold isPR_node, isPR_encode_cons. destruct (isPR_const n 6), (isPR_const n 0), isPR2_lcode_cons. reflexivity.
  - obtain EQ with QFREE by IH. clear IH.
    destruct (isPR_quantifier_free_subst n r p QFREE PR) as [q SPEC], (isPR_quantifier_free_subst n r' p QFREE PR') as [q' SPEC']. simpl in EQ. subst q'.
    unfold isPR_node, isPR_encode_cons. destruct (isPR_const n 7), (isPR_const n 0), isPR2_lcode_cons. reflexivity.
  - set (QFREE' := quantifier_free_imp_l p p' QFREE). set (QFREE'' := quantifier_free_imp_r p p' QFREE). fold QFREE' QFREE''.
    obtain EQ with QFREE' by IH. obtain EQ' with QFREE'' by IH'. clear IH IH'.
    destruct (isPR_quantifier_free_subst n r p QFREE' PR) as [q SPEC], (isPR_quantifier_free_subst n r' p QFREE' PR') as [q' SPEC']. simpl in EQ. subst q'.
    destruct (isPR_quantifier_free_subst n r p' QFREE'' PR) as [q' SPEC''], (isPR_quantifier_free_subst n r' p' QFREE'' PR') as [q'' SPEC''']. simpl in EQ'. subst q''.
    unfold isPR_node, isPR_encode_cons. destruct (isPR_const n 8), (isPR_const n 0), isPR2_lcode_cons. reflexivity.
  - discriminate QFREE.
Qed.

Lemma isPR_partial_subst_after_program (n : nat) (k : nat) (s : Vector.t nat n -> subst L_arith) (x : ivar) (CLOSED : forall xs : Vector.t nat n, forall z : ivar, forall r : subst L_arith, subst_trm r (s xs z) = s xs z) (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs z)))
  : isPR_program (isPR_partial_subst_after n k s x CLOSED PR) = isPR_program (isPR_partial_subst n (S k) s x PR).
Proof.
  unfold isPR_partial_subst_after, isPR_partial_subst, partial_subst. destruct (x <? k) eqn: LT; rewrite isPR_program_ext.
  - assert (LT' : (x <? S k) = true) by now rewrite Nat.ltb_lt in *; lia.
    rewrite LT'. reflexivity.
  - unfold isPR_one_subst_trm. destruct (Nat.eq_dec x k) as [EQ | NE].
    + subst x. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext.
      assert (LT' : (k <? S k) = true) by now rewrite Nat.ltb_lt; lia.
      rewrite LT'. reflexivity.
    + rewrite isPR_program_ext. assert (LT' : (x <? S k) = false) by now rewrite Nat.ltb_ge in *; lia.
      rewrite LT'. reflexivity.
Qed.

Lemma PA_node_single_factory_case (ps : list (frm L_arith)) (n : nat) (tag : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (ins : list (trm L_arith)) (c : trm L_arith) (C : frm L_arith)
  (LEN : length ins = n)
  (PROVE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_node n tag (fun xs : Vector.t nat n => [f xs]) (isPR_encode_cons n f (fun _ : Vector.t nat n => []) PR (isPR_const n 0))))) ins c)
  (CASE : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall t : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR)) ins t -> PA_context ps' ⊢ program_at (node1_program tag) [t] c -> PA_context ps' ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold isPR_node, isPR_encode_cons in PROVE.
  eapply PA_program_compose_const_case with (PROVE := PROVE); [exact LEN | ]. intros ps' EXTENDS cs REST NODE.
  eapply PA_program_compose2_case with (PROVE := REST); [exact LEN | ]. intros ps'' EXTENDS' t cs' VALUE NIL CONS.
  eapply CASE with (t := t).
  - intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN.
  - exact VALUE.
  - eapply PA_node1_intro with (cs := cs).
    + eapply program_binary_transport with (t := t) (u := cs'); [eapply EquationI | | exact CONS]. eapply PA_program_const_result with (c := 0); [exact LEN | exact NIL].
    + eapply extend_proves; [exact EXTENDS' | exact NODE].
Qed.

Lemma PA_quantifier_free_subst_valid (n : nat) (s : Vector.t nat n -> subst L_arith) (p : frm L_arith) (QFREE : quantifier_free p = true) (PR : forall x : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs x)))
  (VALID : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c -> PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero))
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n s p QFREE PR))) ins c -> PA_context ps ⊢ program_at frm_value_program [c] (Succ Zero).
Proof.
  revert QFREE. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros QFREE ps ins c LEN CODE.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. cbn [isPR_quantifier_free_subst isPR_code_subst_trms] in CODE.
    eapply PA_node_pair_factory_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' c'' VALUE VALUE' NODE.
    eapply PA_frm_value_atomic with (tag := 5) (c' := c') (c'' := c''); [now left | exact NODE | | ].
    + eapply PA_trm_check_intro. eapply PA_code_subst_trm_valid with (VALID := VALID); [exact LEN | exact VALUE].
    + eapply PA_trm_check_intro. eapply PA_code_subst_trm_valid with (VALID := VALID); [exact LEN | exact VALUE'].
  - cbn [isPR_quantifier_free_subst] in CODE. eapply PA_node_pair_factory_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' c'' VALUE VALUE' NODE.
    eapply PA_frm_value_atomic with (tag := 6) (c' := c') (c'' := c''); [now right | exact NODE | | ].
    + eapply PA_trm_check_intro. eapply PA_code_subst_trm_valid with (VALID := VALID); [exact LEN | exact VALUE].
    + eapply PA_trm_check_intro. eapply PA_code_subst_trm_valid with (VALID := VALID); [exact LEN | exact VALUE'].
  - cbn [isPR_quantifier_free_subst] in CODE. eapply PA_node_single_factory_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' VALUE NODE.
    eapply PA_frm_value_neg with (c' := c'); [exact NODE | ]. eapply IH; [exact LEN | exact VALUE].
  - cbn [isPR_quantifier_free_subst] in CODE. eapply PA_node_pair_factory_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS c' c'' VALUE VALUE' NODE.
    eapply PA_frm_value_imp with (c' := c') (c'' := c''); [exact NODE | | ].
    + eapply IH; [exact LEN | exact VALUE].
    + eapply IH'; [exact LEN | exact VALUE'].
  - discriminate QFREE.
Qed.

Section PARTIAL_INSTANTIATION.

Context (n : nat) (s : Vector.t nat n -> subst L_arith).
Context (CLOSED : forall xs : Vector.t nat n, forall z : ivar, forall r : subst L_arith, subst_trm r (s xs z) = s xs z).
Context (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => code_trm (s xs z))).
Context (TRACE : forall z : ivar, forall r : Vector.t nat n -> subst L_arith, forall sigma : Vector.t nat n -> nat, isPR n sigma -> isPR n (fun xs : Vector.t nat n => encode_list id (trm_trace (r xs) (sigma xs) (s xs z)))).
Context (VARIABLE : forall z : ivar, forall r : Vector.t nat n -> subst L_arith, forall sigma : Vector.t nat n -> nat, forall PR_sigma : isPR n sigma, substituted_trace_case n (isPR_program PR_sigma) (isPR_program (PR z)) (isPR_program (PR z)) (isPR_program (TRACE z r sigma PR_sigma))).

Corollary isPR_partial_frm_result_program (k : nat) (p : frm L_arith) (QFREE : quantifier_free p = true)
  : isPR_program (isPR_substituted_frm_result n (fun xs : Vector.t nat n => partial_subst k (s xs)) (fun xs : Vector.t nat n => one_subst k (s xs k)) p QFREE (fun x : ivar => isPR_partial_subst_after n k s x CLOSED PR)) = isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst (S k) (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n (S k) s x PR)).
Proof.
  unfold isPR_substituted_frm_result. rewrite isPR_program_ext. eapply isPR_quantifier_free_subst_program_ext. intros x. eapply isPR_partial_subst_after_program.
Qed.

Corollary PA_partial_frm_trace_case (k : nat) (p : frm L_arith) (QFREE : quantifier_free p = true)
  : substituted_trace_case n (isPR_program (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k))) (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR))) (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst (S k) (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n (S k) s x PR))) (isPR_program (isPR_substituted_frm_trace n (fun xs : Vector.t nat n => partial_subst k (s xs)) (fun xs : Vector.t nat n => one_subst k (s xs k)) (fun xs : Vector.t nat n => one_sigma k (s xs k)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR) (fun x : ivar => isPR_partial_subst_after n k s x CLOSED PR) (fun x : ivar => isPR_partial_subst_trace n k s x PR TRACE) (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k)))).
Proof.
  pose proof (isPR_partial_frm_result_program k p QFREE) as EQ. rewrite <- EQ at 1. eapply PA_substituted_frm_trace_case. intros x. eapply PA_partial_subst_variable_case. exact VARIABLE.
Qed.

Theorem PA_partial_frm_trace_check (ps : list (frm L_arith)) (k : nat) (p : frm L_arith) (QFREE : quantifier_free p = true) (ins : list (trm L_arith)) (sigma : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (tr : trm L_arith)
  (LEN : length ins = n)
  (SIGMA : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k)))) ins sigma)
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR)))) ins c)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst (S k) (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n (S k) s x PR)))) ins c')
  (TRACES : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_frm_trace n (fun xs : Vector.t nat n => partial_subst k (s xs)) (fun xs : Vector.t nat n => one_subst k (s xs k)) (fun xs : Vector.t nat n => one_sigma k (s xs k)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR) (fun x : ivar => isPR_partial_subst_after n k s x CLOSED PR) (fun x : ivar => isPR_partial_subst_trace n k s x PR TRACE) (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k))))) ins tr)
  : PA_context ps ⊢ program_at subst_check_program [sigma; c; c'; tr] (Succ Zero).
Proof.
  assert (PROPERTIES : PA_context ps ⊢ Con_frm (program_at has_entry_program [tr; sigma; c; c'] (Succ Zero)) (trace_fragment_at tr)).
  { eapply PA_substituted_trace_properties; [ | exact LEN | exact SIGMA | exact SOURCE | exact VALUE | exact TRACES]. eapply PA_partial_frm_trace_case. }
  eapply PA_trace_fragment_check.
  - eapply ConjunctionE2. exact PROPERTIES.
  - eapply ConjunctionE1. exact PROPERTIES.
Qed.

Context (VALID : forall ps : list (frm L_arith), forall ins : list (trm L_arith), forall x : ivar, forall c : trm L_arith, length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR x))) ins c -> PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero)).

Lemma PA_partial_subst_valid (ps : list (frm L_arith)) (k : nat) (x : ivar) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_partial_subst n k s x PR))) ins c)
  : PA_context ps ⊢ program_at trm_value_program [c] (Succ Zero).
Proof.
  unfold isPR_partial_subst, partial_subst in VALUE. destruct (x <? k).
  - eapply VALID; [exact LEN | exact VALUE].
  - eapply PA_program_result_check with (p := const_program n (code_trm (Var_trm x))) (ins := ins) (c' := numeral (code_trm (Var_trm x))); [exact LEN | exact VALUE | | ].
    + eapply PA_program_const_value. exact LEN.
    + eapply PA_trm_value_var with (x := numeral x). eapply PA_program_numeral with (p := node1_program 0) (xs := VCons 0 x VNil) (m := code_trm (Var_trm x)). eapply fromPrimRec_good. eapply isPR_program_spec.
Qed.

Corollary PA_partial_frm_valid (ps : list (frm L_arith)) (k : nat) (p : frm L_arith) (QFREE : quantifier_free p = true) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR)))) ins c)
  : PA_context ps ⊢ program_at frm_check_program [c] (Succ Zero).
Proof.
  eapply PA_frm_check_intro. eapply PA_quantifier_free_subst_valid; [ | exact LEN | exact VALUE]. intros ps' ins' x c' LEN' VALUE'. eapply PA_partial_subst_valid; [exact LEN' | exact VALUE'].
Qed.

Lemma PA_FA1_partial_factory_intro (ps : list (frm L_arith)) (k : nat) (p : frm L_arith) (QFREE : quantifier_free p = true) (ins : list (trm L_arith)) (c : trm L_arith) (t : trm L_arith) (c' : trm L_arith) (tr : trm L_arith) (cs : trm L_arith) (q : trm L_arith)
  (LEN : length ins = n)
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR)))) ins c)
  (TERM : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (PR k))) ins t)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst (S k) (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n (S k) s x PR)))) ins c')
  (TRACES : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_frm_trace n (fun xs : Vector.t nat n => partial_subst k (s xs)) (fun xs : Vector.t nat n => one_subst k (s xs k)) (fun xs : Vector.t nat n => one_sigma k (s xs k)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR) (fun x : ivar => isPR_partial_subst_after n k s x CLOSED PR) (fun x : ivar => isPR_partial_subst_trace n k s x PR TRACE) (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k))))) ins tr)
  (FIELDS : list_code ps [c; numeral k; t; c'; tr] cs)
  (NODE : PA_context ps ⊢ program_at list_cons_program [numeral 6; cs] q)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_FA1_partial_code n k p s QFREE CLOSED PR TRACE))) ins q.
Proof.
  inv FIELDS. rename c0 into cs'. rename CONS into CONS'. rename TAIL into FIELDS.
  inv FIELDS. rename c0 into cs''. rename CONS into CONS''. rename TAIL into FIELDS.
  inv FIELDS. rename c0 into cs'''. rename CONS into CONS'''. rename TAIL into FIELDS.
  inv FIELDS. rename c0 into cs''''. rename CONS into CONS''''. rename TAIL into FIELDS.
  inv FIELDS. rename c0 into cs'''''. rename CONS into CONS'''''. rename TAIL into FIELDS.
  inv FIELDS. unfold isPR_FA1_partial_code, isPR_node, isPR_encode_cons.
  eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral 6) (t' := cs); [reflexivity | | | exact NODE].
  - eapply PA_program_const_value. reflexivity.
  - eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c) (t' := cs'); [reflexivity | exact SOURCE | | exact CONS'].
    eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := numeral k) (t' := cs''); [reflexivity | | | exact CONS''].
    + eapply PA_program_const_value. reflexivity.
    + eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := t) (t' := cs'''); [reflexivity | exact TERM | | exact CONS'''].
      eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := c') (t' := cs''''); [reflexivity | | | exact CONS''''].
      * rewrite isPR_program_ext. exact VALUE.
      * eapply PA_program_compose2 with (PR_f := isPR2_lcode_cons) (t := tr) (t' := cs'''''); [reflexivity | exact TRACES | | exact CONS'''''].
        eapply program_at_output with (out := Zero); [reflexivity | | ].
        { eapply proves_symmetry. exact NIL. }
        { eapply PA_program_const_value. reflexivity. }
Qed.

Theorem PA_FA1_partial_code_proof (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (k : nat) (p : frm L_arith) (QFREE : quantifier_free p = true) (ins : list (trm L_arith)) (q : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (all : trm L_arith) (imp : trm L_arith) (r : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_FA1_partial_code n k p s QFREE CLOSED PR TRACE))) ins q)
  (SOURCE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR)))) ins c)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst (S k) (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n (S k) s x PR)))) ins c')
  (ALL : PA_context ps ⊢ program_at (node2_program 9) [numeral k; c] all)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [all; c'] imp)
  (RES : PA_context ps ⊢ program_at res_program [Zero; imp] r)
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r.
Proof.
  eapply PA_program_total_case with (p := isPR_program (PR k)) (ins := ins); [exact LEN | ]. intros t.
  eapply PA_program_total_case with (p := isPR_program (isPR_substituted_frm_trace n (fun xs : Vector.t nat n => partial_subst k (s xs)) (fun xs : Vector.t nat n => one_subst k (s xs k)) (fun xs : Vector.t nat n => one_sigma k (s xs k)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR) (fun x : ivar => isPR_partial_subst_after n k s x CLOSED PR) (fun x : ivar => isPR_partial_subst_trace n k s x PR TRACE) (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k)))) (ins := ins); [exact LEN | ]. intros tr.
  eapply PA_program_total_case with (p := isPR_program isPR2_cpInv) (ins := [numeral k; t]); [reflexivity | ]. intros e.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [e; Zero]); [reflexivity | ]. intros sigma.
  set (ps' := program_at list_cons_program [e; Zero] sigma :: program_at pair_program [numeral k; t] e :: program_at (fromPrimRec (isPR_program (isPR_substituted_frm_trace n (fun xs : Vector.t nat n => partial_subst k (s xs)) (fun xs : Vector.t nat n => one_subst k (s xs k)) (fun xs : Vector.t nat n => one_sigma k (s xs k)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR) (fun x : ivar => isPR_partial_subst_after n k s x CLOSED PR) (fun x : ivar => isPR_partial_subst_trace n k s x PR TRACE) (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k))))) ins tr :: program_at (fromPrimRec (isPR_program (PR k))) ins t :: ps).
  change (PA_context ps' ⊢ program_at (proof_check_program ax PR_ax) [q] r).
  assert (TERM : PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (PR k))) ins t).
  { do 3 eapply proves_insert. eapply proves_insert_hyp. }
  assert (TRACES : PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_substituted_frm_trace n (fun xs : Vector.t nat n => partial_subst k (s xs)) (fun xs : Vector.t nat n => one_subst k (s xs k)) (fun xs : Vector.t nat n => one_sigma k (s xs k)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR) (fun x : ivar => isPR_partial_subst_after n k s x CLOSED PR) (fun x : ivar => isPR_partial_subst_trace n k s x PR TRACE) (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k))))) ins tr).
  { do 2 eapply proves_insert. eapply proves_insert_hyp. }
  assert (SIGMA : PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR_one_sigma n k (fun xs : Vector.t nat n => s xs k) (PR k)))) ins sigma).
  { eapply PA_one_sigma_intro_value with (r := t) (e := e); [exact LEN | exact TERM | | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp. }
  assert (SIGMA' : PA_context ps' ⊢ program_at one_sigma_program [numeral k; t] sigma).
  { eapply PeanoProofRules.PA_one_sigma_intro with (e := e); [ | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp. }
  eapply PA_list_code_total_case with (xs := [c; numeral k; t; c'; tr]). intros ps'' EXTENDS cs FIELDS.
  eapply PA_program_total_case with (p := isPR_program isPR2_lcode_cons) (ins := [numeral 6; cs]); [reflexivity | ]. intros q'.
  set (ps''' := program_at list_cons_program [numeral 6; cs] q' :: ps'').
  change (PA_context ps''' ⊢ program_at (proof_check_program ax PR_ax) [q] r).
  assert (LIFT : E.isSubsetOf (PA_context ps') (PA_context ps''')).
  { intros p' IN. right. eapply EXTENDS. exact IN. }
  assert (LIFT' : E.isSubsetOf (PA_context ps) (PA_context ps''')).
  { intros p' IN. eapply LIFT. do 4 right. exact IN. }
  assert (FIELDS' : list_code ps''' [c; numeral k; t; c'; tr] cs).
  { eapply list_code_extends; [ | exact FIELDS]. intros p' IN. now right. }
  eapply PA_program_result_check with (p := fromPrimRec (isPR_program (isPR_FA1_partial_code n k p s QFREE CLOSED PR TRACE))) (ins := ins) (c' := q'); [exact LEN | | | ].
  - eapply extend_proves; [exact LIFT' | exact CODE].
  - eapply PA_FA1_partial_factory_intro with (c := c) (t := t) (c' := c') (tr := tr) (cs := cs); [exact LEN | | | | | exact FIELDS' | eapply proves_insert_hyp].
    + eapply extend_proves; [exact LIFT' | exact SOURCE].
    + eapply extend_proves; [exact LIFT | exact TERM].
    + eapply extend_proves; [exact LIFT' | exact VALUE].
    + eapply extend_proves; [exact LIFT | exact TRACES].
  - eapply PA_proof_FA1_intro with (c := c) (x := numeral k) (t := t) (c' := c') (tr := tr) (sigma := sigma) (all := all) (imp := imp).
    + eapply extend_proves; [exact LIFT' | ]. eapply PA_partial_frm_valid; [exact LEN | exact SOURCE].
    + eapply extend_proves; [exact LIFT | ]. eapply PA_trm_check_intro. eapply VALID; [exact LEN | exact TERM].
    + eapply extend_proves; [exact LIFT | exact SIGMA'].
    + eapply PA_partial_frm_trace_check; [exact LEN | | | | ].
      * eapply extend_proves; [exact LIFT | exact SIGMA].
      * eapply extend_proves; [exact LIFT' | exact SOURCE].
      * eapply extend_proves; [exact LIFT' | exact VALUE].
      * eapply extend_proves; [exact LIFT | exact TRACES].
    + eapply extend_proves; [exact LIFT' | exact ALL].
    + eapply extend_proves; [exact LIFT' | exact IMP].
    + eapply PA_node_list_tag. eapply proves_insert_hyp.
    + eapply PA_node_list_arity with (xs := [c; numeral k; t; c'; tr]); [exact FIELDS' | eapply proves_insert_hyp].
    + eapply PA_node_list_child with (xs := [c; numeral k; t; c'; tr]) (i := 0); [exact FIELDS' | eapply proves_insert_hyp | ]. simpl. lia.
    + eapply PA_node_list_child with (xs := [c; numeral k; t; c'; tr]) (i := 1); [exact FIELDS' | eapply proves_insert_hyp | ]. simpl. lia.
    + eapply PA_node_list_child with (xs := [c; numeral k; t; c'; tr]) (i := 2); [exact FIELDS' | eapply proves_insert_hyp | ]. simpl. lia.
    + eapply PA_node_list_child with (xs := [c; numeral k; t; c'; tr]) (i := 3); [exact FIELDS' | eapply proves_insert_hyp | ]. simpl. lia.
    + eapply PA_node_list_child with (xs := [c; numeral k; t; c'; tr]) (i := 4); [exact FIELDS' | eapply proves_insert_hyp | ]. simpl. lia.
    + eapply extend_proves; [exact LIFT' | exact RES].
Qed.

Fixpoint PA_partial_trm_zero (t : trm L_arith) {struct t}
  : forall ps : list (frm L_arith), forall ins : list (trm L_arith), length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => partial_subst 0 (s xs)) t (fun x : ivar => isPR_partial_subst n 0 s x PR)))) ins (numeral (code_trm t))
with PA_partial_trms_zero (m : nat) (ts : trms L_arith m) {struct ts}
  : trms_all (fun t : trm L_arith => forall ps : list (frm L_arith), forall ins : list (trm L_arith), length ins = n -> PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => partial_subst 0 (s xs)) t (fun x : ivar => isPR_partial_subst n 0 s x PR)))) ins (numeral (code_trm t))) ts.
Proof.
  - destruct t as [x | f ts | a]; intros ps ins LEN.
    + cbn [isPR_code_subst_trm]. unfold isPR_partial_subst, partial_subst. destruct x.
      * change (PA_context ps ⊢ program_at (const_program n (code_trm (Var_trm 0))) ins (numeral (code_trm (Var_trm 0)))). eapply PA_program_const_value. exact LEN.
      * change (PA_context ps ⊢ program_at (const_program n (code_trm (Var_trm (S x)))) ins (numeral (code_trm (Var_trm (S x))))). eapply PA_program_const_value. exact LEN.
    + pose proof (PA_partial_trms_zero _ ts) as IH. destruct f.
      * pose proof (trms1_inv ts) as (t & EQ). subst ts. simpl trms_all in IH. destruct IH as [IH _].
        eapply PA_code_subst_succ_intro with (c := numeral (code_trm t)); [exact LEN | | ].
        { eapply IH. exact LEN. }
        { eapply PA_program_numeral with (p := node1_program 2) (xs := VCons 0 (code_trm t) VNil) (m := code_trm (Succ t)). eapply fromPrimRec_good. eapply isPR_program_spec. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IH. destruct IH as (IH & IH' & _).
        eapply PA_code_subst_plus_intro with (c := numeral (code_trm t)) (c' := numeral (code_trm t')); [exact LEN | | | ].
        { eapply IH. exact LEN. }
        { eapply IH'. exact LEN. }
        { eapply PA_program_numeral with (p := node2_program 3) (xs := VCons 1 (code_trm t) (VCons 0 (code_trm t') VNil)) (m := code_trm (Plus t t')). eapply fromPrimRec_good. eapply isPR_program_spec. }
      * pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. simpl trms_all in IH. destruct IH as (IH & IH' & _).
        eapply PA_code_subst_mult_intro with (c := numeral (code_trm t)) (c' := numeral (code_trm t')); [exact LEN | | | ].
        { eapply IH. exact LEN. }
        { eapply IH'. exact LEN. }
        { eapply PA_program_numeral with (p := node2_program 4) (xs := VCons 1 (code_trm t) (VCons 0 (code_trm t') VNil)) (m := code_trm (Mult t t')). eapply fromPrimRec_good. eapply isPR_program_spec. }
    + destruct a. change (PA_context ps ⊢ program_at (const_program n (code_trm Zero)) ins (numeral (code_trm Zero))). eapply PA_program_const_value. exact LEN.
  - destruct ts as [ | m t ts]; simpl trms_all; [exact I | ]. split; [eapply PA_partial_trm_zero | eapply PA_partial_trms_zero].
Qed.

Lemma PA_partial_frm_zero (ps : list (frm L_arith)) (p : frm L_arith) (QFREE : quantifier_free p = true) (ins : list (trm L_arith))
  (LEN : length ins = n)
  : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst 0 (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n 0 s x PR)))) ins (numeral (code_frm p)).
Proof.
  revert QFREE. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros QFREE.
  - destruct R. pose proof (trms2_inv ts) as (t & t' & EQ). subst ts. cbn [isPR_quantifier_free_subst isPR_code_subst_trms].
    eapply PA_node_pair_factory_intro with (t := numeral (code_trm t)) (t' := numeral (code_trm t')); [exact LEN | | | ].
    + eapply PA_partial_trm_zero. exact LEN.
    + eapply PA_partial_trm_zero. exact LEN.
    + eapply PA_program_numeral with (p := node2_program 5) (xs := VCons 1 (code_trm t) (VCons 0 (code_trm t') VNil)) (m := code_frm (Lt t t')). eapply fromPrimRec_good. eapply isPR_program_spec.
  - cbn [isPR_quantifier_free_subst]. eapply PA_node_pair_factory_intro with (t := numeral (code_trm t)) (t' := numeral (code_trm t')); [exact LEN | | | ].
    + eapply PA_partial_trm_zero. exact LEN.
    + eapply PA_partial_trm_zero. exact LEN.
    + eapply PA_program_numeral with (p := node2_program 6) (xs := VCons 1 (code_trm t) (VCons 0 (code_trm t') VNil)) (m := code_frm (Eqn_frm t t')). eapply fromPrimRec_good. eapply isPR_program_spec.
  - cbn [isPR_quantifier_free_subst]. eapply PA_node_single_factory_intro with (t := numeral (code_frm p)); [exact LEN | eapply IH | ].
    eapply PA_program_numeral with (p := node1_program 7) (xs := VCons 0 (code_frm p) VNil) (m := code_frm (Neg_frm p)). eapply fromPrimRec_good. eapply isPR_program_spec.
  - cbn [isPR_quantifier_free_subst]. eapply PA_node_pair_factory_intro with (t := numeral (code_frm p)) (t' := numeral (code_frm p')); [exact LEN | eapply IH | eapply IH' | ].
    eapply PA_program_numeral with (p := node2_program 8) (xs := VCons 1 (code_frm p) (VCons 0 (code_frm p') VNil)) (m := code_frm (Imp_frm p p')). eapply fromPrimRec_good. eapply isPR_program_spec.
  - discriminate QFREE.
Qed.

Theorem PA_instantiate_code_proof (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (k : nat) (p : frm L_arith) (QFREE : quantifier_free p = true) (f : Vector.t nat n -> nat) (PR_f : isPR n f) (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (hs : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_instantiate_code n k p s f QFREE CLOSED PR TRACE PR_f))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) ins q')
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q'] r)
  (RES : PA_context ps ⊢ program_at res_program [hs; numeral (code_frm p)] r)
  (FREE : forall x : ivar, x < k -> PA_context ps ⊢ program_at hyps_free_program [numeral x; hs] (Succ Zero))
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR)))) ins c)
  (RES' : PA_context ps ⊢ program_at res_program [hs; c] r')
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r'.
Proof.
  revert ps ins q q' r r' hs c LEN CODE INPUT CHECK RES FREE VALUE RES'. induction k as [ | k IH]; intros ps ins q q' r r' hs c LEN CODE INPUT CHECK RES FREE VALUE RES'.
  - cbn [isPR_instantiate_code] in CODE.
    assert (EQ : PA_context ps ⊢ Eqn_frm c (numeral (code_frm p))).
    { eapply ImplicationE.
      - eapply ImplicationE; [ | exact VALUE]. eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
      - eapply PA_partial_frm_zero with (p := p) (QFREE := QFREE) (ins := ins). exact LEN.
    }
    assert (RES'' : PA_context ps ⊢ program_at res_program [hs; c] r).
    { eapply program_binary_transport with (t := hs) (u := numeral (code_frm p)); [eapply EquationI | | exact RES]. eapply proves_symmetry. exact EQ. }
    eapply program_at_output with (out := r); [reflexivity | | ].
    + eapply ImplicationE; [ | exact RES']. eapply ImplicationE; [ | exact RES'']. eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    + eapply PA_program_result_check with (p := fromPrimRec (isPR_program PR_f)) (ins := ins) (c' := q'); [exact LEN | exact CODE | exact INPUT | exact CHECK].
  - cbn [isPR_instantiate_code] in CODE. eapply PA_node_pair_factory_case with (PROVE := CODE); [exact LEN | ].
    intros ps' EXTENDS q'' q''' FA1 GEN MP.
    eapply PA_node_pair_factory_case with (PROVE := GEN); [exact LEN | ]. intros ps'' EXTENDS' q'''' x INPUT' BINDER NODE.
    eapply PA_program_total_case with (p := isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR))) (ins := ins); [exact LEN | ]. intros c'.
    eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [hs; c']); [reflexivity | ]. intros r''.
    eapply PA_program_total_case with (p := isPR_program (isPR2_node2 9)) (ins := [numeral k; c']); [reflexivity | ]. intros all.
    eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [hs; all]); [reflexivity | ]. intros r'''.
    eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [all; c]); [reflexivity | ]. intros imp.
    eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [Zero; imp]); [reflexivity | ]. intros r''''.
    set (ps''' := program_at res_program [Zero; imp] r'''' :: program_at (node2_program 8) [all; c] imp :: program_at res_program [hs; all] r''' :: program_at (node2_program 9) [numeral k; c'] all :: program_at res_program [hs; c'] r'' :: program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR)))) ins c' :: ps'').
    change (PA_context ps''' ⊢ program_at (proof_check_program ax PR_ax) [q] r').
    assert (LIFT : E.isSubsetOf (PA_context ps'') (PA_context ps''')).
    { intros p' IN. do 6 right. exact IN. }
    assert (LIFT' : E.isSubsetOf (PA_context ps') (PA_context ps''')).
    { intros p' IN. eapply LIFT. eapply EXTENDS'. exact IN. }
    assert (LIFT'' : E.isSubsetOf (PA_context ps) (PA_context ps''')).
    { intros p' IN. eapply LIFT'. eapply EXTENDS. exact IN. }
    assert (SOURCE : PA_context ps''' ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (s xs)) p QFREE (fun x : ivar => isPR_partial_subst n k s x PR)))) ins c').
    { do 5 eapply proves_insert. eapply proves_insert_hyp. }
    assert (RES'' : PA_context ps''' ⊢ program_at res_program [hs; c'] r'').
    { do 4 eapply proves_insert. eapply proves_insert_hyp. }
    assert (ALL : PA_context ps''' ⊢ program_at (node2_program 9) [numeral k; c'] all).
    { do 3 eapply proves_insert. eapply proves_insert_hyp. }
    assert (RES''' : PA_context ps''' ⊢ program_at res_program [hs; all] r''').
    { do 2 eapply proves_insert. eapply proves_insert_hyp. }
    assert (IMP : PA_context ps''' ⊢ program_at (node2_program 8) [all; c] imp).
    { eapply proves_insert. eapply proves_insert_hyp. }
    assert (CHECK' : PA_context ps''' ⊢ program_at (proof_check_program ax PR_ax) [q''''] r'').
    { eapply IH with (q' := q') (r := r) (hs := hs) (c := c'); [exact LEN | | | | | | exact SOURCE | exact RES''].
      - eapply extend_proves; [exact LIFT | exact INPUT'].
      - eapply extend_proves; [exact LIFT'' | exact INPUT].
      - eapply extend_proves; [exact LIFT'' | exact CHECK].
      - eapply extend_proves; [exact LIFT'' | exact RES].
      - intros z LT. eapply extend_proves; [exact LIFT'' | ]. eapply FREE. lia.
    }
    eapply PA_proof_MP_intro with (q := q'') (q' := q''') (r := r'''') (r' := r''') (hs := Zero) (hs' := hs) (hs'' := hs) (c := all) (c' := c) (imp := imp).
    + eapply PA_FA1_partial_code_proof with (k := k) (p := p) (QFREE := QFREE) (ins := ins) (c := c') (c' := c) (all := all) (imp := imp); [exact LEN | | exact SOURCE | | exact ALL | exact IMP | eapply proves_insert_hyp].
      * eapply extend_proves; [exact LIFT' | exact FA1].
      * eapply extend_proves; [exact LIFT'' | exact VALUE].
    + eapply PA_proof_GEN_intro with (q := q'''') (r := r'') (hs := hs) (c := c') (x := numeral k) (all := all); [exact CHECK' | exact RES'' | | exact ALL | | exact RES'''].
      * eapply extend_proves; [exact LIFT'' | ]. eapply FREE. lia.
      * eapply program_binary_transport with (t := q'''') (u := x); [eapply EquationI | | ].
        { eapply PA_program_const_result with (n := n) (c := k) (ins := ins); [exact LEN | ]. eapply extend_proves; [exact LIFT | exact BINDER]. }
        { eapply extend_proves; [exact LIFT | exact NODE]. }
    + eapply proves_insert_hyp.
    + exact RES'''.
    + exact IMP.
    + eapply PA_list_app_nil.
    + eapply extend_proves; [exact LIFT'' | exact RES'].
    + eapply extend_proves; [exact LIFT' | exact MP].
Qed.

End PARTIAL_INSTANTIATION.

Theorem PA_quoted_family_instance_code_proof (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (k : nat) (p : frm L_arith) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat) (f : Vector.t nat n -> nat) (QFREE : quantifier_free p = true) (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x)) (PR_f : isPR n f) (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (r : trm L_arith) (r' : trm L_arith) (hs : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quoted_family_instance_code n k p ts env f QFREE PR PR_f))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) ins q')
  (CHECK : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q'] r)
  (RES : PA_context ps ⊢ program_at res_program [hs; numeral (code_frm p)] r)
  (FREE : forall x : ivar, x < k -> PA_context ps ⊢ program_at hyps_free_program [numeral x; hs] (Succ Zero))
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (fun z : ivar => subst_trm (numeral_subst (env xs z)) (ts z))) p QFREE (fun x : ivar => isPR_partial_subst n k (fun xs : Vector.t nat n => fun z : ivar => subst_trm (numeral_subst (env xs z)) (ts z)) x (fun z : ivar => isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs z)) (ts z) (fun x' : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs z x') (PR z x'))))))) ins c)
  (RES' : PA_context ps ⊢ program_at res_program [hs; c] r')
  : PA_context ps ⊢ program_at (proof_check_program ax PR_ax) [q] r'.
Proof.
  unfold isPR_quoted_family_instance_code in CODE. eapply PA_instantiate_code_proof with (q' := q') (r := r) (hs := hs) (c := c); [ | | exact LEN | exact CODE | exact INPUT | exact CHECK | exact RES | exact FREE | exact VALUE | exact RES'].
  - intros z s sigma PR_sigma. eapply PA_quoted_trm_trace_case.
  - intros ps' ins' z c' LEN' VALUE'. eapply PA_code_subst_trm_valid; [ | exact LEN' | exact VALUE'].
    intros ps'' ins'' x c'' LEN'' VALUE''. unfold isPR_code_numeral in VALUE''. rewrite isPR_program_ext in VALUE''.
    eapply PA_program_compose1_case with (PROVE := VALUE''); [exact LEN'' | ]. intros ps''' EXTENDS t INPUT' NUMERAL. eapply PA_numeral_code_value. exact NUMERAL.
Qed.

Lemma PA_fixed_proof_closed (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (wit : frm L_arith -> nat) (hs : list (frm L_arith)) (p : frm L_arith) (pf : proof hs p)
  (AXIOMS : forall h : frm L_arith, In h hs -> ax (wit h) (code_frm h) = true)
  (CLOSED : forall h : frm L_arith, In h hs -> forall z : ivar, is_free_in_frm z h = false)
  : PA_context ps ⊢ closed_proof_at ax PR_ax (numeral (code_proof wit pf)) (numeral (code_frm p)).
Proof.
  eapply PA_closed_proof_intro with (hs := numeral (encode_list id (map code_frm hs))) (r := numeral (res (encode_list id (map code_frm hs)) (code_frm p))).
  - eapply PA_fixed_proof_code. exact AXIOMS.
  - eapply PA_program_numeral with (xs := VCons 1 (encode_list id (map code_frm hs)) (VCons 0 (code_frm p) VNil)). unfold res_program. eapply fromPrimRec_good. eapply isPR_program_spec.
  - eapply PA_closed_hyps_code. exact CLOSED.
Qed.

Lemma PA_Qproof_code_closed (ps : list (frm L_arith)) (q : nat) (p : frm L_arith)
  (PROOF : Qproof_code q p)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) (numeral q) (numeral (code_frm p)).
Proof.
  destruct PROOF as [hs pf AXIOMS <-]. eapply PA_fixed_proof_closed.
  - intros h IN. unfold ax_check, PA_axiomatization, PA_check. rewrite orb_true_iff. left. unfold Q_check. rewrite Q_codes_eq, lcode_memb_encode. eapply in_map. eapply AXIOMS. exact IN.
  - intros h IN z. eapply Q_is_not_free. rewrite in_ofTheory_Q_iff. eapply AXIOMS. exact IN.
Qed.

Theorem PA_quoted_family_instance_code_closed (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (k : nat) (p : frm L_arith) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat) (f : Vector.t nat n -> nat) (QFREE : quantifier_free p = true) (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x)) (PR_f : isPR n f) (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quoted_family_instance_code n k p ts env f QFREE PR PR_f))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) ins q')
  (PROVE : PA_context ps ⊢ closed_proof_at ax PR_ax q' (numeral (code_frm p)))
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (fun z : ivar => subst_trm (numeral_subst (env xs z)) (ts z))) p QFREE (fun x : ivar => isPR_partial_subst n k (fun xs : Vector.t nat n => fun z : ivar => subst_trm (numeral_subst (env xs z)) (ts z)) x (fun z : ivar => isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs z)) (ts z) (fun x' : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs z x') (PR z x'))))))) ins c)
  : PA_context ps ⊢ closed_proof_at ax PR_ax q c.
Proof.
  eapply PA_closed_proof_case with (PROVE := PROVE). intros hs r.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [hs; c]); [reflexivity | ]. intros r'.
  eapply PA_closed_proof_intro with (hs := hs) (r := r').
  - eapply PA_quoted_family_instance_code_proof with (q' := q') (r := r) (hs := hs) (c := c); [exact LEN | | | | | | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. exact CODE.
    + do 2 eapply proves_insert. exact INPUT.
    + eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
    + eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
    + intros x LT. eapply PA_closed_hyps_elim. eapply proves_insert. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact VALUE.
  - eapply proves_insert_hyp.
  - eapply proves_insert. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Theorem PA_quoted_instance_code_closed (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (k : nat) (p : frm L_arith) (ts : list (trm L_arith)) (env : Vector.t nat n -> ivar -> nat) (f : Vector.t nat n -> nat) (QFREE : quantifier_free p = true) (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z)) (PR_f : isPR n f) (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quoted_instance_code n k p ts env f QFREE PR PR_f))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR_f)) ins q')
  (PROVE : PA_context ps ⊢ closed_proof_at ax PR_ax q' (numeral (code_frm p)))
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (fun z : ivar => subst_trm (numeral_subst (env xs)) (nth z ts Zero))) p QFREE (fun x : ivar => isPR_partial_subst n k (fun xs : Vector.t nat n => fun z : ivar => subst_trm (numeral_subst (env xs)) (nth z ts Zero)) x (fun z : ivar => isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (nth z ts Zero) (fun x' : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x') (PR x'))))))) ins c)
  : PA_context ps ⊢ closed_proof_at ax PR_ax q c.
Proof.
  unfold isPR_quoted_instance_code in CODE.
  eapply PA_quoted_family_instance_code_closed with (q' := q'); [exact LEN | exact CODE | exact INPUT | exact PROVE | exact VALUE].
Qed.

#[local] Opaque isPR_quoted_instance_code isPR_quoted_family_instance_code.

Lemma PA_closed_proof_program_result (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (p : MuRec n) (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (VALUE : PA_context ps ⊢ program_at p ins q)
  (VALUE' : PA_context ps ⊢ program_at p ins q')
  (PROVE : PA_context ps ⊢ closed_proof_at ax PR_ax q c)
  : PA_context ps ⊢ closed_proof_at ax PR_ax q' c.
Proof.
  eapply PA_closed_proof_transport with (q := q) (c := c); [ | eapply EquationI | exact PROVE].
  eapply ImplicationE; [ | exact VALUE']. eapply ImplicationE; [ | exact VALUE]. eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. exact LEN.
Qed.

Lemma PA_closed_proof_MP_factory (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (q : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_node n 1 (fun xs : Vector.t nat n => [f xs; f' xs]) (isPR_encode_cons n f (fun xs : Vector.t nat n => [f' xs]) PR (isPR_encode_cons n f' (fun _ : Vector.t nat n => []) PR' (isPR_const n 0)))))) ins q)
  (FIRST : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall q' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR)) ins q' -> PA_context ps' ⊢ closed_proof_at ax PR_ax q' imp)
  (SECOND : forall ps' : list (frm L_arith), E.isSubsetOf (PA_context ps) (PA_context ps') -> forall q' : trm L_arith, PA_context ps' ⊢ program_at (fromPrimRec (isPR_program PR')) ins q' -> PA_context ps' ⊢ closed_proof_at ax PR_ax q' c)
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  : PA_context ps ⊢ closed_proof_at ax PR_ax q c'.
Proof.
  eapply PA_node_pair_factory_case with (PROVE := CODE); [exact LEN | ]. intros ps' EXTENDS q' q'' VALUE VALUE' NODE.
  eapply PA_closed_proof_MP with (q := q') (q' := q'') (c := c) (imp := imp); [ | | | exact NODE].
  - eapply FIRST; [exact EXTENDS | exact VALUE].
  - eapply SECOND; [exact EXTENDS | exact VALUE'].
  - eapply extend_proves; [exact EXTENDS | exact IMP].
Qed.

Theorem PA_numeral_AllE_code_closed (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (n : nat) (x : ivar) (p : frm L_arith) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (c : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_AllE_code n x p f f' PR PR'))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR')) ins q')
  (PROVE : PA_context ps ⊢ closed_proof_at ax PR_ax q' (numeral (code_frm (All_frm x p))))
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_subst_code n x p f PR))) ins c)
  : PA_context ps ⊢ closed_proof_at ax PR_ax q c.
Proof.
  eapply PA_closed_proof_case with (PROVE := PROVE). intros hs r.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [hs; c]); [reflexivity | ]. intros r'.
  eapply PA_closed_proof_intro with (hs := hs) (r := r').
  - eapply PA_numeral_AllE_code_proof with (q' := q') (r := r) (hs := hs); [exact LEN | | | | | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. exact CODE.
    + do 2 eapply proves_insert. exact INPUT.
    + eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
    + eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. exact VALUE.
  - eapply proves_insert_hyp.
  - eapply proves_insert. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Theorem PA_numeral_refl_closed (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (t : trm L_arith) (t' : trm L_arith) (q : trm L_arith) (c : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR1_numeral_refl_code)) [t] q)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] t')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [t'; t'] c)
  : PA_context ps ⊢ closed_proof_at ax PR_ax q c.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR2_res) (ins := [Zero; c]); [reflexivity | ]. intros r.
  eapply PA_closed_proof_intro with (hs := Zero) (r := r); [ | eapply proves_insert_hyp | eapply PA_closed_hyps_nil].
  eapply PA_numeral_refl_code_proof with (t := t) (c := c); [ | | eapply proves_insert_hyp].
  - eapply proves_insert. exact CODE.
  - eapply PA_numeral_refl_formula with (t := t'); [reflexivity | | ].
    + eapply PA_code_numeral_intro with (t := t); [reflexivity | | ].
      * eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply proves_insert. exact NUMERAL.
    + eapply proves_insert. exact EQN.
Qed.

End INSTANCE_CODE_PROOFS.

#[local] Opaque isPR_quoted_instance_code isPR_quoted_family_instance_code isPR_numeral_AllE_code isPR_const.

Theorem PA_numeral_add_zero_closed (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (q : trm L_arith) (c : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR1_numeral_add_zero_code)) [t] q)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] t')
  (PLUS : PA_context ps ⊢ program_at (node2_program 3) [t'; numeral (code_trm Zero)] u)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; t'] c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c.
Proof.
  unfold isPR1_numeral_add_zero_code in CODE.
  eapply PA_numeral_AllE_code_closed with (q' := numeral (node 0 [code_frm Q3_frm; 0])); [reflexivity | exact CODE | | | ].
  - eapply PA_program_const_value with (k := 1) (c := node 0 [code_frm Q3_frm; 0]). reflexivity.
  - eapply PA_Qproof_code_closed with (p := Q3_frm). eapply Qproof_code_axiom. unfold Q_frms. simpl. tauto.
  - unfold isPR_numeral_subst_code. cbn [isPR_code_subst_frm isPR_code_subst_trm isPR_code_subst_trms Plus Mult Zero].
    eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := u) (t' := t'); [reflexivity | | | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := t') (t' := numeral (code_trm Zero)); [reflexivity | | | exact PLUS].
      * unfold isPR_numeral_one_subst, isPR_one_subst_trm. simpl Nat.eq_dec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext.
        eapply PA_code_numeral_intro with (t := t); [reflexivity | | exact NUMERAL].
        eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_const_value with (k := 1) (c := node 1 []). reflexivity.
    + unfold isPR_numeral_one_subst, isPR_one_subst_trm. simpl Nat.eq_dec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext.
      eapply PA_code_numeral_intro with (t := t); [reflexivity | | exact NUMERAL].
      eapply PA_program_proj_value with (i := FZ). reflexivity.
Qed.

Theorem PA_numeral_mul_zero_closed (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (q : trm L_arith) (c : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR1_numeral_mul_zero_code)) [t] q)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] t')
  (MULT : PA_context ps ⊢ program_at (node2_program 4) [t'; numeral (code_trm Zero)] u)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; numeral (code_trm Zero)] c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c.
Proof.
  unfold isPR1_numeral_mul_zero_code in CODE.
  eapply PA_numeral_AllE_code_closed with (q' := numeral (node 0 [code_frm Q5_frm; 0])); [reflexivity | exact CODE | | | ].
  - eapply PA_program_const_value with (k := 1) (c := node 0 [code_frm Q5_frm; 0]). reflexivity.
  - eapply PA_Qproof_code_closed with (p := Q5_frm). eapply Qproof_code_axiom. unfold Q_frms. simpl. tauto.
  - unfold isPR_numeral_subst_code. cbn [isPR_code_subst_frm isPR_code_subst_trm isPR_code_subst_trms Plus Mult Zero].
    eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := u) (t' := numeral (code_trm Zero)); [reflexivity | | | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := t') (t' := numeral (code_trm Zero)); [reflexivity | | | exact MULT].
      * unfold isPR_numeral_one_subst, isPR_one_subst_trm. simpl Nat.eq_dec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext.
        eapply PA_code_numeral_intro with (t := t); [reflexivity | | exact NUMERAL].
        eapply PA_program_proj_value with (i := FZ). reflexivity.
      * eapply PA_program_const_value with (k := 1) (c := node 1 []). reflexivity.
    + eapply PA_program_const_value with (k := 1) (c := node 1 []). reflexivity.
Qed.

Theorem PA_quoted_family_instance_exists (ps : list (frm L_arith)) (n : nat) (k : nat) (p : frm L_arith) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat) (q : nat) (QFREE : quantifier_free p = true) (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (PROOF : Qproof_code q p)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (fun z : ivar => subst_trm (numeral_subst (env xs z)) (ts z))) p QFREE (fun x : ivar => isPR_partial_subst n k (fun xs : Vector.t nat n => fun z : ivar => subst_trm (numeral_subst (env xs z)) (ts z)) x (fun z : ivar => isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs z)) (ts z) (fun x' : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs z x') (PR z x'))))))) ins c)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR_quoted_family_instance_code n k p ts env (fun _ : Vector.t nat n => q) QFREE PR (isPR_const n q))) (ins := ins); [exact LEN | ]. intros q'.
  eapply PA_closed_proof_exists_intro with (q := q').
  eapply PA_quoted_family_instance_code_closed with (q' := numeral q); [exact LEN | eapply proves_insert_hyp | | | ].
  - eapply PA_program_const_value with (k := n) (c := q). exact LEN.
  - eapply PA_Qproof_code_closed. exact PROOF.
  - eapply proves_insert. exact VALUE.
Qed.

Theorem PA_quoted_family_theorem_exists (ps : list (frm L_arith)) (n : nat) (k : nat) (p : frm L_arith) (ts : ivar -> trm L_arith) (env : Vector.t nat n -> ivar -> ivar -> nat) (QFREE : quantifier_free p = true) (PR : forall z : ivar, forall x : ivar, isPR n (fun xs : Vector.t nat n => env xs z x)) (ins : list (trm L_arith)) (c : trm L_arith)
  (LEN : length ins = n)
  (PROVE : FolTheory.ofTheory Q ⊢ p)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quantifier_free_subst n (fun xs : Vector.t nat n => partial_subst k (fun z : ivar => subst_trm (numeral_subst (env xs z)) (ts z))) p QFREE (fun x : ivar => isPR_partial_subst n k (fun xs : Vector.t nat n => fun z : ivar => subst_trm (numeral_subst (env xs z)) (ts z)) x (fun z : ivar => isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs z)) (ts z) (fun x' : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs z x') (PR z x'))))))) ins c)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.
Proof.
  destruct PROVE as (ps' & INCL & [pf]).
  eapply PA_quoted_family_instance_exists with (q := code_proof (fun _ : frm L_arith => 0) pf); [exact LEN | | exact VALUE].
  eapply Qproof_code_typed. intros h IN. rewrite <- in_ofTheory_Q_iff. eapply INCL. exact IN.
Qed.

Theorem PA_numeral_refl_exists (ps : list (frm L_arith)) (ax : nat -> nat -> bool) (PR_ax : isPR2 (fun w : nat => fun c : nat => Nat.b2n (ax w c))) (t : trm L_arith) (u : trm L_arith) (c : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u] c)
  : PA_context ps ⊢ closed_proof_exists ax PR_ax c.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_refl_code) (ins := [t]); [reflexivity | ]. intros q.
  eapply PA_closed_proof_exists_intro with (q := q). eapply PA_numeral_refl_closed with (t := t) (t' := u); [eapply proves_insert_hyp | | ].
  - eapply proves_insert. exact NUMERAL.
  - eapply proves_insert. exact EQN.
Qed.
