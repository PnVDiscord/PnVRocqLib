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
Require Import PnV.Godel.PeanoSyntaxChecking.
Require Import PnV.Godel.PeanoNumeralProofs.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoProofRules.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.

(** ** Numeral evaluation *)

Definition transitivity_template : frm L_arith :=
  Imp_frm (Eqn_frm (Var_trm 0) (Var_trm 1)) (Imp_frm (Eqn_frm (Var_trm 1) (Var_trm 2)) (Eqn_frm (Var_trm 0) (Var_trm 2))).

Definition quoted_transitivity_code (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (env : ivar -> nat) : nat :=
  quoted_instance_code 3 transitivity_template [t; t'; t''] env (node 11 []).

Corollary isPR_quoted_transitivity_code (n : nat) (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (env : Vector.t nat n -> ivar -> nat)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  : isPR n (fun xs : Vector.t nat n => quoted_transitivity_code t t' t'' (env xs)).
Proof.
  unfold quoted_transitivity_code. eapply isPR_quoted_instance_code; [reflexivity | exact PR | eapply isPR_const].
Defined.

Definition quoted_succ_cong_code (t : trm L_arith) (t' : trm L_arith) (env : ivar -> nat) : nat :=
  quoted_instance_code 2 (Fun_eqAxm (L := L_arith) Succ_sym) [t; t'] env (node 12 [0]).

Corollary isPR_quoted_succ_cong_code (n : nat) (t : trm L_arith) (t' : trm L_arith) (env : Vector.t nat n -> ivar -> nat)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  : isPR n (fun xs : Vector.t nat n => quoted_succ_cong_code t t' (env xs)).
Proof.
  unfold quoted_succ_cong_code. eapply isPR_quoted_instance_code; [reflexivity | exact PR | eapply isPR_const].
Defined.

Definition quoted_plus_cong_code (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (t''' : trm L_arith) (env : ivar -> nat) : nat :=
  quoted_instance_code 4 (Fun_eqAxm (L := L_arith) Plus_sym) [t''; t'''; t; t'] env (node 12 [1]).

Corollary isPR_quoted_plus_cong_code (n : nat) (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (t''' : trm L_arith) (env : Vector.t nat n -> ivar -> nat)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  : isPR n (fun xs : Vector.t nat n => quoted_plus_cong_code t t' t'' t''' (env xs)).
Proof.
  unfold quoted_plus_cong_code. eapply isPR_quoted_instance_code; [reflexivity | exact PR | eapply isPR_const].
Defined.

Definition add_step_template : frm L_arith :=
  Eqn_frm (Plus (Var_trm 0) (Succ (Var_trm 1))) (Succ (Plus (Var_trm 0) (Var_trm 1))).

Definition add_step_open_code : nat :=
  open2_code 0 1 add_step_template (node 0 [code_frm Q4_frm; 0]).

Lemma add_step_open_code_correct
  : Qproof_code add_step_open_code add_step_template.
Proof.
  eapply Qproof_code_open2; [reflexivity | ]. eapply Qproof_code_axiom. unfold Q_frms. simpl. tauto.
Qed.

Definition quoted_add_step_code (t : trm L_arith) (t' : trm L_arith) (env : ivar -> nat) : nat :=
  quoted_instance_code 2 add_step_template [t; t'] env add_step_open_code.

Corollary isPR_quoted_add_step_code (n : nat) (t : trm L_arith) (t' : trm L_arith) (env : Vector.t nat n -> ivar -> nat)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  : isPR n (fun xs : Vector.t nat n => quoted_add_step_code t t' (env xs)).
Proof.
  unfold quoted_add_step_code. eapply isPR_quoted_instance_code; [reflexivity | exact PR | eapply isPR_const].
Defined.

Definition numeral_env3 (n : nat) (m : nat) (k : nat) : ivar -> nat :=
  fun z : ivar => nth z [n; m; k] 0.

Corollary isPR_numeral_env3 (a : nat) (n : Vector.t nat a -> nat) (m : Vector.t nat a -> nat) (k : Vector.t nat a -> nat)
  (PR_n : isPR a n)
  (PR_m : isPR a m)
  (PR_k : isPR a k)
  : forall z : ivar, isPR a (fun xs : Vector.t nat a => numeral_env3 (n xs) (m xs) (k xs) z).
Proof.
  intros z. destruct z as [ | [ | [ | z]]]; [exact PR_n | exact PR_m | exact PR_k | ]. unfold numeral_env3. simpl nth. destruct z; eapply isPR_const.
Defined.

Corollary isPR_numeral_env4 (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (f'' : Vector.t nat n -> nat) (f''' : Vector.t nat n -> nat)
  (PR : isPR n f)
  (PR' : isPR n f')
  (PR'' : isPR n f'')
  (PR''' : isPR n f''')
  : forall z : ivar, isPR n (fun xs : Vector.t nat n => if z =? 3 then f''' xs else numeral_env3 (f xs) (f' xs) (f'' xs) z).
Proof.
  intros z. destruct (z =? 3); [exact PR''' | ]. eapply isPR_numeral_env3; [exact PR | exact PR' | exact PR''].
Defined.

Definition numeral_add_step_code (n : nat) (m : nat) (q : nat) : nat :=
  let env := numeral_env3 n m (n + m) in mp_code (mp_code (quoted_transitivity_code (Plus (Var_trm 0) (Succ (Var_trm 1))) (Succ (Plus (Var_trm 0) (Var_trm 1))) (Succ (Var_trm 2)) env) (quoted_add_step_code (Var_trm 0) (Var_trm 1) env)) (mp_code (quoted_succ_cong_code (Plus (Var_trm 0) (Var_trm 1)) (Var_trm 2) env) q).

Lemma isPR_numeral_add_step_code (a : nat) (n : Vector.t nat a -> nat) (m : Vector.t nat a -> nat) (q : Vector.t nat a -> nat)
  (PR_n : isPR a n)
  (PR_m : isPR a m)
  (PR_q : isPR a q)
  : isPR a (fun xs : Vector.t nat a => numeral_add_step_code (n xs) (m xs) (q xs)).
Proof.
  assert (PR_env : forall z : ivar, isPR a (fun xs : Vector.t nat a => numeral_env3 (n xs) (m xs) (n xs + m xs) z)).
  { intros z. eapply isPR_numeral_env3; [exact PR_n | exact PR_m | ]. eapply isPR2_compose with (f := Nat.add); [exact isPR2_add | exact PR_n | exact PR_m]. }
  unfold numeral_add_step_code, mp_code. eapply isPR_node. eapply isPR_encode_cons.
  - eapply isPR_node. eapply isPR_encode_cons.
    + eapply isPR_quoted_transitivity_code. exact PR_env.
    + eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_quoted_add_step_code. exact PR_env.
  - eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_node. eapply isPR_encode_cons.
    + eapply isPR_quoted_succ_cong_code. exact PR_env.
    + eapply isPR_encode_cons; [exact PR_q | eapply isPR_const].
Defined.

Definition numeral_add_code (n : nat) (m : nat) : nat :=
  primRec2 numeral_add_zero_code (fun m : nat => fun q : nat => fun n : nat => numeral_add_step_code n m q) m n.

Lemma isPR2_numeral_add_code
  : isPR2 numeral_add_code.
Proof.
  unfold isPR2, numeral_add_code. eapply isPR2_compose with (f := primRec2 numeral_add_zero_code (fun m : nat => fun q : nat => fun n : nat => numeral_add_step_code n m q)); [ | eapply isPR_proj | eapply isPR_proj].
  eapply isPR2_primRec; [exact isPR1_numeral_add_zero_code | ]. unfold isPR3. eapply isPR_numeral_add_step_code; eapply isPR_proj.
Defined.

Definition mul_step_template : frm L_arith :=
  Eqn_frm (Mult (Var_trm 0) (Succ (Var_trm 1))) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 0)).

Definition mul_step_open_code : nat :=
  open2_code 0 1 mul_step_template (node 0 [code_frm Q6_frm; 0]).

Lemma mul_step_open_code_correct
  : Qproof_code mul_step_open_code mul_step_template.
Proof.
  eapply Qproof_code_open2; [reflexivity | ]. eapply Qproof_code_axiom. unfold Q_frms. simpl. tauto.
Qed.

Definition quoted_mul_step_code (t : trm L_arith) (t' : trm L_arith) (env : ivar -> nat) : nat :=
  quoted_instance_code 2 mul_step_template [t; t'] env mul_step_open_code.

Corollary isPR_quoted_mul_step_code (n : nat) (t : trm L_arith) (t' : trm L_arith) (env : Vector.t nat n -> ivar -> nat)
  (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z))
  : isPR n (fun xs : Vector.t nat n => quoted_mul_step_code t t' (env xs)).
Proof.
  unfold quoted_mul_step_code. eapply isPR_quoted_instance_code; [reflexivity | exact PR | eapply isPR_const].
Defined.

Definition numeral_mul_step_code (n : nat) (m : nat) (q : nat) : nat :=
  let env := numeral_env3 n m (n * m) in mp_code (mp_code (quoted_transitivity_code (Mult (Var_trm 0) (Succ (Var_trm 1))) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 0)) (Plus (Var_trm 2) (Var_trm 0)) env) (quoted_mul_step_code (Var_trm 0) (Var_trm 1) env)) (mp_code (mp_code (quoted_plus_cong_code (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 2) (Var_trm 0) (Var_trm 0) env) q) (numeral_refl_code n)).

Lemma isPR_numeral_mul_step_code (a : nat) (n : Vector.t nat a -> nat) (m : Vector.t nat a -> nat) (q : Vector.t nat a -> nat)
  (PR_n : isPR a n)
  (PR_m : isPR a m)
  (PR_q : isPR a q)
  : isPR a (fun xs : Vector.t nat a => numeral_mul_step_code (n xs) (m xs) (q xs)).
Proof.
  assert (PR_env : forall z : ivar, isPR a (fun xs : Vector.t nat a => numeral_env3 (n xs) (m xs) (n xs * m xs) z)).
  { intros z. eapply isPR_numeral_env3; [exact PR_n | exact PR_m | ]. eapply isPR2_compose with (f := Nat.mul); [exact isPR2_mul | exact PR_n | exact PR_m]. }
  unfold numeral_mul_step_code, mp_code. eapply isPR_node. eapply isPR_encode_cons.
  - eapply isPR_node. eapply isPR_encode_cons.
    + eapply isPR_quoted_transitivity_code. exact PR_env.
    + eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_quoted_mul_step_code. exact PR_env.
  - eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_node. eapply isPR_encode_cons.
    + eapply isPR_node. eapply isPR_encode_cons.
      * eapply isPR_quoted_plus_cong_code. exact PR_env.
      * eapply isPR_encode_cons; [exact PR_q | eapply isPR_const].
    + eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR1_compose with (f := numeral_refl_code); [exact isPR1_numeral_refl_code | exact PR_n].
Defined.

Definition numeral_mul_next_code (n : nat) (m : nat) (q : nat) : nat :=
  let env := numeral_env3 n m (n * m) in mp_code (mp_code (quoted_transitivity_code (Mult (Var_trm 0) (Succ (Var_trm 1))) (Plus (Var_trm 2) (Var_trm 0)) (Var_trm 3) (fun z : ivar => if z =? 3 then n * m + n else env z)) (numeral_mul_step_code n m q)) (numeral_add_code (n * m) n).

Lemma isPR_numeral_mul_next_code (a : nat) (n : Vector.t nat a -> nat) (m : Vector.t nat a -> nat) (q : Vector.t nat a -> nat)
  (PR_n : isPR a n)
  (PR_m : isPR a m)
  (PR_q : isPR a q)
  : isPR a (fun xs : Vector.t nat a => numeral_mul_next_code (n xs) (m xs) (q xs)).
Proof.
  assert (PR_mul : isPR a (fun xs : Vector.t nat a => n xs * m xs)).
  { eapply isPR2_compose with (f := Nat.mul); [exact isPR2_mul | exact PR_n | exact PR_m]. }
  assert (PR_env : forall z : ivar, isPR a (fun xs : Vector.t nat a => if z =? 3 then n xs * m xs + n xs else numeral_env3 (n xs) (m xs) (n xs * m xs) z)).
  { intros z. eapply isPR_numeral_env4; [exact PR_n | exact PR_m | exact PR_mul | ].
    eapply isPR2_compose with (f := Nat.add); [exact isPR2_add | exact PR_mul | exact PR_n].
  }
  unfold numeral_mul_next_code, mp_code. eapply isPR_node. eapply isPR_encode_cons.
  - eapply isPR_node. eapply isPR_encode_cons.
    + eapply isPR_quoted_transitivity_code. exact PR_env.
    + eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR_numeral_mul_step_code; [exact PR_n | exact PR_m | exact PR_q].
  - eapply isPR_encode_cons; [ | eapply isPR_const]. eapply isPR2_compose with (f := numeral_add_code); [exact isPR2_numeral_add_code | exact PR_mul | exact PR_n].
Defined.

Definition numeral_mul_code (n : nat) (m : nat) : nat :=
  primRec2 numeral_mul_zero_code (fun m : nat => fun q : nat => fun n : nat => numeral_mul_next_code n m q) m n.

Lemma isPR2_numeral_mul_code
  : isPR2 numeral_mul_code.
Proof.
  unfold isPR2, numeral_mul_code. eapply isPR2_compose with (f := primRec2 numeral_mul_zero_code (fun m : nat => fun q : nat => fun n : nat => numeral_mul_next_code n m q)); [ | eapply isPR_proj | eapply isPR_proj].
  eapply isPR2_primRec; [exact isPR1_numeral_mul_zero_code | ]. unfold isPR3. eapply isPR_numeral_mul_next_code; eapply isPR_proj.
Defined.

Section NUMERAL_EVALUATION.

#[local] Opaque program_at isPR_quoted_instance_code add_step_open_code mul_step_open_code.

Section QUOTED_RULES.

Context (ps : list (frm L_arith)) (n : nat) (env : Vector.t nat n -> ivar -> nat).
Context (PR : forall z : ivar, isPR n (fun xs : Vector.t nat n => env xs z)).
Context (ins : list (trm L_arith)) (LEN : length ins = n).

Theorem PA_quoted_transitivity_code_closed (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (q : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quoted_transitivity_code n t t' t'' env PR))) ins q)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u')
  (VALUE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t'' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u'')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u'; u''] c')
  (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [u; u''] c'')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'; c''] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; imp] imp')
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q imp'.
Proof.
  unfold isPR_quoted_transitivity_code in CODE. eapply PA_quoted_instance_code_closed with (q' := numeral (node 11 [])); [exact LEN | exact CODE | | | ].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_Qproof_code_closed. eapply Qproof_code_empty with (pf := EQN_TRANS).
  - cbn [isPR_quantifier_free_subst transitivity_template isPR_code_subst_trm isPR_partial_subst partial_subst nth Nat.ltb Nat.leb].
    eapply PA_node_pair_factory_intro with (t := c) (t' := imp); [exact LEN | | | exact IMP'].
    + eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := c') (t' := c''); [exact LEN | | | exact IMP].
      * eapply PA_node_pair_factory_intro with (t := u') (t' := u''); [exact LEN | exact VALUE' | exact VALUE'' | exact EQN'].
      * eapply PA_node_pair_factory_intro with (t := u) (t' := u''); [exact LEN | exact VALUE | exact VALUE'' | exact EQN''].
Qed.

Theorem PA_quoted_succ_cong_code_closed (t : trm L_arith) (t' : trm L_arith) (q : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quoted_succ_cong_code n t t' env PR))) ins q)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u')
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u] v)
  (SUCC' : PA_context ps ⊢ program_at (node1_program 2) [u'] v')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [v; v'] c')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q imp.
Proof.
  unfold isPR_quoted_succ_cong_code in CODE. eapply PA_quoted_instance_code_closed with (q' := numeral (node 12 [0])); [exact LEN | exact CODE | | | ].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_Qproof_code_closed. eapply Qproof_code_empty with (pf := EQN_FUN (L := L_arith) Succ_sym).
  - cbn [isPR_quantifier_free_subst Fun_eqAxm isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst nth Nat.ltb Nat.leb].
    eapply PA_node_pair_factory_intro with (t := c) (t' := c'); [exact LEN | | | exact IMP].
    + eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := v) (t' := v'); [exact LEN | | | exact EQN'].
      * eapply PA_node_single_factory_intro with (t := u); [exact LEN | exact VALUE | exact SUCC].
      * eapply PA_node_single_factory_intro with (t := u'); [exact LEN | exact VALUE' | exact SUCC'].
Qed.

Theorem PA_quoted_plus_cong_code_closed (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (t''' : trm L_arith) (q : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (u''' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quoted_plus_cong_code n t t' t'' t''' env PR))) ins q)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u')
  (VALUE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t'' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u'')
  (VALUE''' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t''' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u''')
  (PLUS : PA_context ps ⊢ program_at (node2_program 3) [u; u''] v)
  (PLUS' : PA_context ps ⊢ program_at (node2_program 3) [u'; u'''] v')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u''; u'''] c')
  (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [v; v'] c'')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'; c''] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c; imp] imp')
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q imp'.
Proof.
  unfold isPR_quoted_plus_cong_code in CODE. eapply PA_quoted_instance_code_closed with (q' := numeral (node 12 [1])); [exact LEN | exact CODE | | | ].
  - eapply PA_program_const_value. exact LEN.
  - eapply PA_Qproof_code_closed. eapply Qproof_code_empty with (pf := EQN_FUN (L := L_arith) Plus_sym).
  - cbn [isPR_quantifier_free_subst Fun_eqAxm isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst nth Nat.ltb Nat.leb].
    eapply PA_node_pair_factory_intro with (t := c) (t' := imp); [exact LEN | | | exact IMP'].
    + eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := c') (t' := c''); [exact LEN | | | exact IMP].
      * eapply PA_node_pair_factory_intro with (t := u'') (t' := u'''); [exact LEN | exact VALUE'' | exact VALUE''' | exact EQN'].
      * eapply PA_node_pair_factory_intro with (t := v) (t' := v'); [exact LEN | | | exact EQN''].
        { eapply PA_node_pair_factory_intro with (t := u) (t' := u''); [exact LEN | exact VALUE | exact VALUE'' | exact PLUS]. }
        { eapply PA_node_pair_factory_intro with (t := u') (t' := u'''); [exact LEN | exact VALUE' | exact VALUE''' | exact PLUS']. }
Qed.

Theorem PA_quoted_add_step_code_closed (t : trm L_arith) (t' : trm L_arith) (q : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (v'' : trm L_arith) (v''' : trm L_arith) (c : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quoted_add_step_code n t t' env PR))) ins q)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u')
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u'] v)
  (PLUS : PA_context ps ⊢ program_at (node2_program 3) [u; v] v')
  (PLUS' : PA_context ps ⊢ program_at (node2_program 3) [u; u'] v'')
  (SUCC' : PA_context ps ⊢ program_at (node1_program 2) [v''] v''')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v'; v'''] c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c.
Proof.
  unfold isPR_quoted_add_step_code in CODE. eapply PA_quoted_instance_code_closed with (q' := numeral add_step_open_code); [exact LEN | exact CODE | | | ].
  - eapply PA_program_const_value with (k := n) (c := add_step_open_code). exact LEN.
  - eapply PA_Qproof_code_closed. eapply add_step_open_code_correct.
  - cbn [isPR_quantifier_free_subst add_step_template isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst nth Nat.ltb Nat.leb].
    eapply PA_node_pair_factory_intro with (t := v') (t' := v'''); [exact LEN | | | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := u) (t' := v); [exact LEN | exact VALUE | | exact PLUS].
      eapply PA_node_single_factory_intro with (t := u'); [exact LEN | exact VALUE' | exact SUCC].
    + eapply PA_node_single_factory_intro with (t := v''); [exact LEN | | exact SUCC'].
      eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact PLUS'].
Qed.

Theorem PA_quoted_mul_step_code_closed (t : trm L_arith) (t' : trm L_arith) (q : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (v'' : trm L_arith) (v''' : trm L_arith) (c : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_quoted_mul_step_code n t t' env PR))) ins q)
  (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u)
  (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) t' (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR x))))) ins u')
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u'] v)
  (MULT : PA_context ps ⊢ program_at (node2_program 4) [u; v] v')
  (MULT' : PA_context ps ⊢ program_at (node2_program 4) [u; u'] v'')
  (PLUS : PA_context ps ⊢ program_at (node2_program 3) [v''; u] v''')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v'; v'''] c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c.
Proof.
  unfold isPR_quoted_mul_step_code in CODE. eapply PA_quoted_instance_code_closed with (q' := numeral mul_step_open_code); [exact LEN | exact CODE | | | ].
  - eapply PA_program_const_value with (k := n) (c := mul_step_open_code). exact LEN.
  - eapply PA_Qproof_code_closed. eapply mul_step_open_code_correct.
  - cbn [isPR_quantifier_free_subst mul_step_template isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst nth Nat.ltb Nat.leb].
    eapply PA_node_pair_factory_intro with (t := v') (t' := v'''); [exact LEN | | | exact EQN].
    + eapply PA_node_pair_factory_intro with (t := u) (t' := v); [exact LEN | exact VALUE | | exact MULT].
      eapply PA_node_single_factory_intro with (t := u'); [exact LEN | exact VALUE' | exact SUCC].
    + eapply PA_node_pair_factory_intro with (t := v'') (t' := u); [exact LEN | | exact VALUE | exact PLUS].
      eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [exact LEN | exact VALUE | exact VALUE' | exact MULT'].
Qed.

End QUOTED_RULES.

#[local] Opaque isPR_quoted_transitivity_code isPR_quoted_succ_cong_code isPR_quoted_add_step_code isPR_code_numeral.

(** The codes combined by [isPR_numeral_add_step_code], computed in [PA_context ps]. *)
Variant numeral_add_step_codes (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) : Prop :=
  | numeral_add_step_codes_intro (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (v'' : trm L_arith) (v''' : trm L_arith) (v'''' : trm L_arith) (c'' : trm L_arith) (c''' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith) (imp'' : trm L_arith)
    (NUMERAL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins u)
    (NUMERAL' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f' PR'))) ins u')
    (NUMERAL'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n (fun xs : Vector.t nat n => f xs + f' xs) (isPR2_compose n Nat.add f f' isPR2_add PR PR')))) ins u'')
    (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u'] v)
    (PLUS : PA_context ps ⊢ program_at (node2_program 3) [u; v] v')
    (PLUS' : PA_context ps ⊢ program_at (node2_program 3) [u; u'] v'')
    (SUCC' : PA_context ps ⊢ program_at (node1_program 2) [v''] v''')
    (SUCC'' : PA_context ps ⊢ program_at (node1_program 2) [u''] v'''')
    (EQN : PA_context ps ⊢ program_at (node2_program 6) [v''; u''] c)
    (EQN' : PA_context ps ⊢ program_at (node2_program 6) [v'; v''''] c')
    (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [v'; v'''] c'')
    (EQN''' : PA_context ps ⊢ program_at (node2_program 6) [v'''; v''''] c''')
    (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'''; c'] imp)
    (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c''; imp] imp')
    (IMP'' : PA_context ps ⊢ program_at (node2_program 8) [c; c'''] imp'')
    : numeral_add_step_codes ps n f f' PR PR' ins c c'.

Section ADD_STEP.

Context (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (f'' : Vector.t nat n -> nat).
Context (PR : isPR n f) (PR' : isPR n f') (PR'' : isPR n f'').
Context (ins : list (trm L_arith)) (LEN : length ins = n).
Context (c : trm L_arith) (c' : trm L_arith).
Context (CODES : numeral_add_step_codes ps n f f' PR PR' ins c c').

Theorem PA_numeral_add_step_closed (q : trm L_arith) (q' : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_add_step_code n f f' f'' PR PR' PR''))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR'')) ins q')
  (PROVE : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q' c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c'.
Proof.
  destruct CODES as [u u' u'' v v' v'' v''' v'''' c'' c''' imp imp' imp'' NUMERAL NUMERAL' NUMERAL'' SUCC PLUS PLUS' SUCC' SUCC'' EQN EQN' EQN'' EQN''' IMP IMP' IMP''].
  set (env := fun xs : Vector.t nat n => numeral_env3 (f xs) (f' xs) (f xs + f' xs)).
  set (PR_env := fun z : ivar => isPR_numeral_env3 n f f' (fun xs : Vector.t nat n => f xs + f' xs) PR PR' (isPR2_compose n Nat.add f f' isPR2_add PR PR') z).
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 0) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u) by exact NUMERAL.
  assert (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 1) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u') by exact NUMERAL'.
  assert (VALUE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 2) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u'') by exact NUMERAL''.
  assert (SUM : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Plus (Var_trm 0) (Var_trm 1)) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v'').
  { eapply PA_code_subst_plus_intro; [exact LEN | exact VALUE | exact VALUE' | exact PLUS']. }
  assert (LEFT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Plus (Var_trm 0) (Succ (Var_trm 1))) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v').
  { eapply PA_code_subst_plus_intro; [exact LEN | exact VALUE | | exact PLUS]. eapply PA_code_subst_succ_intro; [exact LEN | exact VALUE' | exact SUCC]. }
  assert (MIDDLE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Succ (Plus (Var_trm 0) (Var_trm 1))) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v''').
  { eapply PA_code_subst_succ_intro; [exact LEN | exact SUM | exact SUCC']. }
  assert (RIGHT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Succ (Var_trm 2)) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v'''').
  { eapply PA_code_subst_succ_intro; [exact LEN | exact VALUE'' | exact SUCC'']. }
  unfold isPR_numeral_add_step_code in CODE. fold env PR_env in CODE.
  eapply PA_closed_proof_MP_factory with (c := c''') (imp := imp); [exact LEN | exact CODE | | | exact IMP].
  - intros ps' EXTENDS q'' CODE'.
    eapply PA_closed_proof_MP_factory with (c := c'') (imp := imp'); [exact LEN | exact CODE' | | | ].
    + intros ps'' EXTENDS' q''' CODE''.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
      { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_quoted_transitivity_code_closed with (u := v') (u' := v''') (u'' := v'''') (c := c'') (c' := c''') (c'' := c') (imp := imp); [exact LEN | exact CODE'' | | | | | | | | ].
      * eapply extend_proves; [exact LIFT | exact LEFT].
      * eapply extend_proves; [exact LIFT | exact MIDDLE].
      * eapply extend_proves; [exact LIFT | exact RIGHT].
      * eapply extend_proves; [exact LIFT | exact EQN''].
      * eapply extend_proves; [exact LIFT | exact EQN'''].
      * eapply extend_proves; [exact LIFT | exact EQN'].
      * eapply extend_proves; [exact LIFT | exact IMP].
      * eapply extend_proves; [exact LIFT | exact IMP'].
    + intros ps'' EXTENDS' q''' CODE''.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
      { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_quoted_add_step_code_closed with (u := u) (u' := u') (v := v) (v' := v') (v'' := v'') (v''' := v'''); [exact LEN | exact CODE'' | | | | | | | ].
      * eapply extend_proves; [exact LIFT | exact VALUE].
      * eapply extend_proves; [exact LIFT | exact VALUE'].
      * eapply extend_proves; [exact LIFT | exact SUCC].
      * eapply extend_proves; [exact LIFT | exact PLUS].
      * eapply extend_proves; [exact LIFT | exact PLUS'].
      * eapply extend_proves; [exact LIFT | exact SUCC'].
      * eapply extend_proves; [exact LIFT | exact EQN''].
    + eapply extend_proves; [exact EXTENDS | exact IMP'].
  - intros ps' EXTENDS q'' CODE'.
    eapply PA_closed_proof_MP_factory with (c := c) (imp := imp''); [exact LEN | exact CODE' | | | ].
    + intros ps'' EXTENDS' q''' CODE''.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
      { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_quoted_succ_cong_code_closed with (u := v'') (u' := u'') (v := v''') (v' := v'''') (c := c) (c' := c'''); [exact LEN | exact CODE'' | | | | | | | ].
      * eapply extend_proves; [exact LIFT | exact SUM].
      * eapply extend_proves; [exact LIFT | exact VALUE''].
      * eapply extend_proves; [exact LIFT | exact SUCC'].
      * eapply extend_proves; [exact LIFT | exact SUCC''].
      * eapply extend_proves; [exact LIFT | exact EQN].
      * eapply extend_proves; [exact LIFT | exact EQN'''].
      * eapply extend_proves; [exact LIFT | exact IMP''].
    + intros ps'' EXTENDS' q''' CODE''.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
      { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_closed_proof_program_result with (q := q'); [exact LEN | | exact CODE'' | ].
      * eapply extend_proves; [exact LIFT | exact INPUT].
      * eapply extend_proves; [exact LIFT | exact PROVE].
    + eapply extend_proves; [exact EXTENDS | exact IMP''].
Qed.

End ADD_STEP.

Definition numeral_add_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_numeral_add_code).

Definition numeral_add_step_program : MuRec 3 :=
  fromPrimRec (isPR_program (isPR_numeral_add_step_code 3 (fun xs : Vector.t nat 3 => xs !! FS (FS FZ)) (fun xs : Vector.t nat 3 => xs !! FZ) (fun xs : Vector.t nat 3 => xs !! FS FZ) (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ) (isPR_proj 3 (FS FZ)))).

#[local] Opaque isPR1_numeral_add_zero_code isPR_numeral_add_step_code.

Corollary numeral_add_program_equation
  : numeral_add_program = MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj FZ) MRs_nil)) (MR_primRec (fromPrimRec (isPR_program isPR1_numeral_add_zero_code)) numeral_add_step_program).
Proof.
  unfold numeral_add_program, numeral_add_step_program, isPR2_numeral_add_code, isPR2_primRec.
  destruct isPR1_numeral_add_zero_code.
  destruct (isPR_numeral_add_step_code 3 (fun xs : Vector.t nat 3 => xs !! FS (FS FZ)) (fun xs : Vector.t nat 3 => xs !! FZ) (fun xs : Vector.t nat 3 => xs !! FS FZ) (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ) (isPR_proj 3 (FS FZ))). reflexivity.
Qed.

Lemma PA_numeral_add_zero (ps : list (frm L_arith)) (t : trm L_arith) (q : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR1_numeral_add_zero_code)) [t] q)
  : PA_context ps ⊢ program_at numeral_add_program [t; Zero] q.
Proof.
  rewrite numeral_add_program_equation. eapply PA_program_compose_intro with (mids := [Zero; t]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_primRec_zero; [reflexivity | exact CODE].
Qed.

Lemma PA_numeral_add_succ (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (q : trm L_arith) (q' : trm L_arith)
  (CODE : PA_context ps ⊢ program_at numeral_add_program [t; t'] q)
  (STEP : PA_context ps ⊢ program_at numeral_add_step_program [t'; q; t] q')
  : PA_context ps ⊢ program_at numeral_add_program [t; Succ t'] q'.
Proof.
  rewrite numeral_add_program_equation in CODE |- *.
  eapply PA_program_compose_intro with (mids := [Succ t'; t]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_primRec_succ with (out := q); [reflexivity | | exact STEP].
    eapply PA_program_compose_case with (PROVE := CODE); [reflexivity | ]. intros ps' EXTENDS mids LEN INPUTS VALUE.
    destruct mids as [ | u [ | u' [ | u'' mids]]]; simpl in LEN; try discriminate LEN.
    eapply program_binary_transport with (t := u) (u := u'); [ | | exact VALUE].
    + eapply BiconditionalE1 with (A := program_at (MR_proj (FS FZ)) [t; t'] u).
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := FS FZ) (ins := [t; t']). reflexivity.
      * eapply ConjunctionE1. exact INPUTS.
    + eapply BiconditionalE1 with (A := program_at (MR_proj FZ) [t; t'] u').
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := FZ) (ins := [t; t']). reflexivity.
      * eapply ConjunctionE1. eapply ConjunctionE2. exact INPUTS.
Qed.

#[local] Opaque numeral_add_program numeral_program closed_proof_at.

Section BINARY_WITNESS.

Context (p : MuRec 2) (tag : nat) (op : trm L_arith -> trm L_arith -> trm L_arith).
Context (OP_SUBST : forall s : subst L_arith, forall t : trm L_arith, forall t' : trm L_arith, subst_trm s (op t t') = op (subst_trm s t) (subst_trm s t')).
Context (OP_FRESH : forall z : ivar, forall t : trm L_arith, forall t' : trm L_arith, is_free_in_trm z (op t t') = (is_free_in_trm z t || is_free_in_trm z t')).

Definition numeral_binary_matrix (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith) : frm L_arith :=
  Con_frm (program_at numeral_program [t] u) (Con_frm (program_at numeral_program [t'] u') (Con_frm (program_at numeral_program [op t t'] u'') (Con_frm (program_at (node2_program tag) [u; u'] v) (Con_frm (program_at (node2_program 6) [v; u''] c) (Con_frm (program_at p [t; t'] q) (closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c)))))).

Lemma numeral_binary_matrix_subst (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  : subst_frm s (numeral_binary_matrix t t' u u' u'' v c q) = numeral_binary_matrix (subst_trm s t) (subst_trm s t') (subst_trm s u) (subst_trm s u') (subst_trm s u'') (subst_trm s v) (subst_trm s c) (subst_trm s q).
Proof.
  unfold numeral_binary_matrix, Con_frm. repeat first [rewrite subst_frm_Neg | rewrite subst_frm_Imp].
  rewrite !program_at_subst by reflexivity. rewrite closed_proof_at_subst. simpl map. rewrite OP_SUBST. reflexivity.
Qed.

Lemma numeral_binary_matrix_fresh (z : ivar) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  (FRESH : Forall (fun t : trm L_arith => is_free_in_trm z t = false) [t; t'; u; u'; u''; v; c; q])
  : is_free_in_frm z (numeral_binary_matrix t t' u u' u'' v c q) = false.
Proof.
  repeat rewrite Forall_cons_iff in FRESH. destruct FRESH as (T & T' & U & U' & U'' & V & C & Q & NIL).
  assert (SUM : is_free_in_trm z (op t t') = false).
  { rewrite OP_FRESH, T, T'. reflexivity. }
  assert (NUMERAL : is_free_in_frm z (program_at numeral_program [t] u) = false).
  { eapply program_at_fresh; [reflexivity | | exact U]. repeat econs; assumption. }
  assert (NUMERAL' : is_free_in_frm z (program_at numeral_program [t'] u') = false).
  { eapply program_at_fresh; [reflexivity | | exact U']. repeat econs; assumption. }
  assert (NUMERAL'' : is_free_in_frm z (program_at numeral_program [op t t'] u'') = false).
  { eapply program_at_fresh; [reflexivity | | exact U'']. repeat econs; assumption. }
  assert (PLUS : is_free_in_frm z (program_at (node2_program tag) [u; u'] v) = false).
  { eapply program_at_fresh; [reflexivity | | exact V]. repeat econs; assumption. }
  assert (EQN : is_free_in_frm z (program_at (node2_program 6) [v; u''] c) = false).
  { eapply program_at_fresh; [reflexivity | | exact C]. repeat econs; assumption. }
  assert (CODE : is_free_in_frm z (program_at p [t; t'] q) = false).
  { eapply program_at_fresh; [reflexivity | | exact Q]. repeat econs; assumption. }
  assert (PROVE : is_free_in_frm z (closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c) = false).
  { change (is_free_in_frm z (subst_frm (list_subst [q; c]) (closed_proof_template (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization))) = false).
    eapply list_template_fresh; [eapply closed_proof_template_free | ]. repeat econs; assumption.
  }
  change (is_free_in_frm z (program_at numeral_program [t] u) || (is_free_in_frm z (program_at numeral_program [t'] u') || (is_free_in_frm z (program_at numeral_program [op t t'] u'') || (is_free_in_frm z (program_at (node2_program tag) [u; u'] v) || (is_free_in_frm z (program_at (node2_program 6) [v; u''] c) || (is_free_in_frm z (program_at p [t; t'] q) || is_free_in_frm z (closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c)))))) = false).
  rewrite NUMERAL, NUMERAL', NUMERAL'', PLUS, EQN, CODE, PROVE. reflexivity.
Qed.

Definition numeral_binary_witness_template : frm L_arith :=
  Exs_frm 2 (Exs_frm 3 (Exs_frm 4 (Exs_frm 5 (Exs_frm 6 (Exs_frm 7 (numeral_binary_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 5) (Var_trm 6) (Var_trm 7))))))).

Definition numeral_binary_witness (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [t; t']) numeral_binary_witness_template.

Lemma numeral_binary_witness_template_free (z : ivar)
  (FREE : is_free_in_frm z numeral_binary_witness_template = true)
  : z < 2.
Proof.
  destruct (lt_dec z 2) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z numeral_binary_witness_template = false).
  { unfold numeral_binary_witness_template.
    destruct (Nat.eq_dec z 2) as [EQ | NE].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free.
    destruct (Nat.eq_dec z 3) as [EQ | NE'].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free.
    destruct (Nat.eq_dec z 4) as [EQ | NE''].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free.
    destruct (Nat.eq_dec z 5) as [EQ | NE'''].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free.
    destruct (Nat.eq_dec z 6) as [EQ | NE''''].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free.
    destruct (Nat.eq_dec z 7) as [EQ | NE'''''].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free.
    eapply numeral_binary_matrix_fresh. repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary numeral_binary_witness_subst (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith)
  : subst_frm s (numeral_binary_witness t t') = numeral_binary_witness (subst_trm s t) (subst_trm s t').
Proof.
  unfold numeral_binary_witness. rewrite subst_list_template by eapply numeral_binary_witness_template_free. reflexivity.
Qed.

Corollary numeral_binary_witness_instantiate (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  : subst_frm (cons_subst 7 q (cons_subst 6 c (cons_subst 5 v (cons_subst 4 u'' (cons_subst 3 u' (cons_subst 2 u (list_subst [t; t']))))))) (numeral_binary_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 5) (Var_trm 6) (Var_trm 7)) = numeral_binary_matrix t t' u u' u'' v c q.
Proof.
  rewrite numeral_binary_matrix_subst. reflexivity.
Qed.

Lemma PA_numeral_binary_witness_intro (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (NUMERAL'' : PA_context ps ⊢ program_at numeral_program [op t t'] u'')
  (PLUS : PA_context ps ⊢ program_at (node2_program tag) [u; u'] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v; u''] c)
  (CODE : PA_context ps ⊢ program_at p [t; t'] q)
  (PROVE : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c)
  : PA_context ps ⊢ numeral_binary_witness t t'.
Proof.
  unfold numeral_binary_witness, numeral_binary_witness_template.
  eapply for_Exs_subst_I with (t := u). eapply for_Exs_subst_I with (t := u'). eapply for_Exs_subst_I with (t := u'').
  eapply for_Exs_subst_I with (t := v). eapply for_Exs_subst_I with (t := c). eapply for_Exs_subst_I with (t := q).
  rewrite numeral_binary_witness_instantiate.
  eapply ConjunctionI; [exact NUMERAL | ]. eapply ConjunctionI; [exact NUMERAL' | ]. eapply ConjunctionI; [exact NUMERAL'' | ].
  eapply ConjunctionI; [exact PLUS | ]. eapply ConjunctionI; [exact EQN | ]. eapply ConjunctionI; [exact CODE | exact PROVE].
Qed.

Lemma PA_numeral_binary_witness_case (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (C : frm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_binary_witness t t')
  (CASE : forall u : trm L_arith, forall u' : trm L_arith, forall u'' : trm L_arith, forall v : trm L_arith, forall c : trm L_arith, forall q : trm L_arith, PA_context (numeral_binary_matrix t t' u u' u'' v c q :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold numeral_binary_witness, numeral_binary_witness_template in WITNESS.
  eapply PA_Exs_subst_case with (PROVE := WITNESS). intros u.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros u'.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros u''.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros v.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros c.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros q.
  rewrite numeral_binary_witness_instantiate.
  eapply ImplicationE with (A := numeral_binary_matrix t t' u u' u'' v c q); [ | eapply proves_insert_hyp].
  do 6 eapply proves_insert. eapply ImplicationI. exact (CASE u u' u'' v c q).
Qed.

Theorem PA_numeral_binary_closed (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_binary_witness t t')
  (CODE : PA_context ps ⊢ program_at p [t; t'] q)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (NUMERAL'' : PA_context ps ⊢ program_at numeral_program [op t t'] u'')
  (PLUS : PA_context ps ⊢ program_at (node2_program tag) [u; u'] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v; u''] c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c.
Proof.
  eapply PA_numeral_binary_witness_case with (t := t) (t' := t'); [exact WITNESS | ]. intros u''' u'''' u''''' v' c' q'.
  set (ps' := numeral_binary_matrix t t' u''' u'''' u''''' v' c' q' :: ps).
  assert (SAME : PA_context ps' ⊢ Eqn_frm u''' u).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact NUMERAL. }
    eapply ImplicationE with (A := program_at numeral_program [t] u''').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply ConjunctionE1. eapply proves_insert_hyp.
  }
  assert (SAME' : PA_context ps' ⊢ Eqn_frm u'''' u').
  { eapply ImplicationE.
    2: { eapply proves_insert. exact NUMERAL'. }
    eapply ImplicationE with (A := program_at numeral_program [t'] u'''').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  assert (SAME'' : PA_context ps' ⊢ Eqn_frm u''''' u'').
  { eapply ImplicationE.
    2: { eapply proves_insert. exact NUMERAL''. }
    eapply ImplicationE with (A := program_at numeral_program [op t t'] u''''').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  assert (SAME''' : PA_context ps' ⊢ Eqn_frm v' v).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact PLUS. }
    eapply ImplicationE with (A := program_at (node2_program tag) [u; u'] v').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply program_binary_transport with (t := u''') (u := u''''); [exact SAME | exact SAME' | ]. eapply ConjunctionE1. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  assert (SAME'''' : PA_context ps' ⊢ Eqn_frm c' c).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact EQN. }
    eapply ImplicationE with (A := program_at (node2_program 6) [v; u''] c').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply program_binary_transport with (t := v') (u := u'''''); [exact SAME''' | exact SAME'' | ]. eapply ConjunctionE1. do 4 eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  eapply PA_closed_proof_program_result with (p := p) (ins := [t; t']) (q := q'); [reflexivity | | | ].
  - eapply ConjunctionE1. do 5 eapply ConjunctionE2. eapply proves_insert_hyp.
  - eapply proves_insert. exact CODE.
  - eapply PA_closed_proof_transport with (q := q') (c := c'); [eapply EquationI | exact SAME'''' | ]. do 6 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

End BINARY_WITNESS.

Definition numeral_add_matrix : trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> frm L_arith :=
  numeral_binary_matrix numeral_add_program 3 Plus.

Definition numeral_add_witness : trm L_arith -> trm L_arith -> frm L_arith :=
  numeral_binary_witness numeral_add_program 3 Plus.

Corollary numeral_add_witness_subst (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith)
  : subst_frm s (numeral_add_witness t t') = numeral_add_witness (subst_trm s t) (subst_trm s t').
Proof.
  eapply numeral_binary_witness_subst. eapply is_free_in_trm_Plus.
Qed.

Corollary PA_numeral_add_witness_intro (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (NUMERAL'' : PA_context ps ⊢ program_at numeral_program [Plus t t'] u'')
  (PLUS : PA_context ps ⊢ program_at (node2_program 3) [u; u'] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v; u''] c)
  (CODE : PA_context ps ⊢ program_at numeral_add_program [t; t'] q)
  (PROVE : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c)
  : PA_context ps ⊢ numeral_add_witness t t'.
Proof.
  eapply PA_numeral_binary_witness_intro with (p := numeral_add_program) (tag := 3) (op := Plus) (OP_SUBST := subst_trm_Plus) (u := u) (u' := u') (u'' := u'') (v := v) (c := c) (q := q); [exact NUMERAL | exact NUMERAL' | exact NUMERAL'' | exact PLUS | exact EQN | exact CODE | exact PROVE].
Qed.

Corollary PA_numeral_add_witness_case (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (C : frm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_add_witness t t')
  (CASE : forall u : trm L_arith, forall u' : trm L_arith, forall u'' : trm L_arith, forall v : trm L_arith, forall c : trm L_arith, forall q : trm L_arith, PA_context (numeral_add_matrix t t' u u' u'' v c q :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_numeral_binary_witness_case with (p := numeral_add_program) (tag := 3) (op := Plus) (OP_SUBST := subst_trm_Plus); [exact WITNESS | exact CASE].
Qed.

Lemma PA_numeral_add_witness_zero (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ numeral_add_witness t Zero.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [t]); [reflexivity | ]. intros u.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 3)) (ins := [u; numeral (code_trm Zero)]); [reflexivity | ]. intros v.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v; u]); [reflexivity | ]. intros c.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_add_zero_code) (ins := [t]); [reflexivity | ]. intros q.
  eapply PA_numeral_add_witness_intro with (u := u) (u' := numeral (code_trm Zero)) (u'' := u) (v := v) (c := c) (q := q).
  - do 3 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_zero.
  - eapply ImplicationE with (A := program_at numeral_program [t] u).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
      eapply proves_symmetry. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q3_inst.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_add_zero. eapply proves_insert_hyp.
  - eapply PA_numeral_add_zero_closed with (t := t) (t' := u) (u := v); [eapply proves_insert_hyp | | | ].
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_numeral_add_witness_succ (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  (MATRIX : PA_context ps ⊢ numeral_add_matrix t t' u u' u'' v c q)
  : PA_context ps ⊢ numeral_add_witness t (Succ t').
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u']); [reflexivity | ]. intros u'''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 3)) (ins := [u; u''']); [reflexivity | ]. intros v'.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [v]); [reflexivity | ]. intros v''.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u'']); [reflexivity | ]. intros u''''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v'; v'']); [reflexivity | ]. intros c''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v''; u'''']); [reflexivity | ]. intros c'''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v'; u'''']); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'''; c']); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c''; imp]); [reflexivity | ]. intros imp'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; c''']); [reflexivity | ]. intros imp''.
  eapply PA_program_total_case with (p := isPR_program (isPR_numeral_add_step_code 3 (fun xs : Vector.t nat 3 => xs !! FS (FS FZ)) (fun xs : Vector.t nat 3 => xs !! FZ) (fun xs : Vector.t nat 3 => xs !! FS FZ) (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ) (isPR_proj 3 (FS FZ)))) (ins := [t'; q; t]); [reflexivity | ]. intros q'.
  set (ps' := program_at numeral_add_step_program [t'; q; t] q' :: program_at (node2_program 8) [c; c'''] imp'' :: program_at (node2_program 8) [c''; imp] imp' :: program_at (node2_program 8) [c'''; c'] imp :: program_at (node2_program 6) [v'; u''''] c' :: program_at (node2_program 6) [v''; u''''] c''' :: program_at (node2_program 6) [v'; v''] c'' :: program_at (node1_program 2) [u''] u'''' :: program_at (node1_program 2) [v] v'' :: program_at (node2_program 3) [u; u'''] v' :: program_at (node1_program 2) [u'] u''' :: ps).
  fold numeral_add_step_program. change (PA_context ps' ⊢ numeral_add_witness t (Succ t')).
  assert (MATRIX' : PA_context ps' ⊢ numeral_add_matrix t t' u u' u'' v c q).
  { unfold ps'. do 11 eapply proves_insert. exact MATRIX. }
  assert (NUMERAL : PA_context ps' ⊢ program_at numeral_program [t] u).
  { eapply ConjunctionE1. exact MATRIX'. }
  assert (NUMERAL' : PA_context ps' ⊢ program_at numeral_program [t'] u').
  { eapply ConjunctionE1. eapply ConjunctionE2. exact MATRIX'. }
  assert (NUMERAL'' : PA_context ps' ⊢ program_at numeral_program [Plus t t'] u'').
  { eapply ConjunctionE1. do 2 eapply ConjunctionE2. exact MATRIX'. }
  eapply PA_numeral_add_witness_intro with (u := u) (u' := u''') (u'' := u'''') (v := v') (c := c') (q := q'); [exact NUMERAL | | | | | | ].
  - eapply PA_numeral_succ with (c := u'); [exact NUMERAL' | ]. unfold ps'. do 10 eapply proves_insert. eapply proves_insert_hyp.
  - eapply ImplicationE with (A := program_at numeral_program [Succ (Plus t t')] u'''').
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
      eapply proves_symmetry. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q4_inst.
    + eapply PA_numeral_succ with (c := u''); [exact NUMERAL'' | ]. unfold ps'. do 7 eapply proves_insert. eapply proves_insert_hyp.
  - unfold ps'. do 9 eapply proves_insert. eapply proves_insert_hyp.
  - unfold ps'. do 4 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_add_succ with (q := q).
    + eapply ConjunctionE1. do 5 eapply ConjunctionE2. exact MATRIX'.
    + unfold ps'. eapply proves_insert_hyp.
  - assert (CODES : numeral_add_step_codes ps' 3 _ _ (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ) [t'; q; t] c c').
    { eapply numeral_add_step_codes_intro with (u := u) (u' := u') (u'' := u'') (v := u''') (v' := v') (v'' := v) (v''' := v'') (v'''' := u'''') (c'' := c'') (c''' := c''') (imp := imp) (imp' := imp') (imp'' := imp'').
      - eapply PA_code_numeral_intro with (t := t); [reflexivity | | exact NUMERAL]. eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
      - eapply PA_code_numeral_intro with (t := t'); [reflexivity | | exact NUMERAL']. eapply PA_program_proj_value with (i := FZ). reflexivity.
      - eapply PA_code_numeral_intro with (t := Plus t t'); [reflexivity | | exact NUMERAL''].
        eapply PA_program_compose2 with (PR_f := isPR2_add) (t := t) (t' := t'); [reflexivity | | | eapply PA_program_add_value].
        + eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
        + eapply PA_program_proj_value with (i := FZ). reflexivity.
      - unfold ps'. do 10 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 9 eapply proves_insert. eapply proves_insert_hyp.
      - eapply ConjunctionE1. do 3 eapply ConjunctionE2. exact MATRIX'.
      - unfold ps'. do 8 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 7 eapply proves_insert. eapply proves_insert_hyp.
      - eapply ConjunctionE1. do 4 eapply ConjunctionE2. exact MATRIX'.
      - unfold ps'. do 4 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 6 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 5 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 3 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 2 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. eapply proves_insert. eapply proves_insert_hyp.
    }
    eapply PA_numeral_add_step_closed with (n := 3) (PR := isPR_proj 3 (FS (FS FZ))) (PR' := isPR_proj 3 FZ) (PR'' := isPR_proj 3 (FS FZ)) (ins := [t'; q; t]) (q' := q); [reflexivity | exact CODES | | | ].
    + unfold ps'. eapply proves_insert_hyp.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + do 6 eapply ConjunctionE2. exact MATRIX'.
Qed.

Theorem PA_numeral_add_witness
  : FolTheory.ofTheory PA_rec ⊢ numeral_add_witness (Var_trm 0) (Var_trm 1).
Proof.
  eapply PA_induction_self with (x := 1).
  - rewrite numeral_add_witness_subst. change (PA_context [] ⊢ numeral_add_witness (Var_trm 0) Zero). eapply PA_numeral_add_witness_zero.
  - rewrite numeral_add_witness_subst. change (PA_context [numeral_add_witness (Var_trm 0) (Var_trm 1)] ⊢ numeral_add_witness (Var_trm 0) (Succ (Var_trm 1))).
    eapply PA_numeral_add_witness_case with (t := Var_trm 0) (t' := Var_trm 1); [eapply proves_insert_hyp | ]. intros u u' u'' v c q.
    eapply PA_numeral_add_witness_succ with (u := u) (u' := u') (u'' := u'') (v := v) (c := c) (q := q). eapply proves_insert_hyp.
Qed.

Lemma PA_numeral_add_witness_at (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ numeral_add_witness t t'.
Proof.
  assert (WITNESS : FolTheory.ofTheory PA_rec ⊢ subst_frm (list_subst [t; t']) (numeral_add_witness (Var_trm 0) (Var_trm 1))).
  { eapply PA_substitutivity. exact PA_numeral_add_witness. }
  rewrite numeral_add_witness_subst in WITNESS. eapply extend_proves; [eapply PA_context_extends | exact WITNESS].
Qed.

Corollary PA_numeral_add_closed (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  (CODE : PA_context ps ⊢ program_at numeral_add_program [t; t'] q)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (NUMERAL'' : PA_context ps ⊢ program_at numeral_program [Plus t t'] u'')
  (PLUS : PA_context ps ⊢ program_at (node2_program 3) [u; u'] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v; u''] c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c.
Proof.
  eapply PA_numeral_binary_closed with (p := numeral_add_program) (tag := 3) (op := Plus) (OP_SUBST := subst_trm_Plus) (t := t) (t' := t') (u := u) (u' := u') (u'' := u'') (v := v); [eapply PA_numeral_add_witness_at | exact CODE | exact NUMERAL | exact NUMERAL' | exact NUMERAL'' | exact PLUS | exact EQN].
Qed.

#[local] Opaque isPR1_numeral_refl_code isPR_quoted_plus_cong_code isPR_quoted_mul_step_code isPR2_numeral_add_code.

(** The codes combined by [isPR_numeral_mul_step_code], computed in [PA_context ps]. *)
Variant numeral_mul_step_codes (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (c : trm L_arith) (c' : trm L_arith) : Prop :=
  | numeral_mul_step_codes_intro (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (v'' : trm L_arith) (v''' : trm L_arith) (v'''' : trm L_arith) (c'' : trm L_arith) (c''' : trm L_arith) (c'''' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith) (imp'' : trm L_arith) (imp''' : trm L_arith)
    (NUMERAL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins u)
    (NUMERAL' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f' PR'))) ins u')
    (NUMERAL'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n (fun xs : Vector.t nat n => f xs * f' xs) (isPR2_compose n Nat.mul f f' isPR2_mul PR PR')))) ins u'')
    (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u'] v)
    (MULT : PA_context ps ⊢ program_at (node2_program 4) [u; v] v')
    (MULT' : PA_context ps ⊢ program_at (node2_program 4) [u; u'] v'')
    (PLUS : PA_context ps ⊢ program_at (node2_program 3) [v''; u] v''')
    (PLUS' : PA_context ps ⊢ program_at (node2_program 3) [u''; u] v'''')
    (EQN : PA_context ps ⊢ program_at (node2_program 6) [v''; u''] c)
    (EQN' : PA_context ps ⊢ program_at (node2_program 6) [v'; v''''] c')
    (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [v'; v'''] c'')
    (EQN''' : PA_context ps ⊢ program_at (node2_program 6) [v'''; v''''] c''')
    (EQN'''' : PA_context ps ⊢ program_at (node2_program 6) [u; u] c'''')
    (IMP : PA_context ps ⊢ program_at (node2_program 8) [c'''; c'] imp)
    (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c''; imp] imp')
    (IMP'' : PA_context ps ⊢ program_at (node2_program 8) [c''''; c'''] imp'')
    (IMP''' : PA_context ps ⊢ program_at (node2_program 8) [c; imp''] imp''')
    : numeral_mul_step_codes ps n f f' PR PR' ins c c'.

Section MUL_STEP.

Context (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (f'' : Vector.t nat n -> nat).
Context (PR : isPR n f) (PR' : isPR n f') (PR'' : isPR n f'').
Context (ins : list (trm L_arith)) (LEN : length ins = n).
Context (c : trm L_arith) (c' : trm L_arith).
Context (CODES : numeral_mul_step_codes ps n f f' PR PR' ins c c').

Theorem PA_numeral_mul_step_closed (q : trm L_arith) (q' : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_mul_step_code n f f' f'' PR PR' PR''))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR'')) ins q')
  (PROVE : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q' c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c'.
Proof.
  destruct CODES as [u u' u'' v v' v'' v''' v'''' c'' c''' c'''' imp imp' imp'' imp''' NUMERAL NUMERAL' NUMERAL'' SUCC MULT MULT' PLUS PLUS' EQN EQN' EQN'' EQN''' EQN'''' IMP IMP' IMP'' IMP'''].
  set (env := fun xs : Vector.t nat n => numeral_env3 (f xs) (f' xs) (f xs * f' xs)).
  set (PR_env := fun z : ivar => isPR_numeral_env3 n f f' (fun xs : Vector.t nat n => f xs * f' xs) PR PR' (isPR2_compose n Nat.mul f f' isPR2_mul PR PR') z).
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 0) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u) by exact NUMERAL.
  assert (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 1) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u') by exact NUMERAL'.
  assert (VALUE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 2) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u'') by exact NUMERAL''.
  assert (PRODUCT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Mult (Var_trm 0) (Var_trm 1)) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v'').
  { eapply PA_code_subst_mult_intro; [exact LEN | exact VALUE | exact VALUE' | exact MULT']. }
  assert (LEFT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Mult (Var_trm 0) (Succ (Var_trm 1))) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v').
  { eapply PA_code_subst_mult_intro; [exact LEN | exact VALUE | | exact MULT]. eapply PA_code_subst_succ_intro; [exact LEN | exact VALUE' | exact SUCC]. }
  assert (MIDDLE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Plus (Mult (Var_trm 0) (Var_trm 1)) (Var_trm 0)) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v''').
  { eapply PA_code_subst_plus_intro; [exact LEN | exact PRODUCT | exact VALUE | exact PLUS]. }
  assert (RIGHT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Plus (Var_trm 2) (Var_trm 0)) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v'''').
  { eapply PA_code_subst_plus_intro; [exact LEN | exact VALUE'' | exact VALUE | exact PLUS']. }
  unfold isPR_numeral_mul_step_code in CODE. fold env PR_env in CODE.
  eapply PA_closed_proof_MP_factory with (c := c''') (imp := imp); [exact LEN | exact CODE | | | exact IMP].
  - intros ps' EXTENDS q'' CODE'.
    eapply PA_closed_proof_MP_factory with (c := c'') (imp := imp'); [exact LEN | exact CODE' | | | ].
    + intros ps'' EXTENDS' q''' CODE''.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
      { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_quoted_transitivity_code_closed with (u := v') (u' := v''') (u'' := v'''') (c := c'') (c' := c''') (c'' := c') (imp := imp); [exact LEN | exact CODE'' | | | | | | | | ].
      * eapply extend_proves; [exact LIFT | exact LEFT].
      * eapply extend_proves; [exact LIFT | exact MIDDLE].
      * eapply extend_proves; [exact LIFT | exact RIGHT].
      * eapply extend_proves; [exact LIFT | exact EQN''].
      * eapply extend_proves; [exact LIFT | exact EQN'''].
      * eapply extend_proves; [exact LIFT | exact EQN'].
      * eapply extend_proves; [exact LIFT | exact IMP].
      * eapply extend_proves; [exact LIFT | exact IMP'].
    + intros ps'' EXTENDS' q''' CODE''.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
      { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_quoted_mul_step_code_closed with (u := u) (u' := u') (v := v) (v' := v') (v'' := v'') (v''' := v'''); [exact LEN | exact CODE'' | | | | | | | ].
      * eapply extend_proves; [exact LIFT | exact VALUE].
      * eapply extend_proves; [exact LIFT | exact VALUE'].
      * eapply extend_proves; [exact LIFT | exact SUCC].
      * eapply extend_proves; [exact LIFT | exact MULT].
      * eapply extend_proves; [exact LIFT | exact MULT'].
      * eapply extend_proves; [exact LIFT | exact PLUS].
      * eapply extend_proves; [exact LIFT | exact EQN''].
    + eapply extend_proves; [exact EXTENDS | exact IMP'].
  - intros ps' EXTENDS q'' CODE'.
    eapply PA_closed_proof_MP_factory with (c := c'''') (imp := imp''); [exact LEN | exact CODE' | | | ].
    + intros ps'' EXTENDS' q''' CODE''.
      eapply PA_closed_proof_MP_factory with (c := c) (imp := imp'''); [exact LEN | exact CODE'' | | | ].
      * intros ps''' EXTENDS'' q'''' CODE'''.
        assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps''')).
        { intros p IN. eapply EXTENDS''. eapply EXTENDS'. eapply EXTENDS. exact IN. }
        eapply PA_quoted_plus_cong_code_closed with (u := v'') (u' := u'') (u'' := u) (u''' := u) (v := v''') (v' := v'''') (c := c) (c' := c'''') (c'' := c''') (imp := imp''); [exact LEN | exact CODE''' | | | | | | | | | | | ].
        { eapply extend_proves; [exact LIFT | exact PRODUCT]. }
        { eapply extend_proves; [exact LIFT | exact VALUE'']. }
        { eapply extend_proves; [exact LIFT | exact VALUE]. }
        { eapply extend_proves; [exact LIFT | exact VALUE]. }
        { eapply extend_proves; [exact LIFT | exact PLUS]. }
        { eapply extend_proves; [exact LIFT | exact PLUS']. }
        { eapply extend_proves; [exact LIFT | exact EQN]. }
        { eapply extend_proves; [exact LIFT | exact EQN'''']. }
        { eapply extend_proves; [exact LIFT | exact EQN''']. }
        { eapply extend_proves; [exact LIFT | exact IMP'']. }
        { eapply extend_proves; [exact LIFT | exact IMP''']. }
      * intros ps''' EXTENDS'' q'''' CODE'''.
        assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps''')).
        { intros p IN. eapply EXTENDS''. eapply EXTENDS'. eapply EXTENDS. exact IN. }
        eapply PA_closed_proof_program_result with (q := q'); [exact LEN | | exact CODE''' | ].
        { eapply extend_proves; [exact LIFT | exact INPUT]. }
        { eapply extend_proves; [exact LIFT | exact PROVE]. }
      * eapply extend_proves; [exact EXTENDS' | ]. eapply extend_proves; [exact EXTENDS | exact IMP'''].
    + intros ps'' EXTENDS' q''' CODE''.
      eapply PA_program_compose1_case with (PROVE := CODE''); [exact LEN | ]. intros ps''' EXTENDS'' t INPUT' REFL.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps''')).
      { intros p IN. eapply EXTENDS''. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_numeral_refl_closed with (t := t) (t' := u); [exact REFL | | ].
      * eapply PA_code_numeral_value with (n := n) (f := f) (PR := PR) (ins := ins); [exact LEN | exact INPUT' | ]. eapply extend_proves; [exact LIFT | exact NUMERAL].
      * eapply extend_proves; [exact LIFT | exact EQN''''].
    + eapply extend_proves; [exact EXTENDS | exact IMP''].
Qed.

End MUL_STEP.

#[local] Opaque isPR_numeral_mul_step_code.

Theorem PA_numeral_mul_step_result (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (f'' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (PR'' : isPR n f'') (ins : list (trm L_arith)) (q : trm L_arith) (q' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (v'' : trm L_arith) (v''' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (LEN : length ins = n)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_mul_step_code n f f' f'' PR PR' PR''))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR'')) ins q')
  (PROVE : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q' c)
  (NUMERAL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins u)
  (NUMERAL' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f' PR'))) ins u')
  (NUMERAL'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n (fun xs : Vector.t nat n => f xs * f' xs) (isPR2_compose n Nat.mul f f' isPR2_mul PR PR')))) ins u'')
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u'] v)
  (MULT : PA_context ps ⊢ program_at (node2_program 4) [u; v] v')
  (MULT' : PA_context ps ⊢ program_at (node2_program 4) [u; u'] v'')
  (PLUS : PA_context ps ⊢ program_at (node2_program 3) [u''; u] v''')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v''; u''] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [v'; v'''] c')
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c'.
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 3)) (ins := [v''; u]); [reflexivity | ]. intros v''''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v'; v'''']); [reflexivity | ]. intros c''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v''''; v''']); [reflexivity | ]. intros c'''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u; u]); [reflexivity | ]. intros c''''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'''; c']); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c''; imp]); [reflexivity | ]. intros imp'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c''''; c''']); [reflexivity | ]. intros imp''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; imp'']); [reflexivity | ]. intros imp'''.
  set (ps' := program_at (node2_program 8) [c; imp''] imp''' :: program_at (node2_program 8) [c''''; c'''] imp'' :: program_at (node2_program 8) [c''; imp] imp' :: program_at (node2_program 8) [c'''; c'] imp :: program_at (node2_program 6) [u; u] c'''' :: program_at (node2_program 6) [v''''; v'''] c''' :: program_at (node2_program 6) [v'; v''''] c'' :: program_at (node2_program 3) [v''; u] v'''' :: ps).
  change (PA_context ps' ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c').
  assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps')).
  { intros p IN. unfold ps'. simpl. do 8 (rewrite E.in_insert_iff; right). exact IN. }
  assert (CODES : numeral_mul_step_codes ps' n f f' PR PR' ins c c').
  { eapply numeral_mul_step_codes_intro with (u := u) (u' := u') (u'' := u'') (v := v) (v' := v') (v'' := v'') (v''' := v'''') (v'''' := v''') (c'' := c'') (c''' := c''') (c'''' := c'''') (imp := imp) (imp' := imp') (imp'' := imp'') (imp''' := imp''').
    - eapply extend_proves; [exact LIFT | exact NUMERAL].
    - eapply extend_proves; [exact LIFT | exact NUMERAL'].
    - eapply extend_proves; [exact LIFT | exact NUMERAL''].
    - eapply extend_proves; [exact LIFT | exact SUCC].
    - eapply extend_proves; [exact LIFT | exact MULT].
    - eapply extend_proves; [exact LIFT | exact MULT'].
    - unfold ps'. do 7 eapply proves_insert. eapply proves_insert_hyp.
    - eapply extend_proves; [exact LIFT | exact PLUS].
    - eapply extend_proves; [exact LIFT | exact EQN].
    - eapply extend_proves; [exact LIFT | exact EQN'].
    - unfold ps'. do 6 eapply proves_insert. eapply proves_insert_hyp.
    - unfold ps'. do 5 eapply proves_insert. eapply proves_insert_hyp.
    - unfold ps'. do 4 eapply proves_insert. eapply proves_insert_hyp.
    - unfold ps'. do 3 eapply proves_insert. eapply proves_insert_hyp.
    - unfold ps'. do 2 eapply proves_insert. eapply proves_insert_hyp.
    - unfold ps'. eapply proves_insert. eapply proves_insert_hyp.
    - unfold ps'. eapply proves_insert_hyp.
  }
  eapply PA_numeral_mul_step_closed with (n := n) (PR := PR) (PR' := PR') (PR'' := PR'') (ins := ins) (q' := q'); [exact LEN | exact CODES | | | ].
  - eapply extend_proves; [exact LIFT | exact CODE].
  - eapply extend_proves; [exact LIFT | exact INPUT].
  - eapply extend_proves; [exact LIFT | exact PROVE].
Qed.

(** The codes combined by [isPR_numeral_mul_next_code], computed in [PA_context ps]. *)
Variant numeral_mul_next_codes (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f) (PR' : isPR n f') (ins : list (trm L_arith)) (c : trm L_arith) (c''' : trm L_arith) : Prop :=
  | numeral_mul_next_codes_intro (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (u''' : trm L_arith) (v : trm L_arith) (v' : trm L_arith) (v'' : trm L_arith) (v''' : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith)
    (NUMERAL : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f PR))) ins u)
    (NUMERAL' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n f' PR'))) ins u')
    (NUMERAL'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n (fun xs : Vector.t nat n => f xs * f' xs) (isPR2_compose n Nat.mul f f' isPR2_mul PR PR')))) ins u'')
    (NUMERAL''' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral n (fun xs : Vector.t nat n => f xs * f' xs + f xs) (isPR2_compose n Nat.add (fun xs : Vector.t nat n => f xs * f' xs) f isPR2_add (isPR2_compose n Nat.mul f f' isPR2_mul PR PR') PR)))) ins u''')
    (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u'] v)
    (MULT : PA_context ps ⊢ program_at (node2_program 4) [u; v] v')
    (MULT' : PA_context ps ⊢ program_at (node2_program 4) [u; u'] v'')
    (PLUS : PA_context ps ⊢ program_at (node2_program 3) [u''; u] v''')
    (EQN : PA_context ps ⊢ program_at (node2_program 6) [v''; u''] c)
    (EQN' : PA_context ps ⊢ program_at (node2_program 6) [v'; v'''] c')
    (EQN'' : PA_context ps ⊢ program_at (node2_program 6) [v'''; u'''] c'')
    (EQN''' : PA_context ps ⊢ program_at (node2_program 6) [v'; u'''] c''')
    (IMP : PA_context ps ⊢ program_at (node2_program 8) [c''; c'''] imp)
    (IMP' : PA_context ps ⊢ program_at (node2_program 8) [c'; imp] imp')
    : numeral_mul_next_codes ps n f f' PR PR' ins c c'''.

Section MUL_NEXT.

Context (ps : list (frm L_arith)) (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (f'' : Vector.t nat n -> nat).
Context (PR : isPR n f) (PR' : isPR n f') (PR'' : isPR n f'').
Context (ins : list (trm L_arith)) (LEN : length ins = n).
Context (c : trm L_arith) (c''' : trm L_arith).
Context (CODES : numeral_mul_next_codes ps n f f' PR PR' ins c c''').

Theorem PA_numeral_mul_next_closed (q : trm L_arith) (q' : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_numeral_mul_next_code n f f' f'' PR PR' PR''))) ins q)
  (INPUT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program PR'')) ins q')
  (PROVE : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q' c)
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c'''.
Proof.
  destruct CODES as [u u' u'' u''' v v' v'' v''' c' c'' imp imp' NUMERAL NUMERAL' NUMERAL'' NUMERAL''' SUCC MULT MULT' PLUS EQN EQN' EQN'' EQN''' IMP IMP'].
  set (PR_mul := isPR2_compose n Nat.mul f f' isPR2_mul PR PR').
  set (PR_add := isPR2_compose n Nat.add (fun xs : Vector.t nat n => f xs * f' xs) f isPR2_add PR_mul PR).
  set (env := fun xs : Vector.t nat n => fun z : ivar => if z =? 3 then f xs * f' xs + f xs else numeral_env3 (f xs) (f' xs) (f xs * f' xs) z).
  set (PR_env := fun z : ivar => isPR_numeral_env4 n f f' (fun xs : Vector.t nat n => f xs * f' xs) (fun xs : Vector.t nat n => f xs * f' xs + f xs) PR PR' PR_mul PR_add z).
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 0) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u) by exact NUMERAL.
  assert (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 1) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u') by exact NUMERAL'.
  assert (VALUE'' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 2) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u'') by exact NUMERAL''.
  assert (VALUE''' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Var_trm 3) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins u''') by exact NUMERAL'''.
  assert (LEFT : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Mult (Var_trm 0) (Succ (Var_trm 1))) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v').
  { eapply PA_code_subst_mult_intro; [exact LEN | exact VALUE | | exact MULT]. eapply PA_code_subst_succ_intro; [exact LEN | exact VALUE' | exact SUCC]. }
  assert (MIDDLE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_subst_trm n (fun xs : Vector.t nat n => numeral_subst (env xs)) (Plus (Var_trm 2) (Var_trm 0)) (fun x : ivar => isPR_code_numeral n (fun xs : Vector.t nat n => env xs x) (PR_env x))))) ins v''').
  { eapply PA_code_subst_plus_intro; [exact LEN | exact VALUE'' | exact VALUE | exact PLUS]. }
  unfold isPR_numeral_mul_next_code in CODE. fold PR_mul PR_add env PR_env in CODE.
  eapply PA_closed_proof_MP_factory with (c := c'') (imp := imp); [exact LEN | exact CODE | | | exact IMP].
  - intros ps' EXTENDS q'' CODE'.
    eapply PA_closed_proof_MP_factory with (c := c') (imp := imp'); [exact LEN | exact CODE' | | | ].
    + intros ps'' EXTENDS' q''' CODE''.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
      { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_quoted_transitivity_code_closed with (u := v') (u' := v''') (u'' := u''') (c := c') (c' := c'') (c'' := c''') (imp := imp); [exact LEN | exact CODE'' | | | | | | | | ].
      * eapply extend_proves; [exact LIFT | exact LEFT].
      * eapply extend_proves; [exact LIFT | exact MIDDLE].
      * eapply extend_proves; [exact LIFT | exact VALUE'''].
      * eapply extend_proves; [exact LIFT | exact EQN'].
      * eapply extend_proves; [exact LIFT | exact EQN''].
      * eapply extend_proves; [exact LIFT | exact EQN'''].
      * eapply extend_proves; [exact LIFT | exact IMP].
      * eapply extend_proves; [exact LIFT | exact IMP'].
    + intros ps'' EXTENDS' q''' CODE''.
      assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
      { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
      eapply PA_numeral_mul_step_result with (q' := q') (u := u) (u' := u') (u'' := u'') (v := v) (v' := v') (v'' := v'') (v''' := v''') (c := c); [exact LEN | exact CODE'' | | | | | | | | | | | ].
      * eapply extend_proves; [exact LIFT | exact INPUT].
      * eapply extend_proves; [exact LIFT | exact PROVE].
      * eapply extend_proves; [exact LIFT | exact NUMERAL].
      * eapply extend_proves; [exact LIFT | exact NUMERAL'].
      * eapply extend_proves; [exact LIFT | exact NUMERAL''].
      * eapply extend_proves; [exact LIFT | exact SUCC].
      * eapply extend_proves; [exact LIFT | exact MULT].
      * eapply extend_proves; [exact LIFT | exact MULT'].
      * eapply extend_proves; [exact LIFT | exact PLUS].
      * eapply extend_proves; [exact LIFT | exact EQN].
      * eapply extend_proves; [exact LIFT | exact EQN'].
    + eapply extend_proves; [exact EXTENDS | exact IMP'].
  - intros ps' EXTENDS q'' CODE'.
    eapply PA_program_compose2_case with (PROVE := CODE'); [exact LEN | ]. intros ps'' EXTENDS' t t' INPUT' INPUT'' ADD.
    assert (LIFT : E.isSubsetOf (PA_context ps) (PA_context ps'')).
    { intros p IN. eapply EXTENDS'. eapply EXTENDS. exact IN. }
    eapply PA_numeral_add_closed with (t := t) (t' := t') (u := u'') (u' := u) (u'' := u''') (v := v'''); [exact ADD | | | | | ].
    + eapply PA_code_numeral_value with (PR := PR_mul) (ins := ins); [exact LEN | exact INPUT' | ]. eapply extend_proves; [exact LIFT | exact NUMERAL''].
    + eapply PA_code_numeral_value with (PR := PR) (ins := ins); [exact LEN | exact INPUT'' | ]. eapply extend_proves; [exact LIFT | exact NUMERAL].
    + eapply PA_code_numeral_value with (PR := PR_add) (ins := ins); [exact LEN | | ].
      * eapply PA_program_compose2 with (PR_f := isPR2_add) (t := t) (t' := t'); [exact LEN | exact INPUT' | exact INPUT'' | eapply PA_program_add_value].
      * eapply extend_proves; [exact LIFT | exact NUMERAL'''].
    + eapply extend_proves; [exact LIFT | exact PLUS].
    + eapply extend_proves; [exact LIFT | exact EQN''].
Qed.

End MUL_NEXT.

Definition numeral_mul_program : MuRec 2 :=
  fromPrimRec (isPR_program isPR2_numeral_mul_code).

Definition numeral_mul_next_program : MuRec 3 :=
  fromPrimRec (isPR_program (isPR_numeral_mul_next_code 3 (fun xs : Vector.t nat 3 => xs !! FS (FS FZ)) (fun xs : Vector.t nat 3 => xs !! FZ) (fun xs : Vector.t nat 3 => xs !! FS FZ) (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ) (isPR_proj 3 (FS FZ)))).

#[local] Opaque isPR1_numeral_mul_zero_code isPR_numeral_mul_next_code.

Corollary numeral_mul_program_equation
  : numeral_mul_program = MR_compose (MRs_cons (MR_proj (FS FZ)) (MRs_cons (MR_proj FZ) MRs_nil)) (MR_primRec (fromPrimRec (isPR_program isPR1_numeral_mul_zero_code)) numeral_mul_next_program).
Proof.
  unfold numeral_mul_program, numeral_mul_next_program, isPR2_numeral_mul_code, isPR2_primRec.
  destruct isPR1_numeral_mul_zero_code.
  destruct (isPR_numeral_mul_next_code 3 (fun xs : Vector.t nat 3 => xs !! FS (FS FZ)) (fun xs : Vector.t nat 3 => xs !! FZ) (fun xs : Vector.t nat 3 => xs !! FS FZ) (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ) (isPR_proj 3 (FS FZ))). reflexivity.
Qed.

Lemma PA_numeral_mul_zero (ps : list (frm L_arith)) (t : trm L_arith) (q : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR1_numeral_mul_zero_code)) [t] q)
  : PA_context ps ⊢ program_at numeral_mul_program [t; Zero] q.
Proof.
  rewrite numeral_mul_program_equation. eapply PA_program_compose_intro with (mids := [Zero; t]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_primRec_zero; [reflexivity | exact CODE].
Qed.

Lemma PA_numeral_mul_succ (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (q : trm L_arith) (q' : trm L_arith)
  (CODE : PA_context ps ⊢ program_at numeral_mul_program [t; t'] q)
  (STEP : PA_context ps ⊢ program_at numeral_mul_next_program [t'; q; t] q')
  : PA_context ps ⊢ program_at numeral_mul_program [t; Succ t'] q'.
Proof.
  rewrite numeral_mul_program_equation in CODE |- *.
  eapply PA_program_compose_intro with (mids := [Succ t'; t]); [reflexivity | reflexivity | | ].
  - eapply ConjunctionI.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + eapply ConjunctionI; [ | eapply EquationI]. eapply PA_program_proj_value with (i := FZ). reflexivity.
  - eapply PA_program_primRec_succ with (out := q); [reflexivity | | exact STEP].
    eapply PA_program_compose_case with (PROVE := CODE); [reflexivity | ]. intros ps' EXTENDS mids LEN INPUTS VALUE.
    destruct mids as [ | u [ | u' [ | u'' mids]]]; simpl in LEN; try discriminate LEN.
    eapply program_binary_transport with (t := u) (u := u'); [ | | exact VALUE].
    + eapply BiconditionalE1 with (A := program_at (MR_proj (FS FZ)) [t; t'] u).
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := FS FZ) (ins := [t; t']). reflexivity.
      * eapply ConjunctionE1. exact INPUTS.
    + eapply BiconditionalE1 with (A := program_at (MR_proj FZ) [t; t'] u').
      * eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_program_proj with (i := FZ) (ins := [t; t']). reflexivity.
      * eapply ConjunctionE1. eapply ConjunctionE2. exact INPUTS.
Qed.

#[local] Opaque numeral_mul_program.

Definition numeral_mul_matrix : trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> trm L_arith -> frm L_arith :=
  numeral_binary_matrix numeral_mul_program 4 Mult.

Definition numeral_mul_witness : trm L_arith -> trm L_arith -> frm L_arith :=
  numeral_binary_witness numeral_mul_program 4 Mult.

Corollary numeral_mul_witness_subst (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith)
  : subst_frm s (numeral_mul_witness t t') = numeral_mul_witness (subst_trm s t) (subst_trm s t').
Proof.
  eapply numeral_binary_witness_subst. eapply is_free_in_trm_Mult.
Qed.

Corollary PA_numeral_mul_witness_intro (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (NUMERAL'' : PA_context ps ⊢ program_at numeral_program [Mult t t'] u'')
  (MULT : PA_context ps ⊢ program_at (node2_program 4) [u; u'] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v; u''] c)
  (CODE : PA_context ps ⊢ program_at numeral_mul_program [t; t'] q)
  (PROVE : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c)
  : PA_context ps ⊢ numeral_mul_witness t t'.
Proof.
  eapply PA_numeral_binary_witness_intro with (p := numeral_mul_program) (tag := 4) (op := Mult) (OP_SUBST := subst_trm_Mult) (u := u) (u' := u') (u'' := u'') (v := v) (c := c) (q := q); [exact NUMERAL | exact NUMERAL' | exact NUMERAL'' | exact MULT | exact EQN | exact CODE | exact PROVE].
Qed.

Corollary PA_numeral_mul_witness_case (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (C : frm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_mul_witness t t')
  (CASE : forall u : trm L_arith, forall u' : trm L_arith, forall u'' : trm L_arith, forall v : trm L_arith, forall c : trm L_arith, forall q : trm L_arith, PA_context (numeral_mul_matrix t t' u u' u'' v c q :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  eapply PA_numeral_binary_witness_case with (p := numeral_mul_program) (tag := 4) (op := Mult) (OP_SUBST := subst_trm_Mult); [exact WITNESS | exact CASE].
Qed.

Lemma PA_numeral_mul_witness_zero (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ numeral_mul_witness t Zero.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [t]); [reflexivity | ]. intros u.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 4)) (ins := [u; numeral (code_trm Zero)]); [reflexivity | ]. intros v.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v; numeral (code_trm Zero)]); [reflexivity | ]. intros c.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_mul_zero_code) (ins := [t]); [reflexivity | ]. intros q.
  eapply PA_numeral_mul_witness_intro with (u := u) (u' := numeral (code_trm Zero)) (u'' := numeral (code_trm Zero)) (v := v) (c := c) (q := q).
  - do 3 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_zero.
  - eapply ImplicationE with (A := program_at numeral_program [Zero] (numeral (code_trm Zero))).
    + eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
      eapply proves_symmetry. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q5_inst.
    + eapply PA_numeral_zero.
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_mul_zero. eapply proves_insert_hyp.
  - eapply PA_numeral_mul_zero_closed with (t := t) (t' := u) (u := v); [eapply proves_insert_hyp | | | ].
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Lemma PA_numeral_mul_witness_succ (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith) (q : trm L_arith)
  (MATRIX : PA_context ps ⊢ numeral_mul_matrix t t' u u' u'' v c q)
  : PA_context ps ⊢ numeral_mul_witness t (Succ t').
Proof.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u']); [reflexivity | ]. intros u'''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 4)) (ins := [u; u''']); [reflexivity | ]. intros v'.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [Plus (Mult t t') t]); [reflexivity | ]. intros u''''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 3)) (ins := [u''; u]); [reflexivity | ]. intros v''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v'; u'''']); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v'; v'']); [reflexivity | ]. intros c''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v''; u'''']); [reflexivity | ]. intros c'''.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c'''; c']); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c''; imp]); [reflexivity | ]. intros imp'.
  eapply PA_program_total_case with (p := isPR_program (isPR_numeral_mul_next_code 3 (fun xs : Vector.t nat 3 => xs !! FS (FS FZ)) (fun xs : Vector.t nat 3 => xs !! FZ) (fun xs : Vector.t nat 3 => xs !! FS FZ) (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ) (isPR_proj 3 (FS FZ)))) (ins := [t'; q; t]); [reflexivity | ]. intros q'.
  set (ps' := program_at numeral_mul_next_program [t'; q; t] q' :: program_at (node2_program 8) [c''; imp] imp' :: program_at (node2_program 8) [c'''; c'] imp :: program_at (node2_program 6) [v''; u''''] c''' :: program_at (node2_program 6) [v'; v''] c'' :: program_at (node2_program 6) [v'; u''''] c' :: program_at (node2_program 3) [u''; u] v'' :: program_at numeral_program [Plus (Mult t t') t] u'''' :: program_at (node2_program 4) [u; u'''] v' :: program_at (node1_program 2) [u'] u''' :: ps).
  fold numeral_mul_next_program. change (PA_context ps' ⊢ numeral_mul_witness t (Succ t')).
  assert (MATRIX' : PA_context ps' ⊢ numeral_mul_matrix t t' u u' u'' v c q).
  { unfold ps'. do 10 eapply proves_insert. exact MATRIX. }
  assert (NUMERAL : PA_context ps' ⊢ program_at numeral_program [t] u).
  { eapply ConjunctionE1. exact MATRIX'. }
  assert (NUMERAL' : PA_context ps' ⊢ program_at numeral_program [t'] u').
  { eapply ConjunctionE1. eapply ConjunctionE2. exact MATRIX'. }
  assert (NUMERAL'' : PA_context ps' ⊢ program_at numeral_program [Mult t t'] u'').
  { eapply ConjunctionE1. do 2 eapply ConjunctionE2. exact MATRIX'. }
  assert (NUMERAL''' : PA_context ps' ⊢ program_at numeral_program [Plus (Mult t t') t] u'''').
  { unfold ps'. do 7 eapply proves_insert. eapply proves_insert_hyp. }
  assert (PRODUCT : PA_context ps' ⊢ program_at (fromPrimRec (isPR_program (isPR2_compose 3 Nat.mul (fun xs : Vector.t nat 3 => xs !! FS (FS FZ)) (fun xs : Vector.t nat 3 => xs !! FZ) isPR2_mul (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ)))) [t'; q; t] (Mult t t')).
  { eapply PA_program_compose2 with (PR_f := isPR2_mul) (t := t) (t' := t'); [reflexivity | | | eapply PA_program_mul_value].
    - eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
    - eapply PA_program_proj_value with (i := FZ). reflexivity.
  }
  eapply PA_numeral_mul_witness_intro with (u := u) (u' := u''') (u'' := u'''') (v := v') (c := c') (q := q'); [exact NUMERAL | | | | | | ].
  - eapply PA_numeral_succ with (c := u'); [exact NUMERAL' | ]. unfold ps'. do 9 eapply proves_insert. eapply proves_insert_hyp.
  - eapply ImplicationE with (A := program_at numeral_program [Plus (Mult t t') t] u''''); [ | exact NUMERAL'''].
    eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros [ | z] LT; [ | lia].
    eapply proves_symmetry. eapply extend_proves; [eapply PA_context_extends | ]. eapply PA_from_Q. eapply Q6_inst.
  - unfold ps'. do 8 eapply proves_insert. eapply proves_insert_hyp.
  - unfold ps'. do 5 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_mul_succ with (q := q).
    + eapply ConjunctionE1. do 5 eapply ConjunctionE2. exact MATRIX'.
    + unfold ps'. eapply proves_insert_hyp.
  - assert (CODES : numeral_mul_next_codes ps' 3 _ _ (isPR_proj 3 (FS (FS FZ))) (isPR_proj 3 FZ) [t'; q; t] c c').
    { eapply numeral_mul_next_codes_intro with (u := u) (u' := u') (u'' := u'') (u''' := u'''') (v := u''') (v' := v') (v'' := v) (v''' := v'') (c' := c'') (c'' := c''') (imp := imp) (imp' := imp').
      - eapply PA_code_numeral_intro with (t := t); [reflexivity | | exact NUMERAL]. eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
      - eapply PA_code_numeral_intro with (t := t'); [reflexivity | | exact NUMERAL']. eapply PA_program_proj_value with (i := FZ). reflexivity.
      - eapply PA_code_numeral_intro with (t := Mult t t'); [reflexivity | exact PRODUCT | exact NUMERAL''].
      - eapply PA_code_numeral_intro with (t := Plus (Mult t t') t); [reflexivity | | exact NUMERAL'''].
        eapply PA_program_compose2 with (PR_f := isPR2_add) (t := Mult t t') (t' := t); [reflexivity | exact PRODUCT | | eapply PA_program_add_value].
        eapply PA_program_proj_value with (i := FS (FS FZ)). reflexivity.
      - unfold ps'. do 9 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 8 eapply proves_insert. eapply proves_insert_hyp.
      - eapply ConjunctionE1. do 3 eapply ConjunctionE2. exact MATRIX'.
      - unfold ps'. do 6 eapply proves_insert. eapply proves_insert_hyp.
      - eapply ConjunctionE1. do 4 eapply ConjunctionE2. exact MATRIX'.
      - unfold ps'. do 4 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 3 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 5 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. do 2 eapply proves_insert. eapply proves_insert_hyp.
      - unfold ps'. eapply proves_insert. eapply proves_insert_hyp.
    }
    eapply PA_numeral_mul_next_closed with (n := 3) (PR := isPR_proj 3 (FS (FS FZ))) (PR' := isPR_proj 3 FZ) (PR'' := isPR_proj 3 (FS FZ)) (ins := [t'; q; t]) (q' := q); [reflexivity | exact CODES | | | ].
    + unfold ps'. eapply proves_insert_hyp.
    + eapply PA_program_proj_value with (i := FS FZ). reflexivity.
    + do 6 eapply ConjunctionE2. exact MATRIX'.
Qed.

Theorem PA_numeral_mul_witness
  : FolTheory.ofTheory PA_rec ⊢ numeral_mul_witness (Var_trm 0) (Var_trm 1).
Proof.
  eapply PA_induction_self with (x := 1).
  - rewrite numeral_mul_witness_subst. change (PA_context [] ⊢ numeral_mul_witness (Var_trm 0) Zero). eapply PA_numeral_mul_witness_zero.
  - rewrite numeral_mul_witness_subst. change (PA_context [numeral_mul_witness (Var_trm 0) (Var_trm 1)] ⊢ numeral_mul_witness (Var_trm 0) (Succ (Var_trm 1))).
    eapply PA_numeral_mul_witness_case with (t := Var_trm 0) (t' := Var_trm 1); [eapply proves_insert_hyp | ]. intros u u' u'' v c q.
    eapply PA_numeral_mul_witness_succ with (u := u) (u' := u') (u'' := u'') (v := v) (c := c) (q := q). eapply proves_insert_hyp.
Qed.

Lemma PA_numeral_mul_witness_at (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ numeral_mul_witness t t'.
Proof.
  assert (WITNESS : FolTheory.ofTheory PA_rec ⊢ subst_frm (list_subst [t; t']) (numeral_mul_witness (Var_trm 0) (Var_trm 1))).
  { eapply PA_substitutivity. exact PA_numeral_mul_witness. }
  rewrite numeral_mul_witness_subst in WITNESS. eapply extend_proves; [eapply PA_context_extends | exact WITNESS].
Qed.

Lemma PA_numeral_binary_exists (ps : list (frm L_arith)) (p : PrimRec 2) (tag : nat) (op : trm L_arith -> trm L_arith -> trm L_arith) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (u'' : trm L_arith) (v : trm L_arith) (c : trm L_arith)
  (OP_SUBST : forall s : subst L_arith, forall t : trm L_arith, forall t' : trm L_arith, subst_trm s (op t t') = op (subst_trm s t) (subst_trm s t'))
  (WITNESS : PA_context ps ⊢ numeral_binary_witness (fromPrimRec p) tag op t t')
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (NUMERAL'' : PA_context ps ⊢ program_at numeral_program [op t t'] u'')
  (BINARY : PA_context ps ⊢ program_at (node2_program tag) [u; u'] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v; u''] c)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c.
Proof.
  eapply PA_program_total_case with (p := p) (ins := [t; t']); [reflexivity | ]. intros q.
  eapply PA_closed_proof_exists_intro with (q := q).
  eapply PA_numeral_binary_closed with (p := fromPrimRec p) (tag := tag) (op := op) (OP_SUBST := OP_SUBST) (t := t) (t' := t') (u := u) (u' := u') (u'' := u'') (v := v); [ | eapply proves_insert_hyp | | | | | ].
  - eapply proves_insert. exact WITNESS.
  - eapply proves_insert. exact NUMERAL.
  - eapply proves_insert. exact NUMERAL'.
  - eapply proves_insert. exact NUMERAL''.
  - eapply proves_insert. exact BINARY.
  - eapply proves_insert. exact EQN.
Qed.

End NUMERAL_EVALUATION.

(** ** Numeral order *)

Definition pred_eq_template : frm L_arith :=
  Imp_frm (Eqn_frm (Succ (Var_trm 0)) (Succ (Var_trm 1))) (Eqn_frm (Var_trm 0) (Var_trm 1)).

Definition pred_eq_open_code : nat :=
  open2_code 0 1 pred_eq_template (node 0 [code_frm Q2_frm; 0]).

Lemma pred_eq_open_code_correct
  : Qproof_code pred_eq_open_code pred_eq_template.
Proof.
  eapply Qproof_code_open2; [reflexivity | ]. eapply Qproof_code_axiom. unfold Q_frms. simpl. tauto.
Qed.

Definition lt_step_left : frm L_arith :=
  Lt (Var_trm 0) (Succ (Var_trm 1)).

Definition lt_step_right : frm L_arith :=
  Dis_frm (Lt (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) (Var_trm 1)).

Definition lt_iff_open_code : nat :=
  open2_code 0 1 (Iff_frm lt_step_left lt_step_right) (node 0 [code_frm Q8_frm; 0]).

#[local] Opaque program_at numeral_program isPR_const.

Theorem PA_numeral_succ_not_zero_closed (ps : list (frm L_arith)) (t : trm L_arith) (u : trm L_arith) (v : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (q : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR1_numeral_succ_not_zero_code)) [t] q)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v; numeral (node 1 [])] c)
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] c')
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c'.
Proof.
  unfold isPR1_numeral_succ_not_zero_code in CODE.
  eapply PA_numeral_AllE_code_closed with (q' := numeral (node 0 [code_frm Q1_frm; 0])); [reflexivity | exact CODE | | | ].
  - eapply PA_program_const_value with (k := 1) (c := node 0 [code_frm Q1_frm; 0]). reflexivity.
  - eapply PA_Qproof_code_closed. eapply Qproof_code_axiom. unfold Q_frms. now left.
  - unfold isPR_numeral_subst_code. cbn [isPR_code_subst_frm isPR_code_subst_trm isPR_code_subst_trms Succ Zero].
    eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := c); [reflexivity | | exact NEG].
    eapply PA_program_compose2 with (PR_f := isPR2_node2 6) (t := v) (t' := numeral (node 1 [])); [reflexivity | | | exact EQN].
    + eapply PA_node_single_factory_intro with (t := u); [reflexivity | | exact SUCC].
      unfold isPR_numeral_one_subst, isPR_one_subst_trm. simpl Nat.eq_dec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext.
      eapply PA_code_numeral_intro with (t := t); [reflexivity | | exact NUMERAL]. eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_const_value with (k := 1) (c := node 1 []). reflexivity.
Qed.

Theorem PA_numeral_not_lt_zero_closed (ps : list (frm L_arith)) (t : trm L_arith) (u : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (q : trm L_arith)
  (CODE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program isPR1_numeral_not_lt_zero_code)) [t] q)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (LT : PA_context ps ⊢ program_at (node2_program 5) [u; numeral (node 1 [])] c)
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] c')
  : PA_context ps ⊢ closed_proof_at (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) q c'.
Proof.
  unfold isPR1_numeral_not_lt_zero_code in CODE.
  eapply PA_numeral_AllE_code_closed with (q' := numeral (node 0 [code_frm Q7_frm; 0])); [reflexivity | exact CODE | | | ].
  - eapply PA_program_const_value with (k := 1) (c := node 0 [code_frm Q7_frm; 0]). reflexivity.
  - eapply PA_Qproof_code_closed. eapply Qproof_code_axiom. unfold Q_frms. simpl. tauto.
  - unfold isPR_numeral_subst_code. cbn [isPR_code_subst_frm isPR_code_subst_trm isPR_code_subst_trms Lt Zero].
    eapply PA_program_compose1 with (PR_f := isPR1_node1 7) (t := c); [reflexivity | | exact NEG].
    eapply PA_node_pair_factory_intro with (t := u) (t' := numeral (node 1 [])); [reflexivity | | | exact LT].
    + unfold isPR_numeral_one_subst, isPR_one_subst_trm. simpl Nat.eq_dec. cbn [eq_rec_r eq_rec eq_rect eq_sym]. rewrite isPR_program_ext.
      eapply PA_code_numeral_intro with (t := t); [reflexivity | | exact NUMERAL]. eapply PA_program_proj_value with (i := FZ). reflexivity.
    + eapply PA_program_const_value with (k := 1) (c := node 1 []). reflexivity.
Qed.

Theorem PA_numeral_succ_not_zero_exists (ps : list (frm L_arith)) (t : trm L_arith) (u : trm L_arith) (v : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u] v)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [v; numeral (node 1 [])] c)
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] c')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c'.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_succ_not_zero_code) (ins := [t]); [reflexivity | ]. intros q.
  eapply PA_closed_proof_exists_intro with (q := q). eapply PA_numeral_succ_not_zero_closed with (t := t) (u := u) (v := v) (c := c); [eapply proves_insert_hyp | | | | ].
  - eapply proves_insert. exact NUMERAL.
  - eapply proves_insert. exact SUCC.
  - eapply proves_insert. exact EQN.
  - eapply proves_insert. exact NEG.
Qed.

Theorem PA_numeral_not_lt_zero_exists (ps : list (frm L_arith)) (t : trm L_arith) (u : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (LT : PA_context ps ⊢ program_at (node2_program 5) [u; numeral (node 1 [])] c)
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] c')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c'.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_not_lt_zero_code) (ins := [t]); [reflexivity | ]. intros q.
  eapply PA_closed_proof_exists_intro with (q := q). eapply PA_numeral_not_lt_zero_closed with (t := t) (u := u) (c := c); [eapply proves_insert_hyp | | | ].
  - eapply proves_insert. exact NUMERAL.
  - eapply proves_insert. exact LT.
  - eapply proves_insert. exact NEG.
Qed.

(** The same witness formula covers equality and order, in both polarities.
    The proof witness is accepted by the original PA_rec proof checker. *)
Section COMPARISON_WITNESS.

Context (tag : nat) (neg : bool).

Definition comparison_polarity_at (c : trm L_arith) (c' : trm L_arith) : frm L_arith :=
  if neg then program_at (node1_program 7) [c] c' else Eqn_frm c c'.

Corollary comparison_polarity_subst (s : subst L_arith) (c : trm L_arith) (c' : trm L_arith)
  : subst_frm s (comparison_polarity_at c c') = comparison_polarity_at (subst_trm s c) (subst_trm s c').
Proof.
  unfold comparison_polarity_at. destruct neg; [eapply program_at_subst | reflexivity]. reflexivity.
Qed.

Definition numeral_comparison_matrix (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) : frm L_arith :=
  Con_frm (program_at numeral_program [t] u) (Con_frm (program_at numeral_program [t'] u') (Con_frm (program_at (node2_program tag) [u; u'] c) (Con_frm (comparison_polarity_at c c') (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c')))).

Lemma numeral_comparison_matrix_subst (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  : subst_frm s (numeral_comparison_matrix t t' u u' c c') = numeral_comparison_matrix (subst_trm s t) (subst_trm s t') (subst_trm s u) (subst_trm s u') (subst_trm s c) (subst_trm s c').
Proof.
  unfold numeral_comparison_matrix, Con_frm. repeat first [rewrite subst_frm_Neg | rewrite subst_frm_Imp].
  rewrite !program_at_subst by reflexivity. rewrite comparison_polarity_subst, closed_proof_exists_subst. reflexivity.
Qed.

Lemma numeral_comparison_matrix_fresh (z : ivar) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (FRESH : Forall (fun t : trm L_arith => is_free_in_trm z t = false) [t; t'; u; u'; c; c'])
  : is_free_in_frm z (numeral_comparison_matrix t t' u u' c c') = false.
Proof.
  repeat rewrite Forall_cons_iff in FRESH. destruct FRESH as (T & T' & U & U' & C & C' & NIL).
  assert (NUMERAL : is_free_in_frm z (program_at numeral_program [t] u) = false).
  { eapply program_at_fresh; [reflexivity | | exact U]. repeat econs; assumption. }
  assert (NUMERAL' : is_free_in_frm z (program_at numeral_program [t'] u') = false).
  { eapply program_at_fresh; [reflexivity | | exact U']. repeat econs; assumption. }
  assert (ATOM : is_free_in_frm z (program_at (node2_program tag) [u; u'] c) = false).
  { eapply program_at_fresh; [reflexivity | | exact C]. repeat econs; assumption. }
  assert (POLARITY : is_free_in_frm z (comparison_polarity_at c c') = false).
  { unfold comparison_polarity_at. destruct neg.
    - eapply program_at_fresh; [reflexivity | | exact C']. repeat econs; assumption.
    - change (is_free_in_trm z c || is_free_in_trm z c' = false). rewrite C, C'. reflexivity.
  }
  assert (PROVE : is_free_in_frm z (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c') = false).
  { unfold closed_proof_exists. eapply list_template_fresh; [eapply closed_proof_exists_template_free | ]. repeat econs; assumption. }
  change (is_free_in_frm z (program_at numeral_program [t] u) || (is_free_in_frm z (program_at numeral_program [t'] u') || (is_free_in_frm z (program_at (node2_program tag) [u; u'] c) || (is_free_in_frm z (comparison_polarity_at c c') || is_free_in_frm z (closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c')))) = false).
  rewrite NUMERAL, NUMERAL', ATOM, POLARITY, PROVE. reflexivity.
Qed.

Definition numeral_comparison_template : frm L_arith :=
  Exs_frm 2 (Exs_frm 3 (Exs_frm 4 (Exs_frm 5 (numeral_comparison_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 5))))).

Definition numeral_comparison (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [t; t']) numeral_comparison_template.

Lemma numeral_comparison_template_free (z : ivar)
  (FREE : is_free_in_frm z numeral_comparison_template = true)
  : z < 2.
Proof.
  destruct (lt_dec z 2) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z numeral_comparison_template = false).
  { unfold numeral_comparison_template.
    destruct (Nat.eq_dec z 2) as [EQ | NE].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free. destruct (Nat.eq_dec z 3) as [EQ | NE'].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free. destruct (Nat.eq_dec z 4) as [EQ | NE''].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free. destruct (Nat.eq_dec z 5) as [EQ | NE'''].
    { subst z. eapply Exs_bound_closed. }
    eapply Exs_not_free. eapply numeral_comparison_matrix_fresh. repeat econs; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia.
  }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary numeral_comparison_subst (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith)
  : subst_frm s (numeral_comparison t t') = numeral_comparison (subst_trm s t) (subst_trm s t').
Proof.
  unfold numeral_comparison. rewrite subst_list_template by eapply numeral_comparison_template_free. reflexivity.
Qed.

Corollary numeral_comparison_instantiate (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  : subst_frm (cons_subst 5 c' (cons_subst 4 c (cons_subst 3 u' (cons_subst 2 u (list_subst [t; t']))))) (numeral_comparison_matrix (Var_trm 0) (Var_trm 1) (Var_trm 2) (Var_trm 3) (Var_trm 4) (Var_trm 5)) = numeral_comparison_matrix t t' u u' c c'.
Proof.
  rewrite numeral_comparison_matrix_subst. reflexivity.
Qed.

Lemma PA_numeral_comparison_intro (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (ATOM : PA_context ps ⊢ program_at (node2_program tag) [u; u'] c)
  (POLARITY : PA_context ps ⊢ comparison_polarity_at c c')
  (PROVE : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c')
  : PA_context ps ⊢ numeral_comparison t t'.
Proof.
  unfold numeral_comparison, numeral_comparison_template.
  eapply for_Exs_subst_I with (t := u). eapply for_Exs_subst_I with (t := u'). eapply for_Exs_subst_I with (t := c). eapply for_Exs_subst_I with (t := c').
  rewrite numeral_comparison_instantiate. unfold numeral_comparison_matrix.
  eapply ConjunctionI; [exact NUMERAL | ]. eapply ConjunctionI; [exact NUMERAL' | ]. eapply ConjunctionI; [exact ATOM | ]. eapply ConjunctionI; [exact POLARITY | exact PROVE].
Qed.

Lemma PA_numeral_comparison_case (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (C : frm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_comparison t t')
  (CASE : forall u : trm L_arith, forall u' : trm L_arith, forall c : trm L_arith, forall c' : trm L_arith, PA_context (numeral_comparison_matrix t t' u u' c c' :: ps) ⊢ C)
  : PA_context ps ⊢ C.
Proof.
  unfold numeral_comparison, numeral_comparison_template in WITNESS.
  eapply PA_Exs_subst_case with (PROVE := WITNESS). intros u.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros u'.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros c.
  eapply PA_Exs_subst_case; [eapply proves_insert_hyp | ]. intros c'.
  rewrite numeral_comparison_instantiate.
  eapply ImplicationE with (A := numeral_comparison_matrix t t' u u' c c'); [ | eapply proves_insert_hyp].
  do 4 eapply proves_insert. eapply ImplicationI. exact (CASE u u' c c').
Qed.

End COMPARISON_WITNESS.

Definition not_eq_flip_template : frm L_arith :=
  Imp_frm (Neg_frm (Eqn_frm (Var_trm 1) (Var_trm 0))) (Neg_frm (Eqn_frm (Var_trm 0) (Var_trm 1))).

Definition not_eq_flip_open_code : nat :=
  mp_code (code_proof (fun _ : frm L_arith => 0) (proof_cp1 (Eqn_frm (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 1) (Var_trm 0)))) (node 10 []).

Lemma not_eq_flip_open_code_correct
  : Qproof_code not_eq_flip_open_code not_eq_flip_template.
Proof.
  unfold not_eq_flip_open_code, not_eq_flip_template. eapply Qproof_code_mp.
  - eapply Qproof_code_empty with (pf := proof_cp1 (Eqn_frm (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 1) (Var_trm 0))).
  - eapply Qproof_code_empty with (pf := EQN_SYM).
Qed.

Definition not_eq_succ_template : frm L_arith :=
  Imp_frm (Neg_frm (Eqn_frm (Var_trm 0) (Var_trm 1))) (Neg_frm (Eqn_frm (Succ (Var_trm 0)) (Succ (Var_trm 1)))).

Definition not_eq_succ_open_code : nat :=
  mp_code (code_proof (fun _ : frm L_arith => 0) (proof_cp1 (Eqn_frm (Succ (Var_trm 0)) (Succ (Var_trm 1))) (Eqn_frm (Var_trm 0) (Var_trm 1)))) pred_eq_open_code.

Lemma not_eq_succ_open_code_correct
  : Qproof_code not_eq_succ_open_code not_eq_succ_template.
Proof.
  unfold not_eq_succ_open_code, not_eq_succ_template. eapply Qproof_code_mp.
  - eapply Qproof_code_empty with (pf := proof_cp1 (Eqn_frm (Succ (Var_trm 0)) (Succ (Var_trm 1))) (Eqn_frm (Var_trm 0) (Var_trm 1))).
  - exact pred_eq_open_code_correct.
Qed.

#[local] Opaque not_eq_flip_open_code not_eq_succ_open_code isPR_code_numeral.

Section COMPARISON_RULES.

Context (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith).
Context (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u).
Context (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u').

Theorem PA_numeral_not_eq_flip_rule (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith) (d' : trm L_arith) (imp : trm L_arith)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [u'; u] c')
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] d)
  (NEG' : PA_context ps ⊢ program_at (node1_program 7) [c'] d')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [d'; d] imp)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) imp.
Proof.
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral 2 (fun xs : Vector.t nat 2 => xs !! FZ) (isPR_proj 2 FZ)))) [t; t'] u).
  { eapply PA_code_numeral_intro with (n := 2) (f := fun xs : Vector.t nat 2 => xs !! FZ) (PR := isPR_proj 2 FZ) (ins := [t; t']) (t := t); [reflexivity | | exact NUMERAL]. eapply PA_program_proj_value with (i := FZ). reflexivity. }
  assert (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral 2 (fun xs : Vector.t nat 2 => xs !! FS FZ) (isPR_proj 2 (FS FZ))))) [t; t'] u').
  { eapply PA_code_numeral_intro with (n := 2) (f := fun xs : Vector.t nat 2 => xs !! FS FZ) (PR := isPR_proj 2 (FS FZ)) (ins := [t; t']) (t := t'); [reflexivity | | exact NUMERAL']. eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
  eapply PA_quoted_family_instance_exists with (n := 2) (ins := [t; t']) (k := 2) (p := not_eq_flip_template) (ts := @Var_trm L_arith) (env := fun xs : Vector.t nat 2 => fun _ : ivar => numeral_env3 (xs !! FZ) (xs !! FS FZ) 0) (PR := fun _ : ivar => isPR_numeral_env3 2 (fun xs : Vector.t nat 2 => xs !! FZ) (fun xs : Vector.t nat 2 => xs !! FS FZ) (fun _ : Vector.t nat 2 => 0) (isPR_proj 2 FZ) (isPR_proj 2 (FS FZ)) (isPR_const 2 0)) (q := not_eq_flip_open_code) (QFREE := eq_refl); [reflexivity | exact not_eq_flip_open_code_correct | ].
  cbn [isPR_quantifier_free_subst not_eq_flip_template isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst Nat.ltb Nat.leb isPR_numeral_env3].
  eapply PA_node_pair_factory_intro with (t := d') (t' := d); [reflexivity | | | exact IMP].
  - eapply PA_node_single_factory_intro with (t := c'); [reflexivity | | exact NEG'].
    eapply PA_node_pair_factory_intro with (t := u') (t' := u); [reflexivity | exact VALUE' | exact VALUE | exact EQN'].
  - eapply PA_node_single_factory_intro with (t := c); [reflexivity | | exact NEG].
    eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [reflexivity | exact VALUE | exact VALUE' | exact EQN].
Qed.

Theorem PA_numeral_not_eq_succ_rule (v : trm L_arith) (v' : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (d : trm L_arith) (d' : trm L_arith) (imp : trm L_arith)
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u] v)
  (SUCC' : PA_context ps ⊢ program_at (node1_program 2) [u'] v')
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (EQN' : PA_context ps ⊢ program_at (node2_program 6) [v; v'] c')
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] d)
  (NEG' : PA_context ps ⊢ program_at (node1_program 7) [c'] d')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [d; d'] imp)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) imp.
Proof.
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral 2 (fun xs : Vector.t nat 2 => xs !! FZ) (isPR_proj 2 FZ)))) [t; t'] u).
  { eapply PA_code_numeral_intro with (n := 2) (f := fun xs : Vector.t nat 2 => xs !! FZ) (PR := isPR_proj 2 FZ) (ins := [t; t']) (t := t); [reflexivity | | exact NUMERAL]. eapply PA_program_proj_value with (i := FZ). reflexivity. }
  assert (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral 2 (fun xs : Vector.t nat 2 => xs !! FS FZ) (isPR_proj 2 (FS FZ))))) [t; t'] u').
  { eapply PA_code_numeral_intro with (n := 2) (f := fun xs : Vector.t nat 2 => xs !! FS FZ) (PR := isPR_proj 2 (FS FZ)) (ins := [t; t']) (t := t'); [reflexivity | | exact NUMERAL']. eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
  eapply PA_quoted_family_instance_exists with (n := 2) (ins := [t; t']) (k := 2) (p := not_eq_succ_template) (ts := @Var_trm L_arith) (env := fun xs : Vector.t nat 2 => fun _ : ivar => numeral_env3 (xs !! FZ) (xs !! FS FZ) 0) (PR := fun _ : ivar => isPR_numeral_env3 2 (fun xs : Vector.t nat 2 => xs !! FZ) (fun xs : Vector.t nat 2 => xs !! FS FZ) (fun _ : Vector.t nat 2 => 0) (isPR_proj 2 FZ) (isPR_proj 2 (FS FZ)) (isPR_const 2 0)) (q := not_eq_succ_open_code) (QFREE := eq_refl); [reflexivity | exact not_eq_succ_open_code_correct | ].
  cbn [isPR_quantifier_free_subst not_eq_succ_template isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst Nat.ltb Nat.leb isPR_numeral_env3].
  eapply PA_node_pair_factory_intro with (t := d) (t' := d'); [reflexivity | | | exact IMP].
  - eapply PA_node_single_factory_intro with (t := c); [reflexivity | | exact NEG].
    eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [reflexivity | exact VALUE | exact VALUE' | exact EQN].
  - eapply PA_node_single_factory_intro with (t := c'); [reflexivity | | exact NEG'].
    eapply PA_node_pair_factory_intro with (t := v) (t' := v'); [reflexivity | | | exact EQN'].
    + eapply PA_node_single_factory_intro with (t := u); [reflexivity | exact VALUE | exact SUCC].
    + eapply PA_node_single_factory_intro with (t := u'); [reflexivity | exact VALUE' | exact SUCC'].
Qed.

End COMPARISON_RULES.

Section NUMERAL_COMPARISON.

#[local] Opaque numeral_comparison.

Theorem PA_numeral_comparison_refl (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ numeral_comparison 6 false t t.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [t]); [reflexivity | ]. intros u.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u; u]); [reflexivity | ]. intros c.
  eapply PA_numeral_comparison_intro with (u := u) (u' := u) (c := c) (c' := c).
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert_hyp.
  - eapply EquationI.
  - eapply PA_numeral_refl_exists with (t := t) (u := u); [ | eapply proves_insert_hyp]. eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_numeral_comparison_succ_zero (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ numeral_comparison 6 true (Succ t) Zero.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [t]); [reflexivity | ]. intros u.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u]); [reflexivity | ]. intros v.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v; numeral (node 1 [])]); [reflexivity | ]. intros c.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [c]); [reflexivity | ]. intros d.
  eapply PA_numeral_comparison_intro with (u := v) (u' := numeral (node 1 [])) (c := c) (c' := d); [ | eapply PA_numeral_zero | | eapply proves_insert_hyp | ].
  - eapply PA_numeral_succ with (c := u).
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_succ_not_zero_exists with (t := t) (u := u) (v := v) (c := c); [ | | | eapply proves_insert_hyp].
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_numeral_comparison_not_lt_zero (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ numeral_comparison 5 true t Zero.
Proof.
  eapply PA_program_total_case with (p := isPR_program isPR1_numeral_code) (ins := [t]); [reflexivity | ]. intros u.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 5)) (ins := [u; numeral (node 1 [])]); [reflexivity | ]. intros c.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [c]); [reflexivity | ]. intros d.
  eapply PA_numeral_comparison_intro with (u := u) (u' := numeral (node 1 [])) (c := c) (c' := d); [ | eapply PA_numeral_zero | | eapply proves_insert_hyp | ].
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_not_lt_zero_exists with (t := t) (u := u) (c := c); [ | | eapply proves_insert_hyp].
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Theorem PA_numeral_comparison_flip (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_comparison 6 true t t')
  : PA_context ps ⊢ numeral_comparison 6 true t' t.
Proof.
  eapply PA_numeral_comparison_case with (WITNESS := WITNESS). intros u u' c d.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u'; u]); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [c']); [reflexivity | ]. intros d'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [d; d']); [reflexivity | ]. intros imp.
  eapply PA_numeral_comparison_intro with (u := u') (u' := u) (c := c') (c' := d').
  - do 3 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
  - do 3 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_closed_proof_exists_MP with (c := d) (imp := imp); [ | | eapply proves_insert_hyp].
    + eapply PA_numeral_not_eq_flip_rule with (t := t') (t' := t) (u := u') (u' := u) (c := c') (c' := c) (d := d') (d' := d); [ | | | | | | eapply proves_insert_hyp].
      * do 3 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply ConjunctionE1. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
    + do 3 eapply proves_insert. do 4 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Theorem PA_numeral_comparison_succ (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_comparison 6 true t t')
  : PA_context ps ⊢ numeral_comparison 6 true (Succ t) (Succ t').
Proof.
  eapply PA_numeral_comparison_case with (WITNESS := WITNESS). intros u u' c d.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u]); [reflexivity | ]. intros v.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u']); [reflexivity | ]. intros v'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [v; v']); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [c']); [reflexivity | ]. intros d'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [d; d']); [reflexivity | ]. intros imp.
  eapply PA_numeral_comparison_intro with (u := v) (u' := v') (c := c') (c' := d').
  - eapply PA_numeral_succ with (c := u).
    + do 5 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
    + do 4 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_numeral_succ with (c := u').
    + do 5 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
    + do 3 eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_closed_proof_exists_MP with (c := d) (imp := imp); [ | | eapply proves_insert_hyp].
    + eapply PA_numeral_not_eq_succ_rule with (t := t) (t' := t') (u := u) (u' := u') (v := v) (v' := v') (c := c) (c' := c') (d := d) (d' := d'); [ | | | | | | | | eapply proves_insert_hyp].
      * do 5 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
      * do 5 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
      * do 4 eapply proves_insert. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply proves_insert_hyp.
      * do 5 eapply proves_insert. eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * do 5 eapply proves_insert. eapply ConjunctionE1. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
    + do 5 eapply proves_insert. do 4 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

End NUMERAL_COMPARISON.

Lemma numeral_comparison_fresh (tag : nat) (neg : bool) (z : ivar) (t : trm L_arith) (t' : trm L_arith)
  (FRESH : is_free_in_trm z t = false)
  (FRESH' : is_free_in_trm z t' = false)
  : is_free_in_frm z (numeral_comparison tag neg t t') = false.
Proof.
  unfold numeral_comparison. eapply list_template_fresh; [eapply numeral_comparison_template_free | ]. repeat econs; assumption.
Qed.

Lemma numeral_comparison_cong (Gamma : ensemble (frm L_arith)) (tag : nat) (neg : bool) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith)
  (EQ : Gamma ⊢ Eqn_frm t t')
  (EQ' : Gamma ⊢ Eqn_frm u u')
  : Gamma ⊢ Imp_frm (numeral_comparison tag neg t u) (numeral_comparison tag neg t' u').
Proof.
  unfold numeral_comparison. eapply proves_scoped_subst_eqn with (n := 2); [eapply numeral_comparison_template_free | ].
  intros z LT. destruct z as [ | [ | z]]; [exact EQ | exact EQ' | lia].
Qed.

#[local] Opaque numeral_comparison.

Definition numeral_neq_property (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  Imp_frm (Neg_frm (Eqn_frm t t')) (numeral_comparison 6 true t t').

Corollary numeral_neq_property_subst (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith)
  : subst_frm s (numeral_neq_property t t') = numeral_neq_property (subst_trm s t) (subst_trm s t').
Proof.
  unfold numeral_neq_property. rewrite subst_frm_Imp, subst_frm_Neg, subst_frm_Eqn, numeral_comparison_subst. reflexivity.
Qed.

Lemma numeral_neq_property_fresh (z : ivar) (t : trm L_arith) (t' : trm L_arith)
  (FRESH : is_free_in_trm z t = false)
  (FRESH' : is_free_in_trm z t' = false)
  : is_free_in_frm z (numeral_neq_property t t') = false.
Proof.
  change ((is_free_in_trm z t || is_free_in_trm z t') || is_free_in_frm z (numeral_comparison 6 true t t') = false).
  rewrite FRESH, FRESH'. eapply numeral_comparison_fresh; [exact FRESH | exact FRESH'].
Qed.

Definition numeral_neq_all_template : frm L_arith :=
  All_frm 1 (numeral_neq_property (Var_trm 0) (Var_trm 1)).

Definition numeral_neq_all (t : trm L_arith) : frm L_arith :=
  subst_frm (list_subst [t]) numeral_neq_all_template.

Lemma numeral_neq_all_template_free (z : ivar)
  (FREE : is_free_in_frm z numeral_neq_all_template = true)
  : z < 1.
Proof.
  change (is_free_in_frm z (numeral_neq_property (Var_trm 0) (Var_trm 1)) && negb (z =? 1) = true) in FREE.
  rewrite andb_true_iff, negb_true_iff, Nat.eqb_neq in FREE. destruct FREE as [FREE NE].
  destruct (lt_dec z 1) as [LT | GE]; [exact LT | ].
  assert (FRESH : is_free_in_frm z (numeral_neq_property (Var_trm 0) (Var_trm 1)) = false).
  { eapply numeral_neq_property_fresh; rewrite is_free_in_trm_Var, Nat.eqb_neq; lia. }
  rewrite FRESH in FREE. discriminate FREE.
Qed.

Corollary numeral_neq_all_subst (s : subst L_arith) (t : trm L_arith)
  : subst_frm s (numeral_neq_all t) = numeral_neq_all (subst_trm s t).
Proof.
  unfold numeral_neq_all. rewrite subst_list_template by eapply numeral_neq_all_template_free. reflexivity.
Qed.

Lemma numeral_neq_all_fresh (z : ivar) (t : trm L_arith)
  (FRESH : is_free_in_trm z t = false)
  : is_free_in_frm z (numeral_neq_all t) = false.
Proof.
  unfold numeral_neq_all. eapply list_template_fresh; [eapply numeral_neq_all_template_free | ]. repeat econs; assumption.
Qed.

Corollary numeral_neq_all_instantiate (t : trm L_arith) (t' : trm L_arith)
  : subst_frm (cons_subst 1 t' (list_subst [t])) (numeral_neq_property (Var_trm 0) (Var_trm 1)) = numeral_neq_property t t'.
Proof.
  rewrite numeral_neq_property_subst. reflexivity.
Qed.

Lemma PA_numeral_neq_all_intro (ps : list (frm L_arith)) (t : trm L_arith)
  (BODY : forall t' : trm L_arith, PA_context ps ⊢ numeral_neq_property t t')
  : PA_context ps ⊢ numeral_neq_all t.
Proof.
  unfold numeral_neq_all, numeral_neq_all_template. eapply PA_All_subst_intro. intros t'. rewrite numeral_neq_all_instantiate. exact (BODY t').
Qed.

Lemma PA_numeral_neq_all_elim (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (PROVE : PA_context ps ⊢ numeral_neq_all t)
  : PA_context ps ⊢ numeral_neq_property t t'.
Proof.
  rewrite <- numeral_neq_all_instantiate. eapply for_All_subst_E. exact PROVE.
Qed.

Theorem PA_numeral_neq_zero
  : FolTheory.ofTheory PA_rec ⊢ numeral_neq_property Zero (Var_trm 1).
Proof.
  eapply PA_induction_self with (x := 1).
  - rewrite numeral_neq_property_subst. change (FolTheory.ofTheory PA_rec ⊢ Imp_frm (Neg_frm (Eqn_frm Zero Zero)) (numeral_comparison 6 true Zero Zero)).
    eapply ImplicationI. eapply ContradictionE. eapply ContradictionI with (A := Eqn_frm Zero Zero); [eapply EquationI | eapply proves_insert_hyp].
  - rewrite numeral_neq_property_subst. change (PA_context [numeral_neq_property Zero (Var_trm 1)] ⊢ Imp_frm (Neg_frm (Eqn_frm Zero (Succ (Var_trm 1)))) (numeral_comparison 6 true Zero (Succ (Var_trm 1)))).
    eapply ImplicationI. eapply proves_insert. eapply PA_numeral_comparison_flip. eapply PA_numeral_comparison_succ_zero.
Qed.

Lemma PA_numeral_neq_zero_at (ps : list (frm L_arith)) (t : trm L_arith)
  : PA_context ps ⊢ numeral_neq_property Zero t.
Proof.
  assert (PROVE : FolTheory.ofTheory PA_rec ⊢ subst_frm (one_subst 1 t) (numeral_neq_property Zero (Var_trm 1))).
  { eapply PA_substitutivity. exact PA_numeral_neq_zero. }
  rewrite numeral_neq_property_subst in PROVE. eapply extend_proves; [eapply PA_context_extends | exact PROVE].
Qed.

Theorem PA_numeral_neq_all
  : FolTheory.ofTheory PA_rec ⊢ numeral_neq_all (Var_trm 0).
Proof.
  eapply PA_induction_self with (x := 0).
  - rewrite numeral_neq_all_subst. change (PA_context [] ⊢ numeral_neq_all Zero).
    eapply PA_numeral_neq_all_intro. intros t. eapply PA_numeral_neq_zero_at.
  - rewrite numeral_neq_all_subst. change (PA_context [numeral_neq_all (Var_trm 0)] ⊢ numeral_neq_all (Succ (Var_trm 0))).
    eapply PA_numeral_neq_all_intro. intros t.
    assert (PROVE : PA_context [numeral_neq_all (Var_trm 0)] ⊢ subst_frm (one_subst 2 t) (numeral_neq_property (Succ (Var_trm 0)) (Var_trm 2))).
    { eapply PA_induction_at.
      - eapply PA_context_extends.
      - intros p IN. change (p \in E.insert (numeral_neq_all (Var_trm 0)) (FolTheory.ofTheory PA_rec)) in IN.
        rewrite E.in_insert_iff in IN. destruct IN as [EQ | IN].
        + subst p. eapply numeral_neq_all_fresh. reflexivity.
        + eapply ofTheory_closed. exact IN.
      - rewrite numeral_neq_property_subst. change (PA_context [numeral_neq_all (Var_trm 0)] ⊢ Imp_frm (Neg_frm (Eqn_frm (Succ (Var_trm 0)) Zero)) (numeral_comparison 6 true (Succ (Var_trm 0)) Zero)).
        eapply ImplicationI. eapply proves_insert. eapply PA_numeral_comparison_succ_zero.
      - rewrite numeral_neq_property_subst. change (PA_context [numeral_neq_property (Succ (Var_trm 0)) (Var_trm 2); numeral_neq_all (Var_trm 0)] ⊢ Imp_frm (Neg_frm (Eqn_frm (Succ (Var_trm 0)) (Succ (Var_trm 2)))) (numeral_comparison 6 true (Succ (Var_trm 0)) (Succ (Var_trm 2)))).
        eapply ImplicationI. change (PA_context [Neg_frm (Eqn_frm (Succ (Var_trm 0)) (Succ (Var_trm 2))); numeral_neq_property (Succ (Var_trm 0)) (Var_trm 2); numeral_neq_all (Var_trm 0)] ⊢ numeral_comparison 6 true (Succ (Var_trm 0)) (Succ (Var_trm 2))).
        eapply PA_numeral_comparison_succ. eapply ImplicationE with (A := Neg_frm (Eqn_frm (Var_trm 0) (Var_trm 2))).
        + eapply PA_numeral_neq_all_elim. do 2 eapply proves_insert. eapply proves_insert_hyp.
        + eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply for_CP1. eapply ImplicationI. eapply Succ_cong. eapply proves_insert_hyp.
    }
    rewrite numeral_neq_property_subst in PROVE. exact PROVE.
Qed.

Theorem PA_numeral_not_eq (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (NE : PA_context ps ⊢ Neg_frm (Eqn_frm t t'))
  : PA_context ps ⊢ numeral_comparison 6 true t t'.
Proof.
  assert (ALL : FolTheory.ofTheory PA_rec ⊢ subst_frm (one_subst 0 t) (numeral_neq_all (Var_trm 0))).
  { eapply PA_substitutivity. exact PA_numeral_neq_all. }
  rewrite numeral_neq_all_subst in ALL. eapply ImplicationE; [ | exact NE]. eapply PA_numeral_neq_all_elim.
  eapply extend_proves; [eapply PA_context_extends | exact ALL].
Qed.

Theorem PA_numeral_eq (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (EQ : PA_context ps ⊢ Eqn_frm t t')
  : PA_context ps ⊢ numeral_comparison 6 false t t'.
Proof.
  eapply ImplicationE with (A := numeral_comparison 6 false t t).
  - eapply numeral_comparison_cong; [eapply EquationI | exact EQ].
  - eapply PA_numeral_comparison_refl.
Qed.

Theorem PA_numeral_comparison_proof (ps : list (frm L_arith)) (tag : nat) (neg : bool) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (c' : trm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_comparison tag neg t t')
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (ATOM : PA_context ps ⊢ program_at (node2_program tag) [u; u'] c)
  (POLARITY : PA_context ps ⊢ comparison_polarity_at neg c c')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) c'.
Proof.
  eapply PA_numeral_comparison_case with (WITNESS := WITNESS). intros u'' u''' d d'.
  set (ps' := numeral_comparison_matrix tag neg t t' u'' u''' d d' :: ps).
  assert (SAME : PA_context ps' ⊢ Eqn_frm u'' u).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact NUMERAL. }
    eapply ImplicationE with (A := program_at numeral_program [t] u'').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply ConjunctionE1. eapply proves_insert_hyp.
  }
  assert (SAME' : PA_context ps' ⊢ Eqn_frm u''' u').
  { eapply ImplicationE.
    2: { eapply proves_insert. exact NUMERAL'. }
    eapply ImplicationE with (A := program_at numeral_program [t'] u''').
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  assert (SAME'' : PA_context ps' ⊢ Eqn_frm d c).
  { eapply ImplicationE.
    2: { eapply proves_insert. exact ATOM. }
    eapply ImplicationE with (A := program_at (node2_program tag) [u; u'] d).
    - eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
    - eapply program_binary_transport with (t := u'') (u := u'''); [exact SAME | exact SAME' | ]. eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
  }
  assert (SAME''' : PA_context ps' ⊢ Eqn_frm d' c').
  { destruct neg.
    - eapply ImplicationE.
      2: { eapply proves_insert. exact POLARITY. }
      eapply ImplicationE with (A := program_at (node1_program 7) [c] d').
      + eapply extend_proves; [eapply PA_context_extends | eapply PA_program_functional]. reflexivity.
      + eapply ImplicationE with (A := program_at (node1_program 7) [d] d').
        * eapply program_at_cong; [reflexivity | reflexivity | | eapply EquationI]. intros z LT. destruct z; [exact SAME'' | lia].
        * eapply ConjunctionE1. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
    - eapply proves_transitivity with (t2 := d).
      + eapply proves_symmetry. eapply ConjunctionE1. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
      + eapply proves_transitivity with (t2 := c); [exact SAME'' | ]. eapply proves_insert. exact POLARITY.
  }
  eapply PA_closed_proof_exists_transport with (c := d'); [exact SAME''' | ]. do 4 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Corollary PA_numeral_not_eq_proof (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith) (c : trm L_arith) (d : trm L_arith)
  (NE : PA_context ps ⊢ Neg_frm (Eqn_frm t t'))
  (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u)
  (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u')
  (ATOM : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c)
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] d)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) d.
Proof.
  eapply PA_numeral_comparison_proof with (tag := 6) (neg := true) (t := t) (t' := t') (u := u) (u' := u') (c := c); [eapply PA_numeral_not_eq | exact NUMERAL | exact NUMERAL' | exact ATOM | exact NEG]. exact NE.
Qed.

Lemma lt_iff_open_code_correct
  : Qproof_code lt_iff_open_code (Iff_frm lt_step_left lt_step_right).
Proof.
  unfold lt_iff_open_code. eapply Qproof_code_open2; [reflexivity | ]. eapply Qproof_code_axiom. unfold Q_frms. simpl. tauto.
Qed.

Definition lt_elim_open_code (backward : bool) : nat :=
  if backward then mp_code (code_proof (fun _ : frm L_arith => 0) (proof_con_elim2 (Imp_frm lt_step_left lt_step_right) (Imp_frm lt_step_right lt_step_left))) lt_iff_open_code else mp_code (code_proof (fun _ : frm L_arith => 0) (proof_con_elim1 (Imp_frm lt_step_left lt_step_right) (Imp_frm lt_step_right lt_step_left))) lt_iff_open_code.

Lemma lt_elim_open_code_correct (backward : bool)
  : Qproof_code (lt_elim_open_code backward) (if backward then Imp_frm lt_step_right lt_step_left else Imp_frm lt_step_left lt_step_right).
Proof.
  destruct backward; unfold lt_elim_open_code; eapply Qproof_code_mp.
  - eapply Qproof_code_empty.
  - exact lt_iff_open_code_correct.
  - eapply Qproof_code_empty.
  - exact lt_iff_open_code_correct.
Qed.

Definition lt_step_template (eq : bool) : frm L_arith :=
  Imp_frm (if eq then Eqn_frm (Var_trm 0) (Var_trm 1) else Lt (Var_trm 0) (Var_trm 1)) lt_step_left.

Definition lt_step_open_code (eq : bool) : nat :=
  let p := if eq then Eqn_frm (Var_trm 0) (Var_trm 1) else Lt (Var_trm 0) (Var_trm 1) in mp_code (mp_code (code_proof (fun _ : frm L_arith => 0) (proof_compose p lt_step_right lt_step_left)) (lt_elim_open_code true)) (if eq then code_proof (fun _ : frm L_arith => 0) (proof_dis_intro2 (Lt (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) (Var_trm 1))) else code_proof (fun _ : frm L_arith => 0) (proof_dis_intro1 (Lt (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) (Var_trm 1)))).

Lemma lt_step_open_code_correct (eq : bool)
  : Qproof_code (lt_step_open_code eq) (lt_step_template eq).
Proof.
  unfold lt_step_open_code, lt_step_template. eapply Qproof_code_mp.
  - eapply Qproof_code_mp; [eapply Qproof_code_empty | exact (lt_elim_open_code_correct true)].
  - destruct eq; eapply Qproof_code_empty.
Qed.

Definition not_lt_step_template : frm L_arith :=
  Imp_frm (Neg_frm (Lt (Var_trm 0) (Var_trm 1))) (Imp_frm (Neg_frm (Eqn_frm (Var_trm 0) (Var_trm 1))) (Neg_frm lt_step_left)).

Definition not_lt_step_open_code : nat :=
  let q := mp_code (code_proof (fun _ : frm L_arith => 0) (proof_cp1 lt_step_left lt_step_right)) (lt_elim_open_code false) in let q' := mp_code (code_proof (fun _ : frm L_arith => 0) (proof_compose (Neg_frm (Eqn_frm (Var_trm 0) (Var_trm 1))) (Neg_frm lt_step_right) (Neg_frm lt_step_left))) q in mp_code (mp_code (code_proof (fun _ : frm L_arith => 0) (proof_compose (Neg_frm (Lt (Var_trm 0) (Var_trm 1))) (Imp_frm (Neg_frm (Eqn_frm (Var_trm 0) (Var_trm 1))) (Neg_frm lt_step_right)) (Imp_frm (Neg_frm (Eqn_frm (Var_trm 0) (Var_trm 1))) (Neg_frm lt_step_left)))) q') (code_proof (fun _ : frm L_arith => 0) (proof_not_dis (Lt (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) (Var_trm 1)))).

Lemma not_lt_step_open_code_correct
  : Qproof_code not_lt_step_open_code not_lt_step_template.
Proof.
  unfold not_lt_step_open_code, not_lt_step_template. eapply Qproof_code_mp; [ | eapply Qproof_code_empty].
  eapply Qproof_code_mp; [eapply Qproof_code_empty | ]. eapply Qproof_code_mp; [eapply Qproof_code_empty | ].
  eapply Qproof_code_mp; [eapply Qproof_code_empty | exact (lt_elim_open_code_correct false)].
Qed.

#[local] Opaque lt_iff_open_code lt_elim_open_code lt_step_open_code not_lt_step_open_code.

Section ORDER_RULES.

Context (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (u : trm L_arith) (u' : trm L_arith).
Context (NUMERAL : PA_context ps ⊢ program_at numeral_program [t] u).
Context (NUMERAL' : PA_context ps ⊢ program_at numeral_program [t'] u').

Theorem PA_numeral_lt_succ_rule (eq : bool) (v : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (imp : trm L_arith)
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u'] v)
  (ATOM : PA_context ps ⊢ program_at (node2_program (if eq then 6 else 5)) [u; u'] c)
  (LT : PA_context ps ⊢ program_at (node2_program 5) [u; v] c')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [c; c'] imp)
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) imp.
Proof.
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral 2 (fun xs : Vector.t nat 2 => xs !! FZ) (isPR_proj 2 FZ)))) [t; t'] u).
  { eapply PA_code_numeral_intro with (n := 2) (f := fun xs : Vector.t nat 2 => xs !! FZ) (PR := isPR_proj 2 FZ) (ins := [t; t']) (t := t); [reflexivity | | exact NUMERAL]. eapply PA_program_proj_value with (i := FZ). reflexivity. }
  assert (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral 2 (fun xs : Vector.t nat 2 => xs !! FS FZ) (isPR_proj 2 (FS FZ))))) [t; t'] u').
  { eapply PA_code_numeral_intro with (n := 2) (f := fun xs : Vector.t nat 2 => xs !! FS FZ) (PR := isPR_proj 2 (FS FZ)) (ins := [t; t']) (t := t'); [reflexivity | | exact NUMERAL']. eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
  destruct eq; [eapply PA_quoted_family_instance_exists with (n := 2) (ins := [t; t']) (k := 2) (ts := @Var_trm L_arith) (env := fun xs : Vector.t nat 2 => fun _ : ivar => numeral_env3 (xs !! FZ) (xs !! FS FZ) 0) (PR := fun _ : ivar => isPR_numeral_env3 2 (fun xs : Vector.t nat 2 => xs !! FZ) (fun xs : Vector.t nat 2 => xs !! FS FZ) (fun _ : Vector.t nat 2 => 0) (isPR_proj 2 FZ) (isPR_proj 2 (FS FZ)) (isPR_const 2 0)) (p := lt_step_template true) (q := lt_step_open_code true) (QFREE := eq_refl) | eapply PA_quoted_family_instance_exists with (n := 2) (ins := [t; t']) (k := 2) (ts := @Var_trm L_arith) (env := fun xs : Vector.t nat 2 => fun _ : ivar => numeral_env3 (xs !! FZ) (xs !! FS FZ) 0) (PR := fun _ : ivar => isPR_numeral_env3 2 (fun xs : Vector.t nat 2 => xs !! FZ) (fun xs : Vector.t nat 2 => xs !! FS FZ) (fun _ : Vector.t nat 2 => 0) (isPR_proj 2 FZ) (isPR_proj 2 (FS FZ)) (isPR_const 2 0)) (p := lt_step_template false) (q := lt_step_open_code false) (QFREE := eq_refl)].
  1, 4: reflexivity.
  1: exact (lt_step_open_code_correct true).
  2: exact (lt_step_open_code_correct false).
  all: cbn [isPR_quantifier_free_subst lt_step_template lt_step_left Lt isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst Nat.ltb Nat.leb isPR_numeral_env3].
  all: eapply PA_node_pair_factory_intro with (t := c) (t' := c'); [reflexivity | | | exact IMP].
  1, 3: eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [reflexivity | exact VALUE | exact VALUE' | exact ATOM].
  all: eapply PA_node_pair_factory_intro with (t := u) (t' := v); [reflexivity | exact VALUE | | exact LT].
  all: eapply PA_node_single_factory_intro with (t := u'); [reflexivity | exact VALUE' | exact SUCC].
Qed.

Theorem PA_numeral_not_lt_succ_rule (v : trm L_arith) (c : trm L_arith) (c' : trm L_arith) (c'' : trm L_arith) (d : trm L_arith) (d' : trm L_arith) (d'' : trm L_arith) (imp : trm L_arith) (imp' : trm L_arith)
  (SUCC : PA_context ps ⊢ program_at (node1_program 2) [u'] v)
  (LT : PA_context ps ⊢ program_at (node2_program 5) [u; u'] c)
  (EQN : PA_context ps ⊢ program_at (node2_program 6) [u; u'] c')
  (LT' : PA_context ps ⊢ program_at (node2_program 5) [u; v] c'')
  (NEG : PA_context ps ⊢ program_at (node1_program 7) [c] d)
  (NEG' : PA_context ps ⊢ program_at (node1_program 7) [c'] d')
  (NEG'' : PA_context ps ⊢ program_at (node1_program 7) [c''] d'')
  (IMP : PA_context ps ⊢ program_at (node2_program 8) [d'; d''] imp)
  (IMP' : PA_context ps ⊢ program_at (node2_program 8) [d; imp] imp')
  : PA_context ps ⊢ closed_proof_exists (ax_check PA_axiomatization) (ax_check_isPR PA_axiomatization) imp'.
Proof.
  assert (VALUE : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral 2 (fun xs : Vector.t nat 2 => xs !! FZ) (isPR_proj 2 FZ)))) [t; t'] u).
  { eapply PA_code_numeral_intro with (n := 2) (f := fun xs : Vector.t nat 2 => xs !! FZ) (PR := isPR_proj 2 FZ) (ins := [t; t']) (t := t); [reflexivity | | exact NUMERAL]. eapply PA_program_proj_value with (i := FZ). reflexivity. }
  assert (VALUE' : PA_context ps ⊢ program_at (fromPrimRec (isPR_program (isPR_code_numeral 2 (fun xs : Vector.t nat 2 => xs !! FS FZ) (isPR_proj 2 (FS FZ))))) [t; t'] u').
  { eapply PA_code_numeral_intro with (n := 2) (f := fun xs : Vector.t nat 2 => xs !! FS FZ) (PR := isPR_proj 2 (FS FZ)) (ins := [t; t']) (t := t'); [reflexivity | | exact NUMERAL']. eapply PA_program_proj_value with (i := FS FZ). reflexivity. }
  eapply PA_quoted_family_instance_exists with (n := 2) (ins := [t; t']) (k := 2) (ts := @Var_trm L_arith) (env := fun xs : Vector.t nat 2 => fun _ : ivar => numeral_env3 (xs !! FZ) (xs !! FS FZ) 0) (PR := fun _ : ivar => isPR_numeral_env3 2 (fun xs : Vector.t nat 2 => xs !! FZ) (fun xs : Vector.t nat 2 => xs !! FS FZ) (fun _ : Vector.t nat 2 => 0) (isPR_proj 2 FZ) (isPR_proj 2 (FS FZ)) (isPR_const 2 0)) (p := not_lt_step_template) (q := not_lt_step_open_code) (QFREE := eq_refl); [reflexivity | exact not_lt_step_open_code_correct | ].
  cbn [isPR_quantifier_free_subst not_lt_step_template lt_step_left Lt isPR_code_subst_trm isPR_code_subst_trms isPR_partial_subst partial_subst Nat.ltb Nat.leb isPR_numeral_env3].
  eapply PA_node_pair_factory_intro with (t := d) (t' := imp); [reflexivity | | | exact IMP'].
  - eapply PA_node_single_factory_intro with (t := c); [reflexivity | | exact NEG].
    eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [reflexivity | exact VALUE | exact VALUE' | exact LT].
  - eapply PA_node_pair_factory_intro with (t := d') (t' := d''); [reflexivity | | | exact IMP].
    + eapply PA_node_single_factory_intro with (t := c'); [reflexivity | | exact NEG'].
      eapply PA_node_pair_factory_intro with (t := u) (t' := u'); [reflexivity | exact VALUE | exact VALUE' | exact EQN].
    + eapply PA_node_single_factory_intro with (t := c''); [reflexivity | | exact NEG'']. eapply PA_node_pair_factory_intro with (t := u) (t' := v); [reflexivity | exact VALUE | | exact LT'].
      eapply PA_node_single_factory_intro with (t := u'); [reflexivity | exact VALUE' | exact SUCC].
Qed.

End ORDER_RULES.

Theorem PA_numeral_comparison_lt_succ (ps : list (frm L_arith)) (eq : bool) (t : trm L_arith) (t' : trm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_comparison (if eq then 6 else 5) false t t')
  : PA_context ps ⊢ numeral_comparison 5 false t (Succ t').
Proof.
  eapply PA_numeral_comparison_case with (WITNESS := WITNESS). intros u u' c d.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u']); [reflexivity | ]. intros v.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 5)) (ins := [u; v]); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [c; c']); [reflexivity | ]. intros imp.
  eapply PA_numeral_comparison_intro with (u := u) (u' := v) (c := c') (c' := c'); [ | | | eapply EquationI | ].
  - do 3 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
  - eapply PA_numeral_succ with (c := u').
    + do 3 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
    + do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_closed_proof_exists_MP with (c := c) (imp := imp); [ | | eapply proves_insert_hyp].
    + eapply PA_numeral_lt_succ_rule with (eq := eq) (t := t) (t' := t') (u := u) (u' := u') (v := v) (c := c) (c' := c'); [ | | | | | eapply proves_insert_hyp].
      * do 3 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
      * do 2 eapply proves_insert. eapply proves_insert_hyp.
      * do 3 eapply proves_insert. eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp.
      * eapply proves_insert. eapply proves_insert_hyp.
    + do 3 eapply proves_insert.
      eapply PA_closed_proof_exists_transport with (ps := numeral_comparison_matrix (if eq then 6 else 5) false t t' u u' c d :: ps) (c := d).
      * eapply proves_symmetry. eapply ConjunctionE1. do 3 eapply ConjunctionE2. eapply proves_insert_hyp.
      * do 4 eapply ConjunctionE2. eapply proves_insert_hyp.
Qed.

Theorem PA_numeral_comparison_not_lt_succ (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (WITNESS : PA_context ps ⊢ numeral_comparison 5 true t t')
  (NE : PA_context ps ⊢ Neg_frm (Eqn_frm t t'))
  : PA_context ps ⊢ numeral_comparison 5 true t (Succ t').
Proof.
  eapply PA_numeral_comparison_case with (WITNESS := WITNESS). intros u u' c d.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 2)) (ins := [u']); [reflexivity | ]. intros v.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 6)) (ins := [u; u']); [reflexivity | ]. intros e.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [e]); [reflexivity | ]. intros e'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 5)) (ins := [u; v]); [reflexivity | ]. intros c'.
  eapply PA_program_total_case with (p := isPR_program (isPR1_node1 7)) (ins := [c']); [reflexivity | ]. intros d'.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [e'; d']); [reflexivity | ]. intros imp.
  eapply PA_program_total_case with (p := isPR_program (isPR2_node2 8)) (ins := [d; imp]); [reflexivity | ]. intros imp'.
  eapply PA_numeral_comparison_intro with (u := u) (u' := v) (c := c') (c' := d').
  - do 7 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
  - eapply PA_numeral_succ with (c := u').
    + do 7 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
    + do 6 eapply proves_insert. eapply proves_insert_hyp.
  - do 3 eapply proves_insert. eapply proves_insert_hyp.
  - do 2 eapply proves_insert. eapply proves_insert_hyp.
  - eapply PA_closed_proof_exists_MP with (c := e') (imp := imp).
    + eapply PA_closed_proof_exists_MP with (c := d) (imp := imp'); [ | | eapply proves_insert_hyp].
      * eapply PA_numeral_not_lt_succ_rule with (t := t) (t' := t') (u := u) (u' := u') (v := v) (c := c) (c' := e) (c'' := c') (d := d) (d' := e') (d'' := d') (imp := imp); [ | | | | | | | | | | eapply proves_insert_hyp].
        { do 7 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp. }
        { do 7 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp. }
        { do 6 eapply proves_insert. eapply proves_insert_hyp. }
        { do 7 eapply proves_insert. eapply ConjunctionE1. do 2 eapply ConjunctionE2. eapply proves_insert_hyp. }
        { do 5 eapply proves_insert. eapply proves_insert_hyp. }
        { do 3 eapply proves_insert. eapply proves_insert_hyp. }
        { do 7 eapply proves_insert. eapply ConjunctionE1. do 3 eapply ConjunctionE2. eapply proves_insert_hyp. }
        { do 4 eapply proves_insert. eapply proves_insert_hyp. }
        { do 2 eapply proves_insert. eapply proves_insert_hyp. }
        { eapply proves_insert. eapply proves_insert_hyp. }
      * do 7 eapply proves_insert. do 4 eapply ConjunctionE2. eapply proves_insert_hyp.
    + eapply PA_numeral_not_eq_proof with (t := t) (t' := t') (u := u) (u' := u') (c := e).
      * do 8 eapply proves_insert. exact NE.
      * do 7 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
      * do 7 eapply proves_insert. eapply ConjunctionE1. eapply ConjunctionE2. eapply proves_insert_hyp.
      * do 5 eapply proves_insert. eapply proves_insert_hyp.
      * do 4 eapply proves_insert. eapply proves_insert_hyp.
    + eapply proves_insert. eapply proves_insert_hyp.
Qed.

Definition numeral_lt_property (t : trm L_arith) (t' : trm L_arith) : frm L_arith :=
  Con_frm (Imp_frm (Lt t t') (numeral_comparison 5 false t t')) (Imp_frm (Neg_frm (Lt t t')) (numeral_comparison 5 true t t')).

Corollary numeral_lt_property_subst (s : subst L_arith) (t : trm L_arith) (t' : trm L_arith)
  : subst_frm s (numeral_lt_property t t') = numeral_lt_property (subst_trm s t) (subst_trm s t').
Proof.
  unfold numeral_lt_property, Con_frm. repeat first [rewrite subst_frm_Neg | rewrite subst_frm_Imp].
  rewrite !subst_frm_Lt, !numeral_comparison_subst. reflexivity.
Qed.

Theorem PA_numeral_lt_property
  : FolTheory.ofTheory PA_rec ⊢ numeral_lt_property (Var_trm 0) (Var_trm 1).
Proof.
  eapply PA_induction_self with (x := 1).
  - rewrite numeral_lt_property_subst. change (PA_context [] ⊢ numeral_lt_property (Var_trm 0) Zero).
    unfold numeral_lt_property. eapply ConjunctionI; eapply ImplicationI.
    + eapply ContradictionE. eapply ContradictionI with (A := Lt (Var_trm 0) Zero).
      * eapply proves_insert_hyp.
      * eapply proves_insert. eapply PA_from_Q. eapply Q7_inst.
    + eapply proves_insert. eapply PA_numeral_comparison_not_lt_zero.
  - rewrite numeral_lt_property_subst. change (PA_context [numeral_lt_property (Var_trm 0) (Var_trm 1)] ⊢ numeral_lt_property (Var_trm 0) (Succ (Var_trm 1))).
    unfold numeral_lt_property at 2. eapply ConjunctionI; eapply ImplicationI.
    + eapply DisjunctionE with (A := Lt (Var_trm 0) (Var_trm 1)) (B := Eqn_frm (Var_trm 0) (Var_trm 1)).
      * eapply BiconditionalE1; [ | eapply proves_insert_hyp]. do 2 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
      * eapply PA_numeral_comparison_lt_succ with (ps := [Lt (Var_trm 0) (Var_trm 1); Lt (Var_trm 0) (Succ (Var_trm 1)); numeral_lt_property (Var_trm 0) (Var_trm 1)]) (eq := false).
        eapply ImplicationE with (A := Lt (Var_trm 0) (Var_trm 1)); [ | eapply proves_insert_hyp].
        do 2 eapply proves_insert. eapply ConjunctionE1. eapply proves_insert_hyp.
      * eapply PA_numeral_comparison_lt_succ with (ps := [Eqn_frm (Var_trm 0) (Var_trm 1); Lt (Var_trm 0) (Succ (Var_trm 1)); numeral_lt_property (Var_trm 0) (Var_trm 1)]) (eq := true).
        eapply PA_numeral_eq. eapply proves_insert_hyp.
    + change (PA_context [Neg_frm (Lt (Var_trm 0) (Succ (Var_trm 1))); numeral_lt_property (Var_trm 0) (Var_trm 1)] ⊢ numeral_comparison 5 true (Var_trm 0) (Succ (Var_trm 1))).
      eapply PA_numeral_comparison_not_lt_succ.
      * eapply ImplicationE with (A := Neg_frm (Lt (Var_trm 0) (Var_trm 1))).
        { eapply proves_insert. eapply ConjunctionE2. eapply proves_insert_hyp. }
        { eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply for_CP1. eapply ImplicationI.
          eapply BiconditionalE2 with (B := Dis_frm (Lt (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) (Var_trm 1))).
          - do 3 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst.
          - eapply DisjunctionI1. eapply proves_insert_hyp.
        }
      * eapply ImplicationE; [ | eapply proves_insert_hyp]. eapply for_CP1. eapply ImplicationI.
        eapply BiconditionalE2 with (B := Dis_frm (Lt (Var_trm 0) (Var_trm 1)) (Eqn_frm (Var_trm 0) (Var_trm 1))).
        { do 3 eapply proves_insert. eapply PA_from_Q. eapply Q8_inst. }
        { eapply DisjunctionI2. eapply proves_insert_hyp. }
Qed.

Lemma PA_numeral_lt_property_at (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  : PA_context ps ⊢ numeral_lt_property t t'.
Proof.
  assert (PROVE : FolTheory.ofTheory PA_rec ⊢ subst_frm (list_subst [t; t']) (numeral_lt_property (Var_trm 0) (Var_trm 1))).
  { eapply PA_substitutivity. exact PA_numeral_lt_property. }
  rewrite numeral_lt_property_subst in PROVE. eapply extend_proves; [eapply PA_context_extends | exact PROVE].
Qed.

Corollary PA_numeral_lt (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (LT : PA_context ps ⊢ Lt t t')
  : PA_context ps ⊢ numeral_comparison 5 false t t'.
Proof.
  eapply ImplicationE; [ | exact LT]. eapply ConjunctionE1. eapply PA_numeral_lt_property_at.
Qed.

Corollary PA_numeral_not_lt (ps : list (frm L_arith)) (t : trm L_arith) (t' : trm L_arith)
  (NLT : PA_context ps ⊢ Neg_frm (Lt t t'))
  : PA_context ps ⊢ numeral_comparison 5 true t t'.
Proof.
  eapply ImplicationE; [ | exact NLT]. eapply ConjunctionE2. eapply PA_numeral_lt_property_at.
Qed.
