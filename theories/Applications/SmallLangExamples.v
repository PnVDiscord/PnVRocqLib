Require Import Stdlib.Strings.String.
Require Import Stdlib.ZArith.ZArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.Math.OrderTheory.
Require Import PnV.Math.DomainTheory.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.IntegerFol.
Require Import PnV.System.FolProofMode.
Require Import PnV.System.FolLiaProofMode.
Require Import PnV.System.SmallLang.

Import IntegerFol.
Import ZSolver.
Import FolHilbert.
Import ListNotations.

Module SmallLangExamples.

Import SmallLang.
Import SmallLangEncoding.
Import SmallLangCompleteness.

#[local] Infix "\in" := E.In.

Definition guard : bexp :=
  BLt (AVar 0) (ALit 0%Z).

Definition inc : aexp :=
  AAdd (AVar 0) (ALit 1%Z).

Definition loop : cmd :=
  CWhile guard (CAssign 0 inc).

Definition bounded : frm L_Z :=
  Con_frm (ZLe (ZLit (-2)%Z) (Var_trm 0)) (ZLe (Var_trm 0) (ZLit 0%Z)).

Definition nonpositive : frm L_Z :=
  ZLe (Var_trm 0) (ZLit 0%Z).

Definition at_zero : frm L_Z :=
  Eqn_frm (Var_trm 0) (ZLit 0%Z).

Definition annotated (inv_ : frm L_Z) : acmd :=
  AWhile guard inv_ (AAssign 0 inc).

Definition initial : state :=
  fun _ => (-3)%Z.

Corollary bounded_spec (rho : state)
  : holds rho bounded <-> (-2 <= rho 0%nat <= 0)%Z.
Proof.
  unfold bounded. rewrite holds_con. reflexivity.
Qed.

Example bounded_vc
  : vc_ok (annotated bounded) at_zero.
Proof.
  econs; [z_lia | ].
  econs; [z_lia | econs].
Qed.

Example bounded_entry
  : hoare (Eqn_frm (Var_trm 0) (ZLit (-2)%Z)) loop at_zero.
Proof.
  apply vcgen_sound with (A := annotated bounded).
  rewrite vcgen_iff. split; [exact bounded_vc | ].
  z_lia.
Qed.

Example bounded_rejects_entry
  : ~ FolTheory.ofTheory T_Z ⊢ Imp_frm (Eqn_frm (Var_trm 0) (ZLit (-3)%Z)) (awp (annotated bounded) at_zero).
Proof.
  rewrite T_Z_proves_iff. intros ALL. pose proof (ALL initial) as STEP.
  rewrite holds_imp in STEP. simpl awp in STEP. rewrite bounded_spec in STEP.
  change ((-3)%Z = (-3)%Z -> (-2 <= -3 <= 0)%Z) in STEP. lia.
Qed.

Example three_steps
  : exec loop initial (update 0 0%Z (update 0 (-1)%Z (update 0 (-2)%Z initial))).
Proof.
  eapply exec_while_true; [reflexivity | econs | ].
  eapply exec_while_true; [reflexivity | econs | ].
  eapply exec_while_true; [reflexivity | econs | ].
  apply exec_while_false. discriminate.
Qed.

Example awp_incomplete
  : exists A : acmd, exists Q : frm L_Z, exists rho : state, vc_ok A Q /\ rho \in Wp (erase A) (denote Q) /\ ~ holds rho (awp A Q).
Proof.
  exists (annotated bounded), at_zero, initial. splits; [exact bounded_vc | | ].
  - intros rho RUN. pose proof three_steps as TRACE.
    change (exec loop initial rho) in RUN. obtain EQ with RUN TRACE by exec_deterministic.
    rewrite EQ. reflexivity.
  - simpl awp. rewrite bounded_spec. unfold initial. lia.
Qed.

Example nonpositive_vc
  : vc_ok (annotated nonpositive) at_zero.
Proof.
  econs; [z_lia | ].
  econs; [z_lia | econs].
Qed.

Example nonpositive_accepts_entry
  : hoare (Eqn_frm (Var_trm 0) (ZLit (-3)%Z)) loop at_zero.
Proof.
  apply vc_hoare with (A := annotated nonpositive); [exact nonpositive_vc | ].
  z_lia.
Qed.

Example exact_loop
  : Wp loop (denote at_zero) == denote nonpositive.
Proof.
  intros rho. split.
  - intros PRE. change (rho 0%nat <= 0)%Z. destruct (Z_le_dec (rho 0%nat) 0) as [LE | GT]; [exact LE | ].
    assert (EXIT : exec loop rho rho).
    { apply exec_while_false. change (~ (rho 0%nat < 0)%Z). lia. }
    obtain ZERO with EXIT by PRE. change (rho 0%nat = 0%Z) in ZERO. lia.
  - exact (vc_sound _ _ nonpositive_vc rho).
Qed.

Example diverging (rho : state)
  : rho \in Wp (CWhile (BEq (ALit 0%Z) (ALit 0%Z)) CSkip) E.empty.
Proof.
  apply Wp_while_postfixed with (Y := E.full).
  - intros sigma _. split.
    + intros NEG. exfalso. now apply NEG.
    + intros _ tau _. econs.
  - econs.
Qed.

Example no_capture (rho : state)
  : ~ holds rho (assign_subst 0 (AVar 1) (All_frm 1 (Eqn_frm (Var_trm 0) (Var_trm 1)))).
Proof.
  rewrite holds_assign_subst. intros ALL. pose proof (ALL (rho 1%nat + 1)%Z) as EQ.
  change (rho 1%nat = (rho 1%nat + 1)%Z) in EQ. lia.
Qed.

Example sequence
  : hoare (Neg_frm Bot_frm) (CSeq (CAssign 0 (ALit 1%Z)) (CAssign 1 inc)) (Eqn_frm (Var_trm 1) (ZLit 2%Z)).
Proof.
  apply vc_hoare with (A := ASeq (AAssign 0 (ALit 1%Z)) (AAssign 1 inc)); [econs | ].
  rewrite T_Z_proves_iff. intros rho. rewrite holds_imp. simpl awp.
  rewrite !holds_assign_subst. intros _. reflexivity.
Qed.

Example symbolic_literal (rho : state) (n : Z)
  : interpret_trm Z_structure rho (tr_aexp (ALit n)) = n.
Proof.
  reflexivity.
Qed.

Definition increments : list (Z * Z) :=
  [((-1)%Z, 0%Z); ((-2)%Z, (-1)%Z); ((-9000000001)%Z, (-9000000000)%Z)].

Example literal_values (rho : state)
  : List.map (fun p => interpret_trm Z_structure rho (tr_aexp (ALit (snd p)))) increments = [0%Z; (-1)%Z; (-9000000000)%Z].
Proof.
  reflexivity.
Qed.

Example ground_increments (rho : state)
  : List.Forall (fun '(n, n') => FolTheory.ofTheory T_Z ⊢ Eqn_frm (subst_trm (ZLit_subst (update 0 n rho)) (tr_aexp inc)) (ZLit n')) increments.
Proof.
  repeat apply List.Forall_cons; first [apply ground_eval | apply List.Forall_nil].
Qed.

Example ground_updates (rho : state) (phi : frm L_Z)
  : List.Forall (fun '(n, n') => let eta := update 0 n rho in FolTheory.ofTheory T_Z ⊢ Iff_frm (proj1_sig (Z_sentence_at eta (assign_subst 1 inc phi))) (proj1_sig (Z_sentence_at (update 1 n' eta) phi))) increments.
Proof.
  repeat apply List.Forall_cons; first [apply ground_assign_iff | apply List.Forall_nil].
Qed.

Example large_negative (rho : state) (phi : frm L_Z)
  : FolTheory.ofTheory T_Z ⊢ Iff_frm (proj1_sig (Z_sentence_at rho (assign_subst 0 (ALit (-9000000000)%Z) phi))) (proj1_sig (Z_sentence_at (update 0 (-9000000000)%Z rho) phi)).
Proof.
  apply ground_assign_iff.
Qed.

Example subtraction (rho : state)
  : ZLit (-3)%Z ≠ ZSub (ZLit 0%Z) (ZLit 3%Z) /\ holds rho (Eqn_frm (ZLit (-3)%Z) (ZSub (ZLit 0%Z) (ZLit 3%Z))).
Proof.
  split; [discriminate | reflexivity].
Qed.

Example comparisons (rho : state) (x : aexp) (x' : aexp)
  : (holds rho (tr_bexp (BLt x x')) <-> (aeval rho x < aeval rho x')%Z) /\ (holds rho (tr_bexp (BLe x x')) <-> (aeval rho x <= aeval rho x')%Z) /\ (holds rho (tr_bexp (BEq x x')) <-> aeval rho x = aeval rho x') /\ (holds rho (tr_bexp (BGe x x')) <-> (aeval rho x' <= aeval rho x)%Z) /\ (holds rho (tr_bexp (BGt x x')) <-> (aeval rho x' < aeval rho x)%Z).
Proof.
  splits; apply holds_tr_bexp.
Qed.

Example skip_entry (P : frm L_Z) (Q : frm L_Z)
  : vc ASkip Q = [] /\ (Unsat (Neg_frm (vcgen P ASkip Q)) <-> FolTheory.ofTheory T_Z ⊢ Imp_frm P Q).
Proof.
  split; [reflexivity | ]. rewrite vcgen_iff. split.
  - intros (_ & ENTRY). exact ENTRY.
  - intros ENTRY. split; [econs | exact ENTRY].
Qed.

Example duplicated_loops (b : bexp) (I : frm L_Z) (Q : frm L_Z)
  : vc_ok (AIf b (annotated I) (annotated I)) Q <-> vc_ok (annotated I) Q.
Proof.
  apply vc_ok_ext. intros phi. rewrite vc_in_if. tauto.
Qed.

Example loop_continuation (I : frm L_Z) (J : frm L_Z) (Q : frm L_Z)
  : vc (ASeq (annotated I) (annotated J)) Q = vc (annotated I) J ++ vc (annotated J) Q.
Proof.
  reflexivity.
Qed.

Definition empty_loop : cmd :=
  CWhile (BLt (ALit 0%Z) (ALit 0%Z)) CSkip.

Example empty_tuple (rho : state)
  : observed empty_loop (Neg_frm Bot_frm) = [] /\ holds rho (run_frm [] empty_loop [] []).
Proof.
  split; [reflexivity | ].
  rewrite run_frm_spec with (s := rho).
  - intros NO. apply NO. exists rho; [ | reflexivity]. apply exec_while_false. discriminate.
  - econs.
  - intros x IN. contradiction.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Example post_only (rho : state)
  : holds rho (wp_frm (CAssign 0 (ALit 0%Z)) (Eqn_frm (Var_trm 0) (Var_trm 1))) <-> rho 1 = 0%Z.
Proof.
  rewrite wp_frm_spec, Wp_assign. change (0%Z = rho 1 <-> rho 1 = 0%Z). intuition congruence.
Qed.

Corollary digit_mod (m : Z) (n : Z) (j : nat)
  (M : (0 <= m)%Z)
  (N : (0 <= n)%Z)
  : digit m n j = (m mod (1 + (Z.of_nat j + 1) * n))%Z.
Proof.
  unfold digit. rewrite remainder_beta, Nat2Z.id by lia. reflexivity.
Qed.

Example negative_trace
  : List.map (fun i => decode 6217200%Z 3%Z i 1) [0; 1; 2; 3] = [[(-3)%Z]; [(-2)%Z]; [(-1)%Z]; [0%Z]].
Proof.
  cbn [List.map decode decode_cells]. rewrite !digit_mod by lia. reflexivity.
Qed.

Example mixed_trace
  : List.map (fun i => decode 53620700%Z 6%Z i 2) [0; 1] = [[(-3)%Z; 2%Z]; [(-4)%Z; 1%Z]].
Proof.
  cbn [List.map decode decode_cells]. rewrite !digit_mod by lia. reflexivity.
Qed.

Example zero_rows (i : nat) (l : nat)
  : decode 0%Z 0%Z i l = List.repeat 0%Z l.
Proof.
  unfold decode. generalize (2 * (i * l)). induction l as [ | l IH]; intros j; [reflexivity | ].
  cbn [decode_cells List.repeat]. rewrite IH, !digit_mod by lia. now rewrite !Z.mul_0_r.
Qed.

Definition inner : cmd :=
  CWhile (BLt (AVar 1) (ALit 0%Z)) (CAssign 1 (AAdd (AVar 1) (ALit 1%Z))).

Definition nested : cmd :=
  CWhile guard (CSeq inner (CAssign 0 inc)).

Example inner_frame (s : state) (t : state)
  (RUN : exec inner s t)
  : s 0 = t 0 /\ s 2 = t 2.
Proof.
  split; apply exec_frame with (C := inner); try exact RUN; simpl; intuition discriminate.
Qed.

Example nested_fv
  : List.incl (fvs_frm (wp_frm nested (Eqn_frm (Var_trm 2) (ZLit 5%Z)))) [1; 0; 2].
Proof.
  apply wp_frm_fv.
Qed.

Example nested_post (rho : state)
  (INIT : rho 2 = 5%Z)
  : holds rho (wp_frm nested (Eqn_frm (Var_trm 2) (ZLit 5%Z))).
Proof.
  rewrite wp_frm_spec. intros t RUN. change (t 2 = 5%Z).
  rewrite <- exec_frame with (RUN := RUN); [exact INIT | ]. simpl. intuition discriminate.
Qed.

Example exact_annotation
  : vc_ok (annotate loop at_zero) at_zero /\ FolTheory.ofTheory T_Z ⊢ Imp_frm (Eqn_frm (Var_trm 0) (ZLit (-3)%Z)) (awp (annotate loop at_zero) at_zero).
Proof.
  pose proof (annotate_spec loop at_zero) as (_ & OK & _). split; [exact OK | ].
  apply annotate_entry, hoare_Wp. exact nonpositive_accepts_entry.
Qed.

Example initial_sentence
  : Z_sentence_at initial (wp_frm loop at_zero) \in T_Z.
Proof.
  rewrite Z_sentence_at_in_Th_iff, wp_frm_spec, exact_loop. change (-3 <= 0)%Z. lia.
Qed.

Import FolProofMode.
Import FolLiaProofMode.

#[local] Open Scope string_scope.

Example bounded_preservation
  : FolTheory.ofTheory T_Z ⊢ Imp_frm (Con_frm bounded (tr_bexp guard)) (awp (AAssign 0 inc) bounded).
Proof.
  change (FolTheory.ofTheory T_Z ⊢ Imp_frm (Con_frm bounded (ZLt (Var_trm 0) (ZLit 0%Z))) (Con_frm (ZLe (ZLit (-2)%Z) (tr_aexp inc)) (ZLe (tr_aexp inc) (ZLit 0%Z)))).
  unfold bounded. iIntros "[[hlo hhi] hneg]". iSplit.
  - iLia using "hlo".
  - iLia using "hneg".
Qed.

End SmallLangExamples.
