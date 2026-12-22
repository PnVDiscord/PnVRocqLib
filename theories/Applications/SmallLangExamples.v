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
Require Import PnV.System.SmallLangTotal.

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

Module SmallLangTotalExamples.

Import SmallLang.
Import SmallLangEncoding.
Import SmallLangCompleteness.
Import SmallLangTotal.
Import SmallLangTotalEncoding.
Import SmallLangTotalCompleteness.

#[local] Infix "\in" := E.In.

Example skip_is_total (Q : assertion)
  : total_valid Q CSkip Q.
Proof.
  apply total_hoare_sound. apply THSkip.
Qed.

Definition countdown (x : ivar) : cmd :=
  CWhile (BGt (AVar x) (ALit 0)) (CAssign x (ASub (AVar x) (ALit 1))).

Definition countdown_pre : ivar -> frm L_Z :=
  nonnegative.

Definition countdown_post (x : ivar) : frm L_Z :=
  Eqn_frm (Var_trm x) (ZLit 0).

Theorem countdown_total (x : ivar)
  : total_valid (fun rho => (0 <= rho x)%Z) (countdown x) (fun rho => rho x = 0%Z).
Proof.
  assert (LOOP : total_valid (fun rho => (0 <= rho x)%Z) (countdown x) (fun rho => (0 <= rho x)%Z /\ ~ (0 < rho x)%Z)).
  { unfold countdown. apply integer_variant_sound with (v := AVar x).
    - intros rho INV GUARD. exact INV.
    - intros z rho (INV & GUARD & RANK). exists (update x (rho x - 1)%Z rho); [econs | ].
      change (0 < rho x)%Z in GUARD. simpl aeval in RANK. unfold E.In. simpl aeval. rewrite update_same. lia.
  }
  intros rho PRE. obtain [sigma RUN (INV & EXIT)] with PRE by LOOP.
  exists sigma; [exact RUN | ]. change (sigma x = 0%Z). lia.
Qed.

Corollary countdown_formula_total (x : ivar)
  : Total (countdown_pre x) (countdown x) (countdown_post x).
Proof.
  exact (countdown_total x).
Qed.

Example countdown_formula_derivable (x : ivar)
  : fhoare (countdown_pre x) (countdown x) (countdown_post x).
Proof.
  apply fhoare_total_complete, countdown_formula_total.
Qed.

Example countdown_formula_certified (x : ivar)
  : certified_hoare (countdown_pre x) (countdown x) (countdown_post x).
Proof.
  rewrite certified_hoare_iff_total. apply countdown_formula_total.
Qed.

Example countdown_canonical (x : ivar)
  : FolTheory.ofTheory T_Z ⊢ total_vcgen (countdown_pre x) (total_annotate (countdown x) (countdown_post x)) (countdown_post x).
Proof.
  rewrite total_annotate_spec. apply fhoare_nn_sound, countdown_formula_derivable.
Qed.

Definition manual_countdown (z : ivar) : tacmd :=
  TAWhile (BGt (AVar 0) (ALit 0)) (Eqn_frm (Var_trm 0) (Var_trm z)) z (TAAssign 0 (ASub (AVar 0) (ALit 1))).

Example countdown_stale_ghost
  : ~ total_vc_ok (countdown_pre 0) (manual_countdown 0) (countdown_post 0).
Proof.
  unfold manual_countdown. rewrite total_vc_while_iff. intros (FRESH & _).
  apply FRESH. unfold observed. rewrite List.nodup_In. rewrite List.in_app_iff. left. simpl. rewrite List.in_app_iff. right. now left.
Qed.

Example countdown_manual_vc
  : total_vc_ok (countdown_pre 0) (manual_countdown 1) (countdown_post 0).
Proof.
  unfold manual_countdown. rewrite total_vc_while_iff. splits.
  - unfold observed. rewrite List.nodup_In. vm_compute. intuition discriminate.
  - rewrite T_Z_proves_iff. intros rho PRE. unfold rank_entry. rewrite holds_exs.
    intros NO. apply NO. exists (rho 0). rewrite holds_con, holds_nonnegative, update_same.
    split; [exact PRE | reflexivity].
  - rewrite T_Z_proves_iff. intros rho PRE. rewrite holds_neg, holds_tr_bexp.
    change (rho 0 = 0%Z) in PRE. change (~ (0 < rho 0%nat)%Z). lia.
  - rewrite T_Z_proves_iff. intros rho PRE. unfold rank_exit_pre in PRE.
    rewrite !holds_con, holds_nonnegative, holds_neg, holds_tr_bexp in PRE.
    change ((0 <= rho 1%nat)%Z /\ rho 0 = rho 1 /\ ~ (0 < rho 0%nat)%Z) in PRE.
    change (rho 0 = 0%Z). lia.
  - econs; [ | econs]. rewrite T_Z_proves_iff. intros rho PRE. unfold rank_step_pre, rank_next in PRE.
    rewrite !holds_con, holds_assign_subst in PRE. destruct PRE as (_ & HR & _).
    change (rho 0 = (rho 1%nat + 1)%Z) in HR. rewrite holds_assign_subst.
    change ((rho 0%nat - 1)%Z = rho 1). lia.
Qed.

(** If counter 1 is zero, decrease counter 0 and reset counter 1 to two.
    Both branches must establish strict descent of the same pair. *)
Definition reset_inv : frm L_Z :=
  Con_frm (nonnegative 0) (nonnegative 1).

Definition reset_guard : bexp :=
  BGt (AAdd (AVar 0) (AVar 1)) (ALit 0).

Definition reset_terms : list (trm L_Z) :=
  [Var_trm 0; Var_trm 1].

Definition reset_loop : tacmd :=
  let mid := assign_subst 1 (ALit 2) (phase_post reset_inv [2; 3] reset_terms) in
  let reset := TASeq (TAAssign 0 (ASub (AVar 0) (ALit 1))) mid (TAAssign 1 (ALit 2)) in
  TAPhase reset_guard reset_inv reset_terms (TAIf (BGt (AVar 1) (ALit 0)) (TAAssign 1 (ASub (AVar 1) (ALit 1))) reset).

Lemma reset_pre (rho : state)
  (PRE : holds rho (phase_pre reset_guard reset_inv [2; 3] reset_terms))
  : (0 <= rho 0%nat /\ 0 <= rho 1%nat /\ 0 < rho 0%nat + rho 1%nat /\ rho 2%nat = rho 0%nat /\ rho 3%nat = rho 1%nat)%Z.
Proof.
  unfold phase_pre, reset_inv in PRE. rewrite !holds_con, equations_spec in PRE by reflexivity.
  destruct PRE as ((X & Y) & GUARD & EQ). injection EQ as LEFT RIGHT. now splits.
Qed.

Lemma reset_post (rho : state)
  (INV : (0 <= rho 0%nat /\ 0 <= rho 1%nat)%Z)
  (DROP : (rho 0%nat < rho 2%nat \/ (rho 0%nat = rho 2%nat /\ rho 1%nat < rho 3%nat))%Z)
  : holds rho (phase_post reset_inv [2; 3] reset_terms).
Proof.
  unfold phase_post, reset_inv, reset_terms. rewrite !holds_con. split; [exact INV | ].
  simpl phase_decrease. rewrite holds_imp, holds_neg, !holds_con, holds_imp, holds_neg, !holds_con.
  change (~ ((0 <= rho 2%nat /\ rho 0%nat < rho 2%nat)%Z) -> rho 0 = rho 2 /\ (~ ((0 <= rho 3%nat /\ rho 1%nat < rho 3%nat)%Z) -> rho 1 = rho 3 /\ holds rho Bot_frm)).
  lia.
Qed.

Example reset_manual_vc
  : total_vc_ok reset_inv reset_loop (Con_frm (countdown_post 0) (countdown_post 1)).
Proof.
  unfold reset_loop. rewrite total_vc_phase_iff. splits.
  - rewrite T_Z_proves_iff. intros rho PRE. exact PRE.
  - rewrite T_Z_proves_iff. intros rho PRE. unfold reset_inv in PRE. rewrite !holds_con, holds_neg in PRE.
    change (((0 <= rho 0%nat /\ 0 <= rho 1%nat) /\ ~ (0 < rho 0%nat + rho 1%nat))%Z) in PRE.
    rewrite holds_con. change (rho 0 = 0%Z /\ rho 1 = 0%Z). lia.
  - unfold total_vc_ok. simpl total_vc. econs.
    + rewrite T_Z_proves_iff. intros rho PRE. rewrite holds_con in PRE. destruct PRE as (START & GUARD).
      change (holds rho (phase_pre reset_guard reset_inv [2; 3] reset_terms)) in START.
      obtain INV with START by reset_pre. change (0 < rho 1%nat)%Z in GUARD. rewrite holds_assign_subst.
      apply reset_post; simpl aeval; rewrite ?update_same, ?update_other by discriminate; lia.
    + econs.
      * rewrite T_Z_proves_iff. intros rho PRE. rewrite holds_con, holds_neg in PRE. destruct PRE as (START & GUARD).
        change (holds rho (phase_pre reset_guard reset_inv [2; 3] reset_terms)) in START.
        obtain INV with START by reset_pre. change (~ (0 < rho 1%nat)%Z) in GUARD. rewrite !holds_assign_subst.
        apply reset_post; simpl aeval; repeat first [rewrite update_same | rewrite update_other by discriminate]; lia.
      * econs; [ | econs]. rewrite T_Z_proves_iff. intros rho PRE. exact PRE.
Qed.

Corollary initial_nonnegative (n : nat)
  : holds (fun _ => Z.of_nat n) (countdown_pre 0).
Proof.
  exact (Nat2Z.is_nonneg n).
Qed.

Definition countdown_result (n : nat) : Z :=
  proj1_sig (certified_execution_witness _ _ _ _ (countdown_formula_certified 0) (initial_nonnegative n)) 0.

Example countdown_result_three
  : countdown_result 3 = 0%Z.
Proof.
  timeout 5 vm_compute. reflexivity.
Qed.

Definition always : bexp :=
  BEq (ALit 0) (ALit 0).

Definition forever : cmd :=
  CWhile always CSkip.

Lemma forever_no_exec (rho : state) (sigma : state)
  : ~ exec forever rho sigma.
Proof.
  intros RUN. unfold forever in RUN. remember (CWhile always CSkip) as C eqn: EQ.
  induction RUN; inv EQ; [now apply IHRUN2 | now apply GUARD].
Qed.

Example forever_has_every_partial_post (rho : state) (Q : frm L_Z)
  : rho \in Wp forever (denote Q).
Proof.
  intros sigma RUN. exfalso. exact (forever_no_exec rho sigma RUN).
Qed.

Example forever_term_formula_false (rho : state)
  : ~ holds rho (term_nn_frm forever).
Proof.
  rewrite term_nn_frm_spec. intros NN. apply NN. intros [sigma RUN]. exact (forever_no_exec rho sigma RUN).
Qed.

Example infinite_loop_has_partial_bot
  : hoare (Neg_frm Bot_frm) forever Bot_frm.
Proof.
  apply cook_relative_completeness. intros rho PRE. apply forever_has_every_partial_post.
Qed.

Example infinite_loop_not_arithmetic_derivable (Q : frm L_Z)
  : ~ fhoare (Neg_frm Bot_frm) forever Q.
Proof.
  intros DER. set (rho := fun _ : ivar => 0%Z).
  assert (PRE : holds rho (Neg_frm Bot_frm)) by now rewrite holds_neg, holds_bot_false; tauto.
  obtain NN with DER PRE by fhoare_nn_sound. apply NN.
  intros [sigma RUN POST]. exact (forever_no_exec rho sigma RUN).
Qed.

Example nested_divergence (rho : state)
  : ~ Terminates (CWhile always forever) rho.
Proof.
  intros [sigma RUN]. inv RUN; [exact (forever_no_exec _ _ BODY) | now apply GUARD].
Qed.

End SmallLangTotalExamples.
