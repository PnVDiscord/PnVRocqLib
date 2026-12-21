(** SmallLang total-correctness extension.
    Adapted from ce88fafc6988d6b5c1599c10af7068aef8131de0.
    Portions of the counted encoding adapt PnVRocqLib SmallLang.v. *)

Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.ConstructiveEpsilon.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Math.ThN.
Require Import PnV.Math.OrderTheory.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.IntegerFol.
Require Import PnV.System.SmallLang.

Import IntegerFol.
Import FolHilbert.
Import ListNotations.
Import SmallLang.
Import SmallLangEncoding.
Import SmallLangCompleteness.

Module SmallLangTotalBridge.

Import DoNotations.
#[local] Open Scope monad_scope.
#[local] Infix "\in" := E.In.

Variant Terminates (C : cmd) (rho : state) : Prop :=
  | Terminates_intro (sigma : state)
    (RUN : exec C rho sigma)
    : Terminates C rho.

Variant TWp (C : cmd) (X : ensemble state) (rho : state) : Prop :=
  | TWp_intro (sigma : state)
    (RUN : exec C rho sigma)
    (POST : sigma \in X)
    : TWp C X rho.

Definition Total (P : frm L_Z) (C : cmd) (Q : frm L_Z) : Prop :=
  forall rho, holds rho P -> TWp C (denote Q) rho.

Lemma TWp_iff_termination_Wp (C : cmd) (X : ensemble state) (rho : state)
  : TWp C X rho <-> Terminates C rho /\ rho \in Wp C X.
Proof.
  split.
  - intros [sigma RUN POST]. split; [now exists sigma | ].
    intros tau RUN'. obtain EQ with RUN RUN' by exec_deterministic. now subst tau.
  - intros ([sigma RUN] & WP). exists sigma; [exact RUN | now apply WP].
Qed.

Corollary holds_bot_false (rho : state)
  : holds rho (@Bot_frm L_Z) <-> False.
Proof.
  split; [ | contradiction]. intros H. apply H. intros d. reflexivity.
Qed.

Lemma Wp_bot_iff_nontermination (C : cmd) (rho : state)
  : rho \in Wp C (denote Bot_frm) <-> ~ Terminates C rho.
Proof.
  split.
  - intros WP [sigma RUN]. rewrite <- holds_bot_false with (rho := sigma). exact (WP sigma RUN).
  - intros NO sigma RUN. exfalso. apply NO. now exists sigma.
Qed.

Definition term_nn_frm (C : cmd) : frm L_Z :=
  Neg_frm (wp_frm C Bot_frm).

Corollary term_nn_frm_spec (C : cmd) (rho : state)
  : holds rho (term_nn_frm C) <-> ~ ~ Terminates C rho.
Proof.
  unfold term_nn_frm. now rewrite holds_neg, wp_frm_spec, Wp_bot_iff_nontermination.
Qed.

Definition twp_nn_frm (C : cmd) (Q : frm L_Z) : frm L_Z :=
  Con_frm (term_nn_frm C) (wp_frm C Q).

Corollary twp_nn_frm_spec (C : cmd) (Q : frm L_Z) (rho : state)
  : holds rho (twp_nn_frm C Q) <-> (~ ~ Terminates C rho) /\ rho \in Wp C (denote Q).
Proof.
  unfold twp_nn_frm. now rewrite holds_con, term_nn_frm_spec, wp_frm_spec.
Qed.

Theorem twp_nn_frm_double_negated_total (C : cmd) (Q : frm L_Z) (rho : state)
  : holds rho (twp_nn_frm C Q) <-> ~ ~ TWp C (denote Q) rho.
Proof.
  rewrite twp_nn_frm_spec, TWp_iff_termination_Wp. split.
  - intros (NN & WP) NO. apply NN. intros TERM. apply NO. now split.
  - intros NN. split.
    + intros NO. apply NN. intros (TERM & _). contradiction.
    + intros sigma RUN. apply holds_stable. intros NO. apply NN. intros (_ & WP). apply NO. now apply WP.
Qed.

Definition TerminationStable : Prop :=
  forall C, forall rho, ~ ~ Terminates C rho -> Terminates C rho.

Corollary exact_formula_for_termination_implies_stability (C : cmd) (rho : state) (W : frm L_Z)
  (SPEC : holds rho W <-> Terminates C rho)
  : ~ ~ Terminates C rho -> Terminates C rho.
Proof.
  rewrite <- SPEC. apply holds_stable.
Qed.

Theorem twp_frm_exact_under_stability (C : cmd) (Q : frm L_Z) (rho : state)
  (TS : TerminationStable)
  : holds rho (twp_nn_frm C Q) <-> TWp C (denote Q) rho.
Proof.
  rewrite twp_nn_frm_spec, TWp_iff_termination_Wp. split.
  - intros (NN & WP). split; [now apply TS | exact WP].
  - tauto.
Qed.

Theorem total_iff_arithmetic_under_stability (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (TS : TerminationStable)
  : Total P C Q <-> FolTheory.ofTheory T_Z ⊢ Imp_frm P (twp_nn_frm C Q).
Proof.
  rewrite T_Z_proves_iff. split; intros H rho.
  - rewrite holds_imp, twp_frm_exact_under_stability by exact TS. apply H.
  - rewrite <- twp_frm_exact_under_stability by exact TS. apply H.
Qed.

Theorem total_implies_arithmetic (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (TOTAL : Total P C Q)
  : FolTheory.ofTheory T_Z ⊢ Imp_frm P (twp_nn_frm C Q).
Proof.
  rewrite T_Z_proves_iff. intros rho. rewrite holds_imp, twp_nn_frm_double_negated_total.
  intros PRE NO. apply NO. now apply TOTAL.
Qed.

Theorem total_implies_partial_hoare (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (TOTAL : Total P C Q)
  : hoare P C Q.
Proof.
  apply cook_relative_completeness. intros rho PRE. obtain POST with PRE by TOTAL.
  rewrite TWp_iff_termination_Wp in POST. exact (proj2 POST).
Qed.

Theorem total_iff_partial_and_termination (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : Total P C Q <-> hoare P C Q /\ (forall rho, holds rho P -> Terminates C rho).
Proof.
  split.
  - intros TOTAL. split; [now apply total_implies_partial_hoare | ].
    intros rho PRE. obtain [sigma RUN _] with PRE by TOTAL. now exists sigma.
  - intros (PART & TERM) rho PRE. rewrite TWp_iff_termination_Wp.
    split; [now apply TERM | exact (hoare_Wp P C Q PART rho PRE)].
Qed.

(** Fuel bounds the height of a big-step derivation. Siblings share
    the same bound, including the body and the rest of a loop. *)
Fixpoint run_fuel (fuel : nat) (C : cmd) (rho : state) {struct fuel} : option state :=
  match fuel with
  | O => None
  | S n =>
    match C with
    | CSeq C' C'' => do
      'sigma <- run_fuel n C' rho;
      run_fuel n C'' sigma
    | CAssign x e => Some (update x (aeval rho e) rho)
    | CIf b C' C'' => if beval_dec rho b then run_fuel n C' rho else run_fuel n C'' rho
    | CWhile b C' =>
      if beval_dec rho b then do
        'sigma <- run_fuel n C' rho;
        run_fuel n (CWhile b C') sigma
      else
        Some rho
    | CSkip => Some rho
    end
  end.

Lemma run_fuel_sound (n : nat) (C : cmd) (rho : state) (sigma : state)
  (RUN : run_fuel n C rho = Some sigma)
  : exec C rho sigma.
Proof.
  revert C rho sigma RUN. induction n as [ | n IH]; intros C rho sigma RUN; [discriminate | ].
  destruct C as [C C' | x e | b C C' | b C | ]; simpl in RUN.
  - destruct (run_fuel n C rho) as [tau | ] eqn: FIRST; [ | discriminate].
    eapply exec_seq; [exact (IH C rho tau FIRST) | exact (IH C' tau sigma RUN)].
  - injection RUN as <-. econs.
  - destruct (beval_dec rho b) as [YES | NO].
    + apply exec_if_true; [exact YES | now apply IH].
    + apply exec_if_false; [exact NO | now apply IH].
  - destruct (beval_dec rho b) as [YES | NO].
    + destruct (run_fuel n C rho) as [tau | ] eqn: BODY; [ | discriminate].
      eapply exec_while_true; [exact YES | exact (IH C rho tau BODY) | exact (IH (CWhile b C) tau sigma RUN)].
    + injection RUN as <-. now apply exec_while_false.
  - injection RUN as <-. econs.
Qed.

Lemma run_fuel_mono (n : nat) (m : nat) (C : cmd) (rho : state) (sigma : state)
  (LE : n <= m)
  (RUN : run_fuel n C rho = Some sigma)
  : run_fuel m C rho = Some sigma.
Proof.
  revert m C rho sigma LE RUN. induction n as [ | n IH]; intros m C rho sigma LE RUN; [discriminate | ].
  destruct m as [ | m]; [lia | ]. assert (LE' : n <= m) by lia.
  destruct C as [C C' | x e | b C C' | b C | ]; simpl in *.
  - destruct (run_fuel n C rho) as [tau | ] eqn: FIRST; [ | discriminate].
    obtain STEP with LE' FIRST by IH. rewrite STEP. now apply IH.
  - exact RUN.
  - destruct (beval_dec rho b); now apply IH.
  - destruct (beval_dec rho b); [ | exact RUN].
    destruct (run_fuel n C rho) as [tau | ] eqn: BODY; [ | discriminate].
    obtain STEP with LE' BODY by IH. rewrite STEP. now apply IH.
  - exact RUN.
Qed.

Lemma run_fuel_complete (C : cmd) (rho : state) (sigma : state)
  (RUN : exec C rho sigma)
  : exists n, run_fuel n C rho = Some sigma.
Proof.
  induction RUN.
  - destruct IHRUN1 as (n & Hn), IHRUN2 as (m & Hm).
    exists (S (Nat.max n m)). simpl.
    rewrite run_fuel_mono with (LE := Nat.le_max_l n m) (RUN := Hn).
    exact (run_fuel_mono m (Nat.max n m) _ _ _ (Nat.le_max_r _ _) Hm).
  - exists 1. reflexivity.
  - destruct IHRUN as (n & Hn). exists (S n). simpl. destruct (beval_dec rho b); [exact Hn | contradiction].
  - destruct IHRUN as (n & Hn). exists (S n). simpl. destruct (beval_dec rho b); [contradiction | exact Hn].
  - destruct IHRUN1 as (n & Hn), IHRUN2 as (m & Hm).
    exists (S (Nat.max n m)). simpl. destruct (beval_dec rho b); [ | contradiction].
    rewrite run_fuel_mono with (LE := Nat.le_max_l n m) (RUN := Hn).
    exact (run_fuel_mono m (Nat.max n m) _ _ _ (Nat.le_max_r _ _) Hm).
  - exists 1. simpl. destruct (beval_dec rho b); [contradiction | reflexivity].
  - exists 1. reflexivity.
Qed.

Definition halts_by (C : cmd) (rho : state) (n : nat) : bool :=
  maybe false (fun _ => true) (run_fuel n C rho).

Theorem terminates_iff_search (C : cmd) (rho : state)
  : Terminates C rho <-> exists n, halts_by C rho n = true.
Proof.
  split.
  - intros [sigma RUN]. obtain (n & Hn) with RUN by run_fuel_complete.
    exists n. unfold halts_by. now rewrite Hn.
  - intros (n & Hn). unfold halts_by in Hn.
    destruct (run_fuel n C rho) as [sigma | ] eqn: RUN; [ | discriminate].
    exists sigma. now apply run_fuel_sound in RUN.
Qed.

Definition MarkovBool : Prop :=
  forall p : nat -> bool, ~ ~ (exists n, p n = true) -> exists n, p n = true.

Corollary Markov_implies_TerminationStable
  (MP : MarkovBool)
  : TerminationStable.
Proof.
  intros C rho NN. rewrite terminates_iff_search in *. now apply MP.
Qed.

Definition halts_by_dec (C : cmd) (rho : state) (n : nat)
  : {halts_by C rho n = true} + {~ halts_by C rho n = true}.
Proof.
  exact (Bool.bool_dec (halts_by C rho n) true).
Defined.

Lemma fuel_search_wf (C : cmd) (rho : state)
  (TERM : Terminates C rho)
  : well_founded (fun n => fun m => n = S m /\ ~ halts_by C rho m = true).
Proof.
  destruct TERM as [sigma RUN]. obtain (n & Hn) with RUN by run_fuel_complete.
  intros m. apply P_eventually_implies_acc with (n := n). unfold halts_by.
  rewrite run_fuel_mono with (n := n) (RUN := Hn) by lia. reflexivity.
Qed.

(** The initial accessible steps reduce even when TERM is opaque.
    The unbounded search still has fuel_search_wf as its final argument. *)
Definition termination_fuel (C : cmd) (rho : state) (TERM : Terminates C rho) : {n : nat | halts_by C rho n = true} :=
  acc_implies_P_eventually (fun n => halts_by C rho n = true) (halts_by_dec C rho) (Acc_intro_generator 16 (fuel_search_wf C rho TERM) 0).

Definition execution_witness (C : cmd) (rho : state)
  (TERM : Terminates C rho)
  : {sigma : state | exec C rho sigma}.
Proof.
  destruct (termination_fuel C rho TERM) as (n & Hn). unfold halts_by in Hn.
  destruct (run_fuel n C rho) as [sigma | ] eqn: RUN; [ | discriminate].
  exists sigma. now apply run_fuel_sound in RUN.
Defined.

Definition total_has_execution_witness (P : frm L_Z) (C : cmd) (Q : frm L_Z) (rho : state)
  (TOTAL : Total P C Q)
  (PRE : holds rho P)
  : {sigma : state | exec C rho sigma /\ holds sigma Q}.
Proof.
  pose proof (TOTAL rho PRE) as POST. rewrite TWp_iff_termination_Wp in POST.
  destruct (execution_witness C rho (proj1 POST)) as (sigma & RUN).
  exists sigma. split; [exact RUN | exact (proj2 POST sigma RUN)].
Defined.

End SmallLangTotalBridge.

Import SmallLangTotalBridge.

Module TotalFixedPoint.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Section WHILE.

Context (b : bexp) (C : cmd) (X : ensemble state).

Definition loop_step (Y : ensemble state) : ensemble state :=
  fun rho => (~ beval rho b /\ rho \in X) \/ (beval rho b /\ TWp C Y rho).

Lemma loop_step_mono
  : isMonotonic1 loop_step.
Proof.
  intros Y Y' SUB rho [(NO & HX) | (YES & [sigma RUN HY])].
  - left. now split.
  - right. split; [exact YES | ]. exists sigma; [exact RUN | now apply SUB].
Qed.

Theorem TWp_while_unfold
  : TWp (CWhile b C) X == loop_step (TWp (CWhile b C) X).
Proof.
  intros rho. split.
  - intros [tau RUN HX]. inv RUN.
    + right. split; [assumption | ]. exists sigma; [assumption | ]. now exists tau.
    + left. now split.
  - intros [(NO & HX) | (YES & [sigma BODY [tau REST HX]])].
    + exists rho; [now apply exec_while_false | exact HX].
    + exists tau; [now apply exec_while_true with (sigma := sigma) | exact HX].
Qed.

Theorem TWp_while_least (Y : ensemble state)
  (CLOSED : loop_step Y \subseteq Y)
  : TWp (CWhile b C) X \subseteq Y.
Proof.
  intros rho [tau RUN POST]. remember (CWhile b C) as W eqn: EQ.
  induction RUN; inv EQ.
  - apply CLOSED. right. split; [assumption | ]. exists sigma; [assumption | now apply IHRUN2].
  - apply CLOSED. left. now split.
Qed.

Theorem TWp_while_is_least_fixed_point
  : is_lfpOf (TWp (CWhile b C) X) loop_step.
Proof.
  split; [exact TWp_while_unfold | ].
  intros Y FIX. apply TWp_while_least. intros rho. exact (proj2 (FIX rho)).
Qed.

End WHILE.

End TotalFixedPoint.

Module SmallLangTotalSemantic.

#[local] Infix "\in" := E.In.

Definition assertion : Type :=
  ensemble state.

Definition total_valid (P : assertion) (C : cmd) (Q : assertion) : Prop :=
  forall rho, rho \in P -> TWp C Q rho.

Inductive total_hoare : assertion -> cmd -> assertion -> Prop :=
  | THSeq (P : assertion) (R : assertion) (Q : assertion) (C : cmd) (C' : cmd)
    (FIRST : total_hoare P C R)
    (SECOND : total_hoare R C' Q)
    : total_hoare P (CSeq C C') Q
  | THAssign (Q : assertion) (x : ivar) (e : aexp)
    : total_hoare (fun rho => update x (aeval rho e) rho \in Q) (CAssign x e) Q
  | THIf (P : assertion) (Q : assertion) (b : bexp) (C : cmd) (C' : cmd)
    (YES : total_hoare (fun rho => rho \in P /\ beval rho b) C Q)
    (NO : total_hoare (fun rho => rho \in P /\ ~ beval rho b) C' Q)
    : total_hoare P (CIf b C C') Q
  | THWhile (I : nat -> assertion) (b : bexp) (C : cmd)
    (ZERO : forall rho, rho \in I 0 -> ~ beval rho b)
    (BODY : forall n, total_hoare (fun rho => rho \in I (S n) /\ beval rho b) C (I n))
    : total_hoare (fun rho => exists n, rho \in I n) (CWhile b C) (fun rho => (exists n, rho \in I n) /\ ~ beval rho b)
  | THSkip (Q : assertion)
    : total_hoare Q CSkip Q
  | THConsequence (P : assertion) (P' : assertion) (Q' : assertion) (Q : assertion) (C : cmd)
    (PRE : forall rho, rho \in P -> rho \in P')
    (BODY : total_hoare P' C Q')
    (POST : forall rho, rho \in Q' -> rho \in Q)
    : total_hoare P C Q.

Lemma countdown_while_sound (I : nat -> assertion) (b : bexp) (C : cmd)
  (ZERO : forall rho, rho \in I 0 -> ~ beval rho b)
  (BODY : forall n, total_valid (fun rho => rho \in I (S n) /\ beval rho b) C (I n))
  : total_valid (fun rho => exists n, rho \in I n) (CWhile b C) (fun rho => (exists n, rho \in I n) /\ ~ beval rho b).
Proof.
  intros rho (n & INV). revert rho INV.
  induction n as [ | n IH]; intros rho INV.
  - exists rho; [now apply exec_while_false, ZERO | ]. split; [now exists 0 | now apply ZERO].
  - destruct (beval_dec rho b) as [GUARD | EXIT].
    + pose proof (BODY n rho (conj INV GUARD)) as [sigma RUN NEXT].
      obtain [tau REST POST] with NEXT by IH.
      exists tau; [now apply exec_while_true with (sigma := sigma) | exact POST].
    + exists rho; [now apply exec_while_false | ]. split; [now exists (S n) | exact EXIT].
Qed.

Theorem total_hoare_sound (P : assertion) (C : cmd) (Q : assertion)
  (DER : total_hoare P C Q)
  : total_valid P C Q.
Proof.
  induction DER.
  - intros rho PRE. obtain [sigma RUN MID] with PRE by IHDER1. obtain [tau REST POST] with MID by IHDER2.
    exists tau; [now apply exec_seq with (sigma := sigma) | exact POST].
  - intros rho PRE. exists (update x (aeval rho e) rho); [econs | exact PRE].
  - intros rho PRE. destruct (beval_dec rho b) as [GUARD | GUARD].
    + pose proof (IHDER1 rho (conj PRE GUARD)) as [tau RUN POST].
      exists tau; [now apply exec_if_true | exact POST].
    + pose proof (IHDER2 rho (conj PRE GUARD)) as [tau RUN POST].
      exists tau; [now apply exec_if_false | exact POST].
  - now apply countdown_while_sound.
  - intros rho PRE. exists rho; [econs | exact PRE].
  - intros rho HP. obtain HP' with HP by PRE. obtain [sigma RUN HQ] with HP' by IHDER.
    exists sigma; [exact RUN | now apply POST].
Qed.

Inductive loop_iterations (b : bexp) (C : cmd) : nat -> state -> state -> Prop :=
  | LIzero (rho : state)
    (EXIT : ~ beval rho b)
    : loop_iterations b C 0 rho rho
  | LIsucc (n : nat) (rho : state) (sigma : state) (tau : state)
    (GUARD : beval rho b)
    (BODY : exec C rho sigma)
    (REST : loop_iterations b C n sigma tau)
    : loop_iterations b C (S n) rho tau.

Lemma loop_iterations_exec (b : bexp) (C : cmd) (n : nat) (rho : state) (tau : state)
  (RUN : loop_iterations b C n rho tau)
  : exec (CWhile b C) rho tau.
Proof.
  induction RUN.
  - now apply exec_while_false.
  - now apply exec_while_true with (sigma := sigma).
Qed.

Lemma exec_loop_iterations (b : bexp) (C : cmd) (rho : state) (tau : state)
  (RUN : exec (CWhile b C) rho tau)
  : exists n, loop_iterations b C n rho tau.
Proof.
  remember (CWhile b C) as W eqn: EQ. induction RUN; inv EQ.
  - obtain (n & REST) with * by IHRUN2. exists (S n). now apply LIsucc with (sigma := sigma).
  - exists 0. now apply LIzero.
Qed.

Variant iteration_assertion (b : bexp) (C : cmd) (Q : assertion) (n : nat) (rho : state) : Prop :=
  | iteration_assertion_intro (tau : state)
    (RUN : loop_iterations b C n rho tau)
    (POST : tau \in Q)
    : iteration_assertion b C Q n rho.

Corollary iteration_assertion_zero (b : bexp) (C : cmd) (Q : assertion) (rho : state)
  (INV : iteration_assertion b C Q 0 rho)
  : ~ beval rho b.
Proof.
  destruct INV as [tau RUN POST]. inv RUN. assumption.
Qed.

Lemma iteration_assertion_step (b : bexp) (C : cmd) (Q : assertion) (n : nat) (rho : state)
  (INV : iteration_assertion b C Q (S n) rho)
  : TWp C (iteration_assertion b C Q n) rho.
Proof.
  destruct INV as [tau RUN POST]. inv RUN.
  exists sigma; [assumption | ]. now exists tau.
Qed.

Corollary iteration_assertion_exit (b : bexp) (C : cmd) (Q : assertion) (rho : state)
  (INV : exists n, iteration_assertion b C Q n rho)
  (EXIT : ~ beval rho b)
  : rho \in Q.
Proof.
  destruct INV as (n & [tau RUN POST]). inv RUN; [assumption | contradiction].
Qed.

Lemma total_wp_iterations (b : bexp) (C : cmd) (Q : assertion) (rho : state)
  (WP : TWp (CWhile b C) Q rho)
  : exists n, iteration_assertion b C Q n rho.
Proof.
  destruct WP as [tau RUN POST]. obtain (n & ITER) with RUN by exec_loop_iterations.
  now exists n, tau.
Qed.

Theorem total_wp_derivable (C : cmd) (Q : assertion)
  : total_hoare (TWp C Q) C Q.
Proof.
  revert Q. induction C as [C IH C' IH' | x e | b C IH C' IH' | b C IH | ]; intros Q.
  - eapply THConsequence with (P' := TWp C (TWp C' Q)) (Q' := Q).
    + intros rho [tau RUN POST]. inv RUN. exists sigma; [assumption | ]. now exists tau.
    + eapply THSeq; [apply IH | apply IH'].
    + auto.
  - eapply THConsequence with (Q' := Q); [ | apply THAssign | auto].
    intros rho [tau RUN POST]. inv RUN. exact POST.
  - apply THIf.
    + eapply THConsequence with (P' := TWp C Q) (Q' := Q); [ | apply IH | auto].
      intros rho ([tau RUN POST] & GUARD). inv RUN; [now exists tau | contradiction].
    + eapply THConsequence with (P' := TWp C' Q) (Q' := Q); [ | apply IH' | auto].
      intros rho ([tau RUN POST] & GUARD). inv RUN; [contradiction | now exists tau].
  - eapply THConsequence with (P' := fun rho => exists n, rho \in iteration_assertion b C Q n) (Q' := fun rho => (exists n, rho \in iteration_assertion b C Q n) /\ ~ beval rho b).
    + intros rho WP. now apply total_wp_iterations.
    + apply THWhile.
      * intros rho INV. now apply iteration_assertion_zero in INV.
      * intros n. eapply THConsequence with (P' := TWp C (iteration_assertion b C Q n)) (Q' := iteration_assertion b C Q n); [ | apply IH | auto].
        intros rho (INV & GUARD). now apply iteration_assertion_step.
    + intros rho (INV & EXIT). now apply iteration_assertion_exit with (b := b) (C := C).
  - eapply THConsequence with (Q' := Q); [ | apply THSkip | auto].
    intros rho [tau RUN POST]. inv RUN. exact POST.
Qed.

Corollary total_hoare_complete (P : assertion) (C : cmd) (Q : assertion)
  (VALID : total_valid P C Q)
  : total_hoare P C Q.
Proof.
  eapply THConsequence with (P' := TWp C Q) (Q' := Q); [exact VALID | apply total_wp_derivable | auto].
Qed.

Corollary total_hoare_iff_valid (P : assertion) (C : cmd) (Q : assertion)
  : total_hoare P C Q <-> total_valid P C Q.
Proof.
  split; [apply total_hoare_sound | apply total_hoare_complete].
Qed.

(** A decrease is required across each complete execution of the body.
    Only ranks attained in the invariant have to be accessible. *)
Theorem accessible_variant_sound {A : Type} (R : A -> A -> Prop) (I : assertion) (v : state -> A) (b : bexp) (C : cmd)
  (ACCESS : forall rho, rho \in I -> Acc R (v rho))
  (BODY : forall n, total_valid (fun rho => rho \in I /\ beval rho b /\ v rho = n) C (fun rho => rho \in I /\ R (v rho) n))
  : total_valid I (CWhile b C) (fun rho => rho \in I /\ ~ beval rho b).
Proof.
  intros rho INV. obtain ACC with INV by ACCESS. remember (v rho) as n eqn: EQ.
  revert rho INV EQ. induction ACC as [n _ IH]. intros rho INV EQ.
  destruct (beval_dec rho b) as [YES | NO].
  - pose proof (BODY n rho (conj INV (conj YES (eq_sym EQ)))) as [sigma STEP (NEXT & LT)].
    pose proof (IH _ LT sigma NEXT eq_refl) as [tau REST POST].
    exists tau; [now apply exec_while_true with (sigma := sigma) | exact POST].
  - exists rho; [now apply exec_while_false | now split].
Qed.

Corollary wf_variant_sound {A : Type} (R : A -> A -> Prop) (I : assertion) (v : state -> A) (b : bexp) (C : cmd)
  (WF : well_founded R)
  (BODY : forall n, total_valid (fun rho => rho \in I /\ beval rho b /\ v rho = n) C (fun rho => rho \in I /\ R (v rho) n))
  : total_valid I (CWhile b C) (fun rho => rho \in I /\ ~ beval rho b).
Proof.
  eapply accessible_variant_sound with (BODY := BODY). intros rho _. apply WF.
Qed.

Corollary nat_variant_sound (I : assertion) (v : state -> nat) (b : bexp) (C : cmd)
  (BODY : forall n, total_valid (fun rho => rho \in I /\ beval rho b /\ v rho = n) C (fun rho => rho \in I /\ v rho < n))
  : total_valid I (CWhile b C) (fun rho => rho \in I /\ ~ beval rho b).
Proof.
  exact (wf_variant_sound Nat.lt I v b C lt_wf BODY).
Qed.

Corollary phase_variant_sound (I : assertion) (phase : state -> nat) (v : state -> nat) (b : bexp) (C : cmd)
  (BODY : forall p, total_valid (fun rho => rho \in I /\ beval rho b /\ (phase rho, v rho) = p) C (fun rho => rho \in I /\ lexlt (phase rho, v rho) p))
  : total_valid I (CWhile b C) (fun rho => rho \in I /\ ~ beval rho b).
Proof.
  exact (wf_variant_sound lexlt I (fun rho => (phase rho, v rho)) b C lexlt_wf BODY).
Qed.

(** The last step may cross zero. Shifting the old rank by one
    preserves strict descent after conversion to a natural number. *)
Theorem integer_variant_sound (I : assertion) (v : aexp) (b : bexp) (C : cmd)
  (BOUND : forall rho, rho \in I -> beval rho b -> (0 <= aeval rho v)%Z)
  (BODY : forall z, total_valid (fun rho => rho \in I /\ beval rho b /\ aeval rho v = z) C (fun rho => rho \in I /\ (aeval rho v < z)%Z))
  : total_valid I (CWhile b C) (fun rho => rho \in I /\ ~ beval rho b).
Proof.
  apply nat_variant_sound with (v := fun rho => Z.to_nat (aeval rho v + 1)).
  intros n rho (INV & GUARD & EQ). obtain NONNEG with INV GUARD by BOUND.
  pose proof (BODY _ rho (conj INV (conj GUARD eq_refl))) as [sigma STEP (NEXT & LT)].
  exists sigma; [exact STEP | ]. split; [exact NEXT | lia].
Qed.

End SmallLangTotalSemantic.

Import SmallLangTotalSemantic.

Module TotalArithmetic.

Definition NTotal (P : frm L_Z) (C : cmd) (Q : frm L_Z) : Prop :=
  forall rho, holds rho P -> ~ ~ TWp C (denote Q) rho.

Lemma NTotal_Wp (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (VALID : NTotal P C Q)
  : hoare P C Q.
Proof.
  apply cook_relative_completeness. intros rho PRE. obtain NN with PRE by VALID.
  rewrite <- twp_nn_frm_double_negated_total, twp_nn_frm_spec in NN. exact (proj2 NN).
Qed.

Corollary update_same (z : ivar) (n : Z) (rho : state)
  : update z n rho z = n.
Proof.
  unfold update, upd_env. destruct (B.decide (z = z)); congruence.
Qed.

Corollary update_other (z : ivar) (n : Z) (rho : state) (x : ivar)
  (NE : x ≠ z)
  : update z n rho x = rho x.
Proof.
  unfold update, upd_env. destruct (B.decide (x = z)); congruence.
Qed.

Lemma holds_fresh_update (z : ivar) (n : Z) (rho : state) (phi : frm L_Z)
  (FRESH : ~ List.In z (fvs_frm phi))
  : holds (update z n rho) phi <-> holds rho phi.
Proof.
  apply interpret_frm_ext. intros x FREE. apply update_other.
  intros EQ. subst x. apply FRESH. now rewrite fv_is_free_in_frm.
Qed.

Corollary beval_fresh_update (z : ivar) (n : Z) (rho : state) (b : bexp)
  (FRESH : ~ List.In z (fvs_frm (tr_bexp b)))
  : beval (update z n rho) b <-> beval rho b.
Proof.
  rewrite <- !holds_tr_bexp. now apply holds_fresh_update.
Qed.

Lemma writes_in_vars (C : cmd)
  : List.incl (writes C) (vars C).
Proof.
  induction C; simpl; intros y IN.
  - rewrite List.in_app_iff in *. destruct IN as [LEFT | RIGHT].
    + left. now apply IHC1.
    + right. now apply IHC2.
  - simpl in IN. destruct IN as [EQ | []]. now subst y; left.
  - rewrite List.in_app_iff in IN. apply List.in_or_app. right. apply List.in_or_app.
    destruct IN as [LEFT | RIGHT].
    + left. now apply IHC1.
    + right. now apply IHC2.
  - apply List.in_or_app. right. now apply IHC.
  - contradiction.
Qed.

Corollary not_in_writes (z : ivar) (C : cmd)
  (FC : ~ List.In z (vars C))
  : ~ List.In z (writes C).
Proof.
  intros IN. now apply FC, writes_in_vars.
Qed.

Definition except (z : ivar) (rho : state) (sigma : state) : Prop :=
  forall x, x ≠ z -> rho x = sigma x.

Lemma exec_except (z : ivar) (C : cmd) (rho : state) (sigma : state) (tau : state)
  (FRESH : ~ List.In z (vars C))
  (EQ : except z rho tau)
  (RUN : exec C rho sigma)
  : exists tau', exec C tau tau' /\ except z sigma tau'.
Proof.
  assert (AG : agree (vars C) rho tau).
  { intros x IN. apply EQ. intros E. subst x. contradiction. }
  pose proof (List.incl_refl (vars C)) as REFL. obtain (tau' & RUN' & AG') with REFL AG RUN by exec_agree.
  exists tau'. split; [exact RUN' | ]. intros x NE.
  assert (AGX : agree (x :: vars C) rho tau).
  { intros y [E | IN]; [subst y | now apply AG]. now apply EQ. }
  assert (SUB : List.incl (vars C) (x :: vars C)) by now intros y IN; right.
  obtain (tau'' & RUN'' & AG'') with SUB AGX RUN by exec_agree.
  obtain E with RUN'' RUN' by exec_deterministic. subst tau''. apply AG''. now left.
Qed.

Definition rank_at (R : frm L_Z) (z : ivar) (n : nat) : frm L_Z :=
  assign_subst z (ALit (Z.of_nat n)) R.

Definition rank_next (R : frm L_Z) (z : ivar) : frm L_Z :=
  assign_subst z (AAdd (AVar z) (ALit 1)) R.

Definition nonnegative (z : ivar) : frm L_Z :=
  ZLe (ZLit 0) (Var_trm z).

Definition rank_entry (R : frm L_Z) (z : ivar) : frm L_Z :=
  Exs_frm z (Con_frm (nonnegative z) R).

Definition rank_step_pre (R : frm L_Z) (z : ivar) (b : bexp) : frm L_Z :=
  Con_frm (nonnegative z) (Con_frm (rank_next R z) (tr_bexp b)).

Definition rank_exit_pre (R : frm L_Z) (z : ivar) (b : bexp) : frm L_Z :=
  Con_frm (nonnegative z) (Con_frm R (Neg_frm (tr_bexp b))).

Corollary holds_nonnegative (z : ivar) (rho : state)
  : holds rho (nonnegative z) <-> (0 <= rho z)%Z.
Proof.
  reflexivity.
Qed.

Corollary holds_rank_at (R : frm L_Z) (z : ivar) (n : nat) (rho : state)
  : holds rho (rank_at R z n) <-> holds (update z (Z.of_nat n) rho) R.
Proof.
  unfold rank_at. apply holds_assign_subst.
Qed.

Lemma holds_rank_next_instance (R : frm L_Z) (z : ivar) (n : nat) (rho : state)
  : holds (update z (Z.of_nat n) rho) (rank_next R z) <-> holds rho (rank_at R z (S n)).
Proof.
  unfold rank_next. rewrite holds_assign_subst, holds_rank_at. simpl. rewrite update_same.
  apply interpret_frm_ext. intros x _. destruct (ivar_hasEqDec x z) as [E | NE].
  - subst x. rewrite !update_same. lia.
  - rewrite !update_other by assumption. reflexivity.
Qed.

Lemma rank_while_nn (P : frm L_Z) (Q : frm L_Z) (R : frm L_Z) (z : ivar) (b : bexp) (C : cmd)
  (FC : ~ List.In z (vars C))
  (FB : ~ List.In z (fvs_frm (tr_bexp b)))
  (FQ : ~ List.In z (fvs_frm Q))
  (ENTRY : FolTheory.ofTheory T_Z ⊢ Imp_frm P (rank_entry R z))
  (ZERO : FolTheory.ofTheory T_Z ⊢ Imp_frm (rank_at R z 0) (Neg_frm (tr_bexp b)))
  (EXIT : FolTheory.ofTheory T_Z ⊢ Imp_frm (rank_exit_pre R z b) Q)
  (BODY : NTotal (rank_step_pre R z b) C R)
  : NTotal P (CWhile b C) Q.
Proof.
  rewrite T_Z_proves_iff in ENTRY, ZERO, EXIT.
  obtain FW with FC by not_in_writes.
  assert (DONE : forall n, forall rho, holds rho (rank_at R z n) -> ~ beval rho b -> TWp (CWhile b C) (denote Q) rho).
  { intros n rho HR NO. exists rho; [now apply exec_while_false | ].
    change (holds rho Q). rewrite <- holds_fresh_update with (FRESH := FQ) (n := Z.of_nat n).
    apply EXIT. unfold rank_exit_pre. rewrite !holds_con, holds_nonnegative, holds_neg, holds_tr_bexp.
    rewrite update_same, beval_fresh_update by assumption. rewrite holds_rank_at in HR. splits; try lia; assumption.
  }
  assert (COUNT : forall n, forall rho, holds rho (rank_at R z n) -> ~ ~ TWp (CWhile b C) (denote Q) rho).
  { induction n as [ | n IH]; intros rho HR NO.
    - apply NO. apply DONE with (n := 0); [exact HR | ].
      pose proof (ZERO rho) as H. rewrite holds_imp, holds_neg, holds_tr_bexp in H. now apply H.
    - destruct (beval_dec rho b) as [YES | FALSE].
      2: { apply NO. now apply DONE with (n := S n). }
      set (eta := update z (Z.of_nat n) rho).
      assert (PRE : holds eta (rank_step_pre R z b)).
      { unfold rank_step_pre, eta. rewrite !holds_con, holds_nonnegative, holds_tr_bexp.
        rewrite update_same, holds_rank_next_instance, beval_fresh_update by assumption. splits; try lia; assumption.
      }
      apply BODY with (rho := eta); [exact PRE | ]. intros [eta' RUN POST].
      assert (AG : except z eta rho) by now intros x NE; apply update_other.
      obtain (sigma & RUN' & SAME) with FC AG RUN by exec_except.
      assert (GHOST : eta' z = Z.of_nat n).
      { rewrite <- exec_frame with (RUN := RUN) by exact FW. unfold eta. apply update_same. }
      assert (RANK : holds sigma (rank_at R z n)).
      { rewrite holds_rank_at. change (holds eta' R) in POST.
        assert (EQ : holds eta' R <-> holds (update z (Z.of_nat n) sigma) R).
        { apply interpret_frm_ext. intros x _. destruct (ivar_hasEqDec x z) as [E | NE].
          - subst x. now rewrite update_same.
          - rewrite update_other by assumption. now apply SAME.
        }
        now rewrite <- EQ.
      }
      apply IH with (rho := sigma); [exact RANK | ]. intros [tau REST HQ].
      apply NO. exists tau; [now apply exec_while_true with (sigma := sigma) | exact HQ].
  }
  intros rho PRE NO. pose proof (ENTRY rho) as ENTER. unfold rank_entry in ENTER.
  rewrite holds_imp, holds_exs in ENTER. apply ENTER; [exact PRE | ].
  intros (k & HK). rewrite holds_con, holds_nonnegative, update_same in HK. destruct HK as (NONNEG & HR).
  apply COUNT with (n := Z.to_nat k) (rho := rho); [ | exact NO].
  rewrite holds_rank_at, Z2Nat.id by assumption. exact HR.
Qed.

(** Every loop has a single body derivation, with z holding the remaining rank. *)
Inductive fhoare : frm L_Z -> cmd -> frm L_Z -> Prop :=
  | FHSeq (P : frm L_Z) (R : frm L_Z) (Q : frm L_Z) (C : cmd) (C' : cmd)
    (FIRST : fhoare P C R)
    (SECOND : fhoare R C' Q)
    : fhoare P (CSeq C C') Q
  | FHAssign (Q : frm L_Z) (x : ivar) (e : aexp)
    : fhoare (assign_subst x e Q) (CAssign x e) Q
  | FHIf (P : frm L_Z) (Q : frm L_Z) (b : bexp) (C : cmd) (C' : cmd)
    (YES : fhoare (Con_frm P (tr_bexp b)) C Q)
    (NO : fhoare (Con_frm P (Neg_frm (tr_bexp b))) C' Q)
    : fhoare P (CIf b C C') Q
  | FHWhile (P : frm L_Z) (Q : frm L_Z) (R : frm L_Z) (z : ivar) (b : bexp) (C : cmd)
    (FC : ~ List.In z (vars C))
    (FB : ~ List.In z (fvs_frm (tr_bexp b)))
    (FQ : ~ List.In z (fvs_frm Q))
    (ENTRY : FolTheory.ofTheory T_Z ⊢ Imp_frm P (rank_entry R z))
    (ZERO : FolTheory.ofTheory T_Z ⊢ Imp_frm (rank_at R z 0) (Neg_frm (tr_bexp b)))
    (EXIT : FolTheory.ofTheory T_Z ⊢ Imp_frm (rank_exit_pre R z b) Q)
    (BODY : fhoare (rank_step_pre R z b) C R)
    : fhoare P (CWhile b C) Q
  | FHSkip (Q : frm L_Z)
    : fhoare Q CSkip Q
  | FHConsequence (P : frm L_Z) (P' : frm L_Z) (Q' : frm L_Z) (Q : frm L_Z) (C : cmd)
    (PRE : FolTheory.ofTheory T_Z ⊢ Imp_frm P P')
    (BODY : fhoare P' C Q')
    (POST : FolTheory.ofTheory T_Z ⊢ Imp_frm Q' Q)
    : fhoare P C Q.

Theorem fhoare_nn_sound (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (DER : fhoare P C Q)
  : NTotal P C Q.
Proof.
  induction DER.
  - intros rho PRE NO. apply IHDER1 with (rho := rho); [exact PRE | ]. intros [sigma FIRST' MID].
    apply IHDER2 with (rho := sigma); [exact MID | ]. intros [tau SECOND' POST].
    apply NO. exists tau; [now apply exec_seq with (sigma := sigma) | exact POST].
  - intros rho PRE NO. apply NO. exists (update x (aeval rho e) rho); [econs | ]. now rewrite holds_assign_subst in PRE.
  - intros rho PRE NEG. destruct (beval_dec rho b) as [TRUE | FALSE].
    + apply IHDER1 with (rho := rho).
      * rewrite holds_con, holds_tr_bexp. now split.
      * intros [sigma RUN POST]. apply NEG. exists sigma; [now apply exec_if_true | exact POST].
    + apply IHDER2 with (rho := rho).
      * rewrite holds_con, holds_neg, holds_tr_bexp. now split.
      * intros [sigma RUN POST]. apply NEG. exists sigma; [now apply exec_if_false | exact POST].
  - eapply rank_while_nn; eauto.
  - intros rho PRE NO. apply NO. exists rho; [econs | exact PRE].
  - rewrite T_Z_proves_iff in PRE, POST. intros rho HP NO.
    apply IHDER with (rho := rho); [now apply PRE | ]. intros [sigma RUN HQ].
    apply NO. exists sigma; [exact RUN | now apply POST].
Qed.

Theorem fhoare_sound_under_stability (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (TS : TerminationStable)
  (DER : fhoare P C Q)
  : Total P C Q.
Proof.
  intros rho PRE. rewrite <- twp_frm_exact_under_stability by exact TS.
  rewrite twp_nn_frm_double_negated_total. exact (fhoare_nn_sound P C Q DER rho PRE).
Qed.

End TotalArithmetic.

Import TotalArithmetic.

Module SmallLangTotalCountEncoding.

Section COUNTED_FORMULA.

Context (xs : list ivar) (b : bexp) (C : cmd).

Let l :=
  List.length xs.

Variant count_reach (len : nat) (s : state) (ns : list Z) : Prop :=
  | count_reach_intro (t : state)
    (RUN : loop_iterations b C len s t)
    (OUT : read xs t = ns)
    : count_reach len s ns.

Lemma counted_loop_trace (len : nat) (s : state) (t : state)
  (RUN : loop_iterations b C len s t)
  : exists f : nat -> state, f 0 = s /\ f len = t /\ ~ beval t b /\ forall i, i < len -> beval (f i) b /\ exec C (f i) (f (S i)).
Proof.
  induction RUN as [rho EXIT | n rho sigma tau GUARD BODY REST IH].
  - exists (fun _ => rho). repeat split; auto. all: lia.
  - destruct IH as (f & START & LAST & EXIT & STEP).
    exists (fun i => match i with 0 => rho | S j => f j end).
    splits; [reflexivity | exact LAST | exact EXIT | ].
    intros [ | i] LT.
    + simpl. now rewrite START.
    + apply STEP. lia.
Qed.

Lemma decode_counted_loop (m : Z) (n : Z) (len : nat) (s : state)
  (INPUT : read xs s = decode m n 0 l)
  (EXIT : forall t, read xs t = decode m n len l -> ~ beval t b)
  (STEPS : forall i, i < len -> adjacent xs b C m n i)
  : ~ ~ count_reach len s (decode m n len l).
Proof.
  assert (ALL : forall r, forall i, forall t, i + r = len -> read xs t = decode m n i l -> ~ ~ count_reach r t (decode m n len l)).
  { induction r as [ | r IH]; intros i t EQ READ NO.
    - replace i with len in READ by lia. apply NO. exists t; [now apply LIzero, EXIT | exact READ].
    - assert (LT : i < len) by lia. obtain (GUARD & BODY) with LT READ by STEPS.
      apply BODY. intros [u RUN NEXT].
      apply IH with (i := S i) (t := u); [lia | exact NEXT | ].
      intros [v REST LAST]. apply NO. exists v; [now apply LIsucc with (sigma := u) | exact LAST].
  }
  now apply ALL with (i := 0) (r := len).
Qed.

Lemma encode_counted_loop (len : nat) (s : state) (t : state)
  (FV : List.incl (fvs_frm (tr_bexp b)) xs)
  (INCL : List.incl (vars C) xs)
  (RUN : loop_iterations b C len s t)
  : exists m, exists n, (0 <= m)%Z /\ (0 <= n)%Z /\ read xs s = decode m n 0 l /\ read xs t = decode m n len l /\ ~ beval t b /\ forall i, i < len -> adjacent xs b C m n i.
Proof.
  obtain (f & START & LAST & EXIT & STEP) with RUN by counted_loop_trace.
  pose proof (encode_trace (fun j => read xs (f j)) len l (fun j => read_length xs (f j))) as (m & n & M & N & CODE).
  exists m, n. splits; [exact M | exact N | now rewrite CODE, START by lia | now rewrite CODE, LAST by lia | exact EXIT | ].
  intros i LT u EQ. rewrite CODE in EQ |- * by lia.
  assert (AGREE : agree xs (f i) u) by now rewrite <- read_agree.
  obtain (GUARD & BODY) with LT by STEP.
  split; [now rewrite <- beval_agree with (xs := xs) (rho := f i) | ].
  obtain (v & RUN' & EQ') with INCL AGREE BODY by exec_agree.
  intros NO. apply NO. exists v; [exact RUN' | ]. symmetry. now rewrite read_agree.
Qed.

Context (R : list ivar -> list ivar -> frm L_Z).
Context (NODUP : List.NoDup xs) (FV : List.incl (fvs_frm (tr_bexp b)) xs) (REP : represents xs C R).

(** The time parameter kp is preserved, even if it also belongs to us or vs.
    The trace metadata k and the two coding parameters are fresh. *)
Definition run_count_raw (us : list ivar) (vs : list ivar) (kp : ivar) : frm L_Z :=
  let used := us ++ vs ++ [kp] in
  let k := S (maxs used) in
  exists_block (Con_frm (Eqn_frm (Var_trm k) (Var_trm kp)) (Con_frm (Con_frm (nonnegative k) (Con_frm (nonnegative (S k)) (nonnegative (S (S k))))) (loop_checks xs b R k us vs))) (fresh used 3).

Lemma run_count_raw_spec (us : list ivar) (vs : list ivar) (kp : ivar) (rho : state) (s : state) (len : nat)
  (INCL : List.incl (vars C) xs)
  (INLEN : List.length us = l)
  (OUTLEN : List.length vs = l)
  (INPUT : read us rho = read xs s)
  (TIME : rho kp = Z.of_nat len)
  : holds rho (run_count_raw us vs kp) <-> ~ ~ count_reach len s (read vs rho).
Proof.
  unfold run_count_raw. set (used := us ++ vs ++ [kp]).
  set (k := S (maxs used)). set (meta := fresh used 3).
  assert (PRESERVE : forall ns, read us (write meta ns rho) = read us rho /\ read vs (write meta ns rho) = read vs rho /\ write meta ns rho kp = rho kp).
  { intros ns. splits.
    - apply read_outside. intros x IN. apply fresh_outside. unfold used. rewrite !List.in_app_iff. tauto.
    - apply read_outside. intros x IN. apply fresh_outside. unfold used. rewrite !List.in_app_iff. tauto.
    - apply fresh_agree. unfold used. rewrite !List.in_app_iff. simpl. tauto.
  }
  rewrite holds_exists_block. split.
  - intros CODE NO. apply CODE. intros (ns & SIZE & SAT).
    rewrite !holds_con, !holds_nonnegative in SAT. destruct SAT as (MATCH & (K & M & N) & CHECK).
    set (eta := write meta ns rho) in *.
    change (eta k = eta kp) in MATCH.
    pose proof (PRESERVE ns) as (U & V & KP). fold eta in U, V, KP.
    assert (EQ : eta k = Z.of_nat len) by congruence.
    rewrite loop_checks_spec with (C := C) (len := len) (m := eta (S k)) (n := eta (S (S k))) in CHECK by easy.
    destruct CHECK as (FIRST & LAST & EXIT & STEPS).
    rewrite U, INPUT in FIRST. rewrite V in LAST. rewrite LAST in NO.
    eapply decode_counted_loop; [exact FIRST | | exact STEPS | exact NO].
    intros t READ. assert (OUT : read vs eta = read xs t) by now rewrite V, LAST.
    now rewrite <- guard_spec with (xs := xs) (us := vs) (rho := eta).
  - intros NN NO. apply NN. intros [t RUN FINAL].
    obtain (m & n & M & N & FIRST & LAST & EXIT & STEPS) with FV INCL RUN by encode_counted_loop.
    set (ns := [Z.of_nat len; m; n]). set (eta := write meta ns rho).
    pose proof (fresh_read rho used 3 ns eq_refl) as VALUES.
    change ([eta k; eta (S k); eta (S (S k))] = [Z.of_nat len; m; n]) in VALUES.
    injection VALUES as EK EM EN. pose proof (PRESERVE ns) as (U & V & KP). fold eta in U, V, KP.
    assert (OUT : read vs eta = read xs t) by now rewrite V.
    apply NO. exists ns. split; [reflexivity | ]. rewrite !holds_con, !holds_nonnegative. fold eta.
    split.
    + change (eta k = eta kp). congruence.
    + split; [lia | ]. rewrite loop_checks_spec with (C := C) (len := len) (m := m) (n := n) by assumption.
      rewrite guard_spec with (s := t) by assumption. rewrite U, INPUT, V, <- FINAL. tauto.
Qed.

End COUNTED_FORMULA.

Definition run_count_frm (xs : list ivar) (b : bexp) (C : cmd) (us : list ivar) (vs : list ivar) (kp : ivar) : frm L_Z :=
  subst_frm (project (us ++ vs ++ [kp])) (run_count_raw xs b (run_raw xs C) us vs kp).

Corollary run_count_frm_fv (xs : list ivar) (b : bexp) (C : cmd) (us : list ivar) (vs : list ivar) (kp : ivar)
  : List.incl (fvs_frm (run_count_frm xs b C us vs kp)) (us ++ vs ++ [kp]).
Proof.
  apply project_fv.
Qed.

Theorem run_count_frm_spec (xs : list ivar) (b : bexp) (C : cmd) (us : list ivar) (vs : list ivar) (kp : ivar) (rho : state) (s : state) (len : nat)
  (NODUP : List.NoDup xs)
  (INCL : List.incl (vars (CWhile b C)) xs)
  (INLEN : List.length us = List.length xs)
  (OUTLEN : List.length vs = List.length xs)
  (INPUT : read us rho = read xs s)
  (TIME : rho kp = Z.of_nat len)
  : holds rho (run_count_frm xs b C us vs kp) <-> ~ ~ (exists t, loop_iterations b C len s t /\ read xs t = read vs rho).
Proof.
  simpl in INCL. obtain (FV & BODY) with INCL by List.incl_app_inv.
  unfold run_count_frm. rewrite holds_subst.
  obtain REP with NODUP BODY by run_raw_spec.
  set (used := us ++ vs ++ [kp]).
  assert (INU : List.incl us used) by now intros x IN; unfold used; rewrite !List.in_app_iff; tauto.
  assert (INV : List.incl vs used) by now intros x IN; unfold used; rewrite !List.in_app_iff; tauto.
  assert (INK : List.In kp used) by now unfold used; rewrite !List.in_app_iff; simpl; tauto.
  assert (LEFT : read us (compose (value rho) (project used)) = read xs s) by now rewrite read_project.
  assert (K : compose (value rho) (project used) kp = Z.of_nat len).
  { unfold compose, project. destruct (in_dec ivar_hasEqDec kp used); [exact TIME | contradiction]. }
  rewrite run_count_raw_spec with (C := C) (s := s) (len := len) by assumption.
  rewrite read_project by exact INV. split; intros NN NO; apply NN.
  - intros [t RUN LAST]. apply NO. now exists t.
  - intros (t & RUN & LAST). apply NO. now exists t.
Qed.

End SmallLangTotalCountEncoding.

Import SmallLangTotalCountEncoding.

Module TotalRankEncoding.

Definition rank_formula (b : bexp) (C : cmd) (Q : frm L_Z) (z : ivar) : frm L_Z :=
  let xs := observed (CWhile b C) Q in
  let vs := fresh (z :: xs) (List.length xs) in
  exists_block (Con_frm (run_count_frm xs b C xs vs z) (subst_frm (rename xs vs) Q)) vs.

Lemma rank_formula_spec (b : bexp) (C : cmd) (Q : frm L_Z) (z : ivar) (eta : state) (rho : state) (n : nat)
  (INPUT : read (observed (CWhile b C) Q) eta = read (observed (CWhile b C) Q) rho)
  (COUNT : eta z = Z.of_nat n)
  : holds eta (rank_formula b C Q z) <-> ~ ~ iteration_assertion b C (denote Q) n rho.
Proof.
  pose proof (observed_spec (CWhile b C) Q) as (NODUP & INCL & FV).
  unfold rank_formula. set (xs := observed (CWhile b C) Q) in *.
  set (vs := fresh (z :: xs) (List.length xs)).
  assert (V : List.length vs = List.length xs) by apply fresh_length.
  assert (PRESERVE : forall ns, read xs (write vs ns eta) = read xs rho).
  { intros ns. rewrite <- INPUT, read_agree. intros x IN. unfold vs. apply write_outside, fresh_outside. now right. }
  assert (GHOST : forall ns, write vs ns eta z = Z.of_nat n).
  { intros ns. rewrite <- COUNT. unfold vs. apply write_outside, fresh_outside. now left. }
  rewrite holds_exists_block. split.
  - intros SOME NO. apply SOME. intros (ns & LEN & BOTH).
    rewrite holds_con, run_count_frm_spec with (s := rho) (len := n) (INPUT := PRESERVE ns) (TIME := GHOST ns) in BOTH by easy.
    destruct BOTH as (RUN & POST). apply RUN. intros (tau & ITER & OUTPUT). apply NO.
    exists tau; [exact ITER | ]. symmetry in OUTPUT. rewrite rename_frm with (s := tau) in POST by assumption. exact POST.
  - intros NN NO. apply NN. intros [tau ITER POST]. apply NO.
    set (ns := read xs tau). exists ns. split.
    + unfold ns. rewrite read_length. symmetry. exact V.
    + assert (OUTPUT : read vs (write vs ns eta) = read xs tau).
      { unfold vs, ns. apply fresh_read. apply read_length. }
      rewrite holds_con, run_count_frm_spec with (s := rho) (len := n) (INPUT := PRESERVE ns) (TIME := GHOST ns) by easy.
      rewrite rename_frm with (s := tau) by assumption. split; [ | exact POST].
      intros BAD. apply BAD. rewrite OUTPUT. now exists tau.
Qed.

Corollary read_update_outside (xs : list ivar) (z : ivar) (k : Z) (rho : state)
  (FRESH : ~ List.In z xs)
  : read xs (update z k rho) = read xs rho.
Proof.
  rewrite read_agree. intros x IN. apply update_other. intros EQ. subst x. contradiction.
Qed.

Corollary rank_formula_at_spec (b : bexp) (C : cmd) (Q : frm L_Z) (z : ivar) (rho : state) (n : nat)
  (FRESH : ~ List.In z (observed (CWhile b C) Q))
  : holds rho (rank_at (rank_formula b C Q z) z n) <-> ~ ~ iteration_assertion b C (denote Q) n rho.
Proof.
  rewrite holds_rank_at. apply rank_formula_spec; [now apply read_update_outside | apply update_same].
Qed.

Definition rank_ghost (b : bexp) (C : cmd) (Q : frm L_Z) : ivar :=
  S (maxs (observed (CWhile b C) Q)).

Corollary rank_ghost_fresh (b : bexp) (C : cmd) (Q : frm L_Z)
  : ~ List.In (rank_ghost b C Q) (observed (CWhile b C) Q).
Proof.
  intros IN. apply in_maxs_ge in IN. unfold rank_ghost in IN. lia.
Qed.

Lemma rank_ghost_outside (b : bexp) (C : cmd) (Q : frm L_Z) (z : ivar)
  (FRESH : ~ List.In z (observed (CWhile b C) Q))
  : ~ List.In z (vars C) /\ ~ List.In z (fvs_frm (tr_bexp b)) /\ ~ List.In z (fvs_frm Q).
Proof.
  pose proof (observed_spec (CWhile b C) Q) as (_ & INCL & FV).
  simpl in INCL. obtain (GUARD & BODY) with INCL by List.incl_app_inv.
  splits; intros IN; apply FRESH; auto.
Qed.

(** The actual rank and its fresh variable are specified so the same
    construction can produce a canonical annotation in Type. *)
Theorem while_rank_available (P : frm L_Z) (b : bexp) (C : cmd) (Q : frm L_Z) (z : ivar)
  (VALID : NTotal P (CWhile b C) Q)
  (FRESH : ~ List.In z (observed (CWhile b C) Q))
  : let R := rank_formula b C Q z in (FolTheory.ofTheory T_Z ⊢ Imp_frm P (rank_entry R z)) /\ (FolTheory.ofTheory T_Z ⊢ Imp_frm (rank_at R z 0) (Neg_frm (tr_bexp b))) /\ (FolTheory.ofTheory T_Z ⊢ Imp_frm (rank_exit_pre R z b) Q) /\ NTotal (rank_step_pre R z b) C R.
Proof.
  obtain (FC & FB & FQ) with FRESH by rank_ghost_outside.
  obtain FW with FC by not_in_writes.
  cbn zeta. splits.
  - rewrite T_Z_proves_iff. intros rho PRE. unfold rank_entry. rewrite holds_exs.
    intros NO. apply VALID with (rho := rho); [exact PRE | ]. intros [tau RUN POST].
    obtain (n & ITER) with RUN by exec_loop_iterations. apply NO. exists (Z.of_nat n).
    rewrite holds_con, holds_nonnegative, update_same. split; [lia | ].
    rewrite <- holds_rank_at, rank_formula_at_spec by assumption. intros BAD. apply BAD. now exists tau.
  - rewrite T_Z_proves_iff. intros rho HR. rewrite holds_neg, holds_tr_bexp. intros GUARD.
    rewrite rank_formula_at_spec in HR by assumption. apply HR. intros INV.
    obtain EXIT with INV by iteration_assertion_zero. contradiction.
  - rewrite T_Z_proves_iff. intros rho PRE. unfold rank_exit_pre in PRE.
    rewrite !holds_con, holds_nonnegative, holds_neg, holds_tr_bexp in PRE.
    destruct PRE as (NONNEG & HR & EXIT). apply holds_stable. intros BAD.
    assert (COUNT : rho z = Z.of_nat (Z.to_nat (rho z))) by now symmetry; apply Z2Nat.id.
    rewrite rank_formula_spec with (rho := rho) (COUNT := COUNT) in HR by reflexivity.
    apply HR. intros ITER. apply BAD.
    exact (iteration_assertion_exit b C (denote Q) rho (ex_intro _ (Z.to_nat (rho z)) ITER) EXIT).
  - intros rho PRE NO. unfold rank_step_pre in PRE.
    rewrite !holds_con, holds_nonnegative, holds_tr_bexp in PRE.
    destruct PRE as (NONNEG & NEXT & GUARD).
    unfold rank_next in NEXT. rewrite holds_assign_subst in NEXT. simpl aeval in NEXT.
    set (n := Z.to_nat (rho z)).
    assert (COUNT : rho z = Z.of_nat n) by now unfold n; symmetry; apply Z2Nat.id.
    assert (COUNT' : update z (rho z + 1)%Z rho z = Z.of_nat (S n)).
    { rewrite update_same, Nat2Z.inj_succ. lia. }
    rewrite rank_formula_spec with (rho := rho) (COUNT := COUNT') in NEXT by now apply read_update_outside.
    apply NEXT. intros INV. obtain [sigma RUN REST] with INV by iteration_assertion_step.
    apply NO. exists sigma; [exact RUN | ].
    assert (FINALCOUNT : sigma z = Z.of_nat n) by now rewrite <- exec_frame with (RUN := RUN).
    change (holds sigma (rank_formula b C Q z)).
    rewrite rank_formula_spec with (rho := sigma) (COUNT := FINALCOUNT) by reflexivity. now intros BAD; apply BAD.
Qed.

Module TotalVC.

(** A sequence names its intermediate assertion. A loop annotates the
    iteration count by a formula R with a distinguished variable z. *)
Inductive tacmd : Type :=
  | TASeq (A : tacmd) (R : frm L_Z) (A' : tacmd)
  | TAAssign (x : ivar) (e : aexp)
  | TAIf (b : bexp) (A : tacmd) (A' : tacmd)
  | TAWhile (b : bexp) (R : frm L_Z) (z : ivar) (A : tacmd)
  | TASkip.

Fixpoint total_erase (A : tacmd) {struct A} : cmd :=
  match A with
  | TASeq A' _ A'' => CSeq (total_erase A') (total_erase A'')
  | TAAssign x e => CAssign x e
  | TAIf b A' A'' => CIf b (total_erase A') (total_erase A'')
  | TAWhile b _ _ A' => CWhile b (total_erase A')
  | TASkip => CSkip
  end.

(** Each stale ghost produces a closed false obligation. Entry may
    mention z since rank_entry binds its own occurrence of z. *)
Fixpoint total_vc (P : frm L_Z) (A : tacmd) (Q : frm L_Z) {struct A} : list (frm L_Z) :=
  match A with
  | TASeq A' R A'' => total_vc P A' R ++ total_vc R A'' Q
  | TAAssign x e => [Imp_frm P (assign_subst x e Q)]
  | TAIf b A' A'' => total_vc (Con_frm P (tr_bexp b)) A' Q ++ total_vc (Con_frm P (Neg_frm (tr_bexp b))) A'' Q
  | TAWhile b R z A' =>
    if in_dec ivar_hasEqDec z (observed (CWhile b (total_erase A')) Q) then
      [Bot_frm]
    else
      Imp_frm P (rank_entry R z) :: Imp_frm (rank_at R z 0) (Neg_frm (tr_bexp b)) :: Imp_frm (rank_exit_pre R z b) Q :: total_vc (rank_step_pre R z b) A' R
  | TASkip => [Imp_frm P Q]
  end.

Definition total_vc_ok (P : frm L_Z) (A : tacmd) (Q : frm L_Z) : Prop :=
  List.Forall (HilbertFol.proves (FolTheory.ofTheory T_Z)) (total_vc P A Q).

Definition total_vcgen (P : frm L_Z) (A : tacmd) (Q : frm L_Z) : frm L_Z :=
  foldCon (total_vc P A Q).

Corollary total_vc_provable_iff (P : frm L_Z) (A : tacmd) (Q : frm L_Z)
  : FolTheory.ofTheory T_Z ⊢ total_vcgen P A Q <-> total_vc_ok P A Q.
Proof.
  apply proves_foldCon_iff.
Qed.

Theorem total_vcgen_iff (P : frm L_Z) (A : tacmd) (Q : frm L_Z)
  : Unsat (Neg_frm (total_vcgen P A Q)) <-> total_vc_ok P A Q.
Proof.
  rewrite <- total_vc_provable_iff, T_Z_proves_iff. split.
  - intros UNSAT rho. apply holds_stable. exact (UNSAT rho).
  - intros ALL rho. rewrite holds_neg. now intros NO; apply NO, ALL.
Qed.

Lemma total_vc_while_iff (P : frm L_Z) (b : bexp) (R : frm L_Z) (z : ivar) (A : tacmd) (Q : frm L_Z)
  : total_vc_ok P (TAWhile b R z A) Q <-> ~ List.In z (observed (CWhile b (total_erase A)) Q) /\ (FolTheory.ofTheory T_Z ⊢ Imp_frm P (rank_entry R z)) /\ (FolTheory.ofTheory T_Z ⊢ Imp_frm (rank_at R z 0) (Neg_frm (tr_bexp b))) /\ (FolTheory.ofTheory T_Z ⊢ Imp_frm (rank_exit_pre R z b) Q) /\ total_vc_ok (rank_step_pre R z b) A R.
Proof.
  unfold total_vc_ok. simpl total_vc.
  destruct (in_dec ivar_hasEqDec z (observed (CWhile b (total_erase A)) Q)) as [IN | OUT].
  - split; [ | tauto]. intros OK. rewrite List.Forall_cons_iff in OK. destruct OK as (BOT & _).
    rewrite T_Z_proves_iff in BOT. exfalso. rewrite <- holds_bot_false with (rho := fun _ => 0%Z). apply BOT.
  - rewrite !List.Forall_cons_iff. tauto.
Qed.

Theorem total_vc_derivable (P : frm L_Z) (A : tacmd) (Q : frm L_Z)
  (OK : total_vc_ok P A Q)
  : fhoare P (total_erase A) Q.
Proof.
  revert P Q OK. induction A; intros P Q OK; simpl total_erase.
  - unfold total_vc_ok in OK. simpl total_vc in OK. rewrite List.Forall_app in OK. destruct OK as (FIRST & SECOND).
    apply FHSeq with (R := R); auto.
  - inv OK. eapply FHConsequence with (P' := assign_subst x e Q) (Q' := Q); [eassumption | apply FHAssign | ].
    rewrite T_Z_proves_iff. intros rho. rewrite holds_imp. auto.
  - unfold total_vc_ok in OK. simpl total_vc in OK. rewrite List.Forall_app in OK. destruct OK as (YES & NO).
    apply FHIf; auto.
  - rewrite total_vc_while_iff in OK. destruct OK as (FRESH & ENTRY & ZERO & EXIT & BODY).
    obtain (FC & FB & FQ) with FRESH by rank_ghost_outside.
    apply FHWhile with (R := R) (z := z); [exact FC | exact FB | exact FQ | exact ENTRY | exact ZERO | exact EXIT | now apply IHA].
  - inv OK. eapply FHConsequence with (P' := Q) (Q' := Q); [eassumption | apply FHSkip | ].
    rewrite T_Z_proves_iff. intros rho. rewrite holds_imp. auto.
Qed.

Corollary total_vc_sound (P : frm L_Z) (A : tacmd) (Q : frm L_Z)
  (OK : total_vc_ok P A Q)
  : NTotal P (total_erase A) Q.
Proof.
  now apply fhoare_nn_sound, total_vc_derivable.
Qed.

Corollary total_vc_sound_under_stability (P : frm L_Z) (A : tacmd) (Q : frm L_Z)
  (TS : TerminationStable)
  (OK : total_vc_ok P A Q)
  : Total P (total_erase A) Q.
Proof.
  apply fhoare_sound_under_stability; [exact TS | now apply total_vc_derivable].
Qed.

Fixpoint total_annotate (C : cmd) (Q : frm L_Z) {struct C} : tacmd :=
  match C with
  | CSeq C' C'' =>
    let R := twp_nn_frm C'' Q in
    TASeq (total_annotate C' R) R (total_annotate C'' Q)
  | CAssign x e => TAAssign x e
  | CIf b C' C'' => TAIf b (total_annotate C' Q) (total_annotate C'' Q)
  | CWhile b C' =>
    let z := rank_ghost b C' Q in
    let R := rank_formula b C' Q z in
    TAWhile b R z (total_annotate C' R)
  | CSkip => TASkip
  end.

Corollary total_erase_annotate (C : cmd) (Q : frm L_Z)
  : total_erase (total_annotate C Q) = C.
Proof.
  revert Q. induction C; intros Q; simpl; congruence.
Qed.

Theorem total_vc_complete (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (VALID : NTotal P C Q)
  : total_vc_ok P (total_annotate C Q) Q.
Proof.
  revert P Q VALID. induction C as [C IH C' IH' | x e | b C IH C' IH' | b C IH | ]; intros P Q VALID.
  - unfold total_vc_ok. simpl total_annotate. simpl total_vc. rewrite List.Forall_app. split.
    + apply IH. intros rho PRE NO. apply VALID with (rho := rho); [exact PRE | ].
      intros [tau RUN POST]. inv RUN. apply NO. exists sigma; [assumption | ].
      change (holds sigma (twp_nn_frm C' Q)). rewrite twp_nn_frm_double_negated_total.
      intros NEG. apply NEG. now exists tau.
    + apply IH'. intros rho PRE. now rewrite <- twp_nn_frm_double_negated_total.
  - econs; [ | econs]. rewrite T_Z_proves_iff. intros rho PRE. rewrite holds_assign_subst.
    obtain PART with VALID by NTotal_Wp. eapply hoare_sound; [exact PART | econs | exact PRE].
  - unfold total_vc_ok. simpl total_annotate. simpl total_vc. rewrite List.Forall_app. split.
    + apply IH. intros rho PRE NO. rewrite holds_con, holds_tr_bexp in PRE. destruct PRE as (HP & GUARD).
      apply VALID with (rho := rho); [exact HP | ]. intros [sigma RUN POST]. inv RUN; [ | contradiction].
      apply NO. now exists sigma.
    + apply IH'. intros rho PRE NO. rewrite holds_con, holds_neg, holds_tr_bexp in PRE. destruct PRE as (HP & GUARD).
      apply VALID with (rho := rho); [exact HP | ]. intros [sigma RUN POST]. inv RUN; [contradiction | ].
      apply NO. now exists sigma.
  - simpl total_annotate. rewrite total_vc_while_iff, total_erase_annotate.
    pose proof (rank_ghost_fresh b C Q) as FRESH.
    obtain (ENTRY & ZERO & EXIT & BODY) with VALID FRESH by while_rank_available.
    splits; [exact FRESH | exact ENTRY | exact ZERO | exact EXIT | now apply IH].
  - econs; [ | econs]. rewrite T_Z_proves_iff. intros rho PRE.
    obtain PART with VALID by NTotal_Wp. eapply hoare_sound; [exact PART | econs | exact PRE].
Qed.

Theorem total_annotate_spec (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : FolTheory.ofTheory T_Z ⊢ total_vcgen P (total_annotate C Q) Q <-> NTotal P C Q.
Proof.
  rewrite total_vc_provable_iff. split; [ | apply total_vc_complete].
  intros OK. obtain VALID with OK by total_vc_sound. now rewrite total_erase_annotate in VALID.
Qed.

End TotalVC.

Import TotalVC.

Theorem fhoare_nn_complete (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (VALID : NTotal P C Q)
  : fhoare P C Q.
Proof.
  obtain OK with VALID by total_vc_complete. obtain DER with OK by total_vc_derivable.
  now rewrite total_erase_annotate in DER.
Qed.

Corollary fhoare_nn_iff (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : fhoare P C Q <-> NTotal P C Q.
Proof.
  split; [apply fhoare_nn_sound | apply fhoare_nn_complete].
Qed.

Corollary fhoare_total_complete (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (VALID : Total P C Q)
  : fhoare P C Q.
Proof.
  apply fhoare_nn_complete. intros rho PRE NO. apply NO. now apply VALID.
Qed.

Corollary fhoare_total_iff (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (TS : TerminationStable)
  : fhoare P C Q <-> Total P C Q.
Proof.
  split; [now apply fhoare_sound_under_stability | apply fhoare_total_complete].
Qed.

Theorem positive_soundness_iff_termination_stability
  : (forall P, forall C, forall Q, fhoare P C Q -> Total P C Q) <-> TerminationStable.
Proof.
  split.
  - intros SOUND C rho NN.
    assert (DER : fhoare (term_nn_frm C) C (Neg_frm Bot_frm)).
    { apply fhoare_nn_complete. intros s PRE NO. rewrite term_nn_frm_spec in PRE.
      apply PRE. intros [sigma RUN]. apply NO. exists sigma; [exact RUN | ].
      change (holds sigma (Neg_frm Bot_frm)). rewrite holds_neg, holds_bot_false. tauto.
    }
    assert (PRE : holds rho (term_nn_frm C)) by now rewrite term_nn_frm_spec.
    obtain [sigma RUN POST] with DER PRE by SOUND. now exists sigma.
  - intros TS P C Q DER. now apply fhoare_sound_under_stability.
Qed.

End TotalRankEncoding.

Import TotalRankEncoding.
Import TotalRankEncoding.TotalVC.

Module TotalIntegration.

Variant certified_hoare (P : frm L_Z) (C : cmd) (Q : frm L_Z) : Prop :=
  | certified_hoare_intro
    (PART : hoare P C Q)
    (TERM : total_hoare (denote P) C (fun _ => True))
    : certified_hoare P C Q.

Theorem certified_hoare_iff_total (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : certified_hoare P C Q <-> Total P C Q.
Proof.
  rewrite total_iff_partial_and_termination. split.
  - intros [PART TERM]. split; [exact PART | ]. intros rho PRE.
    obtain [sigma RUN _] with TERM PRE by total_hoare_sound. now exists sigma.
  - intros (PART & TERM). econs; [exact PART | ]. apply total_hoare_complete. intros rho PRE.
    obtain [sigma RUN] with PRE by TERM. exists sigma; [exact RUN | exact I].
Qed.

Theorem NTotal_iff_arithmetic (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : NTotal P C Q <-> FolTheory.ofTheory T_Z ⊢ Imp_frm P (twp_nn_frm C Q).
Proof.
  rewrite T_Z_proves_iff. split; intros H rho.
  - rewrite holds_imp, twp_nn_frm_double_negated_total. apply H.
  - rewrite <- twp_nn_frm_double_negated_total. apply H.
Qed.

Corollary total_vc_certified (P : frm L_Z) (A : tacmd) (Q : frm L_Z)
  (OK : total_vc_ok P A Q)
  (TERM : total_hoare (denote P) (total_erase A) (fun _ => True))
  : certified_hoare P (total_erase A) Q.
Proof.
  econs; [now apply NTotal_Wp, total_vc_sound | exact TERM].
Qed.

Theorem certified_vc_iff_total (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : (FolTheory.ofTheory T_Z ⊢ total_vcgen P (total_annotate C Q) Q) /\ total_hoare (denote P) C (fun _ => True) <-> Total P C Q.
Proof.
  rewrite total_annotate_spec. split.
  - intros (VALID & TERM). rewrite <- certified_hoare_iff_total. econs; [now apply NTotal_Wp | exact TERM].
  - intros TOTAL. split; [now apply fhoare_nn_sound, fhoare_total_complete | ].
    rewrite <- certified_hoare_iff_total in TOTAL. now destruct TOTAL.
Qed.

Theorem total_vc_positive_soundness_iff_stability
  : (forall P, forall A, forall Q, total_vc_ok P A Q -> Total P (total_erase A) Q) <-> TerminationStable.
Proof.
  split.
  - intros SOUND. rewrite <- positive_soundness_iff_termination_stability. intros P C Q DER.
    obtain VALID with DER by fhoare_nn_sound. obtain OK with VALID by total_vc_complete.
    obtain TOTAL with OK by SOUND. now rewrite total_erase_annotate in TOTAL.
  - intros TS P A Q OK. now apply total_vc_sound_under_stability.
Qed.

Theorem fhoare_iff_exists_total_annotation (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : fhoare P C Q <-> exists A, total_erase A = C /\ Unsat (Neg_frm (total_vcgen P A Q)).
Proof.
  split.
  - intros DER. exists (total_annotate C Q). split; [apply total_erase_annotate | ].
    rewrite total_vcgen_iff. now apply total_vc_complete, fhoare_nn_sound.
  - intros (A & <- & PROVED). rewrite total_vcgen_iff in PROVED. now apply total_vc_derivable.
Qed.

End TotalIntegration.

Import TotalIntegration.

Module SmallLangTotalResults.

Corollary arithmetic_hoare_iff_obligation (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  : fhoare P C Q <-> FolTheory.ofTheory T_Z ⊢ Imp_frm P (twp_nn_frm C Q).
Proof.
  rewrite fhoare_nn_iff. apply NTotal_iff_arithmetic.
Qed.

Corollary arithmetic_hoare_iff_total_with_Markov (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (MP : MarkovBool)
  : fhoare P C Q <-> Total P C Q.
Proof.
  apply fhoare_total_iff. now apply Markov_implies_TerminationStable.
Qed.

Corollary arithmetic_vc_iff_total (P : frm L_Z) (C : cmd) (Q : frm L_Z)
  (TS : TerminationStable)
  : FolTheory.ofTheory T_Z ⊢ total_vcgen P (total_annotate C Q) Q <-> Total P C Q.
Proof.
  rewrite total_annotate_spec, <- fhoare_nn_iff. now apply fhoare_total_iff.
Qed.

Definition arithmetic_execution_witness (P : frm L_Z) (C : cmd) (Q : frm L_Z) (rho : state) (TS : TerminationStable) (DER : fhoare P C Q) : holds rho P -> {sigma : state | exec C rho sigma /\ holds sigma Q} :=
  total_has_execution_witness P C Q rho (fhoare_sound_under_stability P C Q TS DER).

Definition certified_execution_witness (P : frm L_Z) (C : cmd) (Q : frm L_Z) (rho : state) (CERT : certified_hoare P C Q) : holds rho P -> {sigma : state | exec C rho sigma /\ holds sigma Q} :=
  total_has_execution_witness P C Q rho (proj1 (certified_hoare_iff_total P C Q) CERT).

End SmallLangTotalResults.
