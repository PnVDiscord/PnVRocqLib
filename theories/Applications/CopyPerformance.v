Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.STLC.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUSolver.
Require Import PnV.System.Copy.
Require Import PnV.System.CopySolver.
Require Import PnV.Applications.CopyExamples.

Import ListNotations.
Import ChurchStyleStlc1.

Module CopyPerformance.

(** The input has 4n+1 nodes. The expected answer is checked, not just success. *)
Fixpoint chain (n : nat) : trm CopyExamples.L_E :=
  match n with
  | O => Var_trm CopyExamples.y
  | S n' => CopyExamples.app (Var_trm CopyExamples.y) (chain n')
  end.

Definition copy_chain (n : nat) : option (HOPUSessionCore.session (L := CopyExamples.L_tm)) :=
  CopySolver.copy_run_infer (L := CopyExamples.L_tm) [(CopyExamples.y, CopyExamples.tm)] (Copy.identity_assumptions [CopyExamples.y]) (chain n) (CopySolver.occurrence CopyExamples.P_y [(CopyExamples.y, CopyExamples.tm)]).

Definition check_chain (n : nat) : bool :=
  CopyExamples.answer_equalb [(CopyExamples.y, CopyExamples.tm)] CopyExamples.P_y (chain n) (copy_chain n).

Example chain_eight
  : check_chain 8 = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example chain_sixteen
  : check_chain 16 = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example chain_thirty_two
  : check_chain 32 = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example chain_sixty_four
  : check_chain 64 = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** The timeout guards this regression test, not the solver's termination. *)
Example chain_one_hundred_twenty_eight
  : check_chain 128 = true.
Proof.
  timeout 10 vm_compute. reflexivity.
Qed.

(** Each binder is used, and successive binders shadow the same input name.
    Copy introduces distinct eigenvariables while preserving the free y. *)
Fixpoint binders (n : nat) : trm CopyExamples.L_E :=
  match n with
  | O => Var_trm CopyExamples.y
  | S n' => CopyExamples.abs CopyExamples.z (CopyExamples.app (Var_trm CopyExamples.z) (binders n'))
  end.

Definition check_binders (n : nat) : bool :=
  CopyExamples.answer_equalb [(CopyExamples.y, CopyExamples.tm)] CopyExamples.P_y (binders n) (CopySolver.copy_run_infer (L := CopyExamples.L_tm) [(CopyExamples.y, CopyExamples.tm)] (Copy.identity_assumptions [CopyExamples.y]) (binders n) (CopySolver.occurrence CopyExamples.P_y [(CopyExamples.y, CopyExamples.tm)])).

Example binders_eight
  : check_binders 8 = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example binders_sixteen
  : check_binders 16 = true.
Proof.
  vm_compute. reflexivity.
Qed.

End CopyPerformance.
