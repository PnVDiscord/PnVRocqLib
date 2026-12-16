Require Import PnV.Prelude.Prelude.
Require Import PnV.Data.ITree.
Require Import PnV.System.BasicITreeTh.

Module SetoidExamples.

Section CALL_RELATIONS.

Context {A : Type} {B : Type} {S : isSetoid B} (f : A -> B) (o : option A) (o' : option A).

Example call_uses_setoid
  : (f .@ o == f .@ o') = option_eqProp (@eqProp B S) (option_map f o) (option_map f o').
Proof.
  reflexivity.
Qed.

Example call_agrees_with_map
  : (f .@ o == f .@ o') = (option_map f o == option_map f o').
Proof.
  reflexivity.
Qed.

Example call_uses_eq_lift
  : (f .@ o ≈ f .@ o') = option_eqProp (@eq B) (option_map f o) (option_map f o').
Proof.
  reflexivity.
Qed.

Example call_agrees_with_fmap
  : f .@ o = fmap f o.
Proof.
  reflexivity.
Qed.

End CALL_RELATIONS.

Example option_lift_eq {A : Type} (o : option A) (o' : option A)
  : o ≈ o' <-> o = o'.
Proof.
  exact (option_eqProp_iff_eq o o').
Qed.

Section MONAD_LAWS.

Context {M : Type -> Type} {SETOID1 : isSetoid1 M} {MONAD : isMonad M} {LAWS : MonadLaws M}.
Context {A : Type} {A' : Type} (m : M A) (m' : M A) (k : A -> M A').

Example bind_rewrite
  (EQ : m ≈ m')
  : bind m k ≈ bind m' k.
Proof.
  now rewrite EQ.
Qed.

Example bind_pure_rewrite (x : A)
  : bind (bind (pure x) k) pure ≈ k x.
Proof.
  now rewrite bind_pure_l, bind_pure_r.
Qed.

End MONAD_LAWS.

Section COARSE.

#[local, program]
Instance coarse_bool_isSetoid : isSetoid bool :=
  { eqProp _ _ := True }.
Next Obligation.
  split; ii; exact I.
Qed.

Example some_coarse
  : Some true == Some false.
Proof.
  econs. exact I.
Qed.

Example some_distinct
  : ~ (Some true ≈ Some false).
Proof.
  intros H. change (option_eqProp (@eq bool) (Some true) (Some false)) in H.
  rewrite option_eqProp_iff_eq in H. discriminate.
Qed.

Definition _k (b : bool) : option unit :=
  if b then Some tt else None.

Example bind_separates
  : ~ (bind (Some true) _k == bind (Some false) _k).
Proof.
  intros H. change (option_eqProp (fun _ : unit => fun _ : unit => True) (Some tt) None) in H.
  inv H.
Qed.

End COARSE.

Section TAU.

Context {E : Type@{U_discourse} -> Type@{U_discourse}} {R : Type@{U_discourse}} (r : R).

Example lifted_itree_uses_eutt (t : itree E R) (t' : itree E R)
  : (t ≈ t') = (t ≈ₜ t').
Proof.
  reflexivity.
Qed.

Example tau_weak
  : Tau (Ret r) ≈ₜ (Ret r : itree E R).
Proof.
  exact (EQIT.Tau_t_eutt_t_intro (Ret r)).
Qed.

Example tau_strong
  : ~ (Tau (Ret r) ≈ᵇ (Ret r : itree E R)).
Proof.
  intros H. exact (proj2 (@ItreeBisimulation.eqITree_code_iff E R mkSetoid_from_eq (Tau (Ret r)) (Ret r)) H).
Qed.

End TAU.

End SetoidExamples.
