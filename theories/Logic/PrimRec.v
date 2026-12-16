(** The section PRIMITIVE_RECURSION is adapted from primRec.v of goedel, the
    development of Russell O'Connor (https://github.com/rocq-community/goedel),
    which is distributed under the following license.

    MIT License

    Copyright (c) 2007-present Russell O'Connor

    Permission is hereby granted, free of charge, to any person obtaining a copy
    of this software and associated documentation files (the "Software"), to deal
    in the Software without restriction, including without limitation the rights
    to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
    copies of the Software, and to permit persons to whom the Software is
    furnished to do so, subject to the following conditions:

    The above copyright notice and this permission notice shall be included in all
    copies or substantial portions of the Software.

    THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
    AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
    LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
    OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
    SOFTWARE. *)

Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.

Section PRIMITIVE_RECURSION. (* Reference: "https://github.com/princeton-vl/CoqGym/blob/master/coq_projects/goedel/primRec.v" *)

#[local] Open Scope program_scope.

Let arity : Set :=
  nat.

Fixpoint naryFun (n : arity) : Set :=
  match n with
  | O => nat
  | S n' => nat -> naryFun n'
  end.

Fixpoint naryRel (n : arity) : Type :=
  match n with
  | O => Prop
  | S n' => nat -> naryRel n'
  end.

Fixpoint eval_vec {n : arity} (xs : Vector.t nat n) : naryFun n -> nat :=
  match xs with
  | VNil => id
  | VCons n' x xs' => fun f => eval_vec xs' (f x)
  end.

Fixpoint eval_const {n : arity} (m : nat) : naryFun n :=
  match n with
  | O => m
  | S n' => const (eval_const m)
  end.

Fixpoint eval_proj {n : arity} (i : Fin.t n) : naryFun n :=
  match i with
  | FZ => eval_const
  | FS i' => const (eval_proj i')
  end.

Lemma eval_proj_spec (n : arity) (i : Fin.t n) (xs : Vector.t nat n)
  : eval_vec xs (eval_proj i) = xs !! i.
Proof.
  revert i. induction xs as [ | n x xs IH]; simpl.
  - Fin.case0.
  - Fin.caseS i.
    + simpl. clear IH. revert x xs. induction n as [ | n IH]; simpl.
      * intros x. introVNil. reflexivity.
      * intros x. introVCons x' xs'. simpl. unfold const. eapply IH.
    + eapply IH.
Qed.

Fixpoint eval_vec_1 {n : arity} {m : arity} (x : nat) (xs : Vector.t (naryFun (S n)) m) : Vector.t (naryFun n) m :=
  match xs with
  | VNil => VNil
  | VCons m' f xs' => VCons m' (f x) (eval_vec_1 x xs')
  end.

Fixpoint eval_compose {n : arity} {m : arity} : Vector.t (naryFun n) m -> naryFun m -> naryFun n :=
  match n with
  | O => eval_vec
  | S n' => fun xs => fun f => fun x => eval_compose (eval_vec_1 x xs) f
  end.

Lemma eval_compose_spec (n : arity) (m : arity) (gs : Vector.t (naryFun n) m) (h : naryFun m) (xs : Vector.t nat n) (ys : Vector.t nat m) (z : nat)
  (gs_spec : V.map (eval_vec xs) gs = ys)
  (h_spec : eval_vec ys h = z)
  : eval_vec xs (eval_compose gs h) = z.
Proof.
  revert m gs h xs ys z gs_spec h_spec. induction n as [ | n IH]; simpl.
  - intros m gs h. introVNil. simpl. i.
    assert (claim1 : ys = gs).
    { rewrite <- gs_spec. clear ys z h gs_spec h_spec. induction gs as [ | n g gs IH]; simpl; trivial; f_equal; eauto. }
    subst gs. clear gs_spec. exact h_spec.
  - intros m gs h. introVCons x xs. simpl. i.
    assert (claim2 : V.map (eval_vec xs) (eval_vec_1 x gs) = ys).
    { rewrite <- gs_spec. clear ys gs_spec h_spec. clear z h IH. revert x xs. induction gs as [ | m g gs IH]; simpl.
      - reflexivity.
      - intros x xs. f_equal. eapply IH.
    }
    pose proof (claim3 := IH m (eval_vec_1 x gs) h xs ys z claim2 h_spec). congruence.
Qed.

Fixpoint eval_compose_2 {n : arity} : naryFun n -> naryFun (S n) -> naryFun n :=
  match n with
  | O => fun x => fun f => f x
  | S n' => fun f => fun g => fun a => eval_compose_2 (f a) (fun x => g x a)
  end.

Lemma eval_compose_2_spec (n : arity) (g : naryFun n) (h : naryFun (S n)) (xs : Vector.t nat n) (a : nat) (z : nat)
  (g_spec : eval_vec xs g = a)
  (h_spec : eval_vec (a :: xs) h = z)
  : eval_vec xs (eval_compose_2 g h) = z.
Proof.
  revert g h xs a z g_spec h_spec. induction n as [ | n IH]; simpl.
  - intros g h. introVNil. simpl. i. cbv in *. congruence.
  - intros g h. introVCons x xs. simpl. i.
    exact (IH (g x) (fun a => h a x) xs a z g_spec h_spec).
Qed.

Fixpoint eval_primRec {n : arity} (g : naryFun n) (h : naryFun (S (S n))) (a : nat) : naryFun n :=
  match a with
  | O => g
  | S a' => eval_compose_2 (eval_primRec g h a') (h a')
  end.

Inductive PrimRec : arity -> Set :=
  | PR_succ : PrimRec 1
  | PR_zero : PrimRec 0
  | PR_proj (n : arity) (i : Fin.t n) : PrimRec n
  | PR_compose (n : arity) (m : arity) (g : PrimRecs n m) (h : PrimRec m) : PrimRec n
  | PR_primRec (n : arity) (g : PrimRec n) (h : PrimRec (S (S n))) : PrimRec (S n)
with PrimRecs : arity -> arity -> Set :=
  | PRs_nil (n : arity) : PrimRecs n 0
  | PRs_cons (n : arity) (m : arity) (f : PrimRec n) (fs : PrimRecs n m) : PrimRecs n (S m).

Lemma PrimRecs_case0 {x : nat} (phi : PrimRecs x O -> Type)
  (phi_nil : phi (PRs_nil x))
  : forall fs, phi fs.
Proof.
  intros fs. revert phi phi_nil.
  exact (
    match fs as fs in PrimRecs x n return (match n as m return PrimRecs x m -> Type with O => fun fs => forall phi : PrimRecs x O -> Type, phi (PRs_nil x) -> phi fs | S n' => fun _ => unit end) fs with
    | PRs_nil x => fun phi : PrimRecs x O -> Type => fun phi_nil : phi (PRs_nil x) => phi_nil
    | PRs_cons _ _ _ _ => tt
    end
  ).
Defined.

Lemma PrimRecs_caseS {x : nat} {n' : nat} (phi : PrimRecs x (S n') -> Type)
  (phi_cons : forall f', forall fs', phi (PRs_cons x n' f' fs'))
  : forall fs, phi fs.
Proof.
  intros fs. revert phi phi_cons.
  exact (
    match fs as fs in PrimRecs x n return (match n as m return PrimRecs x m -> Type with O => fun _ => unit | S n' => fun fs => forall phi : PrimRecs x (S n') -> Type, (forall f' : PrimRec x, forall fs' : PrimRecs x n', phi (PRs_cons x n' f' fs')) -> phi fs end) fs with 
    | PRs_nil x => tt
    | PRs_cons x n' f' fs' => fun phi : PrimRecs x (S n') -> Type => fun phi_cons : forall f' : PrimRec x, forall fs' : PrimRecs x n', phi (PRs_cons x n' f' fs') => phi_cons f' fs'
    end
  ).
Defined.

Fixpoint runPrimRec {n : arity} (f : PrimRec n) {struct f} : naryFun n :=
  match f with
  | PR_succ => S
  | PR_zero => O
  | PR_proj n i => eval_proj (n := n) i
  | PR_compose n m g h => eval_compose (n := n) (m := m) (runPrimRecs g) (runPrimRec h)
  | PR_primRec n g h => eval_primRec (n := n) (runPrimRec g) (runPrimRec h)
  end
with runPrimRecs {n : arity} {m : arity} (fs : PrimRecs n m) {struct fs} : Vector.t (naryFun n) m :=
  match fs with
  | PRs_nil n' => VNil
  | PRs_cons n' m' f fs' => VCons m' (runPrimRec f) (runPrimRecs fs')
  end.

Lemma runPrimRec_unfold (n : arity) (f : PrimRec n) :
  runPrimRec f =
  match f with
  | PR_succ => S
  | PR_zero => O
  | PR_proj n i => eval_proj i
  | PR_compose n m g h => eval_compose (runPrimRecs g) (runPrimRec h)
  | PR_primRec n g h => eval_primRec (runPrimRec g) (runPrimRec h)
  end.
Proof.
  destruct f; reflexivity.
Defined.

Lemma runPrimRecs_unfold (n : arity) (m : arity) (fs : PrimRecs n m) :
  runPrimRecs fs =
  match fs with
  | PRs_nil n' => VNil
  | PRs_cons n' m' f fs' => VCons m' (runPrimRec f) (runPrimRecs fs')
  end.
Proof.
  destruct fs; reflexivity.
Defined.

#[local] Close Scope list_scope.
#[local] Open Scope vec_scope.

#[local] Notation " [ ] " := (VNil).
#[local] Notation " x :: xs " := (VCons _ x xs).
#[local] Notation " [ x ] " := (VCons _ x VNil).

Inductive PrimRecSpec : forall n : arity, PrimRec n -> Vector.t nat n -> nat -> Prop :=
  | PR_succ_spec x
    : PrimRecSpec 1 (PR_succ) [x] (S x)
  | PR_zero_spec
    : PrimRecSpec 0 (PR_zero) [] (O)
  | PR_proj_spec n xs i
    : PrimRecSpec n (PR_proj n i) xs (xs !! i)
  | PR_compose_spec n m g h xs ys z
    (g_spec : PrimRecsSpec n m g xs ys)
    (h_spec : PrimRecSpec m h ys z)
    : PrimRecSpec n (PR_compose n m g h) xs z
  | PR_primRec_spec_O n g h xs z
    (g_spec : PrimRecSpec n g xs z)
    : PrimRecSpec (S n) (PR_primRec n g h) (O :: xs) z
  | PR_primRec_spec_S n g h xs z a accum
    (ACC : PrimRecSpec (S n) (PR_primRec n g h) (a :: xs) accum)
    (h_spec : PrimRecSpec (S (S n)) h (a :: accum :: xs) z)
    : PrimRecSpec (S n) (PR_primRec n g h) (S a :: xs) z
with PrimRecsSpec : forall n : arity, forall m : arity, PrimRecs n m -> Vector.t nat n -> Vector.t nat m -> Prop :=
  | PRs_nil_spec n xs
    : PrimRecsSpec n (O) (PRs_nil n) xs []
  | PRs_cons_spec n m xs y ys f fs
    (f_spec : PrimRecSpec n f xs y)
    (fs_spec : PrimRecsSpec n m fs xs ys)
    : PrimRecsSpec n (S m) (PRs_cons n m f fs) xs (y :: ys).

Fixpoint PrimRecGraph {n : arity} (f : PrimRec n) : Vector.t nat n -> nat -> Prop :=
  match f with
  | PR_succ => fun xs => fun z => S (V.head xs) = z
  | PR_zero => fun xs => fun z => O = z
  | PR_proj n i => fun xs => fun z => xs !! i = z
  | PR_compose n m g h => fun xs => fun z => exists ys, PrimRecsGraph g xs ys /\ PrimRecGraph h ys z
  | PR_primRec n g h => fun xs => nat_rect _ (PrimRecGraph g (V.tail xs)) (fun a => fun ACC => fun z => exists y, ACC y /\ PrimRecGraph h (a :: y :: V.tail xs) z) (V.head xs)
  end
with PrimRecsGraph {n : arity} {m : arity} (fs : PrimRecs n m) : Vector.t nat n -> Vector.t nat m -> Prop :=
  match fs with
  | PRs_nil n => fun xs => fun z => [] = z
  | PRs_cons n m f fs => fun xs => fun z => exists y, exists ys, PrimRecGraph f xs y /\ PrimRecsGraph fs xs ys /\ y :: ys = z
  end.

Fixpoint PrimRecGraph_sound (n : arity) (f : PrimRec n) {struct f}
  : forall xs, forall z, PrimRecGraph f xs z -> PrimRecSpec n f xs z
with PrimRecsGraph_sound (n : arity) (m : arity) (fs : PrimRecs n m) {struct fs}
  : forall xs, forall z, PrimRecsGraph fs xs z -> PrimRecsSpec n m fs xs z.
Proof.
  - destruct f; intros xs z CALL.
    + r in CALL. subst z. revert xs. introVCons x xs. revert xs. introVNil. cbv. econs 1.
    + r in CALL. subst z. revert xs. introVNil. econs 2.
    + r in CALL. subst z. econs 3.
    + simpl in CALL. destruct CALL as (ys&CALLs&CALL). econs 4.
      * eapply PrimRecsGraph_sound. exact CALLs.
      * eapply PrimRecGraph_sound. exact CALL.
    + simpl in CALL. revert xs CALL. introVCons a xs. revert z xs. induction a as [ | a ACC]; i.
      * simpl in CALL. unfold V.tail in CALL. simpl in CALL. econs 5.
        eapply PrimRecGraph_sound. exact CALL.
      * simpl in CALL. destruct CALL as [y [CALL IH]]. unfold V.tail in CALL. simpl in CALL. unfold V.tail in IH. simpl in IH. econs 6.
        { eapply ACC with (z := y). exact CALL. }
        { eapply PrimRecGraph_sound. exact IH. }
  - destruct fs; intros xs z CALL.
    + simpl in CALL. subst z. econs 1.
    + simpl in CALL. destruct CALL as [y [ys [CALL [CALLs ?]]]]. subst z. econs 2.
      * eapply PrimRecGraph_sound. exact CALL.
      * eapply PrimRecsGraph_sound. exact CALLs.
Qed.

Fixpoint PrimRecGraph_complete (n : arity) (f : PrimRec n) (xs : Vector.t nat n) (z : nat) (SPEC : PrimRecSpec n f xs z) {struct SPEC}
  : PrimRecGraph f xs z
with PrimRecsGraph_complete (n : arity) (m : arity) (fs : PrimRecs n m) (xs : Vector.t nat n) (z : Vector.t nat m) (SPEC : PrimRecsSpec n m fs xs z) {struct SPEC}
  : PrimRecsGraph fs xs z.
Proof.
  - destruct SPEC; simpl.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exists ys. split.
      * eapply PrimRecsGraph_complete. exact g_spec.
      * eapply PrimRecGraph_complete. exact SPEC.
    + eapply PrimRecGraph_complete. exact SPEC.
    + exists accum. unfold V.tail. simpl. split.
      * apply PrimRecGraph_complete in SPEC1. exact SPEC1.
      * apply PrimRecGraph_complete in SPEC2. exact SPEC2.
  - destruct SPEC; simpl.
    + reflexivity.
    + exists y, ys. split. 
      * eapply PrimRecGraph_complete. exact f_spec.
      * split.
        { eapply PrimRecsGraph_complete. exact SPEC. }
        { reflexivity. }
Qed.

Theorem PrimRecGraph_correct (n : arity) (f : PrimRec n) (xs : Vector.t nat n) (z : nat)
  : PrimRecGraph f xs z <-> PrimRecSpec n f xs z.
Proof.
  pose proof (FST := @PrimRecGraph_complete). pose proof (SND := @PrimRecGraph_sound). now firstorder.
Qed.

Theorem PrimRecsGraph_correct (n : arity) (m : arity) (f : PrimRecs n m) (xs : Vector.t nat n) (z : Vector.t nat m)
  : PrimRecsGraph f xs z <-> PrimRecsSpec n m f xs z.
Proof.
  pose proof (FST := @PrimRecsGraph_complete). pose proof (SND := @PrimRecsGraph_sound). now firstorder.
Qed.

Fixpoint PrimRecSpec_sound (n : arity) (f : PrimRec n) (xs : Vector.t nat n) (z : nat) (SPEC : PrimRecSpec n f xs z) {struct SPEC}
  : eval_vec xs (runPrimRec f) = z
with PrimRecsSpec_sound (n : arity) (m : arity) (fs : PrimRecs n m) (xs : Vector.t nat n) (z : Vector.t nat m) (SPEC : PrimRecsSpec n m fs xs z) {struct SPEC}
  : V.map (eval_vec xs) (runPrimRecs fs) = z.
Proof.
  - destruct SPEC.
    + reflexivity.
    + reflexivity.
    + eapply eval_proj_spec.
    + simpl. eapply eval_compose_spec.
      * eapply PrimRecsSpec_sound. exact g_spec.
      * eapply PrimRecSpec_sound. exact SPEC.
    + simpl. eapply PrimRecSpec_sound. exact SPEC.
    + simpl. eapply eval_compose_2_spec.
      * apply PrimRecSpec_sound in SPEC1. simpl in SPEC1. exact SPEC1.
      * apply PrimRecSpec_sound in SPEC2. simpl in SPEC2. simpl. exact SPEC2.
  - destruct SPEC.
    + reflexivity.
    + simpl. eapply f_equal2.
      * eapply PrimRecSpec_sound. exact f_spec.
      * eapply PrimRecsSpec_sound. exact SPEC.
Qed.

Fixpoint PrimRecSpec_complete (n : arity) (f : PrimRec n) {struct f}
  : forall xs, PrimRecSpec n f xs (eval_vec xs (runPrimRec f))
with PrimRecsSpec_complete (n : arity) (m : arity) (fs : PrimRecs n m) {struct fs}
  : forall xs, PrimRecsSpec n m fs xs (V.map (eval_vec xs) (runPrimRecs fs)).
Proof.
  - destruct f; simpl.
    + introVCons x xs. revert xs. introVNil. simpl. econs 1.
    + introVNil. econs 2.
    + i. erewrite eval_proj_spec. econs 3.
    + i. econs 4.
      * eapply PrimRecsSpec_complete.
      * erewrite eval_compose_spec.
        { eapply PrimRecSpec_complete. }
        { reflexivity. }
        { reflexivity. }
    + introVCons a xs. simpl. revert a xs. induction a as [ | a IH].
      * simpl. i. econs 5. eapply PrimRecSpec_complete.
      * simpl. i. econs 6. 
        { eapply IH. }
        { erewrite eval_compose_2_spec.
          - eapply PrimRecSpec_complete.
          - reflexivity.
          - reflexivity.
        }
  - destruct fs; simpl.
    + i. econs 1.
    + i. econs 2.
      * eapply PrimRecSpec_complete.
      * eapply PrimRecsSpec_complete.
Qed.

Theorem PrimRecSpec_iff (n : arity) (f : PrimRec n) (xs : Vector.t nat n) (z : nat)
  : PrimRecSpec n f xs z <-> eval_vec xs (runPrimRec f) = z.
Proof.
  split.
  - intros SPEC. eapply PrimRecSpec_sound; exact SPEC.
  - intros <-. eapply PrimRecSpec_complete.
Qed.

Theorem PrimRecsSpec_iff (n : arity) (m : arity) (f : PrimRecs n m) (xs : Vector.t nat n) (z : Vector.t nat m)
  : PrimRecsSpec n m f xs z <-> V.map (eval_vec xs) (runPrimRecs f) = z.
Proof.
  split.
  - intros SPEC. eapply PrimRecsSpec_sound; exact SPEC.
  - intros <-. eapply PrimRecsSpec_complete.
Qed.

End PRIMITIVE_RECURSION.

#[global]
Instance prim_rec_callable {n : nat} : B.callable@{Set Set Set} (PrimRec n) (fun _ => Vector.t nat n) (fun _ => fun _ : Vector.t nat n => nat) :=
  { call (f : PrimRec n) (xs : Vector.t nat n) := eval_vec xs (runPrimRec f) }.

#[global]
Instance prim_recs_callable {n : nat} {m : nat} : B.callable@{Set Set Set} (PrimRecs n m) (fun _ => Vector.t nat n) (fun _ => fun _ : Vector.t nat n => Vector.t nat m) :=
  { call (fs : PrimRecs n m) (xs : Vector.t nat n) := V.map (eval_vec xs) (runPrimRecs fs) }.

(** ** Formerly [PrimRec2.v] *)

#[local] Open Scope vec_scope.

(** * Primitive recursive functions as a predicate on Rocq functions

  [isPR n f] carries a [PrimRec n] program computing the Rocq function [f] on
  [n]-vectors. It lives in [Type] so that formulae such as the provability
  predicate can be built from the program. Programs never have to be
  assembled by hand: every closure lemma below builds its program internally.
*)

Variant isPR (n : nat) (f : Vector.t nat n -> nat) : Type :=
  | isPR_intro (p : PrimRec n)
    (SPEC : forall xs : Vector.t nat n, PrimRecSpec n p xs (f xs))
    : isPR n f.

Variant isPRs (n : nat) (m : nat) (fs : Vector.t nat n -> Vector.t nat m) : Type :=
  | isPRs_intro (ps : PrimRecs n m)
    (SPEC : forall xs : Vector.t nat n, PrimRecsSpec n m ps xs (fs xs))
    : isPRs n m fs.

(** These projections retain the programs built by the closure lemmas.
    Their equations expose program structure without unfolding certificates. *)
Definition isPR_program (n : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) : PrimRec n :=
  match PR with
  | isPR_intro _ _ p _ => p
  end.

Definition isPRs_program (n : nat) (m : nat) (fs : Vector.t nat n -> Vector.t nat m) (PR : isPRs n m fs) : PrimRecs n m :=
  match PR with
  | isPRs_intro _ _ _ ps _ => ps
  end.

#[global] Arguments isPR_program {n} {f}.
#[global] Arguments isPRs_program {n} {m} {fs}.

Corollary isPR_program_spec (n : nat) (f : Vector.t nat n -> nat) (PR : isPR n f) (xs : Vector.t nat n)
  : PrimRecSpec n (isPR_program PR) xs (f xs).
Proof.
  destruct PR as [p SPEC]. exact (SPEC xs).
Qed.

Corollary isPRs_program_spec (n : nat) (m : nat) (fs : Vector.t nat n -> Vector.t nat m) (PR : isPRs n m fs) (xs : Vector.t nat n)
  : PrimRecsSpec n m (isPRs_program PR) xs (fs xs).
Proof.
  destruct PR as [ps SPEC]. exact (SPEC xs).
Qed.

Lemma isPR_ext (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat)
  (PR : isPR n f)
  (EXT : forall xs : Vector.t nat n, f xs = f' xs)
  : isPR n f'.
Proof.
  destruct PR as [p SPEC]. eapply isPR_intro with (p := p).
  intros xs. rewrite <- EXT. exact (SPEC xs).
Defined.

Lemma isPRs_ext (n : nat) (m : nat) (fs : Vector.t nat n -> Vector.t nat m) (fs' : Vector.t nat n -> Vector.t nat m)
  (PR : isPRs n m fs)
  (EXT : forall xs : Vector.t nat n, fs xs = fs' xs)
  : isPRs n m fs'.
Proof.
  destruct PR as [ps SPEC]. eapply isPRs_intro with (ps := ps).
  intros xs. rewrite <- EXT. exact (SPEC xs).
Defined.

Corollary isPR_zero
  : isPR 0 (fun _ => 0).
Proof.
  eapply isPR_intro with (p := PR_zero). introVNil. econs.
Defined.

Corollary isPR_succ
  : isPR 1 (fun v => S (v !! FZ)).
Proof.
  eapply isPR_intro with (p := PR_succ). introVCons x v. revert v. introVNil. simpl. econs.
Defined.

Corollary isPR_proj (n : nat) (i : Fin.t n)
  : isPR n (fun v => v !! i).
Proof.
  eapply isPR_intro with (p := PR_proj n i). intros xs. econs.
Defined.

Corollary isPRs_nil (n : nat)
  : isPRs n 0 (fun _ => []).
Proof.
  eapply isPRs_intro with (ps := PRs_nil n). intros xs. econs.
Defined.

Lemma isPRs_cons (n : nat) (m : nat) (f : Vector.t nat n -> nat) (fs : Vector.t nat n -> Vector.t nat m)
  (PR_f : isPR n f)
  (PR_fs : isPRs n m fs)
  : isPRs n (S m) (fun xs => f xs :: fs xs).
Proof.
  destruct PR_f as [p SPEC], PR_fs as [ps SPECs]. eapply isPRs_intro with (ps := PRs_cons n m p ps).
  intros xs. econs; [exact (SPEC xs) | exact (SPECs xs)].
Defined.

Lemma isPR_compose (n : nat) (m : nat) (gs : Vector.t nat n -> Vector.t nat m) (h : Vector.t nat m -> nat)
  (PR_gs : isPRs n m gs)
  (PR_h : isPR m h)
  : isPR n (fun xs => h (gs xs)).
Proof.
  destruct PR_gs as [ps SPECs], PR_h as [p SPEC]. eapply isPR_intro with (p := PR_compose n m ps p).
  intros xs. econs; [exact (SPECs xs) | exact (SPEC (gs xs))].
Defined.

Fixpoint primRec_fun {n : nat} (g : Vector.t nat n -> nat) (h : Vector.t nat (S (S n)) -> nat) (a : nat) (xs : Vector.t nat n) {struct a} : nat :=
  match a with
  | O => g xs
  | S a' => h (a' :: primRec_fun g h a' xs :: xs)
  end.

Lemma isPR_primRec (n : nat) (g : Vector.t nat n -> nat) (h : Vector.t nat (S (S n)) -> nat)
  (PR_g : isPR n g)
  (PR_h : isPR (S (S n)) h)
  : isPR (S n) (fun v => primRec_fun g h (V.head v) (V.tail v)).
Proof.
  destruct PR_g as [pg SPEC_g], PR_h as [ph SPEC_h]. eapply isPR_intro with (p := PR_primRec n pg ph).
  introVCons a xs. simpl. induction a as [ | a IH].
  - econs. exact (SPEC_g xs).
  - simpl. econs; [exact IH | exact (SPEC_h (a :: primRec_fun g h a xs :: xs))].
Defined.

(** The extensionality proofs change the specified function but preserve
    its program. The other equations expose only one constructor at a time. *)
Corollary isPR_program_ext (n : nat) (f : Vector.t nat n -> nat) (f' : Vector.t nat n -> nat) (PR : isPR n f)
  (EXT : forall xs : Vector.t nat n, f xs = f' xs)
  : isPR_program (isPR_ext n f f' PR EXT) = isPR_program PR.
Proof.
  destruct PR as [p SPEC]. reflexivity.
Qed.

Corollary isPRs_program_ext (n : nat) (m : nat) (fs : Vector.t nat n -> Vector.t nat m) (fs' : Vector.t nat n -> Vector.t nat m) (PR : isPRs n m fs)
  (EXT : forall xs : Vector.t nat n, fs xs = fs' xs)
  : isPRs_program (isPRs_ext n m fs fs' PR EXT) = isPRs_program PR.
Proof.
  destruct PR as [ps SPEC]. reflexivity.
Qed.

Corollary isPR_program_zero
  : isPR_program isPR_zero = PR_zero.
Proof.
  reflexivity.
Qed.

Corollary isPR_program_succ
  : isPR_program isPR_succ = PR_succ.
Proof.
  reflexivity.
Qed.

Corollary isPR_program_proj (n : nat) (i : Fin.t n)
  : isPR_program (isPR_proj n i) = PR_proj n i.
Proof.
  reflexivity.
Qed.

Corollary isPRs_program_nil (n : nat)
  : isPRs_program (isPRs_nil n) = PRs_nil n.
Proof.
  reflexivity.
Qed.

Corollary isPRs_program_cons (n : nat) (m : nat) (f : Vector.t nat n -> nat) (fs : Vector.t nat n -> Vector.t nat m) (PR_f : isPR n f) (PR_fs : isPRs n m fs)
  : isPRs_program (isPRs_cons n m f fs PR_f PR_fs) = PRs_cons n m (isPR_program PR_f) (isPRs_program PR_fs).
Proof.
  destruct PR_f as [p SPEC], PR_fs as [ps SPECs]. reflexivity.
Qed.

Corollary isPR_program_compose (n : nat) (m : nat) (gs : Vector.t nat n -> Vector.t nat m) (h : Vector.t nat m -> nat) (PR_gs : isPRs n m gs) (PR_h : isPR m h)
  : isPR_program (isPR_compose n m gs h PR_gs PR_h) = PR_compose n m (isPRs_program PR_gs) (isPR_program PR_h).
Proof.
  destruct PR_gs as [ps SPECs], PR_h as [p SPEC]. reflexivity.
Qed.

Corollary isPR_program_primRec (n : nat) (g : Vector.t nat n -> nat) (h : Vector.t nat (S (S n)) -> nat) (PR_g : isPR n g) (PR_h : isPR (S (S n)) h)
  : isPR_program (isPR_primRec n g h PR_g PR_h) = PR_primRec n (isPR_program PR_g) (isPR_program PR_h).
Proof.
  destruct PR_g as [p SPEC], PR_h as [p' SPEC']. reflexivity.
Qed.

(** ** Vectors of projections *)

Lemma isPRs_fromMap (n : nat) (m : nat) (fs : Fin.t m -> Vector.t nat n -> nat)
  (PR : forall i : Fin.t m, isPR n (fs i))
  : isPRs n m (fun xs => V.fromMap (fun i => fs i xs)).
Proof.
  revert fs PR. induction m as [ | m IH]; intros fs PR.
  - eapply isPRs_ext with (fs := fun _ => []).
    + eapply isPRs_nil.
    + intros xs. reflexivity.
  - eapply isPRs_ext with (fs := fun xs => fs FZ xs :: V.fromMap (fun i => fs (FS i) xs)).
    + eapply isPRs_cons; [exact (PR FZ) | ]. eapply IH. intros i. exact (PR (FS i)).
    + intros xs. reflexivity.
Defined.

Corollary isPRs_nth_map (n : nat) (m : nat) (idx : Fin.t m -> Fin.t n)
  : isPRs n m (fun xs => V.fromMap (fun i => xs !! idx i)).
Proof.
  eapply isPRs_fromMap with (fs := fun i => fun xs => xs !! idx i). intros i. eapply isPR_proj.
Defined.

Lemma isPRs_id (n : nat)
  : isPRs n n (fun xs => xs).
Proof.
  eapply isPRs_ext with (fs := fun xs => V.fromMap (fun i => xs !! i)).
  - eapply isPRs_nth_map with (idx := fun i => i).
  - intros xs. eapply V.vec_ext_eq. intros i. rewrite V.fromMap_spec. reflexivity.
Defined.

Lemma isPRs_tail (n : nat)
  : isPRs (S n) n (fun xs => V.tail xs).
Proof.
  eapply isPRs_ext with (fs := fun xs => V.fromMap (fun i => xs !! FS i)).
  - eapply isPRs_nth_map with (idx := fun i => FS i).
  - introVCons x xs. eapply V.vec_ext_eq. intros i. rewrite V.fromMap_spec. reflexivity.
Defined.

Lemma isPRs_tail2 (n : nat)
  : isPRs (S (S n)) n (fun xs => V.tail (V.tail xs)).
Proof.
  eapply isPRs_ext with (fs := fun xs => V.fromMap (fun i => xs !! FS (FS i))).
  - eapply isPRs_nth_map with (idx := fun i => FS (FS i)).
  - introVCons x xs. revert xs. introVCons y xs. eapply V.vec_ext_eq. intros i. rewrite V.fromMap_spec. reflexivity.
Defined.

Lemma isPRs_tail3 (n : nat)
  : isPRs (S (S (S n))) n (fun xs => V.tail (V.tail (V.tail xs))).
Proof.
  eapply isPRs_ext with (fs := fun xs => V.fromMap (fun i => xs !! FS (FS (FS i)))).
  - eapply isPRs_nth_map with (idx := fun i => FS (FS (FS i))).
  - introVCons x xs. revert xs. introVCons y xs. revert xs. introVCons z xs. eapply V.vec_ext_eq. intros i. rewrite V.fromMap_spec. reflexivity.
Defined.

Lemma isPR_head (n : nat)
  : isPR (S n) (fun v => V.head v).
Proof.
  eapply isPR_ext with (f := fun v => v !! FZ).
  - eapply isPR_proj.
  - introVCons x xs. reflexivity.
Defined.

Lemma isPR_tail_nth (n : nat) (i : Fin.t n)
  : isPR (S n) (fun v => V.tail v !! i).
Proof.
  eapply isPR_ext with (f := fun v => v !! FS i).
  - eapply isPR_proj.
  - introVCons x xs. reflexivity.
Defined.

Lemma isPR_tail2_nth (n : nat) (i : Fin.t n)
  : isPR (S (S n)) (fun v => V.tail (V.tail v) !! i).
Proof.
  eapply isPR_ext with (f := fun v => v !! FS (FS i)).
  - eapply isPR_proj.
  - introVCons x xs. revert xs. introVCons y xs. reflexivity.
Defined.

Corollary isPR_shift (n : nat) (f : Vector.t nat n -> nat)
  (PR : isPR n f)
  : isPR (S n) (fun v => f (V.tail v)).
Proof.
  eapply isPR_compose with (gs := fun v => V.tail v) (h := f); [eapply isPRs_tail | exact PR].
Defined.

Lemma isPR_const (n : nat) (c : nat)
  : isPR n (fun _ => c).
Proof.
  induction c as [ | c IH].
  - eapply isPR_ext with (f := fun xs => (fun _ : Vector.t nat 0 => 0) ((fun _ => @VNil nat) xs)).
    + eapply isPR_compose with (gs := fun _ => @VNil nat) (h := fun _ => 0); [eapply isPRs_nil | eapply isPR_zero].
    + intros xs. reflexivity.
  - eapply isPR_ext with (f := fun xs => (fun v => S (v !! FZ)) ((fun xs => (fun _ => c) xs :: (fun _ => []) xs) xs)).
    + eapply isPR_compose with (gs := fun xs => (fun _ => c) xs :: (fun _ => []) xs) (h := fun v => S (v !! FZ)); [ | eapply isPR_succ]. eapply isPRs_cons; [exact IH | eapply isPRs_nil].
    + intros xs. reflexivity.
Defined.

(** ** Curried forms *)

Definition isPR1 (f : nat -> nat) : Type :=
  isPR 1 (fun v => f (v !! FZ)).

Definition isPR2 (f : nat -> nat -> nat) : Type :=
  isPR 2 (fun v => f (v !! FZ) (v !! FS FZ)).

Definition isPR3 (f : nat -> nat -> nat -> nat) : Type :=
  isPR 3 (fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ))).

Definition isPR4 (f : nat -> nat -> nat -> nat -> nat) : Type :=
  isPR 4 (fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ)) (v !! FS (FS (FS FZ)))).

Lemma isPR1_compose (n : nat) (f : nat -> nat) (g : Vector.t nat n -> nat)
  (PR_f : isPR1 f)
  (PR_g : isPR n g)
  : isPR n (fun xs => f (g xs)).
Proof.
  eapply isPR_ext with (f := fun xs => (fun v => f (v !! FZ)) (g xs :: [])).
  - eapply isPR_compose with (gs := fun xs => g xs :: []) (h := fun v => f (v !! FZ)); [ | exact PR_f]. eapply isPRs_cons; [exact PR_g | eapply isPRs_nil].
  - intros xs. reflexivity.
Defined.

Lemma isPR2_compose (n : nat) (f : nat -> nat -> nat) (g1 : Vector.t nat n -> nat) (g2 : Vector.t nat n -> nat)
  (PR_f : isPR2 f)
  (PR_g1 : isPR n g1)
  (PR_g2 : isPR n g2)
  : isPR n (fun xs => f (g1 xs) (g2 xs)).
Proof.
  eapply isPR_ext with (f := fun xs => (fun v => f (v !! FZ) (v !! FS FZ)) (g1 xs :: g2 xs :: [])).
  - eapply isPR_compose with (gs := fun xs => g1 xs :: g2 xs :: []) (h := fun v => f (v !! FZ) (v !! FS FZ)); [ | exact PR_f]. eapply isPRs_cons; [exact PR_g1 | ]. eapply isPRs_cons; [exact PR_g2 | eapply isPRs_nil].
  - intros xs. reflexivity.
Defined.

Lemma isPR3_compose (n : nat) (f : nat -> nat -> nat -> nat) (g1 : Vector.t nat n -> nat) (g2 : Vector.t nat n -> nat) (g3 : Vector.t nat n -> nat)
  (PR_f : isPR3 f)
  (PR_g1 : isPR n g1)
  (PR_g2 : isPR n g2)
  (PR_g3 : isPR n g3)
  : isPR n (fun xs => f (g1 xs) (g2 xs) (g3 xs)).
Proof.
  eapply isPR_ext with (f := fun xs => (fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ))) (g1 xs :: g2 xs :: g3 xs :: [])).
  - eapply isPR_compose with (gs := fun xs => g1 xs :: g2 xs :: g3 xs :: []) (h := fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ))); [ | exact PR_f]. eapply isPRs_cons; [exact PR_g1 | ]. eapply isPRs_cons; [exact PR_g2 | ]. eapply isPRs_cons; [exact PR_g3 | eapply isPRs_nil].
  - intros xs. reflexivity.
Defined.

Lemma isPR4_compose (n : nat) (f : nat -> nat -> nat -> nat -> nat) (g1 : Vector.t nat n -> nat) (g2 : Vector.t nat n -> nat) (g3 : Vector.t nat n -> nat) (g4 : Vector.t nat n -> nat)
  (PR_f : isPR4 f)
  (PR_g1 : isPR n g1)
  (PR_g2 : isPR n g2)
  (PR_g3 : isPR n g3)
  (PR_g4 : isPR n g4)
  : isPR n (fun xs => f (g1 xs) (g2 xs) (g3 xs) (g4 xs)).
Proof.
  eapply isPR_ext with (f := fun xs => (fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ)) (v !! FS (FS (FS FZ)))) (g1 xs :: g2 xs :: g3 xs :: g4 xs :: [])).
  - eapply isPR_compose with (gs := fun xs => g1 xs :: g2 xs :: g3 xs :: g4 xs :: []) (h := fun v => f (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ)) (v !! FS (FS (FS FZ)))); [ | exact PR_f]. eapply isPRs_cons; [exact PR_g1 | ]. eapply isPRs_cons; [exact PR_g2 | ]. eapply isPRs_cons; [exact PR_g3 | ]. eapply isPRs_cons; [exact PR_g4 | eapply isPRs_nil].
  - intros xs. reflexivity.
Defined.

Corollary isPR1_succ
  : isPR1 S.
Proof.
  exact isPR_succ.
Defined.

Corollary isPR1_id
  : isPR1 (fun x => x).
Proof.
  exact (isPR_proj 1 FZ).
Defined.

Corollary isPR1_const (c : nat)
  : isPR1 (fun _ => c).
Proof.
  exact (isPR_const 1 c).
Defined.

Corollary isPR2_const (c : nat)
  : isPR2 (fun _ => fun _ => c).
Proof.
  exact (isPR_const 2 c).
Defined.

Corollary isPR2_fst
  : isPR2 (fun x => fun _ => x).
Proof.
  exact (isPR_proj 2 FZ).
Defined.

Corollary isPR2_snd
  : isPR2 (fun _ => fun y => y).
Proof.
  exact (isPR_proj 2 (FS FZ)).
Defined.

Corollary isPR2_swap (f : nat -> nat -> nat)
  (PR : isPR2 f)
  : isPR2 (fun x => fun y => f y x).
Proof.
  unfold isPR2. eapply isPR2_compose with (f := f) (g1 := fun v => v !! FS FZ) (g2 := fun v => v !! FZ); [exact PR | eapply isPR_proj | eapply isPR_proj].
Defined.

(** ** Curried primitive recursion *)

Fixpoint primRec1 (c : nat) (h : nat -> nat -> nat) (a : nat) {struct a} : nat :=
  match a with
  | O => c
  | S a' => h a' (primRec1 c h a')
  end.

Fixpoint primRec2 (g : nat -> nat) (h : nat -> nat -> nat -> nat) (a : nat) (x : nat) {struct a} : nat :=
  match a with
  | O => g x
  | S a' => h a' (primRec2 g h a' x) x
  end.

Fixpoint primRec3 (g : nat -> nat -> nat) (h : nat -> nat -> nat -> nat -> nat) (a : nat) (x : nat) (y : nat) {struct a} : nat :=
  match a with
  | O => g x y
  | S a' => h a' (primRec3 g h a' x y) x y
  end.

Lemma isPR1_primRec (c : nat) (h : nat -> nat -> nat)
  (PR_h : isPR2 h)
  : isPR1 (primRec1 c h).
Proof.
  unfold isPR1. eapply isPR_ext with (f := fun v => primRec_fun (fun _ => c) (fun w => h (w !! FZ) (w !! FS FZ)) (V.head v) (V.tail v)).
  - eapply isPR_primRec; [eapply isPR_const | exact PR_h].
  - introVCons a v. simpl. induction a as [ | a IH]; simpl.
    + reflexivity.
    + rewrite IH. reflexivity.
Defined.

Lemma isPR2_primRec (g : nat -> nat) (h : nat -> nat -> nat -> nat)
  (PR_g : isPR1 g)
  (PR_h : isPR3 h)
  : isPR2 (primRec2 g h).
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => primRec_fun (fun w => g (w !! FZ)) (fun w => h (w !! FZ) (w !! FS FZ) (w !! FS (FS FZ))) (V.head v) (V.tail v)).
  - eapply isPR_primRec; [exact PR_g | exact PR_h].
  - introVCons a v. revert v. introVCons x v. simpl. induction a as [ | a IH]; simpl.
    + reflexivity.
    + rewrite IH. reflexivity.
Defined.

Lemma isPR3_primRec (g : nat -> nat -> nat) (h : nat -> nat -> nat -> nat -> nat)
  (PR_g : isPR2 g)
  (PR_h : isPR4 h)
  : isPR3 (primRec3 g h).
Proof.
  unfold isPR3. eapply isPR_ext with (f := fun v => primRec_fun (fun w => g (w !! FZ) (w !! FS FZ)) (fun w => h (w !! FZ) (w !! FS FZ) (w !! FS (FS FZ)) (w !! FS (FS (FS FZ)))) (V.head v) (V.tail v)).
  - eapply isPR_primRec; [exact PR_g | exact PR_h].
  - introVCons a v. revert v. introVCons x v. revert v. introVCons y v. simpl. induction a as [ | a IH]; simpl.
    + reflexivity.
    + rewrite IH. reflexivity.
Defined.

(** * Arithmetic *)

Lemma isPR2_add
  : isPR2 Nat.add.
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => primRec2 (fun x => x) (fun _ => fun acc => fun _ => S acc) (v !! FZ) (v !! FS FZ)).
  - eapply isPR2_primRec with (g := fun x => x) (h := fun _ => fun acc => fun _ => S acc).
    + exact isPR1_id.
    + unfold isPR3. eapply isPR1_compose with (f := S) (g := fun v => v !! FS FZ); [exact isPR1_succ | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as a. generalize (v !! FS FZ) as x. intros x a. induction a as [ | a IH]; simpl; lia.
Defined.

Lemma isPR2_mul
  : isPR2 Nat.mul.
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => primRec2 (fun _ => 0) (fun _ => fun acc => fun x => acc + x) (v !! FZ) (v !! FS FZ)).
  - eapply isPR2_primRec with (g := fun _ => 0) (h := fun _ => fun acc => fun x => acc + x).
    + exact (isPR1_const 0).
    + unfold isPR3. eapply isPR2_compose with (f := Nat.add) (g1 := fun v => v !! FS FZ) (g2 := fun v => v !! FS (FS FZ)); [exact isPR2_add | eapply isPR_proj | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as a. generalize (v !! FS FZ) as x. intros x a. induction a as [ | a IH]; simpl; lia.
Defined.

Lemma isPR1_pred
  : isPR1 Nat.pred.
Proof.
  unfold isPR1. eapply isPR_ext with (f := fun v => primRec1 0 (fun a => fun _ => a) (v !! FZ)).
  - eapply isPR1_primRec with (c := 0) (h := fun a => fun _ => a). exact isPR2_fst.
  - intros v. generalize (v !! FZ) as a. intros a. destruct a as [ | a]; reflexivity.
Defined.

Lemma isPR2_sub
  : isPR2 Nat.sub.
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => primRec2 (fun x => x) (fun _ => fun acc => fun _ => Nat.pred acc) (v !! FS FZ) (v !! FZ)).
  - eapply isPR2_compose with (f := primRec2 (fun x => x) (fun _ => fun acc => fun _ => Nat.pred acc)) (g1 := fun v => v !! FS FZ) (g2 := fun v => v !! FZ); [ | eapply isPR_proj | eapply isPR_proj].
    eapply isPR2_primRec with (g := fun x => x) (h := fun _ => fun acc => fun _ => Nat.pred acc).
    + exact isPR1_id.
    + unfold isPR3. eapply isPR1_compose with (f := Nat.pred) (g := fun v => v !! FS FZ); [exact isPR1_pred | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as x. generalize (v !! FS FZ) as y. intros y x. induction y as [ | y IH]; simpl; lia.
Defined.

Lemma isPR2_max
  : isPR2 Nat.max.
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => v !! FZ + (v !! FS FZ - v !! FZ)).
  - eapply isPR2_compose with (f := Nat.add) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FS FZ - v !! FZ); [exact isPR2_add | eapply isPR_proj | ].
    eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FS FZ) (g2 := fun v => v !! FZ); [exact isPR2_sub | eapply isPR_proj | eapply isPR_proj].
  - intros v. lia.
Defined.

Lemma isPR2_min
  : isPR2 Nat.min.
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => v !! FZ - (v !! FZ - v !! FS FZ)).
  - eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FZ - v !! FS FZ); [exact isPR2_sub | eapply isPR_proj | ].
    eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FS FZ); [exact isPR2_sub | eapply isPR_proj | eapply isPR_proj].
  - intros v. lia.
Defined.

Definition if0 (x : nat) (y : nat) (z : nat) : nat :=
  match x with
  | O => y
  | S _ => z
  end.

Lemma isPR3_if0
  : isPR3 if0.
Proof.
  unfold isPR3. eapply isPR_ext with (f := fun v => primRec3 (fun y => fun _ => y) (fun _ => fun _ => fun _ => fun z => z) (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ))).
  - eapply isPR3_primRec with (g := fun y => fun _ => y) (h := fun _ => fun _ => fun _ => fun z => z).
    + exact isPR2_fst.
    + exact (isPR_proj 4 (FS (FS (FS FZ)))).
  - intros v. generalize (v !! FZ) as x. intros x. destruct x as [ | x]; reflexivity.
Defined.

Lemma isPR1_sum_from_0_to
  : isPR1 sum_from_0_to.
Proof.
  unfold isPR1. eapply isPR_ext with (f := fun v => primRec1 0 (fun a => fun acc => S a + acc) (v !! FZ)).
  - eapply isPR1_primRec with (c := 0) (h := fun a => fun acc => S a + acc).
    unfold isPR2. eapply isPR2_compose with (f := Nat.add) (g1 := fun v => S (v !! FZ)) (g2 := fun v => v !! FS FZ); [exact isPR2_add | | eapply isPR_proj].
    eapply isPR1_compose with (f := S) (g := fun v => v !! FZ); [exact isPR1_succ | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as a. intros a. induction a as [ | a IH]; simpl in *.
    + reflexivity.
    + rewrite IH. reflexivity.
Defined.

Lemma isPR2_cpInv
  : isPR2 cpInv.
Proof.
  unfold isPR2, cpInv. eapply isPR2_compose with (f := Nat.add) (g1 := fun v => sum_from_0_to (v !! FZ + v !! FS FZ)) (g2 := fun v => v !! FS FZ); [exact isPR2_add | | eapply isPR_proj].
  eapply isPR1_compose with (f := sum_from_0_to) (g := fun v => v !! FZ + v !! FS FZ); [exact isPR1_sum_from_0_to | exact isPR2_add].
Defined.

(** * Boolean values as numbers *)

Lemma isPR2_ltb
  : isPR2 (fun x => fun y => Nat.b2n (Nat.ltb x y)).
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => if0 (v !! FS FZ - v !! FZ) 0 1).
  - eapply isPR3_compose with (f := if0) (g1 := fun v => v !! FS FZ - v !! FZ) (g2 := fun _ => 0) (g3 := fun _ => 1); [exact isPR3_if0 | | eapply isPR_const | eapply isPR_const].
    eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FS FZ) (g2 := fun v => v !! FZ); [exact isPR2_sub | eapply isPR_proj | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as x. generalize (v !! FS FZ) as y. intros y x. unfold if0.
    destruct (Nat.ltb x y) eqn: H; [rewrite Nat.ltb_lt in H | rewrite Nat.ltb_ge in H]; destruct (y - x) as [ | d] eqn: E; simpl; lia.
Defined.

Lemma isPR2_leb
  : isPR2 (fun x => fun y => Nat.b2n (Nat.leb x y)).
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => if0 (v !! FZ - v !! FS FZ) 1 0).
  - eapply isPR3_compose with (f := if0) (g1 := fun v => v !! FZ - v !! FS FZ) (g2 := fun _ => 1) (g3 := fun _ => 0); [exact isPR3_if0 | | eapply isPR_const | eapply isPR_const].
    eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FS FZ); [exact isPR2_sub | eapply isPR_proj | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as x. generalize (v !! FS FZ) as y. intros y x. unfold if0.
    destruct (Nat.leb x y) eqn: H; [rewrite Nat.leb_le in H | rewrite Nat.leb_gt in H]; destruct (x - y) as [ | d] eqn: E; simpl; lia.
Defined.

Lemma isPR2_eqb
  : isPR2 (fun x => fun y => Nat.b2n (Nat.eqb x y)).
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => if0 ((v !! FZ - v !! FS FZ) + (v !! FS FZ - v !! FZ)) 1 0).
  - eapply isPR3_compose with (f := if0) (g1 := fun v => (v !! FZ - v !! FS FZ) + (v !! FS FZ - v !! FZ)) (g2 := fun _ => 1) (g3 := fun _ => 0); [exact isPR3_if0 | | eapply isPR_const | eapply isPR_const].
    eapply isPR2_compose with (f := Nat.add) (g1 := fun v => v !! FZ - v !! FS FZ) (g2 := fun v => v !! FS FZ - v !! FZ); [exact isPR2_add | | ].
    + eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FS FZ); [exact isPR2_sub | eapply isPR_proj | eapply isPR_proj].
    + eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FS FZ) (g2 := fun v => v !! FZ); [exact isPR2_sub | eapply isPR_proj | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as x. generalize (v !! FS FZ) as y. intros y x. unfold if0.
    destruct (Nat.eqb x y) eqn: H; [rewrite Nat.eqb_eq in H | rewrite Nat.eqb_neq in H]; destruct (x - y + (y - x)) as [ | d] eqn: E; simpl; lia.
Defined.

Corollary b2n_andb (a : bool) (b : bool)
  : Nat.b2n (a && b) = Nat.b2n a * Nat.b2n b.
Proof.
  destruct a, b; reflexivity.
Qed.

Corollary b2n_orb (a : bool) (b : bool)
  : Nat.b2n (a || b) = Nat.max (Nat.b2n a) (Nat.b2n b).
Proof.
  destruct a, b; reflexivity.
Qed.

Corollary b2n_negb (a : bool)
  : Nat.b2n (negb a) = 1 - Nat.b2n a.
Proof.
  destruct a; reflexivity.
Qed.

Lemma isPR_andb (n : nat) (b1 : Vector.t nat n -> bool) (b2 : Vector.t nat n -> bool)
  (PR1 : isPR n (fun xs => Nat.b2n (b1 xs)))
  (PR2 : isPR n (fun xs => Nat.b2n (b2 xs)))
  : isPR n (fun xs => Nat.b2n (b1 xs && b2 xs)).
Proof.
  eapply isPR_ext with (f := fun xs => Nat.b2n (b1 xs) * Nat.b2n (b2 xs)).
  - eapply isPR2_compose with (f := Nat.mul) (g1 := fun xs => Nat.b2n (b1 xs)) (g2 := fun xs => Nat.b2n (b2 xs)); [exact isPR2_mul | exact PR1 | exact PR2].
  - intros xs. symmetry. eapply b2n_andb.
Defined.

Lemma isPR_orb (n : nat) (b1 : Vector.t nat n -> bool) (b2 : Vector.t nat n -> bool)
  (PR1 : isPR n (fun xs => Nat.b2n (b1 xs)))
  (PR2 : isPR n (fun xs => Nat.b2n (b2 xs)))
  : isPR n (fun xs => Nat.b2n (b1 xs || b2 xs)).
Proof.
  eapply isPR_ext with (f := fun xs => Nat.max (Nat.b2n (b1 xs)) (Nat.b2n (b2 xs))).
  - eapply isPR2_compose with (f := Nat.max) (g1 := fun xs => Nat.b2n (b1 xs)) (g2 := fun xs => Nat.b2n (b2 xs)); [exact isPR2_max | exact PR1 | exact PR2].
  - intros xs. symmetry. eapply b2n_orb.
Defined.

Lemma isPR_negb (n : nat) (b : Vector.t nat n -> bool)
  (PR : isPR n (fun xs => Nat.b2n (b xs)))
  : isPR n (fun xs => Nat.b2n (negb (b xs))).
Proof.
  eapply isPR_ext with (f := fun xs => 1 - Nat.b2n (b xs)).
  - eapply isPR2_compose with (f := Nat.sub) (g1 := fun _ => 1) (g2 := fun xs => Nat.b2n (b xs)); [exact isPR2_sub | eapply isPR_const | exact PR].
  - intros xs. symmetry. eapply b2n_negb.
Defined.

Lemma isPR_if (n : nat) (b : Vector.t nat n -> bool) (f : Vector.t nat n -> nat) (g : Vector.t nat n -> nat)
  (PR_b : isPR n (fun xs => Nat.b2n (b xs)))
  (PR_f : isPR n f)
  (PR_g : isPR n g)
  : isPR n (fun xs => if b xs then f xs else g xs).
Proof.
  eapply isPR_ext with (f := fun xs => if0 (Nat.b2n (b xs)) (g xs) (f xs)).
  - eapply isPR3_compose with (f := if0) (g1 := fun xs => Nat.b2n (b xs)) (g2 := g) (g3 := f); [exact isPR3_if0 | exact PR_b | exact PR_g | exact PR_f].
  - intros xs. destruct (b xs); reflexivity.
Defined.

Corollary isPR_b2n_const (n : nat) (b : bool)
  : isPR n (fun _ => Nat.b2n b).
Proof.
  eapply isPR_const.
Defined.

(** * Bounded search *)

Section BOUNDED_SEARCH.

Context {n : nat}.

Fixpoint bmin (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n) {struct b} : nat :=
  match b with
  | O => 0
  | S b' =>
    if Nat.ltb (bmin P b' xs) b' then
      bmin P b' xs
    else if P b' xs then
      b'
    else
      S b'
  end.

Lemma bmin_le (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n)
  : bmin P b xs <= b.
Proof.
  induction b as [ | b IH]; simpl; [lia | ].
  destruct (Nat.ltb (bmin P b xs) b) eqn: H.
  - rewrite Nat.ltb_lt in H. lia.
  - destruct (P b xs); lia.
Qed.

Lemma bmin_false (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n)
  : forall i : nat, i < bmin P b xs -> P i xs = false.
Proof.
  induction b as [ | b IH]; simpl; intros i LT; [lia | ].
  destruct (Nat.ltb (bmin P b xs) b) eqn: H.
  - eapply IH. exact LT.
  - rewrite Nat.ltb_ge in H. pose proof (bmin_le P b xs) as LE.
    destruct (P b xs) eqn: H'.
    + eapply IH. lia.
    + assert (CASES : i < b \/ i = b) by lia. destruct CASES as [LT' | EQ].
      * eapply IH. lia.
      * subst i. exact H'.
Qed.

Lemma bmin_true (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n)
  (LT : bmin P b xs < b)
  : P (bmin P b xs) xs = true.
Proof.
  induction b as [ | b IH]; simpl in *; [lia | ].
  destruct (Nat.ltb (bmin P b xs) b) eqn: H.
  - rewrite Nat.ltb_lt in H. eapply IH. exact H.
  - destruct (P b xs) eqn: H'; [exact H' | lia].
Qed.

Lemma bmin_min (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n) (i : nat)
  (LT : i < b)
  (TRUE : P i xs = true)
  : bmin P b xs <= i.
Proof.
  destruct (le_lt_dec (bmin P b xs) i) as [LE | GT]; [exact LE | ].
  obtain FALSE with GT by bmin_false. congruence.
Qed.

Lemma bmin_eq (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n) (i : nat)
  (LT : i < b)
  (TRUE : P i xs = true)
  (MIN : forall j : nat, j < i -> P j xs = false)
  : bmin P b xs = i.
Proof.
  obtain LE with LT TRUE by bmin_min.
  destruct (le_lt_dec i (bmin P b xs)) as [GE | GT]; [lia | ].
  assert (LT' : bmin P b xs < b) by lia. obtain TRUE' with LT' by bmin_true. obtain FALSE with GT by MIN. congruence.
Qed.

Lemma isPR_bmin (P : nat -> Vector.t nat n -> bool)
  (PR_P : isPR (S n) (fun v => Nat.b2n (P (V.head v) (V.tail v))))
  : isPR (S n) (fun v => bmin P (V.head v) (V.tail v)).
Proof.
  eapply isPR_ext with (f := fun v => primRec_fun (fun _ => 0) (fun w =>
    if Nat.ltb (w !! FS FZ) (w !! FZ) then
      w !! FS FZ
    else if P (w !! FZ) (V.tail (V.tail w)) then
      w !! FZ
    else
      S (w !! FZ)
  ) (V.head v) (V.tail v)).
  - eapply isPR_primRec.
    + eapply isPR_const.
    + eapply isPR_if with (b := fun w => Nat.ltb (w !! FS FZ) (w !! FZ)) (f := fun w => w !! FS FZ) (g := fun w => if P (w !! FZ) (V.tail (V.tail w)) then w !! FZ else S (w !! FZ)).
      * eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.ltb x y)) (g1 := fun w => w !! FS FZ) (g2 := fun w => w !! FZ); [exact isPR2_ltb | eapply isPR_proj | eapply isPR_proj].
      * eapply isPR_proj.
      * eapply isPR_if with (b := fun w => P (w !! FZ) (V.tail (V.tail w))) (f := fun w => w !! FZ) (g := fun w => S (w !! FZ)).
        { eapply isPR_ext with (f := fun w => (fun v => Nat.b2n (P (V.head v) (V.tail v))) (w !! FZ :: V.tail (V.tail w))).
          - eapply isPR_compose with (gs := fun w => w !! FZ :: V.tail (V.tail w)) (h := fun v => Nat.b2n (P (V.head v) (V.tail v))); [ | exact PR_P]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_tail2].
          - intros w. reflexivity.
        }
        { eapply isPR_proj. }
        { eapply isPR1_compose with (f := S) (g := fun w => w !! FZ); [exact isPR1_succ | eapply isPR_proj]. }
  - introVCons b xs. simpl. induction b as [ | b IH]; simpl.
    + reflexivity.
    + rewrite IH. reflexivity.
Defined.

Definition bex (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n) : bool :=
  Nat.ltb (bmin P b xs) b.

Lemma bex_spec (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n)
  : bex P b xs = true <-> (exists i : nat, i < b /\ P i xs = true).
Proof.
  unfold bex. rewrite Nat.ltb_lt. split.
  - intros LT. exists (bmin P b xs). split; [exact LT | ]. eapply bmin_true. exact LT.
  - intros (i & LT & TRUE). obtain LE with LT TRUE by bmin_min. lia.
Qed.

Corollary isPR_bex (P : nat -> Vector.t nat n -> bool)
  (PR_P : isPR (S n) (fun v => Nat.b2n (P (V.head v) (V.tail v))))
  : isPR (S n) (fun v => Nat.b2n (bex P (V.head v) (V.tail v))).
Proof.
  unfold bex. eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.ltb x y)) (g1 := fun v => bmin P (V.head v) (V.tail v)) (g2 := fun v => V.head v); [exact isPR2_ltb | | eapply isPR_head]. eapply isPR_bmin. exact PR_P.
Defined.

Definition ball (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n) : bool :=
  negb (bex (fun i => fun xs => negb (P i xs)) b xs).

Lemma ball_spec (P : nat -> Vector.t nat n -> bool) (b : nat) (xs : Vector.t nat n)
  : ball P b xs = true <-> (forall i : nat, i < b -> P i xs = true).
Proof.
  unfold ball. rewrite negb_true_iff. split.
  - intros H i LT. destruct (P i xs) eqn: E; [reflexivity | ].
    enough (ENOUGH : bex (fun i => fun xs => negb (P i xs)) b xs = true) by congruence.
    rewrite bex_spec. exists i. split; [exact LT | ]. rewrite E. reflexivity.
  - intros H. destruct (bex (fun i => fun xs => negb (P i xs)) b xs) eqn: E; [ | reflexivity].
    rewrite bex_spec in E. destruct E as (i & LT & NEG). rewrite H in NEG; [discriminate | exact LT].
Qed.

Lemma isPR_ball (P : nat -> Vector.t nat n -> bool)
  (PR_P : isPR (S n) (fun v => Nat.b2n (P (V.head v) (V.tail v))))
  : isPR (S n) (fun v => Nat.b2n (ball P (V.head v) (V.tail v))).
Proof.
  unfold ball. eapply isPR_negb with (b := fun v => bex (fun i => fun xs => negb (P i xs)) (V.head v) (V.tail v)).
  eapply isPR_bex with (P := fun i => fun xs => negb (P i xs)).
  eapply isPR_negb with (b := fun v => P (V.head v) (V.tail v)). exact PR_P.
Defined.

Fixpoint bmax (F : nat -> Vector.t nat n -> nat) (b : nat) (xs : Vector.t nat n) {struct b} : nat :=
  match b with
  | O => 0
  | S b' => Nat.max (bmax F b' xs) (F b' xs)
  end.

Lemma bmax_ge (F : nat -> Vector.t nat n -> nat) (b : nat) (xs : Vector.t nat n) (i : nat)
  (LT : i < b)
  : F i xs <= bmax F b xs.
Proof.
  induction b as [ | b IH]; simpl; [lia | ].
  assert (CASES : i < b \/ i = b) by lia. destruct CASES as [LT' | EQ].
  - obtain LE with LT' by IH. lia.
  - subst i. lia.
Qed.

Lemma isPR_bmax (F : nat -> Vector.t nat n -> nat)
  (PR_F : isPR (S n) (fun v => F (V.head v) (V.tail v)))
  : isPR (S n) (fun v => bmax F (V.head v) (V.tail v)).
Proof.
  eapply isPR_ext with (f := fun v => primRec_fun (fun _ => 0) (fun w => Nat.max (w !! FS FZ) (F (w !! FZ) (V.tail (V.tail w)))) (V.head v) (V.tail v)).
  - eapply isPR_primRec.
    + eapply isPR_const.
    + eapply isPR2_compose with (f := Nat.max) (g1 := fun w => w !! FS FZ) (g2 := fun w => F (w !! FZ) (V.tail (V.tail w))); [exact isPR2_max | eapply isPR_proj | ].
      eapply isPR_ext with (f := fun w => (fun v => F (V.head v) (V.tail v)) (w !! FZ :: V.tail (V.tail w))).
      * eapply isPR_compose with (gs := fun w => w !! FZ :: V.tail (V.tail w)) (h := fun v => F (V.head v) (V.tail v)); [ | exact PR_F]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_tail2].
      * intros w. reflexivity.
  - introVCons b xs. simpl. induction b as [ | b IH]; simpl.
    + reflexivity.
    + rewrite IH. reflexivity.
Defined.

End BOUNDED_SEARCH.

(** * The inverse of Cantor pairing by bounded search *)

Corollary sum_from_0_to_mono (a : nat) (b : nat)
  (LE : a <= b)
  : sum_from_0_to a <= sum_from_0_to b.
Proof.
  induction LE as [ | b LE IH]; simpl; lia.
Qed.

Corollary sum_from_0_to_ge (a : nat)
  : a <= sum_from_0_to a.
Proof.
  induction a as [ | a IH]; simpl; lia.
Qed.

Definition cp_s (c : nat) : nat :=
  bmin (fun s => fun v => Nat.ltb (v !! FZ) (sum_from_0_to (S s))) (S c) [c].

Definition cp_snd (c : nat) : nat :=
  c - sum_from_0_to (cp_s c).

Definition cp_fst (c : nat) : nat :=
  cp_s c - cp_snd c.

Lemma cp_s_spec (x : nat) (y : nat)
  : cp_s (cpInv x y) = x + y.
Proof.
  unfold cp_s. eapply bmin_eq.
  - unfold cpInv. pose proof (sum_from_0_to_ge (x + y)) as GE. lia.
  - simpl. rewrite Nat.ltb_lt. unfold cpInv. simpl. lia.
  - intros j LT. simpl. rewrite Nat.ltb_ge. unfold cpInv.
    assert (LE_j : S j <= x + y) by lia. obtain LE with LE_j by sum_from_0_to_mono. simpl in LE. lia.
Qed.

Corollary cp_snd_spec (x : nat) (y : nat)
  : cp_snd (cpInv x y) = y.
Proof.
  unfold cp_snd. rewrite cp_s_spec. unfold cpInv. lia.
Qed.

Corollary cp_fst_spec (x : nat) (y : nat)
  : cp_fst (cpInv x y) = x.
Proof.
  unfold cp_fst. rewrite cp_snd_spec. rewrite cp_s_spec. lia.
Qed.

Corollary cp_fst_cp (c : nat)
  : cp_fst c = fst (cp c).
Proof.
  destruct (cp c) as [x y] eqn: E. rewrite cp_spec in E. subst c. rewrite cp_fst_spec. reflexivity.
Qed.

Corollary cp_snd_cp (c : nat)
  : cp_snd c = snd (cp c).
Proof.
  destruct (cp c) as [x y] eqn: E. rewrite cp_spec in E. subst c. rewrite cp_snd_spec. reflexivity.
Qed.

Lemma isPR1_cp_s
  : isPR1 cp_s.
Proof.
  unfold isPR1, cp_s.
  eapply isPR_compose with (gs := fun v => S (v !! FZ) :: v !! FZ :: []) (h := fun w => bmin (fun s => fun v => Nat.ltb (v !! FZ) (sum_from_0_to (S s))) (V.head w) (V.tail w)).
  - eapply isPRs_cons; [exact isPR_succ | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil].
  - eapply isPR_bmin.
    eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.ltb x y)) (g1 := fun v => V.tail v !! FZ) (g2 := fun v => sum_from_0_to (S (V.head v))); [exact isPR2_ltb | eapply isPR_tail_nth | ].
    eapply isPR1_compose with (f := sum_from_0_to) (g := fun v => S (V.head v)); [exact isPR1_sum_from_0_to | ].
    eapply isPR1_compose with (f := S) (g := fun v => V.head v); [exact isPR1_succ | eapply isPR_head].
Defined.

Lemma isPR1_cp_snd
  : isPR1 cp_snd.
Proof.
  unfold isPR1, cp_snd.
  eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FZ) (g2 := fun v => sum_from_0_to (cp_s (v !! FZ))); [exact isPR2_sub | eapply isPR_proj | ].
  eapply isPR1_compose with (f := sum_from_0_to) (g := fun v => cp_s (v !! FZ)); [exact isPR1_sum_from_0_to | exact isPR1_cp_s].
Defined.

Lemma isPR1_cp_fst
  : isPR1 cp_fst.
Proof.
  unfold isPR1, cp_fst.
  eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => cp_s (v !! FZ)) (g2 := fun v => cp_snd (v !! FZ)); [exact isPR2_sub | exact isPR1_cp_s | exact isPR1_cp_snd].
Defined.

(** * List codes

  A list [x_1; ...; x_k] of numbers is coded as [encode_list id], i.e.
  [0] for the empty list and [S (cpInv x c)] for [x :: xs] with code [c].
*)

Definition lcode_cons (x : nat) (c : nat) : nat :=
  S (cpInv x c).

Definition lcode_hd (c : nat) : nat :=
  cp_fst (Nat.pred c).

Definition lcode_tl (c : nat) : nat :=
  cp_snd (Nat.pred c).

Corollary encode_list_cons (x : nat) (xs : list nat)
  : encode_list id (List.cons x xs) = lcode_cons x (encode_list id xs).
Proof.
  reflexivity.
Qed.

Corollary lcode_hd_cons (x : nat) (c : nat)
  : lcode_hd (lcode_cons x c) = x.
Proof.
  unfold lcode_hd, lcode_cons. simpl Nat.pred. eapply cp_fst_spec.
Qed.

Corollary lcode_tl_cons (x : nat) (c : nat)
  : lcode_tl (lcode_cons x c) = c.
Proof.
  unfold lcode_tl, lcode_cons. simpl Nat.pred. eapply cp_snd_spec.
Qed.

Corollary lcode_hd_nil
  : lcode_hd 0 = 0.
Proof.
  change (cp_fst (cpInv 0 0) = 0). eapply cp_fst_spec.
Qed.

Corollary lcode_tl_nil
  : lcode_tl 0 = 0.
Proof.
  change (cp_snd (cpInv 0 0) = 0). eapply cp_snd_spec.
Qed.

Corollary lcode_cons_gt (x : nat) (c : nat)
  : c < lcode_cons x c.
Proof.
  unfold lcode_cons. pose proof (cpInv_ge_r x c) as LE. lia.
Qed.

Corollary lcode_tl_lt (x : nat) (c : nat)
  : lcode_tl (lcode_cons x c) < lcode_cons x c.
Proof.
  rewrite lcode_tl_cons. eapply lcode_cons_gt.
Qed.

Corollary lcode_hd_le (x : nat) (c : nat)
  : lcode_hd (lcode_cons x c) < lcode_cons x c.
Proof.
  rewrite lcode_hd_cons. unfold lcode_cons, cpInv. pose proof (sum_from_0_to_ge (x + c)) as LE. lia.
Qed.

Corollary lcode_cons_inj (x : nat) (c : nat) (x' : nat) (c' : nat)
  (EQ : lcode_cons x c = lcode_cons x' c')
  : x = x' /\ c = c'.
Proof.
  unfold lcode_cons in EQ. eapply cpInv_inj. lia.
Qed.

Corollary isPR2_lcode_cons
  : isPR2 lcode_cons.
Proof.
  unfold isPR2, lcode_cons. eapply isPR1_compose with (f := S) (g := fun v => cpInv (v !! FZ) (v !! FS FZ)); [exact isPR1_succ | exact isPR2_cpInv].
Defined.

Corollary isPR1_lcode_hd
  : isPR1 lcode_hd.
Proof.
  unfold isPR1, lcode_hd. eapply isPR1_compose with (f := cp_fst) (g := fun v => Nat.pred (v !! FZ)); [exact isPR1_cp_fst | exact isPR1_pred].
Defined.

Corollary isPR1_lcode_tl
  : isPR1 lcode_tl.
Proof.
  unfold isPR1, lcode_tl. eapply isPR1_compose with (f := cp_snd) (g := fun v => Nat.pred (v !! FZ)); [exact isPR1_cp_snd | exact isPR1_pred].
Defined.

Fixpoint lcode_drop (k : nat) (c : nat) {struct k} : nat :=
  match k with
  | O => c
  | S k' => lcode_drop k' (lcode_tl c)
  end.

Lemma lcode_drop_succ (k : nat) (c : nat)
  : lcode_drop (S k) c = lcode_tl (lcode_drop k c).
Proof.
  revert c. induction k as [ | k IH]; intros c; simpl.
  - reflexivity.
  - eapply IH with (c := lcode_tl c).
Qed.

Lemma isPR2_lcode_drop
  : isPR2 lcode_drop.
Proof.
  unfold isPR2. eapply isPR_ext with (f := fun v => primRec2 (fun c => c) (fun _ => fun acc => fun _ => lcode_tl acc) (v !! FZ) (v !! FS FZ)).
  - eapply isPR2_primRec with (g := fun c => c) (h := fun _ => fun acc => fun _ => lcode_tl acc).
    + exact isPR1_id.
    + unfold isPR3. eapply isPR1_compose with (f := lcode_tl) (g := fun v => v !! FS FZ); [exact isPR1_lcode_tl | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as k. generalize (v !! FS FZ) as c. intros c k. induction k as [ | k IH]; simpl.
    + reflexivity.
    + rewrite IH. symmetry. eapply lcode_drop_succ.
Defined.

Definition lcode_nth (c : nat) (k : nat) : nat :=
  lcode_hd (lcode_drop k c).

Corollary lcode_nth_O (x : nat) (c : nat)
  : lcode_nth (lcode_cons x c) 0 = x.
Proof.
  unfold lcode_nth. simpl. eapply lcode_hd_cons.
Qed.

Corollary lcode_nth_S (x : nat) (c : nat) (k : nat)
  : lcode_nth (lcode_cons x c) (S k) = lcode_nth c k.
Proof.
  unfold lcode_nth. simpl. rewrite lcode_tl_cons. reflexivity.
Qed.

Lemma lcode_drop_nil (k : nat)
  : lcode_drop k 0 = 0.
Proof.
  induction k as [ | k IH]; simpl.
  - reflexivity.
  - rewrite lcode_tl_nil. exact IH.
Qed.

Corollary lcode_nth_nil (k : nat)
  : lcode_nth 0 k = 0.
Proof.
  unfold lcode_nth. rewrite lcode_drop_nil. eapply lcode_hd_nil.
Qed.

Lemma lcode_nth_encode (xs : list nat) (k : nat)
  : lcode_nth (encode_list id xs) k = List.nth k xs 0.
Proof.
  revert k. induction xs as [ | x xs IH]; intros k.
  - simpl encode_list. rewrite lcode_nth_nil. destruct k as [ | k]; reflexivity.
  - rewrite encode_list_cons. destruct k as [ | k].
    + rewrite lcode_nth_O. reflexivity.
    + rewrite lcode_nth_S. exact (IH k).
Qed.

Lemma isPR2_lcode_nth
  : isPR2 lcode_nth.
Proof.
  unfold isPR2, lcode_nth. eapply isPR1_compose with (f := lcode_hd) (g := fun v => lcode_drop (v !! FS FZ) (v !! FZ)); [exact isPR1_lcode_hd | ].
  eapply isPR2_compose with (f := lcode_drop) (g1 := fun v => v !! FS FZ) (g2 := fun v => v !! FZ); [exact isPR2_lcode_drop | eapply isPR_proj | eapply isPR_proj].
Defined.

(** * Course-of-values recursion

  [cov_rec g k xs = g k H xs] where [H] codes the list of all earlier values
  [cov_rec g (k-1) xs; ...; cov_rec g 0 xs]; [hist_get H k i] reads the value
  at [i < k] back from [H].
*)

Section COURSE_OF_VALUES.

Context {n : nat}.

Fixpoint cov_hist (g : nat -> nat -> Vector.t nat n -> nat) (k : nat) (xs : Vector.t nat n) {struct k} : nat :=
  match k with
  | O => 0
  | S k' => lcode_cons (g k' (cov_hist g k' xs) xs) (cov_hist g k' xs)
  end.

Definition cov_rec (g : nat -> nat -> Vector.t nat n -> nat) (k : nat) (xs : Vector.t nat n) : nat :=
  g k (cov_hist g k xs) xs.

Definition hist_get (H : nat) (k : nat) (i : nat) : nat :=
  lcode_nth H (k - S i).

Lemma hist_get_spec (g : nat -> nat -> Vector.t nat n -> nat) (k : nat) (xs : Vector.t nat n) (i : nat)
  (LT : i < k)
  : hist_get (cov_hist g k xs) k i = cov_rec g i xs.
Proof.
  induction k as [ | k IH]; [lia | ]. unfold hist_get. simpl cov_hist.
  destruct (le_lt_dec k i) as [LE | LT'].
  - assert (EQ : i = k) by lia. subst i. replace (S k - S k) with 0 by lia. rewrite lcode_nth_O. reflexivity.
  - replace (S k - S i) with (S (k - S i)) by lia. rewrite lcode_nth_S. eapply IH. exact LT'.
Qed.

Lemma isPR_cov_rec (g : nat -> nat -> Vector.t nat n -> nat)
  (PR_g : isPR (S (S n)) (fun v => g (v !! FZ) (v !! FS FZ) (V.tail (V.tail v))))
  : isPR (S n) (fun v => cov_rec g (V.head v) (V.tail v)).
Proof.
  assert (HIST : isPR (S n) (fun v => cov_hist g (V.head v) (V.tail v))).
  { eapply isPR_ext with (f := fun v => primRec_fun (fun _ => 0) (fun w => lcode_cons (g (w !! FZ) (w !! FS FZ) (V.tail (V.tail w))) (w !! FS FZ)) (V.head v) (V.tail v)).
    - eapply isPR_primRec; [eapply isPR_const | ].
      eapply isPR2_compose with (f := lcode_cons) (g1 := fun w => g (w !! FZ) (w !! FS FZ) (V.tail (V.tail w))) (g2 := fun w => w !! FS FZ); [exact isPR2_lcode_cons | exact PR_g | eapply isPR_proj].
    - introVCons k xs. simpl. induction k as [ | k IH]; simpl.
      + reflexivity.
      + rewrite IH. reflexivity.
  }
  unfold cov_rec. eapply isPR_ext with (f := fun v => (fun w => g (w !! FZ) (w !! FS FZ) (V.tail (V.tail w))) (V.head v :: cov_hist g (V.head v) (V.tail v) :: V.tail v)).
  - eapply isPR_compose with (gs := fun v => V.head v :: cov_hist g (V.head v) (V.tail v) :: V.tail v) (h := fun w => g (w !! FZ) (w !! FS FZ) (V.tail (V.tail w))); [ | exact PR_g]. eapply isPRs_cons; [eapply isPR_head | ]. eapply isPRs_cons; [exact HIST | eapply isPRs_tail].
  - intros v. reflexivity.
Defined.

End COURSE_OF_VALUES.

Lemma isPR3_hist_get
  : isPR3 hist_get.
Proof.
  unfold isPR3, hist_get. eapply isPR2_compose with (f := lcode_nth) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FS FZ - S (v !! FS (FS FZ))); [exact isPR2_lcode_nth | eapply isPR_proj | ].
  eapply isPR2_compose with (f := Nat.sub) (g1 := fun v => v !! FS FZ) (g2 := fun v => S (v !! FS (FS FZ))); [exact isPR2_sub | eapply isPR_proj | ].
  eapply isPR1_compose with (f := S) (g := fun v => v !! FS (FS FZ)); [exact isPR1_succ | eapply isPR_proj].
Defined.

(** * Recursion on list codes *)

Section LIST_RECURSION.

Context {n : nat}.

Definition lrec (g0 : Vector.t nat n -> nat) (g1 : nat -> nat -> nat -> Vector.t nat n -> nat) : nat -> Vector.t nat n -> nat :=
  cov_rec (fun c => fun H => fun xs => if0 c (g0 xs) (g1 (lcode_hd c) (lcode_tl c) (hist_get H c (lcode_tl c)) xs)).

Corollary lrec_nil (g0 : Vector.t nat n -> nat) (g1 : nat -> nat -> nat -> Vector.t nat n -> nat) (xs : Vector.t nat n)
  : lrec g0 g1 0 xs = g0 xs.
Proof.
  reflexivity.
Qed.

Lemma lrec_cons (g0 : Vector.t nat n -> nat) (g1 : nat -> nat -> nat -> Vector.t nat n -> nat) (x : nat) (c : nat) (xs : Vector.t nat n)
  : lrec g0 g1 (lcode_cons x c) xs = g1 x c (lrec g0 g1 c xs) xs.
Proof.
  unfold lrec. unfold cov_rec at 1. cbv beta.
  change (if0 (lcode_cons x c) ?y ?z) with z.
  rewrite lcode_hd_cons. rewrite lcode_tl_cons.
  rewrite hist_get_spec; [reflexivity | eapply lcode_cons_gt].
Qed.

Lemma isPR_lrec (g0 : Vector.t nat n -> nat) (g1 : nat -> nat -> nat -> Vector.t nat n -> nat)
  (PR0 : isPR n g0)
  (PR1 : isPR (S (S (S n))) (fun v => g1 (v !! FZ) (v !! FS FZ) (v !! FS (FS FZ)) (V.tail (V.tail (V.tail v)))))
  : isPR (S n) (fun v => lrec g0 g1 (V.head v) (V.tail v)).
Proof.
  unfold lrec. eapply isPR_cov_rec. cbv beta.
  eapply isPR3_compose with (f := if0) (g1 := fun v => v !! FZ) (g2 := fun v => g0 (V.tail (V.tail v))) (g3 := fun v => g1 (lcode_hd (v !! FZ)) (lcode_tl (v !! FZ)) (hist_get (v !! FS FZ) (v !! FZ) (lcode_tl (v !! FZ))) (V.tail (V.tail v))).
  - exact isPR3_if0.
  - eapply isPR_proj.
  - eapply isPR_compose with (gs := fun v => V.tail (V.tail v)) (h := g0); [eapply isPRs_tail2 | exact PR0].
  - eapply isPR_ext with (f := fun v => (fun w => g1 (w !! FZ) (w !! FS FZ) (w !! FS (FS FZ)) (V.tail (V.tail (V.tail w)))) (lcode_hd (v !! FZ) :: lcode_tl (v !! FZ) :: hist_get (v !! FS FZ) (v !! FZ) (lcode_tl (v !! FZ)) :: V.tail (V.tail v))).
    + eapply isPR_compose with (gs := fun v => lcode_hd (v !! FZ) :: lcode_tl (v !! FZ) :: hist_get (v !! FS FZ) (v !! FZ) (lcode_tl (v !! FZ)) :: V.tail (V.tail v)) (h := fun w => g1 (w !! FZ) (w !! FS FZ) (w !! FS (FS FZ)) (V.tail (V.tail (V.tail w)))); [ | exact PR1].
      eapply isPRs_cons.
      { eapply isPR1_compose with (f := lcode_hd) (g := fun v => v !! FZ); [exact isPR1_lcode_hd | eapply isPR_proj]. }
      eapply isPRs_cons.
      { eapply isPR1_compose with (f := lcode_tl) (g := fun v => v !! FZ); [exact isPR1_lcode_tl | eapply isPR_proj]. }
      eapply isPRs_cons; [ | eapply isPRs_tail2].
      eapply isPR3_compose with (f := hist_get) (g1 := fun v => v !! FS FZ) (g2 := fun v => v !! FZ) (g3 := fun v => lcode_tl (v !! FZ)); [exact isPR3_hist_get | eapply isPR_proj | eapply isPR_proj | ].
      eapply isPR1_compose with (f := lcode_tl) (g := fun v => v !! FZ); [exact isPR1_lcode_tl | eapply isPR_proj].
    + intros v. reflexivity.
Defined.

Definition lcode_map (f : nat -> Vector.t nat n -> nat) : nat -> Vector.t nat n -> nat :=
  lrec (fun _ => 0) (fun x => fun _ => fun acc => fun xs => lcode_cons (f x xs) acc).

Lemma lcode_map_encode (f : nat -> Vector.t nat n -> nat) (ys : list nat) (xs : Vector.t nat n)
  : lcode_map f (encode_list id ys) xs = encode_list id (List.map (fun y => f y xs) ys).
Proof.
  induction ys as [ | y ys IH]; [reflexivity | ].
  rewrite encode_list_cons. unfold lcode_map. rewrite lrec_cons. simpl List.map. rewrite encode_list_cons. f_equal. exact IH.
Qed.

Lemma isPR_lcode_map (f : nat -> Vector.t nat n -> nat)
  (PR_f : isPR (S n) (fun v => f (V.head v) (V.tail v)))
  : isPR (S n) (fun v => lcode_map f (V.head v) (V.tail v)).
Proof.
  unfold lcode_map. eapply isPR_lrec.
  - eapply isPR_const.
  - eapply isPR2_compose with (f := lcode_cons) (g1 := fun v => f (v !! FZ) (V.tail (V.tail (V.tail v)))) (g2 := fun v => v !! FS (FS FZ)); [exact isPR2_lcode_cons | | eapply isPR_proj].
    eapply isPR_ext with (f := fun v => (fun w => f (V.head w) (V.tail w)) (v !! FZ :: V.tail (V.tail (V.tail v)))).
    + eapply isPR_compose with (gs := fun v => v !! FZ :: V.tail (V.tail (V.tail v))) (h := fun w => f (V.head w) (V.tail w)); [ | exact PR_f]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_tail3].
    + intros v. reflexivity.
Defined.

Definition lcode_existsb (p : nat -> Vector.t nat n -> bool) (c : nat) (xs : Vector.t nat n) : bool :=
  Nat.ltb 0 (lrec (fun _ => 0) (fun x => fun _ => fun acc => fun xs => if p x xs then 1 else acc) c xs).

Lemma lcode_existsb_encode (p : nat -> Vector.t nat n -> bool) (ys : list nat) (xs : Vector.t nat n)
  : lcode_existsb p (encode_list id ys) xs = true <-> (exists y : nat, List.In y ys /\ p y xs = true).
Proof.
  unfold lcode_existsb. induction ys as [ | y ys IH].
  - simpl. split.
    + intros H. discriminate H.
    + intros (y & [] & _).
  - rewrite encode_list_cons. rewrite lrec_cons. destruct (p y xs) eqn: E.
    + split.
      * intros _. exists y. split; [now left | exact E].
      * intros _. reflexivity.
    + rewrite IH. split.
      * intros (y' & IN & TRUE). exists y'. split; [now right | exact TRUE].
      * intros (y' & [EQ | IN] & TRUE).
        { subst y'. congruence. }
        { exists y'. split; [exact IN | exact TRUE]. }
Qed.

Lemma isPR_lcode_existsb (p : nat -> Vector.t nat n -> bool)
  (PR_p : isPR (S n) (fun v => Nat.b2n (p (V.head v) (V.tail v))))
  : isPR (S n) (fun v => Nat.b2n (lcode_existsb p (V.head v) (V.tail v))).
Proof.
  unfold lcode_existsb. eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.ltb x y)) (g1 := fun _ => 0) (g2 := fun v => lrec (fun _ => 0) (fun x => fun _ => fun acc => fun xs => if p x xs then 1 else acc) (V.head v) (V.tail v)); [exact isPR2_ltb | eapply isPR_const | ].
  eapply isPR_lrec.
  - eapply isPR_const.
  - eapply isPR_if with (b := fun v => p (v !! FZ) (V.tail (V.tail (V.tail v)))) (f := fun _ => 1) (g := fun v => v !! FS (FS FZ)); [ | eapply isPR_const | eapply isPR_proj].
    eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (p (V.head w) (V.tail w))) (v !! FZ :: V.tail (V.tail (V.tail v)))).
    + eapply isPR_compose with (gs := fun v => v !! FZ :: V.tail (V.tail (V.tail v))) (h := fun w => Nat.b2n (p (V.head w) (V.tail w))); [ | exact PR_p]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_tail3].
    + intros v. reflexivity.
Defined.

Definition lcode_forallb (p : nat -> Vector.t nat n -> bool) (c : nat) (xs : Vector.t nat n) : bool :=
  negb (lcode_existsb (fun y => fun xs => negb (p y xs)) c xs).

Lemma lcode_forallb_encode (p : nat -> Vector.t nat n -> bool) (ys : list nat) (xs : Vector.t nat n)
  : lcode_forallb p (encode_list id ys) xs = true <-> (forall y : nat, List.In y ys -> p y xs = true).
Proof.
  unfold lcode_forallb. rewrite negb_true_iff. split.
  - intros H y IN. destruct (p y xs) eqn: E; [reflexivity | ].
    enough (ENOUGH : lcode_existsb (fun y => fun xs => negb (p y xs)) (encode_list id ys) xs = true) by congruence.
    rewrite lcode_existsb_encode. exists y. split; [exact IN | ]. rewrite E. reflexivity.
  - intros H. destruct (lcode_existsb (fun y => fun xs => negb (p y xs)) (encode_list id ys) xs) eqn: E; [ | reflexivity].
    rewrite lcode_existsb_encode in E. destruct E as (y & IN & NEG). rewrite H in NEG; [discriminate | exact IN].
Qed.

Lemma isPR_lcode_forallb (p : nat -> Vector.t nat n -> bool)
  (PR_p : isPR (S n) (fun v => Nat.b2n (p (V.head v) (V.tail v))))
  : isPR (S n) (fun v => Nat.b2n (lcode_forallb p (V.head v) (V.tail v))).
Proof.
  unfold lcode_forallb. eapply isPR_negb with (b := fun v => lcode_existsb (fun y => fun xs => negb (p y xs)) (V.head v) (V.tail v)).
  eapply isPR_lcode_existsb with (p := fun y => fun xs => negb (p y xs)).
  eapply isPR_negb with (b := fun v => p (V.head v) (V.tail v)). exact PR_p.
Defined.

End LIST_RECURSION.

Definition lcode_length (c : nat) : nat :=
  lrec (n := 0) (fun _ => 0) (fun _ => fun _ => fun acc => fun _ => S acc) c [].

Lemma lcode_length_encode (xs : list nat)
  : lcode_length (encode_list id xs) = List.length xs.
Proof.
  induction xs as [ | x xs IH]; [reflexivity | ].
  rewrite encode_list_cons. unfold lcode_length. rewrite lrec_cons. simpl List.length. f_equal. exact IH.
Qed.

Lemma isPR1_lcode_length
  : isPR1 lcode_length.
Proof.
  unfold isPR1, lcode_length. eapply isPR_ext with (f := fun v => lrec (n := 0) (fun _ => 0) (fun _ => fun _ => fun acc => fun _ => S acc) (V.head v) (V.tail v)).
  - eapply isPR_lrec; [eapply isPR_const | ].
    eapply isPR1_compose with (f := S) (g := fun v => v !! FS (FS FZ)); [exact isPR1_succ | eapply isPR_proj].
  - introVCons x v. revert v. introVNil. reflexivity.
Defined.

Definition lcode_app (c : nat) (d : nat) : nat :=
  lrec (n := 1) (fun v => v !! FZ) (fun x => fun _ => fun acc => fun _ => lcode_cons x acc) c [d].

Lemma lcode_app_encode (xs : list nat) (ys : list nat)
  : lcode_app (encode_list id xs) (encode_list id ys) = encode_list id (List.app xs ys).
Proof.
  induction xs as [ | x xs IH]; [reflexivity | ].
  rewrite encode_list_cons. unfold lcode_app. rewrite lrec_cons. simpl List.app. rewrite encode_list_cons. f_equal. exact IH.
Qed.

Lemma isPR2_lcode_app
  : isPR2 lcode_app.
Proof.
  unfold isPR2, lcode_app. eapply isPR_ext with (f := fun v => (fun w => lrec (n := 1) (fun v => v !! FZ) (fun x => fun _ => fun acc => fun _ => lcode_cons x acc) (V.head w) (V.tail w)) (v !! FZ :: v !! FS FZ :: [])).
  - eapply isPR_compose with (gs := fun v => v !! FZ :: v !! FS FZ :: []) (h := fun w => lrec (n := 1) (fun v => v !! FZ) (fun x => fun _ => fun acc => fun _ => lcode_cons x acc) (V.head w) (V.tail w)).
    { eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil]. }
    eapply isPR_lrec; [eapply isPR_proj | ].
    eapply isPR2_compose with (f := lcode_cons) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FS (FS FZ)); [exact isPR2_lcode_cons | eapply isPR_proj | eapply isPR_proj].
  - intros v. reflexivity.
Defined.

Definition lcode_memb (x : nat) (c : nat) : bool :=
  lcode_existsb (n := 1) (fun y => fun v => Nat.eqb y (v !! FZ)) c [x].

Lemma lcode_memb_encode (x : nat) (xs : list nat)
  : lcode_memb x (encode_list id xs) = true <-> List.In x xs.
Proof.
  unfold lcode_memb. rewrite lcode_existsb_encode. split.
  - intros (y & IN & EQ). simpl in EQ. rewrite Nat.eqb_eq in EQ. subst y. exact IN.
  - intros IN. exists x. split; [exact IN | exact (Nat.eqb_refl x)].
Qed.

Lemma isPR2_lcode_memb
  : isPR2 (fun x => fun c => Nat.b2n (lcode_memb x c)).
Proof.
  unfold isPR2, lcode_memb. eapply isPR_ext with (f := fun v => (fun w => Nat.b2n (lcode_existsb (n := 1) (fun y => fun v => Nat.eqb y (v !! FZ)) (V.head w) (V.tail w))) (v !! FS FZ :: v !! FZ :: [])).
  - eapply isPR_compose with (gs := fun v => v !! FS FZ :: v !! FZ :: []) (h := fun w => Nat.b2n (lcode_existsb (n := 1) (fun y => fun v => Nat.eqb y (v !! FZ)) (V.head w) (V.tail w))).
    { eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil]. }
    eapply isPR_lcode_existsb.
    eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.eqb x y)) (g1 := fun v => V.head v) (g2 := fun v => V.tail v !! FZ); [exact isPR2_eqb | eapply isPR_head | eapply isPR_tail_nth].
  - intros v. reflexivity.
Defined.

Definition lcode_max (c : nat) : nat :=
  lrec (n := 0) (fun _ => 0) (fun x => fun _ => fun acc => fun _ => Nat.max x acc) c [].

Lemma lcode_max_encode (xs : list nat)
  : lcode_max (encode_list id xs) = maxs xs.
Proof.
  induction xs as [ | x xs IH]; [reflexivity | ].
  rewrite encode_list_cons. unfold lcode_max. rewrite lrec_cons. unfold maxs. simpl List.fold_right. f_equal. exact IH.
Qed.

Lemma isPR1_lcode_max
  : isPR1 lcode_max.
Proof.
  unfold isPR1, lcode_max. eapply isPR_ext with (f := fun v => lrec (n := 0) (fun _ => 0) (fun x => fun _ => fun acc => fun _ => Nat.max x acc) (V.head v) (V.tail v)).
  - eapply isPR_lrec; [eapply isPR_const | ].
    eapply isPR2_compose with (f := Nat.max) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FS (FS FZ)); [exact isPR2_max | eapply isPR_proj | eapply isPR_proj].
  - introVCons x v. revert v. introVNil. reflexivity.
Defined.

(** * More list-code facts *)

Corollary lcode_cons_gt_hd (x : nat) (c : nat)
  : x < lcode_cons x c.
Proof.
  unfold lcode_cons, cpInv. pose proof (sum_from_0_to_ge (x + c)) as LE. lia.
Qed.

Corollary lcode_hd_lt (c : nat)
  (POS : 0 < c)
  : lcode_hd c < c.
Proof.
  unfold lcode_hd. rewrite cp_fst_cp. destruct c as [ | c']; [lia | ]. simpl Nat.pred. pose proof (fst_cp_le c') as LE. lia.
Qed.

Corollary lcode_tl_lt' (c : nat)
  (POS : 0 < c)
  : lcode_tl c < c.
Proof.
  unfold lcode_tl. rewrite cp_snd_cp. destruct c as [ | c']; [lia | ]. simpl Nat.pred. pose proof (snd_cp_le c') as LE. lia.
Qed.

Lemma lcode_cons_hd_tl (c : nat)
  (POS : 0 < c)
  : lcode_cons (lcode_hd c) (lcode_tl c) = c.
Proof.
  unfold lcode_cons, lcode_hd, lcode_tl. destruct c as [ | c']; [lia | ]. simpl Nat.pred.
  rewrite cp_fst_cp. rewrite cp_snd_cp. rewrite cpInv_leftInv. reflexivity.
Qed.

Lemma lcode_is_list (c : nat)
  : exists xs : list nat, c = encode_list id xs.
Proof.
  induction (lt_wf c) as [c _ IH]. destruct c as [ | c'].
  - exists List.nil. reflexivity.
  - assert (POS : 0 < S c') by lia. obtain LT with POS by lcode_tl_lt'. obtain [xs EQ] with LT by IH.
    exists (List.cons (lcode_hd (S c')) xs). rewrite encode_list_cons. rewrite <- EQ. symmetry. eapply lcode_cons_hd_tl. lia.
Qed.

Lemma lcode_nth_le_encode (xs : list nat) (k : nat)
  : List.nth k xs 0 <= encode_list id xs.
Proof.
  revert k. induction xs as [ | x xs IH]; intros k.
  - destruct k as [ | k]; reflexivity.
  - rewrite encode_list_cons. destruct k as [ | k]; simpl List.nth.
    + pose proof (lcode_cons_gt_hd x (encode_list id xs)) as LT. lia.
    + pose proof (IH k) as LE. pose proof (lcode_cons_gt x (encode_list id xs)) as LT. lia.
Qed.

Corollary lcode_nth_le (c : nat) (k : nat)
  : lcode_nth c k <= c.
Proof.
  pose proof (lcode_is_list c) as [xs EQ]. subst c. rewrite lcode_nth_encode. eapply lcode_nth_le_encode.
Qed.

Lemma lcode_nth_lt (c : nat) (k : nat)
  (POS : 0 < c)
  : lcode_nth c k < c.
Proof.
  pose proof (lcode_is_list c) as [xs EQ]. subst c. rewrite lcode_nth_encode.
  destruct xs as [ | x xs]; [contradiction (Nat.lt_irrefl 0 POS) | ]. rewrite encode_list_cons. destruct k as [ | k]; simpl List.nth.
  - eapply lcode_cons_gt_hd.
  - pose proof (lcode_nth_le_encode xs k) as LE. pose proof (lcode_cons_gt x (encode_list id xs)) as LT. lia.
Qed.

Definition lcode_remove (y : nat) (c : nat) : nat :=
  lrec (n := 1) (fun _ => 0) (fun x => fun _ => fun acc => fun v => if Nat.eqb x (v !! FZ) then acc else lcode_cons x acc) c [y].

Lemma lcode_remove_encode (eq_dec : forall x : nat, forall y : nat, {x = y} + {x <> y}) (y : nat) (xs : list nat)
  : lcode_remove y (encode_list id xs) = encode_list id (List.remove eq_dec y xs).
Proof.
  induction xs as [ | x xs IH]; [reflexivity | ].
  rewrite encode_list_cons. unfold lcode_remove. rewrite lrec_cons. simpl List.remove. simpl V.nth.
  destruct (eq_dec y x) as [EQ | NE].
  - subst x. rewrite Nat.eqb_refl. exact IH.
  - destruct (Nat.eqb x y) eqn: E.
    { rewrite Nat.eqb_eq in E. congruence. }
    rewrite encode_list_cons. f_equal. exact IH.
Qed.

Lemma isPR2_lcode_remove
  : isPR2 lcode_remove.
Proof.
  unfold isPR2, lcode_remove. eapply isPR_ext with (f := fun v => (fun w => lrec (n := 1) (fun _ => 0) (fun x => fun _ => fun acc => fun v => if Nat.eqb x (v !! FZ) then acc else lcode_cons x acc) (V.head w) (V.tail w)) (v !! FS FZ :: v !! FZ :: [])).
  - eapply isPR_compose with (gs := fun v => v !! FS FZ :: v !! FZ :: []) (h := fun w => lrec (n := 1) (fun _ => 0) (fun x => fun _ => fun acc => fun v => if Nat.eqb x (v !! FZ) then acc else lcode_cons x acc) (V.head w) (V.tail w)).
    { eapply isPRs_cons; [eapply isPR_proj | ]. eapply isPRs_cons; [eapply isPR_proj | eapply isPRs_nil]. }
    eapply isPR_lrec; [eapply isPR_const | ].
    eapply isPR_if with (b := fun v => Nat.eqb (v !! FZ) (V.tail (V.tail (V.tail v)) !! FZ)) (f := fun v => v !! FS (FS FZ)) (g := fun v => lcode_cons (v !! FZ) (v !! FS (FS FZ))).
    + eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.eqb x y)) (g1 := fun v => v !! FZ) (g2 := fun v => V.tail (V.tail (V.tail v)) !! FZ); [exact isPR2_eqb | eapply isPR_proj | ].
      eapply isPR_ext with (f := fun v => v !! FS (FS (FS FZ))); [eapply isPR_proj | ].
      introVCons a v. revert v. introVCons b v. revert v. introVCons c v. reflexivity.
    + eapply isPR_proj.
    + eapply isPR2_compose with (f := lcode_cons) (g1 := fun v => v !! FZ) (g2 := fun v => v !! FS (FS FZ)); [exact isPR2_lcode_cons | eapply isPR_proj | eapply isPR_proj].
  - intros v. reflexivity.
Defined.

Lemma isPR_tail_head (n : nat)
  : isPR (S (S n)) (fun v => V.head (V.tail v)).
Proof.
  eapply isPR_ext with (f := fun v => v !! FS FZ); [eapply isPR_proj | ].
  introVCons x xs. revert xs. introVCons y xs. reflexivity.
Defined.

Lemma isPR_tail3_nth (n : nat) (i : Fin.t n)
  : isPR (S (S (S n))) (fun v => V.tail (V.tail (V.tail v)) !! i).
Proof.
  eapply isPR_ext with (f := fun v => v !! FS (FS (FS i))); [eapply isPR_proj | ].
  introVCons x xs. revert xs. introVCons y xs. revert xs. introVCons z xs. reflexivity.
Defined.

Lemma isPR1_pow (b : nat)
  : isPR1 (Nat.pow b).
Proof.
  unfold isPR1. eapply isPR_ext with (f := fun v => primRec1 1 (fun _ => fun acc => b * acc) (v !! FZ)).
  - eapply isPR1_primRec. unfold isPR2. eapply isPR2_compose with (f := Nat.mul) (g1 := fun _ => b) (g2 := fun v => v !! FS FZ); [exact isPR2_mul | eapply isPR_const | eapply isPR_proj].
  - intros v. generalize (v !! FZ) as k. intros k. induction k as [ | k IH]; simpl.
    + reflexivity.
    + rewrite IH. reflexivity.
Defined.

(** * Comparisons of primitive recursive values *)

Corollary isPR_ltb (n : nat) (f : Vector.t nat n -> nat) (g : Vector.t nat n -> nat)
  (PR_f : isPR n f)
  (PR_g : isPR n g)
  : isPR n (fun xs => Nat.b2n (Nat.ltb (f xs) (g xs))).
Proof.
  eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.ltb x y)); [exact isPR2_ltb | exact PR_f | exact PR_g].
Defined.

Corollary isPR_leb (n : nat) (f : Vector.t nat n -> nat) (g : Vector.t nat n -> nat)
  (PR_f : isPR n f)
  (PR_g : isPR n g)
  : isPR n (fun xs => Nat.b2n (Nat.leb (f xs) (g xs))).
Proof.
  eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.leb x y)); [exact isPR2_leb | exact PR_f | exact PR_g].
Defined.

Corollary isPR_eqb (n : nat) (f : Vector.t nat n -> nat) (g : Vector.t nat n -> nat)
  (PR_f : isPR n f)
  (PR_g : isPR n g)
  : isPR n (fun xs => Nat.b2n (Nat.eqb (f xs) (g xs))).
Proof.
  eapply isPR2_compose with (f := fun x => fun y => Nat.b2n (Nat.eqb x y)); [exact isPR2_eqb | exact PR_f | exact PR_g].
Defined.

Corollary isPR_lcode_memb (n : nat) (f : Vector.t nat n -> nat) (g : Vector.t nat n -> nat)
  (PR_f : isPR n f)
  (PR_g : isPR n g)
  : isPR n (fun xs => Nat.b2n (lcode_memb (f xs) (g xs))).
Proof.
  eapply isPR2_compose with (f := fun x => fun c => Nat.b2n (lcode_memb x c)); [exact isPR2_lcode_memb | exact PR_f | exact PR_g].
Defined.

(** * Automation

  [auto 30 with pr] proves [isPR n (fun xs => e)] when [e] is built from
  projections, constants, the arithmetic above, [if]/[&&]/[||]/[negb] on
  comparisons, pairing and list-code operations.
*)

Create HintDb pr.

#[global] Hint Resolve isPR_proj isPR_head isPR_tail_nth isPR_tail2_nth isPR_tail3_nth isPR_tail_head isPR_const isPR_b2n_const : pr.
#[global] Hint Resolve isPR1_succ isPR1_id isPR1_pred isPR1_sum_from_0_to isPR1_cp_s isPR1_cp_fst isPR1_cp_snd isPR1_lcode_hd isPR1_lcode_tl isPR1_lcode_length isPR1_lcode_max isPR1_pow : pr.
#[global] Hint Resolve isPR2_add isPR2_mul isPR2_sub isPR2_max isPR2_min isPR2_cpInv isPR2_lcode_cons isPR2_lcode_drop isPR2_lcode_nth isPR2_lcode_app isPR2_lcode_remove : pr.
#[global] Hint Resolve isPR3_if0 isPR3_hist_get : pr.
#[global] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (Nat.ltb _ _))) => simple eapply isPR_ltb : pr.
#[global] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (Nat.leb _ _))) => simple eapply isPR_leb : pr.
#[global] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (Nat.eqb _ _))) => simple eapply isPR_eqb : pr.
#[global] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (lcode_memb _ _))) => simple eapply isPR_lcode_memb : pr.
#[global] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (_ && _))) => simple eapply isPR_andb : pr.
#[global] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (_ || _))) => simple eapply isPR_orb : pr.
#[global] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (negb _))) => simple eapply isPR_negb : pr.
#[global] Hint Extern 1 (isPR _ (fun _ => if _ then _ else _)) => simple eapply isPR_if : pr.
#[global] Hint Extern 4 (isPR _ (fun _ => _ _)) => simple eapply isPR1_compose : pr.
#[global] Hint Extern 5 (isPR _ (fun _ => _ _ _)) => simple eapply isPR2_compose : pr.
#[global] Hint Extern 6 (isPR _ (fun _ => _ _ _ _)) => simple eapply isPR3_compose : pr.
#[global] Hint Extern 7 (isPR _ (fun _ => _ _ _ _ _)) => simple eapply isPR4_compose : pr.

Example isPR_automation_test
  : isPR 2 (fun v => if Nat.ltb (v !! FZ) (lcode_hd (v !! FS FZ)) then lcode_cons (v !! FZ) (v !! FS FZ) else Nat.b2n (Nat.eqb (v !! FZ) 3 && negb (lcode_memb 1 (v !! FS FZ))) + hist_get (v !! FS FZ) (v !! FZ) (cp_fst (v !! FZ))).
Proof.
  auto 30 with pr.
Qed.
