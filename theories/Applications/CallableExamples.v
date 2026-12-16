Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Category.
Require Import PnV.Data.Vector.
Require Import PnV.Data.FiniteMap.
Require Import PnV.Data.BinaryTrie.
Require Import PnV.Logic.PrimRec.

Module CallableExamples.

Import BinaryTrie.

Example option_call
  : (fun x => (x, x)) .@ (Some 3) = Some (3, 3).
Proof.
  reflexivity.
Qed.

Example vector_call {A : Type} {n : nat} (xs : Vector.t A n) (i : Fin.t n)
  : xs .@ i = xs !! i.
Proof.
  reflexivity.
Qed.

Example nested_vector_call {A : Type} {n : nat} {n' : nat} (rows : Vector.t (Vector.t A n') n) (i : Fin.t n) (i' : Fin.t n')
  : rows .@ i .@ i' = (rows !! i) !! i'.
Proof.
  reflexivity.
Qed.

Section CATEGORY.

Context {Dom : CAT.isCategory} {Cod : CAT.isCategory} (F : CAT.isCovariantFunctor Dom Cod).

Example functor_on_objects (A : Dom.(CAT.ob))
  : F .@ A = F.(CAT.map_ob) A.
Proof.
  reflexivity.
Qed.

Example functor_on_morphisms (A : Dom.(CAT.ob)) (A' : Dom.(CAT.ob)) (h : Dom.(CAT.hom) A A')
  : F .@ h = F.(CAT.map_hom) h.
Proof.
  reflexivity.
Qed.

End CATEGORY.

Example run_state_call {S : Type} {M : Type -> Type} {X : Type} (m : B.stateT S M X) (s : S)
  : m .@ s = B.runStateT m s.
Proof.
  reflexivity.
Qed.

Example run_state_constructor {S : Type} {M : Type -> Type} {X : Type} (run : S -> M (X * S)%type) (s : S)
  : (B.StateT run) .@ s = run s.
Proof.
  reflexivity.
Qed.

Example run_state_bind {S : Type} {M : Type -> Type} {MONAD : isMonad M} {X : Type} {X' : Type} (m : B.stateT S M X) (k : X -> B.stateT S M X') (s : S)
  : (bind m k) .@ s = bind (m .@ s) (fun '(x, s') => (k x) .@ s').
Proof.
  reflexivity.
Qed.

Section FINITE_MAP.

Context {K : Type} {V : Type} {V' : Type} {PROSET : isProset K} {ORD : hsOrd K} {SETOID : isSetoid V}.

Example lookup_call (m : fpmap K V) (k : K)
  : m .@ k = FPM.lookup k m.
Proof.
  reflexivity.
Qed.

Example lookup_after_insert (m : fpmap K V) (k : K) (v : V)
  : (FPM.insert k v m) .@ k = Some v.
Proof.
  exact (FPM.lookup_insert_eq k v m).
Qed.

Example lookup_in_vector {n : nat} (ms : Vector.t (fpmap K V) n) (i : Fin.t n) (k : K)
  : ms .@ i .@ k = FPM.lookup k (ms !! i).
Proof.
  reflexivity.
Qed.

Example map_after_lookup (f : V -> V') (m : fpmap K V) (k : K)
  : (FPM.map f m) .@ k = f .@ (m .@ k).
Proof.
  exact (FPM.lookup_map f m k).
Qed.

Example lookup_extensional (m : fpmap K V) (m' : fpmap K V)
  : m == m' <-> (forall k : K, m .@ k == m' .@ k).
Proof.
  exact (FPM.fpmap_eq_spec m m').
Qed.

Example lookup_uses_setoid (m : fpmap K V) (m' : fpmap K V) (k : K)
  : (m .@ k == m' .@ k) = option_eqProp (@eqProp V SETOID) (FPM.lookup k m) (FPM.lookup k m').
Proof.
  reflexivity.
Qed.

Example lookup_uses_eq_lift (m : fpmap K V) (m' : fpmap K V) (k : K)
  : (m .@ k ≈ m' .@ k) = option_eqProp (@eq V) (FPM.lookup k m) (FPM.lookup k m').
Proof.
  reflexivity.
Qed.

End FINITE_MAP.

Section TRIES.

Context {A : Type} (m : NMap.t A) (h : HMap.t A) (i : N) (i' : N).

Example nmap_call
  : m .@ i = NMap.lookup i m.
Proof.
  reflexivity.
Qed.

Example hmap_call
  : h .@ (i, i') = HMap.lookup (i, i') h.
Proof.
  reflexivity.
Qed.

End TRIES.

Example nmap_unit_call
  : (NMap.insert 2%N tt NMap.empty) .@ 2%N = Some tt.
Proof.
  reflexivity.
Qed.

Example hmap_unit_call
  : (HMap.insert (1%N, 2%N) tt HMap.empty) .@ (1%N, 2%N) = Some tt.
Proof.
  reflexivity.
Qed.

Example shared_word_call {A : Type} (w : SharedWord.t A) (i : N)
  : w .@ i = L.nth_error (SharedWord.contents w) (N.to_nat i).
Proof.
  exact (SharedWord.nth_spec w i).
Qed.

Section PRIMITIVE_RECURSION.

Context {n : nat} {n' : nat}.

Example prim_rec_call (f : PrimRec n) (xs : Vector.t nat n)
  : PrimRecSpec n f xs (f .@ xs).
Proof.
  exact (PrimRecSpec_complete n f xs).
Qed.

Example prim_recs_call (fs : PrimRecs n n') (xs : Vector.t nat n)
  : PrimRecsSpec n n' fs xs (fs .@ xs).
Proof.
  exact (PrimRecsSpec_complete n n' fs xs).
Qed.

Example prim_recs_entry (fs : PrimRecs n n') (xs : Vector.t nat n) (i : Fin.t n')
  : fs .@ xs .@ i = V.map (eval_vec xs) (runPrimRecs fs) !! i.
Proof.
  reflexivity.
Qed.

End PRIMITIVE_RECURSION.

Example succ_call
  : PR_succ .@ (VCons 0 4 VNil) = 5.
Proof.
  reflexivity.
Qed.

End CallableExamples.
