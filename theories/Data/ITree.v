(** The definitions itreeF, itree, callE, stateE, itree_trigger,
    itree_isMonadIter, itree_interpret, itree_interpret_mrec, itree_mrec,
    itree_mrec_fix, itree_rec, itree_call, and itree_rec_fix are adapted from
    ITreeDefinition.v, Interp/Interp.v, Interp/Recursion.v, and Events/State.v
    of the Interaction Trees library (https://github.com/DeepSpec/InteractionTrees),
    which is distributed under the following license.

    MIT License

    Copyright (c) 2018 DeepSpec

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
Require Import PnV.Control.Monad.
Require Import PnV.Control.Category.

Declare Scope itree_scope.
Open Scope itree_scope.

Variant itreeF (itree : Type@{U_discourse}) (E : Type@{U_discourse} -> Type@{U_discourse}) (R : Type@{U_discourse}) : Type@{U_discourse} :=
  | RetF (r : R) : itreeF itree E R
  | TauF (t : itree) : itreeF itree E R
  | VisF (X : Type@{U_small}) (e : E X) (k : X -> itree) : itreeF itree E R.

#[global] Arguments RetF {itree} {E}%_type_scope {R}%_type_scope r.
#[global] Arguments TauF {itree} {E}%_type_scope {R}%_type_scope t%_itree_scope.
#[global] Arguments VisF {itree} {E}%_type_scope {R}%_type_scope X%_type_scope e k%_itree_scope.

#[projections(primitive)]
CoInductive itree (E : Type@{U_discourse} -> Type@{U_discourse}) (R : Type@{U_discourse}) : Type@{U_discourse} :=
  go { observe : itreeF (itree E R) E R } as t.

#[global] Arguments go {E}%_type_scope {R}%_type_scope observe.
#[global] Arguments observe {E}%_type_scope {R}%_type_scope t.

Bind Scope itree_scope with itree.
Delimit Scope itree_scope with itree.

Abbreviation Ret r := (go (RetF r)).
Abbreviation Tau t := (go (TauF t)).
Abbreviation Vis X e k := (go (VisF X e k)).

#[universes(template)]
Inductive callE {I : Type} {R : Type} : Type -> Type :=
  | Call : I -> callE R.

#[global] Arguments callE : clear implicits.

#[universes(template)]
Inductive stateE {S : Type} : Type -> Type :=
  | GetS : stateE S
  | PutS : S -> stateE unit.

#[global] Arguments stateE : clear implicits.

Section ITREE_METHOD.

Context {E : Type@{U_discourse} -> Type@{U_discourse}}.

Definition burnTau_with_nat {R : Type@{U_discourse}} : forall fuel : nat, itree E R -> itree E R :=
  fix go (n : nat) (t0 : itree E R) {struct n} : itree E R := 
  match n with
  | O => t0
  | S n' =>
    match t0.(observe) with
    | RetF r => Ret r
    | TauF t => go n' t
    | VisF X e k => Vis X e (fun x => go n' (k x))
    end
  end.

Definition itree_trigger : E ~~> itree E :=
  fun X : Type@{U_small} => fun e : E X => Vis X e (fun x : X => Ret x).

Definition itree_guard {R1 : Type} {R2 : Type} (k0 : R1 -> itree E R2) (CIH : itree E R1 -> itree E R2) (ot0 : itreeF (itree E R1) E R1) : itree E R2 :=
  match ot0 with
  | RetF r => k0 r
  | TauF t => Tau (CIH t)
  | VisF X e k => Vis X e (fun x : X => CIH (k x))
  end.

Definition itree_bind' {R1 : Type} {R2 : Type} (k : R1 -> itree E R2) : forall t : itree E R1, itree E R2 :=
  cofix bind' (t : itree E R1) : itree E R2 := itree_guard (R1 := R1) (R2 := R2) k bind' t.(observe).

#[global]
Instance itree_isMonad : isMonad@{U_discourse U_discourse} (itree E) :=
  { pure {A : Type@{U_discourse}} (x : A) := Ret x
  ; bind {A : Type@{U_discourse}} {B : Type@{U_discourse}} (m : itree E A) (k : A -> itree E B) := itree_bind' (R1 := A) (R2 := B) k m
  }.

#[global]
Instance itree_isMonadIter : isMonadIter (itree E) :=
  fun I : Type => fun R : Type => fun step : I -> itree E (I + R)%type =>
  cofix iter (i : I) : itree E R := bind (isMonad := itree_isMonad) (step i) (B.either (fun i' : I => Tau (iter i')) (fun r : R => Ret r)).

Definition itree_interpret {M : Type -> Type} {M_isMonad : isMonad M} {M_isMonadIter : isMonadIter M} (handler : E ~~> M) : itree E ~~> M :=
  fun R : Type@{U_discourse} =>
  monad_iter (M := M) $ fun t0 : itree E R =>
    match t0.(observe) with
    | RetF r => pure (inr r)
    | TauF t => pure (inl t)
    | VisF X e k => bind (M := M) (handler X e) (fun x : X => pure (inl (k x)))
    end.

Definition callE_handler {I : Type} {R : Type} : forall callee : I -> itree E R, callE I R ~~> itree E :=
  @callE_rect I R (fun X : Type => fun _ : callE I R X => itree E X).

Definition stateE_handler {S : Type} : stateE S ~~> B.stateT S (itree E) :=
  @stateE_rect S (fun X : Type => fun _ : stateE S X => B.stateT S (itree E) X) get put.

End ITREE_METHOD.

Section CATEGORY.

Import CAT.

Let U : Type@{U_cosmos} :=
  Type@{U_discourse}.

#[global]
Instance handlerCat : isCategory@{U_cosmos U_discourse} :=
  { ob := U -> U
  ; hom (E : U -> U) (E' : U -> U) := E ~~> itree E'
  ; compose {E : U -> U} {E' : U -> U} {E'' : U -> U} (h2 : E' ~~> itree E'') (h1 : E ~~> itree E') := fun R : Type@{U_small} => fun e : E R => itree_interpret (E := E') (M := itree E'') h2 R (h1 R e)
  ; id {E : U -> U} := itree_trigger (E := E)
  }.

#[global]
Instance handlerCat_hasCoproduct : hasCoproduct@{U_cosmos U_discourse} handlerCat :=
  { sum := B.sum1
  ; inl {E : U -> U} {E' : U -> U} := fun R : Type@{U_small} => fun e : E R => itree_trigger R (@B.inl1 E E' R e)
  ; inr {E : U -> U} {E' : U -> U} := fun R : Type@{U_small} => fun e : E' R => itree_trigger R (@B.inr1 E E' R e)
  ; case {E : U -> U} {E' : U -> U} {E'' : U -> U} (h1 : E ~~> itree E'') (h2 : E' ~~> itree E'') := fun R : Type@{U_small} => @B.sum1_rect _ _ _ (fun _ : B.sum1 E E' R => itree E'' R) (h1 R) (h2 R)
  }.

#[global]
Instance handlerCat_hasInitial : hasInitial@{U_cosmos U_discourse} handlerCat :=
  { void := B.void1
  ; exfalso {E : U -> U} := fun R : Type@{U_small} => @B.void1_rect _ (fun _ : B.void1 R => itree E R)
  }.

End CATEGORY.

Section RECURSION.

#[local] Abbreviation endo X := (X -> X).

Definition itree_interpret_mrec {E1 : handlerCat.(CAT.ob)} {E2 : handlerCat.(CAT.ob)} (ctx : E1 ~~> itree (E1 +' E2)) : itree (E1 +' E2) ~~> itree E2 :=
  fun R : Type@{U_discourse} =>
  monad_iter (M := itree E2) $ fun t0 : itree (E1 +' E2) R =>
    match t0.(observe) with
    | RetF r => Ret (inr r)
    | TauF t => Ret (inl t)
    | VisF X e k =>
      match e with
      | B.inl1 e1 => Ret (inl (ctx X e1 >>= k))
      | B.inr1 e2 => Vis X e2 (fun x : X => pure (inl (k x)))
      end
    end.

Definition itree_mrec {E : handlerCat.(CAT.ob)} {E' : handlerCat.(CAT.ob)} (ctx : E ~~> itree (E +' E')) : E ~~> itree E' :=
  fun R : Type@{U_discourse} => fun e : E R => itree_interpret_mrec (E1 := E) (E2 := E') ctx R (ctx R e).

Definition itree_mrec_fix {E : handlerCat.(CAT.ob)} {E' : handlerCat.(CAT.ob)} (ctx : endo (E ~~> itree (E +' E'))) : E ~~> itree E' :=
  itree_mrec (E := E) (E' := E') (ctx handlerCat_hasCoproduct.(CAT.inl)).

Definition itree_rec {E : handlerCat.(CAT.ob)} {I : Type} {R : Type} (body : I -> itree (callE I R +' E) R) (arg : I) : itree E R :=
  itree_mrec (E := callE I R) (E' := E) (callE_handler body) R (Call arg).

Definition itree_call {E : handlerCat.(CAT.ob)} {I : Type} {R : Type} (arg : I) : itree (callE I R +' E) R :=
  handlerCat_hasCoproduct.(CAT.inl) R (Call arg).

Definition itree_rec_fix {E : handlerCat.(CAT.ob)} {I : Type} {R : Type} (body : endo (I -> itree (callE I R +' E) R)) : I -> itree E R :=
  itree_rec (E := E) (I := I) (R := R) (body itree_call).

End RECURSION.

Section EXAMPLE.

Import DoNotations.

Context {E : Type -> Type}.

Let fibo : nat -> itree E nat :=
  itree_rec_fix $ fun go => fun n : nat =>
    if eqb n 0 then
      pure 0
    else if eqb n 1 then
      pure 1
    else do
      'x <- go (n - 1)%nat;
      'y <- go (n - 2)%nat;
      ret (x + y)%nat.

End EXAMPLE.
