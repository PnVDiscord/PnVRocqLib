Require Import PnV.Prelude.Prelude.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.

#[global] Notation "E '~~>' F" := (forall X : Type, E X -> F X).

#[local] Set Printing Universes.

Module CAT.

#[local] Obligation Tactic := i.

#[universes(polymorphic=yes), projections(primitive)]
Class isCategory@{u v | } : Type@{max(u + 1, v + 1)} :=
  { ob : Type@{u}
  ; hom (D : ob) (C : ob) : Type@{v}
  ; compose {A : ob} {B : ob} {C : ob} (g : hom B C) (f : hom A B) : hom A C
  ; id {A : ob} : hom A A
  }.

#[universes(polymorphic=yes), projections(primitive)]
Class isCovariantFunctor@{u1 v1 u2 v2 | } (Dom : isCategory@{u1 v1}) (Cod : isCategory@{u2 v2}) : Type@{max(u1, v1, u2, v2)} :=
  { map_ob : Dom.(ob) -> Cod.(ob)
  ; map_hom {A : Dom.(ob)} {B : Dom.(ob)} (f : Dom.(hom) A B) : Cod.(hom) (map_ob A) (map_ob B)
  }.

#[global, universes(polymorphic=yes)]
Instance map_ob_callable@{u1 v1 u2 v2 f | u1 <= f, v1 <= f, u2 <= f, v2 <= f} {Dom : isCategory@{u1 v1}} {Cod : isCategory@{u2 v2}} : B.callable@{f u1 u2} (isCovariantFunctor@{u1 v1 u2 v2} Dom Cod) (fun F => Dom.(ob)) (fun F => fun _ => Cod.(ob)) :=
  { call (F : isCovariantFunctor@{u1 v1 u2 v2} Dom Cod) := F.(map_ob) }.

#[global, universes(polymorphic=yes)]
Instance map_hom_callable@{u1 v1 u2 v2 f | u1 <= f, v1 <= f, u2 <= f, v2 <= f} {Dom : isCategory@{u1 v1}} {Cod : isCategory@{u2 v2}} {A : Dom.(ob)} {B : Dom.(ob)} : B.callable@{f v1 v2} (isCovariantFunctor@{u1 v1 u2 v2} Dom Cod) (fun F => Dom.(hom) A B) (fun F => fun _ => Cod.(hom) (F.(map_ob) A) (F.(map_ob) B)) :=
  { call (F : isCovariantFunctor@{u1 v1 u2 v2} Dom Cod) := F.(map_hom) }.

#[universes(polymorphic=yes), projections(primitive)]
Class hasCoproduct@{u v | } (C : isCategory@{u v}) : Type@{max(u, v)} :=
  { sum (X : C.(ob)) (Y : C.(ob)) : C.(ob)
  ; inl {X : C.(ob)} {Y : C.(ob)} : C.(hom) X (sum X Y)
  ; inr {X : C.(ob)} {Y : C.(ob)} : C.(hom) Y (sum X Y)
  ; case {X : C.(ob)} {Y : C.(ob)} {Z : C.(ob)} (f : C.(hom) X Z) (g : C.(hom) Y Z) : C.(hom) (sum X Y) Z
  }.

#[universes(polymorphic=yes), projections(primitive)]
Class hasInitial@{u v | } (C : isCategory@{u v}) : Type@{max(u, v)} :=
  { void : C.(ob)
  ; exfalso {X : C.(ob)} : C.(hom) void X
  }.

Section LAW.

#[universes(polymorphic=yes)]
Definition commutes@{d c | } {Src : Type@{d}} {Tgt : Type@{c}} (REL_Src : Src -> Src -> Prop) (REL_Tgt : Tgt -> Tgt -> Prop) (MAP : Src -> Tgt -> Prop) : Prop :=
  forall x : Src, forall y' : Tgt, (exists x' : Src, REL_Src x x' /\ MAP x' y') <-> (exists y : Tgt, MAP x y /\ REL_Tgt y y').

#[universes(polymorphic=yes)]
Class isLawfulCategory@{U_ob | } (CAT : isCategory@{U_ob U_discourse}) {SETOID : forall Dom : CAT.(ob), forall Cod : CAT.(ob), isSetoid (CAT.(hom) Dom Cod)} : Prop :=
  { compose_compatWith_eqProp {A : CAT.(ob)} {B : CAT.(ob)} {C : CAT.(ob)} :: eqPropCompatible2 (CAT.(@compose) A B C)
  ; compose_assoc {A : CAT.(ob)} {B : CAT.(ob)} {C : CAT.(ob)} {D : CAT.(ob)} (h : CAT.(hom) C D) (g : CAT.(hom) B C) (f : CAT.(hom) A B)
    : compose h (compose g f) == compose (compose h g) f
  ; compose_id_l {A : CAT.(ob)} {B : CAT.(ob)} (f : CAT.(hom) A B)
    : compose id f == f
  ; compose_id_r {A : CAT.(ob)} {B : CAT.(ob)} (f : CAT.(hom) A B)
    : compose f id == f
  }.

#[universes(polymorphic=yes)]
Class isLawfulCovariantFunctor@{U_dom U_cod | } {Dom : isCategory@{U_dom U_discourse}} {Cod : isCategory@{U_cod U_discourse}} (FUNCTOR : isCovariantFunctor@{U_dom U_discourse U_cod U_discourse} Dom Cod) {SETOID : forall X : Dom.(ob), forall Y : Dom.(ob), isSetoid (Dom.(hom) X Y)} {liftSETOID : forall X : Dom.(ob), forall Y : Dom.(ob), isSetoid (Dom.(hom) X Y) -> isSetoid (Cod.(hom) (map_ob X) (map_ob Y))} : Prop :=
  { fmap_compose {A : Dom.(ob)} {B : Dom.(ob)} {C : Dom.(ob)} (g : Dom.(hom) B C) (f : Dom.(hom) A B)
    : map_hom (Dom.(@compose) A B C g f) == compose (map_hom g) (map_hom f)
  ; fmap_id {A : Dom.(ob)}
    : map_hom (Dom.(@id) A) == id
  ; fmap_comm {A : Dom.(ob)} {B : Dom.(ob)}
    : commutes eqProp eqProp (fun f : Dom.(hom) A B => fun fmap_f : Cod.(hom) (map_ob A) (map_ob B) => map_hom f == fmap_f)
  }.

End LAW.

Section op.

#[universes(polymorphic=yes)]
Definition op@{u v | } (CAT : isCategory@{u v}) : isCategory@{u v} :=
  {|
    ob := CAT.(ob);
    hom (Cod : CAT.(ob)) (Dom : CAT.(ob)) := CAT.(hom) Dom Cod;
    compose (C : CAT.(ob)) (B : CAT.(ob)) (A : CAT.(ob)) (f : CAT.(hom) A B) (g : CAT.(hom) B C) := CAT.(@compose) A B C g f;
    id (A : CAT.(ob)) := CAT.(@id) A;
  |}.

#[universes(polymorphic=yes)]
Lemma op_isLawfulCategory@{U_ob} {CAT : isCategory@{U_ob U_discourse}} {SETOID : forall Dom : CAT.(ob), forall Cod : CAT.(ob), isSetoid (CAT.(hom) Dom Cod)}
  (CATEGORY_LAW : isLawfulCategory CAT (SETOID := SETOID))
  : isLawfulCategory (op CAT) (SETOID := fun Cod : CAT.(ob) => fun Dom : CAT.(ob) => SETOID Dom Cod).
Proof.
  split; cbn; ii.
  - now rewrite compose_compatWith_eqProp.
  - now rewrite compose_assoc.
  - now rewrite compose_id_r.
  - now rewrite compose_id_l.
Qed.

End op.

Section HASK.

#[local, universes(polymorphic=yes)]
Instance Hask@{u v | v < u} : isCategory@{u v} :=
  { ob := Type@{v}
  ; hom (D : Type@{v}) (C : Type@{v}) := D -> C
  ; compose {A : Type@{v}} {B : Type@{v}} {C : Type@{v}} (g : B -> C) (f : A -> B) := fun x : A => g (f x)
  ; id {A : Type@{v}} := fun x : A => x
  }.

#[local, universes(polymorphic=yes)]
Instance Setoid_on_Hask@{U_ob} (Dom : Hask@{U_ob U_discourse}.(ob)) (Cod : Hask@{U_ob U_discourse}.(ob)) : isSetoid (Hask@{U_ob U_discourse}.(hom) Dom Cod) :=
  pi_isSetoid (fun _ : Dom => mkSetoid_from_eq).

#[global, universes(polymorphic=yes)]
Instance Hask_isLawfulCategory@{u v}
  : isLawfulCategory Hask@{u v} (SETOID := Setoid_on_Hask@{u}).
Proof.
  split; cbv; congruence.
Qed.

#[local, universes(polymorphic=yes)]
Instance Functor_isCovariantFunctor@{u1 v1 u2 v2 | v1 < u1, v2 < u2} (F : Type@{v1} -> Type@{v2}) {F_isFunctor : isFunctor@{v1 v2} F} : isCovariantFunctor@{u1 v1 u2 v2} Hask@{u1 v1} Hask@{u2 v2} :=
  { map_ob := F
  ; map_hom := @fmap@{v1 v2} F F_isFunctor
  }.

#[global, universes(polymorphic=yes)]
Instance Functor_isCovariantFunctor_good@{U_dom U_cod} {F : Type@{U_discourse} -> Type@{U_discourse}} {F_isFunctor : isFunctor@{U_discourse U_discourse} F} {F_isSetoid1 : isSetoid1 F}
  (FUNCTOR_LAWS : FunctorLaws F (FUNCTOR := F_isFunctor) (SETOID1 := F_isSetoid1))
  : isLawfulCovariantFunctor@{U_dom U_cod} (Functor_isCovariantFunctor F) (SETOID := Setoid_on_Hask) (liftSETOID := fun X : Type@{U_discourse} => fun Y : Type@{U_discourse} => fun _ : isSetoid (X -> Y) => pi_isSetoid (fun _ : F X => liftSetoid1 (isSetoid1 := F_isSetoid1) Y mkSetoid_from_eq)).
Proof.
  split; cbn; i.
  - eapply Prelude.fmap_compose.
  - eapply Prelude.fmap_id.
  - red. intros f fmap_f. split.
    + intros (f'&f_EQ&fmap_f_EQ). exists fmap_f. split; eauto with *.
      intros x. rewrite <- fmap_f_EQ with (x := x). eapply Prelude.fmap_lifts_ext_eq; eauto with *.
    + intros (fmap_f'&fmap_f_EQ&fmap_f_EQ'). exists f. split; eauto with *.
      intros x. rewrite -> fmap_f_EQ with (x := x); eauto with *.
Qed.

#[local, universes(polymorphic=yes)]
Instance CovariantFunctor_isFunctor@{u1 v1 u2 v2 | v1 < u1, v2 < u2} (F : isCovariantFunctor@{u1 v1 u2 v2} Hask@{u1 v1} Hask@{u2 v2}) : isFunctor@{v1 v2} F.(map_ob) :=
  @map_hom@{u1 v1 u2 v2} Hask@{u1 v1} Hask@{u2 v2} F.

#[universes(polymorphic=yes)]
Theorem CovariantFunctor_isFunctor_good@{U_dom U_cod} {F : isCovariantFunctor@{U_dom U_discourse U_cod U_discourse} Hask@{U_dom U_discourse} Hask@{U_cod U_discourse}}
  : FunctorLaws map_ob (FUNCTOR := CovariantFunctor_isFunctor F) (SETOID1 := fun X : Type@{U_discourse} => fun _ : isSetoid X => mkSetoid_from_eq) <-> isLawfulCovariantFunctor F (SETOID := Setoid_on_Hask) (liftSETOID := fun X : Type@{U_discourse} => fun Y : Type@{U_discourse} => fun _ : isSetoid (X -> Y) => Setoid_on_Hask (F.(map_ob) X) (F.(map_ob) Y)).
Proof.
  split; intros LAW.
  - destruct F as [F fmap]; split; i.
    + exact (@Prelude.fmap_compose F _ _ LAW A B C f g).
    + exact (@Prelude.fmap_id F _ _ LAW A).
    + intros f fmap_f'. split.
      * intros (f'&f_EQ&fmap_f_EQ). exists (map_hom f); split; reflexivity || eauto with *.
        rewrite <- fmap_f_EQ. exact (@Prelude.fmap_lifts_ext_eq F _ _ LAW _ _ _ _ f_EQ).
      * intros (fmap_f&fmap_f_EQ&fmap_f_EQ'). exists f; split; reflexivity || eauto with *.
        rewrite -> fmap_f_EQ, <- fmap_f_EQ'; reflexivity || eauto with *.
  - split; i.
    + cbv; intros x1 x2 ->; reflexivity || eauto with *.
    + unfold fmap. unfold CovariantFunctor_isFunctor. exact (CAT.fmap_compose g f x).
    + unfold fmap. unfold CovariantFunctor_isFunctor. exact (CAT.fmap_id x).
    + exploit (proj1 (CAT.fmap_comm f1 (fmap f2))).
      { exists f2; split; reflexivity || eauto with *. }
      intros (fmap_f&EQ1&EQ2). rewrite -> EQ1, <- EQ2; reflexivity || eauto with *.
Qed.

End HASK.

End CAT.
