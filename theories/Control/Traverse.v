Require Import PnV.Prelude.X.

(* Keep the recursive call under [bind], so failures skip the remaining input. *)
#[universes(polymorphic=yes)]
Definition traverse_concat@{d c} {M : Type@{d} -> Type@{c}} {MONAD : isMonad@{d c} M} {A : Type@{d}} {A' : Type@{d}} (f : A -> M (list A')) : list A -> M (list A') :=
  fix go (xs : list A) {struct xs} : M (list A') :=
  match xs with
  | [] => pure []
  | x :: xs' => bind (f x) (fun ys : list A' => bind (go xs') (fun ys' : list A' => pure (ys ++ ys')))
  end.

Lemma traverse_concat_option_spec {A : Type} {A' : Type} (f : A -> option (list A')) (xs : list A)
  : traverse_concat f xs = option_map (@L.concat A') (traverse f xs).
Proof.
  induction xs as [ | x xs IH]; simpl.
  - reflexivity.
  - destruct (f x) as [ys | ]; simpl; [ | reflexivity].
    rewrite IH. destruct (traverse f xs); reflexivity.
Qed.

Corollary traverse_concat_option_head_failure {A : Type} {A' : Type} (f : A -> option (list A')) (x : A) (xs : list A)
  (FAILURE : f x = None)
  : traverse_concat f (x :: xs) = None.
Proof.
  simpl. now rewrite FAILURE.
Qed.

Lemma traverse_concat_option_none_iff {A : Type} {A' : Type} (f : A -> option (list A')) (xs : list A)
  : traverse_concat f xs = None <-> (exists x : A, L.In x xs /\ f x = None).
Proof.
  induction xs as [ | x xs IH]; simpl.
  - split; [discriminate | ]. intros (x & IN & FAILURE). contradiction.
  - destruct (f x) as [ys | ] eqn: HEAD; simpl.
    + split.
      * intros FAILURE. destruct (traverse_concat f xs) as [ys' | ] eqn: REST; [discriminate | ].
        obtain (x' & IN & FAILURE') with FAILURE by IH.
        exists x'. split; [now right | exact FAILURE'].
      * intros (x' & [<- | IN] & FAILURE); [congruence | ].
        assert (REST : traverse_concat f xs = None).
        { rewrite IH. now exists x'. }
        now rewrite REST.
    + split; [ | reflexivity]. intros _. exists x. split; [now left | exact HEAD].
Qed.
