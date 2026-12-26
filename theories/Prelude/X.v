Require Import Stdlib.NArith.BinNat.
Require Import Stdlib.Strings.String.
Require Export Stdlib.Sorting.Permutation.
Require Export PnV.Prelude.Prelude.
Require Export PnV.Prelude.PnVTacs.
Require Import PnV.Math.DomainTheory.

#[global]
Instance string_hasEqDec : hasEqDec string :=
  String.string_dec.

Definition maybe {A : Type} {B : Type} : B -> (A -> B) -> option A -> B :=
  B.maybe (B := fun _ => B).

Definition either {A : Type} {B : Type} {C : Type} : (A -> C) -> (B -> C) -> (A + B) -> C :=
  B.either (C := fun _ => C).

#[global] Arguments either {A} {B} {C} /.

#[universes(polymorphic=yes)]
Definition MP@{u v | } {A : Type@{u}} {B : Type@{v}} (x : A) (f : A -> B) : B :=
  f x.

#[global] Arguments MP {A} {B} /.

Infix "&" := MP (at level 90, left associativity).

Notation "lhs ≠ rhs" := (~ (lhs = rhs)) : type_scope.

#[universes(polymorphic=yes)]
Class hasUnion@{u | } (A : Type@{u}) : Type@{u} :=
  cup : A -> A -> A.

#[global] Hint Mode hasUnion ! : typeclass_instances.
#[global] Infix "∪" := cup.

#[universes(polymorphic=yes)]
Class hasIntersection@{u | } (A : Type@{u}) : Type@{u} :=
  cap : A -> A -> A.

#[global] Hint Mode hasIntersection ! : typeclass_instances.
#[global] Infix "∩" := cap.

#[universes(polymorphic=yes)]
Class hasEmpty@{u | } (A : Type@{u}) : Type@{u} :=
  emptyset : A.

#[global] Hint Mode hasEmpty ! : typeclass_instances.
#[global] Notation "∅" := emptyset.

Ltac done :=
  des; subst; done!.

Lemma S_lt_S_intro (n : nat) (m : nat)
  (H_lt : n < m)
  : S n < S m.
Proof.
  lia.
Qed.

Lemma inject_pair_eq (A : Type) (B : Type) (x : A) (x' : A) (y : B) (y' : B)
  : (x, y) = (x', y') <-> (x = x' /\ y = y').
Proof.
  split; [intros EQ; split | intros [EQ1 EQ2]]; congruence.
Qed.

#[global] Hint Rewrite inject_pair_eq : simplication_hints.

Definition nonempty {A : Type} (xs : list A) : bool :=
  negb (L.null xs).

Lemma nonempty_exists {A : Type} (xs : list A)
  (NONEMPTY : nonempty xs = true)
  : exists x, L.In x xs.
Proof.
  unfold nonempty in NONEMPTY. destruct xs; done.
Qed.

Lemma nonempty_of_exists {A : Type} (xs : list A) (x : A)
  (IN : L.In x xs)
  : nonempty xs = true.
Proof.
  unfold nonempty. destruct xs; done.
Qed.

#[global]
Instance lnot_dec {P1 : Prop}
  `(P1_dec : B.Decision P1)
  : B.Decision (~ P1).
Proof.
  destruct P1_dec as [P1_yes | P1_no].
  - right. intros H. eapply H. exact P1_yes.
  - left. exact P1_no.
Defined.

#[global]
Instance land_dec {P1 : Prop} {P2 : Prop}
  `(P1_dec : B.Decision P1)
  `(P2_dec : B.Decision P2)
  : B.Decision (P1 /\ P2).
Proof.
  destruct P1_dec as [P1_yes | P1_no].
  - destruct P2_dec as [P2_yes | P2_no].
    + left. exact (conj P1_yes P2_yes).
    + right. intros H. contradiction (P2_no (proj2 H)).
  - right. intros H. contradiction (P1_no (proj1 H)).
Defined.

#[global]
Instance lor_dec {P1 : Prop} {P2 : Prop}
  `(P1_dec : B.Decision P1)
  `(P2_dec : B.Decision P2)
  : B.Decision (P1 \/ P2).
Proof.
  destruct P1_dec as [P1_yes | P1_no].
  - left. exact (or_introl P1_yes).
  - destruct P2_dec as [P2_yes | P2_no].
    + left. exact (or_intror P2_yes).
    + right. intros [H | H]; contradiction.
Defined.

#[global]
Instance falsum_dec
  : B.Decision False.
Proof.
  right. intros H. exact H.
Defined.

Lemma remove_length_lt {A : Type} `{EQ_DEC : hasEqDec A} (x : A) (xs : list A)
  (IN : L.In x xs)
  : length (remove EQ_DEC x xs) < length xs.
Proof.
  revert x IN; induction xs as [ | y ys IH]; simpl; ii.
  - ss!.
  - des_ifs.
    + find ? by remove_length_le; ss!.
    + des; ss!.
Qed.

Theorem NoDup_exists_injective_length {A : Type} {B : Type} `{B_hasEqDec : hasEqDec B} (xs : list A) (ys : list B) (R : A -> B -> Prop)
  (xs_NoDup : NoDup xs)
  (R_total : forall x, L.In x xs -> (exists y, L.In y ys /\ R x y))
  (R_functional : forall x1, forall x2, forall y, L.In x1 xs -> L.In x2 xs -> R x1 y -> R x2 y -> x1 = x2)
  : length xs <= length ys.
Proof.
  revert ys R_total R_functional; induction xs_NoDup as [ | x xs NOT_IN NO_DUP IH]; intros ys TOTAL INJ; simpl; [lia | ].
  pose proof (TOTAL x (or_introl eq_refl)) as (y & IN_Y & R_XY).
  enough (LE : length xs <= length (remove B_hasEqDec y ys)).
  { pose proof (remove_length_lt y ys IN_Y). lia. }
  eapply IH.
  - intros x' IN_XS.
    pose proof (TOTAL x' (or_intror IN_XS)) as (y' & IN_Y' & R_XY').
    exists y'. split; eauto. rewrite L.in_remove_iff. split; eauto; ii.
    enough (x' = x) by done!.
    eapply INJ; ss!.
  - ii; eapply INJ; ss!.
Qed.

Lemma NoDup_map_inj {X : Type} {Y : Type} (f : X -> Y) (l : list X)
  (NO_DUP : L.NoDup l)
  (INJ : forall a : X, forall b : X, L.In a l -> L.In b l -> f a = f b -> a = b)
  : L.NoDup (L.map f l).
Proof.
  revert INJ. induction NO_DUP as [ | a l NOT_IN NO_DUP IH]; intros ?; simpl; econs.
  - intros H_in. rewrite L.in_map_iff in H_in. destruct H_in as (b & f_eq & b_in).
    contradiction NOT_IN. erewrite INJ with (a := a) (b := b); simpl; eauto with *.
  - eapply IH. intros a1 b1 a1_in b1_in H_eq.  exact (INJ a1 b1 (or_intror a1_in) (or_intror b1_in) H_eq).
Qed.

Lemma filter_partition_length {A : Type} (f : A -> bool) (xs : list A)
  : length (L.filter f xs) + length (L.filter (fun x => negb (f x)) xs) = length xs.
Proof.
  induction xs as [ | x xs IH]; simpl.
  - reflexivity.
  - destruct (f x); simpl; lia.
Qed.

Lemma filter_partition_permutation {A : Type} (f : A -> bool) (xs : list A)
  : Permutation xs (L.filter f xs ++ L.filter (fun x => negb (f x)) xs).
Proof.
  induction xs as [ | x xs IH]; simpl.
  - econs.
  - destruct (f x); simpl.
    + econs. exact IH.
    + eapply Permutation_trans with (l' := x :: L.filter f xs ++ L.filter (fun x => negb (f x)) xs).
      * econs. exact IH.
      * eapply Permutation_middle.
Qed.

Definition selections {A : Type} : list A -> list (list A) :=
  fix go (xs : list A) {struct xs} : list (list A) :=
  match xs with
  | [] => [[]]
  | x :: xs => let xss := go xs in xss ++ L.map (L.cons x) xss
  end.

Lemma selections_filter {A : Type} (p : A -> bool) (xs : list A)
  : L.In (L.filter p xs) (selections xs).
Proof.
  induction xs as [ | x xs IH]; [now left | ]. simpl. rewrite L.in_app_iff. des_ifs.
  - right. now apply L.in_map.
  - now left.
Qed.

Lemma in_combine_seq_from {A : Type} (xs : list A) (start : nat) (i : nat) (x : A)
  : L.In (i, x) (L.combine (L.seq start (length xs)) xs) <-> (exists j, i = start + j /\ L.nth_error xs j = Some x).
Proof.
  revert start i. induction xs as [ | x' xs IH]; simpl; i.
  - split.
    + intros [].
    + intros ([ | j] & EQ & INDEX); discriminate.
  - rewrite IH. split.
    + intros [EQ | (j & EQ & INDEX)].
      * inv EQ. exists 0. eauto.
      * exists (S j). split; [lia | exact INDEX].
    + intros ([ | j] & EQ & INDEX); simpl in INDEX.
      * inv INDEX. left. f_equal. lia.
      * right. exists j. split; [lia | exact INDEX].
Qed.

Lemma combine_map_self {A : Type} {B : Type} (f : A -> B) (xs : list A)
  : L.combine xs (L.map f xs) = L.map (fun x => (x, f x)) xs.
Proof.
  induction xs as [ | x xs IH]; simpl; [reflexivity | now rewrite IH].
Qed.

Lemma in_combine_seq {A : Type} (xs : list A) (i : nat) (x : A)
  : L.In (i, x) (L.combine (L.seq 0 (length xs)) xs) <-> L.nth_error xs i = Some x.
Proof.
  rewrite in_combine_seq_from. split.
  - intros (j & EQ & INDEX). simpl in EQ. now subst j.
  - intros INDEX. now exists i.
Qed.

Lemma NoDup_app_disjoint {A : Type} (xs : list A) (ys : list A)
  (NO_DUP : L.NoDup (xs ++ ys))
  : forall x, L.In x xs -> ~ L.In x ys.
Proof.
  induction xs as [ | x' xs IH]; simpl in *; intros x IN IN_ys.
  - contradiction.
  - rewrite L.NoDup_cons_iff in NO_DUP. destruct NO_DUP as [NOT_IN NO_DUP].
    destruct IN as [<- | IN].
    + contradiction NOT_IN. rewrite L.in_app_iff. now right.
    + eapply IH; eauto.
Qed.

Lemma NoDup_concat_index_unique {A : Type} (blocks : list (list A)) (i : nat) (j : nat) (left : list A) (right : list A) (x : A)
  (NO_DUP : L.NoDup (L.concat blocks))
  (LEFT : L.nth_error blocks i = Some left)
  (RIGHT : L.nth_error blocks j = Some right)
  (IN_LEFT : L.In x left)
  (IN_RIGHT : L.In x right)
  : i = j.
Proof.
  revert_until blocks. induction blocks as [ | block blocks IH]; intros [ | i] [ | j]; simpl; i; try discriminate.
  - reflexivity.
  - inv LEFT. obtain NOT_IN with NO_DUP IN_LEFT by NoDup_app_disjoint.
    contradiction NOT_IN. rewrite L.in_concat. esplits; eauto using L.nth_error_In.
  - inv RIGHT. obtain NOT_IN with NO_DUP IN_RIGHT by NoDup_app_disjoint.
    contradiction NOT_IN. rewrite L.in_concat. esplits; eauto using L.nth_error_In.
  - f_equal. eapply IH; eauto using L.NoDup_app_remove_l.
Qed.

Lemma remove_map_injective {A : Type} {B : Type} {A_hasEqDec : hasEqDec A} {B_hasEqDec : hasEqDec B} (f : A -> B) (x : A) (xs : list A)
  (INJECTIVE : forall x, forall y, f x = f y -> x = y)
  : L.remove B_hasEqDec (f x) (L.map f xs) = L.map f (L.remove A_hasEqDec x xs).
Proof.
  induction xs as [ | x' xs IH]; simpl.
  - reflexivity.
  - destruct (B_hasEqDec (f x) (f x')) as [EQ | NE], (A_hasEqDec x x') as [EQ' | NE'].
    + exact IH.
    + contradiction NE'. eauto.
    + contradiction NE. congruence.
    + simpl. congruence.
Qed.

Section LIST_INDEX.

Context {A : Type} {EQ_DEC : hasEqDec A}.

Fixpoint list_index (x : A) (xs : list A) : option nat :=
  match xs with
  | [] => None
  | y :: ys =>
    if EQ_DEC x y then
      Some 0
    else
      fmap S (list_index x ys)
  end.

Lemma list_index_sound (x : A) (xs : list A) (i : nat)
  (OBS : list_index x xs = Some i)
  : L.nth_error xs i = Some x.
Proof.
  revert i OBS. induction xs as [ | y ys IH]; simpl; i.
  - discriminate.
  - destruct (EQ_DEC x y) as [EQ | NE].
    + inv OBS. reflexivity.
    + destruct (list_index x ys) as [j | ] eqn: INDEX; inv OBS.
      simpl. now eapply IH.
Qed.

Lemma list_index_complete (x : A) (xs : list A)
  (IN : L.In x xs)
  : exists i, list_index x xs = Some i.
Proof.
  induction xs as [ | y ys IH]; simpl in *.
  - contradiction.
  - destruct (EQ_DEC x y) as [EQ | NE].
    + now exists 0.
    + destruct IN as [EQ | IN]; [congruence | ].
      obtain (i & INDEX) with IN by IH.
      rewrite INDEX. now exists (S i).
Qed.

Corollary list_index_bound (x : A) (xs : list A) (i : nat)
  (OBS : list_index x xs = Some i)
  : i < length xs.
Proof.
  rewrite <- L.nth_error_Some. rewrite list_index_sound with (x := x); congruence.
Qed.

Lemma list_index_of_nth_error (x : A) (xs : list A) (i : nat)
  (NO_DUP : L.NoDup xs)
  (INDEX : L.nth_error xs i = Some x)
  : list_index x xs = Some i.
Proof.
  revert i INDEX. induction NO_DUP as [ | y ys NOT_IN NO_DUP IH]; intros [ | i] INDEX; simpl in *; try discriminate.
  - inv INDEX. destruct (EQ_DEC x x); congruence.
  - destruct (EQ_DEC x y) as [EQ | NE].
    + subst y. contradiction NOT_IN. eapply L.nth_error_In. exact INDEX.
    + obtain INDEX' with INDEX by IH. now rewrite INDEX'.
Qed.

Lemma find_key_map {B : Type} (f : A -> B) (x : A) (xs : list A)
  (IN : L.In x xs)
  : L.find (fun entry => Prelude.eqb (fst entry) x) (L.map (fun y => (y, f y)) xs) = Some (x, f x).
Proof.
  induction xs as [ | y ys IH]; simpl in *; [contradiction | ].
  destruct (Prelude.eqb y x) eqn: EQ.
  - rewrite Prelude.eqb_eq in EQ. now subst y.
  - rewrite Prelude.eqb_neq in EQ. destruct IN as [IN | IN]; [contradiction | now eapply IH].
Qed.

Lemma find_key_filter_map {B : Type} (f : A -> B) (p : B -> bool) (default : B) (x : A) (xs : list A)
  (IN : L.In x xs)
  (DEFAULT : p (f x) = false -> f x = default)
  : maybe default snd (L.find (fun entry => Prelude.eqb (fst entry) x) (L.filter (fun entry => p (snd entry)) (L.map (fun y => (y, f y)) xs))) = f x.
Proof.
  assert (FOUND : forall ys, forall entry, L.find (fun entry => Prelude.eqb (fst entry) x) (L.filter (fun entry => p (snd entry)) (L.map (fun y => (y, f y)) ys)) = Some entry -> entry = (x, f x)).
  { intros ys entry FIND. obtain [MEMBER MATCH] with FIND by L.find_some.
    rewrite L.filter_In, L.in_map_iff in MEMBER. destruct MEMBER as ((y & <- & _) & _).
    cbn [fst] in MATCH. rewrite Prelude.eqb_eq in MATCH. now subst y.
  }
  assert (REFL : Prelude.eqb x x = true) by now rewrite Prelude.eqb_eq.
  induction xs as [ | y ys IH]; simpl in IN |- *; [contradiction | ].
  destruct (Prelude.eqb y x) eqn: EQ.
  - rewrite Prelude.eqb_eq in EQ. subst y. destruct (p (f x)) eqn: KEEP; simpl.
    + now rewrite REFL.
    + destruct (L.find _ _) as [entry | ] eqn: FIND; simpl.
      * obtain EQ with FIND by FOUND. now subst entry.
      * symmetry. now eapply DEFAULT.
  - destruct IN as [-> | IN]; [congruence | ]. destruct (p (f y)); simpl.
    + rewrite EQ. now eapply IH.
    + now eapply IH.
Qed.

Lemma find_key_map_absent {B : Type} (f : A -> B) (x : A) (xs : list A)
  (NOT_IN : ~ L.In x xs)
  : L.find (fun entry => Prelude.eqb (fst entry) x) (L.map (fun y => (y, f y)) xs) = None.
Proof.
  induction xs as [ | y ys IH]; simpl in *; [reflexivity | ].
  destruct (Prelude.eqb y x) eqn: EQ.
  - rewrite Prelude.eqb_eq in EQ. subst y.
    contradiction NOT_IN. now left.
  - eapply IH. intros IN.
    eapply NOT_IN. now right.
Qed.

(* Keeps one copy of each element; each element is compared only with the copies kept so far. *)
Definition dedup (xs : list A) : list A :=
  L.fold_left (fun kept => fun x => if L.existsb (Prelude.eqb x) kept then kept else x :: kept) xs [].

Lemma in_dedup_iff (x : A) (xs : list A)
  : L.In x (dedup xs) <-> L.In x xs.
Proof.
  assert (FOLD : forall kept, L.In x (L.fold_left (fun kept => fun y => if L.existsb (Prelude.eqb y) kept then kept else y :: kept) xs kept) <-> (L.In x kept \/ L.In x xs)).
  { induction xs as [ | y ys IH]; intros kept; simpl.
    - tauto.
    - rewrite IH. destruct (L.existsb (Prelude.eqb y) kept) eqn: FOUND.
      + rewrite L.existsb_exists in FOUND. destruct FOUND as (z & IN & EQ). rewrite Prelude.eqb_eq in EQ. subst z.
        split; [tauto | ]. intros [IN' | [<- | IN']]; tauto.
      + simpl. tauto.
  }
  unfold dedup. rewrite FOLD. simpl. tauto.
Qed.

End LIST_INDEX.

Lemma list_index_eq_dec {A : Type} (EQ_DEC : hasEqDec A) (EQ_DEC' : hasEqDec A) (x : A) (xs : list A)
  : @list_index A EQ_DEC x xs = @list_index A EQ_DEC' x xs.
Proof.
  induction xs as [ | y ys IH]; simpl; [reflexivity | ].
  destruct (EQ_DEC x y), (EQ_DEC' x y); congruence.
Qed.

#[global] Hint Rewrite @in_dedup_iff : simplication_hints.

(* The recursive call stays under [bind], so a strict evaluation stops at the first failure. *)
#[universes(polymorphic=yes)]
Definition traverse@{d c | } {M : Type@{d} -> Type@{c}} {MONAD : isMonad@{d c} M} {A : Type@{d}} {B : Type@{d}} (f : A -> M B) : list A -> M (list B) :=
  fix go (xs : list A) {struct xs} : M (list B) :=
  match xs with
  | [] => pure []
  | x :: xs' => bind (f x) (fun y => bind (go xs') (fun ys => pure (y :: ys)))
  end.

Section TRAVERSE.

Context {E : Type} {A : Type} {B : Type}.

Lemma traverse_inl (f : A -> E + B) (xs : list A) (e : E)
  (TRAVERSE : traverse f xs = inl e)
  : exists x, L.In x xs /\ f x = inl e.
Proof.
  induction xs as [ | x xs IH]; simpl in TRAVERSE.
  - discriminate.
  - destruct (f x) as [e' | y] eqn: HEAD.
    + inv TRAVERSE. exists x.
      split; [now left | exact HEAD].
    + destruct (traverse f xs) as [e' | ys] eqn: REST; [ | discriminate].
      obtain (x' & IN & ERROR) with TRAVERSE by IH.
      exists x'. split; [now right | exact ERROR].
Qed.

Lemma traverse_inr (f : A -> E + B) (g : A -> B) (xs : list A)
  (TOTAL : forall x, L.In x xs -> f x = inr (g x))
  : traverse f xs = inr (L.map g xs).
Proof.
  induction xs as [ | x xs IH]; simpl.
  - reflexivity.
  - rewrite TOTAL by now left.
    rewrite IH.
    + reflexivity.
    + intros x' IN. eapply TOTAL. now right.
Qed.

Lemma traverse_inr_inv (f : A -> E + B) (xs : list A) (ys : list B) (x : A)
  (TRAVERSE : traverse f xs = inr ys)
  (IN : L.In x xs)
  : exists y, f x = inr y.
Proof.
  revert ys TRAVERSE. induction xs as [ | x' xs IH]; intros ys TRAVERSE; simpl in TRAVERSE.
  - contradiction.
  - destruct (f x') as [e | y] eqn: HEAD; [discriminate | ].
    destruct (traverse f xs) as [e | ys'] eqn: REST; [discriminate | ].
    destruct IN as [<- | IN].
    + now exists y.
    + eapply IH; [exact IN | reflexivity].
Qed.

End TRAVERSE.

Lemma fold_left_homomorphism {A : Type} {B : Type} {C : Type} (f : A -> C -> A) (g : B -> C -> B) (h : A -> B) (P : A -> Prop) (R : C -> Prop) (xs : list C) (a : A)
  (CLOSED : forall a, forall c, P a -> R c -> P (f a c))
  (STEP : forall a, forall c, P a -> R c -> g (h a) c = h (f a c))
  (ALL : L.Forall R xs)
  (IN : P a)
  : L.fold_left g xs (h a) = h (L.fold_left f xs a).
Proof.
  revert a IN. induction ALL as [ | c cs CHAR ALL IH]; simpl; i.
  - reflexivity.
  - rewrite STEP by eauto. eapply IH. eapply CLOSED; eauto.
Qed.

Lemma fold_left_closed {A : Type} {B : Type} (f : A -> B -> A) (xs : list A) (ys : list B) (x : A)
  (CLOSED : forall x, forall y, L.In x xs -> L.In (f x y) xs)
  (IN : L.In x xs)
  : L.In (L.fold_left f ys x) xs.
Proof.
  revert x IN. induction ys as [ | y ys IH]; intros x IN; simpl.
  - exact IN.
  - eapply IH. now apply CLOSED.
Qed.

Lemma split_occurrence_app {A : Type} (xs : list A) (ys : list A) (prefix : list A) (x : A) (suffix : list A)
  (EQ : xs ++ ys = prefix ++ x :: suffix)
  : (exists tail, xs = prefix ++ x :: tail) \/ (exists rest, prefix = xs ++ rest /\ ys = rest ++ x :: suffix).
Proof.
  obtain (rest & [[LEFT RIGHT] | [LEFT RIGHT]]) with EQ by L.app_eq_app.
  - destruct rest as [ | y rest]; simpl in *.
    + rewrite L.app_nil_r in LEFT. subst xs. right. exists [].
      split; [now rewrite L.app_nil_r | now symmetry].
    + inv RIGHT. left. now exists rest.
  - right. now exists rest.
Qed.

Lemma mapi_from_spec {A : Type} {B : Type} (f : nat -> A -> B) (start : nat) (xs : list A) (y : B)
  : L.In y (L.mapi_from f start xs) <-> (exists i, exists x, L.nth_error xs i = Some x /\ f (start + i) x = y).
Proof.
  revert start. induction xs as [ | x xs IH]; simpl; i.
  - split.
    + intros [].
    + intros ([ | i] & x' & NTH & EQ); discriminate.
  - rewrite IH. split.
    + intros [EQ | (i & x' & NTH & EQ)].
      * exists 0, x. rewrite Nat.add_0_r. eauto.
      * exists (S i), x'. replace (start + S i) with (S start + i) by lia. eauto.
    + intros ([ | i] & x' & NTH & EQ); simpl in NTH.
      * inv NTH. left. now rewrite Nat.add_0_r.
      * right. exists i, x'. replace (S start + i) with (start + S i) by lia. eauto.
Qed.

Fixpoint list_minimum (xs : list nat) : option nat :=
  match xs with
  | [] => None
  | x :: ys =>
    match list_minimum ys with
    | None => Some x
    | Some y => Some (Nat.min x y)
    end
  end.

Lemma list_minimum_None (xs : list nat)
  : list_minimum xs = None <-> xs = [].
Proof.
  destruct xs as [ | x xs]; simpl.
  - tauto.
  - destruct (list_minimum xs); split; discriminate.
Qed.

Lemma list_minimum_spec (xs : list nat) (tag : nat)
  : list_minimum xs = Some tag <-> (L.In tag xs /\ (forall other, L.In other xs -> tag <= other)).
Proof.
  revert tag. induction xs as [ | x xs IH]; simpl; i.
  - split; [discriminate | intros ([] & _)].
  - destruct (list_minimum xs) as [m | ] eqn: OBS.
    + rewrite <- OBS in IH. obtain [IN_m LOW_m] with OBS by IH. split.
      * intros EQ. inv EQ. split.
        { destruct (Nat.min_dec x m) as [EQ | EQ]; rewrite EQ; eauto. }
        { intros other [<- | IN]; [lia | ]. obtain LE with IN by LOW_m. lia. }
      * intros [IN LOW]. f_equal.
        pose proof (LOW x (or_introl eq_refl)) as LE. pose proof (LOW m (or_intror IN_m)) as LE'.
        destruct IN as [<- | IN]; [lia | ]. obtain LE'' with IN by LOW_m. lia.
    + rewrite list_minimum_None in OBS. subst xs. split.
      * intros EQ. inv EQ. split; eauto. intros other [<- | []]. lia.
      * intros ([<- | []] & _). reflexivity.
Qed.

Section ITERATE_UNTIL.

Context {A : Type}.

Fixpoint iter (fuel : nat) (step : A -> A) (x : A) {struct fuel} : A :=
  match fuel with
  | O => x
  | S fuel' => iter fuel' step (step x)
  end.

Lemma iter_succ (fuel : nat) (step : A -> A) (x : A)
  : iter (S fuel) step x = step (iter fuel step x).
Proof.
  revert x; induction fuel as [ | fuel IH]; intros x; simpl.
  - reflexivity.
  - eapply IH.
Qed.

Lemma iter_invariant (P : A -> Prop) (F : A -> A) (n : nat) (x : A)
  (STEP : forall y : A, P y -> P (F y))
  (BASE : P x)
  : P (iter n F x).
Proof.
  revert x BASE. induction n as [ | n IH]; intros x BASE.
  - exact BASE.
  - simpl. eapply IH. eapply STEP. exact BASE.
Qed.

Lemma iter_fixed (n : nat) (F : A -> A) (x : A)
  (FIXED : F x = x)
  : iter n F x = x.
Proof.
  revert x FIXED. induction n as [ | n IH]; intros x FIXED.
  - reflexivity.
  - simpl. rewrite FIXED. eapply IH. exact FIXED.
Qed.

Context {A_hasEqDec : hasEqDec A}.

Fixpoint iterun (n : nat) (F : A -> A) (x : A) {struct n} : A :=
  match n with
  | O => x
  | S n' =>
    let y := F x in
    if eqb y x then x else iterun n' F y
  end.

Theorem iterun_eq_iter (n : nat) (F : A -> A) (x : A)
  : iterun n F x = iter n F x.
Proof.
  revert x. induction n as [ | n IH]; intros x.
  - reflexivity.
  - simpl. destruct (eqb (F x) x) as [ | ] eqn: H_OBS.
    + rewrite eqb_eq in H_OBS. rewrite H_OBS. symmetry. eapply iter_fixed. exact H_OBS.
    + eapply IH.
Qed.

End ITERATE_UNTIL.

#[global] Hint Rewrite @iter_succ : simplication_hints.

Section splits.

Context {X : Type}.

Fixpoint splits (xs : list X) {struct xs} : list (list X * list X) :=
  match xs with
  | [] => [([], [])]
  | x :: xs' => ([], x :: xs') :: L.map (fun '(ys, zs) => (x :: ys, zs)) (splits xs')
  end.

Lemma splits_nil_head (xs : list X)
  : L.In ([], xs) (splits xs).
Proof.
  destruct xs as [ | x xs]; simpl; now left.
Qed.

Lemma splits_spec (omega : list X) (alpha : list X) (beta : list X)
  : L.In (alpha, beta) (splits omega) <-> omega = alpha ++ beta.
Proof.
  split.
  - revert alpha beta. induction omega as [ | x omega IH]; simpl; intros alpha beta IN.
    + destruct IN as [EQ | []]. now inv EQ.
    + destruct IN as [EQ | IN].
      * now inv EQ.
      * rewrite L.in_map_iff in IN. destruct IN as ([alpha' beta'] & EQ & IN).
        simpl in EQ. inv EQ. simpl. f_equal. eauto.
  - intros EQ. subst omega. induction alpha as [ | x alpha IH]; simpl.
    + eapply splits_nil_head.
    + right. rewrite L.in_map_iff. now exists (alpha, beta).
Qed.

Lemma splits_shift (omega : list X) (alpha : list X) (x : X) (beta : list X)
  (IN : L.In (alpha, x :: beta) (splits omega))
  : L.In (alpha ++ [x], beta) (splits omega).
Proof.
  revert alpha beta IN. induction omega as [ | y omega IH]; intros alpha beta IN.
  - simpl in IN. destruct IN as [EQ | []]. congruence.
  - simpl in IN. destruct IN as [EQ | IN].
    + inversion EQ; subst. simpl.
      right. rewrite L.in_map_iff. exists ([], beta). split.
      * reflexivity.
      * eapply splits_nil_head.
    + rewrite L.in_map_iff in IN. destruct IN as ([alpha' beta'] & EQ & IN').
      simpl in EQ. inversion EQ; subst. simpl.
      right. rewrite L.in_map_iff. exists (alpha' ++ [x], beta). split.
      * reflexivity.
      * eapply IH. exact IN'.
Qed.

End splits.

Definition mfail_if (b : bool) : option unit :=
  if b then None else Some tt.

Definition mfail_unless (b : bool) : option unit :=
  mfail_if (negb b).

Lemma bind_Some_inv {A : Type} {B : Type} (o : option A) (f : A -> option B) (b : B)
  (EQ : (o >>= f) = Some b)
  : exists a : A, o = Some a /\ f a = Some b.
Proof.
  destruct o as [a | ]; [exists a; split; [reflexivity | exact EQ] | discriminate EQ].
Qed.

Lemma mfail_if_Some_inv {A : Type} (b : bool) (f : unit -> option A) (a : A)
  (EQ : (mfail_if b >>= f) = Some a)
  : b = false /\ f tt = Some a.
Proof.
  pose proof (bind_Some_inv (mfail_if b) f a EQ) as (u & EQ1 & EQ2).
  destruct b as [ | ]; [discriminate EQ1 | ].
  destruct u. split; [reflexivity | exact EQ2].
Qed.

Lemma mfail_unless_Some_inv {A : Type} (b : bool) (f : unit -> option A) (a : A)
  (EQ : (mfail_unless b >>= f) = Some a)
  : b = true /\ f tt = Some a.
Proof.
  pose proof (mfail_if_Some_inv (negb b) f a EQ) as [NEG EQ'].
  destruct b as [ | ]; [split; [reflexivity | exact EQ'] | discriminate NEG].
Qed.

Inductive rtc {A : Type} (R : A -> A -> Prop) (x : A) : A -> Prop :=
  | rtc_refl
    : rtc R x x
  | rtc_step (y : A) (z : A)
    (INIT : rtc R x y)
    (STEP : R y z)
    : rtc R x z.

Definition rtcn {A : Type} (R : A -> A -> Prop) : forall n : nat, A -> A -> Prop :=
  fix go (n : nat) (x : A) (z : A) {struct n} : Prop :=
  match n with
  | O => x = z
  | S n => exists y : A, R x y /\ go n y z
  end.

Variant positive_steps {A : Type} (R : A -> A -> Prop) (x : A) (x' : A) : Prop :=
  | positive_steps_intro (x'' : A)
    (FIRST : R x x'')
    (REST : rtc R x'' x')
    : positive_steps R x x'.

Section RTC.

Context {A : Type} {R : A -> A -> Prop}.

Lemma rtc_trans (x : A) (y : A) (z : A)
  (H_xy : rtc R x y)
  (H_yz : rtc R y z)
  : rtc R x z.
Proof.
  induction H_yz as [ | y' z' INIT IH STEP].
  - exact H_xy.
  - econs 2; [exact IH | exact STEP].
Defined.

Lemma rtc_cons (x : A) (y : A) (z : A)
  (STEP : R x y)
  (REST : rtc R y z)
  : rtc R x z.
Proof.
  eapply rtc_trans with (y := y).
  - econs 2; [econs 1 | exact STEP].
  - exact REST.
Defined.

#[global]
Instance rtc_PreOrder
  : PreOrder (rtc R).
Proof.
  split.
  - intros x. econs 1.
  - intros x y z H_xy H_yz. eapply rtc_trans; [exact H_xy | exact H_yz].
Qed.

Lemma rtcn_trans (n : nat) (m : nat) (x : A) (y : A) (z : A)
  (H_xy : rtcn R n x y)
  (H_yz : rtcn R m y z)
  : rtcn R (n + m) x z.
Proof.
  revert x H_xy. induction n as [ | n IH]; simpl; intros x H_xy.
  - subst x. exact H_yz.
  - destruct H_xy as (x' & STEP & REST). exists x'. split; [exact STEP | eapply IH; exact REST].
Qed.

Theorem rtc_iff_rtcn (x : A) (y : A)
  : rtc R x y <-> (exists n : nat, rtcn R n x y).
Proof.
  split.
  - intros H_rtc. induction H_rtc as [ | x' y' INIT IH STEP].
    + exists O. exact eq_refl.
    + destruct IH as [n H_rtcn]. exists (n + 1). eapply rtcn_trans; [exact H_rtcn | ].
      exists y'. split; [exact STEP | reflexivity].
  - intros [n H_rtcn]. revert x H_rtcn. induction n as [ | n IH]; simpl; intros x H_rtcn.
    + subst x. econs 1.
    + destruct H_rtcn as (x' & STEP & REST). eapply rtc_cons; [exact STEP | eapply IH; exact REST].
Qed.

Lemma rtcn_map {B : Type} (R' : B -> B -> Prop) (f : A -> B) (n : nat) (x : A) (y : A)
  (HOM : forall x : A, forall y : A, R x y -> R' (f x) (f y))
  (H_xy : rtcn R n x y)
  : rtcn R' n (f x) (f y).
Proof.
  revert x H_xy. induction n as [ | n IH]; simpl; intros x H_xy.
  - subst x. reflexivity.
  - destruct H_xy as (x' & STEP & REST). exists (f x'). split; [eapply HOM; exact STEP | eapply IH; exact REST].
Qed.

Lemma rtc_map {B : Type} (R' : B -> B -> Prop) (f : A -> B) (x : A) (y : A)
  (HOM : forall x : A, forall y : A, R x y -> R' (f x) (f y))
  (H_xy : rtc R x y)
  : rtc R' (f x) (f y).
Proof.
  induction H_xy as [ | x' y' INIT IH STEP].
  - econs 1.
  - econs 2; [exact IH | eapply HOM; exact STEP].
Defined.

Corollary positive_steps_once (x : A) (x' : A)
  (STEP : R x x')
  : positive_steps R x x'.
Proof.
  econs; [exact STEP | econs 1].
Defined.

Lemma positive_steps_cons (x : A) (x' : A) (x'' : A)
  (STEP : R x x')
  (STEPS : positive_steps R x' x'')
  : positive_steps R x x''.
Proof.
  destruct STEPS as [x''' FIRST REST].
  econs; [exact STEP | ]. eapply rtc_cons; [exact FIRST | exact REST].
Defined.

Lemma positive_steps_trans (x : A) (x' : A) (x'' : A)
  (STEPS : positive_steps R x x')
  (STEPS' : positive_steps R x' x'')
  : positive_steps R x x''.
Proof.
  destruct STEPS as [x''' FIRST REST]. destruct STEPS' as [x'''' FIRST' REST'].
  econs; [exact FIRST | ]. eapply rtc_trans; [exact REST | ].
  eapply rtc_cons; [exact FIRST' | exact REST'].
Defined.

Lemma positive_steps_map {A' : Type} (R' : A' -> A' -> Prop) (f : A -> A') (x : A) (x' : A)
  (MAP : forall x'', forall x''', R x'' x''' -> R' (f x'') (f x'''))
  (STEPS : positive_steps R x x')
  : positive_steps R' (f x) (f x').
Proof.
  destruct STEPS as [x'' FIRST REST]. econs.
  - eapply MAP. exact FIRST.
  - eapply rtc_map; [exact MAP | exact REST].
Defined.

End RTC.

Inductive lexlt (p : nat * nat) (p' : nat * nat) : Prop :=
  | lexlt_fst
    (LT : fst p < fst p')
    : lexlt p p'
  | lexlt_snd
    (EQ : fst p = fst p')
    (LT : snd p < snd p')
    : lexlt p p'.

Lemma lexlt_aux_fst (a' : nat) (a0 : nat) (a : nat)
  (C : Nat.ltb a' a0 = true)
  (E : a0 = a)
  : a' < a.
Proof.
  rewrite Nat.ltb_lt in C. lia.
Qed.

Lemma lexlt_aux_snd (a' : nat) (b' : nat) (a0 : nat) (b : nat)
  (H : lexlt (a', b') (a0, b))
  (C : Nat.ltb a' a0 = false)
  : b' < b.
Proof.
  inversion H; simpl in *; [rewrite Nat.ltb_ge in C; lia | lia].
Qed.

Lemma lexlt_aux_eq (a' : nat) (b' : nat) (a0 : nat) (b : nat) (a : nat)
  (H : lexlt (a', b') (a0, b))
  (C : Nat.ltb a' a0 = false)
  (E : a0 = a)
  : a' = a.
Proof.
  inversion H; simpl in *; [rewrite Nat.ltb_ge in C; lia | lia].
Qed.

Definition lexAccB (a : nat) (rec : forall a' : nat, a' < a -> forall b' : nat, Acc lexlt (a', b')) : forall b : nat, Acc Nat.lt b -> forall a0 : nat, a0 = a -> Acc lexlt (a0, b).
Proof.
  refine (fix goB (b : nat) (H_Acc : Acc Nat.lt b) {struct H_Acc} : forall a0 : nat, a0 = a -> Acc lexlt (a0, b) := _).
  intros a0 E0. econs. intros p H. destruct p as [a' b'].
  destruct (Nat.ltb a' a0) as [ | ] eqn: C.
  - exact (rec a' (lexlt_aux_fst a' a0 a C E0) b').
  - exact (goB b' (Acc_inv H_Acc (lexlt_aux_snd a' b' a0 b H C)) a' (lexlt_aux_eq a' b' a0 b a H C E0)).
Defined.

Definition lexAcc : forall a : nat, Acc Nat.lt a -> forall b : nat, Acc lexlt (a, b).
Proof.
  refine (fix goA (a : nat) (H_Acc : Acc Nat.lt a) {struct H_Acc} : forall b : nat, Acc lexlt (a, b) := _).
  exact (fun b => lexAccB a (fun a' : nat => fun LT : a' < a => goA a' (Acc_inv H_Acc LT)) b (lt_wf b) a eq_refl).
Defined.

Definition lexlt_wf : well_founded lexlt.
Proof.
  intros [a b]. exact (lexAcc a (lt_wf a) b).
Defined.

Definition lexltb (p : nat * nat) (p' : nat * nat) : bool :=
  Nat.ltb (fst p) (fst p') || (Nat.eqb (fst p) (fst p') && Nat.ltb (snd p) (snd p')).

Lemma lexltb_lexlt (p : nat * nat) (p' : nat * nat)
  (TEST : lexltb p p' = true)
  : lexlt p p'.
Proof.
  unfold lexltb in TEST. destruct (Nat.ltb (fst p) (fst p')) as [ | ] eqn: C; simpl in TEST.
  - eapply lexlt_fst. rewrite Nat.ltb_lt in C. exact C.
  - rewrite andb_true_iff in TEST. destruct TEST as [EQ LT].
    rewrite Nat.eqb_eq in EQ. rewrite Nat.ltb_lt in LT.
    eapply lexlt_snd; [exact EQ | exact LT].
Qed.

Lemma lexlt_lexltb (p : nat * nat) (p' : nat * nat)
  (LT : lexlt p p')
  : lexltb p p' = true.
Proof.
  unfold lexltb. destruct (Nat.ltb (fst p) (fst p')) as [ | ] eqn: C; [reflexivity | simpl].
  rewrite Nat.ltb_ge in C. rewrite andb_true_iff, Nat.eqb_eq, Nat.ltb_lt.
  inversion LT; [lia | split; assumption].
Qed.

Variant strict_suffix {A : Type} (xs : list A) (ys : list A) : Prop :=
  | strict_suffix_intro (prefix : list A)
    (NONEMPTY : prefix ≠ [])
    (DECOMP : xs = prefix ++ ys).

Module SN.

Section Strong_Normalisation.

Context {A : Type}.

Inductive sn (R : A -> A -> Prop) (x : A) : Prop :=
  | sn_intro
    (sn_inv : forall x' : A, R x x' -> sn R x').

Class hasSN (R : A -> A -> Prop) : Prop :=
  mk_sn (x0 : A) : sn R x0.

Context {R : A -> A -> Prop}.

Definition sn_inv (x : A) (H_sn : sn R x) : forall x' : A, R x x' -> sn R x' :=
  match H_sn with
  | sn_intro _ _ sn_inv => sn_inv
  end.

Definition sn_rtc_inv (x : A) (x' : A) (STEPS : rtc R x x') (H_sn : sn R x) : sn R x'.
Proof.
  induction STEPS as [ | y z STEPS IH STEP]; [exact H_sn | ].
  exact (sn_inv y IH z STEP).
Defined.

Fixpoint sn_guard {x : A} (n : nat) (H_sn : sn R x) {struct n} : sn R x :=
  match n with
  | O => H_sn
  | S n' => sn_intro R x (fun x' : A => fun H_R : R x x' => sn_guard n' (sn_inv x H_sn x' H_R))
  end.

Fixpoint sn_intro_generator (log_depth : nat) (R_hasSN : hasSN R) {struct log_depth} : forall x0 : A, sn R x0 :=
  match log_depth with
  | O => R_hasSN
  | S n => fun x : A => sn_intro R x (fun x' : A => fun _ : R x x' => sn_intro_generator n (sn_intro_generator n R_hasSN) x')
  end.

(** Compose proof transformers at their continuation, so the two recursive
    blocks guard successive transitions.  This exposes [2^log_depth - 1]
    constructors before invoking the fallback, which supplies the actual
    SN proof. *)
Fixpoint sn_intro_deferred_generator (log_depth : nat) (NEXT : forall x : A, (unit -> sn R x) -> sn R x) {struct log_depth} : forall x : A, (unit -> sn R x) -> sn R x :=
  match log_depth with
  | O => NEXT
  | S n => fun x : A => fun NORMAL : unit -> sn R x => sn_intro R x (fun x' : A => fun STEP : R x x' => sn_intro_deferred_generator n (sn_intro_deferred_generator n NEXT) x' (fun _ : unit => sn_inv x (NORMAL tt) x' STEP))
  end.

Definition sn_intro_deferred {x : A} (log_depth : nat) : (unit -> sn R x) -> sn R x :=
  sn_intro_deferred_generator log_depth (fun x' : A => fun NORMAL' : unit -> sn R x' => NORMAL' tt) x.

#[local] Abbreviation flip_R := (fun x' : A => fun x : A => R x x').

Definition Acc_to_sn {x0 : A}
  (H_Acc : Acc flip_R x0)
  : sn R x0.
Proof.
  induction H_Acc as [x0 _ IH]. exact (sn_intro R x0 IH).
Defined.

#[global]
Instance well_founded_to_sn
  (H_wf : B.well_founded flip_R)
  : hasSN R.
Proof.
  exact (fun x0 : A => Acc_to_sn (x0 := x0) (H_wf x0)).
Defined.

End Strong_Normalisation.

#[global] Strategy 100 [sn_guard].
#[global] Strategy 100 [sn_intro_generator].
#[global] Strategy 100 [sn_intro_deferred_generator].
#[global] Strategy 100 [sn_intro_deferred].

Definition sn_of_wf {A : Type} {R : A -> A -> Prop}
  (R_wf : well_founded R)
  : hasSN (fun x : A => fun x' : A => R x' x).
Proof.
  exact (fun x0 : A => Acc_to_sn (x0 := x0) (R_wf x0)).
Defined.

Section STRICT_SUFFIX.

Context {A : Type}.

#[local] Infix "≺" := (@strict_suffix A).

Fixpoint strict_suffix_sn (xs : list A) (ys : list A) (SUFFIX : exists prefix, xs = prefix ++ ys) {struct xs} : sn strict_suffix ys.
Proof.
  econs. intros zs STRICT. destruct xs as [ | x xs].
  - destruct SUFFIX as (prefix & EQ).
    destruct prefix as [ | p prefix]; simpl in EQ; [subst ys | discriminate].
    destruct STRICT as [prefix NONEMPTY DECOMP].
    destruct prefix as [ | p prefix]; [contradiction | discriminate].
  - eapply strict_suffix_sn with (xs := xs).
    destruct SUFFIX as (prefix & EQ).
    destruct STRICT as [consumed NONEMPTY DECOMP].
    destruct prefix as [ | p prefix]; simpl in EQ.
    + subst ys.
      destruct consumed as [ | c consumed]; [contradiction | simpl in DECOMP].
      inv DECOMP. now exists consumed.
    + inv EQ. exists (prefix ++ consumed). now rewrite <- app_assoc.
Defined.

#[global]
Instance strict_suffix_hasSN
  : hasSN (@strict_suffix A).
Proof.
  intros xs. eapply strict_suffix_sn with (xs := xs). now exists [].
Defined.

End STRICT_SUFFIX.

Section FINITE_GROWTH.

Context {A : Type} {A_hasEqDec : hasEqDec A}.

Fixpoint member_split (xs : list A) (x : A) (MEMBER : L.In x xs) {struct xs} : exists xs', exists xs'', xs = xs' ++ x :: xs''.
Proof.
  destruct xs as [ | x' xs]; [contradiction | ].
  destruct (A_hasEqDec x' x) as [-> | NE].
  - now exists [], xs.
  - assert (MEMBER' : L.In x xs).
    { destruct MEMBER as [EQ | MEMBER]; [contradiction | exact MEMBER]. }
    obtain (xs' & xs'' & EQ) with MEMBER' by member_split.
    exists (x' :: xs'), xs''. simpl. now rewrite EQ.
Defined.

Inductive deletion : list A -> list A -> Prop :=
  | deletion_head (x : A) (xs : list A)
    : deletion (x :: xs) xs
  | deletion_tail (x : A) (xs : list A) (xs' : list A)
    (TAIL : deletion xs xs')
    : deletion (x :: xs) (x :: xs').

Fixpoint deletion_cons_sn (x : A) (xs : list A) (NORMAL : sn deletion xs) {struct NORMAL} : sn deletion (x :: xs).
Proof.
  destruct NORMAL as [NEXT]. econs. intros xs' STEP. inv STEP.
  - econs. exact NEXT.
  - eapply deletion_cons_sn. now eapply NEXT.
Defined.

#[global]
Instance deletion_hasSN
  : hasSN deletion.
Proof.
  intros xs. induction xs as [ | x xs IH].
  - econs. intros xs' STEP. inv STEP.
  - now eapply deletion_cons_sn.
Defined.

Lemma deletion_middle (xs : list A) (x : A) (xs' : list A)
  : deletion (xs ++ x :: xs') (xs ++ xs').
Proof.
  induction xs as [ | x' xs IH]; simpl.
  - econs.
  - now econs.
Defined.

Variable universe : list A.

Variant finite_growth (p : A -> Prop) (p' : A -> Prop) : Prop :=
  | finite_growth_intro (x : A)
    (MEMBER : L.In x universe)
    (FRESH : ~ p x)
    (PRESENT : p' x)
    (MONOTONE : forall x', p x' -> p' x').

Fixpoint finite_growth_sn (available : list A) (NORMAL : sn deletion available) (p : A -> Prop) (COVERS : forall x, L.In x universe -> ~ p x -> L.In x available) {struct NORMAL} : sn finite_growth p.
Proof.
  destruct NORMAL as [NEXT]. econs. intros p' STEP.
  destruct STEP as [x MEMBER FRESH PRESENT MONOTONE].
  assert (AVAILABLE : L.In x available) by now eapply COVERS.
  obtain (xs & xs' & EQ) with AVAILABLE by member_split. subst available.
  eapply finite_growth_sn with (available := xs ++ xs').
  - eapply NEXT. eapply deletion_middle.
  - intros x' MEMBER' FRESH'.
    assert (OLD : ~ p x').
    { intros PRESENT'. contradiction FRESH'. now eapply MONOTONE. }
    obtain AVAILABLE' with MEMBER' OLD by COVERS.
    rewrite L.in_app_iff in AVAILABLE' |- *. simpl in AVAILABLE'.
    destruct AVAILABLE' as [MEMBER'' | [EQ | MEMBER'']].
    + now left.
    + subst x'. contradiction.
    + now right.
Defined.

#[global]
Instance finite_growth_hasSN
  : hasSN finite_growth.
Proof.
  intros p. eapply finite_growth_sn with (available := universe).
  - eapply deletion_hasSN.
  - intros x MEMBER _. exact MEMBER.
Defined.

End FINITE_GROWTH.

Section TRANSPORT.

Context {A : Type} {A' : Type} (R : A -> A -> Prop) (R' : A' -> A' -> Prop) (f : A -> A').

Hypothesis STEP : forall x, forall x', R x x' -> R' (f x) (f x').

Fixpoint inverse_image_sn (x : A) (H_SN : sn R' (f x)) {struct H_SN} : sn R x.
Proof.
  destruct H_SN as [NEXT]. econs. intros x' EDGE.
  eapply inverse_image_sn. eapply NEXT. now eapply STEP.
Defined.

Corollary inverse_image_hasSN
  (H_SN : hasSN R')
  : hasSN R.
Proof.
  intros x. eapply inverse_image_sn. eapply H_SN.
Defined.

End TRANSPORT.

Section SUBRELATION.

Context {A : Type} (R : A -> A -> Prop) (R' : A -> A -> Prop).

Hypothesis INCLUSION : forall x, forall x', R x x' -> R' x x'.

Corollary subrelation_sn (x : A)
  (H_SN : sn R' x)
  : sn R x.
Proof.
  exact (inverse_image_sn R R' id INCLUSION x H_SN).
Defined.

Corollary subrelation_hasSN
  (H_SN : hasSN R')
  : hasSN R.
Proof.
  exact (inverse_image_hasSN R R' id INCLUSION H_SN).
Defined.

End SUBRELATION.

Section IRREFLEXIVE.

Context {A : Type} (R : A -> A -> Prop).

Lemma sn_no_loop (x : A)
  (LOOP : R x x)
  : ~ sn R x.
Proof.
  intros NORMAL. revert LOOP. induction NORMAL as [x NEXT IH].
  intros LOOP. eapply IH with (x' := x); exact LOOP.
Qed.

Lemma positive_steps_sn (x : A)
  (NORMAL : sn R x)
  : sn (positive_steps R) x.
Proof.
  induction NORMAL as [x NEXT IH]. econs. intros x' [x'' FIRST REST].
  obtain NORMAL' with FIRST by IH.
  revert NORMAL'. induction REST as [ | x' x''' REST IH' STEP]; intros NORMAL'.
  - exact NORMAL'.
  - obtain NORMAL'' with NORMAL' by IH'.
    eapply sn_inv; [exact NORMAL'' | ]. now eapply positive_steps_once.
Defined.

Lemma positive_steps_irrefl (x : A)
  (NORMAL : sn R x)
  : ~ positive_steps R x x.
Proof.
  obtain NORMAL' with NORMAL by positive_steps_sn. clear NORMAL.
  induction NORMAL' as [x NEXT IH]. intros LOOP. eapply IH; exact LOOP.
Qed.

End IRREFLEXIVE.

Section LEXICOGRAPHIC.

Context {A : Type} {A' : Type} (R : A -> A -> Prop) (R' : A -> A' -> A' -> Prop).

Variant lexicographic (p : A * A') (p' : A * A') : Prop :=
  | lexicographic_first
    (FIRST : R (fst p) (fst p'))
  | lexicographic_second
    (SAME : fst p = fst p')
    (SECOND : R' (fst p) (snd p) (snd p')).

Hypothesis SECOND_SN : forall a, hasSN (R' a).

Fixpoint lexicographic_sn (a : A) (H_SN : sn R a) (a' : A') (H_SN' : sn (R' a) a') {struct H_SN} : sn lexicographic (a, a').
Proof.
  destruct H_SN as [FIRST_NEXT]. revert a' H_SN'.
  fix IH 2. intros a' [SECOND_NEXT]. econs. intros [a'' a'''] STEP.
  destruct STEP as [FIRST | SAME SECOND]; simpl in *.
  - eapply lexicographic_sn.
    + now eapply FIRST_NEXT.
    + eapply SECOND_SN.
  - subst a''. eapply IH. now eapply SECOND_NEXT.
Defined.

Corollary lexicographic_hasSN
  (FIRST_SN : hasSN R)
  : hasSN lexicographic.
Proof.
  intros [a a']. eapply lexicographic_sn.
  - eapply FIRST_SN.
  - eapply SECOND_SN.
Defined.

End LEXICOGRAPHIC.

Section Strict_Progress_on_Prosets.

Context {A : Type} {PROSET : isProset A}.

Inductive betaProgressive (x : A) (x' : A) : Prop :=
  | betaProgressive_intro
    (LE : x =< x')
    (NE : ~ (x == x'))
    : x ~>β x'
  where "x ~>β x'" := (betaProgressive x x').

Theorem finite_upper_cone_implies_sn (x0 : A)
  (finite_upper_cone : exists cone : list A, forall x : A, x0 =< x -> L.In x cone)
  : sn betaProgressive x0.
Proof.
  destruct finite_upper_cone as [cone H_cone].
  assert (exists bound : nat, length cone <= bound) as [bound LENGTH] by now exists (length cone).
  revert cone x0 LENGTH H_cone; induction bound as [ | bound IH]; intros ys x0 LENGTH UPPER.
  - destruct ys as [ | y ys]; simpl in LENGTH.
    + exfalso. eapply UPPER with (x := x0). reflexivity.
    + exfalso. lia.
  - assert (x0_le_x0 : x0 =< x0) by reflexivity.
    obtain IN with x0_le_x0 by UPPER.
    apply L.in_split in IN. destruct IN as (prefix & suffix & ?); subst ys.
    econs. intros x [LE NE]. eapply IH with (cone := prefix ++ suffix).
    + rewrite length_app in LENGTH |- *. simpl in LENGTH. lia.
    + intros y LE'.
      assert (x0_le_y : x0 =< y) by now transitivity x.
      obtain IN with x0_le_y by UPPER.
      rewrite L.in_app_iff in IN |- *. simpl in IN.
      destruct IN as [IN | [EQ | IN]]; auto.
      subst y. contradiction NE. eapply leProp_antisymmetry; auto.
Qed.

Corollary finite_domain_guarantees_sn
  (FINITE : exists enum : list A, forall x : A, L.In x enum)
  : hasSN betaProgressive.
Proof.
  destruct FINITE as [enum H_enum]. ii.
  eapply finite_upper_cone_implies_sn; ss!.
Qed.

Section Progressive_Fixed_Point_Iteration.

Context {eqProp_dec : forall x : A, forall x' : A, B.Decision (x == x')}.

Variable step : A -> A.

Hypothesis step_isProgressive : forall x : A, x =< step x.

Fixpoint prog_iter (x : A) (sn_x : sn betaProgressive x) {struct sn_x} : A :=
  let x' : A := step x in
  match B.decide (x == x') with
  | left H_EQ => x
  | right H_NE => prog_iter x' (sn_inv x sn_x x' (betaProgressive_intro x x' (step_isProgressive x) H_NE))
  end.

Fixpoint prog_iter_pirrel (x : A) (H_sn : sn betaProgressive x) (H_sn' : sn betaProgressive x) {struct H_sn} : prog_iter x H_sn = prog_iter x H_sn'.
Proof.
  destruct H_sn as [H_sn_inv], H_sn' as [H_sn_inv']; simpl; des_ifs.
Qed.

Fixpoint prog_iter_isProgressive (x : A) (sn_x : sn betaProgressive x) {struct sn_x} : x =< prog_iter x sn_x.
Proof.
  destruct sn_x as [H_sn_inv]; simpl; des_ifs.
  - reflexivity.
  - etransitivity.
    + eapply step_isProgressive.
    + eapply prog_iter_isProgressive.
Qed.

Fixpoint prog_iter_isFixedpoint (x : A) (sn_x : sn betaProgressive x) {struct sn_x} : prog_iter x sn_x == step (prog_iter x sn_x).
Proof.
 destruct sn_x as [H_sn_inv]; simpl; des_ifs.
Qed.

Hypothesis step_isMonotonic : isMonotonic1 step.

Fixpoint prog_iter_le (x : A) (x' : A) (sn_x : sn betaProgressive x) (FIXEDPOINT : step x' == x') (LE : x =< x') {struct sn_x} : prog_iter x sn_x =< x'.
Proof.
  destruct sn_x as [H_sn_inv]; simpl.
  destruct (B.decide _) as [H_EQ | H_NE].
  - exact LE.
  - eapply prog_iter_le.
    { exact FIXEDPOINT. }
    etransitivity.
    { eapply step_isMonotonic. exact LE. }
    { eapply eqProp_implies_leProp. exact FIXEDPOINT. }
Qed.

End Progressive_Fixed_Point_Iteration.

End Strict_Progress_on_Prosets.

Section STRONG_SEARCH.

Fixpoint add' (n : nat) (m : nat) {struct n} : nat :=
  match n with
  | O => m
  | S n' => add' n' (S m)
  end.

Theorem add'_spec n m
  : add' n m = m + n.
Proof.
  revert m; induction n as [ | n IH]; simpl; i.
  - lia.
  - rewrite IH. lia.
Qed.

Corollary add'_zero_r n
  : add' n 0 = n.
Proof.
  rewrite add'_spec. reflexivity.
Qed.

Context {State : Type} (isDone : nat -> State -> Prop) {isDone_dec : forall n : nat, forall s : State, B.Decision (isDone n s)}.

Variable step : nat -> State -> State.

Definition advance (n : nat) (s : State) : State :=
  if B.decide (isDone n s) then s else step n s.

Variable s0 : State.

Fixpoint trace (n : nat) : State :=
  match n with
  | O => s0
  | S n' => advance n' (trace n')
  end.

Let P (n : nat) : Prop :=
  isDone n (trace n).

Inductive search (n : nat) : nat -> Prop :=
  | search_next
    (NOT_P : ~ (P n))
    : search n (S n).

Lemma mk_NOT_P {n : nat} {s : State}
  (Hs : s = trace n)
  (H_NO : ~ (isDone n s))
  : ~ (P n).
Proof.
  unfold P. congruence.
Qed.

Lemma preserves_eq {n : nat} {s : State}
  (Hs : s = trace n)
  (H_NO : ~ (isDone n s))
  : step n s = trace (S n).
Proof.
  simpl. unfold advance. des_ifs.
Qed.

Fixpoint strong_search_go (n : nat) (s : State) (Hs : s = trace n) (sn_n : sn search n) {struct sn_n} : nat * State :=
  match B.decide (isDone n s) with
  | left H_YES => (n, s)
  | right H_NO =>
    let s' : State := step n s in
    strong_search_go (S n) s' (preserves_eq Hs H_NO) (sn_inv n sn_n (S n) (search_next n (mk_NOT_P Hs H_NO)))
  end.

Fixpoint sn_search (k : nat) {struct k} : forall n : nat, P (add' n k) -> sn search n.
Proof.
  destruct k as [ | k']; simpl; intros n WITNESS; econs; intros n' SEARCH; destruct SEARCH as [NOT_P].
  - contradiction NOT_P. rewrite <- add'_zero_r. exact WITNESS.
  - eapply sn_search with (k := k'). simpl. exact WITNESS.
Defined.

Hypothesis eventually_stops : exists k : nat, P k.

Corollary sn_search_0
  : sn search 0.
Proof.
  destruct eventually_stops as [k P_k].
  exact (sn_search k O P_k).
Defined.

Fixpoint strong_search_go_pirrel (n : nat) (s : State) (Hs : s = trace n) (Hs' : s = trace n) (sn_n : sn search n) (sn_n' : sn search n) {struct sn_n} : strong_search_go n s Hs sn_n = strong_search_go n s Hs' sn_n'.
Proof.
  destruct sn_n as [H_sn_inv], sn_n' as [H_sn_inv']; simpl; des_ifs.
Qed.

Fixpoint strong_search_go_spec (n : nat) (s : State) (Hs : s = trace n) (sn_n : sn search n) {struct sn_n} : forall n' : nat, forall s' : State, forall H_OBS : strong_search_go n s Hs sn_n = (n', s'), trace n' = s' /\ isDone n' s' /\ ⟪ FIRST : forall m : nat, forall m_ge : n <= m, forall m_lt : m < n', ~ (isDone m (trace m)) ⟫.
Proof.
  unnw. destruct sn_n as [H_sn_inv]; simpl; i; des_ifs.
  - clear strong_search_go_spec. splits; ss!.
  - find* (TRACE & DONE & FIRST) by strong_search_go_spec.
    clear strong_search_go_spec. splits; auto. i.
    pose proof (Nat.eq_dec m n) as [EQ | NE].
    + congruence.
    + eapply FIRST; lia.
Qed.

Definition strong_search : nat * State :=
  strong_search_go 0 s0 eq_refl sn_search_0.

Theorem strong_search_spec n s
  (H_OBS : strong_search = (n, s))
  : trace n = s /\ isDone n s /\ ⟪ FIRST : forall n' : nat, isDone n' (trace n') -> n <= n' ⟫.
Proof.
  find* (TRACE & DONE & FIRST) by strong_search_go_spec.
  unnw. splits; auto. ii.
  enough (~ (n' < n)) by lia.
  ii. eapply FIRST with (m := n'); auto. lia.
Qed.

Definition strong_search_with_budget (budget : nat) : nat * State :=
  strong_search_go 0 s0 eq_refl (sn_guard (S budget) sn_search_0).

Theorem strong_search_with_budget_eq budget
  : strong_search_with_budget budget = strong_search.
Proof.
  eapply strong_search_go_pirrel.
Qed.

End STRONG_SEARCH.

Section ITERATION.

Context {A : Type} {A' : Type} (step : A -> A + A').

Definition step_relation (x : A) (x' : A) : Prop :=
  step x = inl x'.

Fixpoint run (x : A) (NORMAL : sn step_relation x) {struct NORMAL} : A' :=
  let result := step x in
  match result as result' return result = result' -> A' with
  | inl x' => fun NEXT => run x' (sn_inv x NORMAL x' NEXT)
  | inr x' => fun _ => x'
  end eq_refl.

Inductive evaluates : A -> A' -> Prop :=
  | evaluates_stop (x : A) (x' : A')
    (STOP : step x = inr x')
    : evaluates x x'
  | evaluates_next (x : A) (x' : A) (x'' : A')
    (NEXT : step x = inl x')
    (REST : evaluates x' x'')
    : evaluates x x''.

Lemma evaluates_deterministic (x : A) (x' : A')
  (EVALUATES : evaluates x x')
  : forall x'', evaluates x x'' -> x' = x''.
Proof.
  induction EVALUATES as [x x' STOP | x x' x'' NEXT REST IH]; intros x''' OTHER; inv OTHER.
  - congruence.
  - congruence.
  - congruence.
  - rewrite NEXT in NEXT0. injection NEXT0 as <-. now eapply IH.
Qed.

Lemma run_sound
  : forall x, forall NORMAL : sn step_relation x, evaluates x (run x NORMAL).
Proof.
  fix IH 2. intros x [NEXT]. simpl run.
  assert (EVALUATES : forall result, forall EQ : step x = result, evaluates x ((match result as result' return step x = result' -> A' with inl x' => fun EDGE => run x' (NEXT x' EDGE) | inr x' => fun _ => x' end) EQ)).
  { intros [x' | x'] EQ; simpl.
    - eapply evaluates_next; [exact EQ | ]. eapply IH.
    - eapply evaluates_stop. exact EQ.
  }
  eapply EVALUATES.
Qed.

Corollary run_complete (x : A) (NORMAL : sn step_relation x) (x' : A')
  (EVALUATES : evaluates x x')
  : run x NORMAL = x'.
Proof.
  eapply evaluates_deterministic; [eapply run_sound | exact EVALUATES].
Qed.

Lemma run_spec (x : A) (NORMAL : sn step_relation x) (x' : A')
  : run x NORMAL = x' <-> evaluates x x'.
Proof.
  split.
  - intros <-. eapply run_sound.
  - intros EVALUATES. eapply run_complete. exact EVALUATES.
Qed.

Corollary run_pirrel (x : A) (NORMAL : sn step_relation x) (NORMAL' : sn step_relation x)
  : run x NORMAL = run x NORMAL'.
Proof.
  eapply run_complete. eapply run_sound.
Qed.

Corollary run_stop (x : A) (NORMAL : sn step_relation x) (x' : A')
  (STOP : step x = inr x')
  : run x NORMAL = x'.
Proof.
  eapply run_complete. now eapply evaluates_stop.
Qed.

Corollary run_next (x : A) (NORMAL : sn step_relation x) (x' : A) (NORMAL' : sn step_relation x')
  (NEXT : step x = inl x')
  : run x NORMAL = run x' NORMAL'.
Proof.
  eapply run_complete. eapply evaluates_next; [exact NEXT | ]. eapply run_sound.
Qed.

Lemma evaluates_sn (x : A) (result : A')
  (EVALUATES : evaluates x result)
  : sn step_relation x.
Proof.
  induction EVALUATES as [x result STOP | x x' result STEP REST IH]; econs; intros x'' NEXT; unfold step_relation in NEXT.
  - congruence.
  - rewrite STEP in NEXT. injection NEXT as <-. exact IH.
Qed.

Lemma evaluates_after_step (x : A) (x' : A) (result : A')
  (STEP : step x = inl x')
  (RUN : evaluates x result)
  : evaluates x' result.
Proof.
  inv RUN.
  - congruence.
  - rewrite STEP in NEXT. injection NEXT as <-. exact REST.
Qed.

Lemma evaluates_after_steps (x : A) (x' : A) (result : A')
  (STEPS : rtc step_relation x x')
  (RUN : evaluates x result)
  : evaluates x' result.
Proof.
  induction STEPS as [ | x' x'' STEPS IH STEP].
  - exact RUN.
  - eapply evaluates_after_step; [exact STEP | exact IH].
Qed.

Lemma evaluates_before_steps (x : A) (x' : A) (result : A')
  (STEPS : rtc step_relation x x')
  (RUN : evaluates x' result)
  : evaluates x result.
Proof.
  induction STEPS as [ | x' x'' STEPS IH STEP]; [exact RUN | ].
  apply IH. eapply evaluates_next; [exact STEP | exact RUN].
Qed.

End ITERATION.

Section DIVERGENCE.

Context {A : Type} (R : A -> A -> Prop).

Variant forever_step (invariant : A -> Prop) (x : A) : Prop :=
  | forever_step_intro (x' : A)
    (STEP : R x x')
    (REST : invariant x').

Lemma forever_step_monotonic
  : isMonotonic1 forever_step.
Proof.
  intros invariant invariant' INCL x [x' STEP REST].
  eapply forever_step_intro; [exact STEP | ].
  eapply INCL. exact REST.
Qed.

Definition forever : A -> Prop :=
  paco forever_step E.empty.

Lemma forever_intro (x : A) (x' : A)
  (STEP : R x x')
  (REST : forever x')
  : forever x.
Proof.
  unfold forever. eapply paco_fold.
  eapply forever_step_intro; [exact STEP | ].
  right. exact REST.
Qed.

Lemma forever_inv (x : A)
  (INFINITE : forever x)
  : exists x' : A, R x x' /\ forever x'.
Proof.
  assert (NEXT : forever_step (E.union E.empty forever) x).
  { eapply paco_unfold; [eapply forever_step_monotonic | exact INFINITE]. }
  destruct NEXT as [x' STEP [EMPTY | REST]].
  - inv EMPTY.
  - exists x'. split; [exact STEP | exact REST].
Qed.

Variable invariant : A -> Prop.
Hypothesis SERIAL : forall x : A, invariant x -> exists x' : A, R x x' /\ invariant x'.

Lemma forever_of_serial (x : A)
  (INVARIANT : invariant x)
  : forever x.
Proof.
  assert (FOREVER : invariant =< paco forever_step E.empty).
  { eapply pcofix. intros invariant' _ IH x' INVARIANT'.
    obtain (x'' & STEP & INVARIANT'') with INVARIANT' by SERIAL.
    eapply paco_fold. eapply forever_step_intro; [exact STEP | ].
    left. eapply IH. exact INVARIANT''.
  }
  eapply FOREVER. exact INVARIANT.
Qed.

Lemma sn_not_forever (x : A)
  (NORMAL : sn R x)
  : ~ forever x.
Proof.
  induction NORMAL as [x NEXT IH]. intros INFINITE.
  obtain (x' & STEP & REST) with INFINITE by forever_inv.
  eapply IH; [exact STEP | exact REST].
Qed.

End DIVERGENCE.

End SN.

Module FiniteClosure.

Section FINITE_CLOSURE.

Context {A : Type} {EQ_DEC : hasEqDec A}.

Variable universe : list A.

Definition normalize (xs : list A) : list A :=
  L.filter (fun x => if L.in_dec EQ_DEC x xs then true else false) (L.nodup EQ_DEC universe).

Lemma normalize_spec (xs : list A) (x : A)
  : L.In x (normalize xs) <-> (L.In x universe /\ L.In x xs).
Proof.
  unfold normalize. rewrite L.filter_In, L.nodup_In.
  destruct (L.in_dec EQ_DEC x xs); simpl; intuition discriminate.
Qed.

Corollary normalize_NoDup (xs : list A)
  : L.NoDup (normalize xs).
Proof.
  eapply L.NoDup_filter. eapply L.NoDup_nodup.
Qed.

Definition subset (xs : list A) (ys : list A) : Prop :=
  forall x, L.In x universe -> L.In x xs -> L.In x ys.

#[local]
Instance subset_PreOrder
  : PreOrder subset.
Proof.
  split; unfold subset; firstorder.
Qed.

#[local]
Instance subset_isProset : isProset (list A) :=
  { leProp := subset
  ; Proset_isSetoid := mkSetoidFromPreOrder subset_PreOrder
  ; leProp_PreOrder := subset_PreOrder
  ; leProp_PartialOrder := mkSetoidFromPreOrder_good subset_PreOrder
  }.

Lemma normalize_ext (xs : list A) (ys : list A)
  (EQ : xs == ys)
  : normalize xs = normalize ys.
Proof.
  destruct EQ as [LE GE]. unfold normalize. eapply L.filter_ext_in.
  intros x IN. rewrite L.nodup_In in IN.
  destruct (L.in_dec EQ_DEC x xs) as [IN_xs | NOT_IN_xs], (L.in_dec EQ_DEC x ys) as [IN_ys | NOT_IN_ys]; trivial.
  - contradiction NOT_IN_ys. eapply LE; eauto.
  - contradiction NOT_IN_xs. eapply GE; eauto.
Qed.

Lemma normalize_eq (xs : list A) (ys : list A)
  (EQ : normalize xs = normalize ys)
  : xs == ys.
Proof.
  split; intros x IN_U IN.
  - assert (IN' : L.In x (normalize xs)) by now rewrite normalize_spec.
    rewrite EQ, normalize_spec in IN'. tauto.
  - assert (IN' : L.In x (normalize ys)) by now rewrite normalize_spec.
    rewrite <- EQ, normalize_spec in IN'. tauto.
Qed.

#[local]
Instance subset_eq_dec (xs : list A) (ys : list A)
  : B.Decision (xs == ys).
Proof.
  destruct (list_hasEqDec EQ_DEC (normalize xs) (normalize ys)) as [EQ | NE].
  - left. eapply normalize_eq. exact EQ.
  - right. intros EQ. contradiction NE. eapply normalize_ext. exact EQ.
Defined.

Lemma normalize_incl (xs : list A) (ys : list A)
  (LE : xs =< ys)
  : L.incl (normalize xs) (normalize ys).
Proof.
  intros x IN. rewrite normalize_spec in IN |- *. destruct IN as [IN_U IN].
  split; eauto.
Qed.

Lemma subset_progress (xs : list A) (ys : list A)
  (PROGRESS : SN.betaProgressive xs ys)
  : length (normalize xs) < length (normalize ys).
Proof.
  destruct PROGRESS as [LE NE].
  assert (INCL : L.incl (normalize xs) (normalize ys)) by now eapply normalize_incl.
  destruct (Nat.lt_ge_cases (length (normalize xs)) (length (normalize ys))) as [LT | GE]; [exact LT | ].
  contradiction NE. split; [exact LE | ].
  pose proof (normalize_NoDup xs) as NO_DUP. obtain INCL' with NO_DUP GE INCL by L.NoDup_length_incl.
  intros x IN_U IN. assert (IN' : L.In x (normalize ys)) by now rewrite normalize_spec.
  obtain IN'' with IN' by INCL'. rewrite normalize_spec in IN''. tauto.
Qed.

#[global]
Instance subset_hasSN
  : SN.hasSN (@SN.betaProgressive (list A) subset_isProset).
Proof.
  eapply SN.sn_of_wf. eapply well_founded_lt_compat with (f := fun xs => length (L.nodup EQ_DEC universe) - length (normalize xs)).
  intros ys xs PROGRESS. obtain LT with PROGRESS by subset_progress.
  assert (BOUND : length (normalize ys) <= length (L.nodup EQ_DEC universe)) by now unfold normalize; eapply L.filter_length_le.
  lia.
Qed.

Variable next : A -> list A.

Definition step (xs : list A) : list A :=
  normalize (xs ++ L.flat_map next (normalize xs)).

Lemma step_spec (xs : list A) (y : A)
  : L.In y (step xs) <-> (L.In y universe /\ (L.In y xs \/ exists x, L.In x universe /\ L.In x xs /\ L.In y (next x))).
Proof.
  unfold step. rewrite normalize_spec, L.in_app_iff, L.in_flat_map. split.
  - intros (IN_U & [IN | (x & IN_X & EDGE)]).
    + eauto.
    + rewrite normalize_spec in IN_X. destruct IN_X as [IN_U' IN_X]. split; eauto.
  - intros (IN_U & [IN | (x & IN_U' & IN_X & EDGE)]).
    + eauto.
    + split; eauto. right. exists x. now rewrite normalize_spec.
Qed.

Corollary step_isProgressive
  : forall xs, xs =< step xs.
Proof.
  intros xs x IN_U IN. rewrite step_spec. tauto.
Qed.

#[global]
Instance step_isMonotonic
  : isMonotonic1 step.
Proof.
  intros xs ys LE y IN_U IN. rewrite step_spec in IN |- *. destruct IN as (_ & [IN | (x & IN_X & IN & EDGE)]).
  - split; eauto.
  - split; eauto. right. exists x. splits; eauto.
Qed.

Definition run (seeds : list A) : list A :=
  normalize (SN.prog_iter step step_isProgressive (normalize seeds) (SN.sn_guard (S (length universe)) (subset_hasSN (normalize seeds)))).

Corollary run_in_universe (seeds : list A) (x : A)
  (IN : L.In x (run seeds))
  : L.In x universe.
Proof.
  unfold run in IN. rewrite normalize_spec in IN. tauto.
Qed.

Lemma run_contains (seeds : list A) (x : A)
  (IN_U : L.In x universe)
  (IN : L.In x seeds)
  : L.In x (run seeds).
Proof.
  unfold run. rewrite normalize_spec. split; [exact IN_U | ].
  pose proof (SN.prog_iter_isProgressive step step_isProgressive (normalize seeds) (SN.sn_guard (S (length universe)) (subset_hasSN (normalize seeds)))) as LE.
  eapply LE; [exact IN_U | ]. rewrite normalize_spec. tauto.
Qed.

Lemma run_closed (seeds : list A) (x : A) (y : A)
  (IN : L.In x (run seeds))
  (EDGE : L.In y (next x))
  (IN_U : L.In y universe)
  : L.In y (run seeds).
Proof.
  unfold run in *. rewrite normalize_spec in *. destruct IN as [IN_X IN]. split; [exact IN_U | ].
  pose proof (SN.prog_iter_isFixedpoint step step_isProgressive (normalize seeds) (SN.sn_guard (S (length universe)) (subset_hasSN (normalize seeds)))) as [_ BACK].
  eapply BACK; [exact IN_U | ]. rewrite step_spec. split; [exact IN_U | ].
  right. now exists x.
Qed.

Lemma run_least (seeds : list A) (P : A -> Prop)
  (SEED : forall x, L.In x universe -> L.In x seeds -> P x)
  (CLOSED : forall x, forall y, L.In x universe -> P x -> L.In y (next x) -> L.In y universe -> P y)
  : forall x, L.In x (run seeds) -> P x.
Proof.
  assert (STEP : forall xs, (forall x, L.In x xs -> P x) -> forall x, L.In x (step xs) -> P x).
  { intros xs IH y IN. rewrite step_spec in IN. destruct IN as (IN_U & [IN | (x & IN_X & IN & EDGE)]).
    - eapply IH. exact IN.
    - eapply CLOSED with (x := x); eauto.
  }
  assert (RUN : forall xs, forall H_SN : SN.sn SN.betaProgressive xs, (forall x, L.In x xs -> P x) -> forall x, L.In x (SN.prog_iter step step_isProgressive xs H_SN) -> P x).
  { fix IH 2. intros xs [H_SN] INIT x IN. cbn [SN.prog_iter] in IN.
    destruct (subset_eq_dec xs (step xs)) as [EQ | NE].
    - eapply INIT. exact IN.
    - eapply IH; [ | exact IN]. intros y IN_Y. eapply STEP; [exact INIT | exact IN_Y].
  }
  intros x IN. unfold run in IN. rewrite normalize_spec in IN. destruct IN as [_ IN].
  eapply RUN; [ | exact IN]. intros y IN_Y. rewrite normalize_spec in IN_Y. destruct IN_Y as [IN_U IN_Y].
  eapply SEED; eauto.
Qed.

End FINITE_CLOSURE.

End FiniteClosure.

Definition finite_closure {A : Type} {EQ_DEC : hasEqDec A} : list A -> (A -> list A) -> list A -> list A :=
  FiniteClosure.run.

Section FINITE_CLOSURE_SPEC.

Context {A : Type} {EQ_DEC : hasEqDec A}.

Variable universe : list A.

Variable next : A -> list A.

Corollary finite_closure_in_universe (seeds : list A) (x : A)
  (IN : L.In x (finite_closure universe next seeds))
  : L.In x universe.
Proof.
  eapply FiniteClosure.run_in_universe. exact IN.
Qed.

Corollary finite_closure_contains (seeds : list A) (x : A)
  (IN_U : L.In x universe)
  (IN : L.In x seeds)
  : L.In x (finite_closure universe next seeds).
Proof.
  eapply FiniteClosure.run_contains; eauto.
Qed.

Corollary finite_closure_closed (seeds : list A) (x : A) (y : A)
  (IN : L.In x (finite_closure universe next seeds))
  (EDGE : L.In y (next x))
  (IN_U : L.In y universe)
  : L.In y (finite_closure universe next seeds).
Proof.
  eapply FiniteClosure.run_closed with (x := x); eauto.
Qed.

Corollary finite_closure_least (seeds : list A) (P : A -> Prop)
  (SEED : forall x, L.In x universe -> L.In x seeds -> P x)
  (CLOSED : forall x, forall y, L.In x universe -> P x -> L.In y (next x) -> L.In y universe -> P y)
  : forall x, L.In x (finite_closure universe next seeds) -> P x.
Proof.
  eapply FiniteClosure.run_least; eauto.
Qed.

Corollary finite_closure_NoDup (seeds : list A)
  : L.NoDup (finite_closure universe next seeds).
Proof.
  eapply FiniteClosure.normalize_NoDup.
Qed.

Lemma finite_closure_normalized (seeds : list A)
  : FiniteClosure.normalize universe (finite_closure universe next seeds) = finite_closure universe next seeds.
Proof.
  unfold finite_closure, FiniteClosure.run. eapply FiniteClosure.normalize_ext.
  split; intros x IN_U IN.
  - rewrite FiniteClosure.normalize_spec in IN. tauto.
  - rewrite FiniteClosure.normalize_spec. tauto.
Qed.

Theorem finite_closure_spec (seeds : list A) (y : A)
  : L.In y (finite_closure universe next seeds) <-> (exists x, L.In x universe /\ L.In x seeds /\ rtc (fun x => fun y => L.In y (next x) /\ L.In y universe) x y).
Proof.
  split.
  - eapply finite_closure_least with (P := fun y => exists x, L.In x universe /\ L.In x seeds /\ rtc (fun x => fun y => L.In y (next x) /\ L.In y universe) x y).
    + intros x IN_U IN. exists x. splits; [exact IN_U | exact IN | econs 1].
    + intros x y' IN_U (x0 & IN_U0 & IN0 & PATH) EDGE IN_Y.
      exists x0. splits; [exact IN_U0 | exact IN0 | ]. econs 2; eauto.
  - intros (x & IN_U & IN & PATH).
    assert (INIT : L.In x (finite_closure universe next seeds)) by now eapply finite_closure_contains.
    induction PATH as [ | x' y' PATH IH [EDGE IN_Y]].
    + exact INIT.
    + eapply finite_closure_closed with (x := x'); eauto.
Qed.

Lemma finite_closure_monotonic (seeds1 : list A) (seeds2 : list A)
  (LE : forall x, L.In x universe -> L.In x seeds1 -> L.In x seeds2)
  : L.incl (finite_closure universe next seeds1) (finite_closure universe next seeds2).
Proof.
  unfold L.incl. eapply finite_closure_least with (P := fun x => L.In x (finite_closure universe next seeds2)).
  - intros x IN_U IN. eapply finite_closure_contains; eauto.
  - intros x y IN_U IN EDGE IN_Y. eapply finite_closure_closed with (x := x); eauto.
Qed.

Lemma finite_closure_ext (seeds1 : list A) (seeds2 : list A)
  (EQ : forall x, L.In x universe -> (L.In x seeds1 <-> L.In x seeds2))
  : finite_closure universe next seeds1 = finite_closure universe next seeds2.
Proof.
  rewrite <- finite_closure_normalized with (seeds := seeds1).
  rewrite <- finite_closure_normalized with (seeds := seeds2).
  eapply FiniteClosure.normalize_ext. split; intros x IN_U IN.
  - eapply finite_closure_monotonic; [ | exact IN]. intros y IN_Y IN_SEED. eapply EQ; eauto.
  - eapply finite_closure_monotonic; [ | exact IN]. intros y IN_Y IN_SEED. eapply EQ; eauto.
Qed.

End FINITE_CLOSURE_SPEC.

Lemma finite_closure_next_ext {A : Type} {EQ_DEC : hasEqDec A} (universe : list A) (next : A -> list A) (next' : A -> list A) (seeds : list A)
  (NEXT : forall x, L.In x universe -> forall y, L.In y (next x) <-> L.In y (next' x))
  : finite_closure universe next seeds = finite_closure universe next' seeds.
Proof.
  rewrite <- finite_closure_normalized with (next := next) (seeds := seeds).
  rewrite <- finite_closure_normalized with (next := next') (seeds := seeds).
  eapply FiniteClosure.normalize_ext. split; intros x IN_U IN.
  - clear IN_U. revert x IN. eapply finite_closure_least.
    + intros x IN_U IN. now eapply finite_closure_contains.
    + intros x y IN_U IN EDGE IN_Y. eapply finite_closure_closed with (x := x); [exact IN | | exact IN_Y].
      now rewrite <- NEXT with (x := x) by exact IN_U.
  - clear IN_U. revert x IN. eapply finite_closure_least.
    + intros x IN_U IN. now eapply finite_closure_contains.
    + intros x y IN_U IN EDGE IN_Y. eapply finite_closure_closed with (x := x); [exact IN | | exact IN_Y].
      now rewrite NEXT with (x := x) by exact IN_U.
Qed.

Module FiniteSaturation.

Section SATURATION.

Context {A : Type} {A_hasEqDec : hasEqDec A}.
Variable universe : list A.
Variable expand : list A -> list A.

Definition fresh (seen : list A) (x : A) : bool :=
  if L.in_dec A_hasEqDec x seen then
    false
  else if L.in_dec A_hasEqDec x universe then
    true
  else
    false.

Lemma fresh_spec (seen : list A) (x : A)
  : fresh seen x = true <-> (L.In x universe /\ ~ L.In x seen).
Proof.
  unfold fresh. destruct (L.in_dec A_hasEqDec x seen), (L.in_dec A_hasEqDec x universe); simpl; intuition discriminate.
Qed.

Definition step (seen : list A) : list A + list A :=
  match L.find (fresh seen) (expand seen) with
  | Some x => inl (x :: seen)
  | None => inr seen
  end.

Lemma step_next (seen : list A) (seen' : list A)
  (STEP : step seen = inl seen')
  : exists x, seen' = x :: seen /\ L.In x universe /\ L.In x (expand seen) /\ ~ L.In x seen.
Proof.
  unfold step in STEP. destruct (L.find (fresh seen) (expand seen)) as [x | ] eqn: FOUND; [ | discriminate].
  injection STEP as <-. obtain [MEMBER FRESH] with FOUND by L.find_some.
  rewrite fresh_spec in FRESH. exists x. now splits.
Qed.

Lemma step_stop (seen : list A) (result : list A)
  (STOP : step seen = inr result)
  : result = seen /\ forall x, L.In x universe -> L.In x (expand seen) -> L.In x seen.
Proof.
  unfold step in STOP. destruct (L.find (fresh seen) (expand seen)) as [x | ] eqn: FOUND; [discriminate | ].
  injection STOP as <-. split; [reflexivity | ].
  intros x INSIDE MEMBER. destruct (L.in_dec A_hasEqDec x seen) as [PRESENT | MISSING]; [exact PRESENT | ].
  obtain ABSENT with FOUND MEMBER by L.find_none.
  assert (FRESH : fresh seen x = true) by now rewrite fresh_spec.
  congruence.
Qed.

Lemma step_progress (seen : list A) (seen' : list A)
  (STEP : step seen = inl seen')
  : SN.finite_growth universe (fun x => L.In x seen) (fun x => L.In x seen').
Proof.
  unfold step in STEP. destruct (L.find (fresh seen) (expand seen)) as [x | ] eqn: FOUND; [ | discriminate].
  injection STEP as <-. eapply SN.finite_growth_intro with (x := x).
  - obtain [_ FRESH] with FOUND by L.find_some. rewrite fresh_spec in FRESH. exact (proj1 FRESH).
  - obtain [_ FRESH] with FOUND by L.find_some. rewrite fresh_spec in FRESH. exact (proj2 FRESH).
  - now left.
  - intros x' MEMBER. now right.
Defined.

Lemma step_hasSN
  : SN.hasSN (SN.step_relation step).
Proof.
  eapply SN.inverse_image_hasSN with (f := fun seen => fun x => L.In x seen).
  - eapply step_progress.
  - eapply SN.finite_growth_hasSN.
Defined.

(* This only delays proof normalization; [step_hasSN] remains the fallback. *)
Definition run (seeds : list A) : list A :=
  SN.run step seeds (SN.sn_intro_generator 20 step_hasSN seeds).

Corollary run_normal (seeds : list A) (NORMAL : SN.sn (SN.step_relation step) seeds)
  : run seeds = SN.run step seeds NORMAL.
Proof.
  eapply SN.run_pirrel.
Qed.

Lemma run_contains (seeds : list A) (x : A)
  (SEED : L.In x seeds)
  : L.In x (run seeds).
Proof.
  pose proof (SN.run_sound step seeds (SN.sn_intro_generator 20 step_hasSN seeds)) as EVALUATES.
  change (SN.evaluates step seeds (run seeds)) in EVALUATES.
  induction EVALUATES as [seen result STOP | seen seen' result NEXT REST IH].
  - obtain [-> CLOSED] with STOP by step_stop. exact SEED.
  - obtain (x' & -> & INSIDE & MEMBER & FRESH) with NEXT by step_next.
    eapply IH. now right.
Qed.

Lemma run_closed (seeds : list A) (x : A)
  (INSIDE : L.In x universe)
  (ENABLED : L.In x (expand (run seeds)))
  : L.In x (run seeds).
Proof.
  pose proof (SN.run_sound step seeds (SN.sn_intro_generator 20 step_hasSN seeds)) as EVALUATES.
  change (SN.evaluates step seeds (run seeds)) in EVALUATES.
  induction EVALUATES as [seen result STOP | seen seen' result NEXT REST IH].
  - obtain [-> CLOSED] with STOP by step_stop. now eapply CLOSED.
  - now eapply IH.
Qed.

Lemma run_least (seeds : list A) (P : A -> Prop)
  (SEEDS : forall x, L.In x seeds -> P x)
  (CLOSED : forall seen, (forall x, L.In x seen -> P x) -> forall x, L.In x universe -> L.In x (expand seen) -> P x)
  : forall x, L.In x (run seeds) -> P x.
Proof.
  pose proof (SN.run_sound step seeds (SN.sn_intro_generator 20 step_hasSN seeds)) as EVALUATES.
  change (SN.evaluates step seeds (run seeds)) in EVALUATES.
  induction EVALUATES as [seen result STOP | seen seen' result NEXT REST IH].
  - obtain [-> FIXED] with STOP by step_stop. exact SEEDS.
  - obtain (x & -> & INSIDE & ENABLED & FRESH) with NEXT by step_next.
    eapply IH. intros x' [<- | MEMBER].
    + eapply CLOSED; [exact SEEDS | exact INSIDE | exact ENABLED].
    + now eapply SEEDS.
Qed.

Corollary run_in_universe (seeds : list A)
  (SEEDS : forall x, L.In x seeds -> L.In x universe)
  : forall x, L.In x (run seeds) -> L.In x universe.
Proof.
  eapply run_least; [exact SEEDS | now intros].
Qed.

End SATURATION.

End FiniteSaturation.

Corollary map_flat_map {A : Type} {A' : Type} {A'' : Type} (f : A' -> A'') (go : A -> list A') (xs : list A)
  : map f (L.flat_map go xs) = L.flat_map (fun x => map f (go x)) xs.
Proof.
  induction xs as [ | x xs IH]; simpl; [reflexivity | ]. now rewrite L.map_app, IH.
Qed.

Corollary filter_flat_map {A : Type} {A' : Type} (p : A' -> bool) (go : A -> list A') (xs : list A)
  : filter p (L.flat_map go xs) = L.flat_map (fun x => filter p (go x)) xs.
Proof.
  induction xs as [ | x xs IH]; simpl; [reflexivity | ]. now rewrite L.filter_app, IH.
Qed.

Module ListComponentSN.

Section COMPONENTS.

Context {A : Type} (R : A -> A -> Prop).

Inductive list_component : list A -> list A -> Prop :=
  | list_component_head (x : A) (x' : A) (xs : list A)
    (STEP : R x x')
    : list_component (x :: xs) (x' :: xs)
  | list_component_tail (x : A) (xs : list A) (xs' : list A)
    (STEP : list_component xs xs')
    : list_component (x :: xs) (x :: xs').

Fixpoint list_component_cons_sn (x : A) (NORMAL : SN.sn R x) (xs : list A) (NORMAL' : SN.sn list_component xs) {struct NORMAL} : SN.sn list_component (x :: xs).
Proof.
  destruct NORMAL as [NEXT]. revert xs NORMAL'.
  fix IH 2. intros xs [NEXT']. econs. intros xs' STEP. inv STEP.
  - eapply list_component_cons_sn.
    + eapply NEXT. exact STEP0.
    + econs. exact NEXT'.
  - eapply IH. eapply NEXT'. exact STEP0.
Defined.

Theorem list_component_hasSN
  (ELEMENTS : SN.hasSN R)
  : SN.hasSN list_component.
Proof.
  intros xs. induction xs as [ | x xs IH].
  - econs. intros xs' STEP. inv STEP.
  - eapply list_component_cons_sn; [eapply ELEMENTS | exact IH].
Defined.

End COMPONENTS.

End ListComponentSN.

Module FiniteRowsSN.
Section ROWS.
Context {A : Type} {A' : Type} {EQ_DEC : hasEqDec A} {EQ_DEC' : hasEqDec A'}.

Fixpoint erase (y : A') (ys : list A') : option (list A') :=
  match ys with
  | [] => None
  | y' :: ys' => if EQ_DEC' y y' then Some ys' else option_map (cons y') (erase y ys')
  end.

Lemma erase_step (y : A') (ys : list A') (ys' : list A')
  (ERASE : erase y ys = Some ys')
  : SN.deletion ys ys'.
Proof.
  revert ys' ERASE. induction ys as [ | y' ys IH]; intros ys' ERASE; simpl in ERASE; [discriminate | ].
  destruct (EQ_DEC' y y').
  { injection ERASE as <-. econs. }
  destruct (erase y ys) as [ys'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
  econs. eapply IH. reflexivity.
Defined.

Lemma erase_none (y : A') (ys : list A')
  (ERASE : erase y ys = None)
  : ~ L.In y ys.
Proof.
  induction ys as [ | y' ys IH]; simpl in *; [tauto | ].
  destruct (EQ_DEC' y y') as [<- | DIFFERENT]; [discriminate | ].
  destruct (erase y ys) as [ys' | ] eqn: REST; [discriminate | ].
  intros [EQ | MEMBER]; [congruence | ]. eapply IH; [reflexivity | exact MEMBER].
Qed.

Lemma erase_preserves (y : A') (ys : list A') (ys' : list A') (y' : A')
  (ERASE : erase y ys = Some ys')
  (DIFFERENT : y' ≠ y)
  (MEMBER : L.In y' ys)
  : L.In y' ys'.
Proof.
  revert ys' ERASE. induction ys as [ | y'' ys IH]; intros ys' ERASE; simpl in *; [contradiction | ].
  destruct (EQ_DEC' y y'') as [<- | DIFFERENT'].
  { injection ERASE as <-. destruct MEMBER as [EQ | MEMBER]; [congruence | exact MEMBER]. }
  destruct (erase y ys) as [ys'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-. simpl.
  destruct MEMBER as [<- | MEMBER]; [now left | ]. right. eapply IH; [exact MEMBER | reflexivity].
Qed.

Definition contains (rows : list (A * list A')) (x : A) (y : A') : Prop :=
  L.In y (L.concat (L.map snd (L.filter (fun row => Prelude.eqb (fst row) x) rows))).

Lemma contains_cons (x : A) (ys : list A') (rows : list (A * list A')) (x' : A) (y : A')
  : contains ((x, ys) :: rows) x' y <-> ((x = x' /\ L.In y ys) \/ contains rows x' y).
Proof.
  unfold contains. simpl. destruct (Prelude.eqb x x') eqn: EQ; simpl.
  - rewrite eqb_eq in EQ. subst x'. rewrite L.in_app_iff. tauto.
  - rewrite eqb_neq in EQ. tauto.
Qed.

Fixpoint erase_row (x : A) (y : A') (rows : list (A * list A')) : option (list (A * list A')) :=
  match rows with
  | [] => None
  | (x', ys) :: rows' =>
    if EQ_DEC x x' then
      match erase y ys with
      | Some ys' => Some ((x', ys') :: rows')
      | None => option_map (cons (x', ys)) (erase_row x y rows')
      end
    else
      option_map (cons (x', ys)) (erase_row x y rows')
  end.

Variant row_deletion : A * list A' -> A * list A' -> Prop :=
  | row_deletion_intro (x : A) (ys : list A') (ys' : list A')
    (STEP : SN.deletion ys ys')
    : row_deletion (x, ys) (x, ys').

Lemma row_deletion_hasSN
  : SN.hasSN row_deletion.
Proof.
  eapply SN.inverse_image_hasSN with (R' := @SN.deletion A') (f := snd).
  - intros row row' STEP. destruct STEP. exact STEP.
  - eapply SN.deletion_hasSN.
Defined.

Lemma erase_row_step (x : A) (y : A') (rows : list (A * list A')) (rows' : list (A * list A'))
  (ERASE : erase_row x y rows = Some rows')
  : ListComponentSN.list_component row_deletion rows rows'.
Proof.
  revert rows' ERASE. induction rows as [ | [x' ys] rows IH]; intros rows' ERASE; simpl in ERASE; [discriminate | ].
  destruct (EQ_DEC x x') as [SAME | DIFFERENT].
  - destruct (erase y ys) as [ys' | ] eqn: REMOVE.
    + injection ERASE as <-. eapply ListComponentSN.list_component_head. econs. eapply erase_step. exact REMOVE.
    + destruct (erase_row x y rows) as [rows'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
      eapply ListComponentSN.list_component_tail. eapply IH. reflexivity.
  - destruct (erase_row x y rows) as [rows'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
    eapply ListComponentSN.list_component_tail. eapply IH. reflexivity.
Defined.

Lemma erase_row_none (x : A) (y : A') (rows : list (A * list A'))
  (ERASE : erase_row x y rows = None)
  : ~ contains rows x y.
Proof.
  induction rows as [ | [x' ys] rows IH].
  { unfold contains. simpl. tauto. }
  simpl in ERASE. rewrite contains_cons. destruct (EQ_DEC x x') as [<- | DIFFERENT].
  - destruct (erase y ys) as [ys' | ] eqn: REMOVE; [discriminate | ].
    destruct (erase_row x y rows) as [rows' | ] eqn: REST; [discriminate | ].
    intros [[_ MEMBER] | MEMBER].
    + eapply erase_none; [exact REMOVE | exact MEMBER].
    + eapply IH; [reflexivity | exact MEMBER].
  - destruct (erase_row x y rows) as [rows' | ] eqn: REST; [discriminate | ].
    intros [[EQ _] | MEMBER]; [congruence | ]. eapply IH; [reflexivity | exact MEMBER].
Qed.

Lemma erase_row_preserves (x : A) (y : A') (rows : list (A * list A')) (rows' : list (A * list A')) (x' : A) (y' : A')
  (ERASE : erase_row x y rows = Some rows')
  (DIFFERENT : x' ≠ x \/ y' ≠ y)
  (MEMBER : contains rows x' y')
  : contains rows' x' y'.
Proof.
  revert rows' ERASE. induction rows as [ | [x'' ys] rows IH]; intros rows' ERASE; [discriminate | ].
  simpl in ERASE. rewrite contains_cons in MEMBER. destruct (EQ_DEC x x'') as [<- | NE].
  - destruct (erase y ys) as [ys' | ] eqn: REMOVE.
    + injection ERASE as <-. rewrite contains_cons. destruct MEMBER as [[<- MEMBER] | MEMBER]; [ | now right].
      left. split; [reflexivity | ]. eapply erase_preserves; [exact REMOVE | tauto | exact MEMBER].
    + destruct (erase_row x y rows) as [rows'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
      rewrite contains_cons. destruct MEMBER as [MEMBER | MEMBER]; [now left | ].
      right. eapply IH; [exact MEMBER | reflexivity].
  - destruct (erase_row x y rows) as [rows'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
    rewrite contains_cons. destruct MEMBER as [MEMBER | MEMBER]; [now left | ].
    right. eapply IH; [exact MEMBER | reflexivity].
Qed.

Variable domain : list A.
Variable domain' : list A'.

Variant growth (p : A -> A' -> Prop) (p' : A -> A' -> Prop) : Prop :=
  | growth_intro (x : A) (y : A')
    (MEMBER : L.In x domain)
    (MEMBER' : L.In y domain')
    (FRESH : ~ p x y)
    (PRESENT : p' x y)
    (MONOTONE : forall x', forall y', p x' y' -> p' x' y').

Fixpoint growth_sn (rows : list (A * list A')) (NORMAL : SN.sn (ListComponentSN.list_component row_deletion) rows) (p : A -> A' -> Prop) (COVERS : forall x, forall y, L.In x domain -> L.In y domain' -> ~ p x y -> contains rows x y) {struct NORMAL} : SN.sn growth p.
Proof.
  destruct NORMAL as [NEXT]. econs. intros p' STEP. destruct STEP as [x y MEMBER MEMBER' FRESH PRESENT MONOTONE].
  destruct (erase_row x y rows) as [rows' | ] eqn: ERASE.
  - eapply growth_sn with (rows := rows').
    + eapply NEXT. eapply erase_row_step. exact ERASE.
    + intros x' y' INSIDE INSIDE' FRESH'. eapply erase_row_preserves; [exact ERASE | | ].
      * destruct (EQ_DEC x' x) as [<- | NE]; [ | now left]. right. intros <-. contradiction.
      * eapply COVERS; [exact INSIDE | exact INSIDE' | ]. intros OLD. contradiction FRESH'. now eapply MONOTONE.
  - exfalso. eapply erase_row_none; [exact ERASE | ]. eapply COVERS; [exact MEMBER | exact MEMBER' | exact FRESH].
Defined.

Definition initial_rows : list (A * list A') :=
  let HACK go := go domain' in
  HACK $ fun values => map (fun x => (x, values)) domain.

Lemma initial_covers (x : A) (y : A')
  (MEMBER : L.In x domain)
  (MEMBER' : L.In y domain')
  : contains initial_rows x y.
Proof.
  unfold initial_rows, B.dollar. induction domain as [ | x' xs IH]; [contradiction | ].
  simpl. rewrite contains_cons. destruct MEMBER as [<- | MEMBER].
  { left. now split. }
  right. eapply IH. exact MEMBER.
Qed.

Lemma row_sn (x : A) (ys : list A')
  (NORMAL : SN.sn SN.deletion ys)
  : SN.sn row_deletion (x, ys).
Proof.
  eapply SN.inverse_image_sn with (R' := @SN.deletion A') (f := snd).
  - intros row row' STEP. destruct STEP. exact STEP.
  - exact NORMAL.
Defined.

Fixpoint initial_rows_sn (xs : list A) (NORMAL : SN.sn SN.deletion domain') {struct xs} : SN.sn (ListComponentSN.list_component row_deletion) (map (fun x => (x, domain')) xs).
Proof.
  destruct xs as [ | x xs].
  - econs. intros rows STEP. inv STEP.
  - eapply ListComponentSN.list_component_cons_sn.
    + eapply row_sn. exact NORMAL.
    + eapply initial_rows_sn. exact NORMAL.
Defined.

Theorem growth_hasSN
  : SN.hasSN growth.
Proof.
  intros p. eapply growth_sn with (rows := initial_rows).
  - eapply initial_rows_sn. eapply SN.deletion_hasSN.
  - intros x y MEMBER MEMBER' FRESH. eapply initial_covers; [exact MEMBER | exact MEMBER'].
Defined.
End ROWS.
End FiniteRowsSN.

Module FiniteCubeSN.

Section CUBE.

Context {A : Type} {A' : Type} {A'' : Type} {EQ_DEC : hasEqDec A} {EQ_DEC' : hasEqDec A'} {EQ_DEC'' : hasEqDec A''}.
#[local] Abbreviation cells := (list (A' * list A''))%type.
#[local] Abbreviation cell_step := (ListComponentSN.list_component (@FiniteRowsSN.row_deletion A' A'')).

Definition contains (rows : list (A * cells)) (x : A) : A' -> A'' -> Prop :=
  FiniteRowsSN.contains (L.concat (map snd (filter (fun row => Prelude.eqb (fst row) x) rows))).

Lemma contains_cons (x : A) (row : cells) (rows : list (A * cells)) (x' : A) (y : A') (z : A'')
  : contains ((x, row) :: rows) x' y z <-> ((x = x' /\ FiniteRowsSN.contains row y z) \/ contains rows x' y z).
Proof.
  unfold contains. simpl. destruct (Prelude.eqb x x') eqn: EQ; simpl.
  - rewrite eqb_eq in EQ. subst x'. unfold FiniteRowsSN.contains.
    rewrite L.filter_app, L.map_app, L.concat_app, L.in_app_iff. tauto.
  - rewrite eqb_neq in EQ. tauto.
Qed.

Fixpoint erase (x : A) (y : A') (z : A'') (rows : list (A * cells)) : option (list (A * cells)) :=
  match rows with
  | [] => None
  | (x', row) :: rows' =>
    if EQ_DEC x x' then
      match FiniteRowsSN.erase_row y z row with
      | Some row' => Some ((x', row') :: rows')
      | None => option_map (cons (x', row)) (erase x y z rows')
      end
    else
      option_map (cons (x', row)) (erase x y z rows')
  end.

Variant row_deletion : A * cells -> A * cells -> Prop :=
  | row_deletion_intro (x : A) (row : cells) (row' : cells)
    (STEP : cell_step row row')
    : row_deletion (x, row) (x, row').

Lemma erase_step (x : A) (y : A') (z : A'') (rows : list (A * cells)) (rows' : list (A * cells))
  (ERASE : erase x y z rows = Some rows')
  : ListComponentSN.list_component row_deletion rows rows'.
Proof.
  revert rows' ERASE. induction rows as [ | [x' row] rows IH]; intros rows' ERASE; simpl in ERASE; [discriminate | ].
  destruct (EQ_DEC x x') as [SAME | DIFFERENT].
  - destruct (FiniteRowsSN.erase_row y z row) as [row' | ] eqn: REMOVE.
    + injection ERASE as <-. eapply ListComponentSN.list_component_head. econs. eapply FiniteRowsSN.erase_row_step. exact REMOVE.
    + destruct (erase x y z rows) as [rows'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
      eapply ListComponentSN.list_component_tail. eapply IH. reflexivity.
  - destruct (erase x y z rows) as [rows'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
    eapply ListComponentSN.list_component_tail. eapply IH. reflexivity.
Defined.

Lemma erase_none (x : A) (y : A') (z : A'') (rows : list (A * cells))
  (ERASE : erase x y z rows = None)
  : ~ contains rows x y z.
Proof.
  induction rows as [ | [x' row] rows IH].
  { unfold contains, FiniteRowsSN.contains. simpl. tauto. }
  simpl in ERASE. rewrite contains_cons. destruct (EQ_DEC x x') as [<- | DIFFERENT].
  - destruct (FiniteRowsSN.erase_row y z row) as [row' | ] eqn: REMOVE; [discriminate | ].
    destruct (erase x y z rows) as [rows' | ] eqn: REST; [discriminate | ].
    intros [[_ MEMBER] | MEMBER].
    + eapply @FiniteRowsSN.erase_row_none with (A := A') (A' := A'') (EQ_DEC := EQ_DEC') (EQ_DEC' := EQ_DEC''); [exact REMOVE | exact MEMBER].
    + eapply IH; [reflexivity | exact MEMBER].
  - destruct (erase x y z rows) as [rows' | ] eqn: REST; [discriminate | ].
    intros [[EQ _] | MEMBER]; [congruence | ]. eapply IH; [reflexivity | exact MEMBER].
Qed.

Lemma erase_preserves (x : A) (y : A') (z : A'') (rows : list (A * cells)) (rows' : list (A * cells)) (x' : A) (y' : A') (z' : A'')
  (ERASE : erase x y z rows = Some rows')
  (DIFFERENT : x' ≠ x \/ y' ≠ y \/ z' ≠ z)
  (MEMBER : contains rows x' y' z')
  : contains rows' x' y' z'.
Proof.
  revert rows' ERASE. induction rows as [ | [x'' row] rows IH]; intros rows' ERASE; [discriminate | ].
  simpl in ERASE. rewrite contains_cons in MEMBER. destruct (EQ_DEC x x'') as [<- | NE].
  - destruct (FiniteRowsSN.erase_row y z row) as [row' | ] eqn: REMOVE.
    + injection ERASE as <-. rewrite contains_cons. destruct MEMBER as [[<- MEMBER] | MEMBER]; [ | now right].
      left. split; [reflexivity | ]. eapply FiniteRowsSN.erase_row_preserves; [exact REMOVE | tauto | exact MEMBER].
    + destruct (erase x y z rows) as [rows'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
      rewrite contains_cons. destruct MEMBER as [MEMBER | MEMBER]; [now left | ].
      right. eapply IH; [exact MEMBER | reflexivity].
  - destruct (erase x y z rows) as [rows'' | ] eqn: REST; [ | discriminate]. injection ERASE as <-.
    rewrite contains_cons. destruct MEMBER as [MEMBER | MEMBER]; [now left | ].
    right. eapply IH; [exact MEMBER | reflexivity].
Qed.

Variable domain : list A.
Variable domain' : list A'.
Variable domain'' : list A''.

Variant growth (p : A -> A' -> A'' -> Prop) (p' : A -> A' -> A'' -> Prop) : Prop :=
  | growth_intro (x : A) (y : A') (z : A'')
    (MEMBER : L.In x domain)
    (MEMBER' : L.In y domain')
    (MEMBER'' : L.In z domain'')
    (FRESH : ~ p x y z)
    (PRESENT : p' x y z)
    (MONOTONE : forall x', forall y', forall z', p x' y' z' -> p' x' y' z').

Fixpoint growth_sn (rows : list (A * cells)) (NORMAL : SN.sn (ListComponentSN.list_component row_deletion) rows) (p : A -> A' -> A'' -> Prop) (COVERS : forall x, forall y, forall z, L.In x domain -> L.In y domain' -> L.In z domain'' -> ~ p x y z -> contains rows x y z) {struct NORMAL} : SN.sn growth p.
Proof.
  destruct NORMAL as [NEXT]. econs. intros p' STEP. destruct STEP as [x y z MEMBER MEMBER' MEMBER'' FRESH PRESENT MONOTONE].
  destruct (erase x y z rows) as [rows' | ] eqn: ERASE.
  - eapply growth_sn with (rows := rows').
    + eapply NEXT. eapply erase_step. exact ERASE.
    + intros x' y' z' INSIDE INSIDE' INSIDE'' FRESH'. eapply erase_preserves; [exact ERASE | | ].
      * destruct (EQ_DEC x' x) as [<- | NE]; [ | now left]. right.
        destruct (EQ_DEC' y' y) as [<- | NE]; [ | now left]. right. intros <-. contradiction.
      * eapply COVERS; [exact INSIDE | exact INSIDE' | exact INSIDE'' | ].
        intros OLD. contradiction FRESH'. now eapply MONOTONE.
  - exfalso. eapply erase_none; [exact ERASE | ]. eapply COVERS; [exact MEMBER | exact MEMBER' | exact MEMBER'' | exact FRESH].
Defined.

Definition initial_rows : list (A * cells) :=
  let HACK go := go (FiniteRowsSN.initial_rows domain' domain'') in
  HACK $ fun rows => map (fun x => (x, rows)) domain.

Lemma initial_covers (x : A) (y : A') (z : A'')
  (MEMBER : L.In x domain)
  (MEMBER' : L.In y domain')
  (MEMBER'' : L.In z domain'')
  : contains initial_rows x y z.
Proof.
  unfold initial_rows, B.dollar. induction domain as [ | x' xs IH]; [contradiction | ].
  simpl. rewrite contains_cons. destruct MEMBER as [<- | MEMBER].
  - left. split; [reflexivity | ]. eapply FiniteRowsSN.initial_covers; [exact MEMBER' | exact MEMBER''].
  - right. eapply IH. exact MEMBER.
Qed.

Lemma row_sn (x : A) (row : cells)
  (NORMAL : SN.sn cell_step row)
  : SN.sn row_deletion (x, row).
Proof.
  eapply SN.inverse_image_sn with (R' := cell_step) (f := snd).
  - intros row' row'' STEP. destruct STEP. exact STEP.
  - exact NORMAL.
Defined.

Fixpoint initial_rows_sn (xs : list A) (row : cells) (NORMAL : SN.sn cell_step row) {struct xs} : SN.sn (ListComponentSN.list_component row_deletion) (map (fun x => (x, row)) xs).
Proof.
  destruct xs as [ | x xs].
  - econs. intros rows STEP. inv STEP.
  - eapply ListComponentSN.list_component_cons_sn.
    + eapply row_sn. exact NORMAL.
    + eapply initial_rows_sn. exact NORMAL.
Defined.

Theorem growth_hasSN
  : SN.hasSN growth.
Proof.
  intros p. eapply growth_sn with (rows := initial_rows).
  - eapply initial_rows_sn. eapply FiniteRowsSN.initial_rows_sn. eapply SN.deletion_hasSN.
  - intros x y z MEMBER MEMBER' MEMBER'' FRESH. eapply initial_covers; [exact MEMBER | exact MEMBER' | exact MEMBER''].
Defined.

End CUBE.

End FiniteCubeSN.

#[global]
Instance stateT_callable {S : Type} {M : Type -> Type} {X : Type} : B.callable (B.stateT S M X) (fun _ => S) (fun _ => fun _ : S => M (X * S)%type) :=
  { call := @B.runStateT S M X }.

(** For [(k x) .@ s] the expected result can constrain [Arg] to
    [fun _ => ?T]. Retry with the state type taken from the computation. *)
#[global] Hint Extern 10 (B.callable ?F ?Arg _) => has_evar Arg; lazymatch eval cbv beta in F with B.stateT ?S _ _ => autoapply (@stateT_callable S) with typeclass_instances end : typeclass_instances.
