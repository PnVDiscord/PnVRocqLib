Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.X.

(** A copy of [Stdlib.FSets.FMapPositive.PositiveMap] whose [t] is the template-polymorphic inductive itself, so that [NMap.t] can be universe polymorphic; the functions are the same, so [elements] keeps its order. *)
Module PositiveMap.

#[universes(template)]
Inductive t (A : Type) : Type :=
  | Leaf
  | Node (l : t A) (o : option A) (r : t A).

#[global] Arguments Leaf {A}.
#[global] Arguments Node {A} l o r.

Section METHODS.

Context {A : Type}.

Definition empty : t A :=
  Leaf.

Fixpoint find (i : positive) (m : t A) {struct i} : option A :=
  match m with
  | Leaf => None
  | Node l o r =>
    match i with
    | xH => o
    | xO i' => find i' l
    | xI i' => find i' r
    end
  end.

Fixpoint add (i : positive) (v : A) (m : t A) {struct i} : t A :=
  match m with
  | Leaf =>
    match i with
    | xH => Node Leaf (Some v) Leaf
    | xO i' => Node (add i' v Leaf) None Leaf
    | xI i' => Node Leaf None (add i' v Leaf)
    end
  | Node l o r =>
    match i with
    | xH => Node l (Some v) r
    | xO i' => Node (add i' v l) o r
    | xI i' => Node l o (add i' v r)
    end
  end.

Fixpoint remove (i : positive) (m : t A) {struct i} : t A :=
  match i with
  | xH =>
    match m with
    | Leaf => Leaf
    | Node Leaf _ Leaf => Leaf
    | Node l _ r => Node l None r
    end
  | xO i' =>
    match m with
    | Leaf => Leaf
    | Node l None Leaf =>
      match remove i' l with
      | Leaf => Leaf
      | m' => Node m' None Leaf
      end
    | Node l o r => Node (remove i' l) o r
    end
  | xI i' =>
    match m with
    | Leaf => Leaf
    | Node Leaf None r =>
      match remove i' r with
      | Leaf => Leaf
      | m' => Node Leaf None m'
      end
    | Node l o r => Node l o (remove i' r)
    end
  end.

Fixpoint append (i : positive) (j : positive) {struct i} : positive :=
  match i with
  | xH => j
  | xO i' => xO (append i' j)
  | xI i' => xI (append i' j)
  end.

Fixpoint xelements (m : t A) (i : positive) {struct m} : list (positive * A) :=
  match m with
  | Leaf => []
  | Node l None r => xelements l (append i (xO xH)) ++ xelements r (append i (xI xH))
  | Node l (Some x) r => xelements l (append i (xO xH)) ++ (i, x) :: xelements r (append i (xI xH))
  end.

Definition elements (m : t A) : list (positive * A) :=
  xelements m xH.

End METHODS.

Lemma find_leaf {A : Type} (i : positive)
  : find i (@Leaf A) = None.
Proof.
  destruct i; reflexivity.
Qed.

Lemma gempty {A : Type} (i : positive)
  : find i (@empty A) = None.
Proof.
  exact (find_leaf i).
Qed.

Lemma gss {A : Type} (i : positive) (x : A) (m : t A)
  : find i (add i x m) = Some x.
Proof.
  revert m. induction i as [i IH | i IH | ]; intros [ | l o r]; simpl; eauto.
Qed.

Lemma gso {A : Type} (i : positive) (j : positive) (x : A) (m : t A)
  (NE : i ≠ j)
  : find i (add j x m) = find i m.
Proof.
  revert j m NE. induction i as [i IH | i IH | ]; intros [j | j | ] [ | l o r] NE; simpl; try reflexivity.
  all: try (rewrite IH by congruence); try (eapply find_leaf); congruence.
Qed.

Lemma remove_leaf {A : Type} (i : positive)
  : remove i (@Leaf A) = Leaf.
Proof.
  destruct i; reflexivity.
Qed.

Lemma find_remove_xH {A : Type} (i : positive) (l : t A) (o : option A) (r : t A)
  : find i (remove xH (Node l o r)) = find i (Node l None r).
Proof.
  destruct l, r; simpl; try reflexivity.
  destruct i; simpl; now rewrite ?find_leaf.
Qed.

Lemma find_remove_xO {A : Type} (i : positive) (j : positive) (l : t A) (o : option A) (r : t A)
  : find i (remove (xO j) (Node l o r)) = find i (Node (remove j l) o r).
Proof.
  destruct o, r; simpl; try reflexivity.
  destruct (remove j l); simpl; try reflexivity.
  destruct i; simpl; now rewrite ?find_leaf.
Qed.

Lemma find_remove_xI {A : Type} (i : positive) (j : positive) (l : t A) (o : option A) (r : t A)
  : find i (remove (xI j) (Node l o r)) = find i (Node l o (remove j r)).
Proof.
  destruct l, o; simpl; try reflexivity.
  destruct (remove j r); simpl; try reflexivity.
  destruct i; simpl; now rewrite ?find_leaf.
Qed.

Lemma grs {A : Type} (i : positive) (m : t A)
  : find i (remove i m) = None.
Proof.
  revert m. induction i as [i IH | i IH | ]; intros [ | l o r].
  - rewrite remove_leaf. eapply find_leaf.
  - rewrite find_remove_xI. simpl. eapply IH.
  - rewrite remove_leaf. eapply find_leaf.
  - rewrite find_remove_xO. simpl. eapply IH.
  - reflexivity.
  - rewrite find_remove_xH. reflexivity.
Qed.

Lemma gro {A : Type} (i : positive) (j : positive) (m : t A)
  (NE : i ≠ j)
  : find i (remove j m) = find i m.
Proof.
  revert j m NE. induction i as [i IH | i IH | ]; intros j [ | l o r] NE; [rewrite remove_leaf; reflexivity | | rewrite remove_leaf; reflexivity | | rewrite remove_leaf; reflexivity | ].
  all: destruct j as [j | j | ]; [rewrite find_remove_xI | rewrite find_remove_xO | rewrite find_remove_xH]; simpl; try reflexivity.
  all: try (eapply IH; congruence); congruence.
Qed.

Lemma append_xO (i : positive) (j : positive)
  : append i (xO j) = append (append i (xO xH)) j.
Proof.
  induction i as [i IH | i IH | ]; simpl; congruence.
Qed.

Lemma append_xI (i : positive) (j : positive)
  : append i (xI j) = append (append i (xI xH)) j.
Proof.
  induction i as [i IH | i IH | ]; simpl; congruence.
Qed.

Lemma append_xH (i : positive)
  : append i xH = i.
Proof.
  induction i as [i IH | i IH | ]; simpl; congruence.
Qed.

Lemma in_xelements_iff {A : Type} (m : t A) (i : positive) (k : positive) (v : A)
  : L.In (k, v) (xelements m i) <-> (exists j, k = append i j /\ find j m = Some v).
Proof.
  revert i. induction m as [ | l IHl o r IHr]; intros i.
  - simpl. split; [tauto | intros (j & _ & FIND)]. now rewrite find_leaf in FIND.
  - assert (MIDDLE : (exists j, k = append i j /\ find j (Node l o r) = Some v) <-> ((exists j, k = append (append i (xO xH)) j /\ find j l = Some v) \/ (k = i /\ o = Some v) \/ (exists j, k = append (append i (xI xH)) j /\ find j r = Some v))).
    { split.
      - intros ([j | j | ] & -> & FIND); simpl in FIND.
        + right. right. exists j. split; [eapply append_xI | exact FIND].
        + left. exists j. split; [eapply append_xO | exact FIND].
        + right. left. split; [eapply append_xH | exact FIND].
      - intros [(j & -> & FIND) | [(-> & ->) | (j & -> & FIND)]].
        + exists (xO j). split; [symmetry; eapply append_xO | exact FIND].
        + exists xH. split; [symmetry; eapply append_xH | reflexivity].
        + exists (xI j). split; [symmetry; eapply append_xI | exact FIND].
    }
    rewrite MIDDLE. destruct o as [x | ]; cbn [xelements]; rewrite L.in_app_iff, IHl.
    + cbn [L.In]. rewrite IHr. split.
      * intros [IN | [EQ | IN]]; [left; exact IN | right; left; split; congruence | right; right; exact IN].
      * intros [IN | [[-> EQ] | IN]]; [left; exact IN | right; left; congruence | right; right; exact IN].
    + rewrite IHr. split.
      * intros [IN | IN]; [left; exact IN | right; right; exact IN].
      * intros [IN | [[_ EQ] | IN]]; [left; exact IN | discriminate | right; exact IN].
Qed.

Lemma elements_correct {A : Type} (m : t A) (i : positive) (v : A)
  (FIND : find i m = Some v)
  : L.In (i, v) (elements m).
Proof.
  unfold elements. rewrite in_xelements_iff. now exists i.
Qed.

Lemma elements_complete {A : Type} (m : t A) (i : positive) (v : A)
  (IN : L.In (i, v) (elements m))
  : find i m = Some v.
Proof.
  unfold elements in IN. rewrite in_xelements_iff in IN. now destruct IN as (j & -> & FIND).
Qed.

End PositiveMap.

Module BinaryTrie.

Module NMap.

#[universes(polymorphic=yes)]
Definition t@{u | } (A : Type@{u}) : Type@{u} :=
  (option A * PositiveMap.t A)%type.

#[global] Typeclasses Opaque t.

Section METHODS.

Context {A : Type}.

Definition empty : t A :=
  (None, PositiveMap.empty).

#[global]
Instance t_hasEmpty : hasEmpty (t A) :=
  empty.

Definition lookup (key : N) (table : t A) : option A :=
  match key with
  | N0 => fst table
  | Npos key' => PositiveMap.find key' (snd table)
  end.

Definition insert (key : N) (value : A) (table : t A) : t A :=
  match key with
  | N0 => (Some value, snd table)
  | Npos key' => (fst table, PositiveMap.add key' value (snd table))
  end.

Definition remove (key : N) (table : t A) : t A :=
  match key with
  | N0 => (None, snd table)
  | Npos key' => (fst table, PositiveMap.remove key' (snd table))
  end.

Definition elements (table : t A) : list (N * A) :=
  let items := map (fun '(key, value) => (Npos key, value)) (PositiveMap.elements (snd table)) in
  maybe items (fun value => (0%N, value) :: items) (fst table).

Corollary lookup_empty (key : N)
  : lookup key empty = None.
Proof.
  destruct key; simpl; [reflexivity | eapply PositiveMap.gempty].
Qed.

Corollary lookup_insert_eq (key : N) (value : A) (table : t A)
  : lookup key (insert key value table) = Some value.
Proof.
  destruct key; simpl; [reflexivity | eapply PositiveMap.gss].
Qed.

Lemma lookup_insert_ne (key : N) (value : A) (table : t A) (key' : N)
  (NE : key' ≠ key)
  : lookup key' (insert key value table) = lookup key' table.
Proof.
  destruct key, key'; simpl; try reflexivity; [contradiction | ].
  eapply PositiveMap.gso. congruence.
Qed.

Corollary lookup_remove_eq (key : N) (table : t A)
  : lookup key (remove key table) = None.
Proof.
  destruct key; simpl; [reflexivity | eapply PositiveMap.grs].
Qed.

Definition of_list : list (N * A) -> t A :=
  L.fold_right (fun entry : N * A => insert (fst entry) (snd entry)) empty.

Lemma lookup_of_list (entries : list (N * A)) (key : N)
  : lookup key (of_list entries) = option_map snd (L.find (fun entry : N * A => N.eqb (fst entry) key) entries).
Proof.
  induction entries as [ | [key' value] entries IH]; simpl.
  - eapply lookup_empty.
  - destruct (N.eqb_spec key' key) as [-> | NE].
    + eapply lookup_insert_eq.
    + rewrite lookup_insert_ne by congruence. exact IH.
Qed.

Definition indexed (xs : list A) : t A :=
  of_list (L.mapi_from (fun q : nat => fun x : A => (N.of_nat q, x)) 0 xs).

Lemma lookup_mapi_from (xs : list A) (start : nat) (q : nat)
  : lookup (N.of_nat (start + q)) (of_list (L.mapi_from (fun q' : nat => fun x : A => (N.of_nat q', x)) start xs)) = L.nth_error xs q.
Proof.
  revert start q. induction xs as [ | x xs IH]; intros start q.
  - simpl. rewrite lookup_empty. now destruct q.
  - destruct q as [ | q].
    + simpl. rewrite Nat.add_0_r. eapply lookup_insert_eq.
    + simpl.
      rewrite lookup_insert_ne by lia.
      replace (start + S q) with (S start + q) by lia. eapply IH.
Qed.

Corollary lookup_indexed (xs : list A) (q : nat)
  : lookup (N.of_nat q) (indexed xs) = L.nth_error xs q.
Proof.
  exact (lookup_mapi_from xs 0 q).
Qed.

Lemma lookup_remove_ne (key : N) (table : t A) (key' : N)
  (NE : key' ≠ key)
  : lookup key' (remove key table) = lookup key' table.
Proof.
  destruct key, key'; simpl; try reflexivity; [contradiction | ].
  eapply PositiveMap.gro. congruence.
Qed.

Lemma elements_spec (table : t A) (key : N) (value : A)
  : L.In (key, value) (elements table) <-> lookup key table = Some value.
Proof.
  destruct table as [zero positive]. unfold elements, lookup. cbn [fst snd]. split.
  - intros MEMBER. destruct zero as [value' | ]; simpl in MEMBER.
    + destruct MEMBER as [EQ | MEMBER].
      * injection EQ as <- <-. reflexivity.
      * rewrite L.in_map_iff in MEMBER. destruct MEMBER as ([key' value''] & EQ & MEMBER). injection EQ as <- <-.
        now eapply PositiveMap.elements_complete.
    + rewrite L.in_map_iff in MEMBER. destruct MEMBER as ([key' value'] & EQ & MEMBER). injection EQ as <- <-.
      now eapply PositiveMap.elements_complete.
  - destruct key as [ | key]; intros LOOKUP.
    + simpl in LOOKUP. subst zero. now left.
    + obtain MEMBER with LOOKUP by PositiveMap.elements_correct.
      assert (MEMBER' : L.In (Npos key, value) (map (fun '(key', value') => (Npos key', value')) (PositiveMap.elements positive))).
      { rewrite L.in_map_iff. exists (key, value). now split. }
      destruct zero; simpl; [now right | exact MEMBER'].
Qed.

End METHODS.

End NMap.

Module NSet.

Definition t : Set :=
  NMap.t unit.

#[global] Typeclasses Opaque t.

Definition empty : t :=
  NMap.empty.

#[global]
Instance t_hasEmpty : hasEmpty t :=
  empty.

Definition mem (key : N) (values : t) : bool :=
  maybe false (fun _ => true) (NMap.lookup key values).

Definition add (key : N) : t -> t :=
  NMap.insert key tt.

Definition remove : N -> t -> t :=
  NMap.remove.

Definition elements (values : t) : list N :=
  map fst (NMap.elements values).

Definition from_list (keys : list N) : t :=
  L.fold_left (fun values => fun key => add key values) keys empty.

Corollary mem_lookup (key : N) (values : t)
  : mem key values = true <-> NMap.lookup key values = Some tt.
Proof.
  unfold mem. destruct (NMap.lookup key values) as [[] | ]; simpl; split; congruence.
Qed.

Corollary mem_empty (key : N)
  : mem key empty = false.
Proof.
  unfold mem, empty. now rewrite NMap.lookup_empty.
Qed.

Lemma mem_add (key : N) (values : t) (key' : N)
  : mem key' (add key values) = true <-> (key' = key \/ mem key' values = true).
Proof.
  rewrite !mem_lookup. unfold add. destruct (N.eq_dec key' key) as [-> | NE].
  - rewrite NMap.lookup_insert_eq. tauto.
  - rewrite NMap.lookup_insert_ne by exact NE. tauto.
Qed.

Lemma mem_spec (key : N) (values : t)
  : mem key values = true <-> L.In key (elements values).
Proof.
  rewrite mem_lookup. unfold elements. rewrite L.in_map_iff. split.
  - intros LOOKUP. exists (key, tt). split; [reflexivity | ]. now rewrite NMap.elements_spec.
  - intros ([key' []] & EQ & MEMBER). simpl in EQ. subst key'. now rewrite NMap.elements_spec in MEMBER.
Qed.

Corollary elements_empty
  : elements empty = [].
Proof.
  reflexivity.
Qed.

Corollary in_add_iff (key : N) (values : t) (key' : N)
  : L.In key' (elements (add key values)) <-> (key' = key \/ L.In key' (elements values)).
Proof.
  rewrite <- !mem_spec. now rewrite <- mem_add.
Qed.

Lemma mem_remove (key : N) (values : t) (key' : N)
  : mem key' (remove key values) = true <-> (mem key' values = true /\ key' ≠ key).
Proof.
  rewrite !mem_lookup. unfold remove. destruct (N.eq_dec key' key) as [-> | NE].
  - rewrite NMap.lookup_remove_eq. split; [discriminate | tauto].
  - rewrite NMap.lookup_remove_ne by exact NE. tauto.
Qed.

Corollary in_remove_iff (key : N) (values : t) (key' : N)
  : L.In key' (elements (remove key values)) <-> (L.In key' (elements values) /\ key' ≠ key).
Proof.
  rewrite <- !mem_spec. now rewrite <- mem_remove.
Qed.

Lemma fold_left_add_spec (keys : list N) (values : t) (key : N)
  : L.In key (elements (L.fold_left (fun values' => fun key' => add key' values') keys values)) <-> (L.In key keys \/ L.In key (elements values)).
Proof.
  revert values. induction keys as [ | key' keys IH]; intros values; simpl; [tauto | ].
  rewrite IH, in_add_iff. intuition congruence.
Qed.

Corollary from_list_spec (keys : list N) (key : N)
  : L.In key (elements (from_list keys)) <-> L.In key keys.
Proof.
  unfold from_list. rewrite fold_left_add_spec, elements_empty. simpl. tauto.
Qed.

End NSet.

Module HMap.

#[universes(polymorphic=yes)]
Definition t@{u | } (A : Type@{u}) : Type@{u} :=
  NMap.t (NMap.t A).

#[global] Typeclasses Opaque t.

Section METHODS.

Context {A : Type}.

Definition empty : t A :=
  NMap.empty.

#[global]
Instance t_hasEmpty : hasEmpty (t A) :=
  empty.

Definition lookup (key : N * N) (table : t A) : option A :=
  maybe None (NMap.lookup (snd key)) (NMap.lookup (fst key) table).

Definition insert (key : N * N) (value : A) (table : t A) : t A :=
  let row := maybe NMap.empty id (NMap.lookup (fst key) table) in
  NMap.insert (fst key) (NMap.insert (snd key) value row) table.

Definition remove (key : N * N) (table : t A) : t A :=
  maybe table (fun row => NMap.insert (fst key) (NMap.remove (snd key) row) table) (NMap.lookup (fst key) table).

Definition elements (table : t A) : list ((N * N) * A) :=
  flat_map (fun '(key, row) => map (fun '(key', value) => ((key, key'), value)) (NMap.elements row)) (NMap.elements table).

End METHODS.

Corollary lookup_empty {A : Type} (key : N * N)
  : lookup key (@empty A) = None.
Proof.
  unfold lookup, empty. now rewrite NMap.lookup_empty.
Qed.

Corollary lookup_row {A : Type} (key : N * N) (table : t A)
  : lookup key table = NMap.lookup (snd key) (maybe NMap.empty id (NMap.lookup (fst key) table)).
Proof.
  unfold lookup. destruct (NMap.lookup (fst key) table); simpl; [reflexivity | ]. now rewrite NMap.lookup_empty.
Qed.

Corollary lookup_insert_eq {A : Type} (key : N * N) (value : A) (table : t A)
  : lookup key (insert key value table) = Some value.
Proof.
  unfold lookup, insert. rewrite NMap.lookup_insert_eq. simpl. eapply NMap.lookup_insert_eq.
Qed.

Lemma lookup_insert_ne {A : Type} (key : N * N) (value : A) (table : t A) (key' : N * N)
  (NE : key' ≠ key)
  : lookup key' (insert key value table) = lookup key' table.
Proof.
  destruct key as [key key'']. destruct key' as [key' key''']. unfold insert. cbn [fst snd].
  destruct (N.eq_dec key' key) as [-> | NE'].
  - unfold lookup at 1. cbn [fst snd]. rewrite NMap.lookup_insert_eq. simpl.
    rewrite NMap.lookup_insert_ne by congruence. symmetry. eapply lookup_row.
  - unfold lookup. cbn [fst snd]. now rewrite NMap.lookup_insert_ne by exact NE'.
Qed.

Lemma lookup_remove_eq {A : Type} (key : N * N) (table : t A)
  : lookup key (remove key table) = None.
Proof.
  unfold remove. destruct (NMap.lookup (fst key) table) as [row | ] eqn: ROW; simpl.
  - unfold lookup. rewrite NMap.lookup_insert_eq. simpl. eapply NMap.lookup_remove_eq.
  - unfold lookup. now rewrite* (NMap.lookup (fst key) table) by ROW.
Qed.

Lemma lookup_remove_ne {A : Type} (key : N * N) (table : t A) (key' : N * N)
  (NE : key' ≠ key)
  : lookup key' (remove key table) = lookup key' table.
Proof.
  unfold remove. destruct (NMap.lookup (fst key) table) as [row | ] eqn: ROW; simpl; [ | reflexivity].
  unfold lookup. destruct (N.eq_dec (fst key') (fst key)) as [EQ | NE'].
  - rewrite EQ, NMap.lookup_insert_eq, ROW. simpl. eapply NMap.lookup_remove_ne.
    destruct key, key'; simpl in *. congruence.
  - now rewrite NMap.lookup_insert_ne by exact NE'.
Qed.

Lemma elements_spec {A : Type} (table : t A) (key : N * N) (value : A)
  : L.In (key, value) (elements table) <-> lookup key table = Some value.
Proof.
  unfold elements. rewrite L.in_flat_map. split.
  - intros ([key' row] & ROW & MEMBER). rewrite L.in_map_iff in MEMBER. destruct MEMBER as ([key'' value'] & EQ & MEMBER).
    injection EQ as <- <-. rewrite NMap.elements_spec in ROW. rewrite NMap.elements_spec in MEMBER. unfold lookup. cbn [fst snd]. now rewrite* (NMap.lookup key' table) by ROW.
  - destruct key as [key key']. unfold lookup. cbn [fst snd]. destruct (NMap.lookup key table) as [row | ] eqn: ROW; simpl; [ | discriminate].
    intros MEMBER. exists (key, row). split.
    + now rewrite NMap.elements_spec.
    + rewrite L.in_map_iff. exists (key', value). split; [reflexivity | ]. now rewrite NMap.elements_spec.
Qed.

End HMap.

Module HSet.

Definition t : Set :=
  HMap.t unit.

#[global] Typeclasses Opaque t.

Definition empty : t :=
  HMap.empty.

#[global]
Instance t_hasEmpty : hasEmpty t :=
  empty.

Definition mem (key : N * N) (values : t) : bool :=
  maybe false (fun _ => true) (HMap.lookup key values).

Definition add (key : N * N) : t -> t :=
  HMap.insert key tt.

Definition remove : N * N -> t -> t :=
  HMap.remove.

Definition elements (values : t) : list (N * N) :=
  map fst (HMap.elements values).

Definition from_list (keys : list (N * N)) : t :=
  L.fold_left (fun values => fun key => add key values) keys empty.

Corollary mem_lookup (key : N * N) (values : t)
  : mem key values = true <-> HMap.lookup key values = Some tt.
Proof.
  unfold mem. destruct (HMap.lookup key values) as [[] | ]; simpl; split; congruence.
Qed.

Corollary mem_empty (key : N * N)
  : mem key empty = false.
Proof.
  unfold mem, empty. now rewrite HMap.lookup_empty.
Qed.

Lemma mem_add (key : N * N) (values : t) (key' : N * N)
  : mem key' (add key values) = true <-> (key' = key \/ mem key' values = true).
Proof.
  rewrite !mem_lookup. unfold add. destruct (pair_hasEqdec N.eq_dec N.eq_dec key' key) as [-> | NE].
  - rewrite HMap.lookup_insert_eq. tauto.
  - rewrite HMap.lookup_insert_ne by exact NE. tauto.
Qed.

Lemma mem_spec (key : N * N) (values : t)
  : mem key values = true <-> L.In key (elements values).
Proof.
  rewrite mem_lookup. unfold elements. rewrite L.in_map_iff. split.
  - intros LOOKUP. exists (key, tt). split; [reflexivity | ]. now rewrite HMap.elements_spec.
  - intros ([key' []] & EQ & MEMBER). simpl in EQ. subst key'. now rewrite HMap.elements_spec in MEMBER.
Qed.

Corollary elements_empty
  : elements empty = [].
Proof.
  reflexivity.
Qed.

Corollary in_add_iff (key : N * N) (values : t) (key' : N * N)
  : L.In key' (elements (add key values)) <-> (key' = key \/ L.In key' (elements values)).
Proof.
  rewrite <- !mem_spec. now rewrite <- mem_add.
Qed.

Lemma mem_remove (key : N * N) (values : t) (key' : N * N)
  : mem key' (remove key values) = true <-> (mem key' values = true /\ key' ≠ key).
Proof.
  rewrite !mem_lookup. unfold remove. destruct (pair_hasEqdec N.eq_dec N.eq_dec key' key) as [-> | NE].
  - rewrite HMap.lookup_remove_eq. split; [discriminate | tauto].
  - rewrite HMap.lookup_remove_ne by exact NE. tauto.
Qed.

Corollary in_remove_iff (key : N * N) (values : t) (key' : N * N)
  : L.In key' (elements (remove key values)) <-> (L.In key' (elements values) /\ key' ≠ key).
Proof.
  rewrite <- !mem_spec. now rewrite <- mem_remove.
Qed.

Lemma fold_left_add_spec (keys : list (N * N)) (values : t) (key : N * N)
  : L.In key (elements (L.fold_left (fun values' => fun key' => add key' values') keys values)) <-> (L.In key keys \/ L.In key (elements values)).
Proof.
  revert values. induction keys as [ | key' keys IH]; intros values; simpl; [tauto | ].
  rewrite IH, in_add_iff. intuition congruence.
Qed.

Corollary from_list_spec (keys : list (N * N)) (key : N * N)
  : L.In key (elements (from_list keys)) <-> L.In key keys.
Proof.
  unfold from_list. rewrite fold_left_add_spec, elements_empty. simpl. tauto.
Qed.

Corollary in_empty_eq_iff (key : N * N)
  : L.In key (elements empty) <-> False.
Proof.
  rewrite elements_empty. simpl. tauto.
Qed.

Corollary in_add_eq_iff (key : N * N) (values : t) (key' : N * N)
  : L.In key' (elements (add key values)) <-> (key = key' \/ L.In key' (elements values)).
Proof.
  rewrite in_add_iff. intuition congruence.
Qed.

Corollary mem_eq_spec (key : N * N) (values : t) (b : bool)
  : mem key values = b <-> (if b then L.In key (elements values) else ~ L.In key (elements values)).
Proof.
  destruct b; [now rewrite <- mem_spec | ]. rewrite <- not_true_iff_false, mem_spec. reflexivity.
Qed.

Definition filter (p : N * N -> bool) (values : t) : t :=
  from_list (L.filter p (elements values)).

Corollary in_filter_eq_iff (p : N * N -> bool) (values : t) (key : N * N)
  : L.In key (elements (filter p values)) <-> (L.In key (elements values) /\ p key = true).
Proof.
  unfold filter. rewrite from_list_spec. now rewrite <- L.filter_In.
Qed.

End HSet.

End BinaryTrie.

#[global, universes(polymorphic=yes)]
Instance nmap_callable {A : Type} : B.callable (BinaryTrie.NMap.t A) (fun _ => N) (fun _ => fun _ : N => option A) :=
  { call (m : BinaryTrie.NMap.t A) (k : N) := BinaryTrie.NMap.lookup k m }.

#[global, universes(polymorphic=yes)]
Instance hmap_callable {A : Type} : B.callable (BinaryTrie.HMap.t A) (fun _ => N * N)%type (fun _ => fun _ : N * N => option A) :=
  { call (m : BinaryTrie.HMap.t A) (k : N * N) := BinaryTrie.HMap.lookup k m }.

Module SharedWord.

(** A production is a short sequence of literals and references to earlier
    productions. References enumerate the productions from zero. *)
#[universes(template)]
Variant symbol (A : Type) : Type :=
  | Literal (x : A)
  | Reference (i : N).

#[global] Arguments Literal {A}.
#[global] Arguments Reference {A}.

#[universes(template), projections(primitive)]
Record t (A : Type) : Type :=
  mk
  { productions : list (list (symbol A))
  ; root : list (symbol A)
  } as word.

#[global] Arguments mk {A}.
#[global] Arguments productions {A}.
#[global] Arguments root {A}.

Definition size {A : Type} (word : t A) : nat :=
  length word.(root) + L.fold_right (fun rhs => Nat.add (S (length rhs))) 0 word.(productions).

(** Concatenation nodes always have two nonempty children. A reference to an
    empty production therefore costs no traversal when materializing the root. *)
#[universes(template)]
Inductive tree (A : Type) : Type :=
  | Leaf (x : A)
  | Fork (left : tree A) (right : tree A).

#[global] Arguments Leaf {A}.
#[global] Arguments Fork {A}.

Section METHODS.

Context {A : Type}.

Definition cat (left : option (tree A)) (right : option (tree A)) : option (tree A) :=
  match left, right with
  | None, _ => right
  | _, None => left
  | Some left', Some right' => Some (Fork left' right')
  end.

Fixpoint emit (xs : tree A) (rest : list A) : list A :=
  match xs with
  | Leaf x => x :: rest
  | Fork left' right' => emit left' (emit right' rest)
  end.

Definition materialize : option (tree A) -> list A :=
  maybe [] (fun xs => emit xs []).

Lemma emit_app (xs : tree A) (rest : list A)
  : emit xs rest = emit xs [] ++ rest.
Proof.
  revert rest. induction xs as [x | left IH right IH']; intros rest; [reflexivity | ].
  simpl. rewrite IH, IH'. now rewrite IH with (rest := emit right []), L.app_assoc.
Qed.

Lemma materialize_cat (left : option (tree A)) (right : option (tree A))
  : materialize (cat left right) = materialize left ++ materialize right.
Proof.
  destruct left as [left | ], right as [right | ]; simpl; try reflexivity.
  - apply emit_app.
  - now rewrite L.app_nil_r.
Qed.

Definition resolve (table : BinaryTrie.NMap.t (option (tree A))) (s : symbol A) : option (tree A) :=
  match s with
  | Literal x => Some (Leaf x)
  | Reference i => maybe None id (BinaryTrie.NMap.lookup i table)
  end.

Definition sequence (table : BinaryTrie.NMap.t (option (tree A))) : list (symbol A) -> option (tree A) :=
  L.fold_right (fun s => cat (resolve table s)) None.

Lemma sequence_app (table : BinaryTrie.NMap.t (option (tree A))) (xs : list (symbol A)) (ys : list (symbol A))
  : materialize (sequence table (xs ++ ys)) = materialize (sequence table xs) ++ materialize (sequence table ys).
Proof.
  induction xs as [ | x xs IH]; [reflexivity | ].
  change (materialize (cat (resolve table x) (sequence table (xs ++ ys))) = materialize (cat (resolve table x) (sequence table xs)) ++ materialize (sequence table ys)).
  now rewrite !materialize_cat, IH, L.app_assoc.
Qed.

Fixpoint evaluate (rules : list (list (symbol A))) (next : N) (table : BinaryTrie.NMap.t (option (tree A))) : BinaryTrie.NMap.t (option (tree A)) :=
  match rules with
  | [] => table
  | rhs :: rules' => evaluate rules' (N.succ next) (BinaryTrie.NMap.insert next (sequence table rhs) table)
  end.

Definition contents (word : t A) : list A :=
  let table := evaluate word.(productions) 0%N BinaryTrie.NMap.empty in
  materialize (sequence table word.(root)).

End METHODS.

Module Access.

Import BinaryTrie.

Section FOLD.

Context {A : Type} {B : Type}.
Variable literal : A -> B.
Variable join : B -> B -> B.
Variable empty : B.

Definition symbol_value (table : NMap.t B) (s : symbol A) : B :=
  match s with
  | Literal x => literal x
  | Reference i => maybe empty id (NMap.lookup i table)
  end.

Definition fold_sequence (table : NMap.t B) : list (symbol A) -> B :=
  L.fold_right (fun s => join (symbol_value table s)) empty.

(** Resolve each reference against the prefix available at this production. *)
Fixpoint fold_productions (rules : list (list (symbol A))) (next : N) (table : NMap.t B) {struct rules} : NMap.t B :=
  match rules with
  | [] => table
  | rhs :: rules' => fold_productions rules' (N.succ next) (NMap.insert next (fold_sequence table rhs) table)
  end.

Definition fold_word (word : t A) : B :=
  let table := fold_productions word.(productions) 0%N NMap.empty in
  fold_sequence table word.(root).

Variable R : B -> option (tree A) -> Prop.
Hypothesis EMPTY : R empty None.
Hypothesis LITERAL : forall x, R (literal x) (Some (Leaf x)).
Hypothesis JOIN : forall x, forall xs, forall x', forall xs', R x xs -> R x' xs' -> R (join x x') (cat xs xs').

Definition related (table : NMap.t B) (table' : NMap.t (option (tree A))) : Prop :=
  forall i, R (maybe empty id (NMap.lookup i table)) (maybe None id (NMap.lookup i table')).

Lemma fold_sequence_spec (table : NMap.t B) (table' : NMap.t (option (tree A))) (rhs : list (symbol A))
  (REL : related table table')
  : R (fold_sequence table rhs) (sequence table' rhs).
Proof.
  induction rhs as [ | s rhs IH]; [exact EMPTY | ]. simpl. apply JOIN; [ | exact IH].
  destruct s as [x | i]; [apply LITERAL | apply REL].
Qed.

Lemma fold_productions_spec (rules : list (list (symbol A))) (next : N) (table : NMap.t B) (table' : NMap.t (option (tree A)))
  (REL : related table table')
  : related (fold_productions rules next table) (evaluate rules next table').
Proof.
  revert next table table' REL. induction rules as [ | rhs rules IH]; intros next table table' REL; [exact REL | ].
  simpl. apply IH. intros i. destruct (N.eq_dec i next) as [-> | NE].
  - rewrite !NMap.lookup_insert_eq. now apply fold_sequence_spec.
  - rewrite !NMap.lookup_insert_ne by exact NE. apply REL.
Qed.

Lemma fold_word_spec (word : t A)
  : R (fold_word word) (sequence (evaluate word.(productions) 0%N NMap.empty) word.(root)).
Proof.
  unfold fold_word. apply fold_sequence_spec. apply fold_productions_spec.
  intros i. now rewrite !NMap.lookup_empty.
Qed.

End FOLD.

(** Each segment caches its length. Its lookup closure descends into precisely
    one child at each concatenation. *)
#[universes(template), projections(primitive)]
Record segment (A : Type) : Type :=
  mk_segment
  { width : N
  ; access : N -> option A
  } as span.

#[global] Arguments mk_segment {A}.
#[global] Arguments width {A}.
#[global] Arguments access {A}.

Definition empty_segment {A : Type} : segment A :=
  mk_segment 0%N (fun _ => None).

Definition literal_segment {A : Type} (x : A) : segment A :=
  mk_segment 1%N (fun n => if N.eqb n 0 then Some x else None).

Definition append_segment {A : Type} (span : segment A) (span' : segment A) : segment A :=
  let k := span.(width) in
  mk_segment (k + span'.(width))%N (fun n => if N.ltb n k then span.(access) n else span'.(access) (n - k)%N).

#[projections(primitive)]
Record measures {A : Type} (span : segment A) (xs : option (tree A)) : Prop :=
  { measures_length : N.of_nat (length (materialize xs)) = span.(width)
  ; measures_nth (n : N) : span.(access) n = L.nth_error (materialize xs) (N.to_nat n)
  }.

Corollary measures_empty {A : Type}
  : measures (@empty_segment A) None.
Proof.
  split; [reflexivity | ]. intros n. symmetry. rewrite L.nth_error_None. simpl. lia.
Qed.

Lemma measures_leaf {A : Type} (x : A)
  : measures (literal_segment x) (Some (Leaf x)).
Proof.
  split; [reflexivity | ]. intros [ | p]; [reflexivity | ].
  change (None = L.nth_error [x] (N.to_nat (Npos p))). symmetry. rewrite L.nth_error_None. simpl length. lia.
Qed.

Lemma measures_cat {A : Type} (span : segment A) (xs : option (tree A)) (span' : segment A) (xs' : option (tree A))
  (LEFT : measures span xs)
  (RIGHT : measures span' xs')
  : measures (append_segment span span') (cat xs xs').
Proof.
  destruct LEFT as [WIDTH LOOK]. destruct RIGHT as [WIDTH' LOOK']. split.
  - now rewrite materialize_cat, L.length_app, Nat2N.inj_add, WIDTH, WIDTH'.
  - intros n. rewrite materialize_cat. simpl. destruct (N.ltb_spec0 n span.(width)) as [LT | LE].
    + rewrite L.nth_error_app1 by lia. apply LOOK.
    + rewrite L.nth_error_app2 by lia. rewrite LOOK'. f_equal. lia.
Qed.

End Access.

Definition expanded_length {A : Type} : t A -> N :=
  Access.fold_word (fun _ : A => 1%N) N.add 0%N.

Definition nth {A : Type} (word : t A) : N -> option A :=
  (Access.fold_word Access.literal_segment Access.append_segment Access.empty_segment word).(Access.access).

Theorem expanded_length_spec {A : Type} (word : t A)
  : N.of_nat (length (contents word)) = expanded_length word.
Proof.
  unfold expanded_length, contents. eapply Access.fold_word_spec with (R := fun n => fun xs => N.of_nat (length (materialize xs)) = n); try reflexivity.
  intros n xs n' xs' <- <-. now rewrite materialize_cat, L.length_app, Nat2N.inj_add.
Qed.

Theorem nth_spec {A : Type} (word : t A) (n : N)
  : nth word n = L.nth_error (contents word) (N.to_nat n).
Proof.
  unfold nth, contents. apply Access.measures_nth.
  apply Access.fold_word_spec; [apply Access.measures_empty | apply Access.measures_leaf | apply Access.measures_cat].
Qed.

End SharedWord.

#[global]
Instance shared_word_callable {A : Type} : B.callable (SharedWord.t A) (fun _ => N) (fun _ => fun _ : N => option A) :=
  { call := @SharedWord.nth A }.
