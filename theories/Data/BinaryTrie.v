Require Import Stdlib.NArith.NArith.
Require Import Stdlib.FSets.FMapPositive.
Require Import PnV.Prelude.X.

Module BinaryTrie.

Module NMap.

Definition t (A : Type) : Type :=
  (option A * PositiveMap.t A)%type.

Definition empty {A : Type} : t A :=
  (None, PositiveMap.empty A).

Definition lookup {A : Type} (key : N) (table : t A) : option A :=
  match key with
  | N0 => fst table
  | Npos key' => PositiveMap.find key' (snd table)
  end.

Definition insert {A : Type} (key : N) (value : A) (table : t A) : t A :=
  match key with
  | N0 => (Some value, snd table)
  | Npos key' => (fst table, PositiveMap.add key' value (snd table))
  end.

Definition remove {A : Type} (key : N) (table : t A) : t A :=
  match key with
  | N0 => (None, snd table)
  | Npos key' => (fst table, PositiveMap.remove key' (snd table))
  end.

Definition elements {A : Type} (table : t A) : list (N * A) :=
  let items := map (fun '(key, value) => (Npos key, value)) (PositiveMap.elements (snd table)) in
  maybe items (fun value => (0%N, value) :: items) (fst table).

Corollary lookup_empty {A : Type} (key : N)
  : lookup key (@empty A) = None.
Proof.
  destruct key; simpl; [reflexivity | eapply PositiveMap.gempty].
Qed.

Corollary lookup_insert_eq {A : Type} (key : N) (value : A) (table : t A)
  : lookup key (insert key value table) = Some value.
Proof.
  destruct key; simpl; [reflexivity | eapply PositiveMap.gss].
Qed.

Lemma lookup_insert_ne {A : Type} (key : N) (value : A) (table : t A) (key' : N)
  (NE : key' ≠ key)
  : lookup key' (insert key value table) = lookup key' table.
Proof.
  destruct key, key'; simpl; try reflexivity; [contradiction | ].
  eapply PositiveMap.gso. congruence.
Qed.

Corollary lookup_remove_eq {A : Type} (key : N) (table : t A)
  : lookup key (remove key table) = None.
Proof.
  destruct key; simpl; [reflexivity | eapply PositiveMap.grs].
Qed.

Definition of_list {A : Type} : list (N * A) -> t A :=
  L.fold_right (fun entry : N * A => insert (fst entry) (snd entry)) empty.

Lemma lookup_of_list {A : Type} (entries : list (N * A)) (key : N)
  : lookup key (of_list entries) = option_map snd (L.find (fun entry : N * A => N.eqb (fst entry) key) entries).
Proof.
  induction entries as [ | [key' value] entries IH]; simpl.
  - eapply lookup_empty.
  - destruct (N.eqb_spec key' key) as [-> | NE].
    + eapply lookup_insert_eq.
    + rewrite lookup_insert_ne by congruence. exact IH.
Qed.

Definition indexed {A : Type} (xs : list A) : t A :=
  of_list (L.mapi_from (fun q : nat => fun x : A => (N.of_nat q, x)) 0 xs).

Lemma lookup_mapi_from {A : Type} (xs : list A) (start : nat) (q : nat)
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

Corollary lookup_indexed {A : Type} (xs : list A) (q : nat)
  : lookup (N.of_nat q) (indexed xs) = L.nth_error xs q.
Proof.
  exact (lookup_mapi_from xs 0 q).
Qed.

Lemma lookup_remove_ne {A : Type} (key : N) (table : t A) (key' : N)
  (NE : key' ≠ key)
  : lookup key' (remove key table) = lookup key' table.
Proof.
  destruct key, key'; simpl; try reflexivity; [contradiction | ].
  eapply PositiveMap.gro. congruence.
Qed.

Lemma elements_spec {A : Type} (table : t A) (key : N) (value : A)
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

End NMap.

Module NSet.

Definition t : Type :=
  NMap.t unit.

Definition empty : t :=
  NMap.empty.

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
  : mem key' (add key values) = true <-> key' = key \/ mem key' values = true.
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
  : L.In key' (elements (add key values)) <-> key' = key \/ L.In key' (elements values).
Proof.
  rewrite <- !mem_spec. now rewrite <- mem_add.
Qed.

Lemma mem_remove (key : N) (values : t) (key' : N)
  : mem key' (remove key values) = true <-> mem key' values = true /\ key' ≠ key.
Proof.
  rewrite !mem_lookup. unfold remove. destruct (N.eq_dec key' key) as [-> | NE].
  - rewrite NMap.lookup_remove_eq. split; [discriminate | tauto].
  - rewrite NMap.lookup_remove_ne by exact NE. tauto.
Qed.

Corollary in_remove_iff (key : N) (values : t) (key' : N)
  : L.In key' (elements (remove key values)) <-> L.In key' (elements values) /\ key' ≠ key.
Proof.
  rewrite <- !mem_spec. now rewrite <- mem_remove.
Qed.

Lemma fold_left_add_spec (keys : list N) (values : t) (key : N)
  : L.In key (elements (L.fold_left (fun values' => fun key' => add key' values') keys values)) <-> L.In key keys \/ L.In key (elements values).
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

Definition t (A : Type) : Type :=
  NMap.t (NMap.t A).

Definition empty {A : Type} : t A :=
  NMap.empty.

Definition lookup {A : Type} (key : N * N) (table : t A) : option A :=
  maybe None (NMap.lookup (snd key)) (NMap.lookup (fst key) table).

Definition insert {A : Type} (key : N * N) (value : A) (table : t A) : t A :=
  let row := maybe NMap.empty id (NMap.lookup (fst key) table) in
  NMap.insert (fst key) (NMap.insert (snd key) value row) table.

Definition remove {A : Type} (key : N * N) (table : t A) : t A :=
  maybe table (fun row => NMap.insert (fst key) (NMap.remove (snd key) row) table) (NMap.lookup (fst key) table).

Definition elements {A : Type} (table : t A) : list ((N * N) * A) :=
  flat_map (fun '(key, row) => map (fun '(key', value) => ((key, key'), value)) (NMap.elements row)) (NMap.elements table).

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
  - unfold lookup. now rewrite ROW.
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
    injection EQ as <- <-. rewrite NMap.elements_spec in ROW. rewrite NMap.elements_spec in MEMBER. unfold lookup. cbn [fst snd]. now rewrite ROW.
  - destruct key as [key key']. unfold lookup. cbn [fst snd]. destruct (NMap.lookup key table) as [row | ] eqn: ROW; simpl; [ | discriminate].
    intros MEMBER. exists (key, row). split.
    + now rewrite NMap.elements_spec.
    + rewrite L.in_map_iff. exists (key', value). split; [reflexivity | ]. now rewrite NMap.elements_spec.
Qed.

End HMap.

Module HSet.

Definition t : Type :=
  HMap.t unit.

Definition empty : t :=
  HMap.empty.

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
  : mem key' (add key values) = true <-> key' = key \/ mem key' values = true.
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
  : L.In key' (elements (add key values)) <-> key' = key \/ L.In key' (elements values).
Proof.
  rewrite <- !mem_spec. now rewrite <- mem_add.
Qed.

Lemma mem_remove (key : N * N) (values : t) (key' : N * N)
  : mem key' (remove key values) = true <-> mem key' values = true /\ key' ≠ key.
Proof.
  rewrite !mem_lookup. unfold remove. destruct (pair_hasEqdec N.eq_dec N.eq_dec key' key) as [-> | NE].
  - rewrite HMap.lookup_remove_eq. split; [discriminate | tauto].
  - rewrite HMap.lookup_remove_ne by exact NE. tauto.
Qed.

Corollary in_remove_iff (key : N * N) (values : t) (key' : N * N)
  : L.In key' (elements (remove key values)) <-> L.In key' (elements values) /\ key' ≠ key.
Proof.
  rewrite <- !mem_spec. now rewrite <- mem_remove.
Qed.

Lemma fold_left_add_spec (keys : list (N * N)) (values : t) (key : N * N)
  : L.In key (elements (L.fold_left (fun values' => fun key' => add key' values') keys values)) <-> L.In key keys \/ L.In key (elements values).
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
  : L.In key' (elements (add key values)) <-> key = key' \/ L.In key' (elements values).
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
  : L.In key (elements (filter p values)) <-> L.In key (elements values) /\ p key = true.
Proof.
  unfold filter. rewrite from_list_spec. now rewrite <- L.filter_In.
Qed.

End HSet.

End BinaryTrie.
