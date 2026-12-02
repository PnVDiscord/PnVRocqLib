Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Data.BinaryTrie.
Require Import PnV.Data.BalancedTree.
Require Import PnV.Data.FiniteMap.

Module SymbolDictionary.

Definition index_optional_using {A : Type} {A' : Type} (encode : A -> option N) : list (A * option A') -> BinaryTrie.NMap.t A' :=
  L.fold_right (fun entry : A * option A' => fun table : BinaryTrie.NMap.t A' => maybe table (fun key : N => maybe (BinaryTrie.NMap.remove key table) (fun value : A' => BinaryTrie.NMap.insert key value table) (snd entry)) (encode (fst entry))) BinaryTrie.NMap.empty.

Lemma index_optional_using_ext {A : Type} {A' : Type} (encode : A -> option N) (encode' : A -> option N) (entries : list (A * option A'))
  (ENCODE : forall x : A, encode x = encode' x)
  : index_optional_using encode entries = index_optional_using encode' entries.
Proof.
  induction entries as [ | [x value] entries IH]; simpl; [reflexivity | ].
  now rewrite ENCODE, IH.
Qed.

#[universes(polymorphic=yes)]
Definition t@{u | } (A : Type@{u}) : Type@{u} :=
  list A.

Definition decode {A : Type} (dictionary : t A) (key : N) : option A :=
  L.nth_error dictionary (N.to_nat key).

Section DICTIONARY.

Context {A : Type} {A_hasEqDec : hasEqDec A}.

Definition of_list : list A -> t A :=
  dedup.

Corollary of_list_spec (xs : list A) (x : A)
  : L.In x (of_list xs) <-> L.In x xs.
Proof.
  now rewrite_prj1 in_dedup_iff.
Qed.

Definition of_rows (rows : list (list A)) : t A :=
  of_list (L.concat (L.rev (dedup rows))).

Lemma of_rows_spec (rows : list (list A)) (x : A)
  : L.In x (of_rows rows) <-> L.In x (L.concat rows).
Proof.
  unfold of_rows. rewrite of_list_spec, !L.in_concat.
  split.
  - intros (row & MEMBER & IN). exists row. split; [ | exact IN].
    rewrite <- L.in_rev, in_dedup_iff in MEMBER. exact MEMBER.
  - intros (row & MEMBER & IN). exists row. split; [ | exact IN].
    rewrite <- L.in_rev, in_dedup_iff. exact MEMBER.
Qed.

Definition encode (dictionary : t A) (x : A) : option N :=
  option_map N.of_nat (list_index x dictionary).

Lemma encode_sound (dictionary : t A) (x : A) (key : N)
  (ENCODE : encode dictionary x = Some key)
  : decode dictionary key = Some x.
Proof.
  unfold encode in ENCODE. destruct (list_index x dictionary) as [q | ] eqn: INDEX; [ | discriminate].
  injection ENCODE as <-. unfold decode. rewrite Nat2N.id.
  eapply list_index_sound. exact INDEX.
Qed.

Lemma encode_complete (dictionary : t A) (x : A)
  (MEMBER : L.In x dictionary)
  : exists key : N, encode dictionary x = Some key.
Proof.
  obtain (q & INDEX) with MEMBER by list_index_complete.
  exists (N.of_nat q). unfold encode. now rewrite INDEX.
Qed.

Lemma encode_none (dictionary : t A) (x : A)
  : encode dictionary x = None <-> ~ L.In x dictionary.
Proof.
  split.
  - intros NONE MEMBER. obtain (key & ENCODE) with MEMBER by encode_complete. congruence.
  - intros ABSENT. unfold encode. destruct (list_index x dictionary) as [q | ] eqn: INDEX; [ | reflexivity].
    exfalso. eapply ABSENT. eapply L.nth_error_In. eapply list_index_sound. exact INDEX.
Qed.

Lemma encode_injective (dictionary : t A) (x : A) (x' : A) (key : N)
  (ENCODE : encode dictionary x = Some key)
  (ENCODE' : encode dictionary x' = Some key)
  : x = x'.
Proof.
  obtain DECODE with ENCODE by encode_sound.
  obtain DECODE' with ENCODE' by encode_sound. congruence.
Qed.

Definition index_optional {B : Type} (dictionary : t A) : list (A * option B) -> BinaryTrie.NMap.t B :=
  index_optional_using (encode dictionary).

Theorem lookup_index_optional {B : Type} (dictionary : t A) (entries : list (A * option B)) (x : A)
  (DOMAIN : forall x' : A, forall value : option B, L.In (x', value) entries -> L.In x' dictionary)
  : maybe None (fun key : N => BinaryTrie.NMap.lookup key (index_optional dictionary entries)) (encode dictionary x) = maybe None snd (L.find (fun entry : A * option B => Prelude.eqb (fst entry) x) entries).
Proof.
  destruct (encode dictionary x) as [key | ] eqn: ENCODE.
  - induction entries as [ | [x' value] entries IH].
    + simpl. eapply BinaryTrie.NMap.lookup_empty.
    + assert (MEMBER : L.In x' dictionary).
      { eapply DOMAIN with (value := value). now left. }
      obtain (key' & ENCODE') with MEMBER by encode_complete.
      assert (DOMAIN' : forall x'' : A, forall value' : option B, L.In (x'', value') entries -> L.In x'' dictionary).
      { intros x'' value' IN. eapply DOMAIN with (value := value'). now right. }
      unfold index_optional, index_optional_using at 1. simpl. rewrite ENCODE'.
      simpl. destruct (Prelude.eqb x' x) eqn: SAME.
      * rewrite Prelude.eqb_eq in SAME. subst x'. rewrite ENCODE in ENCODE'. injection ENCODE' as <-.
        destruct value; simpl; [eapply BinaryTrie.NMap.lookup_insert_eq | eapply BinaryTrie.NMap.lookup_remove_eq].
      * assert (NE : key ≠ key').
        { intros EQ. subst key'. rewrite Prelude.eqb_neq in SAME. eapply SAME.
          eapply encode_injective; [exact ENCODE' | exact ENCODE].
        }
        destruct value; simpl.
        { rewrite BinaryTrie.NMap.lookup_insert_ne by exact NE. eapply IH. exact DOMAIN'. }
        { rewrite BinaryTrie.NMap.lookup_remove_ne by exact NE. eapply IH. exact DOMAIN'. }
  - rewrite encode_none in ENCODE.
    destruct (L.find (fun entry : A * option B => Prelude.eqb (fst entry) x) entries) as [[x' value] | ] eqn: FOUND; [ | reflexivity].
    obtain [MEMBER SAME] with FOUND by L.find_some. simpl in SAME. rewrite Prelude.eqb_eq in SAME. subst x'.
    exfalso. eapply ENCODE. eapply DOMAIN. exact MEMBER.
Qed.

Definition index {B : Type} (dictionary : t A) (entries : list (A * B)) : BinaryTrie.NMap.t B :=
  index_optional dictionary (L.map (fun entry : A * B => (fst entry, Some (snd entry))) entries).

Theorem lookup_index {B : Type} (dictionary : t A) (entries : list (A * B)) (x : A)
  (DOMAIN : forall x' : A, forall value : B, L.In (x', value) entries -> L.In x' dictionary)
  : maybe None (fun key : N => BinaryTrie.NMap.lookup key (index dictionary entries)) (encode dictionary x) = option_map snd (L.find (fun entry : A * B => Prelude.eqb (fst entry) x) entries).
Proof.
  unfold index. rewrite lookup_index_optional.
  - clear DOMAIN. induction entries as [ | [x' value] entries IH]; simpl; [reflexivity | ].
    destruct (Prelude.eqb x' x); [reflexivity | exact IH].
  - intros x' value MEMBER. rewrite L.in_map_iff in MEMBER. destruct MEMBER as ([x'' value'] & EQ & MEMBER).
    injection EQ as <- <-. eapply DOMAIN. exact MEMBER.
Qed.

End DICTIONARY.

Corollary encode_eq_dec {A : Type} (EQ_DEC : hasEqDec A) (EQ_DEC' : hasEqDec A) (dictionary : t A) (x : A)
  : @encode A EQ_DEC dictionary x = @encode A EQ_DEC' dictionary x.
Proof.
  unfold encode. f_equal. apply list_index_eq_dec.
Qed.

(* The executable index contains no sorting or balancing proof fields. *)
Definition Encoder (A : Type) : Type :=
  BalancedTree.tree (A * N).

Section ORDERED_ENCODER.

Context {A : Type} {A_isPoset : isPoset A} {A_HsOrd : HsOrd A}.

Definition compile_encoder (dictionary : t A) : Encoder A :=
  (BinaryNumbering.index_map 0%N dictionary).(FinitePartialMap.tree).(BalancedTree.root).

Definition encode_indexed (index : Encoder A) (x : A) : option N :=
  option_map snd (BalancedTree.lookup_raw (fun entry : A * N => compare x (fst entry)) index).

Lemma encode_indexed_spec (dictionary : t A) (x : A)
  : encode_indexed (compile_encoder dictionary) x = encode dictionary x.
Proof.
  change (FPM.lookup x (BinaryNumbering.index_map 0%N dictionary) = encode dictionary x).
  rewrite BinaryNumbering.lookup_index_map. unfold encode.
  destruct (list_index x dictionary); reflexivity.
Qed.

End ORDERED_ENCODER.

End SymbolDictionary.
