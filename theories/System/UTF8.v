Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.NArith.NArith.
Require Import Stdlib.ZArith.ZArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Control.Regex.
Require Import PnV.Data.Automata.
Require Import PnV.System.LGS.

Import ListNotations.

Module UTF8.

Import DoNotations.
#[local] Open Scope monad_scope.
#[local] Open Scope N_scope.

Definition scalar (c : N) : Prop :=
  c < 55296 \/ 57344 <= c < 1114112.

Definition scalar_value (c : nat) : Prop :=
  scalar (N.of_nat c).

Definition scalarb (c : nat) : bool :=
  let n := N.of_nat c in
  (n <? 55296) || ((57344 <=? n) && (n <? 1114112)).

Corollary scalarb_spec (c : nat)
  : scalarb c = true <-> scalar_value c.
Proof.
  unfold scalarb, scalar_value, scalar. now rewrite Bool.orb_true_iff, Bool.andb_true_iff, !N.ltb_lt, N.leb_le.
Qed.

Section DIGITS.

Context (lead : N).

Fixpoint bound (n : nat) {struct n} : N :=
  match n with
  | O => 256 - lead
  | S n' => 64 * bound n'
  end.

Fixpoint digits (n : nat) (c : N) {struct n} : list ascii :=
  match n with
  | O => [ascii_of_N (lead + c)]
  | S n' => digits n' (c / 64) ++ [ascii_of_N (128 + c mod 64)]
  end.

Definition read_digits (bs : list ascii) : nat -> option (N * list ascii) :=
  fix go (n : nat) {struct n} : option (N * list ascii) :=
    match n with
    | O =>
      match bs with
      | [] => None
      | b :: rest => Some (N_of_ascii b - lead, rest)
      end
    | S n' => do
      '(q, rest) <- go n';
      match rest with
      | [] => None
      | b :: rest' => ret (64 * q + (N_of_ascii b - 128), rest')
      end
    end.

Corollary split64 (c : N)
  : c = 64 * (c / 64) + c mod 64 /\ c mod 64 < 64.
Proof.
  split; [apply N.Div0.div_mod | now apply N.mod_lt].
Qed.

Lemma read_digits_spec (n : nat) (c : N) (bs : list ascii)
  (FIT : c < bound n)
  : read_digits (digits n c ++ bs) n = Some (c, bs).
Proof.
  revert c bs FIT. induction n as [ | n IH]; intros c bs FIT; cbn [bound] in FIT.
  - change (Some (N_of_ascii (ascii_of_N (lead + c)) - lead, bs) = Some (c, bs)).
    rewrite N_ascii_embedding by lia. f_equal. f_equal. lia.
  - pose proof (split64 c) as (EQ & LT). cbn [digits read_digits].
    rewrite <- L.app_assoc, IH by now apply N.Div0.div_lt_upper_bound.
    change (Some (64 * (c / 64) + (N_of_ascii (ascii_of_N (128 + c mod 64)) - 128), bs) = Some (c, bs)).
    rewrite N_ascii_embedding by lia. rewrite N.add_comm with (n := 128), N.add_sub. now rewrite <- EQ.
Qed.

Lemma digits_length (n : nat) (c : N)
  : L.length (digits n c) = S n.
Proof.
  revert c. induction n as [ | n IH]; intros c; [reflexivity | ].
  cbn [digits]. rewrite L.length_app, IH. simpl. lia.
Qed.

End DIGITS.

Definition encode_scalar (c : N) : list ascii :=
  if c <? 128 then
    digits 0 0%nat c
  else if c <? 2048 then
    digits 192 1%nat c
  else if c <? 65536 then
    digits 224 2%nat c
  else
    digits 240 3%nat c.

Definition utf8_encode : list nat -> list ascii :=
  L.flat_map (fun c => encode_scalar (N.of_nat c)).

Definition read_one (bs : list ascii) : option (N * list ascii) :=
  let b := N_of_ascii (L.hd (ascii_of_N 0) bs) in
  if b <? 128 then
    read_digits 0 bs 0%nat
  else if b <? 224 then
    read_digits 192 bs 1%nat
  else if b <? 240 then
    read_digits 224 bs 2%nat
  else
    read_digits 240 bs 3%nat.

Corollary _lt (n : N) (m : N)
  (LT : n < m)
  : (n <? m) = true.
Proof.
  now rewrite N.ltb_lt.
Qed.

Corollary _ge (n : N) (m : N)
  (GE : m <= n)
  : (n <? m) = false.
Proof.
  now rewrite N.ltb_ge.
Qed.

#[local] Tactic Notation "width_bound" :=
  repeat match goal with
  | H : context [?x / 64] |- _ => let q := fresh "q" in set (q := x / 64) in *; clearbody q
  | H : context [?x mod 64] |- _ => let r := fresh "r" in set (r := x mod 64) in *; clearbody r
  end; lia.

Lemma read_one_spec (c : N) (bs : list ascii)
  (VALID : scalar c)
  : read_one (encode_scalar c ++ bs) = Some (c, bs).
Proof.
  unfold encode_scalar, read_one. unfold scalar in VALID.
  pose proof (split64 c) as (EQ & LT). pose proof (split64 (c / 64)) as (EQ' & LT').
  pose proof (split64 (c / 64 / 64)) as (EQ'' & LT'').
  destruct (c <? 128) eqn: SMALL.
  - rewrite N.ltb_lt in SMALL.
    change (N_of_ascii (L.hd _ _)) with (N_of_ascii (ascii_of_N (0 + c))).
    rewrite N_ascii_embedding by lia. rewrite _lt by lia. apply read_digits_spec. change (c < 256). lia.
  - rewrite N.ltb_ge in SMALL. destruct (c <? 2048) eqn: MEDIUM.
    + rewrite N.ltb_lt in MEDIUM.
      change (N_of_ascii (L.hd _ _)) with (N_of_ascii (ascii_of_N (192 + c / 64))).
      rewrite N_ascii_embedding by width_bound. rewrite _ge, _lt by width_bound. apply read_digits_spec. change (c < 4096). lia.
    + rewrite N.ltb_ge in MEDIUM. destruct (c <? 65536) eqn: LONG.
      * rewrite N.ltb_lt in LONG.
        change (N_of_ascii (L.hd _ _)) with (N_of_ascii (ascii_of_N (224 + c / 64 / 64))).
        rewrite N_ascii_embedding by width_bound. rewrite _ge, _ge, _lt by width_bound. apply read_digits_spec. change (c < 131072). lia.
      * rewrite N.ltb_ge in LONG.
        change (N_of_ascii (L.hd _ _)) with (N_of_ascii (ascii_of_N (240 + c / 64 / 64 / 64))).
        rewrite N_ascii_embedding by width_bound. rewrite _ge, _ge, _ge by width_bound. apply read_digits_spec. change (c < 4194304). lia.
Qed.

Corollary scalar_length (c : N)
  : (1 <= L.length (encode_scalar c))%nat.
Proof.
  unfold encode_scalar. repeat destruct (_ <? _); rewrite digits_length; lia.
Qed.

Lemma read_digits_progress (lead : N) (n : nat) (bs : list ascii) (c : N) (rest : list ascii)
  (READ : read_digits lead bs n = Some (c, rest))
  : strict_suffix bs rest.
Proof.
  revert c rest READ. induction n as [ | n IH]; intros c rest READ.
  - destruct bs as [ | b bs]; [discriminate | ]. injection READ as _ <-.
    exists [b]; [discriminate | reflexivity].
  - cbn [read_digits] in READ. destruct (read_digits lead bs n) as [[q [ | b rest']] | ] eqn: MORE; try discriminate.
    injection READ as _ <-. obtain [prefix NE ->] with * by IH.
    exists (prefix ++ [b]).
    + destruct prefix; discriminate.
    + now rewrite <- L.app_assoc.
Qed.

Corollary read_one_progress (bs : list ascii) (c : N) (rest : list ascii)
  (READ : read_one bs = Some (c, rest))
  : strict_suffix bs rest.
Proof.
  unfold read_one in READ. repeat destruct (_ <? _) in READ; eapply read_digits_progress; exact READ.
Qed.

Fixpoint read_all (bs : list ascii) (H_SN : SN.sn strict_suffix bs) {struct H_SN} : option (list nat) :=
  if L.null bs then
    Some []
  else
    match B.Some_dec (read_one bs) with
    | inl (@exist _ _ (c, rest) READ) => fmap (cons (N.to_nat c)) (read_all rest (SN.sn_inv bs H_SN rest (read_one_progress bs c rest READ)))
    | inr _ => None
    end.

Lemma read_all_spec (cps : list nat) (H_SN : SN.sn strict_suffix (utf8_encode cps))
  (VALID : L.Forall scalar_value cps)
  : read_all (utf8_encode cps) H_SN = Some cps.
Proof.
  revert H_SN. induction VALID as [ | c cps VALID ALL IH]; intros [MORE]; [reflexivity | ].
  pose proof (scalar_length (N.of_nat c)) as POS.
  assert (SPLIT : L.null (utf8_encode (c :: cps)) = false).
  { change (L.null (encode_scalar (N.of_nat c) ++ utf8_encode cps) = false).
    destruct (encode_scalar (N.of_nat c)); [inv POS | reflexivity].
  }
  assert (READ : read_one (utf8_encode (c :: cps)) = Some (N.of_nat c, utf8_encode cps)).
  { now apply read_one_spec. }
  cbn [read_all]. rewrite SPLIT. destruct (B.Some_dec (read_one (utf8_encode (c :: cps)))) as [[[c' rest] ONE] | NONE].
  - rewrite ONE in READ. injection READ as -> ->. rewrite IH. simpl. now rewrite Nat2N.id.
  - unfold B.Prop_to_Set in NONE. congruence.
Qed.

(** Parsing the indicated widths and checking the canonical representation
    excludes overlong forms, invalid continuation bytes and surrogate code points. *)
Definition utf8_decode (bs : list ascii) : option (list nat) := do
  'cps <- read_all bs (SN.strict_suffix_hasSN bs);
  if L.forallb scalarb cps && Prelude.eqb (utf8_encode cps) bs then ret cps else None.

Corollary all_scalars (cps : list nat)
  : L.forallb scalarb cps = true <-> L.Forall scalar_value cps.
Proof.
  rewrite L.forallb_forall, L.Forall_forall. now setoid_rewrite scalarb_spec.
Qed.

Theorem utf8_decode_encode (cps : list nat)
  (VALID : L.Forall scalar_value cps)
  : utf8_decode (utf8_encode cps) = Some cps.
Proof.
  unfold utf8_decode. rewrite read_all_spec by easy. simpl.
  assert (TEST : L.forallb scalarb cps && Prelude.eqb (utf8_encode cps) (utf8_encode cps) = true).
  { now rewrite Bool.andb_true_iff, all_scalars, Prelude.eqb_eq. }
  now rewrite TEST.
Qed.

Theorem utf8_decode_iff (bs : list ascii) (cps : list nat)
  : utf8_decode bs = Some cps <-> (L.Forall scalar_value cps /\ utf8_encode cps = bs).
Proof.
  split.
  - unfold utf8_decode. destruct (read_all bs (SN.strict_suffix_hasSN bs)) as [xs | ]; [ | discriminate]. simpl.
    destruct (L.forallb scalarb xs && Prelude.eqb (utf8_encode xs) bs) eqn: TEST; [ | discriminate].
    intros EQ. inv EQ. now rewrite Bool.andb_true_iff, all_scalars, Prelude.eqb_eq in TEST.
  - intros (VALID & <-). now apply utf8_decode_encode.
Qed.

Variant valid_utf8 (bs : list ascii) : Prop :=
  | valid_utf8_intro (cps : list nat)
    (DECODE : utf8_decode bs = Some cps)
    : valid_utf8 bs.

Definition byte_interval (base : N) (lo : N) (hi : N) : regex ascii :=
  XRe.chars (L.filter (fun b => ((base + lo) <=? N_of_ascii b) && (N_of_ascii b <=? (base + hi))) LGS.ascii_alphabet).

Lemma byte_interval_spec (base : N) (lo : N) (hi : N) (bs : list ascii)
  (FIT : hi < 256 - base)
  : Re.in_regex eq bs (byte_interval base lo hi) <-> (exists c, lo <= c <= hi /\ bs = [ascii_of_N (base + c)]).
Proof.
  unfold byte_interval. rewrite XRe.chars_spec. split.
  - intros (b & -> & IN). rewrite L.filter_In, Bool.andb_true_iff, !N.leb_le in IN.
    exists (N_of_ascii b - base). split; [lia | ].
    replace (base + (N_of_ascii b - base)) with (N_of_ascii b) by lia. now rewrite ascii_N_embedding.
  - intros (c & BOUNDS & ->). eexists. split; [reflexivity | ].
    rewrite L.filter_In, Bool.andb_true_iff, !N.leb_le, N_ascii_embedding by lia.
    split; [apply LGS.ascii_alphabet_complete | lia].
Qed.

Section BLOCKS.

Context (lead : N).

Lemma block_spec (n : nat) (e : regex ascii) (q : N) (q' : N) (lo : N) (hi : N) (bs : list ascii)
  (HI : hi < 64)
  (PREFIX : forall xs, Re.in_regex eq xs e <-> (exists c, q <= c <= q' /\ xs = digits lead n c))
  : Re.in_regex eq bs (Re.Append e (byte_interval 128 lo hi)) <-> (exists c, q <= c / 64 <= q' /\ lo <= c mod 64 <= hi /\ bs = digits lead (S n) c).
Proof.
  rewrite in_regex_append. split.
  - intros (xs & ys & -> & HEAD & LAST). rewrite PREFIX in HEAD. rewrite byte_interval_spec in LAST by lia.
    destruct HEAD as (a & BOUNDS & ->), LAST as (b & DIGIT & ->).
    assert (DIV : a = (64 * a + b) / 64).
    { apply N.div_unique with (r := b); lia. }
    assert (MOD : b = (64 * a + b) mod 64).
    { apply N.mod_unique with (q := a); lia. }
    exists (64 * a + b). cbn [digits]. now rewrite <- DIV, <- MOD.
  - intros (c & BOUNDS & DIGIT & ->).
    exists (digits lead n (c / 64)), [ascii_of_N (128 + c mod 64)].
    rewrite PREFIX, byte_interval_spec by lia. splits; [reflexivity | now exists (c / 64) | now exists (c mod 64)].
Qed.

(** Split at base-64 digit boundaries. The two end blocks use partial
    last-byte intervals, and all intervening blocks allow all 64 digits. *)
Fixpoint digits_range (n : nat) (lo : N) (hi : N) {struct n} : regex ascii :=
  match n with
  | O => byte_interval lead lo hi
  | S n' =>
    let q := lo / 64 in
    let q' := hi / 64 in
    if q' <? q then
      Re.Null
    else if q =? q' then
      Re.Append (digits_range n' q q') (byte_interval 128 (lo mod 64) (hi mod 64))
    else
      let first := Re.Append (digits_range n' q q) (byte_interval 128 (lo mod 64) 63) in
      let inner := Re.Append (digits_range n' (q + 1) (q' - 1)) (byte_interval 128 0 63) in
      let last := Re.Append (digits_range n' q' q') (byte_interval 128 0 (hi mod 64)) in
      Re.Union first (Re.Union inner last)
  end.

Lemma digits_range_spec (n : nat) (lo : N) (hi : N) (bs : list ascii)
  (LOW : lo < bound lead n)
  (HIGH : hi < bound lead n)
  : Re.in_regex eq bs (digits_range n lo hi) <-> (exists c, lo <= c <= hi /\ bs = digits lead n c).
Proof.
  revert lo hi LOW HIGH bs. induction n as [ | n IH]; intros lo hi LOW HIGH bs.
  - exact (byte_interval_spec lead lo hi bs HIGH).
  - cbn [digits_range]. cbn [bound] in LOW, HIGH.
    pose proof (split64 lo) as (LO & REM). pose proof (split64 hi) as (HI & REM').
    assert (LOW' : lo / 64 < bound lead n) by now apply N.Div0.div_lt_upper_bound.
    assert (HIGH' : hi / 64 < bound lead n) by now apply N.Div0.div_lt_upper_bound.
    destruct (hi / 64 <? lo / 64) eqn: LE.
    { rewrite N.ltb_lt in LE. rewrite in_regex_null. split; [contradiction | ]. intros (c & LT & _). width_bound. }
    rewrite N.ltb_ge in LE.
    destruct (lo / 64 =? hi / 64) eqn: SAME.
    + rewrite N.eqb_eq in SAME.
      rewrite block_spec with (PREFIX := IH _ _ LOW' HIGH') by assumption. split.
      * intros (c & QUOT & DIGIT & ->). exists c. split; [ | reflexivity]. pose proof (split64 c). width_bound.
      * intros (c & RANGE & ->). exists c. pose proof (split64 c). splits; try reflexivity; width_bound.
    + rewrite N.eqb_neq in SAME.
      rewrite !in_regex_union, block_spec with (PREFIX := IH _ _ LOW' LOW') by lia.
      rewrite block_spec with (PREFIX := IH _ _ HIGH' HIGH') by exact REM'.
      assert (MIDDLE : forall xs, Re.in_regex eq xs (digits_range n (lo / 64 + 1) (hi / 64 - 1)) <-> (exists c, lo / 64 + 1 <= c <= hi / 64 - 1 /\ xs = digits lead n c)).
      { intros xs. apply IH; width_bound. }
      rewrite block_spec with (PREFIX := MIDDLE) by lia. split.
      * intros [(c & QUOT & DIGIT & ->) | [(c & QUOT & DIGIT & ->) | (c & QUOT & DIGIT & ->)]]; exists c; split; try reflexivity; pose proof (split64 c); width_bound.
      * intros (c & RANGE & ->). pose proof (split64 c).
        destruct (N.eq_dec (c / 64) (lo / 64)) as [FIRST | FIRST].
        { left. exists c. splits; try reflexivity; width_bound. }
        destruct (N.eq_dec (c / 64) (hi / 64)) as [LAST | LAST].
        { right. right. exists c. splits; try reflexivity; width_bound. }
        right. left. exists c. splits; try reflexivity; width_bound.
Qed.

End BLOCKS.

Definition segment (lead : N) (n : nat) (a : N) (b : N) (lo : N) (hi : N) : regex ascii :=
  let left := N.max lo a in
  let right := N.min hi b in
  if left <=? right then digits_range lead n left right else Re.Null.

Lemma segment_spec (lead : N) (n : nat) (a : N) (b : N) (lo : N) (hi : N) (bs : list ascii)
  (FIT : b < bound lead n)
  (CODE : forall c, a <= c <= b -> digits lead n c = encode_scalar c)
  : Re.in_regex eq bs (segment lead n a b lo hi) <-> (exists c, lo <= c <= hi /\ a <= c <= b /\ bs = encode_scalar c).
Proof.
  unfold segment. destruct (N.max lo a <=? N.min hi b) eqn: RANGE.
  - rewrite N.leb_le in RANGE. rewrite digits_range_spec by lia. split.
    + intros (c & BOUNDS & ->). exists c. splits; try lia. now apply CODE; lia.
    + intros (c & BOUNDS & FIT' & ->). exists c. split; [lia | now rewrite CODE].
  - rewrite N.leb_gt in RANGE. rewrite in_regex_null. split; [contradiction | ].
    intros (c & BOUNDS & FIT' & _). lia.
Qed.

(** The three-byte interval is split on the surrogate gap. All five
    segments use canonical lower and upper bounds for their width. *)
Definition range (lo : N) (hi : N) : regex ascii :=
  let one := segment 0 0%nat 0 127 lo hi in
  let two := segment 192 1%nat 128 2047 lo hi in
  let lower := segment 224 2%nat 2048 55295 lo hi in
  let upper := segment 224 2%nat 57344 65535 lo hi in
  let four := segment 240 3%nat 65536 1114111 lo hi in
  Re.Union one (Re.Union two (Re.Union lower (Re.Union upper four))).

Lemma range_spec (lo : N) (hi : N) (bs : list ascii)
  : Re.in_regex eq bs (range lo hi) <-> (exists c, scalar c /\ lo <= c <= hi /\ bs = encode_scalar c).
Proof.
  unfold range. rewrite !in_regex_union.
  rewrite !segment_spec; try reflexivity.
  - unfold scalar. split.
    + intros [(c & BOUNDS & FIT & ->) | [(c & BOUNDS & FIT & ->) | [(c & BOUNDS & FIT & ->) | [(c & BOUNDS & FIT & ->) | (c & BOUNDS & FIT & ->)]]]]; exists c; splits; try reflexivity; lia.
    + intros (c & RANGE & BOUNDS & ->).
      destruct (N.lt_ge_cases c 128) as [SMALL | SMALL].
      { left. exists c. splits; try reflexivity; lia. }
      right. destruct (N.lt_ge_cases c 2048) as [MEDIUM | MEDIUM].
      { left. exists c. splits; try reflexivity; lia. }
      right. destruct (N.lt_ge_cases c 55296) as [LOWER | LOWER].
      { left. exists c. splits; try reflexivity; lia. }
      right. destruct (N.lt_ge_cases c 65536) as [UPPER | UPPER]; [left | right]; exists c; splits; try reflexivity; lia.
  - intros c BOUNDS. unfold encode_scalar. now rewrite _ge, _ge, _ge by lia.
  - intros c BOUNDS. unfold encode_scalar. now rewrite _ge, _ge, _lt by lia.
  - intros c BOUNDS. unfold encode_scalar. now rewrite _ge, _ge, _lt by lia.
  - intros c BOUNDS. unfold encode_scalar. now rewrite _ge, _lt by lia.
  - intros c BOUNDS. unfold encode_scalar. now rewrite _lt by lia.
Qed.

Definition utf8_range (lo : nat) (hi : nat) : regex ascii :=
  range (N.of_nat lo) (N.of_nat hi).

Corollary utf8_encode_single (c : nat)
  : utf8_encode [c] = encode_scalar (N.of_nat c).
Proof.
  unfold utf8_encode. simpl L.flat_map. apply L.app_nil_r.
Qed.

Theorem utf8_range_correct (lo : nat) (hi : nat) (bs : list ascii)
  : Re.in_regex eq bs (utf8_range lo hi) <-> (exists c, scalar_value c /\ (lo <= c <= hi)%nat /\ bs = utf8_encode [c]).
Proof.
  unfold utf8_range. rewrite range_spec. split.
  - intros (c & VALID & BOUNDS & ->). exists (N.to_nat c). unfold scalar_value.
    rewrite utf8_encode_single, N2Nat.id. splits; try assumption; try reflexivity; lia.
  - intros (c & VALID & BOUNDS & ->). exists (N.of_nat c).
    splits; [exact VALID | lia | lia | apply utf8_encode_single].
Qed.

End UTF8.

Module URe.

Import UTF8.

Inductive t : Type :=
  | Null
  | Empty
  | Range (lo : nat) (hi : nat)
  | Union (e : t) (e' : t)
  | Append (e : t) (e' : t)
  | Star (e : t).

Fixpoint matches (e : t) (cps : list nat) {struct e} : Prop :=
  match e with
  | Null => False
  | Empty => cps = []
  | Range lo hi => exists c, scalar_value c /\ lo <= c <= hi /\ cps = [c]
  | Union e' e'' => matches e' cps \/ matches e'' cps
  | Append e' e'' => exists xs, exists ys, cps = xs ++ ys /\ matches e' xs /\ matches e'' ys
  | Star e' => exists xss, cps = L.concat xss /\ L.Forall (matches e') xss
  end.

Fixpoint compile (e : t) {struct e} : regex ascii :=
  match e with
  | Null => Re.Null
  | Empty => Re.Empty
  | Range lo hi => utf8_range lo hi
  | Union e' e'' => Re.Union (compile e') (compile e'')
  | Append e' e'' => Re.Append (compile e') (compile e'')
  | Star e' => Re.Star (compile e')
  end.

Lemma matches_valid (e : t) (cps : list nat)
  (MATCH : matches e cps)
  : L.Forall scalar_value cps.
Proof.
  revert cps MATCH. induction e; intros cps MATCH; simpl in MATCH.
  - contradiction.
  - subst cps. econs.
  - destruct MATCH as (c & VALID & _ & ->). econs; [exact VALID | econs].
  - destruct MATCH; [now apply IHe1 | now apply IHe2].
  - destruct MATCH as (xs & ys & -> & LEFT & RIGHT). rewrite L.Forall_app. split; [now apply IHe1 | now apply IHe2].
  - destruct MATCH as (xss & -> & ALL). rewrite L.Forall_concat. now eapply L.Forall_impl with (P := matches e).
Qed.

Lemma star_image (e : t) (bs : list ascii)
  (SPEC : forall xs, Re.in_regex eq xs (compile e) <-> (exists cps, matches e cps /\ xs = utf8_encode cps))
  : Re.in_regex eq bs (Re.Star (compile e)) <-> (exists cps, matches (Star e) cps /\ bs = utf8_encode cps).
Proof.
  rewrite in_regex_star. split.
  - intros (xss & -> & ALL). induction ALL as [ | xs xss IN ALL IH].
    + exists []. split; [ | reflexivity]. exists []. split; [reflexivity | econs].
    + destruct IH as (ys & (yss & -> & EACH) & SUFFIX).
      rewrite SPEC in IN. destruct IN as (zs & MATCH & ->).
      exists (zs ++ L.concat yss). split.
      * exists (zs :: yss). split; [reflexivity | now econs].
      * simpl L.concat. rewrite SUFFIX. unfold utf8_encode. now rewrite L.flat_map_app.
  - intros (cps & (yss & -> & ALL) & ->). induction ALL as [ | ys yss MATCH ALL IH].
    + exists []. split; [reflexivity | econs].
    + destruct IH as (xss & EQ & EACH). exists (utf8_encode ys :: xss). split.
      * simpl L.concat. rewrite <- EQ. unfold utf8_encode. now rewrite L.flat_map_app.
      * econs; [ | exact EACH]. rewrite SPEC. now exists ys.
Qed.

Theorem compile_correct (e : t) (bs : list ascii)
  : Re.in_regex eq bs (compile e) <-> (exists cps, matches e cps /\ bs = utf8_encode cps).
Proof.
  revert bs. induction e; intros bs; simpl compile; simpl matches.
  - rewrite in_regex_null. split; [contradiction | ]. intros (cps & BAD & _). contradiction.
  - rewrite in_regex_empty. split.
    + intros ->. now exists [].
    + intros (cps & -> & ->). reflexivity.
  - rewrite utf8_range_correct. split.
    + intros (c & VALID & BOUNDS & ->). exists [c]. split; [now exists c | reflexivity].
    + intros (cps & (c & VALID & BOUNDS & ->) & ->). now exists c.
  - rewrite in_regex_union, IHe1, IHe2. split.
    + intros [(xs & MATCH & ->) | (xs & MATCH & ->)]; exists xs; split; auto.
    + intros (cps & [MATCH | MATCH] & ->); [left | right]; now exists cps.
  - rewrite in_regex_append. split.
    + intros (xs & ys & -> & LEFT & RIGHT). rewrite IHe1 in LEFT. rewrite IHe2 in RIGHT.
      destruct LEFT as (cps & MATCH & ->), RIGHT as (cps' & MATCH' & ->).
      exists (cps ++ cps'). split; [now exists cps, cps' | ]. unfold utf8_encode. now rewrite L.flat_map_app.
    + intros (cps & (xs & ys & -> & LEFT & RIGHT) & ->).
      exists (utf8_encode xs), (utf8_encode ys). rewrite IHe1, IHe2.
      splits; [ | now exists xs | now exists ys]. unfold utf8_encode. now rewrite L.flat_map_app.
  - now apply star_image.
Qed.

Lemma decode_match (e : t) (bs : list ascii)
  (MATCH : Re.in_regex eq bs (compile e))
  : valid_utf8 bs.
Proof.
  rewrite compile_correct in MATCH. destruct MATCH as (cps & MATCH & ->).
  exists cps. apply utf8_decode_encode. now apply matches_valid with (e := e).
Qed.

Theorem unicode_lexemes_aligned (rules : list t) (bs : list ascii) (ts : list (nat * list ascii))
  (LEXES : LGS.lexes (L.map compile rules) bs ts)
  : L.Forall (fun token => valid_utf8 (snd token)) ts.
Proof.
  induction LEXES; [econs | ]. econs; [ | exact IHLEXES].
  destruct TOKEN as [i e _ _ _ RULE MATCH _ _].
  rewrite L.nth_error_map in RULE. destruct (L.nth_error rules i) as [e' | ]; [ | discriminate].
  inv RULE. exact (decode_match e' word MATCH).
Qed.

End URe.
