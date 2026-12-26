Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.

Module KleeneAlgebra.

#[universes(template), projections(primitive)]
Class operations (A : Type) : Type :=
  { zero : A
  ; one : A
  ; plus : A -> A -> A
  ; times : A -> A -> A
  ; star : A -> A
  } as KA.

(** The natural order of an idempotent semiring. *)
Definition le {A : Type} {SETOID : isSetoid A} {KA : operations A} (x : A) (x' : A) : Prop :=
  KA.(plus) x x' == x'.

(** An idempotent semiring with Kozen's left and right star axioms.
    The common unit bound and the two step bounds give both unfold inequalities. *)
Class Laws {A : Type} {SETOID : isSetoid A} (KA : operations A) : Prop :=
  { plus_congr :: eqPropCompatible2 plus
  ; times_congr :: eqPropCompatible2 times
  ; plus_assoc :: isAssociative plus
  ; plus_comm :: isCommutative plus
  ; plus_idem :: isIdempotent plus
  ; plus_zero :: isIdentityElementOf zero plus
  ; times_assoc :: isAssociative times
  ; times_one :: isIdentityElementOf one times
  ; times_zero :: isAnnihilatorFor zero times
  ; times_distr :: distributesOver times plus
  ; one_le_star (x : A)
    : le one (star x)
  ; step_l (x : A)
    : le (times x (star x)) (star x)
  ; step_r (x : A)
    : le (times (star x) x) (star x)
  ; induct_l (x : A) (x' : A)
    (LE : le (times x x') x')
    : le (times (star x) x') x'
  ; induct_r (x : A) (x' : A)
    (LE : le (times x' x) x')
    : le (times x' (star x)) x'
  }.

Section THEORY.

Context {A : Type} {SETOID : isSetoid A} {KA : operations A} {LAWS : Laws KA}.

#[global]
Instance le_compatWith_eqProp
  : eqPropCompatible2 le.
Proof.
  intros x x' x'' x''' EQ EQ'. change (le x x'' <-> le x' x'''). unfold le. now rewrite EQ, EQ'.
Qed.

Corollary le_refl (x : A)
  : le x x.
Proof.
  apply plus_idem.
Qed.

Corollary le_trans (x : A) (x' : A) (x'' : A)
  (LE : le x x')
  (LE' : le x' x'')
  : le x x''.
Proof.
  unfold le in *. rewrite <- LE' at 1. now rewrite plus_assoc, LE.
Qed.

Corollary le_antisym (x : A) (x' : A)
  (LE : le x x')
  (GE : le x' x)
  : x == x'.
Proof.
  unfold le in *. rewrite <- GE at 1. now rewrite plus_comm.
Qed.

#[global]
Instance le_preorder
  : PreOrder le.
Proof.
  split; [exact le_refl | exact le_trans].
Qed.

#[global]
Instance le_partial_order
  : PartialOrder eqProp le.
Proof.
  intros x x'. split.
  - intros EQ. split; unfold flip; rewrite EQ; apply le_refl.
  - intros [LE GE]. now apply le_antisym.
Qed.

Corollary le_plus_l (x : A) (x' : A)
  : le x (plus x x').
Proof.
  unfold le. now rewrite plus_assoc, plus_idem.
Qed.

Corollary le_plus_r (x : A) (x' : A)
  : le x' (plus x x').
Proof.
  rewrite plus_comm. apply le_plus_l.
Qed.

Corollary plus_le (x : A) (x' : A) (x'' : A)
  (LE : le x x'')
  (LE' : le x' x'')
  : le (plus x x') x''.
Proof.
  unfold le in *. now rewrite <- plus_assoc, LE'.
Qed.

Corollary zero_le (x : A)
  : le zero x.
Proof.
  unfold le. apply left_id.
Qed.

Lemma times_mono (x : A) (x' : A) (x'' : A) (x''' : A)
  (LE : le x x')
  (LE' : le x'' x''')
  : le (times x x'') (times x' x''').
Proof.
  transitivity (times x' x''); unfold le in *.
  - now rewrite <- right_distr, LE.
  - now rewrite <- left_distr, LE'.
Qed.

(** Iterating from any base below a bound preserves the bound when it is
    closed under multiplication on the indicated side. *)
Lemma star_induction_l (x : A) (x' : A) (x'' : A)
  (BASE : le x' x'')
  (STEP : le (times x x'') x'')
  : le (times (star x) x') x''.
Proof.
  transitivity (times (star x) x'').
  - apply times_mono; [apply le_refl | exact BASE].
  - now apply induct_l.
Qed.

Lemma star_induction_r (x : A) (x' : A) (x'' : A)
  (BASE : le x' x'')
  (STEP : le (times x'' x) x'')
  : le (times x' (star x)) x''.
Proof.
  transitivity (times x'' (star x)).
  - apply times_mono; [exact BASE | apply le_refl].
  - now apply induct_r.
Qed.

Lemma star_least_l (x : A) (x' : A)
  (BASE : le one x')
  (STEP : le (times x x') x')
  : le (star x) x'.
Proof.
  rewrite <- @right_id with (isIdentityElementOf := times_one) (x := star x) at 1.
  now apply star_induction_l.
Qed.

Lemma star_least_r (x : A) (x' : A)
  (BASE : le one x')
  (STEP : le (times x' x) x')
  : le (star x) x'.
Proof.
  rewrite <- @left_id with (isIdentityElementOf := times_one) (x := star x) at 1.
  now apply star_induction_r.
Qed.

Lemma le_star (x : A)
  : le x (star x).
Proof.
  rewrite <- @right_id with (isIdentityElementOf := times_one) (x := x) at 1.
  eapply le_trans; [ | apply step_l].
  apply times_mono; [apply le_refl | apply one_le_star].
Qed.

Corollary star_times_le (x : A)
  : le (times (star x) (star x)) (star x).
Proof.
  apply induct_l. apply step_l.
Qed.

Lemma star_fold (x : A) (x' : A)
  (LE : le x (star x'))
  : le (star x) (star x').
Proof.
  apply star_least_l; [apply one_le_star | ].
  eapply le_trans; [ | apply star_times_le].
  apply times_mono; [exact LE | apply le_refl].
Qed.

Corollary star_mono (x : A) (x' : A)
  (LE : le x x')
  : le (star x) (star x').
Proof.
  apply star_fold. eapply le_trans; [exact LE | apply le_star].
Qed.

#[global]
Instance star_congr
  : eqPropCompatible1 star.
Proof.
  intros x x' EQ. apply le_antisym; apply star_mono; rewrite EQ; apply le_refl.
Qed.

Corollary star_zero
  : star zero == one.
Proof.
  apply le_antisym; [ | apply one_le_star].
  apply star_least_l; [apply le_refl | ]. rewrite left_ann. apply zero_le.
Qed.

Corollary star_one
  : star one == one.
Proof.
  apply le_antisym; [ | apply one_le_star].
  apply star_least_l; [apply le_refl | ]. rewrite left_id. apply le_refl.
Qed.

Corollary star_star (x : A)
  : star (star x) == star x.
Proof.
  apply le_antisym; [ | apply le_star].
  apply star_fold. apply le_refl.
Qed.

Corollary star_plus_one (x : A)
  : star (plus one x) == star x.
Proof.
  apply le_antisym.
  - apply star_fold. apply plus_le; [apply one_le_star | apply le_star].
  - apply star_mono. apply le_plus_r.
Qed.

Theorem unfold_l (x : A)
  : plus one (times x (star x)) == star x.
Proof.
  assert (LE : le (plus one (times x (star x))) (star x)).
  { apply plus_le; [apply one_le_star | apply step_l]. }
  apply le_antisym; [exact LE | ].
  apply star_least_l; [apply le_plus_l | ].
  eapply le_trans; [ | apply le_plus_r].
  apply times_mono; [apply le_refl | exact LE].
Qed.

Theorem unfold_r (x : A)
  : plus one (times (star x) x) == star x.
Proof.
  assert (LE : le (plus one (times (star x) x)) (star x)).
  { apply plus_le; [apply one_le_star | apply step_r]. }
  apply le_antisym; [exact LE | ].
  apply star_least_r; [apply le_plus_l | ].
  eapply le_trans; [ | apply le_plus_r].
  apply times_mono; [exact LE | apply le_refl].
Qed.

End THEORY.

End KleeneAlgebra.

Module Re.

#[universes(template)]
Inductive t {A : Type} : Type :=
  | Null : t
  | Empty : t
  | Char (c : A) : t
  | Union (e1 : @t A) (e2 : @t A) : t
  | Append (e1 : @t A) (e2 : @t A) : t
  | Star (e1 : @t A).

#[global] Arguments t : clear implicits.

#[local] Infix "=~=" := is_similar_to.

Inductive in_regex {A : Type} {A' : Type} (SIM : Similarity A A') : Similarity (list A) (Re.t A') :=
  | in_Empty
    : [] =~= Empty
  | in_Char c c'
    (c_corres : c =~= c')
    : [c] =~= Char c'
  | in_Union_l s e1 e2
    (H_inl : s =~= e1)
    : s =~= Union e1 e2
  | in_Union_r s e1 e2
    (H_inr : s =~= e2)
    : s =~= Union e1 e2
  | in_Append s1 s2 e1 e2
    (H_in1 : s1 =~= e1)
    (H_in2 : s2 =~= e2)
    : s1 ++ s2 =~= Append e1 e2
  | in_Star_nil e1
    : [] =~= Star e1
  | in_Star_app e1 s1 s2
    (H_in1 : s1 =~= e1)
    (H_in2 : s2 =~= Star e1)
    : s1 ++ s2 =~= Star e1.

#[global] Hint Constructors in_regex : simplication_hints.

End Re.

Abbreviation regex := Re.t.

Section REGULAR_LANGUAGE.

#[local] Abbreviation In := L.In.
#[local] Infix "\in" := E.In : type_scope.
#[local] Infix "\subseteq" := E.isSubsetOf : type_scope.

#[local] Hint Rewrite @E.liftM2_spec : simplication_hints.
#[local] Opaque liftM2.

#[local] Infix "∈" := (is_similar_to (Similarity := Re.in_regex eq)) : type_scope.

Import Re.

Context {A : Type}.

Let lang : Type :=
  ensemble (list A).

Inductive star (L : lang) : lang :=
  | star_nil
    : [] \in star L
  | star_app s1 s2
    (H_IN1 : s1 \in L)
    (H_IN2 : s2 \in star L)
    : s1 ++ s2 \in star L.

#[local] Hint Constructors star : core.

Fixpoint eval_regex (e : regex A) {struct e} : lang :=
  match e with
  | Null => E.empty
  | Empty => E.singleton []
  | Char c => E.singleton [c]
  | Union e1 e2 => E.union (eval_regex e1) (eval_regex e2)
  | Append e1 e2 => liftM2 (@L.app A) (eval_regex e1) (eval_regex e2)
  | Star e1 => star (eval_regex e1) 
  end.

Theorem eval_regex_good e s
  : s \in eval_regex e <-> s ∈ e.
Proof.
  split.
  - revert s; induction e; simpl; intros s H_IN; rewrite!; subst; eauto with *.
    + destruct H_IN; eauto with *.
    + des; subst; eauto with *.
    + induction H_IN; eauto with *.
  - intros H_in; induction H_in; simpl; rewrite!; eauto with *.
    red in c_corres; congruence.
Qed.

Fixpoint fromString (s : list A) : regex A :=
  match s with
  | [] => Empty
  | c :: s => Append (Char c) (fromString s)
  end.

Lemma fromString_spec (s : list A)
  : eval_regex (fromString s) == E.singleton s.
Proof.
  induction s as [ | c s IH]; simpl; eauto with *. intros xs; (cbn in IH); rewrite!; split.
  - intros ?; des. subst xs. rewrite!. rewrite IH in H0. rewrite!. subst; eauto with *.
  - intros ->. exists [c]; rewrite!; split; eauto with *. exists s; split; eauto with *. rewrite IH; rewrite!; eauto with *.
Qed.

Fixpoint pow (s : list A) (n : nat) {struct n} : list A :=
  match n with
  | O => []
  | S n' => s ++ s ^ n'
  end
where " s ^ n " := (pow s n) : list_scope.

Lemma pow_in_star (s : list A) (e : regex A)
  (s_in_e : s ∈ e)
  : forall n : nat, s ^ n ∈ Star e.
Proof.
  induction n as [ | n IH]; simpl; eauto with *.
Qed.

Lemma pow_app (n1 : nat) (n2 : nat) (s : list A)
  : s ^ (n1 + n2) = s ^ n1 ++ s ^ n2.
Proof.
  revert n2 s. induction n1 as [ | n1 IH]; simpl; eauto.
  ii. rewrite <- app_assoc. rewrite IH; eauto.
Qed.

Lemma star_intro1 (s : list A) (e : regex A)
  (H_in : s ∈ e)
  : s ∈ Star e.
Proof.
  rewrite <- eval_regex_good; simpl.
  rewrite <- app_nil_r with (l := s).
  econstructor; eauto with *.
  rewrite -> eval_regex_good; trivial.
Qed.

Lemma pow_app_star (n : nat) (s1 : list A) (s2 : list A) (e : regex A)
  (H_in1 : s1 ∈ e)
  (H_in2 : s2 ∈ Star e)
  : s1 ^ n ++ s2 ∈ Star e.
Proof.
  revert s1 s2 e H_in1 H_in2. induction n as [ | n IH]; simpl; eauto.
  ii. rewrite <- app_assoc; eauto with *.
Qed.

Section PUMPING.

Fixpoint pumping_constant (e : regex A) {struct e} : nat :=
  match e with
  | Null => 1
  | Empty => 1
  | Char c => 2
  | Union e1 e2 => pumping_constant e1 + pumping_constant e2
  | Append e1 e2 => pumping_constant e1 + pumping_constant e2
  | Star e1 => pumping_constant e1
  end.

Lemma pumping_constant_ge_1 (e : regex A)
  : pumping_constant e >= 1.
Proof.
  induction e; simpl; lia.
Qed.

Variant pumping (e : regex A) (s : list A) : Prop :=
  | pumping_intro (s1 : list A) (s2 : list A) (s3 : list A)
    (H_split : s = s1 ++ s2 ++ s3)
    (H_ne_nil : s2 ≠ [])
    (H_constant_ge : length s1 + length s2 <= pumping_constant e)
    (H_pumping : forall m : nat, s1 ++ s2 ^ m ++ s3 ∈ e)
    : pumping e s.

#[local] Hint Rewrite -> length_app : simplication_hints.
#[local] Hint Rewrite <- app_assoc : simplication_hints.
#[local] Hint Constructors Re.in_regex : core.

#[local]
Tactic Notation "using" "eqn" ":" ident( H ) :=
  first [simpl; autorewrite with simplication_hints; lia | (try rewrite H); done!].

Theorem pumping_lemma (e : regex A) (s : list A)
  (H_in : s ∈ e)
  (pumping_constant_le : pumping_constant e <= length s)
  : pumping e s.
Proof.
  induction H_in as [ | c | s e1 e2 H_INL IHL | s e1 e2 H_INR IHR | s1 s2 e1 e2 H_IN1 IH1 H_IN2 IH2 | e1 | e1 s1 s2 H_IN1 IH1 H_IN2 IH2]; simpl in *; try lia; s!.
  - assert (H_le : pumping_constant e1 <= length s) by lia.
    obtain [s1' s2' s3' ? ? ? ?] with H_le by IHL. exists s1' s2' s3'; try using eqn: H_split.
  - assert (H_le : pumping_constant e2 <= length s) by lia.
    obtain [s1' s2' s3' ? ? ? ?] with H_le by IHR. exists s1' s2' s3'; try using eqn: H_split.
  - assert (pumping_constant e1 <= length s1 \/ pumping_constant e1 > length s1) as [H_le1 | H_gt1] by lia; [ | assert (pumping_constant e2 <= length s2 \/ pumping_constant e2 > length s2) as [H_le2 | H_gt2] by lia]; try lia.
    + obtain [s1' s2' s3' ? ? ? ?] with H_le1 by IH1. exists s1' s2' (s3' ++ s2); try using eqn: H_split. i. replace (s1' ++ s2' ^ m ++ s3' ++ s2) with ((s1' ++ s2' ^ m ++ s3') ++ s2) by done!. eauto.
    + obtain [s1' s2' s3' ? ? ? ?] with H_le2 by IH2. exists (s1 ++ s1') s2' s3'; try using eqn: H_split.
  - pose proof (pumping_constant_ge_1 e1) as H_0_ge_1; lia.
  - destruct s1 as [ | c1 s1']; [ | assert (length (c1 :: s1') < pumping_constant e1 \/ length (c1 :: s1') >= pumping_constant e1) as [H_lt1 | H_ge1] by lia]; try using eqn: H_split.
    + exists [] (c1 :: s1') s2; try using eqn: H_split. simpl. i. eapply pow_app_star; eauto.
    + obtain [s' s2' s3' ? ? ? ?] with H_ge1 by IH1. exists s' s2' (s3' ++ s2); try using eqn: H_split. i. replace (s' ++ s2' ^ m ++ s3' ++ s2) with ((s' ++ s2' ^ m ++ s3') ++ s2) by done!. eauto with *.
Qed.

End PUMPING.

End REGULAR_LANGUAGE.

#[global] Hint Constructors star : simplication_hints.

(* Reversal and nullability for prepared right-context matchers. *)

Section REVERSAL_AND_NULLABILITY.

Context {Sigma : Type}.

Fixpoint reverse_regex (e : regex Sigma) : regex Sigma :=
  match e with
  | Re.Null => Re.Null
  | Re.Empty => Re.Empty
  | Re.Char c => Re.Char c
  | Re.Union e e' => Re.Union (reverse_regex e) (reverse_regex e')
  | Re.Append e e' => Re.Append (reverse_regex e') (reverse_regex e)
  | Re.Star e => Re.Star (reverse_regex e)
  end.

Fixpoint nullable_regex (e : regex Sigma) : bool :=
  match e with
  | Re.Null => false
  | Re.Empty => true
  | Re.Char _ => false
  | Re.Union e e' => nullable_regex e || nullable_regex e'
  | Re.Append e e' => nullable_regex e && nullable_regex e'
  | Re.Star _ => true
  end.

Lemma in_regex_star_append (e : regex Sigma) (cs : list Sigma) (cs' : list Sigma)
  (IN : Re.in_regex eq cs (Re.Star e))
  (IN' : Re.in_regex eq cs' (Re.Star e))
  : Re.in_regex eq (cs ++ cs') (Re.Star e).
Proof.
  remember (Re.Star e) as e' eqn: EQ in IN.
  induction IN; inv EQ.
  - exact IN'.
  - rewrite <- L.app_assoc. econs.
    + exact H_in1.
    + now apply IHIN0.
Qed.

Corollary reverse_regex_involutive (e : regex Sigma)
  : reverse_regex (reverse_regex e) = e.
Proof.
  induction e; simpl; congruence.
Qed.

Lemma reverse_regex_sound (e : regex Sigma) (cs : list Sigma)
  (IN : Re.in_regex eq cs e)
  : Re.in_regex eq (L.rev cs) (reverse_regex e).
Proof.
  induction IN as [ | c c' EQ | cs e e' IN IH | cs e e' IN IH | cs cs' e e' IN IH IN' IH' | e | e cs cs' IN IH IN' IH']; simpl.
  - econs.
  - econs. exact EQ.
  - eapply Re.in_Union_l. exact IH.
  - eapply Re.in_Union_r. exact IH.
  - rewrite L.rev_app_distr. econs; eassumption.
  - econs.
  - rewrite L.rev_app_distr. eapply in_regex_star_append.
    + exact IH'.
    + eapply star_intro1. exact IH.
Qed.

Theorem reverse_regex_spec (e : regex Sigma) (cs : list Sigma)
  : Re.in_regex eq (L.rev cs) (reverse_regex e) <-> Re.in_regex eq cs e.
Proof.
  split.
  - intros IN. obtain IN' with IN by reverse_regex_sound.
    rewrite L.rev_involutive, reverse_regex_involutive in IN'. exact IN'.
  - intros IN. now eapply reverse_regex_sound.
Qed.

Theorem nullable_regex_spec (e : regex Sigma)
  : nullable_regex e = true <-> Re.in_regex eq [] e.
Proof.
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; simpl.
  - split; intros H; inv H.
  - split; intros H; [econs | reflexivity].
  - split; intros H; inv H.
  - rewrite Bool.orb_true_iff, IH, IH'. split.
    + intros [IN | IN].
      * now eapply Re.in_Union_l.
      * now eapply Re.in_Union_r.
    + intros IN. inv IN; auto.
  - rewrite Bool.andb_true_iff, IH, IH'. split.
    + intros [IN IN']. change (Re.in_regex eq ([] ++ []) (Re.Append e e')).
      now econs.
    + intros IN. inv IN.
      obtain [EQ EQ'] with H0 by L.app_eq_nil. subst s1 s2.
      now split.
  - split; intros H; [econs | reflexivity].
Qed.

End REVERSAL_AND_NULLABILITY.

(** Structural equality and language algebra for regular expressions. *)

Definition regex_size {Sigma : Type} : regex Sigma -> nat :=
  fix go (e : regex Sigma) {struct e} : nat :=
  match e with
  | Re.Null => 1
  | Re.Empty => 1
  | Re.Char _ => 1
  | Re.Union e e' => S (go e + go e')
  | Re.Append e e' => S (go e + go e')
  | Re.Star e => S (go e)
  end.

Corollary regex_size_positive {Sigma : Type} (e : regex Sigma)
  : 0 < regex_size e.
Proof.
  destruct e; simpl; lia.
Qed.

#[global]
Instance regex_hasEqDec {Sigma : Type} `{Sigma_hasEqDec : hasEqDec Sigma}
  : hasEqDec (regex Sigma).
Proof.
  red. decide equality. apply Sigma_hasEqDec.
Defined.

Definition regex_equiv {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) : Prop :=
  forall cs : list Sigma, Re.in_regex eq cs e <-> Re.in_regex eq cs e'.

#[global]
Instance regex_equiv_equivalence {Sigma : Type}
  : Equivalence (@regex_equiv Sigma).
Proof.
  split.
  - intros e cs. reflexivity.
  - intros e e' EQ cs. symmetry. apply EQ.
  - intros e e' e'' EQ EQ' cs. transitivity (Re.in_regex eq cs e'); [apply EQ | apply EQ'].
Qed.

Corollary in_regex_null {Sigma : Type} (cs : list Sigma)
  : Re.in_regex eq cs Re.Null <-> False.
Proof.
  split; intros IN; inv IN.
Qed.

Lemma in_regex_empty {Sigma : Type} (cs : list Sigma)
  : Re.in_regex eq cs Re.Empty <-> cs = [].
Proof.
  split; intros IN.
  - now inv IN.
  - subst cs. econs.
Qed.

Lemma in_regex_char {Sigma : Type} (c : Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (Re.Char c) <-> cs = [c].
Proof.
  split; intros IN.
  - inv IN. simpl in *. congruence.
  - subst cs. now econs.
Qed.

Lemma in_regex_star {Sigma : Type} (e : regex Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (Re.Star e) <-> (exists xss, cs = L.concat xss /\ L.Forall (fun xs => Re.in_regex eq xs e) xss).
Proof.
  split.
  - intros IN. remember (Re.Star e) as e' eqn: EQ. induction IN; inv EQ.
    + exists []. split; [reflexivity | econs].
    + pose proof (IHIN0 eq_refl) as (xss & -> & ALL). exists (s1 :: xss). split; [reflexivity | now econs].
  - intros (xss & -> & ALL). induction ALL; simpl; now econs.
Qed.

Lemma in_regex_union {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (Re.Union e e') <-> (Re.in_regex eq cs e \/ Re.in_regex eq cs e').
Proof.
  split.
  - intros IN. inv IN; auto.
  - intros [IN | IN]; [now apply Re.in_Union_l | now apply Re.in_Union_r].
Qed.

Lemma in_regex_append {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (Re.Append e e') <-> (exists cs', exists cs'', cs = cs' ++ cs'' /\ Re.in_regex eq cs' e /\ Re.in_regex eq cs'' e').
Proof.
  split.
  - intros IN. inv IN. eauto.
  - intros (cs' & cs'' & EQ & IN & IN'). subst cs. now econs.
Qed.

Lemma in_regex_star_unfold {Sigma : Type} (e : regex Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (Re.Star e) <-> (cs = [] \/ exists cs', exists cs'', cs = cs' ++ cs'' /\ Re.in_regex eq cs' e /\ Re.in_regex eq cs'' (Re.Star e)).
Proof.
  split.
  - intros IN. inv IN.
    + now left.
    + right. eauto.
  - intros [EQ | (cs' & cs'' & EQ & IN & IN')]; subst cs; now econs.
Qed.

Corollary regex_union_congr {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma) (e''' : regex Sigma)
  (EQ : regex_equiv e e'')
  (EQ' : regex_equiv e' e''')
  : regex_equiv (Re.Union e e') (Re.Union e'' e''').
Proof.
  unfold regex_equiv in EQ, EQ'. intros cs. rewrite !in_regex_union, EQ, EQ'. reflexivity.
Qed.

Corollary regex_append_congr {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma) (e''' : regex Sigma)
  (EQ : regex_equiv e e'')
  (EQ' : regex_equiv e' e''')
  : regex_equiv (Re.Append e e') (Re.Append e'' e''').
Proof.
  unfold regex_equiv in EQ, EQ'. intros cs. rewrite !in_regex_append. setoid_rewrite EQ. setoid_rewrite EQ'. reflexivity.
Qed.

Corollary regex_union_assoc {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma)
  : regex_equiv (Re.Union (Re.Union e e') e'') (Re.Union e (Re.Union e' e'')).
Proof.
  intros cs. rewrite !in_regex_union. tauto.
Qed.

Corollary regex_union_comm {Sigma : Type} (e : regex Sigma) (e' : regex Sigma)
  : regex_equiv (Re.Union e e') (Re.Union e' e).
Proof.
  intros cs. rewrite !in_regex_union. tauto.
Qed.

Corollary regex_union_idem {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Union e e) e.
Proof.
  intros cs. rewrite in_regex_union. tauto.
Qed.

Corollary regex_union_null_l {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Union Re.Null e) e.
Proof.
  intros cs. rewrite in_regex_union, in_regex_null. tauto.
Qed.

Corollary regex_union_null_r {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Union e Re.Null) e.
Proof.
  intros cs. rewrite in_regex_union, in_regex_null. tauto.
Qed.

Lemma regex_append_assoc {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma)
  : regex_equiv (Re.Append (Re.Append e e') e'') (Re.Append e (Re.Append e' e'')).
Proof.
  intros cs. split; intros IN; rewrite in_regex_append in IN.
  - destruct IN as (cs' & cs'' & EQ & IN & IN'').
    rewrite in_regex_append in IN. destruct IN as (cs''' & cs'''' & EQ' & IN & IN'). subst cs'.
    rewrite in_regex_append.
    exists cs''', (cs'''' ++ cs''). split; [now rewrite L.app_assoc | ].
    split; [exact IN | ]. rewrite in_regex_append. eauto.
  - destruct IN as (cs' & cs'' & EQ & IN & IN'').
    rewrite in_regex_append in IN''. destruct IN'' as (cs''' & cs'''' & EQ' & IN' & IN''). subst cs''.
    rewrite in_regex_append.
    exists (cs' ++ cs'''), cs''''. split; [now rewrite <- L.app_assoc | ].
    split; [ | exact IN'']. rewrite in_regex_append. eauto.
Qed.

Corollary regex_append_null_l {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Append Re.Null e) Re.Null.
Proof.
  intros cs. rewrite in_regex_append, in_regex_null. setoid_rewrite in_regex_null. firstorder.
Qed.

Corollary regex_append_null_r {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Append e Re.Null) Re.Null.
Proof.
  intros cs. rewrite in_regex_append, in_regex_null. setoid_rewrite in_regex_null. firstorder.
Qed.

Lemma regex_append_empty_l {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Append Re.Empty e) e.
Proof.
  intros cs. rewrite in_regex_append. split.
  - intros (cs' & cs'' & EQ & IN & IN'). rewrite in_regex_empty in IN. subst cs'. simpl in EQ. now subst cs.
  - intros IN. exists [], cs. split; [reflexivity | ]. split; [econs | exact IN].
Qed.

Lemma regex_append_empty_r {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Append e Re.Empty) e.
Proof.
  intros cs. rewrite in_regex_append. split.
  - intros (cs' & cs'' & EQ & IN & IN'). rewrite in_regex_empty in IN'. subst cs''. rewrite L.app_nil_r in EQ. now subst cs.
  - intros IN. exists cs, []. split; [now rewrite L.app_nil_r | ]. split; [exact IN | econs].
Qed.

#[global]
Instance regex_isSetoid {Sigma : Type} : isSetoid (Re.t Sigma) :=
  { eqProp := regex_equiv
  ; eqProp_Equivalence := regex_equiv_equivalence
  }.

#[global]
Instance regex_kleene_operations (Sigma : Type) : KleeneAlgebra.operations (Re.t Sigma) :=
  { KleeneAlgebra.zero := Re.Null
  ; KleeneAlgebra.one := Re.Empty
  ; KleeneAlgebra.plus := Re.Union
  ; KleeneAlgebra.times := Re.Append
  ; KleeneAlgebra.star := Re.Star
  }.

Section REGEX_KLEENE_LAWS.

Context {Sigma : Type}.

#[local] Notation "e ⊑ e'" := (KleeneAlgebra.le e e') (at level 70).

Lemma regex_le_iff (e : regex Sigma) (e' : regex Sigma)
  : e ⊑ e' <-> (forall cs : list Sigma, Re.in_regex eq cs e -> Re.in_regex eq cs e').
Proof.
  split.
  - intros EQ cs IN. apply EQ. now apply Re.in_Union_l.
  - intros SUBSET cs. rewrite in_regex_union. intuition.
Qed.

Corollary regex_append_union_l (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma)
  : regex_equiv (Re.Append e (Re.Union e' e'')) (Re.Union (Re.Append e e') (Re.Append e e'')).
Proof.
  intros cs. rewrite in_regex_union, !in_regex_append. setoid_rewrite in_regex_union. firstorder.
Qed.

Corollary regex_append_union_r (e : regex Sigma) (e' : regex Sigma) (e'' : regex Sigma)
  : regex_equiv (Re.Append (Re.Union e e') e'') (Re.Union (Re.Append e e'') (Re.Append e' e'')).
Proof.
  intros cs. rewrite in_regex_union, !in_regex_append. setoid_rewrite in_regex_union. firstorder.
Qed.

Corollary regex_star_step_l (e : regex Sigma)
  : Re.Append e (Re.Star e) ⊑ Re.Star e.
Proof.
  rewrite regex_le_iff. intros cs IN. inv IN. now apply Re.in_Star_app.
Qed.

Lemma regex_star_step_r (e : regex Sigma)
  : Re.Append (Re.Star e) e ⊑ Re.Star e.
Proof.
  rewrite regex_le_iff. intros cs IN. inv IN.
  apply in_regex_star_append; [assumption | now apply star_intro1].
Qed.

Lemma regex_star_ind_l (e : regex Sigma) (e' : regex Sigma)
  (CLOSED : Re.Append e e' ⊑ e')
  : Re.Append (Re.Star e) e' ⊑ e'.
Proof.
  rewrite regex_le_iff in CLOSED |- *. intros cs IN. rewrite in_regex_append in IN.
  destruct IN as (cs' & cs'' & -> & ITER & IN).
  remember (Re.Star e) as e'' eqn: EQ in ITER. induction ITER; inv EQ.
  - exact IN.
  - rewrite <- L.app_assoc. apply CLOSED. econs; [assumption | now apply IHITER0].
Qed.

Lemma regex_star_ind_r (e : regex Sigma) (e' : regex Sigma)
  (CLOSED : Re.Append e' e ⊑ e')
  : Re.Append e' (Re.Star e) ⊑ e'.
Proof.
  rewrite regex_le_iff in CLOSED |- *. intros cs IN. rewrite in_regex_append in IN.
  destruct IN as (cs' & cs'' & -> & IN & ITER).
  remember (Re.Star e) as e'' eqn: EQ in ITER. revert cs' IN. induction ITER; inv EQ; intros cs' IN.
  - now rewrite L.app_nil_r.
  - rewrite L.app_assoc. apply IHITER0; [reflexivity | ]. apply CLOSED. now econs.
Qed.

End REGEX_KLEENE_LAWS.

#[global]
Instance regex_union_compatWith_eqProp {Sigma : Type}
  : eqPropCompatible2 (@Re.Union Sigma).
Proof.
  intros e e' e'' e''' EQ EQ'. now apply regex_union_congr.
Qed.

#[global]
Instance regex_append_compatWith_eqProp {Sigma : Type}
  : eqPropCompatible2 (@Re.Append Sigma).
Proof.
  intros e e' e'' e''' EQ EQ'. now apply regex_append_congr.
Qed.

#[global]
Instance regex_kleene_algebra {Sigma : Type}
  : KleeneAlgebra.Laws (regex_kleene_operations Sigma).
Proof.
  split.
  - exact regex_union_compatWith_eqProp.
  - exact regex_append_compatWith_eqProp.
  - intros e e' e''. symmetry. now setoid_rewrite <- regex_union_assoc.
  - exact regex_union_comm.
  - exact regex_union_idem.
  - split; [now setoid_rewrite regex_union_null_l | now setoid_rewrite regex_union_null_r].
  - intros e e' e''. symmetry. now setoid_rewrite <- regex_append_assoc.
  - split; [now setoid_rewrite regex_append_empty_l | now setoid_rewrite regex_append_empty_r].
  - split; [now setoid_rewrite regex_append_null_l | now setoid_rewrite regex_append_null_r].
  - split; intros e e' e''; [now setoid_rewrite <- regex_append_union_l | now setoid_rewrite <- regex_append_union_r].
  - intros e. rewrite regex_le_iff. intros cs IN. inv IN. econs.
  - exact regex_star_step_l.
  - exact regex_star_step_r.
  - exact regex_star_ind_l.
  - exact regex_star_ind_r.
Qed.

Module KleeneDeduction.

Import Re.

Section DERIVATION.

Context {Sigma : Type}.

(** A judgment e ⊑ e' abbreviates the equation e + e' = e' in the calculus. *)
#[local] Reserved Notation "e ⊑ e'" (at level 70).

Inductive derivable : Re.t Sigma -> Re.t Sigma -> Prop :=
  | refl (e : Re.t Sigma)
    : derivable e e
  | sym (e : Re.t Sigma) (e' : Re.t Sigma)
    (EQ : derivable e e')
    : derivable e' e
  | trans (e : Re.t Sigma) (e' : Re.t Sigma) (e'' : Re.t Sigma)
    (EQ : derivable e e')
    (EQ' : derivable e' e'')
    : derivable e e''
  | union_congr (e : Re.t Sigma) (e' : Re.t Sigma) (e'' : Re.t Sigma) (e''' : Re.t Sigma)
    (EQ : derivable e e'')
    (EQ' : derivable e' e''')
    : derivable (Union e e') (Union e'' e''')
  | append_congr (e : Re.t Sigma) (e' : Re.t Sigma) (e'' : Re.t Sigma) (e''' : Re.t Sigma)
    (EQ : derivable e e'')
    (EQ' : derivable e' e''')
    : derivable (Append e e') (Append e'' e''')
  | star_congr (e : Re.t Sigma) (e' : Re.t Sigma)
    (EQ : derivable e e')
    : derivable (Star e) (Star e')
  | union_assoc (e : Re.t Sigma) (e' : Re.t Sigma) (e'' : Re.t Sigma)
    : derivable (Union e (Union e' e'')) (Union (Union e e') e'')
  | union_comm (e : Re.t Sigma) (e' : Re.t Sigma)
    : derivable (Union e e') (Union e' e)
  | union_idem (e : Re.t Sigma)
    : derivable (Union e e) e
  | union_null_l (e : Re.t Sigma)
    : derivable (Union Null e) e
  | union_null_r (e : Re.t Sigma)
    : derivable (Union e Null) e
  | append_assoc (e : Re.t Sigma) (e' : Re.t Sigma) (e'' : Re.t Sigma)
    : derivable (Append e (Append e' e'')) (Append (Append e e') e'')
  | append_empty_l (e : Re.t Sigma)
    : derivable (Append Empty e) e
  | append_empty_r (e : Re.t Sigma)
    : derivable (Append e Empty) e
  | append_null_l (e : Re.t Sigma)
    : derivable (Append Null e) Null
  | append_null_r (e : Re.t Sigma)
    : derivable (Append e Null) Null
  | append_union_l (e : Re.t Sigma) (e' : Re.t Sigma) (e'' : Re.t Sigma)
    : derivable (Append e (Union e' e'')) (Union (Append e e') (Append e e''))
  | append_union_r (e : Re.t Sigma) (e' : Re.t Sigma) (e'' : Re.t Sigma)
    : derivable (Append (Union e e') e'') (Union (Append e e'') (Append e' e''))
  | one_le_star (e : Re.t Sigma)
    : Empty ⊑ Star e
  | step_l (e : Re.t Sigma)
    : Append e (Star e) ⊑ Star e
  | step_r (e : Re.t Sigma)
    : Append (Star e) e ⊑ Star e
  | induct_l (e : Re.t Sigma) (e' : Re.t Sigma)
    (STEP : Append e e' ⊑ e')
    : Append (Star e) e' ⊑ e'
  | induct_r (e : Re.t Sigma) (e' : Re.t Sigma)
    (STEP : Append e' e ⊑ e')
    : Append e' (Star e) ⊑ e'
  where "e ⊑ e'" := (derivable (Union e e') e').

End DERIVATION.

Section INTERPRETATION.

Import KleeneAlgebra.

Context {Sigma : Type} {A : Type} {KA : operations A} (valuation : Sigma -> A).

Fixpoint interpret (e : Re.t Sigma) : A :=
  match e with
  | Null => KA.(zero)
  | Empty => KA.(one)
  | Char c => valuation c
  | Union e' e'' => KA.(plus) (interpret e') (interpret e'')
  | Append e' e'' => KA.(times) (interpret e') (interpret e'')
  | Star e' => KA.(star) (interpret e')
  end.

Context {SETOID : isSetoid A} {LAWS : KleeneAlgebra.Laws KA}.

Theorem sound (e : Re.t Sigma) (e' : Re.t Sigma)
  (PROOF : derivable e e')
  : interpret e == interpret e'.
Proof.
  induction PROOF; simpl in *.
  - reflexivity.
  - now symmetry.
  - etransitivity; eassumption.
  - now apply KleeneAlgebra.plus_congr.
  - now apply KleeneAlgebra.times_congr.
  - now apply KleeneAlgebra.star_congr.
  - apply KleeneAlgebra.plus_assoc.
  - apply KleeneAlgebra.plus_comm.
  - apply KleeneAlgebra.plus_idem.
  - apply left_id.
  - apply right_id.
  - apply KleeneAlgebra.times_assoc.
  - apply left_id.
  - apply right_id.
  - apply left_ann.
  - apply right_ann.
  - apply left_distr.
  - apply right_distr.
  - apply KleeneAlgebra.one_le_star.
  - apply KleeneAlgebra.step_l.
  - apply KleeneAlgebra.step_r.
  - now apply KleeneAlgebra.induct_l.
  - now apply KleeneAlgebra.induct_r.
Qed.

End INTERPRETATION.

Corollary interpret_char {Sigma : Type} (e : Re.t Sigma)
  : interpret Char e = e.
Proof.
  induction e; simpl; congruence.
Qed.

Theorem regex_sound {Sigma : Type} (e : Re.t Sigma) (e' : Re.t Sigma)
  (PROOF : derivable e e')
  : regex_equiv e e'.
Proof.
  pose proof (sound Char e e' PROOF) as EQ.
  now rewrite !interpret_char in EQ.
Qed.

Section RENAMING.

Context {Sigma : Type} {Sigma' : Type} (f : Sigma -> Sigma').

Definition rename : regex Sigma -> regex Sigma' :=
  interpret (fun c => Char (f c)).

Corollary rename_derivable (e : regex Sigma) (e' : regex Sigma)
  (EQ : derivable e e')
  : derivable (rename e) (rename e').
Proof.
  induction EQ; simpl; eauto using derivable.
Qed.

Lemma in_regex_map (e : regex Sigma) (cs : list Sigma)
  (IN : in_regex eq cs e)
  : in_regex eq (L.map f cs) (rename e).
Proof.
  induction IN; simpl; try rewrite L.map_app; try now econs.
  red in c_corres. subst. now econs.
Qed.

Lemma in_regex_rename (e : regex Sigma) (cs : list Sigma')
  : in_regex eq cs (rename e) <-> (exists cs', in_regex eq cs' e /\ L.map f cs' = cs).
Proof.
  split; [ | now intros (cs' & IN & <-); apply in_regex_map].
  intros IN. remember (rename e) as r eqn: EQ. revert e EQ.
  induction IN; intros e EQ; destruct e as [ | | c'' | e e' | e e' | e]; simpl in EQ; try discriminate.
  - exists []. split; [econs | reflexivity].
  - injection EQ as ->. red in c_corres. subst. exists [c'']. split; [now econs | reflexivity].
  - injection EQ as -> ->. pose proof (IHIN e eq_refl) as (cs & IN' & <-).
    exists cs. split; [now apply in_Union_l | reflexivity].
  - injection EQ as -> ->. pose proof (IHIN e' eq_refl) as (cs & IN' & <-).
    exists cs. split; [now apply in_Union_r | reflexivity].
  - injection EQ as -> ->. pose proof (IHIN e eq_refl) as (cs & IN & <-).
    pose proof (IHIN0 e' eq_refl) as (cs' & IN' & <-).
    exists (cs ++ cs'). split; [now econs | now rewrite L.map_app].
  - exists []. split; [econs | reflexivity].
  - injection EQ as ->. pose proof (IHIN e eq_refl) as (cs & IN & <-).
    pose proof (IHIN0 (Star e) eq_refl) as (cs' & IN' & <-).
    exists (cs ++ cs'). split; [now econs | now rewrite L.map_app].
Qed.

End RENAMING.

Corollary rename_compose {Sigma : Type} {Sigma' : Type} {Sigma'' : Type} (f : Sigma -> Sigma') (g : Sigma' -> Sigma'') (h : Sigma -> Sigma'') (e : regex Sigma)
  (COMP : forall c, g (f c) = h c)
  : rename g (rename f e) = rename h e.
Proof.
  induction e; simpl; congruence.
Qed.

End KleeneDeduction.

Lemma in_regex_star_mono {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) (cs : list Sigma)
  (SUBSET : forall cs' : list Sigma, Re.in_regex eq cs' e -> Re.in_regex eq cs' e')
  (IN : Re.in_regex eq cs (Re.Star e))
  : Re.in_regex eq cs (Re.Star e').
Proof.
  assert (LE : KleeneAlgebra.le e e') by now rewrite regex_le_iff.
  exact (proj1 (regex_le_iff _ _) (KleeneAlgebra.star_mono e e' LE) cs IN).
Qed.

Corollary regex_star_congr {Sigma : Type} (e : regex Sigma) (e' : regex Sigma)
  (EQ : regex_equiv e e')
  : regex_equiv (Re.Star e) (Re.Star e').
Proof.
  exact (KleeneAlgebra.star_congr e e' EQ).
Qed.

#[global]
Instance regex_star_compatWith_eqProp {Sigma : Type}
  : eqPropCompatible1 (@Re.Star Sigma).
Proof.
  exact regex_star_congr.
Qed.

#[global]
Instance in_regex_compatWith_eqProp {Sigma : Type} (cs : list Sigma)
  : isCompatibleWith_eqProp (Re.in_regex eq cs).
Proof.
  intros e IN e' EQ. now apply EQ.
Qed.

Corollary regex_star_null {Sigma : Type}
  : regex_equiv (Re.Star (@Re.Null Sigma)) Re.Empty.
Proof.
  exact (KleeneAlgebra.star_zero (A := regex Sigma)).
Qed.

Corollary regex_star_empty {Sigma : Type}
  : regex_equiv (Re.Star (@Re.Empty Sigma)) Re.Empty.
Proof.
  exact (KleeneAlgebra.star_one (A := regex Sigma)).
Qed.

Corollary regex_star_star {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Star (Re.Star e)) (Re.Star e).
Proof.
  exact (KleeneAlgebra.star_star e).
Qed.

Corollary regex_star_union_empty {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Star (Re.Union Re.Empty e)) (Re.Star e).
Proof.
  exact (KleeneAlgebra.star_plus_one e).
Qed.

Corollary regex_star_unfold {Sigma : Type} (e : regex Sigma)
  : regex_equiv (Re.Union Re.Empty (Re.Append e (Re.Star e))) (Re.Star e).
Proof.
  exact (KleeneAlgebra.unfold_l e).
Qed.

Definition empty_regex {Sigma : Type} : regex Sigma -> bool :=
  fix go (e : regex Sigma) {struct e} : bool :=
  match e with
  | Re.Null => true
  | Re.Empty => false
  | Re.Char _ => false
  | Re.Union e e' => go e && go e'
  | Re.Append e e' => go e || go e'
  | Re.Star _ => false
  end.

Lemma empty_regex_sound {Sigma : Type} (e : regex Sigma) (cs : list Sigma)
  (EMPTY : empty_regex e = true)
  : ~ Re.in_regex eq cs e.
Proof.
  intros IN. revert EMPTY. induction IN; intros EMPTY; simpl in EMPTY; try discriminate.
  - rewrite Bool.andb_true_iff in EMPTY. destruct EMPTY as [EMPTY EMPTY']. now apply IHIN.
  - rewrite Bool.andb_true_iff in EMPTY. destruct EMPTY as [EMPTY EMPTY']. now apply IHIN.
  - rewrite Bool.orb_true_iff in EMPTY. destruct EMPTY as [EMPTY | EMPTY]; [now apply IHIN | now apply IHIN0].
Qed.

Lemma empty_regex_false_witness {Sigma : Type} (e : regex Sigma)
  (NONEMPTY : empty_regex e = false)
  : exists cs : list Sigma, Re.in_regex eq cs e.
Proof.
  revert NONEMPTY. induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; intros NONEMPTY; simpl in NONEMPTY.
  - discriminate.
  - exists []. econs.
  - exists [c]. econs. reflexivity.
  - rewrite Bool.andb_false_iff in NONEMPTY. destruct NONEMPTY as [NONEMPTY | NONEMPTY].
    + obtain (cs & IN) with NONEMPTY by IH. exists cs. now apply Re.in_Union_l.
    + obtain (cs & IN) with NONEMPTY by IH'. exists cs. now apply Re.in_Union_r.
  - rewrite Bool.orb_false_iff in NONEMPTY. destruct NONEMPTY as [NONEMPTY NONEMPTY'].
    obtain (cs & IN) with NONEMPTY by IH. obtain (cs' & IN') with NONEMPTY' by IH'.
    exists (cs ++ cs'). now econs.
  - exists []. econs.
Qed.

Theorem empty_regex_spec {Sigma : Type} (e : regex Sigma)
  : empty_regex e = true <-> (forall cs : list Sigma, ~ Re.in_regex eq cs e).
Proof.
  split.
  - intros EMPTY cs. now apply empty_regex_sound.
  - intros EMPTY. destruct (empty_regex e) eqn: OBS; [reflexivity | ].
    obtain (cs & IN) with OBS by empty_regex_false_witness. exfalso. exact (EMPTY cs IN).
Qed.

(** Reduction preserves the language and never increases the constructor count.
    Union alternatives retain their first occurrence order. *)

Section REGEX_REDUCTION.

Context {Sigma : Type}.
Context {Sigma_hasEqDec : hasEqDec Sigma}.

Fixpoint _regex_list_weight (es : list (regex Sigma)) : nat :=
  match es with
  | [] => 0
  | e :: es' => regex_size e + 1 + _regex_list_weight es'
  end.

Corollary _regex_list_weight_app (es : list (regex Sigma)) (es' : list (regex Sigma))
  : _regex_list_weight (es ++ es') = _regex_list_weight es + _regex_list_weight es'.
Proof.
  induction es as [ | e es IH]; simpl; lia.
Qed.

Lemma _regex_list_weight_filter (f : regex Sigma -> bool) (es : list (regex Sigma))
  : _regex_list_weight (L.filter f es) <= _regex_list_weight es.
Proof.
  induction es as [ | e es IH]; simpl; [lia | ].
  destruct (f e); simpl; lia.
Qed.

Fixpoint _union_regex_parts (e : regex Sigma) : list (regex Sigma) :=
  match e with
  | Re.Union e e' => _union_regex_parts e ++ _union_regex_parts e'
  | _ => if empty_regex e then [] else [e]
  end.

Fixpoint _union_regex_list (es : list (regex Sigma)) : regex Sigma :=
  match es with
  | [] => Re.Null
  | e :: es' =>
    if L.null es' then e else Re.Union e (_union_regex_list es')
  end.

Lemma _regex_list_language_app (es : list (regex Sigma)) (es' : list (regex Sigma)) (cs : list Sigma)
  : (exists e, L.In e (es ++ es') /\ Re.in_regex eq cs e) <-> ((exists e, L.In e es /\ Re.in_regex eq cs e) \/ (exists e, L.In e es' /\ Re.in_regex eq cs e)).
Proof.
  split.
  - intros (e & IN & MATCH). rewrite L.in_app_iff in IN. destruct IN as [IN | IN].
    + left. now exists e.
    + right. now exists e.
  - intros [(e & IN & MATCH) | (e & IN & MATCH)].
    + exists e. split; [ | exact MATCH]. rewrite L.in_app_iff. now left.
    + exists e. split; [ | exact MATCH]. rewrite L.in_app_iff. now right.
Qed.

Lemma _regex_list_language_singleton (e : regex Sigma) (cs : list Sigma)
  : (exists e', L.In e' [e] /\ Re.in_regex eq cs e') <-> Re.in_regex eq cs e.
Proof.
  split.
  - intros (e' & [EQ | IN] & MATCH); [now subst e' | contradiction].
  - intros MATCH. exists e. split; [now left | exact MATCH].
Qed.

Lemma _union_regex_parts_spec (e : regex Sigma) (cs : list Sigma)
  : (exists e', L.In e' (_union_regex_parts e) /\ Re.in_regex eq cs e') <-> Re.in_regex eq cs e.
Proof.
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH].
  - simpl. rewrite in_regex_null. firstorder.
  - now rewrite <- _regex_list_language_singleton.
  - now rewrite <- _regex_list_language_singleton.
  - change ((exists e'', L.In e'' (_union_regex_parts e ++ _union_regex_parts e') /\ Re.in_regex eq cs e'') <-> Re.in_regex eq cs (Re.Union e e')).
    rewrite _regex_list_language_app, IH, IH', in_regex_union. reflexivity.
  - change ((exists e'', L.In e'' (if empty_regex (Re.Append e e') then [] else [Re.Append e e']) /\ Re.in_regex eq cs e'') <-> Re.in_regex eq cs (Re.Append e e')).
    destruct (empty_regex (Re.Append e e')) eqn: EMPTY; simpl.
    + split.
      * intros (e'' & IN & MATCH). contradiction.
      * intros MATCH. exfalso. eapply empty_regex_sound; eassumption.
    + now rewrite <- _regex_list_language_singleton.
  - now rewrite <- _regex_list_language_singleton.
Qed.

Lemma _union_regex_list_spec (es : list (regex Sigma)) (cs : list Sigma)
  : Re.in_regex eq cs (_union_regex_list es) <-> (exists e, L.In e es /\ Re.in_regex eq cs e).
Proof.
  induction es as [ | e es IH].
  - simpl. rewrite in_regex_null. firstorder.
  - destruct es as [ | e' es].
    + symmetry. now rewrite <- _regex_list_language_singleton.
    + change (Re.in_regex eq cs (Re.Union e (_union_regex_list (e' :: es))) <-> (exists e'', (e = e'' \/ L.In e'' (e' :: es)) /\ Re.in_regex eq cs e'')).
      rewrite in_regex_union, IH. split.
      * intros [MATCH | (e'' & IN & MATCH)].
        { exists e. split; [now left | exact MATCH]. }
        { exists e''. split; [now right | exact MATCH]. }
      * intros (e'' & [EQ | IN] & MATCH).
        { subst e''. now left. }
        { right. now exists e''. }
Qed.

Lemma _union_regex_parts_weight (e : regex Sigma)
  : _regex_list_weight (_union_regex_parts e) <= regex_size e + 1.
Proof.
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; simpl; try lia.
  - rewrite _regex_list_weight_app. lia.
  - destruct (empty_regex e || empty_regex e'); simpl; lia.
Qed.

Lemma _union_regex_list_weight (e : regex Sigma) (es : list (regex Sigma))
  : regex_size (_union_regex_list (e :: es)) + 1 = _regex_list_weight (e :: es).
Proof.
  revert e. induction es as [ | e' es IH]; intros e; simpl; [lia | ].
  pose proof (IH e') as WEIGHT. simpl in WEIGHT. lia.
Qed.

Lemma _union_regex_list_size (es : list (regex Sigma)) (n : nat)
  (BOUND : _regex_list_weight es <= n + 1)
  (POSITIVE : 0 < n)
  : regex_size (_union_regex_list es) <= n.
Proof.
  destruct es as [ | e es].
  - simpl. lia.
  - pose proof (_union_regex_list_weight e es) as WEIGHT. lia.
Qed.

Fixpoint _regex_distinct (es : list (regex Sigma)) (seen : list (regex Sigma)) : list (regex Sigma) :=
  match es with
  | [] => []
  | e :: es' =>
    if L.in_dec regex_hasEqDec e seen then
      _regex_distinct es' seen
    else
      e :: _regex_distinct es' (e :: seen)
  end.

Lemma _regex_distinct_spec (es : list (regex Sigma)) (seen : list (regex Sigma)) (e : regex Sigma)
  : L.In e (_regex_distinct es seen) <-> (L.In e es /\ ~ L.In e seen).
Proof.
  revert seen. induction es as [ | e' es IH]; intros seen; simpl; [tauto | ].
  destruct (L.in_dec regex_hasEqDec e' seen) as [IN | NOT_IN]; simpl; rewrite IH; simpl.
  - split.
    + intros [MEMBER FRESH]. split; [now right | exact FRESH].
    + intros [[EQ | MEMBER] FRESH].
      * subst e. contradiction.
      * now split.
  - split.
    + intros [EQ | [MEMBER FRESH]].
      * subst e. split; [now left | exact NOT_IN].
      * split; [now right | ]. intros MEMBER'. apply FRESH. now right.
    + intros [[EQ | MEMBER] FRESH]; [now left | ].
      destruct (regex_hasEqDec e' e) as [EQ | NE]; [now left | ].
      right. split; [exact MEMBER | ]. intros [EQ | MEMBER']; contradiction.
Qed.

Lemma _regex_distinct_weight (es : list (regex Sigma)) (seen : list (regex Sigma))
  : _regex_list_weight (_regex_distinct es seen) <= _regex_list_weight es.
Proof.
  revert seen. induction es as [ | e es IH]; intros seen; simpl; [lia | ].
  destruct (L.in_dec regex_hasEqDec e seen); simpl.
  - pose proof (IH seen) as BOUND. lia.
  - pose proof (IH (e :: seen)) as BOUND. lia.
Qed.

Definition _regex_not_empty (e : regex Sigma) : bool :=
  match e with
  | Re.Empty => false
  | _ => true
  end.

Corollary _regex_not_empty_false (e : regex Sigma)
  : _regex_not_empty e = false <-> e = Re.Empty.
Proof.
  destruct e; simpl; intuition discriminate.
Qed.

Definition _union_regex_trim (es : list (regex Sigma)) : list (regex Sigma) :=
  let es' := L.filter _regex_not_empty es in
  if L.existsb nullable_regex es' then es' else es.

Lemma _union_regex_trim_spec (es : list (regex Sigma)) (cs : list Sigma)
  : (exists e, L.In e (_union_regex_trim es) /\ Re.in_regex eq cs e) <-> (exists e, L.In e es /\ Re.in_regex eq cs e).
Proof.
  unfold _union_regex_trim. destruct (L.existsb nullable_regex (L.filter _regex_not_empty es)) eqn: NULLABLE; [ | reflexivity].
  rewrite L.existsb_exists in NULLABLE. destruct NULLABLE as (e' & MEMBER & NULLABLE).
  rewrite nullable_regex_spec in NULLABLE. split.
  - intros (e & IN & MATCH). rewrite L.filter_In in IN. destruct IN as [IN KEEP]. now exists e.
  - intros (e & IN & MATCH). destruct (_regex_not_empty e) eqn: KEEP.
    + exists e. split; [ | exact MATCH]. rewrite L.filter_In. now split.
    + rewrite _regex_not_empty_false in KEEP. subst e. rewrite in_regex_empty in MATCH. subst cs. now exists e'.
Qed.

Corollary _union_regex_trim_weight (es : list (regex Sigma))
  : _regex_list_weight (_union_regex_trim es) <= _regex_list_weight es.
Proof.
  unfold _union_regex_trim. destruct (L.existsb nullable_regex (L.filter _regex_not_empty es)); [apply _regex_list_weight_filter | lia].
Qed.

Definition union_regex (e : regex Sigma) (e' : regex Sigma) : regex Sigma :=
  _union_regex_list (_union_regex_trim (_regex_distinct (_union_regex_parts e ++ _union_regex_parts e') [])).

Lemma union_regex_spec (e : regex Sigma) (e' : regex Sigma)
  : regex_equiv (union_regex e e') (Re.Union e e').
Proof.
  intros cs. unfold union_regex. rewrite _union_regex_list_spec, _union_regex_trim_spec.
  setoid_rewrite _regex_distinct_spec. simpl.
  rewrite in_regex_union, <- _union_regex_parts_spec with (e := e), <- _union_regex_parts_spec with (e := e').
  rewrite <- _regex_list_language_app. firstorder.
Qed.

Lemma union_regex_size (e : regex Sigma) (e' : regex Sigma)
  : regex_size (union_regex e e') <= regex_size (Re.Union e e').
Proof.
  unfold union_regex. apply _union_regex_list_size.
  - pose proof (_union_regex_trim_weight (_regex_distinct (_union_regex_parts e ++ _union_regex_parts e') [])) as TRIM.
    pose proof (_regex_distinct_weight (_union_regex_parts e ++ _union_regex_parts e') []) as DISTINCT.
    pose proof (_union_regex_parts_weight e) as PARTS.
    pose proof (_union_regex_parts_weight e') as PARTS'.
    rewrite _regex_list_weight_app in DISTINCT. simpl. lia.
  - simpl. lia.
Qed.

Fixpoint _append_regex_parts (e : regex Sigma) : list (regex Sigma) :=
  match e with
  | Re.Empty => []
  | Re.Append e e' => _append_regex_parts e ++ _append_regex_parts e'
  | _ => [e]
  end.

Fixpoint _append_regex_list (es : list (regex Sigma)) : regex Sigma :=
  match es with
  | [] => Re.Empty
  | e :: es' =>
    if L.null es' then e else Re.Append e (_append_regex_list es')
  end.

Lemma _append_regex_list_cons (e : regex Sigma) (es : list (regex Sigma))
  : regex_equiv (_append_regex_list (e :: es)) (Re.Append e (_append_regex_list es)).
Proof.
  destruct es as [ | e' es]; simpl.
  - symmetry. now rewrite regex_append_empty_r.
  - reflexivity.
Qed.

Lemma _append_regex_list_app (es : list (regex Sigma)) (es' : list (regex Sigma))
  : regex_equiv (_append_regex_list (es ++ es')) (Re.Append (_append_regex_list es) (_append_regex_list es')).
Proof.
  induction es as [ | e es IH].
  - simpl. symmetry. now rewrite regex_append_empty_l.
  - cbn [L.app]. now rewrite !_append_regex_list_cons, IH, regex_append_assoc.
Qed.

Lemma _append_regex_parts_spec (e : regex Sigma)
  : regex_equiv (_append_regex_list (_append_regex_parts e)) e.
Proof.
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; simpl; try reflexivity.
  now rewrite _append_regex_list_app, IH, IH'.
Qed.

Lemma _append_regex_parts_weight (e : regex Sigma)
  : _regex_list_weight (_append_regex_parts e) <= regex_size e + 1.
Proof.
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; simpl; try lia.
  rewrite _regex_list_weight_app. lia.
Qed.

Lemma _append_regex_list_weight (e : regex Sigma) (es : list (regex Sigma))
  : regex_size (_append_regex_list (e :: es)) + 1 = _regex_list_weight (e :: es).
Proof.
  revert e. induction es as [ | e' es IH]; intros e; simpl; [lia | ].
  pose proof (IH e') as WEIGHT. simpl in WEIGHT. lia.
Qed.

Definition append_regex (e : regex Sigma) (e' : regex Sigma) : regex Sigma :=
  if empty_regex e || empty_regex e' then
    Re.Null
  else
    _append_regex_list (_append_regex_parts e ++ _append_regex_parts e').

Lemma append_regex_spec (e : regex Sigma) (e' : regex Sigma)
  : regex_equiv (append_regex e e') (Re.Append e e').
Proof.
  unfold append_regex. destruct (empty_regex e || empty_regex e') eqn: EMPTY.
  - intros cs. rewrite in_regex_null. split; [contradiction | ].
    intros MATCH. eapply empty_regex_sound with (e := Re.Append e e'); [exact EMPTY | exact MATCH].
  - now rewrite _append_regex_list_app, !_append_regex_parts_spec.
Qed.

Lemma append_regex_size (e : regex Sigma) (e' : regex Sigma)
  : regex_size (append_regex e e') <= regex_size (Re.Append e e').
Proof.
  unfold append_regex. destruct (empty_regex e || empty_regex e').
  - simpl. lia.
  - pose proof (_append_regex_parts_weight e) as PARTS.
    pose proof (_append_regex_parts_weight e') as PARTS'.
    assert (BOUND : _regex_list_weight (_append_regex_parts e ++ _append_regex_parts e') <= regex_size (Re.Append e e') + 1).
    { rewrite _regex_list_weight_app. simpl. lia. }
    destruct (_append_regex_parts e ++ _append_regex_parts e') as [ | e'' es].
    + simpl. lia.
    + pose proof (_append_regex_list_weight e'' es) as WEIGHT. lia.
Qed.

Lemma _union_regex_drop_empty (es : list (regex Sigma))
  : regex_equiv (Re.Union Re.Empty (_union_regex_list (L.filter _regex_not_empty es))) (Re.Union Re.Empty (_union_regex_list es)).
Proof.
  intros cs. rewrite !in_regex_union, !in_regex_empty, !_union_regex_list_spec. split.
  - intros [EQ | (e & IN & MATCH)]; [now left | ].
    right. rewrite L.filter_In in IN. destruct IN as [IN KEEP]. now exists e.
  - intros [EQ | (e & IN & MATCH)]; [now left | ].
    destruct (_regex_not_empty e) eqn: KEEP.
    + right. exists e. split; [ | exact MATCH]. rewrite L.filter_In. now split.
    + rewrite _regex_not_empty_false in KEEP. subst e. left. now rewrite in_regex_empty in MATCH.
Qed.

Definition _star_regex_body (e : regex Sigma) : regex Sigma :=
  _union_regex_list (L.filter _regex_not_empty (_union_regex_parts e)).

Lemma _star_regex_body_spec (e : regex Sigma)
  : regex_equiv (Re.Union Re.Empty (_star_regex_body e)) (Re.Union Re.Empty e).
Proof.
  unfold _star_regex_body. transitivity (Re.Union Re.Empty (_union_regex_list (_union_regex_parts e))).
  - now rewrite _union_regex_drop_empty.
  - apply regex_union_congr; [reflexivity | ]. intros cs. rewrite _union_regex_list_spec, _union_regex_parts_spec. reflexivity.
Qed.

Lemma _star_regex_body_size (e : regex Sigma)
  : regex_size (_star_regex_body e) <= regex_size e.
Proof.
  unfold _star_regex_body. apply _union_regex_list_size.
  - pose proof (_regex_list_weight_filter _regex_not_empty (_union_regex_parts e)) as FILTER.
    pose proof (_union_regex_parts_weight e) as PARTS. lia.
  - apply regex_size_positive.
Qed.

Definition _star_regex_finish (e : regex Sigma) : regex Sigma :=
  match e with
  | Re.Null => Re.Empty
  | Re.Empty => Re.Empty
  | Re.Star e' => Re.Star e'
  | _ => Re.Star e
  end.

Lemma _star_regex_finish_spec (e : regex Sigma)
  : regex_equiv (_star_regex_finish e) (Re.Star e).
Proof.
  destruct e; simpl; try reflexivity; symmetry.
  - now rewrite <- regex_star_null.
  - now rewrite regex_star_empty.
  - now rewrite regex_star_star.
Qed.

Corollary _star_regex_finish_size (e : regex Sigma)
  : regex_size (_star_regex_finish e) <= S (regex_size e).
Proof.
  destruct e; simpl; lia.
Qed.

Definition star_regex (e : regex Sigma) : regex Sigma :=
  _star_regex_finish (_star_regex_body e).

Lemma star_regex_spec (e : regex Sigma)
  : regex_equiv (star_regex e) (Re.Star e).
Proof.
  unfold star_regex. rewrite _star_regex_finish_spec.
  rewrite <- regex_star_union_empty with (e := _star_regex_body e).
  now rewrite _star_regex_body_spec, regex_star_union_empty.
Qed.

Lemma star_regex_size (e : regex Sigma)
  : regex_size (star_regex e) <= regex_size (Re.Star e).
Proof.
  unfold star_regex. pose proof (_star_regex_finish_size (_star_regex_body e)) as FINISH.
  pose proof (_star_regex_body_size e) as BODY. simpl. lia.
Qed.

Fixpoint reduce_regex (e : regex Sigma) : regex Sigma :=
  match e with
  | Re.Null => Re.Null
  | Re.Empty => Re.Empty
  | Re.Char c => Re.Char c
  | Re.Union e e' => union_regex (reduce_regex e) (reduce_regex e')
  | Re.Append e e' => append_regex (reduce_regex e) (reduce_regex e')
  | Re.Star e => star_regex (reduce_regex e)
  end.

Theorem reduce_regex_spec (e : regex Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (reduce_regex e) <-> Re.in_regex eq cs e.
Proof.
  revert cs. change (regex_equiv (reduce_regex e) e).
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; try reflexivity.
  - simpl. now rewrite union_regex_spec, IH, IH'.
  - simpl. now rewrite append_regex_spec, IH, IH'.
  - simpl. now rewrite star_regex_spec, IH.
Qed.

Theorem reduce_regex_size (e : regex Sigma)
  : regex_size (reduce_regex e) <= regex_size e.
Proof.
  induction e as [ | | c | e IH e' IH' | e IH e' IH' | e IH]; simpl; try lia.
  - pose proof (union_regex_size (reduce_regex e) (reduce_regex e')) as SIZE. simpl in SIZE. lia.
  - pose proof (append_regex_size (reduce_regex e) (reduce_regex e')) as SIZE. simpl in SIZE. lia.
  - pose proof (star_regex_size (reduce_regex e)) as SIZE. simpl in SIZE. lia.
Qed.

End REGEX_REDUCTION.

Module XRe.

#[universes(template)]
Inductive t {Sigma : Type} : Type :=
  | Null
  | Empty
  | Char (c : Sigma)
  | Union (e : t) (e' : t)
  | Append (e : t) (e' : t)
  | Star (e : t)
  | Class (p : Sigma -> bool)
  | And (e : t) (e' : t)
  | Not (e : t).

#[global] Arguments t : clear implicits.

Section LANGUAGE.

Context {Sigma : Type}.

Fixpoint matches (e : t Sigma) (cs : list Sigma) {struct e} : Prop :=
  match e with
  | Null => False
  | Empty => cs = []
  | Char c => cs = [c]
  | Union e' e'' => matches e' cs \/ matches e'' cs
  | Append e' e'' => exists xs, exists ys, cs = xs ++ ys /\ matches e' xs /\ matches e'' ys
  | Star e' => exists xss, cs = L.concat xss /\ L.Forall (matches e') xss
  | Class p => exists c, cs = [c] /\ p c = true
  | And e' e'' => matches e' cs /\ matches e'' cs
  | Not e' => ~ matches e' cs
  end.

Definition chars (xs : list Sigma) : regex Sigma :=
  L.fold_right Re.Union Re.Null (L.map Re.Char xs).

Lemma chars_spec (xs : list Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (chars xs) <-> (exists c, cs = [c] /\ L.In c xs).
Proof.
  induction xs as [ | c xs IH].
  - rewrite in_regex_null. split; [contradiction | intros (c & _ & [])].
  - change (Re.in_regex eq cs (Re.Union (Re.Char c) (chars xs)) <-> (exists c', cs = [c'] /\ L.In c' (c :: xs))).
    rewrite in_regex_union, in_regex_char, IH. split.
    + intros [-> | (c' & -> & IN)].
      * exists c. now split; [ | left].
      * exists c'. now split; [ | right].
    + intros (c' & -> & [-> | IN]); [now left | ]. right. now exists c'.
Qed.

End LANGUAGE.

End XRe.
