Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.Control.Worklist.

#[local] Infix "\in" := E.In : type_scope.
#[local] Notation "xs ∈* X" := (L.Forall (fun x => L.In x X) xs) : type_scope.
#[local] Notation "x ∈ xs" := (L.In x xs) : list_scope.
#[local] Notation "x ∉ xs" := (~ L.In x xs) : list_scope.

Module CFG.

Variant assoc : Set :=
  | LeftAssoc
  | RightAssoc
  | NonAssoc.

#[universes(template), projections(primitive)]
Class t `{N : Type} `{T : Type} (V := (N + T)%type) (P := (N * list V)%type) : Type :=
  mk
  { nonterminal_symbols : list N
  ; terminal_symbols : list T
  ; production_rules : list P
  ; start_symbol : N
  ; terminal_priority : T -> option (nat * assoc)
  ; production_priority : P -> option nat
  } as G.

End CFG.

Module FactsAboutCFG.

Section RAWDATATYPES_for_PGS.

#[universes(template)]
Inductive N_aug {N : Type} : Type :=
  | start_symbol'
  | of_N (A : N).

#[universes(template)]
Inductive T_aug {T : Type} : Type :=
  | EOF
  | of_T (t : T).

Definition V `{G : CFG.t} : Type :=
  N + T.

Definition P `{G : CFG.t} : Type :=
  N * list V.

Definition nonterminal_symbols `(G : CFG.t) : fin_ensemble N :=
  G.(CFG.nonterminal_symbols).

Definition terminal_symbols `(G : CFG.t) : fin_ensemble T :=
  G.(CFG.terminal_symbols).

Definition production_rules `(G : CFG.t) : fin_ensemble P :=
  G.(CFG.production_rules).

Context `(G : CFG.t).

#[local] Abbreviation N' := (@N_aug N).
#[local] Abbreviation T' := (@T_aug T).

Definition of_V (X : V) : N' + T' :=
  match X with
  | inl A => inl (of_N A)
  | inr t => inr (of_T t)
  end.

Fixpoint to_word (alpha : list (N' + T')) : option (list V) :=
  match alpha with
  | [] => Some []
  | inl (of_N A) :: alpha' => option_map (cons (inl A)) (to_word alpha')
  | inr (of_T t) :: alpha' => option_map (cons (inr t)) (to_word alpha')
  | _ :: _ => None
  end.

#[local]
Instance G_aug : CFG.t (N := N') (T := T') :=
  { CFG.nonterminal_symbols := start_symbol' :: map of_N G.(CFG.nonterminal_symbols)
  ; CFG.terminal_symbols := EOF :: map of_T G.(CFG.terminal_symbols)
  ; CFG.production_rules := (start_symbol', [inl (of_N G.(CFG.start_symbol)); inr EOF]) :: map (fun '(A, w) => (of_N A, map of_V w)) G.(CFG.production_rules)
  ; CFG.start_symbol := start_symbol'
  ; CFG.terminal_priority (t : T') :=
    match t with
    | EOF => None
    | of_T t' => G.(CFG.terminal_priority) t'
    end
  ; CFG.production_priority (rho : N' * list (N' + T')) :=
    match fst rho with
    | start_symbol' => None
    | of_N A => maybe None (fun w => G.(CFG.production_priority) (A, w)) (to_word (snd rho))
    end
  }.

#[local] Abbreviation V' := (V (G := G_aug)).
#[local] Abbreviation P' := (P (G := G_aug)).

Class ToSententialForm (sigma : Type) : Type :=
  word : sigma -> list V'.

#[local] Notation "↑ w" := (word w).

#[global]
Instance ToSententialForm_list (sigma : Type) (sigma_word : ToSententialForm sigma) : ToSententialForm (list sigma) :=
  fun w : list sigma => w >>= sigma_word.

#[global]
Instance ToSententialForm_sum (sigma : Type) (sigma' : Type) (sigma_word : ToSententialForm sigma) (sigma'_word : ToSententialForm sigma') : ToSententialForm (sigma + sigma') :=
  either sigma_word sigma'_word.

#[global]
Instance ToSententialForm_N' : ToSententialForm N' :=
  fun A : N' => [inl A].

#[global]
Instance ToSententialForm_T' : ToSententialForm T' :=
  fun t : T' => [inr t].

#[global]
Instance ToSententialForm_N : ToSententialForm N :=
  fun A : N => ToSententialForm_N' (of_N A).

#[global]
Instance ToSententialForm_T : ToSententialForm T :=
  fun t : T => ToSententialForm_T' (of_T t).

#[projections(primitive)]
Record RawLR0item : Type :=
  mkRawLR0item
  { itemLhs : N'
  ; itemLeft : list V'
  ; itemRight : list V'
  } as I.

Inductive raw_parse_tree : Type :=
  | PtLeaf (t : T')
  | PtNode (A : N') (taus : list raw_parse_tree).

Definition raw_parse_forest : Type :=
  list raw_parse_tree.

Class Yieldable (Y : Type) : Type :=
  yield : Y -> list T'.

#[global]
Instance raw_parse_tree_Yieldable : Yieldable raw_parse_tree :=
  fix yield (tau : raw_parse_tree) {struct tau} : list T' :=
  match tau with
  | PtLeaf t => [t]
  | PtNode A taus => B.list_isMonad.(bind) taus yield
  end.

#[global]
Instance raw_parse_forest_Yieldable : Yieldable raw_parse_forest :=
  fun taus => B.list_isMonad.(bind) taus yield.

End RAWDATATYPES_for_PGS.

#[global] Arguments N_aug : clear implicits.
#[global] Arguments T_aug : clear implicits.
#[global] Arguments CFG.t : clear implicits.
#[global] Arguments raw_parse_tree : clear implicits.
#[global] Arguments raw_parse_forest : clear implicits.
#[global] Arguments word {N} {T} {G} {sigma} {ToSententialForm} _.

#[local] Notation "↑ w" := (word w).

Section ORDER.

Context {N : Type} {T : Type} {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Definition N_aug_code (A : N_aug N) : unit + N :=
  match A with
  | start_symbol' => inl tt
  | of_N A' => inr A'
  end.

Lemma N_aug_code_inj (A : N_aug N) (A' : N_aug N)
  (EQ : N_aug_code A = N_aug_code A')
  : A = A'.
Proof.
  destruct A as [ | B], A' as [ | B']; simpl in EQ.
  - reflexivity.
  - discriminate.
  - discriminate.
  - congruence.
Qed.

#[global]
Instance N_aug_isPoset : isPoset (N_aug N) :=
  mkPoset_inj (HsOrd_sum HsOrd_unit HsOrd_N) N_aug_code N_aug_code_inj.

#[global]
Instance HsOrd_N_aug : HsOrd (N_aug N) (POSET := N_aug_isPoset) :=
  mkHsOrd_inj (HsOrd_sum HsOrd_unit HsOrd_N) N_aug_code N_aug_code_inj.

Definition T_aug_code (t : T_aug T) : unit + T :=
  match t with
  | EOF => inl tt
  | of_T t' => inr t'
  end.

Lemma T_aug_code_inj (t : T_aug T) (t' : T_aug T)
  (EQ : T_aug_code t = T_aug_code t')
  : t = t'.
Proof.
  destruct t as [ | t0], t' as [ | t0']; simpl in EQ.
  - reflexivity.
  - discriminate.
  - discriminate.
  - congruence.
Qed.

#[global]
Instance T_aug_isPoset : isPoset (T_aug T) :=
  mkPoset_inj (HsOrd_sum HsOrd_unit HsOrd_T) T_aug_code T_aug_code_inj.

#[global]
Instance HsOrd_T_aug : HsOrd (T_aug T) (POSET := T_aug_isPoset) :=
  mkHsOrd_inj (HsOrd_sum HsOrd_unit HsOrd_T) T_aug_code T_aug_code_inj.

Theorem symbol_order_spec
  : (forall A : N, compare start_symbol' (of_N A) = Lt) /\ (forall t : T, compare EOF (of_T t) = Lt) /\ (forall A : N_aug N, forall t : T_aug T, compare (inl A) (inr t) = Lt) /\ (forall A : N, forall A' : N, compare (of_N A) (of_N A') = compare A A') /\ (forall t : T, forall t' : T, compare (of_T t) (of_T t') = compare t t').
Proof.
  splits.
  - intros A. reflexivity.
  - intros t. reflexivity.
  - intros A t. reflexivity.
  - intros A A'. reflexivity.
  - intros t t'. reflexivity.
Qed.

End ORDER.

#[global] Arguments itemLhs {N} {T} {G} _.
#[global] Arguments itemLeft {N} {T} {G} _.
#[global] Arguments itemRight {N} {T} {G} _.
#[global] Arguments mkRawLR0item {N} {T} {G} _ _ _.

Section GRAMMAR.

Context `(G : CFG.t).

Definition vocabulary : fin_ensemble V :=
  map inl (nonterminal_symbols G) ++ map inr (terminal_symbols G).

Lemma in_vocabulary_iff (X : V)
  : L.In X vocabulary <-> either (fun A => L.In A (nonterminal_symbols G)) (fun t => L.In t (terminal_symbols G)) X.
Proof.
  unfold vocabulary. rewrite L.in_app_iff, !L.in_map_iff. destruct X as [A | t]; simpl either.
  - split.
    + i; des; congruence.
    + i. left. eauto.
  - split.
    + i; des; congruence.
    + i. right. eauto.
Qed.

Variant isCFG : Prop :=
  | isCFG_intro
    (START : L.In G.(CFG.start_symbol) (nonterminal_symbols G))
    (RULES : forall A : N, forall omega : list V, L.In (A, omega) (production_rules G) -> L.In A (nonterminal_symbols G) /\ omega ∈* vocabulary)
    : isCFG.

Lemma to_word_of_V (w : list V)
  : to_word G (map (of_V G) w) = Some w.
Proof.
  induction w as [ | [A | t] w IH]; simpl.
  - reflexivity.
  - now rewrite IH.
  - now rewrite IH.
Qed.

Corollary terminal_priority_of_T (t : T)
  : (G_aug G).(CFG.terminal_priority) (of_T t) = G.(CFG.terminal_priority) t.
Proof.
  reflexivity.
Qed.

Lemma production_priority_of_N (A : N) (w : list V)
  : (G_aug G).(CFG.production_priority) (of_N A, map (of_V G) w) = G.(CFG.production_priority) (A, w).
Proof.
  simpl.
  now rewrite to_word_of_V.
Qed.

End GRAMMAR.

Section DERIVATION.

Context `(G : CFG.t).

#[local] Abbreviation N' := (N_aug N).
#[local] Abbreviation T' := (T_aug T).
#[local] Abbreviation V' := (V (G := G_aug G)).

Lemma word_app {sigma : Type} {sigma_word : ToSententialForm G sigma} (w : list sigma) (w' : list sigma)
  : ↑(w ++ w') = ↑w ++ ↑w'.
Proof.
  induction w as [ | x w IH].
  - reflexivity.
  - change (↑x ++ ↑(w ++ w') = (↑x ++ ↑w) ++ ↑w'). now rewrite IH, app_assoc.
Qed.

Lemma word_terminal_string (z : list T')
  : ↑z = map inr z.
Proof.
  induction z as [ | t z IH].
  - reflexivity.
  - change (↑t ++ ↑z = inr t :: map inr z). now rewrite IH.
Qed.

Lemma word_terminal_string_eq_app (z : list T') (alpha : list V') (beta : list V')
  (EQ : ↑z = alpha ++ beta)
  : exists z1 : list T', exists z2 : list T', z = z1 ++ z2 /\ ↑z1 = alpha /\ ↑z2 = beta.
Proof.
  rewrite word_terminal_string in EQ. obtain (z1 & z2 & EQ' & EQ1 & EQ2) with EQ by L.map_eq_app.
  exists z1, z2. rewrite !word_terminal_string. splits; eauto.
Qed.

Lemma word_terminal_string_inj (z : list T') (z' : list T')
  (EQ : ↑z = ↑z')
  : z = z'.
Proof.
  rewrite !word_terminal_string in EQ.
  now obtain ? with EQ by L.list_map_inj.
Qed.

Lemma word_source_sentential_form (alpha : list V)
  : ↑alpha = map (of_V G) alpha.
Proof.
  induction alpha as [ | [A | t] alpha IH].
  - reflexivity.
  - change (↑A ++ ↑alpha = of_V G (inl A) :: map (of_V G) alpha). now rewrite IH.
  - change (↑t ++ ↑alpha = of_V G (inr t) :: map (of_V G) alpha). now rewrite IH.
Qed.

Lemma word_source_terminal_string (z : list T)
  : ↑z = ↑(map of_T z).
Proof.
  induction z as [ | t z IH].
  - reflexivity.
  - change (↑t ++ ↑z = ↑(of_T t) ++ ↑(map of_T z)). now rewrite IH.
Qed.

Lemma terminal_string_in_vocabulary (z : list T')
  (H_z : z ∈* terminal_symbols (G_aug G))
  : ↑z ∈* vocabulary (G_aug G).
Proof.
  rewrite word_terminal_string, L.Forall_map. rewrite L.Forall_forall in *.
  intros t IN. rewrite in_vocabulary_iff. exact (H_z t IN).
Qed.

Lemma in_vocabulary_G_aug_iff (X' : V')
  : L.In X' (vocabulary (G_aug G)) <-> (X' = inl start_symbol' \/ X' = inr EOF \/ (exists X : V, ↑X = [X'] /\ L.In X (vocabulary G))).
Proof.
  rewrite in_vocabulary_iff. destruct X' as [A' | t']; simpl; rewrite L.in_map_iff; split.
  - intros [EQ | (A & EQ & IN)]; subst A'; eauto.
    right. right. exists (inl A). rewrite in_vocabulary_iff. eauto.
  - intros [EQ | [EQ | ([A | t] & EQ & IN)]]; simpl in EQ; inv EQ; eauto.
    rewrite in_vocabulary_iff in IN. eauto.
  - intros [EQ | (t & EQ & IN)]; subst t'; eauto.
    right. right. exists (inr t). rewrite in_vocabulary_iff. eauto.
  - intros [EQ | [EQ | ([A | t] & EQ & IN)]]; simpl in EQ; inv EQ; eauto.
    rewrite in_vocabulary_iff in IN. eauto.
Qed.

Lemma source_sentential_form_in_vocabulary (alpha : list V)
  (H_alpha : alpha ∈* vocabulary G)
  : ↑alpha ∈* vocabulary (G_aug G).
Proof.
  rewrite word_source_sentential_form, L.Forall_map. rewrite L.Forall_forall in *.
  intros X IN. cbv beta. rewrite in_vocabulary_G_aug_iff. right. right. exists X. split; eauto.
  now destruct X.
Qed.

Lemma fresh_sentential_form_is_source (alpha' : list V')
  (H_alpha' : alpha' ∈* vocabulary (G_aug G))
  (FRESH : ~ L.In (inl start_symbol') alpha')
  (FRESH' : ~ L.In (inr EOF) alpha')
  : exists alpha : list V, ↑alpha = alpha' /\ alpha ∈* vocabulary G.
Proof.
  induction H_alpha' as [ | X' alpha' H_X' H_alpha' IH].
  - exists []. split; eauto.
  - rewrite in_vocabulary_G_aug_iff in H_X'. destruct H_X' as [EQ | [EQ | (X & EQ & H_X)]].
    + contradiction FRESH. now left.
    + contradiction FRESH'. now left.
    + assert (FRESH1 : ~ L.In (inl start_symbol') alpha') by now intros IN; eapply FRESH; right.
      assert (FRESH1' : ~ L.In (inr EOF) alpha') by now intros IN; eapply FRESH'; right.
      obtain (alpha & EQ' & H_alpha) with FRESH1 FRESH1' by IH.
      exists (X :: alpha). split; eauto.
      change (↑X ++ ↑alpha = X' :: alpha'). now rewrite EQ, EQ'.
Qed.

Lemma G_aug_isCFG
  (H_G : isCFG G)
  : isCFG (G_aug G).
Proof.
  destruct H_G as [START RULES]. split.
  - now left.
  - intros A' omega' [EQ | H_rho].
    + inv EQ. split; [now left | ]. rewrite !L.Forall_cons_iff, !in_vocabulary_G_aug_iff. splits; eauto.
      right. right. exists (inl G.(CFG.start_symbol)). rewrite in_vocabulary_iff. eauto.
    + rewrite L.in_map_iff in H_rho. destruct H_rho as ([A omega] & EQ & H_rho). simpl in EQ. inv EQ.
      obtain [H_A H_omega] with H_rho by RULES. split.
      * right. now eapply L.in_map.
      * rewrite <- word_source_sentential_form. now eapply source_sentential_form_in_vocabulary.
Qed.

Variant derive : list V' -> list V' -> Prop :=
  | derive_intro (alpha : list V') (beta : list V') (A : N') (omega : list V')
    (H_alpha : alpha ∈* vocabulary (G_aug G))
    (H_beta : beta ∈* vocabulary (G_aug G))
    (H_rho : L.In (A, omega) (production_rules (G_aug G)))
    : derive (alpha ++ ↑A ++ beta) (alpha ++ omega ++ beta).

Variant rm_derive : list V' -> list V' -> Prop :=
  | rm_derive_intro (alpha : list V') (z : list T') (A : N') (omega : list V')
    (H_alpha : alpha ∈* vocabulary (G_aug G))
    (H_z : z ∈* terminal_symbols (G_aug G))
    (H_rho : L.In (A, omega) (production_rules (G_aug G)))
    : rm_derive (alpha ++ ↑A ++ ↑z) (alpha ++ omega ++ ↑z).

Variant source_derive : list V' -> list V' -> Prop :=
  | source_derive_intro (alpha : list V) (beta : list V) (A : N) (omega : list V)
    (H_alpha : alpha ∈* vocabulary G)
    (H_beta : beta ∈* vocabulary G)
    (H_rho : L.In (A, omega) (production_rules G))
    : source_derive (↑alpha ++ ↑A ++ ↑beta) (↑alpha ++ ↑omega ++ ↑beta).

#[local] Notation "gamma ⇒ gamma'" := (derive gamma gamma') : type_scope.
#[local] Notation "gamma ⇒* gamma'" := (rtc derive gamma gamma') : type_scope.
#[local] Notation "gamma ⇒^[ n ] gamma'" := (rtcn derive n gamma gamma') : type_scope.
#[local] Notation "gamma ⇒rm gamma'" := (rm_derive gamma gamma') : type_scope.
#[local] Notation "gamma ⇒rm* gamma'" := (rtc rm_derive gamma gamma') : type_scope.

Definition language : ensemble (list T) :=
  { z : list T | z ∈* terminal_symbols G /\ rtc source_derive (↑G.(CFG.start_symbol)) (↑z) }%function.

Lemma derive_singleton_iff (A : N') (omega : list V')
  : ↑A ⇒ omega <-> L.In (A, omega) (production_rules (G_aug G)).
Proof.
  split.
  - intros STEP. remember (↑A) as gamma eqn: EQ. destruct STEP as [alpha beta B omega' H_alpha H_beta H_rho].
    destruct alpha as [ | X alpha]; simpl in EQ; inv EQ.
    + simpl. now rewrite app_nil_r.
    + destruct alpha; discriminate.
  - intros H_rho. pose proof (derive_intro [] [] _ _ (L.Forall_nil _) (L.Forall_nil _) H_rho) as STEP.
    simpl in STEP. now rewrite app_nil_r in STEP.
Qed.

Lemma terminal_string_is_normal (z : list T') (gamma : list V')
  : ~ ↑z ⇒ gamma.
Proof.
  intros STEP. remember (↑z) as gamma0 eqn: EQ. destruct STEP as [alpha beta A omega H_alpha H_beta H_rho].
  assert (IN : L.In (inl A) (↑z)) by now rewrite <- EQ, !L.in_app_iff; right; left; left.
  rewrite word_terminal_string, L.in_map_iff in IN. des. congruence.
Qed.

Lemma terminal_string_derives_inv (n : nat) (z : list T') (gamma : list V')
  (DERIVES : ↑z ⇒^[ n ] gamma)
  : n = 0 /\ gamma = ↑z.
Proof.
  destruct n as [ | n].
  - split; [reflexivity | now symmetry].
  - destruct DERIVES as (gamma' & STEP & REST). obtain [] with STEP by terminal_string_is_normal.
Qed.

Lemma nonterminal_derives_inv (n : nat) (A : N') (z : list T')
  (DERIVES : ↑A ⇒^[ n ] ↑z)
  : exists n' : nat, exists omega : list V', n = S n' /\ L.In (A, omega) (production_rules (G_aug G)) /\ omega ⇒^[ n' ] ↑z.
Proof.
  destruct n as [ | n'].
  - assert (IN : L.In (inl A) (↑z)) by now rewrite <- DERIVES; left.
    rewrite word_terminal_string, L.in_map_iff in IN. des. congruence.
  - destruct DERIVES as (omega & STEP & REST). rewrite derive_singleton_iff in STEP. esplits; eauto.
Qed.

Lemma rm_derive_implies_derive (gamma : list V') (gamma' : list V')
  (STEP : gamma ⇒rm gamma')
  : gamma ⇒ gamma'.
Proof.
  destruct STEP as [alpha z A omega H_alpha H_z H_rho].
  econs; eauto using terminal_string_in_vocabulary.
Qed.

Corollary rm_derives_implies_derives (gamma : list V') (gamma' : list V')
  (DERIVES : gamma ⇒rm* gamma')
  : gamma ⇒* gamma'.
Proof.
  eapply @rtc_map with (R := rm_derive) (f := fun gamma0 : list V' => gamma0); eauto using rm_derive_implies_derive.
Qed.

Lemma derive_closure (alpha : list V') (beta : list V') (gamma : list V')
  (H_alpha : alpha ∈* vocabulary (G_aug G))
  (STEP : beta ⇒ gamma)
  : alpha ++ beta ⇒ alpha ++ gamma /\ beta ++ alpha ⇒ gamma ++ alpha.
Proof.
  destruct STEP as [beta1 beta2 A omega H_beta1 H_beta2 H_rho]. split.
  - rewrite !app_assoc with (l := alpha) (m := beta1). econs; eauto.
    rewrite L.Forall_app. eauto.
  - rewrite <- !app_assoc. econs; eauto.
    rewrite L.Forall_app. eauto.
Qed.

Lemma derives_in_closure (n : nat) (alpha : list V') (beta : list V') (gamma : list V')
  (H_alpha : alpha ∈* vocabulary (G_aug G))
  (DERIVES : beta ⇒^[ n ] gamma)
  : alpha ++ beta ⇒^[ n ] alpha ++ gamma /\ beta ++ alpha ⇒^[ n ] gamma ++ alpha.
Proof.
  split.
  - eapply @rtcn_map with (R := derive) (f := fun gamma0 : list V' => alpha ++ gamma0); eauto.
    i. eapply derive_closure; eauto.
  - eapply @rtcn_map with (R := derive) (f := fun gamma0 : list V' => gamma0 ++ alpha); eauto.
    i. eapply derive_closure; eauto.
Qed.

Lemma derives_closure (alpha : list V') (beta : list V') (gamma : list V')
  (H_alpha : alpha ∈* vocabulary (G_aug G))
  (DERIVES : beta ⇒* gamma)
  : alpha ++ beta ⇒* alpha ++ gamma /\ beta ++ alpha ⇒* gamma ++ alpha.
Proof.
  split.
  - eapply @rtc_map with (R := derive) (f := fun gamma0 : list V' => alpha ++ gamma0); eauto.
    i. eapply derive_closure; eauto.
  - eapply @rtc_map with (R := derive) (f := fun gamma0 : list V' => gamma0 ++ alpha); eauto.
    i. eapply derive_closure; eauto.
Qed.

Lemma rm_derive_closure (alpha : list V') (beta : list V') (gamma : list V') (z : list T')
  (H_alpha : alpha ∈* vocabulary (G_aug G))
  (H_z : z ∈* terminal_symbols (G_aug G))
  (STEP : beta ⇒rm gamma)
  : alpha ++ beta ⇒rm alpha ++ gamma /\ beta ++ ↑z ⇒rm gamma ++ ↑z.
Proof.
  destruct STEP as [beta1 z1 A omega H_beta1 H_z1 H_rho]. split.
  - rewrite !app_assoc with (l := alpha) (m := beta1). econs; eauto.
    rewrite L.Forall_app. eauto.
  - rewrite <- !app_assoc, <- !word_app with (w := z1) (w' := z). econs; eauto.
    rewrite L.Forall_app. eauto.
Qed.

Lemma rm_derives_closure (alpha : list V') (beta : list V') (gamma : list V') (z : list T')
  (H_alpha : alpha ∈* vocabulary (G_aug G))
  (H_z : z ∈* terminal_symbols (G_aug G))
  (DERIVES : beta ⇒rm* gamma)
  : alpha ++ beta ⇒rm* alpha ++ gamma /\ beta ++ ↑z ⇒rm* gamma ++ ↑z.
Proof.
  split.
  - eapply @rtc_map with (R := rm_derive) (f := fun gamma0 : list V' => alpha ++ gamma0); eauto.
    i. eapply rm_derive_closure; eauto.
  - eapply @rtc_map with (R := rm_derive) (f := fun gamma0 : list V' => gamma0 ++ ↑z); eauto.
    i. eapply rm_derive_closure; eauto.
Qed.

Theorem splitting (n : nat) (alpha : list V') (beta : list V') (gamma : list V')
  (DERIVES : alpha ++ beta ⇒^[ n ] gamma)
  : exists alpha' : list V', exists beta' : list V', exists n' : nat, exists n'' : nat, gamma = alpha' ++ beta' /\ n = n' + n'' /\ alpha ⇒^[ n' ] alpha' /\ beta ⇒^[ n'' ] beta'.
Proof.
  revert alpha beta DERIVES. induction n as [ | n IH]; intros alpha beta DERIVES.
  - simpl in DERIVES. subst gamma. exists alpha, beta, 0, 0. splits; simpl; eauto.
  - destruct DERIVES as (gamma' & STEP & REST).
    remember (alpha ++ beta) as gamma0 eqn: EQ. destruct STEP as [alpha0 beta0 A omega H_alpha0 H_beta0 H_rho].
    obtain [gamma1 [[EQ1 EQ2] | [EQ1 EQ2]]] with EQ by L.app_eq_app.
    + subst alpha0 beta. rewrite L.Forall_app in H_alpha0. destruct H_alpha0 as [H_alpha H_gamma1].
      rewrite <- app_assoc in REST. obtain (alpha' & beta' & n' & n'' & EQ_gamma & H_n & DERIVES1 & DERIVES2) with REST by IH.
      exists alpha', beta', n', (S n''). splits; eauto; try lia.
      exists (gamma1 ++ omega ++ beta0). split; eauto.
      econs; eauto.
    + destruct gamma1 as [ | X gamma1].
      * rewrite app_nil_r in EQ1. rewrite app_nil_l in EQ2. subst alpha0 beta.
        obtain (alpha' & beta' & n' & n'' & EQ_gamma & H_n & DERIVES1 & DERIVES2) with REST by IH.
        exists alpha', beta', n', (S n''). splits; eauto; try lia.
        exists (omega ++ beta0). split; eauto.
        eapply derive_intro with (alpha := []); eauto.
      * simpl in EQ2. inv EQ2. rewrite L.Forall_app in H_beta0. destruct H_beta0 as [H_gamma1 H_beta].
        replace (alpha0 ++ omega ++ gamma1 ++ beta) with ((alpha0 ++ omega ++ gamma1) ++ beta) in REST by now rewrite <- !app_assoc.
        obtain (alpha' & beta' & n' & n'' & EQ_gamma & H_n & DERIVES1 & DERIVES2) with REST by IH.
        exists alpha', beta', (S n'), n''. splits; eauto; try lia.
        exists (alpha0 ++ omega ++ gamma1). split; eauto.
        eapply derive_intro with (alpha := alpha0) (beta := gamma1); eauto.
Qed.

Lemma last_nonterminal (gamma : list V')
  (H_gamma : gamma ∈* vocabulary (G_aug G))
  : (exists z : list T', gamma = ↑z /\ z ∈* terminal_symbols (G_aug G)) \/ (exists alpha : list V', exists A : N', exists z : list T', gamma = alpha ++ ↑A ++ ↑z /\ alpha ∈* vocabulary (G_aug G) /\ z ∈* terminal_symbols (G_aug G)).
Proof.
  induction H_gamma as [ | X gamma H_X H_gamma IH].
  - left. exists []. split; eauto.
  - destruct IH as [(z & EQ & H_z) | (alpha & A & z & EQ & H_alpha & H_z)]; subst gamma.
    + rewrite in_vocabulary_iff in H_X. destruct X as [A | t].
      * right. exists [], A, z. splits; eauto.
      * left. exists (t :: z). split; eauto.
    + right. exists (X :: alpha), A, z. splits; eauto.
Qed.

Theorem rightmost_normalization (n : nat) (alpha : list V') (z : list T')
  (H_G : isCFG G)
  (H_alpha : alpha ∈* vocabulary (G_aug G))
  (H_z : z ∈* terminal_symbols (G_aug G))
  (DERIVES : alpha ⇒^[ n ] ↑z)
  : alpha ⇒rm* ↑z.
Proof.
  obtain [_ RULES] with H_G by G_aug_isCFG.
  revert alpha z H_alpha H_z DERIVES. induction (lt_wf n) as [n _ IH]. intros alpha z H_alpha H_z DERIVES.
  obtain [(z0 & EQ & H_z0) | (alpha' & A & z' & EQ & H_alpha' & H_z')] with H_alpha by last_nonterminal; subst alpha.
  - obtain [_ EQ] with DERIVES by terminal_string_derives_inv. rewrite EQ. econs 1.
  - obtain (alpha1 & beta1 & n1 & n0 & EQ & H_n & DERIVES1 & DERIVES0) with DERIVES by splitting.
    obtain (alpha2 & beta2 & n2 & n3 & EQ0 & H_n0 & DERIVES2 & DERIVES3) with DERIVES0 by splitting.
    obtain [H_n3 EQ3] with DERIVES3 by terminal_string_derives_inv. subst n3 beta2 beta1.
    obtain (z1 & z0 & EQ_z & EQ1 & EQ_z0) with EQ by word_terminal_string_eq_app.
    obtain (z2 & z3 & EQ_z0' & EQ2 & EQ_z3) with EQ_z0 by word_terminal_string_eq_app.
    obtain EQ_z' with EQ_z3 by word_terminal_string_inj. subst z z0 z3 alpha1 alpha2.
    rewrite !L.Forall_app in H_z. destruct H_z as (H_z1 & H_z2 & _).
    obtain (n2' & omega & H_n2 & H_rho & DERIVES2') with DERIVES2 by nonterminal_derives_inv.
    obtain [_ H_omega] with H_rho by RULES.
    assert (DERIVES' : alpha' ++ omega ⇒^[ n2' + n1 ] ↑(z1 ++ z2)).
    { rewrite word_app. eapply rtcn_trans.
      - eapply derives_in_closure with (alpha := alpha') (beta := omega); eauto.
      - eapply derives_in_closure with (alpha := ↑z2) (beta := alpha'); eauto using terminal_string_in_vocabulary.
    }
    eapply IH in DERIVES'; try lia; try now rewrite L.Forall_app.
    rewrite app_assoc with (l := z1) (m := z2) (n := z'), word_app with (w := z1 ++ z2) (w' := z'). eapply rtc_cons.
    + econs; eauto.
    + pose proof (rm_derives_closure [] _ _ _ (L.Forall_nil _) H_z' DERIVES') as [_ DERIVES''].
      now rewrite <- app_assoc in DERIVES''.
Qed.

Lemma source_derive_implies_derive (gamma : list V') (gamma' : list V')
  (STEP : source_derive gamma gamma')
  : gamma ⇒ gamma'.
Proof.
  destruct STEP as [alpha beta A omega H_alpha H_beta H_rho].
  eapply derive_intro with (A := of_N A); eauto using source_sentential_form_in_vocabulary.
  right. rewrite word_source_sentential_form, L.in_map_iff. exists (A, omega). eauto.
Qed.

Corollary source_derives_implies_derives (gamma : list V') (gamma' : list V')
  (DERIVES : rtc source_derive gamma gamma')
  : gamma ⇒* gamma'.
Proof.
  eapply @rtc_map with (R := source_derive) (f := fun gamma0 : list V' => gamma0); eauto using source_derive_implies_derive.
Qed.

Lemma production_fresh (A : N') (omega : list V')
  (H_rho : L.In (A, omega) (production_rules (G_aug G)))
  : ~ L.In (inl start_symbol') omega /\ (L.In (inr EOF) omega -> (A, omega) = (start_symbol', ↑G.(CFG.start_symbol) ++ ↑EOF)).
Proof.
  destruct H_rho as [EQ | H_rho].
  - inv EQ. split.
    + intros [EQ | [EQ | []]]; discriminate.
    + i. reflexivity.
  - rewrite L.in_map_iff in H_rho. destruct H_rho as ([B omega0] & EQ & H_rho). simpl in EQ. inv EQ. split.
    + rewrite L.in_map_iff. intros ([A | t] & EQ & _); discriminate.
    + rewrite L.in_map_iff. intros ([A | t] & EQ & _); discriminate.
Qed.

Lemma start_fresh_preserved (beta : list V') (gamma : list V')
  (DERIVES : beta ⇒* gamma)
  (FRESH : ~ L.In (inl start_symbol') beta)
  : ~ L.In (inl start_symbol') gamma.
Proof.
  induction DERIVES as [ | gamma' gamma INIT IH STEP]; eauto.
  destruct STEP as [alpha1 beta1 A omega H_alpha1 H_beta1 H_rho].
  obtain [FRESH' _] with H_rho by production_fresh.
  rewrite !L.in_app_iff in *. tauto.
Qed.

Lemma EOF_fresh_preserved (beta : list V') (gamma : list V')
  (DERIVES : beta ⇒* gamma)
  (FRESH : ~ L.In (inl start_symbol') beta)
  (FRESH' : ~ L.In (inr EOF) beta)
  : ~ L.In (inr EOF) gamma.
Proof.
  induction DERIVES as [ | gamma' gamma INIT IH STEP]; eauto.
  assert (FRESH_mid : ~ L.In (inl start_symbol') gamma') by now eapply start_fresh_preserved; eauto.
  destruct STEP as [alpha1 beta1 A omega H_alpha1 H_beta1 H_rho].
  obtain [_ H_EOF] with H_rho by production_fresh.
  rewrite !L.in_app_iff in *. intros [IN | [IN | IN]]; try tauto.
  apply H_EOF in IN. inv IN. contradiction FRESH_mid. right. left. now left.
Qed.

Lemma derive_restrict (beta : list V') (gamma : list V')
  (STEP : beta ⇒ gamma)
  (FRESH : ~ L.In (inl start_symbol') beta)
  (FRESH' : ~ L.In (inr EOF) beta)
  : source_derive beta gamma.
Proof.
  destruct STEP as [alpha1' beta1' A' omega' H_alpha1' H_beta1' H_rho'].
  rewrite !L.in_app_iff in FRESH, FRESH'.
  obtain (alpha1 & EQ1 & H_alpha1) with H_alpha1' by fresh_sentential_form_is_source.
  obtain (beta1 & EQ2 & H_beta1) with H_beta1' by fresh_sentential_form_is_source.
  subst alpha1' beta1'. destruct H_rho' as [EQ | H_rho'].
  - inv EQ. contradiction FRESH. right. left. now left.
  - rewrite L.in_map_iff in H_rho'. destruct H_rho' as ([A omega] & EQ & H_rho). simpl in EQ. inv EQ.
    rewrite <- word_source_sentential_form. eapply source_derive_intro with (A := A); eauto.
Qed.

Lemma derives_restrict (beta : list V') (gamma : list V')
  (DERIVES : beta ⇒* gamma)
  (FRESH : ~ L.In (inl start_symbol') beta)
  (FRESH' : ~ L.In (inr EOF) beta)
  : rtc source_derive beta gamma.
Proof.
  induction DERIVES as [ | gamma' gamma INIT IH STEP].
  - econs 1.
  - econs 2.
    + exact IH.
    + eapply derive_restrict; eauto using start_fresh_preserved, EOF_fresh_preserved.
Qed.

Corollary word_sentence_with_EOF (z : list T)
  : ↑z ++ ↑EOF = ↑(map of_T z ++ [EOF]).
Proof.
  now rewrite word_app, <- word_source_terminal_string.
Qed.

Lemma sentence_with_EOF_in_terminal_symbols (z : list T)
  (H_z : z ∈* terminal_symbols G)
  : map of_T z ++ [EOF] ∈* terminal_symbols (G_aug G).
Proof.
  rewrite L.Forall_app, L.Forall_map. rewrite L.Forall_forall in H_z. split.
  - rewrite L.Forall_forall. intros t IN. right. eapply L.in_map. eauto.
  - econs; simpl; eauto.
Qed.

Lemma language_implies_augmented (z : list T)
  (DERIVES : rtc source_derive (↑G.(CFG.start_symbol)) (↑z))
  : ↑start_symbol' ⇒* ↑z ++ ↑EOF.
Proof.
  apply source_derives_implies_derives in DERIVES.
  assert (H_EOF : ↑EOF ∈* vocabulary (G_aug G)).
  { econs; eauto. rewrite in_vocabulary_iff. now left. }
  eapply rtc_cons with (y := ↑G.(CFG.start_symbol) ++ ↑EOF).
  - rewrite derive_singleton_iff. now left.
  - now obtain [_ ?] with H_EOF DERIVES by derives_closure.
Qed.

Lemma augmented_implies_language (z : list T)
  (DERIVES : ↑start_symbol' ⇒* ↑z ++ ↑EOF)
  : rtc source_derive (↑G.(CFG.start_symbol)) (↑z).
Proof.
  rewrite word_sentence_with_EOF, rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES].
  obtain (n' & omega & _ & H_rho & DERIVES') with DERIVES by nonterminal_derives_inv.
  destruct H_rho as [EQ | H_rho].
  - inv EQ.
    pose proof (splitting _ (↑G.(CFG.start_symbol)) (↑EOF) _ DERIVES') as (alpha' & beta' & n1 & n2 & EQ & _ & DERIVES1 & DERIVES2).
    pose proof (terminal_string_derives_inv _ [EOF] _ DERIVES2) as [_ EQ2]. subst beta'.
    rewrite word_app in EQ. apply L.app_inv_tail in EQ. subst alpha'.
    rewrite <- word_source_terminal_string in DERIVES1. eapply derives_restrict.
    + rewrite rtc_iff_rtcn. eauto.
    + intros [EQ | []]. discriminate.
    + intros [EQ | []]. discriminate.
  - rewrite L.in_map_iff in H_rho. destruct H_rho as ([A omega0] & EQ & _). simpl in EQ. discriminate.
Qed.

Theorem three_descriptions_of_language (z : list T)
  (H_G : isCFG G)
  (H_z : z ∈* terminal_symbols G)
  : (z \in language <-> ↑start_symbol' ⇒* ↑z ++ ↑EOF) /\ (↑start_symbol' ⇒* ↑z ++ ↑EOF <-> ↑start_symbol' ⇒rm* ↑z ++ ↑EOF).
Proof.
  split; split.
  - intros [_ DERIVES]. now eapply language_implies_augmented.
  - intros DERIVES. split; eauto using augmented_implies_language.
  - rewrite word_sentence_with_EOF, rtc_iff_rtcn. intros [n DERIVES].
    eapply rightmost_normalization with (n := n); eauto using sentence_with_EOF_in_terminal_symbols.
    econs; eauto. rewrite in_vocabulary_iff. now left.
  - eapply rm_derives_implies_derives.
Qed.

Lemma derives_start_occurrence (omega : list V')
  (DERIVES : rtc derive [inl start_symbol'] omega)
  (OCCURS : L.In (inl start_symbol') omega)
  : omega = [inl start_symbol'].
Proof.
  rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES]. destruct n as [ | n].
  - now symmetry.
  - destruct DERIVES as (omega' & STEP & REST).
    change (↑(@start_symbol' N) ⇒ omega') in STEP. rewrite derive_singleton_iff in STEP.
    obtain [FRESH _] with STEP by production_fresh.
    assert (REST' : rtc derive omega' omega) by now rewrite rtc_iff_rtcn; exists n.
    obtain FRESH' with REST' FRESH by start_fresh_preserved. contradiction.
Qed.

Lemma rm_derives_start_context (alpha : list V') (z : list T')
  (DERIVES : rtc rm_derive [inl start_symbol'] (alpha ++ inl start_symbol' :: map inr z))
  : alpha = [] /\ z = [].
Proof.
  obtain DERIVES' with DERIVES by rm_derives_implies_derives.
  assert (OCCURS : L.In (inl start_symbol') (alpha ++ inl start_symbol' :: map inr z)) by now rewrite L.in_app_iff; right; left.
  obtain EQ with DERIVES' OCCURS by derives_start_occurrence.
  pose proof (f_equal (@length V') EQ) as LEN. rewrite L.length_app in LEN.
  change (length alpha + S (length (map (@inr N' T') z)) = 1) in LEN. rewrite L.length_map in LEN.
  destruct alpha as [ | X alpha]; destruct z as [ | t z]; simpl in LEN; try lia. now split.
Qed.

Lemma rm_derives_EOF_suffix (gamma : list V')
  (DERIVES : rtc rm_derive [inl start_symbol'] gamma)
  : gamma = [inl start_symbol'] \/ exists omega, gamma = omega ++ [inr EOF].
Proof.
  induction DERIVES as [ | gamma gamma' DERIVES IH STEP]; [now left | ].
  destruct STEP as [alpha z A omega ALPHA Z RULE]. rewrite word_terminal_string in *.
  change (alpha ++ inl A :: map inr z = [inl start_symbol'] \/ exists omega', alpha ++ inl A :: map inr z = omega' ++ [inr EOF]) in IH.
  destruct IH as [INITIAL | (omega' & SUFFIX)].
  - pose proof (f_equal (@length V') INITIAL) as LENGTH.
    rewrite L.length_app in LENGTH. simpl in LENGTH. rewrite L.length_map in LENGTH.
    destruct alpha as [ | X alpha]; destruct z as [ | t z]; simpl in LENGTH; try lia.
    simpl in INITIAL. assert (SAME : A = start_symbol') by congruence. subst A.
    assert (RULE' : omega = [inl (of_N G.(CFG.start_symbol)); inr EOF]).
    { destruct RULE as [RULE | RULE].
      - now injection RULE.
      - rewrite L.in_map_iff in RULE. destruct RULE as ([A' omega'] & EQ & _). discriminate EQ.
    }
    subst omega. right. exists [inl (of_N G.(CFG.start_symbol))]. reflexivity.
  - right. destruct z as [ | t z _] using L.rev_ind.
    + change (alpha ++ [inl A] = omega' ++ [inr EOF]) in SUFFIX.
      obtain [_ LAST] with SUFFIX by L.app_inj_tail. discriminate LAST.
    + rewrite L.map_app in SUFFIX |- *. simpl in SUFFIX |- *.
      replace (alpha ++ inl A :: map inr z ++ [inr t]) with ((alpha ++ inl A :: map inr z) ++ [inr t]) in SUFFIX by now rewrite <- L.app_assoc.
      obtain [_ LAST] with SUFFIX by L.app_inj_tail. injection LAST as <-.
      exists (alpha ++ omega ++ map inr z). now rewrite <- !L.app_assoc.
Qed.

Lemma rm_derives_start_production (omega : list V')
  (RULE : L.In (of_N G.(CFG.start_symbol), omega) (production_rules (G_aug G)))
  : rtc rm_derive [inl start_symbol'] (omega ++ [inr EOF]).
Proof.
  eapply rtc_step with (y := [inl (of_N G.(CFG.start_symbol)); inr EOF]).
  - econs 2; [econs 1 | ].
    eapply rm_derive_intro with (alpha := []) (z := []) (omega := [inl (of_N G.(CFG.start_symbol)); inr EOF]); [econs | econs | now left].
  - eapply rm_derive_intro with (alpha := []) (z := [EOF]) (omega := omega); [econs | | exact RULE].
    econs; [now left | econs].
Qed.

Lemma rm_derives_nonstart_suffix_nonempty (alpha : list V') (A : N_aug N) (z : list (T_aug T))
  (SOURCE : A ≠ start_symbol')
  (DERIVES : rtc rm_derive [inl start_symbol'] (alpha ++ inl A :: map inr z))
  : z ≠ [].
Proof.
  intros EMPTY. subst z. simpl in DERIVES.
  obtain [INITIAL | (omega & SUFFIX)] with DERIVES by rm_derives_EOF_suffix.
  - assert (OCCURS : L.In (inl A) ([inl start_symbol'] : list V')).
    { rewrite <- INITIAL, L.in_app_iff. right. now left. }
    destruct OCCURS as [SAME | []]. injection SAME as <-. contradiction.
  - obtain [_ LAST] with SUFFIX by L.app_inj_tail. discriminate LAST.
Qed.

End DERIVATION.

Section AUGMENTED_DERIVATION.

Context {N : Type} {T : Type} (G : CFG.t N T).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Lemma derives_augmented_source (gamma : list Sigma)
  (DERIVES : rtc (derive G) [inl start_symbol'] gamma)
  : gamma = [inl start_symbol'] \/ exists beta, gamma = beta ++ [inr EOF] /\ ~ L.In (inl start_symbol') beta /\ ~ L.In (inr EOF) beta.
Proof.
  rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES]. destruct n as [ | n].
  - left. now symmetry.
  - destruct DERIVES as (omega & STEP & REST).
    rewrite derive_singleton_iff with (G := G) (A := @start_symbol' N) in STEP.
    destruct STEP as [EQ | RULE].
    + injection EQ as <-.
      change (rtcn (derive G) n ([inl (of_N G.(CFG.start_symbol))] ++ [inr EOF]) gamma) in REST.
      obtain (beta & beta' & n' & n'' & SHAPE & _ & SOURCE & SUFFIX) with REST by splitting.
      pose proof (terminal_string_derives_inv G n'' [EOF] beta' SUFFIX) as [_ SAME]. subst beta'.
      assert (SOURCE' : rtc (derive G) [inl (of_N G.(CFG.start_symbol))] beta) by now rewrite rtc_iff_rtcn; exists n'.
      assert (START : ~ L.In (inl start_symbol') ([inl (of_N G.(CFG.start_symbol))] : list Sigma)) by now intros [EQ | []].
      assert (END : ~ L.In (inr EOF) ([inl (of_N G.(CFG.start_symbol))] : list Sigma)) by now intros [EQ | []].
      right. exists beta. splits; [exact SHAPE | | ].
      * eapply start_fresh_preserved; [exact SOURCE' | exact START].
      * eapply EOF_fresh_preserved; [exact SOURCE' | exact START | exact END].
    + rewrite L.in_map_iff in RULE. destruct RULE as ([A omega'] & EQ & RULE). discriminate EQ.
Qed.

Lemma fresh_terminal_word_source (z : list (T_aug T))
  (FRESH : ~ L.In EOF z)
  : exists y, z = map of_T y.
Proof.
  induction z as [ | [ | t] z IH].
  - exists []. reflexivity.
  - contradiction FRESH. now left.
  - assert (FRESH' : ~ L.In EOF z) by now intros IN; apply FRESH; right.
    obtain (y & SAME) with FRESH' by IH. exists (t :: y). simpl. now rewrite SAME.
Qed.

Lemma rm_derives_context_source (alpha : list Sigma) (A : N_aug N) (z : list (T_aug T))
  (SOURCE : A ≠ start_symbol')
  (DERIVES : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
  : exists y, z = map of_T y ++ [EOF] /\ ~ L.In (inl start_symbol') alpha /\ ~ L.In (inr EOF) alpha.
Proof.
  obtain DERIVES' with DERIVES by rm_derives_implies_derives.
  obtain [INITIAL | (beta & SHAPE & START & END)] with DERIVES' by derives_augmented_source.
  - assert (OCCURS : L.In (inl A) ([inl start_symbol'] : list Sigma)).
    { rewrite <- INITIAL, L.in_app_iff. right. now left. }
    destruct OCCURS as [SAME | []]. injection SAME as <-. contradiction.
  - destruct z as [ | t z _] using L.rev_ind.
    + change (alpha ++ [inl A] = beta ++ [inr EOF]) in SHAPE.
      obtain [_ LAST] with SHAPE by L.app_inj_tail. discriminate LAST.
    + rewrite L.map_app in SHAPE. simpl in SHAPE.
      replace (alpha ++ inl A :: map inr z ++ [inr t]) with ((alpha ++ inl A :: map inr z) ++ [inr t]) in SHAPE by now rewrite <- L.app_assoc.
      obtain [PREFIX LAST] with SHAPE by L.app_inj_tail. injection LAST as ->.
      rewrite <- PREFIX, L.in_app_iff in START, END.
      assert (FRESH : ~ L.In EOF z).
      { intros IN. apply END. right. right. eapply L.in_map. exact IN. }
      obtain (y & SAME) with FRESH by fresh_terminal_word_source.
      exists y. splits.
      * now rewrite SAME.
      * intros IN. apply START. now left.
      * intros IN. apply END. now left.
Qed.

Lemma augmented_context_derives (gamma : list Sigma)
  (DERIVES : rtc (derive G) [inl start_symbol'] (gamma ++ [inr EOF]))
  : rtc (derive G) [inl (of_N G.(CFG.start_symbol))] gamma.
Proof.
  rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES]. destruct n as [ | n].
  - change ([] ++ [inl start_symbol'] = gamma ++ [inr EOF]) in DERIVES.
    obtain [_ LAST] with DERIVES by L.app_inj_tail. discriminate LAST.
  - destruct DERIVES as (omega & STEP & REST).
    rewrite derive_singleton_iff with (G := G) (A := @start_symbol' N) in STEP.
    destruct STEP as [EQ | RULE].
    + injection EQ as <-.
      change (rtcn (derive G) n ([inl (of_N G.(CFG.start_symbol))] ++ [inr EOF]) (gamma ++ [inr EOF])) in REST.
      obtain (beta & beta' & n' & n'' & SHAPE & _ & SOURCE & SUFFIX) with REST by splitting.
      pose proof (terminal_string_derives_inv G n'' [EOF] beta' SUFFIX) as [_ SAME]. subst beta'.
      obtain SAME with SHAPE by L.app_inv_tail. subst beta.
      now rewrite rtc_iff_rtcn; exists n'.
    + rewrite L.in_map_iff in RULE. destruct RULE as ([A omega'] & EQ & RULE). discriminate EQ.
Qed.

Lemma derives_declared (alpha : list Sigma) (beta : list Sigma)
  (GOOD : isCFG G)
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (DERIVES : rtc (derive G) alpha beta)
  : L.Forall (fun X => L.In X (vocabulary (G_aug G))) beta.
Proof.
  induction DERIVES as [ | beta beta' DERIVES IH STEP].
  - exact ALPHA.
  - destruct STEP as [alpha' beta A omega ALPHA' BETA RULE].
    obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ SYMBOLS] with RULE by RULES.
    rewrite !L.Forall_app. now splits.
Qed.

(** Closure under one rightmost step certifies an enumeration of contexts. *)
Lemma rm_contexts_closed (contexts : list (list Sigma * N_aug N * list (T_aug T))) (alpha : list Sigma) (A : N_aug N) (z : list (T_aug T))
  (INIT : L.In ([], start_symbol', []) contexts)
  (CLOSED : forall beta, forall B, forall y, forall omega, forall alpha', forall A', forall z', L.In (beta, B, y) contexts -> L.In (B, omega) (production_rules (G_aug G)) -> beta ++ omega ++ map inr y = alpha' ++ inl A' :: map inr z' -> L.In (alpha', A', z') contexts)
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
  : L.In (alpha, A, z) contexts.
Proof.
  remember (alpha ++ inl A :: map inr z) as gamma eqn: EQ.
  revert alpha A z EQ. induction CONTEXT as [ | gamma gamma' CONTEXT IH STEP]; intros alpha A z EQ.
  - destruct alpha as [ | X alpha]; [ | now destruct alpha].
    simpl in EQ. injection EQ as <- EQ. destruct z; [exact INIT | discriminate].
  - destruct STEP as [beta y B omega BETA DECLARED RULE].
    rewrite word_terminal_string with (G := G) in EQ, IH.
    eapply CLOSED; [now eapply IH | exact RULE | exact EQ].
Qed.

End AUGMENTED_DERIVATION.

Section PARSE_TREES.

Context {N : Type} {T : Type} (G : CFG.t N T).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Definition tree_root (tau : raw_parse_tree N T) : Sigma :=
  match tau with
  | PtLeaf t => inr t
  | PtNode A taus => inl A
  end.

Definition forest_roots : raw_parse_forest N T -> list Sigma :=
  L.map tree_root.

Inductive tree_valid : raw_parse_tree N T -> Prop :=
  | tree_valid_leaf (t : T_aug T)
    (TERMINAL : L.In t (terminal_symbols (G_aug G)))
    : tree_valid (PtLeaf t)
  | tree_valid_node (A : N_aug N) (taus : raw_parse_forest N T)
    (RULE : L.In (A, forest_roots taus) (production_rules (G_aug G)))
    (CHILDREN : forest_valid taus)
    : tree_valid (PtNode A taus)
with forest_valid : raw_parse_forest N T -> Prop :=
  | forest_valid_nil
    : forest_valid []
  | forest_valid_cons (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
    (TREE : tree_valid tau)
    (FOREST : forest_valid taus)
    : forest_valid (tau :: taus).

Variant parse_tree (x : list T) (tau : raw_parse_tree N T) : Prop :=
  | parse_tree_intro
    (VALID : tree_valid tau)
    (ROOT : tree_root tau = inl (of_N G.(CFG.start_symbol)))
    (YIELD : yield tau = map of_T x)
    : parse_tree x tau.

Scheme tree_valid_ind' := Induction for tree_valid Sort Prop
with forest_valid_ind' := Induction for forest_valid Sort Prop.

Combined Scheme tree_forest_valid_ind from tree_valid_ind', forest_valid_ind'.

Corollary tree_root_leaf (t : T_aug T)
  : tree_root (@PtLeaf N T t) = inr t.
Proof.
  reflexivity.
Qed.

Corollary tree_root_node (A : N_aug N) (taus : raw_parse_forest N T)
  : tree_root (PtNode A taus) = inl A.
Proof.
  reflexivity.
Qed.

Corollary forest_roots_nil
  : forest_roots [] = [].
Proof.
  reflexivity.
Qed.

Corollary forest_roots_cons (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
  : forest_roots (tau :: taus) = tree_root tau :: forest_roots taus.
Proof.
  reflexivity.
Qed.

Corollary forest_roots_app (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
  : forest_roots (taus ++ taus') = forest_roots taus ++ forest_roots taus'.
Proof.
  unfold forest_roots. eapply L.map_app.
Qed.

Corollary forest_roots_rev (taus : raw_parse_forest N T)
  : forest_roots (L.rev taus) = L.rev (forest_roots taus).
Proof.
  unfold forest_roots. eapply L.map_rev.
Qed.

Corollary yield_leaf (t : T_aug T)
  : yield (@PtLeaf N T t) = [t].
Proof.
  reflexivity.
Qed.

Corollary yield_node (A : N_aug N) (taus : raw_parse_forest N T)
  : yield (PtNode A taus) = yield taus.
Proof.
  reflexivity.
Qed.

Corollary yield_forest_nil
  : yield (@nil (raw_parse_tree N T)) = [].
Proof.
  reflexivity.
Qed.

Corollary yield_forest_cons (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
  : yield (tau :: taus) = yield tau ++ yield taus.
Proof.
  reflexivity.
Qed.

Lemma yield_forest_app (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
  : yield (taus ++ taus') = yield taus ++ yield taus'.
Proof.
  induction taus as [ | tau taus IH].
  - reflexivity.
  - change (yield tau ++ yield (taus ++ taus') = (yield tau ++ yield taus) ++ yield taus').
    now rewrite IH, L.app_assoc.
Qed.

Corollary yield_forest_rev_cons (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
  : yield (L.rev (tau :: taus)) = yield (L.rev taus) ++ yield tau.
Proof.
  change (yield (L.rev taus ++ [tau]) = yield (L.rev taus) ++ yield tau).
  rewrite yield_forest_app. change (yield (L.rev taus) ++ (yield tau ++ []) = yield (L.rev taus) ++ yield tau).
  now rewrite L.app_nil_r.
Qed.

Lemma forest_valid_forall (taus : raw_parse_forest N T)
  : forest_valid taus <-> L.Forall tree_valid taus.
Proof.
  split; intros VALID; induction VALID; econs; assumption.
Qed.

Corollary forest_valid_app (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
  : forest_valid (taus ++ taus') <-> (forest_valid taus /\ forest_valid taus').
Proof.
  rewrite !forest_valid_forall, L.Forall_app. reflexivity.
Qed.

Corollary forest_valid_rev (taus : raw_parse_forest N T)
  : forest_valid (L.rev taus) <-> forest_valid taus.
Proof.
  rewrite !forest_valid_forall. split; intros VALID.
  - obtain VALID' with VALID by L.Forall_rev. now rewrite L.rev_involutive in VALID'.
  - now eapply L.Forall_rev.
Qed.

Lemma tree_valid_root (tau : raw_parse_tree N T)
  (GOOD : isCFG G)
  (VALID : tree_valid tau)
  : L.In (tree_root tau) (vocabulary (G_aug G)).
Proof.
  rewrite in_vocabulary_iff with (G := G_aug G).
  destruct VALID as [t TERMINAL | A taus RULE CHILDREN].
  - exact TERMINAL.
  - obtain [_ RULES] with GOOD by G_aug_isCFG. now obtain [DECLARED _] with RULE by RULES.
Qed.

Lemma forest_valid_roots (taus : raw_parse_forest N T)
  (GOOD : isCFG G)
  (VALID : forest_valid taus)
  : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (forest_roots taus).
Proof.
  unfold forest_roots. rewrite L.Forall_map, L.Forall_forall.
  rewrite forest_valid_forall, L.Forall_forall in VALID.
  intros tau IN. obtain TREE with IN by VALID. now eapply tree_valid_root.
Qed.

Lemma tree_forest_valid_yield
  : (forall tau, tree_valid tau -> L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (yield tau)) /\ (forall taus, forest_valid taus -> L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (yield taus)).
Proof.
  apply tree_forest_valid_ind.
  - intros t TERMINAL. rewrite yield_leaf. econs; [exact TERMINAL | econs].
  - intros A taus RULE CHILDREN IH. exact IH.
  - econs.
  - intros tau taus TREE IH FOREST IH'. rewrite yield_forest_cons, L.Forall_app. now split.
Qed.

Corollary tree_valid_yield (tau : raw_parse_tree N T)
  (VALID : tree_valid tau)
  : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (yield tau).
Proof.
  eapply tree_forest_valid_yield. exact VALID.
Qed.

Corollary forest_valid_yield (taus : raw_parse_forest N T)
  (VALID : forest_valid taus)
  : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (yield taus).
Proof.
  eapply tree_forest_valid_yield. exact VALID.
Qed.

Lemma tree_forest_valid_derives
  (GOOD : isCFG G)
  : (forall tau, tree_valid tau -> rtc (derive G) [tree_root tau] (map inr (yield tau))) /\ (forall taus, forest_valid taus -> rtc (derive G) (forest_roots taus) (map inr (yield taus))).
Proof.
  apply tree_forest_valid_ind.
  - intros t TERMINAL. reflexivity.
  - intros A taus RULE CHILDREN IH. eapply rtc_cons.
    + rewrite derive_singleton_iff with (G := G) (A := A). exact RULE.
    + exact IH.
  - reflexivity.
  - intros tau taus TREE IH FOREST IH'. rewrite forest_roots_cons, yield_forest_cons, L.map_app.
    change (rtc (derive G) ([tree_root tau] ++ forest_roots taus) (map inr (yield tau) ++ map inr (yield taus))).
    assert (ROOTS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (forest_roots taus)) by now eapply forest_valid_roots.
    assert (YIELD : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (map inr (yield tau))).
    { rewrite <- word_terminal_string with (G := G). eapply terminal_string_in_vocabulary. now eapply tree_valid_yield. }
    obtain [_ DERIVES] with ROOTS IH by derives_closure.
    obtain [DERIVES' _] with YIELD IH' by derives_closure.
    eapply rtc_trans; [exact DERIVES | exact DERIVES'].
Qed.

Corollary tree_valid_derives (tau : raw_parse_tree N T)
  (GOOD : isCFG G)
  (VALID : tree_valid tau)
  : rtc (derive G) [tree_root tau] (map inr (yield tau)).
Proof.
  eapply tree_forest_valid_derives; [exact GOOD | exact VALID].
Qed.

Corollary forest_valid_derives (taus : raw_parse_forest N T)
  (GOOD : isCFG G)
  (VALID : forest_valid taus)
  : rtc (derive G) (forest_roots taus) (map inr (yield taus)).
Proof.
  eapply tree_forest_valid_derives; [exact GOOD | exact VALID].
Qed.

Corollary forest_roots_split (taus : raw_parse_forest N T) (alpha : list Sigma) (beta : list Sigma)
  (ROOTS : forest_roots taus = alpha ++ beta)
  : exists taus', exists taus'', taus = taus' ++ taus'' /\ forest_roots taus' = alpha /\ forest_roots taus'' = beta.
Proof.
  unfold forest_roots in *. now eapply L.map_eq_app.
Qed.

Lemma forest_step_contract (alpha : list Sigma) (beta : list Sigma) (taus : raw_parse_forest N T)
  (STEP : derive G alpha beta)
  (VALID : forest_valid taus)
  (ROOTS : forest_roots taus = beta)
  : exists taus', forest_valid taus' /\ forest_roots taus' = alpha /\ yield taus' = yield taus.
Proof.
  destruct STEP as [alpha beta A omega DECLARED DECLARED' RULE].
  obtain (taus' & taus'' & EQ & ROOTS' & ROOTS'') with ROOTS by forest_roots_split.
  obtain (taus''' & taus'''' & EQ' & ROOTS''' & ROOTS'''') with ROOTS'' by forest_roots_split.
  subst taus taus''. rewrite !forest_valid_app in VALID. destruct VALID as (VALID' & VALID''' & VALID'''').
  exists (taus' ++ PtNode A taus''' :: taus''''). splits.
  - rewrite forest_valid_app. split; [exact VALID' | ]. econs; [ | exact VALID''''].
    econs; [now rewrite ROOTS''' | exact VALID'''].
  - rewrite forest_roots_app, forest_roots_cons, tree_root_node, ROOTS', ROOTS''''. reflexivity.
  - rewrite !yield_forest_app, yield_forest_cons, yield_node. reflexivity.
Qed.

Lemma forest_derives_contract (alpha : list Sigma) (beta : list Sigma)
  (DERIVES : rtc (derive G) alpha beta)
  : forall taus, forest_valid taus -> forest_roots taus = beta -> exists taus', forest_valid taus' /\ forest_roots taus' = alpha /\ yield taus' = yield taus.
Proof.
  induction DERIVES as [ | beta' beta DERIVES IH STEP]; intros taus VALID ROOTS.
  - now exists taus.
  - obtain (taus' & VALID' & ROOTS' & YIELD') with STEP VALID ROOTS by forest_step_contract.
    obtain (taus'' & VALID'' & ROOTS'' & YIELD'') with VALID' ROOTS' by IH.
    exists taus''. splits; try assumption. now rewrite YIELD'', YIELD'.
Qed.

Corollary forest_roots_leaves (x : list (T_aug T))
  : forest_roots (map (@PtLeaf N T) x) = map inr x.
Proof.
  unfold forest_roots. now rewrite L.map_map.
Qed.

Lemma yield_forest_leaves (x : list (T_aug T))
  : yield (map (@PtLeaf N T) x) = x.
Proof.
  induction x as [ | t x IH].
  - reflexivity.
  - change (t :: yield (map (@PtLeaf N T) x) = t :: x). now rewrite IH.
Qed.

Lemma forest_valid_leaves (x : list (T_aug T))
  (DECLARED : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) x)
  : forest_valid (map (@PtLeaf N T) x).
Proof.
  induction DECLARED as [ | t x TERMINAL DECLARED IH].
  - econs.
  - econs; [now econs | exact IH].
Qed.

Lemma derives_forest (alpha : list Sigma) (x : list (T_aug T))
  (DECLARED : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) x)
  (DERIVES : rtc (derive G) alpha (map inr x))
  : exists taus, forest_valid taus /\ forest_roots taus = alpha /\ yield taus = x.
Proof.
  assert (VALID : forest_valid (map (@PtLeaf N T) x)) by now eapply forest_valid_leaves.
  pose proof (forest_roots_leaves x) as ROOTS.
  obtain (taus & VALID' & ROOTS' & YIELD) with DERIVES VALID ROOTS by forest_derives_contract.
  exists taus. splits; try assumption. now rewrite YIELD, yield_forest_leaves.
Qed.

Lemma derives_tree (X : Sigma) (x : list (T_aug T))
  (DECLARED : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) x)
  (DERIVES : rtc (derive G) [X] (map inr x))
  : exists tau, tree_valid tau /\ tree_root tau = X /\ yield tau = x.
Proof.
  obtain (taus & VALID & ROOTS & YIELD) with DECLARED DERIVES by derives_forest.
  destruct taus as [ | tau taus]; [discriminate | ].
  destruct taus as [ | tau' taus]; [ | discriminate].
  rewrite forest_roots_cons, forest_roots_nil in ROOTS. injection ROOTS as ROOT.
  rewrite forest_valid_forall, L.Forall_cons_iff in VALID. destruct VALID as [VALID _].
  exists tau. splits; try assumption.
  change (yield tau ++ [] = x) in YIELD. now rewrite L.app_nil_r in YIELD.
Qed.

Lemma parse_tree_language (x : list T) (tau : raw_parse_tree N T)
  (GOOD : isCFG G)
  (PARSE : parse_tree x tau)
  : x \in language G.
Proof.
  destruct PARSE as [VALID ROOT YIELD].
  obtain DECLARED with VALID by tree_valid_yield. rewrite YIELD, L.Forall_map in DECLARED.
  obtain DERIVES with GOOD VALID by tree_valid_derives. rewrite ROOT, YIELD in DERIVES.
  split.
  - rewrite L.Forall_forall in *. intros t IN. obtain TERMINAL with IN by DECLARED.
    destruct TERMINAL as [EQ | TERMINAL]; [discriminate | ].
    rewrite L.in_map_iff in TERMINAL. destruct TERMINAL as (t' & EQ & TERMINAL). now inv EQ.
  - rewrite word_source_terminal_string with (G := G), word_terminal_string with (G := G).
    eapply derives_restrict; [exact DERIVES | | ].
    + intros [EQ | IN]; [discriminate | contradiction].
    + intros [EQ | IN]; [discriminate | contradiction].
Qed.

Lemma language_parse_tree (x : list T)
  (LANGUAGE : x \in language G)
  : exists tau, parse_tree x tau.
Proof.
  destruct LANGUAGE as [DECLARED DERIVES].
  obtain DERIVES' with DERIVES by source_derives_implies_derives.
  rewrite word_source_terminal_string with (G := G), word_terminal_string with (G := G) in DERIVES'.
  assert (DECLARED' : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (map of_T x)).
  { rewrite L.Forall_map, L.Forall_forall. rewrite L.Forall_forall in DECLARED.
    intros t IN. right. eapply L.in_map. exact (DECLARED t IN).
  }
  obtain (tau & VALID & ROOT & YIELD) with DECLARED' DERIVES' by derives_tree.
  exists tau. now econs.
Qed.

Lemma parse_tree_language_iff (x : list T)
  (GOOD : isCFG G)
  : (exists tau, parse_tree x tau) <-> x \in language G.
Proof.
  split.
  - intros [tau PARSE]. eapply parse_tree_language; [exact GOOD | exact PARSE].
  - eapply language_parse_tree.
Qed.

Lemma forest_valid_rm_derives (taus : raw_parse_forest N T)
  (GOOD : isCFG G)
  (VALID : forest_valid taus)
  : rtc (rm_derive G) (forest_roots taus) (map inr (yield taus)).
Proof.
  obtain DERIVES with GOOD VALID by forest_valid_derives.
  rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES].
  rewrite <- word_terminal_string with (G := G) in DERIVES |- *.
  eapply rightmost_normalization with (n := n).
  - exact GOOD.
  - eapply forest_valid_roots; [exact GOOD | exact VALID].
  - eapply forest_valid_yield. exact VALID.
  - exact DERIVES.
Qed.

Lemma tree_valid_rm_derives (tau : raw_parse_tree N T)
  (GOOD : isCFG G)
  (VALID : tree_valid tau)
  : rtc (rm_derive G) [tree_root tau] (map inr (yield tau)).
Proof.
  assert (FOREST : forest_valid [tau]) by now econs; [ | econs].
  obtain DERIVES with GOOD FOREST by forest_valid_rm_derives.
  change (rtc (rm_derive G) [tree_root tau] (map inr (yield tau ++ []))) in DERIVES.
  now rewrite L.app_nil_r in DERIVES.
Qed.

Lemma forest_head_context (alpha : list Sigma) (tau : raw_parse_tree N T) (taus : raw_parse_forest N T) (z : list (T_aug T))
  (GOOD : isCFG G)
  (VALID : forest_valid taus)
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (ROOT : L.In (tree_root tau) (vocabulary (G_aug G)))
  (Z : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z)
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ tree_root tau :: forest_roots taus ++ map inr z))
  : rtc (rm_derive G) [inl start_symbol'] (alpha ++ tree_root tau :: map inr (yield taus ++ z)).
Proof.
  obtain DERIVES with GOOD VALID by forest_valid_rm_derives.
  pose proof (rm_derives_closure G [] _ _ z (L.Forall_nil _) Z DERIVES) as [_ SUFFIX].
  assert (ALPHA' : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ [tree_root tau])).
  { rewrite L.Forall_app. split; [exact ALPHA | ]. econs; [exact ROOT | econs]. }
  assert (EMPTY : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) []) by econs.
  obtain [PREFIX _] with ALPHA' EMPTY SUFFIX by rm_derives_closure.
  rewrite !word_terminal_string, <- !L.app_assoc in PREFIX.
  eapply rtc_trans; [exact CONTEXT | ]. rewrite L.map_app. exact PREFIX.
Qed.

Lemma forest_roots_singleton (taus : raw_parse_forest N T) (X : Sigma)
  (ROOTS : forest_roots taus = [X])
  : exists tau, taus = [tau] /\ tree_root tau = X.
Proof.
  destruct taus as [ | tau taus]; [discriminate | ].
  destruct taus as [ | tau' taus]; [ | discriminate].
  exists tau. split; [reflexivity | ]. now injection ROOTS.
Qed.

Corollary yield_forest_insert (taus : raw_parse_forest N T) (tau : raw_parse_tree N T) (taus' : raw_parse_forest N T)
  : yield (taus ++ tau :: taus') = yield taus ++ yield tau ++ yield taus'.
Proof.
  unfold raw_parse_forest. rewrite yield_forest_app. reflexivity.
Qed.

Variant forest_fold (A : N_aug N) (n : nat) : raw_parse_forest N T -> raw_parse_forest N T -> Prop :=
  | forest_fold_intro (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T) (taus'' : raw_parse_forest N T)
    (PREFIX : length taus = n)
    : forest_fold A n (taus ++ taus' ++ taus'') (taus ++ PtNode A taus' :: taus'').

Lemma forest_fold_injective (A : N_aug N) (n : nat) (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T) (taus'' : raw_parse_forest N T) (taus''' : raw_parse_forest N T)
  (FOLD : forest_fold A n taus taus'')
  (FOLD' : forest_fold A n taus' taus''')
  (SAME : taus'' = taus''')
  : taus = taus'.
Proof.
  revert taus' taus''' FOLD' SAME. destruct FOLD as [taus taus' taus'' PREFIX].
  intros taus''' taus'''' FOLD' SAME. destruct FOLD' as [taus''' taus'''' taus''''' PREFIX'].
  assert (LENGTH : length taus = length taus''') by congruence.
  obtain [SAME' SAME''] with SAME LENGTH by L.app_eq_length_inv.
  injection SAME'' as SAME'' SAME'''. now subst taus''' taus'''' taus'''''.
Qed.

Lemma forest_fold_exists (alpha : list Sigma) (beta : list Sigma) (A : N_aug N) (omega : list Sigma) (taus : raw_parse_forest N T)
  (RULE : L.In (A, omega) (production_rules (G_aug G)))
  (VALID : forest_valid taus)
  (ROOTS : forest_roots taus = alpha ++ omega ++ beta)
  : exists taus', forest_valid taus' /\ forest_roots taus' = alpha ++ inl A :: beta /\ yield taus' = yield taus /\ forest_fold A (length alpha) taus taus'.
Proof.
  obtain (taus' & taus'' & EQ & ROOTS' & ROOTS'') with ROOTS by forest_roots_split.
  obtain (taus''' & taus'''' & EQ' & ROOTS''' & ROOTS'''') with ROOTS'' by forest_roots_split.
  subst taus taus''. rewrite !forest_valid_app in VALID. destruct VALID as (VALID' & VALID''' & VALID'''').
  exists (taus' ++ PtNode A taus''' :: taus''''). splits.
  - rewrite forest_valid_app. split; [exact VALID' | ]. econs; [ | exact VALID''''].
    econs; [now rewrite ROOTS''' | exact VALID'''].
  - rewrite forest_roots_app, forest_roots_cons, tree_root_node, ROOTS', ROOTS''''. reflexivity.
  - unfold raw_parse_forest. rewrite !yield_forest_app. f_equal.
  - econs. pose proof (f_equal (@length Sigma) ROOTS') as LENGTH.
    unfold forest_roots in LENGTH. now rewrite L.length_map in LENGTH.
Qed.

Lemma forest_derives_joint (alpha : list Sigma) (beta : list Sigma)
  (DERIVES : rtc (derive G) alpha beta)
  : forall taus, forall taus', forest_valid taus -> forest_valid taus' -> forest_roots taus = beta -> forest_roots taus' = beta -> exists taus'', exists taus''', forest_valid taus'' /\ forest_valid taus''' /\ forest_roots taus'' = alpha /\ forest_roots taus''' = alpha /\ yield taus'' = yield taus /\ yield taus''' = yield taus' /\ (taus'' = taus''' -> taus = taus').
Proof.
  induction DERIVES as [ | beta' beta DERIVES IH STEP]; intros taus taus' VALID VALID' ROOTS ROOTS'.
  - exists taus, taus'. now splits.
  - destruct STEP as [alpha' beta' A omega ALPHA BETA RULE].
    obtain (taus'' & VALID'' & ROOTS'' & YIELD & FOLD) with RULE VALID ROOTS by forest_fold_exists.
    obtain (taus''' & VALID''' & ROOTS''' & YIELD' & FOLD') with RULE VALID' ROOTS' by forest_fold_exists.
    obtain (taus'''' & taus''''' & VALID'''' & VALID''''' & ROOTS'''' & ROOTS''''' & YIELD'' & YIELD''' & INJECTIVE) with VALID'' VALID''' ROOTS'' ROOTS''' by IH.
    exists taus'''', taus'''''. splits; try assumption.
    + now rewrite YIELD'', YIELD.
    + now rewrite YIELD''', YIELD'.
    + intros SAME. obtain SAME' with SAME by INJECTIVE.
      eapply forest_fold_injective; [exact FOLD | exact FOLD' | exact SAME'].
Qed.

Lemma nonstart_tree_source_yield (tau : raw_parse_tree N T) (A : N_aug N)
  (GOOD : isCFG G)
  (VALID : tree_valid tau)
  (ROOT : tree_root tau = inl A)
  (SOURCE : A ≠ start_symbol')
  : exists x, yield tau = map of_T x.
Proof.
  obtain DERIVES with GOOD VALID by tree_valid_derives. rewrite ROOT in DERIVES.
  assert (START : ~ L.In (inl start_symbol') ([inl A] : list Sigma)).
  { intros [SAME | []]. injection SAME as SAME. exact (SOURCE SAME). }
  assert (END : ~ L.In (inr EOF) ([inl A] : list Sigma)) by now intros [SAME | []].
  obtain FRESH with DERIVES START END by EOF_fresh_preserved.
  assert (FRESH' : ~ L.In EOF (yield tau)).
  { intros IN. apply FRESH. eapply L.in_map. exact IN. }
  now eapply fresh_terminal_word_source.
Qed.

Variant tree_child : raw_parse_tree N T -> raw_parse_tree N T -> Prop :=
  | tree_child_intro (A : N_aug N) (taus : raw_parse_forest N T) (tau : raw_parse_tree N T)
    (MEMBER : L.In tau taus)
    : tree_child (PtNode A taus) tau.

Lemma valid_tree_child_sn
  : (forall tau, tree_valid tau -> SN.sn tree_child tau) /\ (forall taus, forest_valid taus -> forall tau, L.In tau taus -> SN.sn tree_child tau).
Proof.
  apply tree_forest_valid_ind.
  - intros t TERMINAL. econs. intros tau CHILD. inv CHILD.
  - intros A taus RULE FOREST IH. econs. intros tau CHILD. inv CHILD.
    eapply IH. exact MEMBER.
  - intros tau MEMBER. contradiction.
  - intros tau taus TREE IH FOREST IH' tau' [EQ | MEMBER].
    + now subst tau'.
    + eapply IH'. exact MEMBER.
Qed.

Variant forest_reduction : raw_parse_forest N T -> raw_parse_forest N T -> Prop :=
  | forest_reduction_intro (A : N_aug N) (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
    : forest_reduction (taus ++ taus') (taus ++ [PtNode A taus']).

Variant forest_growth (tau : raw_parse_tree N T) : raw_parse_forest N T -> Prop :=
  | forest_growth_inside (tau' : raw_parse_tree N T) (taus : raw_parse_forest N T)
    (INSIDE : positive_steps tree_child tau' tau)
    : forest_growth tau (tau' :: taus)
  | forest_growth_after (taus : raw_parse_forest N T)
    (NONEMPTY : taus ≠ [])
    : forest_growth tau (tau :: taus).

Lemma forest_reduction_growth (tau : raw_parse_tree N T) (taus : raw_parse_forest N T)
  (STEP : forest_reduction [tau] taus)
  : forest_growth tau taus.
Proof.
  inv STEP. rename taus0 into taus''. destruct taus'' as [ | tau' taus''']; simpl in *.
  - subst taus'. eapply forest_growth_inside. eapply positive_steps_once. econs. now left.
  - injection H0 as <- EMPTY. obtain [-> ->] with EMPTY by L.app_eq_nil. eapply forest_growth_after. discriminate.
Qed.

Lemma forest_growth_preserved (tau : raw_parse_tree N T) (taus : raw_parse_forest N T) (taus' : raw_parse_forest N T)
  (GROWTH : forest_growth tau taus)
  (STEP : forest_reduction taus taus')
  : forest_growth tau taus'.
Proof.
  destruct STEP as [A taus'' taus'''].
  destruct taus'' as [ | tau' taus'']; simpl in *.
  - destruct GROWTH as [tau' taus'' INSIDE | taus'' NONEMPTY].
    + eapply forest_growth_inside. eapply positive_steps_cons; [ | exact INSIDE]. econs. now left.
    + eapply forest_growth_inside. eapply positive_steps_once. econs. now left.
  - inv GROWTH.
    + eapply forest_growth_inside. exact INSIDE.
    + eapply forest_growth_after. intros EMPTY.
      obtain [_ EMPTY'] with EMPTY by L.app_eq_nil. discriminate.
Qed.

Lemma forest_reductions_growth (tau : raw_parse_tree N T) (tau' : raw_parse_tree N T)
  (STEPS : positive_steps forest_reduction [tau] [tau'])
  : positive_steps tree_child tau' tau.
Proof.
  destruct STEPS as [taus FIRST REST].
  obtain GROWTH with FIRST by forest_reduction_growth.
  assert (FINAL : forest_growth tau [tau']).
  { revert GROWTH. induction REST as [ | taus' taus'' REST IH STEP]; intros GROWTH.
    - exact GROWTH.
    - eapply forest_growth_preserved; [now eapply IH | exact STEP].
  }
  inv FINAL; [exact INSIDE | contradiction].
Qed.

End PARSE_TREES.

Section PRODUCTIVITY_AND_NULLABILITY.

Context `(G : CFG.t).

#[local] Abbreviation N' := (N_aug N).
#[local] Abbreviation T' := (T_aug T).
#[local] Abbreviation V' := (V (G := G_aug G)).
#[local] Abbreviation P' := (P (G := G_aug G)).

#[local] Notation "gamma ⇒* gamma'" := (rtc (derive G) gamma gamma') : type_scope.
#[local] Notation "gamma ⇒^[ n ] gamma'" := (rtcn (derive G) n gamma gamma') : type_scope.

Definition isProductive (gamma : list V') : Prop :=
  exists z : list T', z ∈* terminal_symbols (G_aug G) /\ gamma ⇒* ↑z.

Definition isAllProductive : Prop :=
  forall A : N', L.In A (nonterminal_symbols (G_aug G)) -> isProductive (↑A).

Inductive generating : N' -> Prop :=
  | generating_intro (A : N') (omega : list V')
    (H_rho : L.In (A, omega) (production_rules (G_aug G)))
    (H_omega : generating_star omega)
    : generating A
with generating_star : list V' -> Prop :=
  | generating_star_nil
    : generating_star []
  | generating_star_terminal (t : T') (gamma : list V')
    (H_t : L.In t (terminal_symbols (G_aug G)))
    (H_gamma : generating_star gamma)
    : generating_star (↑t ++ gamma)
  | generating_star_nonterminal (A : N') (gamma : list V')
    (H_A : generating A)
    (H_gamma : generating_star gamma)
    : generating_star (↑A ++ gamma).

Scheme generating_rule_ind := Minimality for generating Sort Prop
  with generating_star_rule_ind := Minimality for generating_star Sort Prop.

Combined Scheme generating_mutual_ind from generating_rule_ind, generating_star_rule_ind.

Lemma generating_star_iff (gamma : list V')
  : generating_star gamma <-> (forall X : V', L.In X gamma -> either generating (fun t => L.In t (terminal_symbols (G_aug G))) X).
Proof.
  simpl either. split.
  - intros GEN. induction GEN as [ | t gamma H_t H_gamma IH | A gamma H_A H_gamma IH]; intros X IN.
    + contradiction.
    + destruct IN as [EQ | IN]; [now subst X | now eapply IH].
    + destruct IN as [EQ | IN]; [now subst X | now eapply IH].
  - induction gamma as [ | X gamma IH]; intros H_gamma.
    + econs 1.
    + assert (GEN : generating_star gamma) by now eapply IH; i; eapply H_gamma; right.
      assert (IN_X : L.In X (X :: gamma)) by now left. obtain H_X with IN_X by H_gamma. destruct X as [A | t].
      * eapply generating_star_nonterminal with (A := A) (gamma := gamma); eauto.
      * eapply generating_star_terminal with (t := t) (gamma := gamma); eauto.
Qed.

Lemma generating_in_nonterminal_symbols (A : N')
  (H_G : isCFG G)
  (GEN : generating A)
  : L.In A (nonterminal_symbols (G_aug G)).
Proof.
  destruct GEN as [A omega H_rho H_omega]. obtain [_ RULES] with H_G by G_aug_isCFG.
  eapply RULES; eauto.
Qed.

Lemma generating_implies_productive
  (H_G : isCFG G)
  : (forall A : N', generating A -> isProductive (↑A)) /\ (forall gamma : list V', generating_star gamma -> isProductive gamma).
Proof.
  eapply generating_mutual_ind.
  - intros A omega H_rho _ (z & H_z & DERIVES). exists z. split; eauto.
    eapply rtc_cons; eauto. now rewrite derive_singleton_iff.
  - exists []. split; eauto. econs 1.
  - intros t gamma H_t _ (z & H_z & DERIVES). exists (t :: z). split; eauto.
    change (↑t ++ gamma ⇒* ↑t ++ ↑z). eapply derives_closure with (alpha := ↑t); eauto.
    econs; eauto. now rewrite in_vocabulary_iff.
  - intros A gamma H_A (z1 & H_z1 & DERIVES1) _ (z2 & H_z2 & DERIVES2). exists (z1 ++ z2). rewrite L.Forall_app, word_app. split; eauto.
    transitivity (↑A ++ ↑z2).
    + eapply derives_closure with (alpha := ↑A); eauto.
      econs; eauto. rewrite in_vocabulary_iff. eapply generating_in_nonterminal_symbols; eauto.
    + eapply derives_closure with (alpha := ↑z2) (beta := ↑A); eauto using terminal_string_in_vocabulary.
Qed.

Lemma productive_implies_generating (n : nat)
  (H_G : isCFG G)
  : forall gamma : list V', forall z : list T', gamma ∈* vocabulary (G_aug G) -> gamma ⇒^[ n ] ↑z -> generating_star gamma.
Proof.
  obtain [_ RULES] with H_G by G_aug_isCFG. induction (lt_wf n) as [n _ IH].
  enough (BOUNDED : forall gamma : list V', forall n' : nat, forall z : list T', n' <= n -> gamma ∈* vocabulary (G_aug G) -> gamma ⇒^[ n' ] ↑z -> generating_star gamma).
  { intros gamma z. eapply BOUNDED. reflexivity. }
  induction gamma as [ | X gamma IH_gamma]; intros n' z LE H_gamma DERIVES.
  - econs 1.
  - pose proof (splitting G _ [X] gamma _ DERIVES) as (alpha' & beta' & n1 & n2 & EQ & H_n' & DERIVES1 & DERIVES2).
    obtain (z1 & z2 & EQ_z & EQ1 & EQ2) with EQ by word_terminal_string_eq_app. subst z alpha' beta'.
    rewrite L.Forall_cons_iff, in_vocabulary_iff in H_gamma. destruct H_gamma as [H_X H_gamma].
    assert (GEN : generating_star gamma) by now eapply IH_gamma with (n' := n2); eauto; lia.
    destruct X as [A | t].
    + eapply generating_star_nonterminal with (A := A) (gamma := gamma); eauto.
      pose proof (nonterminal_derives_inv G _ A _ DERIVES1) as (n1' & omega & H_n1 & H_rho & DERIVES1').
      obtain [_ H_omega] with H_rho by RULES.
      econs; eauto. eapply IH with (y := n1'); eauto. lia.
    + eapply generating_star_terminal with (t := t) (gamma := gamma); eauto.
Qed.

Theorem generating_iff_productive
  (H_G : isCFG G)
  : (forall A : N', L.In A (nonterminal_symbols (G_aug G)) -> (generating A <-> isProductive (↑A))) /\ (forall gamma : list V', gamma ∈* vocabulary (G_aug G) -> (generating_star gamma <-> isProductive gamma)).
Proof.
  obtain [SOUND SOUND'] with H_G by generating_implies_productive.
  assert (COMPLETE : forall gamma : list V', gamma ∈* vocabulary (G_aug G) -> isProductive gamma -> generating_star gamma).
  { intros gamma H_gamma (z & H_z & DERIVES). rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES].
    eapply productive_implies_generating; eauto.
  }
  split.
  - intros A H_A. split; eauto. intros PROD.
    assert (GEN : generating_star (↑A)).
    { eapply COMPLETE; eauto. econs; eauto. now rewrite in_vocabulary_iff. }
    rewrite generating_star_iff in GEN. eapply GEN with (X := inl A). now left.
  - intros gamma H_gamma. split; eauto.
Qed.

Context {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

Definition production_step (ok : fset N' -> V' -> bool) : fset N' -> fset N' :=
  let HACK go := go (production_rules (G_aug G)) (nonterminal_symbols (G_aug G)) in
  HACK $ fun rules => fun symbols => fun As =>
  let HACK go := go (FS.fromList (L.mapMaybe (fun rho => if L.forallb (ok As) (snd rho) then Some (fst rho) else None) rules)) in
  HACK $ fun enabled => FS.union As (FS.fromList (L.filter (fun A => FS.mem A enabled) symbols)).

Lemma in_production_step_iff (ok : fset N' -> V' -> bool) (As : fset N') (A : N')
  : (A ∈ FSet.data (production_step ok As))%list <-> ((A ∈ FSet.data As)%list \/ (L.In A (nonterminal_symbols (G_aug G)) /\ (exists omega : list V', L.In (A, omega) (production_rules (G_aug G)) /\ (forall X : V', L.In X omega -> ok As X = true)))).
Proof.
  unfold production_step. cbv beta zeta delta [B.dollar].
  rewrite FS.in_union_eq_iff, FS.in_fromList_eq_iff, L.filter_In, FS.mem_eq_spec, FS.in_fromList_eq_iff, L.in_mapMaybe_iff. split.
  - intros [IN | [IN ([A' omega] & RULE & ENABLED)]]; [now left | ].
    simpl in ENABLED. destruct (L.forallb (ok As) omega) eqn: OK; [ | discriminate].
    inv ENABLED. rewrite L.forallb_forall in OK.
    right. split; [exact IN | ]. now exists omega.
  - intros [IN | [IN (omega & RULE & OK)]]; [now left | ].
    right. split; [exact IN | ]. exists (A, omega). split; [exact RULE | ].
    assert (ENABLED : L.forallb (ok As) omega = true) by now rewrite L.forallb_forall.
    simpl. now rewrite ENABLED.
Qed.

Lemma production_step_spec (ok : fset N' -> V' -> bool)
  (OK_MON : forall As : fset N', forall As' : fset N', forall X : V', (forall A : N', (A ∈ FSet.data As)%list -> (A ∈ FSet.data As')%list) -> ok As X = true -> ok As' X = true)
  : (forall As : fset N', (forall A : N', (A ∈ FSet.data As)%list -> L.In A (nonterminal_symbols (G_aug G))) -> forall A : N', (A ∈ FSet.data (production_step ok As))%list -> L.In A (nonterminal_symbols (G_aug G))) /\ isMonotonicOn (nonterminal_symbols (G_aug G)) (production_step ok) /\ isProgressiveOn (nonterminal_symbols (G_aug G)) (production_step ok).
Proof.
  splits.
  - intros As H_As A IN. rewrite in_production_step_iff in IN.
    destruct IN as [IN | [IN _]]; eauto.
  - intros As As' _ _ SUBSET A IN. rewrite in_production_step_iff in *.
    destruct IN as [IN | [IN (omega & H_rho & H_omega)]]; eauto.
    right. esplits; eauto.
  - intros As _ A IN. rewrite in_production_step_iff. eauto.
Qed.

Definition generating_step : fset N' -> fset N' :=
  let HACK go := go (FS.fromList (terminal_symbols (G_aug G))) in
  HACK $ fun ts => production_step (fun As => either (fun A => FS.mem A As) (fun t => FS.mem t ts)).

Lemma in_generating_step_iff (As : fset N') (A : N')
  : (A ∈ FSet.data (generating_step As))%list <-> ((A ∈ FSet.data As)%list \/ (L.In A (nonterminal_symbols (G_aug G)) /\ (exists omega : list V', L.In (A, omega) (production_rules (G_aug G)) /\ (forall X : V', L.In X omega -> either (fun B => (B ∈ FSet.data As)%list) (fun t => L.In t (terminal_symbols (G_aug G))) X)))).
Proof.
  unfold generating_step. cbv beta zeta delta [B.dollar]. rewrite in_production_step_iff. split.
  - intros [IN | [IN (omega & H_rho & H_omega)]]; eauto.
    right. esplits; eauto. intros [B | t] H_X; apply H_omega in H_X.
    + change (FS.mem B As = true) in H_X. now rewrite FS.mem_eq_spec in H_X.
    + change (FS.mem t (FS.fromList (terminal_symbols (G_aug G))) = true) in H_X.
      now rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff in H_X.
  - intros [IN | [IN (omega & H_rho & H_omega)]]; eauto.
    right. esplits; eauto. intros [B | t] H_X; apply H_omega in H_X.
    + change (FS.mem B As = true). now rewrite FS.mem_eq_spec.
    + change (FS.mem t (FS.fromList (terminal_symbols (G_aug G))) = true).
      now rewrite FS.mem_eq_spec, FS.in_fromList_eq_iff.
Qed.

Definition generating_nonterminals : fset N' :=
  iter (length (nonterminal_symbols (G_aug G))) generating_step FS.empty.

Theorem generating_by_bounded_iteration
  (H_G : isCFG G)
  : isLfpOn (nonterminal_symbols (G_aug G)) generating_step generating_nonterminals /\ (forall A : N', (A ∈ FSet.data generating_nonterminals)%list <-> generating A).
Proof.
  assert (LFP : isLfpOn (nonterminal_symbols (G_aug G)) generating_step generating_nonterminals).
  { unfold generating_nonterminals, generating_step.
    pose proof (production_step_spec (fun As : fset N' => fun X : V' => either (fun B => FS.mem B As) (fun t => FS.mem t (FS.fromList (terminal_symbols (G_aug G)))) X)) as (RANGE & MON & PROG).
    - intros As As' [B | t] SUBSET H_OBS; [ | exact H_OBS].
      change (FS.mem B As = true) in H_OBS. change (FS.mem B As' = true).
      rewrite FS.mem_eq_spec in *. eauto.
    - eapply bounded_iteration; eauto.
  }
  split; eauto. intros A. split.
  - revert A. unfold generating_nonterminals. eapply iter_invariant with (P := fun As : fset N' => forall A : N', (A ∈ FSet.data As)%list -> generating A).
    + intros As H_As A IN. rewrite in_generating_step_iff in IN.
      destruct IN as [IN | [_ (omega & H_rho & H_omega)]]; eauto.
      econs; eauto. rewrite generating_star_iff.
      intros X H_X. apply H_omega in H_X. destruct X as [B | t]; simpl in *; eauto.
    + intros A IN. now rewrite FS.in_empty_eq_iff in IN.
  - revert A. destruct LFP as [FIXED _]. obtain [_ RULES] with H_G by G_aug_isCFG.
    enough (COMPLETE : (forall A : N', generating A -> (A ∈ FSet.data generating_nonterminals)%list) /\ (forall gamma : list V', generating_star gamma -> forall X : V', L.In X gamma -> either (fun B => (B ∈ FSet.data generating_nonterminals)%list) (fun t => L.In t (terminal_symbols (G_aug G))) X)) by exact (proj1 COMPLETE).
    eapply generating_mutual_ind.
    + intros A omega H_rho _ H_omega. rewrite <- FIXED, in_generating_step_iff. right. split; eauto.
      eapply RULES; eauto.
    + intros X [].
    + intros t gamma H_t _ IH X [EQ | IN]; [now subst X | now eapply IH].
    + intros A gamma _ IH_A _ IH X [EQ | IN]; [now subst X | now eapply IH].
Qed.

Definition isNullable (gamma : list V') : Prop :=
  gamma ⇒* [].

Definition nullables : ensemble N' :=
  { A : N' | L.In A (nonterminal_symbols (G_aug G)) /\ isNullable (↑A) }%function.

Lemma nullables_implies_nullable (gamma : list V')
  (H_gamma : gamma ∈* vocabulary (G_aug G))
  (NULL : forall X : V', L.In X gamma -> either (fun A => A \in nullables) (fun _ => False) X)
  : isNullable gamma.
Proof.
  induction H_gamma as [ | X gamma H_X H_gamma IH].
  - econs 1.
  - assert (H_null : either (fun A => A \in nullables) (fun _ => False) X) by now eapply NULL; left.
    destruct X as [A | t]; simpl either in H_null; [destruct H_null as [_ H_null] | contradiction].
    unfold isNullable. transitivity gamma.
    + now obtain [_ ?] with H_gamma H_null by derives_closure.
    + eapply IH. i. eapply NULL. now right.
Qed.

Lemma nullable_implies_nullables (n : nat) (gamma : list V')
  (H_gamma : gamma ∈* vocabulary (G_aug G))
  (DERIVES : gamma ⇒^[ n ] [])
  : forall X : V', L.In X gamma -> (exists A : N', exists m : nat, X = inl A /\ L.In A (nonterminal_symbols (G_aug G)) /\ m <= n /\ ↑A ⇒^[ m ] []).
Proof.
  revert n DERIVES. induction H_gamma as [ | X gamma H_X H_gamma IH]; intros n DERIVES X' IN.
  - contradiction.
  - pose proof (splitting G _ [X] gamma _ DERIVES) as (alpha' & beta' & n1 & n2 & EQ & H_n & DERIVES1 & DERIVES2).
    symmetry in EQ. apply app_eq_nil in EQ. destruct EQ as [EQ1 EQ2]. subst alpha' beta'.
    destruct IN as [EQ | IN].
    + subst X'. rewrite in_vocabulary_iff in H_X. destruct X as [A | t].
      * exists A, n1. splits; eauto. lia.
      * pose proof (terminal_string_derives_inv G _ [t] _ DERIVES1) as [_ EQ]. discriminate.
    + obtain (A & m & EQ & H_A & LE & DERIVES') with DERIVES2 IN by IH.
      exists A, m. splits; eauto. lia.
Qed.

Definition nullable_step : fset N' -> fset N' :=
  production_step $ fun As : fset N' => fun X : V' =>
  match X with
  | inl B => FS.mem B As
  | inr t => false
  end.

Lemma in_nullable_step_iff (As : fset N') (A : N')
  : (A ∈ FSet.data (nullable_step As))%list <-> ((A ∈ FSet.data As)%list \/ (L.In A (nonterminal_symbols (G_aug G)) /\ (exists omega : list V', L.In (A, omega) (production_rules (G_aug G)) /\ (forall X : V', L.In X omega -> either (fun B => (B ∈ FSet.data As)%list) (fun _ => False) X)))).
Proof.
  unfold nullable_step, B.dollar. rewrite in_production_step_iff. split.
  - intros [IN | [IN (omega & H_rho & H_omega)]]; eauto.
    right. esplits; eauto. intros [B | t] H_X; apply H_omega in H_X; simpl either; cbv beta iota in H_X.
    + now rewrite FS.mem_eq_spec in H_X.
    + discriminate.
  - intros [IN | [IN (omega & H_rho & H_omega)]]; eauto.
    right. esplits; eauto. intros [B | t] H_X; apply H_omega in H_X; simpl either in H_X; cbv beta iota.
    + now rewrite FS.mem_eq_spec.
    + contradiction.
Qed.

Definition nullable_nonterminals : fset N' :=
  iter (length (nonterminal_symbols (G_aug G))) nullable_step FS.empty.

Lemma nullables_below_prefixedpoint (n : nat) (As : fset N')
  (H_G : isCFG G)
  (PREFIXED : forall A : N', (A ∈ FSet.data (nullable_step As))%list -> (A ∈ FSet.data As)%list)
  : forall A : N', L.In A (nonterminal_symbols (G_aug G)) -> ↑A ⇒^[ n ] [] -> (A ∈ FSet.data As)%list.
Proof.
  obtain [_ RULES] with H_G by G_aug_isCFG. induction (lt_wf n) as [n _ IH]. intros A H_A DERIVES.
  pose proof (nonterminal_derives_inv G _ A [] DERIVES) as (n' & omega & H_n & H_rho & DERIVES').
  obtain [_ H_omega] with H_rho by RULES.
  eapply PREFIXED. rewrite in_nullable_step_iff. right. esplits; eauto.
  intros X IN.
  obtain (B & m & EQ & H_B & LE & DERIVES'') with H_omega DERIVES' IN by nullable_implies_nullables.
  subst X. eapply IH with (y := m); eauto. lia.
Qed.

Theorem nullable_correct
  (H_G : isCFG G)
  : (forall gamma : list V', gamma ∈* vocabulary (G_aug G) -> (isNullable gamma <-> (forall X : V', L.In X gamma -> either (fun A => A \in nullables) (fun _ => False) X))) /\ isLfpOn (nonterminal_symbols (G_aug G)) nullable_step nullable_nonterminals /\ (forall A : N', (A ∈ FSet.data nullable_nonterminals)%list <-> A \in nullables).
Proof.
  assert (LFP : isLfpOn (nonterminal_symbols (G_aug G)) nullable_step nullable_nonterminals).
  { unfold nullable_nonterminals, nullable_step, B.dollar.
    pose proof (production_step_spec (fun As : fset N' => fun X : V' => either (fun B => FS.mem B As) (fun _ => false) X)) as (RANGE & MON & PROG).
    - intros As As' [B | t] SUBSET H_OBS; [ | exact H_OBS].
      change (FS.mem B As = true) in H_OBS. change (FS.mem B As' = true).
      rewrite FS.mem_eq_spec in *. eauto.
    - eapply bounded_iteration; eauto.
  }
  obtain [_ RULES] with H_G by G_aug_isCFG. splits; eauto.
  - intros gamma H_gamma. split; eauto using nullables_implies_nullable. intros NULL X IN.
    unfold isNullable in NULL. rewrite rtc_iff_rtcn in NULL. destruct NULL as [n DERIVES].
    obtain (A & m & EQ & H_A & _ & DERIVES') with H_gamma DERIVES IN by nullable_implies_nullables. subst X.
    split; eauto. unfold isNullable. rewrite rtc_iff_rtcn. eauto.
  - intros A. split.
    + revert A. unfold nullable_nonterminals. eapply iter_invariant with (P := fun As : fset N' => forall A : N', (A ∈ FSet.data As)%list -> A \in nullables).
      * intros As H_As A IN. rewrite in_nullable_step_iff in IN.
        destruct IN as [IN | [H_A (omega & H_rho & H_omega)]]; eauto.
        obtain [_ H_omega'] with H_rho by RULES.
        split; eauto. unfold isNullable. eapply rtc_cons with (y := omega); [now rewrite derive_singleton_iff | ].
        eapply nullables_implies_nullable; eauto.
        intros X H_X. apply H_omega in H_X. destruct X as [B | t]; simpl in *; eauto.
      * intros A IN. now rewrite FS.in_empty_eq_iff in IN.
    + intros [H_A NULL]. unfold isNullable in NULL. rewrite rtc_iff_rtcn in NULL. destruct NULL as [n DERIVES].
      eapply nullables_below_prefixedpoint; eauto.
      i. now rewrite_prj1 <- LFP.
Qed.

Corollary nullable_context_erasure (alpha : list V') (gamma : list V') (beta : list V')
  (H_alpha : alpha ∈* vocabulary (G_aug G))
  (H_beta : beta ∈* vocabulary (G_aug G))
  (NULL : isNullable gamma)
  : alpha ++ gamma ++ beta ⇒* alpha ++ beta.
Proof.
  obtain [_ DERIVES] with H_beta NULL by derives_closure.
  now obtain [? _] with H_alpha DERIVES by derives_closure.
Qed.

End PRODUCTIVITY_AND_NULLABILITY.

#[global]
Instance N_aug_hasEqDec {N : Type}
  (N_hasEqDec : hasEqDec N)
  : hasEqDec (N_aug N).
Proof.
  red in N_hasEqDec |- *. decide equality.
Defined.

#[global]
Instance T_aug_hasEqDec {T : Type}
  (T_hasEqDec : hasEqDec T)
  : hasEqDec (T_aug T).
Proof.
  red in T_hasEqDec |- *. decide equality.
Defined.

Module TreeCheck.

Section CHECK.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Fixpoint tree_validb (tau : raw_parse_tree N T) : bool :=
  match tau with
  | PtLeaf t => L.memberb t (terminal_symbols (G_aug G))
  | PtNode A taus => L.memberb (A, forest_roots taus) (production_rules (G_aug G)) && L.forallb tree_validb taus
  end.

Lemma tree_validb_sound (tau : raw_parse_tree N T)
  (CHECK : tree_validb tau = true)
  : tree_valid G tau.
Proof.
  revert tau CHECK. fix IH 1. intros [t | A taus] CHECK; simpl in CHECK.
  - econs. now rewrite <- L.memberb_spec.
  - rewrite Bool.andb_true_iff in CHECK. destruct CHECK as [RULE CHILDREN].
    econs; [now rewrite <- L.memberb_spec | ].
    clear RULE. induction taus as [ | tau taus IH']; simpl in CHILDREN.
    + econs.
    + rewrite Bool.andb_true_iff in CHILDREN. destruct CHILDREN as [TREE FOREST].
      econs; [now apply IH | now apply IH'].
Qed.

Lemma tree_forest_validb_complete
  : (forall tau : raw_parse_tree N T, tree_valid G tau -> tree_validb tau = true) /\ (forall taus : raw_parse_forest N T, forest_valid G taus -> L.forallb tree_validb taus = true).
Proof.
  apply tree_forest_valid_ind.
  - intros t TERMINAL. change (L.memberb t (terminal_symbols (G_aug G)) = true).
    now rewrite L.memberb_spec.
  - intros A taus RULE CHILDREN IH. change (L.memberb (A, forest_roots taus) (production_rules (G_aug G)) && L.forallb tree_validb taus = true).
    rewrite Bool.andb_true_iff, L.memberb_spec. now split.
  - reflexivity.
  - intros tau taus TREE IH FOREST IH'. change (tree_validb tau && L.forallb tree_validb taus = true).
    now rewrite Bool.andb_true_iff.
Qed.

Corollary tree_validb_spec (tau : raw_parse_tree N T)
  : tree_validb tau = true <-> tree_valid G tau.
Proof.
  split; [apply tree_validb_sound | apply tree_forest_validb_complete].
Qed.

Definition parse_treeb (x : list T) (tau : raw_parse_tree N T) : bool :=
  tree_validb tau && Prelude.eqb (tree_root tau) (inl (of_N G.(CFG.start_symbol))) && Prelude.eqb (yield tau) (map of_T x).

Theorem parse_treeb_spec (x : list T) (tau : raw_parse_tree N T)
  : parse_treeb x tau = true <-> parse_tree G x tau.
Proof.
  unfold parse_treeb. rewrite !Bool.andb_true_iff, tree_validb_spec, !Prelude.eqb_eq.
  split.
  - intros [[VALID ROOT] YIELD]. econs; assumption.
  - intros [VALID ROOT YIELD]. tauto.
Qed.

End CHECK.

Section EQUALITY.

Context {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Fixpoint tree_eq_dec (tau : raw_parse_tree N T) (tau' : raw_parse_tree N T) : {tau = tau'} + {tau ≠ tau'}.
Proof.
  decide equality.
  - apply T_aug_hasEqDec. exact T_hasEqDec.
  - apply list_hasEqDec. exact tree_eq_dec.
  - apply N_aug_hasEqDec. exact N_hasEqDec.
Defined.

End EQUALITY.

#[global]
Instance raw_parse_tree_hasEqDec {N : Type} {T : Type} {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T} : hasEqDec (raw_parse_tree N T) :=
  tree_eq_dec.

End TreeCheck.

Module Nullable.

Section CONSTRUCTION.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Definition indices : list nat :=
  L.seq 0 (length (nonterminal_symbols (G_aug G))).

Definition test : fset nat -> N_aug N -> bool :=
  let HACK go := go (nonterminal_symbols (G_aug G)) in
  HACK $ fun symbols => fun As => fun A => maybe false (fun i => FS.mem i As) (list_index A symbols).

Lemma test_spec (As : fset nat) (A : N_aug N)
  : test As A = true <-> (exists i, list_index A (nonterminal_symbols (G_aug G)) = Some i /\ L.In i (FSet.data As)).
Proof.
  unfold test, B.dollar. destruct (list_index A (nonterminal_symbols (G_aug G))) as [i | ] eqn: INDEX; cbn [maybe B.maybe].
  - rewrite FS.mem_eq_spec. split.
    + eauto.
    + intros (j & EQ & IN). now inv EQ.
  - split.
    + discriminate.
    + intros (i & EQ & IN). discriminate.
Qed.

Definition step : fset nat -> fset nat :=
  let HACK go := go (production_rules (G_aug G)) (nonterminal_symbols (G_aug G)) test indices in
  HACK $ fun rules => fun symbols => fun nullable => fun indices => fun As =>
  let HACK go := go (L.mapMaybe (fun rho => if L.forallb (either (nullable As) (fun _ => false)) (snd rho) then Some (fst rho) else None) rules) in
  HACK $ fun enabled =>
  FS.union As (FS.fromList (L.filter (fun i => maybe false (fun A => L.existsb (Prelude.eqb A) enabled) (L.nth_error symbols i)) indices)).

Lemma step_spec (As : fset nat) (i : nat)
  : L.In i (FSet.data (step As)) <-> (L.In i (FSet.data As) \/ (exists A, exists omega, L.nth_error (nonterminal_symbols (G_aug G)) i = Some A /\ L.In (A, omega) (production_rules (G_aug G)) /\ (forall X, L.In X omega -> either (test As) (fun _ => false) X = true))).
Proof.
  unfold step, B.dollar. rewrite FS.in_union_eq_iff, FS.in_fromList_eq_iff, L.filter_In. split.
  - intros [IN | (IN & OBS)]; [now left | right].
    destruct (L.nth_error (nonterminal_symbols (G_aug G)) i) as [A | ] eqn: INDEX; cbn [maybe B.maybe] in OBS; [ | discriminate].
    rewrite L.existsb_exists in OBS. destruct OBS as (A' & ENABLED & EQ).
    rewrite eqb_eq in EQ. subst A'. rewrite L.in_mapMaybe_iff in ENABLED.
    destruct ENABLED as ([A' omega] & RULE & OBS). cbn [fst snd] in OBS.
    destruct (L.forallb (either (test As) (fun _ => false)) omega) eqn: NULL; [ | discriminate].
    inv OBS. rewrite L.forallb_forall in NULL.
    now exists A, omega.
  - intros [IN | (A & omega & INDEX & RULE & NULL)]; [now left | right]. split.
    + unfold indices. rewrite L.in_seq. split; [lia | ].
      setoid_rewrite <- L.nth_error_Some. congruence.
    + rewrite INDEX. cbn [maybe B.maybe]. rewrite L.existsb_exists. exists A. split; [ | now rewrite eqb_eq].
      rewrite L.in_mapMaybe_iff. exists (A, omega). split; [exact RULE | ].
      assert (ENABLED : L.forallb (either (test As) (fun _ => false)) omega = true) by now rewrite L.forallb_forall.
      cbn [fst snd]. now rewrite ENABLED.
Qed.

Definition nonterminals : fset nat :=
  iter (length indices) step FS.empty.

Lemma nonterminals_lfp
  : isLfpOn indices step nonterminals.
Proof.
  unfold nonterminals. eapply bounded_iteration.
  - intros As RANGE i IN. rewrite step_spec in IN.
    destruct IN as [IN | (A & omega & INDEX & _)]; [now eapply RANGE | ].
    unfold indices. rewrite L.in_seq. split; [lia | ].
    setoid_rewrite <- L.nth_error_Some. congruence.
  - intros As As' _ _ SUBSET i IN. rewrite step_spec in IN |- *.
    destruct IN as [IN | (A & omega & INDEX & RULE & NULL)]; [left; now eapply SUBSET | right].
    exists A, omega. splits; eauto.
    intros [B | t] IN; obtain NULL' with IN by NULL; simpl in NULL' |- *.
    + rewrite test_spec in *. destruct NULL' as (j & LOOKUP & IN'). eauto.
    + discriminate.
  - intros As _ i IN. rewrite step_spec. now left.
Qed.

Lemma nonterminals_sound
  (GOOD : isCFG G)
  : forall i, L.In i (FSet.data nonterminals) -> forall A, L.nth_error (nonterminal_symbols (G_aug G)) i = Some A -> A \in nullables G.
Proof.
  obtain [_ RULES] with GOOD by G_aug_isCFG.
  unfold nonterminals. eapply iter_invariant with (P := fun As : fset nat => forall i, L.In i (FSet.data As) -> forall A, L.nth_error (nonterminal_symbols (G_aug G)) i = Some A -> A \in nullables G).
  - intros As IH i IN A INDEX. rewrite step_spec in IN.
    destruct IN as [IN | (A' & omega & INDEX' & RULE & NULL)]; [eauto | ].
    rewrite INDEX in INDEX'. inv INDEX'. obtain [_ VALID] with RULE by RULES.
    split; [eauto using L.nth_error_In | ].
    unfold isNullable. eapply rtc_cons with (y := omega); [now rewrite derive_singleton_iff | ].
    eapply nullables_implies_nullable; [exact VALID | ].
    intros [B | t] IN; obtain NULL' with IN by NULL; simpl in NULL' |- *.
    + rewrite test_spec in NULL'. destruct NULL' as (j & LOOKUP & IN').
      eapply IH; eauto using list_index_sound.
    + discriminate.
  - intros i IN. now rewrite FS.in_empty_eq_iff in IN.
Qed.

Lemma nonterminals_complete (n : nat)
  (GOOD : isCFG G)
  : forall A, forall i, L.nth_error (nonterminal_symbols (G_aug G)) i = Some A -> rtcn (derive G) n [inl A] [] -> L.In i (FSet.data nonterminals).
Proof.
  obtain [_ RULES] with GOOD by G_aug_isCFG.
  induction (lt_wf n) as [n _ IH]. intros A i INDEX DERIVES.
  pose proof (nonterminal_derives_inv G _ A [] DERIVES) as (n' & omega & EQ & RULE & DERIVES').
  obtain [_ VALID] with RULE by RULES.
  rewrite_prj1 <- nonterminals_lfp. rewrite step_spec. right. exists A, omega. splits; eauto.
  intros X IN. obtain (B & m & EQ_X & DECLARED & LE & DERIVES'') with VALID DERIVES' IN by nullable_implies_nullables.
  subst X. simpl. obtain (j & LOOKUP) with DECLARED by list_index_complete.
  rewrite test_spec. exists j. split; [exact LOOKUP | ].
  eapply IH with (y := m) (A := B); eauto using list_index_sound. lia.
Qed.

Definition nonterminal : N_aug N -> bool :=
  test nonterminals.

Lemma nonterminal_spec (A : N_aug N)
  (GOOD : isCFG G)
  : nonterminal A = true <-> (L.In A (nonterminal_symbols (G_aug G)) /\ isNullable G [inl A]).
Proof.
  unfold nonterminal, B.dollar. rewrite test_spec. split.
  - intros (i & INDEX & IN). eapply nonterminals_sound with (i := i); eauto using list_index_sound.
  - intros [DECLARED NULL]. obtain (i & INDEX) with DECLARED by list_index_complete.
    exists i. split; [exact INDEX | ].
    unfold isNullable in NULL. rewrite rtc_iff_rtcn in NULL. destruct NULL as [n DERIVES].
    eapply nonterminals_complete with (n := n) (A := A); eauto using list_index_sound.
Qed.

Definition word : list Sigma -> bool :=
  L.forallb (either nonterminal (fun _ => false)).

Lemma word_spec (gamma : list Sigma)
  (GOOD : isCFG G)
  (VALID : gamma ∈* vocabulary (G_aug G))
  : word gamma = true <-> isNullable G gamma.
Proof.
  unfold word, B.dollar. rewrite L.forallb_forall. split.
  - intros NULL. eapply nullables_implies_nullable; [exact VALID | ].
    intros [A | t] IN; obtain NULL' with IN by NULL; simpl in NULL' |- *.
    + now rewrite nonterminal_spec in NULL'.
    + discriminate.
  - intros NULL X IN. unfold isNullable in NULL. rewrite rtc_iff_rtcn in NULL. destruct NULL as [n DERIVES].
    obtain (A & m & EQ & DECLARED & LE & DERIVES') with VALID DERIVES IN by nullable_implies_nullables.
    subst X. simpl. rewrite nonterminal_spec by exact GOOD. split; [exact DECLARED | ].
    unfold isNullable. rewrite rtc_iff_rtcn. eauto.
Qed.

Definition occurrences_of (nullable : list Sigma -> bool) : list (N_aug N * list Sigma * N_aug N) :=
  let HACK go := L.flat_map go (production_rules (G_aug G)) in
  HACK $ fun rho =>
  let HACK go := L.mapMaybe go (splits (snd rho)) in
  HACK $ fun '(beta, suffix) =>
  match suffix with
  | inl A :: gamma => if nullable gamma then Some (fst rho, beta, A) else None
  | _ => None
  end.

Definition occurrences : list (N_aug N * list Sigma * N_aug N) :=
  occurrences_of word.

Lemma occurrences_spec (B : N_aug N) (beta : list Sigma) (A : N_aug N)
  : L.In (B, beta, A) occurrences <-> (exists gamma, L.In (B, beta ++ inl A :: gamma) (production_rules (G_aug G)) /\ word gamma = true).
Proof.
  unfold occurrences, occurrences_of, B.dollar. rewrite L.in_flat_map. split.
  - intros ([B' omega] & RULE & IN). rewrite L.in_mapMaybe_iff in IN.
    destruct IN as ([beta' suffix] & SPLIT & OBS). destruct suffix as [ | [A' | t] gamma]; try discriminate.
    destruct (word gamma) eqn: NULL; inv OBS.
    rewrite splits_spec in SPLIT. simpl in SPLIT. subst omega. now exists gamma.
  - intros (gamma & RULE & NULL). exists (B, beta ++ inl A :: gamma). split; [exact RULE | ].
    rewrite L.in_mapMaybe_iff. exists (beta, inl A :: gamma). split.
    + now rewrite splits_spec.
    + simpl. now rewrite NULL.
Qed.

Lemma occurrences_nullable_spec (B : N_aug N) (beta : list Sigma) (A : N_aug N)
  (GOOD : isCFG G)
  : L.In (B, beta, A) occurrences <-> (exists gamma, L.In (B, beta ++ inl A :: gamma) (production_rules (G_aug G)) /\ isNullable G gamma).
Proof.
  rewrite occurrences_spec. obtain [_ RULES] with GOOD by G_aug_isCFG.
  split; intros (gamma & RULE & NULL); exists gamma; split; trivial.
  - obtain [_ VALID] with RULE by RULES. rewrite L.Forall_app, L.Forall_cons_iff in VALID.
    rewrite word_spec in NULL; tauto.
  - obtain [_ VALID] with RULE by RULES. rewrite L.Forall_app, L.Forall_cons_iff in VALID.
    rewrite word_spec; tauto.
Qed.

End CONSTRUCTION.

End Nullable.

Lemma all_productive_word {N : Type} {T : Type} (G : CFG.t N T) (gamma : list (N_aug N + T_aug T))
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma)
  : exists z, L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z /\ rtc (rm_derive G) gamma (map inr z).
Proof.
  assert (GENERATING : generating_star G gamma).
  { rewrite generating_star_iff. rewrite L.Forall_forall in SYMBOLS.
    intros [A | t] IN; obtain SYMBOL with IN by SYMBOLS.
    - rewrite in_vocabulary_iff in SYMBOL. simpl in SYMBOL |- *.
      obtain [NONTERMINAL _] with GOOD by generating_iff_productive.
      eapply NONTERMINAL; eauto.
    - now rewrite in_vocabulary_iff in SYMBOL.
  }
  obtain [_ WORD] with GOOD by generating_implies_productive.
  obtain (z & VALID & DERIVES) with GENERATING by WORD.
  exists z. split; [exact VALID | ].
  rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES].
  rewrite <- word_terminal_string with (G := G). eapply rightmost_normalization; eauto.
Qed.

Lemma nullable_rightmost_context {N : Type} {T : Type} (G : CFG.t N T) (alpha : list (N_aug N + T_aug T)) (gamma : list (N_aug N + T_aug T)) (z : list (T_aug T))
  (GOOD : isCFG G)
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (GAMMA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma)
  (Z : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z)
  (NULL : isNullable G gamma)
  : rtc (rm_derive G) (alpha ++ gamma ++ map inr z) (alpha ++ map inr z).
Proof.
  unfold isNullable in NULL. rewrite rtc_iff_rtcn in NULL. destruct NULL as [n NULL].
  assert (EMPTY : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) []) by econs.
  assert (DERIVES : rtc (rm_derive G) gamma []) by now eapply rightmost_normalization with (z := []) (n := n); eauto.
  pose proof (rm_derives_closure G [] _ _ _ (L.Forall_nil _) Z DERIVES) as [_ SUFFIX].
  obtain [PREFIX _] with ALPHA EMPTY SUFFIX by rm_derives_closure.
  now rewrite !word_terminal_string in PREFIX.
Qed.

Section PRODUCTIVE_FORESTS.

Context {N : Type} {T : Type} (G : CFG.t N T).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Lemma source_terminals (x : list T)
  (TERMINALS : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) (map of_T x))
  : L.Forall (fun t => L.In t (terminal_symbols G)) x.
Proof.
  rewrite L.Forall_map, L.Forall_forall in TERMINALS. rewrite L.Forall_forall.
  intros t IN. obtain TERMINAL with IN by TERMINALS.
  destruct TERMINAL as [EQ | TERMINAL]; [discriminate | ].
  rewrite L.in_map_iff in TERMINAL. destruct TERMINAL as (t' & EQ & DECLARED).
  now injection EQ as <-.
Qed.

Lemma source_productive_forest (alpha : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (START_FRESH : ~ L.In (inl start_symbol') alpha)
  (EOF_FRESH : ~ L.In (inr EOF) alpha)
  : exists x, exists taus, forest_valid G taus /\ forest_roots taus = alpha /\ yield taus = map of_T x /\ L.Forall (fun t => L.In t (terminal_symbols G)) x.
Proof.
  obtain (z & TERMINALS & DERIVES) with GOOD PRODUCTIVE SYMBOLS by all_productive_word.
  obtain DERIVES' with DERIVES by rm_derives_implies_derives.
  obtain FRESH with DERIVES' START_FRESH EOF_FRESH by EOF_fresh_preserved.
  assert (FRESH' : ~ L.In EOF z).
  { intros IN. apply FRESH. now eapply L.in_map. }
  obtain (x & EQ) with FRESH' by fresh_terminal_word_source. subst z.
  obtain (taus & VALID & ROOTS & YIELD) with TERMINALS DERIVES' by derives_forest.
  exists x, taus. splits; try assumption. now eapply source_terminals.
Qed.

Lemma productive_symbol_tree (X : N_aug N + T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOL : L.In X (vocabulary (G_aug G)))
  : exists tau, tree_valid G tau /\ tree_root tau = X.
Proof.
  assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) [X]) by now econs; [ | econs].
  obtain (z & TERMINALS & DERIVES) with GOOD PRODUCTIVE SYMBOLS by all_productive_word.
  obtain DERIVES' with DERIVES by rm_derives_implies_derives.
  obtain (tau & TREE & ROOT & YIELD) with TERMINALS DERIVES' by derives_tree.
  now exists tau.
Qed.

End PRODUCTIVE_FORESTS.

Module LR0Item.

Import DoNotations.
#[local] Open Scope monad_scope.

Definition t : Set :=
  nat * nat.

Definition advance (i : t) : t :=
  (fst i, S (snd i)).

Section ITEMS.

Context {N : Type} {T : Type} (G : CFG.t N T).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Production := (N_aug N * list Sigma)%type.

Definition rules : list Production :=
  production_rules (G_aug G).

Definition rule : t -> option Production :=
  let HACK go := go rules in
  HACK $ fun rhos => fun i => L.nth_error rhos (fst i).

Definition all : list t :=
  let HACK go := let rhos := rules in L.flat_map (go rhos) (L.seq 0 (length rhos)) in
  HACK $ fun rhos => fun r =>
  match L.nth_error rhos r with
  | Some rho => map (fun d => (r, d)) (L.seq 0 (S (length (snd rho))))
  | None => []
  end.

Variant valid (i : t) : Prop :=
  | valid_intro (rho : Production)
    (RULE : rule i = Some rho)
    (BOUND : snd i <= length (snd rho))
    : valid i.

Lemma all_spec (i : t)
  : L.In i all <-> valid i.
Proof.
  destruct i as [r d]. unfold all, rule, B.dollar. rewrite L.in_flat_map. split.
  - intros (r' & IN & IN'). destruct (L.nth_error rules r') as [rho | ] eqn: RULE; [ | contradiction].
    rewrite L.in_map_iff in IN'. destruct IN' as (d' & EQ & IN'). inv EQ.
    rewrite L.in_seq in IN'. econs; [exact RULE | ]. simpl. lia.
  - intros [rho RULE BOUND]. unfold rule, B.dollar in RULE. simpl in RULE, BOUND. exists r. split.
    + rewrite L.in_seq. split; [lia | ].
      setoid_rewrite <- L.nth_error_Some. congruence.
    + rewrite RULE, L.in_map_iff. exists d. rewrite L.in_seq. split; [reflexivity | lia].
Qed.

Definition next : t -> option Sigma :=
  let HACK go := go rule in
  HACK $ fun lookup => fun i => do
    'rho <- lookup i;
    L.nth_error (snd rho) (snd i).

Definition raw (i : t) : option (RawLR0item G) :=
  fmap (fun rho => @mkRawLR0item N T G (fst rho) (L.firstn (snd i) (snd rho)) (L.skipn (snd i) (snd rho))) (rule i).

Lemma next_valid (i : t) (X : Sigma)
  (NEXT : next i = Some X)
  : valid i /\ valid (advance i).
Proof.
  unfold next, B.dollar in NEXT. destruct (rule i) as [rho | ] eqn: RULE; [ | discriminate].
  simpl in NEXT.
  assert (BOUND : snd i < length (snd rho)) by now rewrite <- L.nth_error_Some; congruence.
  split; econs; eauto; simpl; lia.
Qed.

Corollary next_finished (i : t) (rho : Production)
  (RULE : rule i = Some rho)
  (DONE : snd i = length (snd rho))
  : next i = None.
Proof.
  unfold next, B.dollar. rewrite RULE, DONE. setoid_rewrite L.nth_error_None. lia.
Qed.

Corollary initial_item_valid
  : valid (0, 0).
Proof.
  econs; [reflexivity | ]. simpl. lia.
Qed.

Corollary final_item_valid
  : valid (0, 2).
Proof.
  econs; [reflexivity | ]. simpl. lia.
Qed.

Lemma next_EOF (i : t)
  : next i = Some (inr EOF) <-> i = (0, 1).
Proof.
  destruct i as [r d]. split.
  - unfold next, rule, rules, B.dollar. destruct r as [ | r].
    + destruct d as [ | [ | [ | d]]]; simpl; try discriminate. now intros.
    + simpl. unfold V. rewrite L.nth_error_map.
      destruct (L.nth_error G.(CFG.production_rules) r) as [[A rhs] | ] eqn: RULE; simpl; [ | discriminate].
      rewrite L.nth_error_map. destruct (L.nth_error rhs d) as [[B | c] | ]; discriminate.
  - intros EQ. now inv EQ.
Qed.

Lemma rules_succ_nonstart (r : nat) (A : N_aug N) (omega : list Sigma)
  (RULE : L.nth_error rules (S r) = Some (A, omega))
  : A ≠ start_symbol'.
Proof.
  unfold rules in RULE. simpl in RULE. unfold V in RULE. rewrite L.nth_error_map in RULE.
  destruct (L.nth_error G.(CFG.production_rules) r) as [[B omega'] | ]; inv RULE. discriminate.
Qed.

End ITEMS.

Section CLOSURE.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Production := (N_aug N * list Sigma)%type.

Definition starts : N_aug N -> list t :=
  let HACK go := go (L.mapi_from (fun r => fun rho => (r, rho)) 0 (rules G)) in
  HACK $ fun numbered => fun A => L.mapMaybe (fun '(r, rho) => if Prelude.eqb (fst rho) A then Some (r, 0) else None) numbered.

Definition epsilon : t -> list t :=
  let HACK go := go starts (next G) in
  HACK $ fun initial => fun next => fun i =>
  match next i with
  | Some (inl A) => initial A
  | _ => []
  end.

Lemma starts_spec (A : N_aug N) (i : t)
  : L.In i (starts A) <-> (snd i = 0 /\ exists rhs, rule G i = Some (A, rhs)).
Proof.
  unfold starts. cbv beta zeta delta [B.dollar]. rewrite L.in_mapMaybe_iff. split.
  - intros ([r [B omega]] & NUMBER & OBS). rewrite mapi_from_spec in NUMBER.
    destruct NUMBER as (r' & rho & RULE & EQ). simpl in EQ. inv EQ. simpl in OBS.
    destruct (Prelude.eqb B A) eqn: SAME; [ | discriminate].
    rewrite eqb_eq in SAME. inv OBS. split; [reflexivity | ].
    now exists omega.
  - destruct i as [r d]. intros (DOT & omega & RULE). simpl in DOT. subst d.
    exists (r, (A, omega)). split.
    + rewrite mapi_from_spec. exists r, (A, omega). split; [exact RULE | reflexivity].
    + simpl. destruct (Prelude.eqb A A) eqn: SAME; [reflexivity | ].
      rewrite eqb_neq in SAME. contradiction.
Qed.

Lemma epsilon_spec (i : t) (j : t)
  : L.In j (epsilon i) <-> (exists A, next G i = Some (inl A) /\ snd j = 0 /\ exists rhs, rule G j = Some (A, rhs)).
Proof.
  unfold epsilon. cbv beta zeta delta [B.dollar]. destruct (next G i) as [[A | c] | ] eqn: NEXT.
  - rewrite starts_spec. split.
    + intros START. now exists A.
    + intros (B & EQ & START). now inv EQ.
  - split; [intros [] | now intros (B & EQ & _)].
  - split; [intros [] | now intros (B & EQ & _)].
Qed.

Lemma epsilon_in_all (i : t) (j : t)
  (IN : L.In j (epsilon i))
  : L.In j (all G).
Proof.
  rewrite epsilon_spec in IN. destruct IN as (A & NEXT & DOT & rhs & RULE).
  rewrite all_spec. econs; [exact RULE | ]. simpl. lia.
Qed.

Fixpoint shift_add (X : Sigma) (i : t) (groups : list (Sigma * list t)) : list (Sigma * list t) :=
  match groups with
  | [] => [(X, [i])]
  | (Y, I') :: groups' =>
    if Prelude.eqb X Y then (Y, i :: I') :: groups' else (Y, I') :: shift_add X i groups'
  end.

Fixpoint shift_groups (moves : list (Sigma * t)) : list (Sigma * list t) :=
  match moves with
  | [] => []
  | (X, i) :: moves' => shift_add X i (shift_groups moves')
  end.

Lemma shift_add_lookup (X : Sigma) (i : t) (groups : list (Sigma * list t)) (Y : Sigma)
  : maybe [] snd (L.find (fun entry => Prelude.eqb (fst entry) Y) (shift_add X i groups)) = if Prelude.eqb X Y then i :: maybe [] snd (L.find (fun entry => Prelude.eqb (fst entry) Y) groups) else maybe [] snd (L.find (fun entry => Prelude.eqb (fst entry) Y) groups).
Proof.
  induction groups as [ | [Z I] groups IH]; simpl.
  - destruct (Prelude.eqb X Y); reflexivity.
  - destruct (Prelude.eqb X Z) eqn: SAME; simpl.
    + rewrite eqb_eq in SAME. subst Z. destruct (Prelude.eqb X Y); reflexivity.
    + destruct (Prelude.eqb Z Y) eqn: FOUND; simpl.
      * rewrite eqb_eq in FOUND. subst Y.
        destruct (Prelude.eqb X Z); [discriminate SAME | reflexivity].
      * rewrite IH. destruct (Prelude.eqb X Y); reflexivity.
Qed.

Lemma shift_groups_lookup (moves : list (Sigma * t)) (X : Sigma)
  : maybe [] snd (L.find (fun entry => Prelude.eqb (fst entry) X) (shift_groups moves)) = L.mapMaybe (fun '(Y, i) => if Prelude.eqb Y X then Some i else None) moves.
Proof.
  induction moves as [ | [Y i] moves IH]; simpl; [reflexivity | ].
  rewrite shift_add_lookup, IH. destruct (Prelude.eqb Y X); reflexivity.
Qed.

Definition shift : list t -> Sigma -> list t :=
  let HACK go := go (next G) in
  HACK $ fun next => fun I =>
  let HACK go := go (shift_groups (L.mapMaybe (fun i => option_map (fun X => (X, advance i)) (next i)) I)) in
  HACK $ fun groups => fun X => maybe [] snd (L.find (fun entry => Prelude.eqb (fst entry) X) groups).

Lemma shift_unfold (I : list t) (X : Sigma)
  : shift I X = L.mapMaybe (fun i => match next G i with Some Y => if Prelude.eqb Y X then Some (advance i) else None | None => None end) I.
Proof.
  unfold shift, B.dollar. rewrite shift_groups_lookup.
  induction I as [ | i I IH]; simpl; [reflexivity | ].
  destruct (next G i) as [Y | ]; simpl; [ | exact IH].
  destruct (Prelude.eqb Y X); simpl; now rewrite IH.
Qed.

Lemma shift_spec (I : list t) (X : Sigma) (j : t)
  : L.In j (shift I X) <-> (exists i, L.In i I /\ next G i = Some X /\ j = advance i).
Proof.
  rewrite shift_unfold, L.in_mapMaybe_iff. split.
  - intros (i & IN & OBS). destruct (next G i) as [Y | ] eqn: NEXT; [ | discriminate].
    destruct (Prelude.eqb Y X) eqn: EQ; inv OBS.
    rewrite eqb_eq in EQ. subst Y. now exists i.
  - intros (i & IN & NEXT & EQ). exists i. split; [exact IN | ].
    rewrite NEXT. destruct (Prelude.eqb X X) eqn: SAME.
    + now subst j.
    + rewrite eqb_neq in SAME. contradiction.
Qed.

Lemma shift_in_all (I : list t) (X : Sigma) (j : t)
  (IN : L.In j (shift I X))
  : L.In j (all G).
Proof.
  rewrite shift_spec in IN. destruct IN as (i & IN & NEXT & ->).
  rewrite all_spec. now obtain [_ ?] with NEXT by next_valid.
Qed.

Definition closure_edges : t -> list t :=
  let HACK go := go (FPM.tabulate epsilon (all G)) in
  HACK $ fun edges => fun i => maybe [] id (FPM.lookup i edges).

Lemma closure_edges_spec (i : t) (j : t)
  : L.In j (closure_edges i) <-> (L.In i (all G) /\ L.In j (epsilon i)).
Proof.
  unfold closure_edges. cbv beta zeta delta [B.dollar].
  rewrite FPM.lookup_tabulate.
  match goal with
  | |- context [L.in_dec ?dec ?i ?items] => destruct (L.in_dec dec i items) as [VALID | INVALID]
  end; cbn [maybe B.maybe].
  - tauto.
  - split.
    + intros [].
    + intros [VALID _]. contradiction.
Qed.

Lemma closure_edges_in_all (i : t)
  (VALID : L.In i (all G))
  : forall j, L.In j (closure_edges i) -> L.In j (all G).
Proof.
  intros j EDGE. rewrite closure_edges_spec in EDGE. destruct EDGE as [_ EDGE].
  eapply epsilon_in_all. exact EDGE.
Qed.

Definition closure_seeds : list t -> fset t :=
  let HACK go := go (FS.fromList (all G)) in
  HACK $ fun universe => fun I => FS.fromList (L.filter (fun i => FS.mem i universe) I).

Lemma closure_seeds_spec (I : list t) (i : t)
  : L.In i (FSet.data (closure_seeds I)) <-> (L.In i I /\ L.In i (all G)).
Proof.
  unfold closure_seeds. cbv beta zeta delta [B.dollar].
  now rewrite FS.in_fromList_eq_iff, L.filter_In, FS.mem_eq_spec, FS.in_fromList_eq_iff.
Qed.

Corollary closure_seeds_in_all (I : list t)
  : forall i, L.In i (FSet.data (closure_seeds I)) -> L.In i (all G).
Proof.
  intros i IN. now rewrite closure_seeds_spec in IN.
Qed.

Definition closure_set : list t -> fset t :=
  let close := Worklist.closure closure_edges (fun i => L.In i (all G)) closure_edges_in_all (Worklist.domain_finite_of_list (all G)) in
  let initial := closure_seeds in
  fun I =>
  let seeds := initial I in
  FS.union seeds (close seeds (closure_seeds_in_all I)).

Definition closure : list t -> list t :=
  let HACK go := go closure_set in
  HACK $ fun close => fun I => FSet.data (close I).

Lemma closure_in_all (I : list t) (i : t)
  (IN : L.In i (closure I))
  : L.In i (all G).
Proof.
  unfold closure, closure_set in IN. cbv beta zeta delta [B.dollar] in IN. rewrite FS.in_union_eq_iff in IN.
  destruct IN as [SEED | SEEN].
  - eapply closure_seeds_in_all. exact SEED.
  - eapply Worklist.closure_in_domain with (domain := fun i : t => L.In i (all G)). exact SEEN.
Qed.

Corollary closure_contains (I : list t) (i : t)
  (VALID : L.In i (all G))
  (IN : L.In i I)
  : L.In i (closure I).
Proof.
  unfold closure, closure_set. cbv beta zeta delta [B.dollar]. rewrite FS.in_union_eq_iff. left.
  now rewrite closure_seeds_spec.
Qed.

Lemma closure_closed (I : list t) (i : t) (j : t)
  (IN : L.In i (closure I))
  (EDGE : L.In j (epsilon i))
  : L.In j (closure I).
Proof.
  assert (VALID : L.In i (all G)) by now eapply closure_in_all with (I := I).
  pose proof (Worklist.closure_complete closure_edges (fun i => L.In i (all G)) closure_edges_in_all (Worklist.domain_finite_of_list (all G)) (closure_seeds I) (closure_seeds_in_all I)) as [CONTAINS CLOSED].
  unfold closure, closure_set in IN |- *. cbv beta zeta delta [B.dollar] in IN |- *. rewrite FS.in_union_eq_iff in IN |- *. right.
  eapply CLOSED with (x := i).
  - destruct IN as [SEED | SEEN]; [now eapply CONTAINS | exact SEEN].
  - now rewrite closure_edges_spec.
Qed.

Lemma closure_least (I : list t) (P : t -> Prop)
  (SEED : forall i, L.In i (all G) -> L.In i I -> P i)
  (CLOSED : forall i, forall j, L.In i (all G) -> P i -> L.In j (epsilon i) -> P j)
  : forall i, L.In i (closure I) -> P i.
Proof.
  intros i IN. unfold closure, closure_set in IN. cbv beta zeta delta [B.dollar] in IN. rewrite FS.in_union_eq_iff in IN.
  destruct IN as [INITIAL | SEEN].
  - rewrite closure_seeds_spec in INITIAL. destruct INITIAL as [IN VALID].
    eapply SEED; [exact VALID | exact IN].
  - revert i SEEN. eapply Worklist.closure_sound with (P := P).
    + intros i j H_i EDGE. rewrite closure_edges_spec in EDGE. destruct EDGE as [VALID EDGE].
      eapply CLOSED; [exact VALID | exact H_i | exact EDGE].
    + intros i INITIAL. rewrite closure_seeds_spec in INITIAL. destruct INITIAL as [IN VALID].
      eapply SEED; [exact VALID | exact IN].
Qed.

Theorem closure_spec (I : list t) (i : t)
  : L.In i (closure I) <-> (exists j, L.In j (all G) /\ L.In j I /\ rtc (fun j => fun k => L.In k (epsilon j)) j i).
Proof.
  split.
  - eapply closure_least with (I := I) (P := fun i => exists j, L.In j (all G) /\ L.In j I /\ rtc (fun j => fun k => L.In k (epsilon j)) j i).
    + intros j VALID IN. exists j. splits; [exact VALID | exact IN | econs 1].
    + intros j k VALID (j0 & VALID0 & IN & PATH) EDGE.
      exists j0. splits; [exact VALID0 | exact IN | ]. econs 2; eauto.
  - intros (j & VALID & IN & PATH). induction PATH as [ | j' k' PATH IH EDGE].
    + now eapply closure_contains.
    + eapply closure_closed; eauto.
Qed.

Lemma closure_ext (I : list t) (J : list t)
  (EQ : forall i, L.In i I <-> L.In i J)
  : closure I = closure J.
Proof.
  unfold closure. cbv beta zeta delta [B.dollar]. rewrite <- FS.data_eq_iff, FS.eq_spec. intros i. rewrite !FS.In_eq_iff.
  change (L.In i (closure I) <-> L.In i (closure J)). split.
  - eapply closure_least with (I := I) (P := fun j => L.In j (closure J)).
    + intros j VALID IN. eapply closure_contains; [exact VALID | now eapply EQ].
    + intros j k VALID IN EDGE. eapply closure_closed; eauto.
  - eapply closure_least with (I := J) (P := fun j => L.In j (closure I)).
    + intros j VALID IN. eapply closure_contains; [exact VALID | now eapply EQ].
    + intros j k VALID IN EDGE. eapply closure_closed; eauto.
Qed.

Lemma closure_empty
  : closure [] = [].
Proof.
  eapply L.incl_l_nil. intros i IN. revert i IN. eapply closure_least.
  - intros i _ [].
  - intros i j _ [].
Qed.

Definition goto : list t -> Sigma -> list t :=
  let HACK go := go closure shift in
  HACK $ fun close => fun shift => fun I =>
  let HACK go := go (shift I) in
  HACK $ fun move => fun X =>
  let I' := move X in
  if L.null I' then [] else close I'.

Lemma goto_unfold (I : list t) (X : Sigma)
  : goto I X = closure (shift I X).
Proof.
  unfold goto, B.dollar. destruct (shift I X) as [ | i I']; [ | reflexivity].
  symmetry. exact closure_empty.
Qed.

Corollary goto_in_all (I : list t) (X : Sigma) (i : t)
  (IN : L.In i (goto I X))
  : L.In i (all G).
Proof.
  rewrite goto_unfold in IN. eapply closure_in_all. exact IN.
Qed.

Lemma goto_contains (I : list t) (X : Sigma) (i : t)
  (IN : L.In i I)
  (NEXT : next G i = Some X)
  : L.In (advance i) (goto I X).
Proof.
  rewrite goto_unfold. eapply closure_contains.
  - rewrite all_spec. now obtain [_ ?] with NEXT by next_valid.
  - rewrite shift_spec. now exists i.
Qed.

Theorem goto_spec (I : list t) (X : Sigma) (j : t)
  : L.In j (goto I X) <-> (exists i, L.In i I /\ next G i = Some X /\ rtc (fun i => fun k => L.In k (epsilon i)) (advance i) j).
Proof.
  rewrite goto_unfold, closure_spec. split.
  - intros (k & VALID & SHIFT & PATH). rewrite shift_spec in SHIFT.
    destruct SHIFT as (i & IN & NEXT & ->). now exists i.
  - intros (i & IN & NEXT & PATH). exists (advance i). splits.
    + rewrite all_spec. now obtain [_ ?] with NEXT by next_valid.
    + rewrite shift_spec. now exists i.
    + exact PATH.
Qed.

Lemma positive_dot_epsilon_path (I : t) (I' : t)
  (PATH : rtc (fun I => fun I' => L.In I' (epsilon I)) I I')
  (POSITIVE : snd I' ≠ 0)
  : I = I'.
Proof.
  destruct PATH as [ | I' I'' PATH STEP]; [reflexivity | ].
  rewrite epsilon_spec in STEP. destruct STEP as (A & NEXT & ZERO & RULE).
  contradiction.
Qed.

Lemma goto_kernel_incoming (I'' : list t) (I : t) (X : Sigma)
  (ITEM : L.In (advance I) (goto I'' X))
  : next G I = Some X.
Proof.
  rewrite goto_spec in ITEM. destruct ITEM as (I' & MEMBER & NEXT & PATH).
  assert (POSITIVE : snd (advance I) ≠ 0) by discriminate.
  obtain EQ with PATH POSITIVE by positive_dot_epsilon_path.
  destruct I as [r d], I' as [r' d']. unfold advance in EQ. simpl in EQ.
  injection EQ as <- <-. exact NEXT.
Qed.

Lemma goto_incoming_unique (I'' : list t) (I''' : list t) (X : Sigma) (X' : Sigma)
  (NONEMPTY : goto I'' X ≠ [])
  (SAME : goto I'' X = goto I''' X')
  : X = X'.
Proof.
  assert (EXISTS : exists I, L.In I (goto I'' X)).
  { destruct (goto I'' X) as [ | I I'''']; [contradiction | ]. exists I. now left. }
  destruct EXISTS as (I' & MEMBER). rewrite goto_spec in MEMBER.
  destruct MEMBER as (I & ITEM & NEXT & PATH).
  obtain ADVANCE with ITEM NEXT by goto_contains.
  rewrite SAME in ADVANCE. obtain NEXT' with ADVANCE by goto_kernel_incoming.
  congruence.
Qed.

Definition initial : list t :=
  closure [(0, 0)].

Definition final : list t :=
  [(0, 2)].

Lemma initial_contains
  : L.In (0, 0) initial.
Proof.
  eapply closure_contains.
  - rewrite all_spec. eapply initial_item_valid.
  - now left.
Qed.

Lemma final_closed
  : closure final = final.
Proof.
  change (closure final = FSet.data (FS.fromList final)).
  unfold closure. cbv beta zeta delta [B.dollar]. rewrite <- FS.data_eq_iff, FS.eq_spec. intros i. rewrite !FS.In_eq_iff, FS.in_fromList_eq_iff.
  change (L.In i (closure final) <-> L.In i final). split.
  - eapply closure_least with (I := final) (P := fun j => L.In j final).
    + intros j VALID IN. exact IN.
    + intros j k VALID [<- | []] EDGE. contradiction.
  - intros [<- | []]. eapply closure_contains.
    + rewrite all_spec. eapply final_item_valid.
    + now left.
Qed.

Lemma goto_EOF (I : list t)
  (IN : L.In (0, 1) I)
  : goto I (inr EOF) = final.
Proof.
  rewrite goto_unfold, <- final_closed. eapply closure_ext. intros i. rewrite shift_spec. split.
  - intros (j & IN_J & NEXT & ->). rewrite next_EOF in NEXT. subst j. now left.
  - intros [<- | []]. now exists (0, 1).
Qed.

Lemma initial_final
  : goto (goto initial (inl (of_N G.(CFG.start_symbol)))) (inr EOF) = final.
Proof.
  eapply goto_EOF. change (L.In (advance (0, 0)) (goto initial (inl (of_N G.(CFG.start_symbol))))).
  eapply goto_contains; [eapply initial_contains | reflexivity].
Qed.

Corollary goto_empty (X : Sigma)
  : goto [] X = [].
Proof.
  rewrite goto_unfold. unfold shift, B.dollar. simpl. eapply closure_empty.
Qed.

Lemma goto_EOF_absent (I : list t)
  (ABSENT : ~ L.In (0, 1) I)
  : goto I (inr EOF) = [].
Proof.
  rewrite goto_unfold, <- closure_empty. eapply closure_ext. intros i. rewrite shift_spec. split.
  - intros (j & IN & NEXT & EQ). rewrite next_EOF in NEXT. subst j. contradiction.
  - intros [].
Qed.

Lemma goto_word_empty (cs : list Sigma)
  : L.fold_left goto cs [] = [].
Proof.
  induction cs as [ | c cs IH]; simpl.
  - reflexivity.
  - now rewrite goto_empty.
Qed.

Variant valid_prefix (gamma : list Sigma) (i : t) : Prop :=
  | valid_prefix_intro (A : N_aug N) (beta : list Sigma) (omega : list Sigma) (alpha : list Sigma) (z : list (T_aug T))
    (RULE : rule G i = Some (A, beta ++ omega))
    (DOT : snd i = length beta)
    (EQ : gamma = alpha ++ beta)
    (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
    (Z : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) z)
    (DERIVES : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
    : valid_prefix gamma i.

Lemma initial_valid_prefix
  : valid_prefix [] (0, 0).
Proof.
  eapply valid_prefix_intro with (beta := []) (alpha := []) (z := []); try reflexivity; econs.
Qed.

Lemma valid_prefix_advance (gamma : list Sigma) (i : t) (X : Sigma)
  (PREFIX : valid_prefix gamma i)
  (NEXT : next G i = Some X)
  : valid_prefix (gamma ++ [X]) (advance i).
Proof.
  destruct PREFIX as [A beta omega alpha z RULE DOT EQ ALPHA Z DERIVES].
  unfold next, B.dollar in NEXT. rewrite RULE in NEXT. simpl in NEXT.
  rewrite DOT, L.nth_error_app2, Nat.sub_diag in NEXT by lia.
  destruct omega as [ | Y omega]; inv NEXT.
  eapply valid_prefix_intro with (beta := beta ++ [X]) (omega := omega) (alpha := alpha); eauto.
  - change (rule G i = Some (A, (beta ++ [X]) ++ omega)). now rewrite <- L.app_assoc.
  - simpl. rewrite L.length_app. simpl. lia.
  - now rewrite L.app_assoc.
Qed.

Lemma valid_prefix_predict (gamma : list Sigma) (i : t) (j : t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PREFIX : valid_prefix gamma i)
  (EDGE : L.In j (epsilon i))
  : valid_prefix gamma j.
Proof.
  destruct PREFIX as [A beta omega alpha z RULE DOT EQ ALPHA Z DERIVES].
  rewrite epsilon_spec in EDGE. destruct EDGE as (B & NEXT & ZERO & rhs & RULE').
  unfold next, B.dollar in NEXT. rewrite RULE in NEXT. simpl in NEXT.
  rewrite DOT, L.nth_error_app2, Nat.sub_diag in NEXT by lia.
  destruct omega as [ | Y omega]; inv NEXT.
  assert (PRODUCTION : L.In (A, beta ++ inl B :: omega) (production_rules (G_aug G))).
  { eapply L.nth_error_In. exact RULE. }
  obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with PRODUCTION by RULES.
  rewrite L.Forall_app, L.Forall_cons_iff in RHS. destruct RHS as (BETA & B_IN & OMEGA).
  obtain (w & W & TAIL) with GOOD PRODUCTIVE OMEGA by all_productive_word.
  assert (CONTEXT : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ beta ++ [inl B])).
  { rewrite !L.Forall_app. splits; eauto. }
  assert (EXPAND : rm_derive G (alpha ++ inl A :: map inr z) (alpha ++ beta ++ inl B :: omega ++ map inr z)).
  { replace (alpha ++ beta ++ inl B :: omega ++ map inr z) with (alpha ++ (beta ++ inl B :: omega) ++ map inr z) by now rewrite <- !L.app_assoc.
    obtain STEP with ALPHA Z PRODUCTION by rm_derive_intro.
    now rewrite word_terminal_string in STEP.
  }
  assert (FINISH : rtc (rm_derive G) (alpha ++ beta ++ inl B :: omega ++ map inr z) (alpha ++ beta ++ inl B :: map inr (w ++ z))).
  { rewrite <- word_terminal_string with (G := G) in TAIL.
    pose proof (rm_derives_closure G [] _ _ _ (L.Forall_nil _) Z TAIL) as [_ APPEND].
    assert (EMPTY : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) []) by econs.
    obtain [PREPEND _] with CONTEXT EMPTY APPEND by rm_derives_closure.
    rewrite !word_terminal_string in PREPEND. rewrite L.map_app.
    simpl in PREPEND. rewrite <- !L.app_assoc in PREPEND. exact PREPEND.
  }
  eapply valid_prefix_intro with (beta := []) (alpha := alpha ++ beta) (z := w ++ z); simpl; eauto.
  - now rewrite L.app_nil_r.
  - now rewrite L.Forall_app.
  - now rewrite L.Forall_app.
  - rewrite <- L.app_assoc. eapply rtc_trans; [exact DERIVES | ].
    eapply rtc_cons; eauto.
Qed.

Lemma closure_valid_prefix (I : list t) (gamma : list Sigma) (i : t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PREFIXES : forall j, L.In j I -> valid_prefix gamma j)
  (IN : L.In i (closure I))
  : valid_prefix gamma i.
Proof.
  revert i IN. eapply closure_least.
  - intros j VALID SEED. eauto.
  - intros j k VALID PREFIX EDGE. eapply valid_prefix_predict; eauto.
Qed.

Lemma goto_valid_prefix (I : list t) (gamma : list Sigma) (X : Sigma) (i : t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PREFIXES : forall j, L.In j I -> valid_prefix gamma j)
  (IN : L.In i (goto I X))
  : valid_prefix (gamma ++ [X]) i.
Proof.
  rewrite goto_unfold in IN. eapply closure_valid_prefix with (I := shift I X); eauto.
  intros j SHIFT. rewrite shift_spec in SHIFT. destruct SHIFT as (k & SEED & NEXT & ->).
  eapply valid_prefix_advance; eauto.
Qed.

Theorem goto_word_valid_prefix (cs : list Sigma) (i : t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (IN : L.In i (L.fold_left goto cs initial))
  : valid_prefix cs i.
Proof.
  assert (GENERAL : forall xs, forall I, forall gamma, (forall j, L.In j I -> valid_prefix gamma j) -> forall j, L.In j (L.fold_left goto xs I) -> valid_prefix (gamma ++ xs) j).
  { induction xs as [ | X xs IH]; simpl; intros I gamma PREFIXES j IN'.
    - rewrite L.app_nil_r. eauto.
    - replace (gamma ++ X :: xs) with ((gamma ++ [X]) ++ xs) by now rewrite <- L.app_assoc.
      eapply IH; [ | exact IN']. intros k STEP. eapply goto_valid_prefix; eauto.
  }
  change (valid_prefix ([] ++ cs) i). eapply GENERAL; [ | exact IN].
  intros j INITIAL. eapply closure_valid_prefix with (I := [(0, 0)]); eauto.
  intros k [<- | []]. eapply initial_valid_prefix.
Qed.

Lemma valid_prefix_reduction (gamma : list Sigma) (i : t) (A : N_aug N) (rhs : list Sigma)
  (PREFIX : valid_prefix gamma i)
  (RULE : rule G i = Some (A, rhs))
  (DONE : snd i = length rhs)
  : exists alpha, exists z, gamma = alpha ++ rhs /\ L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) z /\ rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z).
Proof.
  destruct PREFIX as [B beta omega alpha z RULE' DOT EQ ALPHA Z DERIVES].
  rewrite RULE in RULE'. inv RULE'. rewrite L.length_app in DONE.
  assert (EMPTY : omega = []) by now rewrite <- L.length_zero_iff_nil; lia.
  subst omega. rewrite L.app_nil_r in *. now exists alpha, z.
Qed.

Lemma goto_rule_prefix (I : list t) (r : nat) (A : N_aug N) (beta : list Sigma) (omega : list Sigma)
  (RULE : L.nth_error (rules G) r = Some (A, beta ++ omega))
  (IN : L.In (r, 0) I)
  : L.In (r, length beta) (L.fold_left goto beta I).
Proof.
  revert omega RULE. induction beta as [ | X beta IH] using L.rev_ind; intros omega RULE.
  - exact IN.
  - rewrite L.fold_left_app, L.length_app. simpl.
    replace (length beta + 1) with (S (length beta)) by lia.
    change (L.In (advance (r, length beta)) (goto (L.fold_left goto beta I) X)).
    eapply goto_contains.
    + eapply IH with (omega := X :: omega). now rewrite <- L.app_assoc in RULE.
    + unfold next, rule, B.dollar. simpl. rewrite RULE. simpl.
      rewrite <- L.app_assoc, L.nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma goto_word_closed (cs : list Sigma) (i : t) (j : t)
  (IN : L.In i (L.fold_left goto cs initial))
  (EDGE : L.In j (epsilon i))
  : L.In j (L.fold_left goto cs initial).
Proof.
  destruct cs as [ | X cs _] using L.rev_ind.
  - eapply closure_closed; eauto.
  - rewrite L.fold_left_app in IN |- *. simpl in IN |- *. rewrite goto_unfold in IN |- *.
    eapply closure_closed; eauto.
Qed.

Definition predicts (gamma : list Sigma) : Prop :=
  forall alpha, forall A, forall beta, gamma = alpha ++ inl A :: beta -> forall r, forall rhs, L.nth_error (rules G) r = Some (A, rhs) -> L.In (r, 0) (L.fold_left goto alpha initial).

Lemma initial_predicts
  : predicts [inl start_symbol'].
Proof.
  intros alpha A beta EQ r rhs RULE. destruct alpha as [ | X alpha]; simpl in EQ.
  - inv EQ. destruct r as [ | r].
    + eapply initial_contains.
    + unfold rules in RULE. simpl in RULE. unfold V in RULE. rewrite L.nth_error_map in RULE.
      destruct (L.nth_error G.(CFG.production_rules) r) as [[B omega] | ]; discriminate.
  - destruct alpha; discriminate EQ.
Qed.

Lemma rm_derive_predicts (gamma : list Sigma) (gamma' : list Sigma)
  (PREDICTS : predicts gamma)
  (STEP : rm_derive G gamma gamma')
  : predicts gamma'.
Proof.
  destruct STEP as [alpha z A omega ALPHA Z RULE].
  rewrite word_terminal_string in PREDICTS |- *.
  change (predicts (alpha ++ inl A :: map inr z)) in PREDICTS.
  intros prefix B suffix EQ r rhs RULE'.
  obtain [(tail & EARLIER) | (rest & PREFIX & RHS)] with EQ by split_occurrence_app.
  - eapply PREDICTS with (A := B) (beta := tail ++ inl A :: map inr z) (rhs := rhs); [ | exact RULE'].
    rewrite EARLIER. now rewrite <- L.app_assoc.
  - obtain [(tail & INSIDE) | (rest' & PREFIX' & IMPOSSIBLE)] with RHS by split_occurrence_app.
    + obtain (s & INDEX) with RULE by L.In_nth_error.
      assert (START : L.In (s, 0) (L.fold_left goto alpha initial)).
      { eapply PREDICTS with (A := A) (beta := map inr z) (rhs := omega); [reflexivity | exact INDEX]. }
      assert (ITEM : L.In (s, length rest) (L.fold_left goto prefix initial)).
      { rewrite PREFIX, L.fold_left_app. eapply goto_rule_prefix; [ | exact START].
        rewrite <- INSIDE. exact INDEX.
      }
      eapply goto_word_closed; [exact ITEM | ].
      rewrite epsilon_spec. exists B. splits.
      * assert (ITEM_RULE : rule G (s, length rest) = Some (A, omega)) by exact INDEX.
        unfold next, B.dollar. rewrite ITEM_RULE, INSIDE. simpl.
        rewrite L.nth_error_app2 by lia. now rewrite Nat.sub_diag.
      * reflexivity.
      * now exists rhs.
    + assert (IN : L.In (inl B) (map inr z)) by now rewrite IMPOSSIBLE, L.in_app_iff; right; left.
      rewrite L.in_map_iff in IN. destruct IN as (c & EQ' & IN). discriminate.
Qed.

Theorem valid_prefix_complete (cs : list Sigma) (i : t)
  (PREFIX : valid_prefix cs i)
  : L.In i (L.fold_left goto cs initial).
Proof.
  destruct PREFIX as [A beta omega alpha z RULE DOT EQ ALPHA Z DERIVES].
  assert (PREDICTS : predicts (alpha ++ inl A :: map inr z)).
  { induction DERIVES as [ | gamma gamma' PATH IH STEP].
    - eapply initial_predicts.
    - eapply rm_derive_predicts; eauto.
  }
  subst cs. rewrite L.fold_left_app.
  destruct i as [r d]. simpl in DOT. subst d.
  eapply goto_rule_prefix; [exact RULE | ].
  eapply PREDICTS with (A := A) (beta := map inr z) (rhs := beta ++ omega); [reflexivity | exact RULE].
Qed.

Theorem goto_word_valid_prefix_iff (cs : list Sigma) (i : t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : L.In i (L.fold_left goto cs initial) <-> valid_prefix cs i.
Proof.
  split.
  - eapply goto_word_valid_prefix; eauto.
  - eapply valid_prefix_complete.
Qed.

Definition reductions : list t -> list Production :=
  let HACK go := L.mapMaybe (go (rule G)) in
  HACK $ fun lookup => fun i =>
  if Prelude.eqb (fst i) 0 then
    None
  else do
    'rho <- lookup i;
    if Prelude.eqb (snd i) (length (snd rho)) then ret rho else None.

Lemma reductions_spec (I : list t) (rho : Production)
  : L.In rho (reductions I) <-> (exists i, L.In i I /\ fst i ≠ 0 /\ rule G i = Some rho /\ snd i = length (snd rho)).
Proof.
  unfold reductions, B.dollar. rewrite L.in_mapMaybe_iff. split.
  - intros (i & IN & OBS). destruct (Prelude.eqb (fst i) 0) eqn: INDEX; [discriminate | ].
    destruct (rule G i) as [rho' | ] eqn: RULE; [ | discriminate].
    simpl in OBS.
    destruct (Prelude.eqb (snd i) (length (snd rho'))) eqn: DOT; inv OBS.
    rewrite eqb_neq in INDEX. rewrite eqb_eq in DOT. now exists i.
  - intros (i & IN & INDEX & RULE & DOT). exists i. split; [exact IN | ].
    assert (INDEX' : Prelude.eqb (fst i) 0 = false) by now rewrite eqb_neq.
    rewrite INDEX', RULE, DOT. simpl. destruct (Prelude.eqb (length (snd rho)) (length (snd rho))) eqn: EQ; trivial.
    rewrite eqb_neq in EQ. contradiction.
Qed.

Lemma reductions_valid (I : list t) (rho : Production)
  (IN : L.In rho (reductions I))
  : L.In rho (production_rules (G_aug G)).
Proof.
  rewrite reductions_spec in IN. destruct IN as (i & IN & INDEX & RULE & DOT).
  eapply L.nth_error_In. exact RULE.
Qed.

End CLOSURE.

End LR0Item.

Section LR1_GRAMMAR.

Context {N : Type} {T : Type} (G : CFG.t N T).
#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

(** A reduction is justified at the exact viable prefix, before any
    identification of prefixes with the same LR(0) items. *)
Variant lr1_reduction (gamma : list Sigma) (t : T_aug T) (A : N_aug N) (omega : list Sigma) : Prop :=
  | lr1_reduction_intro (alpha : list Sigma) (z : list (T_aug T))
    (RULE : L.In (A, omega) (production_rules (G_aug G)))
    (SOURCE : A ≠ start_symbol')
    (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
    (TERMINALS : L.Forall (fun t' => L.In t' (terminal_symbols (G_aug G))) (t :: z))
    (PREFIX : gamma = alpha ++ omega)
    (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr z))
    : lr1_reduction gamma t A omega.

(** Rightmost derivations determine at most one action from the viable
    prefix and one lookahead token; priorities do not enter this definition. *)
Variant lr1_actions_unique : Prop :=
  | lr1_actions_unique_intro
    (REDUCE_REDUCE : forall gamma : list Sigma, forall t : T_aug T, forall A : N_aug N, forall omega : list Sigma, forall A' : N_aug N, forall omega' : list Sigma, L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma -> lr1_reduction gamma t A omega -> lr1_reduction gamma t A' omega' -> A = A' /\ omega = omega')
    (SHIFT_REDUCE : forall gamma : list Sigma, forall t : T_aug T, forall A : N_aug N, forall omega : list Sigma, forall I : LR0Item.t, L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma -> lr1_reduction gamma t A omega -> LR0Item.valid_prefix G gamma I -> LR0Item.next G I = Some (inr t) -> False)
    : lr1_actions_unique.

(** The two rightmost derivations agree through the first handle and one
    terminal of lookahead. The augmented start production appends EOF. *)
Definition isLR1 : Prop :=
  forall alpha : list Sigma, forall beta : list Sigma, forall gamma : list Sigma, forall A : N_aug N, forall B : N_aug N, forall x : list (T_aug T), forall y : list (T_aug T), forall z : list (T_aug T), rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr x) -> rm_derive G (alpha ++ inl A :: map inr x) (alpha ++ beta ++ map inr x) -> rtc (rm_derive G) [inl start_symbol'] (gamma ++ inl B :: map inr y) -> rm_derive G (gamma ++ inl B :: map inr y) (alpha ++ beta ++ map inr z) -> L.hd_error x = L.hd_error z -> A = B /\ alpha = gamma /\ y = z.

Lemma rm_context_injective (alpha : list Sigma) (gamma : list Sigma) (A : N_aug N) (B : N_aug N) (x : list (T_aug T)) (y : list (T_aug T))
  (EQ : alpha ++ inl A :: map inr x = gamma ++ inl B :: map inr y)
  : alpha = gamma /\ A = B /\ x = y.
Proof.
  revert gamma EQ. induction alpha as [ | X alpha IH]; intros [ | Y gamma] EQ; simpl in EQ.
  - injection EQ as SAME WORD. obtain SAME' with WORD by L.list_map_inj. now splits.
  - injection EQ as SAME WORD.
    assert (IN : L.In (inl B) (map (@inr (N_aug N) (T_aug T)) x)).
    { rewrite WORD, L.in_app_iff. right. now left. }
    rewrite L.in_map_iff in IN. destruct IN as (t & IMPOSSIBLE & IN). discriminate.
  - injection EQ as SAME WORD.
    assert (IN : L.In (inl A) (map (@inr (N_aug N) (T_aug T)) y)).
    { rewrite <- WORD, L.in_app_iff. right. now left. }
    rewrite L.in_map_iff in IN. destruct IN as (t & IMPOSSIBLE & IN). discriminate.
  - injection EQ as SAME WORD. obtain (PREFIX & NONTERMINAL & SUFFIX) with WORD by IH.
    subst Y gamma. now splits.
Qed.

Lemma rm_derive_context (alpha : list Sigma) (A : N_aug N) (x : list (T_aug T)) (gamma : list Sigma)
  (STEP : rm_derive G (alpha ++ inl A :: map inr x) gamma)
  : exists omega, L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) x /\ L.In (A, omega) (production_rules (G_aug G)) /\ gamma = alpha ++ omega ++ map inr x.
Proof.
  remember (alpha ++ inl A :: map inr x) as gamma' eqn: EQ.
  destruct STEP as [alpha' x' A' omega ALPHA TERMINALS RULE].
  rewrite word_terminal_string in EQ |- *.
  change (alpha' ++ inl A' :: map inr x' = alpha ++ inl A :: map inr x) in EQ.
  obtain (PREFIX & NONTERMINAL & SUFFIX) with EQ by rm_context_injective.
  subst alpha' A' x'. exists omega. now splits.
Qed.

Lemma rm_derive_same_context (alpha : list Sigma) (A : N_aug N) (x : list (T_aug T)) (beta : list Sigma)
  (STEP : rm_derive G (alpha ++ inl A :: map inr x) (alpha ++ beta ++ map inr x))
  : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha /\ L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) x /\ L.In (A, beta) (production_rules (G_aug G)).
Proof.
  obtain (omega & ALPHA & TERMINALS & RULE & EQ) with STEP by rm_derive_context.
  obtain EQ' with EQ by L.app_inv_head. obtain SAME with EQ' by L.app_inv_tail.
  subst omega. now splits.
Qed.

Lemma rm_derives_empty_suffix (alpha : list Sigma) (A : N_aug N)
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ [inl A]))
  : A = start_symbol' /\ alpha = [].
Proof.
  destruct A as [ | A].
  - assert (CONTEXT' : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl start_symbol' :: map inr [])) by exact CONTEXT.
    obtain [PREFIX _] with CONTEXT' by rm_derives_start_context. now split.
  - assert (SOURCE : of_N A ≠ @start_symbol' N) by discriminate.
    assert (CONTEXT' : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl (of_N A) :: map inr [])) by exact CONTEXT.
    obtain NONEMPTY with SOURCE CONTEXT' by rm_derives_nonstart_suffix_nonempty. contradiction.
Qed.

Lemma rm_derives_nonempty_suffix_nonstart (alpha : list Sigma) (A : N_aug N) (t : T_aug T) (x : list (T_aug T))
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: inr t :: map inr x))
  : A ≠ start_symbol'.
Proof.
  intros SAME. subst A.
  change (rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl start_symbol' :: map inr (t :: x))) in CONTEXT.
  obtain [_ EMPTY] with CONTEXT by rm_derives_start_context. discriminate.
Qed.

Lemma lr1_complete_item (alpha : list Sigma) (A : N_aug N) (omega : list Sigma) (x : list (T_aug T))
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (TERMINALS : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) x)
  (RULE : L.In (A, omega) (production_rules (G_aug G)))
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr x))
  : exists I, LR0Item.valid_prefix G (alpha ++ omega) I.
Proof.
  obtain (r & INDEX) with RULE by L.In_nth_error. exists (r, length omega).
  eapply LR0Item.valid_prefix_intro with (A := A) (beta := omega) (omega := []) (alpha := alpha) (z := x); try assumption; try reflexivity.
  rewrite L.app_nil_r. exact INDEX.
Qed.

(** Complete the suffix of an item by rightmost steps. The last step
    of the resulting derivation ends its handle at or beyond the dot. *)
Lemma valid_prefix_realization_last_step (gamma : list Sigma) (I : LR0Item.t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PREFIX : LR0Item.valid_prefix G gamma I)
  : exists z, exists alpha, exists A, exists y, L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z /\ rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr y) /\ rm_derive G (alpha ++ inl A :: map inr y) (gamma ++ map inr z) /\ length y <= length z.
Proof.
  destruct PREFIX as [A beta omega alpha z RULE DOT -> ALPHA TERMINALS DERIVES].
  assert (PRODUCTION : L.In (A, beta ++ omega) (production_rules (G_aug G))).
  { eapply L.nth_error_In. exact RULE. }
  obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with PRODUCTION by RULES.
  rewrite L.Forall_app in RHS. destruct RHS as (BETA & OMEGA).
  obtain (x & WORD & FINISH) with GOOD PRODUCTIVE OMEGA by all_productive_word.
  obtain STEP with ALPHA TERMINALS PRODUCTION by rm_derive_intro. rewrite word_terminal_string in STEP.
  rewrite <- L.app_assoc with (l := beta), L.app_assoc with (l := alpha) (m := beta) in STEP.
  pose proof (rm_derives_closure G [] _ _ _ (L.Forall_nil _) TERMINALS FINISH) as [_ SUFFIX].
  rewrite word_terminal_string, <- L.map_app in SUFFIX.
  exists (x ++ z). remember (map (@inr (N_aug N) _) (x ++ z)) as gamma' eqn: EQ.
  destruct SUFFIX as [ | gamma' gamma'' PATH LAST].
  - exists alpha, A, z. splits; [now rewrite L.Forall_app | exact DERIVES | exact STEP | ].
    rewrite L.length_app. lia.
  - destruct LAST as [alpha' y B omega' ALPHA' TERMINALS' RULE'].
    rewrite word_terminal_string in EQ, PATH.
    exists ((alpha ++ beta) ++ alpha'), B, y. splits; [now rewrite L.Forall_app | | | ].
    + assert (CONTEXT : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ beta)) by now rewrite L.Forall_app.
      obtain [REST _] with CONTEXT TERMINALS PATH by rm_derives_closure.
      rewrite <- L.app_assoc. eapply rtc_trans; [ | exact REST]. econs 2; [exact DERIVES | exact STEP].
    + rewrite word_terminal_string, L.app_assoc with (m := alpha').
      assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) ((alpha ++ beta) ++ alpha')) by now rewrite !L.Forall_app.
      obtain LAST with SYMBOLS TERMINALS' RULE' by rm_derive_intro.
      now rewrite word_terminal_string in LAST.
    + pose proof (f_equal (@length Sigma) EQ) as SIZE.
      rewrite !L.length_app, !L.length_map in SIZE. lia.
Qed.

Theorem isLR1_actions_unique
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (LR1 : isLR1)
  : lr1_actions_unique.
Proof.
  econs.
  - intros gamma t A omega A' omega' SYMBOLS REDUCE REDUCE'.
    destruct REDUCE as [alpha x RULE SOURCE ALPHA TERMINALS -> CONTEXT].
    destruct REDUCE' as [alpha' y RULE' SOURCE' ALPHA' TERMINALS' EQ CONTEXT'].
    obtain STEP with ALPHA TERMINALS RULE by rm_derive_intro.
    obtain STEP' with ALPHA' TERMINALS' RULE' by rm_derive_intro.
    rewrite word_terminal_string in STEP, STEP'.
    rewrite L.app_assoc with (m := omega'), <- EQ, <- L.app_assoc in STEP'.
    pose proof (LR1 alpha omega alpha' A A' (t :: x) (t :: y) (t :: y) CONTEXT STEP CONTEXT' STEP' eq_refl) as (SAME & <- & _).
    split; [exact SAME | now obtain SAME' with EQ by L.app_inv_head].
  - intros gamma t A omega I SYMBOLS REDUCE PREFIX NEXT.
    obtain SHIFT with PREFIX NEXT by LR0Item.valid_prefix_advance.
    obtain (z & alpha' & B & y & _ & CONTEXT' & STEP' & BOUND) with GOOD PRODUCTIVE SHIFT by valid_prefix_realization_last_step.
    destruct REDUCE as [alpha x RULE SOURCE ALPHA TERMINALS -> CONTEXT].
    obtain STEP with ALPHA TERMINALS RULE by rm_derive_intro.
    rewrite word_terminal_string in STEP. rewrite <- !L.app_assoc in STEP'.
    pose proof (LR1 alpha omega alpha' A B (t :: x) y (t :: z) CONTEXT STEP CONTEXT' STEP' eq_refl) as (_ & _ & ->).
    simpl in BOUND. lia.
Qed.

Context {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

Lemma lr1_prefix_shift (gamma : list Sigma) (t : T_aug T) (omega : list Sigma) (I : LR0Item.t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PREFIX : LR0Item.valid_prefix G (gamma ++ inr t :: omega) I)
  : exists I', LR0Item.valid_prefix G gamma I' /\ LR0Item.next G I' = Some (inr t).
Proof.
  obtain IN with PREFIX by LR0Item.valid_prefix_complete.
  rewrite L.fold_left_app in IN. simpl in IN.
  destruct (LR0Item.goto G (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G)) (inr t)) as [ | I' Is] eqn: STEP.
  - rewrite LR0Item.goto_word_empty in IN. contradiction.
  - assert (IN' : L.In I' (LR0Item.goto G (L.fold_left (LR0Item.goto G) gamma (LR0Item.initial G)) (inr t))).
    { rewrite STEP. now left. }
    rewrite LR0Item.goto_spec in IN'. destruct IN' as (I'' & IN'' & NEXT & PATH).
    exists I''. split; [ | exact NEXT].
    eapply LR0Item.goto_word_valid_prefix; [exact GOOD | exact PRODUCTIVE | exact IN''].
Qed.

Lemma lr1_actions_equal_boundary (alpha : list Sigma) (beta : list Sigma) (gamma : list Sigma) (omega : list Sigma) (A : N_aug N) (B : N_aug N) (x : list (T_aug T)) (y : list (T_aug T))
  (GOOD : isCFG G)
  (UNIQUE : lr1_actions_unique)
  (ALPHA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) alpha)
  (GAMMA : L.Forall (fun X => L.In X (vocabulary (G_aug G))) gamma)
  (TERMINALS : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) x)
  (TERMINALS' : L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) y)
  (RULE : L.In (A, beta) (production_rules (G_aug G)))
  (RULE' : L.In (B, omega) (production_rules (G_aug G)))
  (CONTEXT : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr x))
  (CONTEXT' : rtc (rm_derive G) [inl start_symbol'] (gamma ++ inl B :: map inr y))
  (PREFIX : alpha ++ beta = gamma ++ omega)
  (LOOKAHEAD : L.hd_error x = L.hd_error y)
  : A = B /\ alpha = gamma.
Proof.
  destruct x as [ | t x], y as [ | t' y]; simpl in LOOKAHEAD; try discriminate.
  - obtain [SOURCE EMPTY] with CONTEXT by rm_derives_empty_suffix.
    obtain [SOURCE' EMPTY'] with CONTEXT' by rm_derives_empty_suffix. now split; congruence.
  - injection LOOKAHEAD as <-.
    obtain SOURCE with CONTEXT by rm_derives_nonempty_suffix_nonstart.
    obtain SOURCE' with CONTEXT' by rm_derives_nonempty_suffix_nonstart.
    assert (REDUCE : lr1_reduction (alpha ++ beta) t A beta).
    { eapply lr1_reduction_intro with (alpha := alpha) (z := x); try assumption. reflexivity. }
    assert (REDUCE' : lr1_reduction (alpha ++ beta) t B omega).
    { eapply lr1_reduction_intro with (alpha := gamma) (z := y); assumption. }
    obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ BETA] with RULE by RULES.
    assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ beta)) by now rewrite L.Forall_app.
    destruct UNIQUE as [REDUCE_REDUCE SHIFT_REDUCE].
    obtain [NONTERMINAL SAME] with SYMBOLS REDUCE REDUCE' by REDUCE_REDUCE.
    subst omega. obtain EMPTY with PREFIX by L.app_inv_tail. now split.
Qed.

Theorem lr1_actions_unique_isLR1
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (UNIQUE : lr1_actions_unique)
  : isLR1.
Proof.
  intros alpha beta gamma A B x y z CONTEXT STEP CONTEXT' STEP' LOOKAHEAD.
  obtain (ALPHA & TERMINALS & RULE) with STEP by rm_derive_same_context.
  obtain (omega & GAMMA & TERMINALS' & RULE' & EQ) with STEP' by rm_derive_context.
  assert (EQ' : (alpha ++ beta) ++ map inr z = (gamma ++ omega) ++ map inr y) by now rewrite <- !L.app_assoc.
  obtain (omega' & BOUNDARY) with EQ' by L.app_eq_app.
  destruct omega' as [ | X omega'].
  - assert (PREFIX : alpha ++ beta = gamma ++ omega).
    { destruct BOUNDARY as [(PREFIX' & SUFFIX') | (PREFIX' & SUFFIX')]; rewrite L.app_nil_r in PREFIX'; congruence. }
    assert (SUFFIX : y = z).
    { destruct BOUNDARY as [(PREFIX' & SUFFIX') | (PREFIX' & SUFFIX')]; simpl in SUFFIX'.
      - now obtain SAME with SUFFIX' by L.list_map_inj.
      - obtain SAME with SUFFIX' by L.list_map_inj. now symmetry.
    }
    subst z. obtain [NONTERMINAL SAME] with GOOD UNIQUE ALPHA GAMMA TERMINALS TERMINALS' RULE RULE' CONTEXT CONTEXT' PREFIX LOOKAHEAD by lr1_actions_equal_boundary.
    now splits.
  - destruct BOUNDARY as [(PREFIX & SUFFIX) | (PREFIX & SUFFIX)].
    + destruct y as [ | t y]; simpl in SUFFIX; [discriminate | ].
      injection SUFFIX as SYMBOL SUFFIX. subst X.
      obtain SOURCE with CONTEXT' by rm_derives_nonempty_suffix_nonstart.
      assert (REDUCE : lr1_reduction (gamma ++ omega) t B omega).
      { eapply lr1_reduction_intro with (alpha := gamma) (z := y); try assumption. reflexivity. }
      obtain (I & ITEM) with ALPHA TERMINALS RULE CONTEXT by lr1_complete_item.
      rewrite PREFIX in ITEM. obtain (I' & ITEM' & NEXT) with GOOD PRODUCTIVE ITEM by lr1_prefix_shift.
      obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with RULE' by RULES.
      assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (gamma ++ omega)) by now rewrite L.Forall_app.
      destruct UNIQUE as [REDUCE_REDUCE SHIFT_REDUCE].
      exfalso. eapply SHIFT_REDUCE; [exact SYMBOLS | exact REDUCE | exact ITEM' | exact NEXT].
    + destruct z as [ | t z]; simpl in SUFFIX; [discriminate | ].
      injection SUFFIX as SYMBOL SUFFIX. subst X.
      destruct x as [ | t' x]; simpl in LOOKAHEAD; [discriminate | ].
      injection LOOKAHEAD as SAME. subst t'.
      obtain SOURCE with CONTEXT by rm_derives_nonempty_suffix_nonstart.
      assert (REDUCE : lr1_reduction (alpha ++ beta) t A beta).
      { eapply lr1_reduction_intro with (alpha := alpha) (z := x); try assumption. reflexivity. }
      obtain (I & ITEM) with GAMMA TERMINALS' RULE' CONTEXT' by lr1_complete_item.
      rewrite PREFIX in ITEM. obtain (I' & ITEM' & NEXT) with GOOD PRODUCTIVE ITEM by lr1_prefix_shift.
      obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with RULE by RULES.
      assert (SYMBOLS : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ beta)) by now rewrite L.Forall_app.
      destruct UNIQUE as [REDUCE_REDUCE SHIFT_REDUCE].
      exfalso. eapply SHIFT_REDUCE; [exact SYMBOLS | exact REDUCE | exact ITEM' | exact NEXT].
Qed.

Theorem isLR1_iff_lr1_actions_unique
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : isLR1 <-> lr1_actions_unique.
Proof.
  split.
  - exact (isLR1_actions_unique GOOD PRODUCTIVE).
  - exact (lr1_actions_unique_isLR1 GOOD PRODUCTIVE).
Qed.

End LR1_GRAMMAR.

Lemma valid_prefix_realization {N : Type} {T : Type} (G : CFG.t N T) (gamma : list (N_aug N + T_aug T)) (i : LR0Item.t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PREFIX : LR0Item.valid_prefix G gamma i)
  : exists z, L.Forall (fun t => L.In t (terminal_symbols (G_aug G))) z /\ rtc (rm_derive G) [inl start_symbol'] (gamma ++ map inr z).
Proof.
  obtain (z & alpha & A & y & TERMINALS & DERIVES & STEP & _) with GOOD PRODUCTIVE PREFIX by valid_prefix_realization_last_step.
  exists z. split; [exact TERMINALS | ]. econs 2; [exact DERIVES | exact STEP].
Qed.

#[global] Hint Constructors isCFG derive rm_derive source_derive generating generating_star : simplication_hints.
#[global] Hint Rewrite @in_vocabulary_iff @derive_singleton_iff @in_vocabulary_G_aug_iff : simplication_hints.
#[global] Hint Rewrite @generating_star_iff @in_production_step_iff @in_generating_step_iff @in_nullable_step_iff : simplication_hints.

Lemma derives_before_terminal_suffix {N : Type} {T : Type} (G : CFG.t N T) (gamma : list (N_aug N + T_aug T)) (suffix : list (T_aug T)) (t : T_aug T) (z : list (T_aug T))
  (TERMINALS : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z))
  (DERIVES : rtc (derive G) (gamma ++ map inr suffix) (map inr (t :: z)))
  : (isNullable G gamma /\ suffix = t :: z) \/ exists w, L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: w) /\ rtc (derive G) gamma (map inr (t :: w)).
Proof.
  rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES].
  obtain (gamma' & suffix' & n1 & n2 & EQ & COUNT & LEFT & RIGHT) with DERIVES by splitting.
  rewrite <- word_terminal_string with (G := G) in RIGHT.
  obtain [_ ->] with RIGHT by terminal_string_derives_inv.
  rewrite <- word_terminal_string with (G := G) in EQ.
  obtain (w & suffix0 & WORD & LEFT_EQ & RIGHT_EQ) with EQ by word_terminal_string_eq_app.
  obtain EQ' with RIGHT_EQ by word_terminal_string_inj. subst suffix0.
  rewrite <- LEFT_EQ, word_terminal_string in LEFT.
  assert (VALID : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) w).
  { rewrite WORD, L.Forall_app in TERMINALS. tauto. }
  destruct w as [ | c w].
  - left. split; [ | now symmetry].
    unfold isNullable. rewrite rtc_iff_rtcn. now exists n1.
  - inv WORD. right. exists w. split; [exact VALID | ].
    rewrite rtc_iff_rtcn. now exists n1.
Qed.

Module First.

Section FIRST.

Context {N : Type} {T : Type} (G : CFG.t N T).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Inductive first : list Sigma -> T_aug T -> Prop :=
  | first_terminal (t : T_aug T) (gamma : list Sigma)
    (TERMINAL : L.In t (terminal_symbols (G_aug G)))
    : first (inr t :: gamma) t
  | first_production (A : N_aug N) (omega : list Sigma) (gamma : list Sigma) (t : T_aug T)
    (PRODUCTION : L.In (A, omega) (production_rules (G_aug G)))
    (FIRST : first omega t)
    : first (inl A :: gamma) t
  | first_nullable (A : N_aug N) (gamma : list Sigma) (t : T_aug T)
    (NULL : isNullable G [inl A])
    (FIRST : first gamma t)
    : first (inl A :: gamma) t.

Lemma first_derives_n (n : nat) (gamma : list Sigma) (t : T_aug T) (z : list (T_aug T))
  (TERMINALS : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z))
  (DERIVES : rtcn (derive G) n gamma (map inr (t :: z)))
  : first gamma t.
Proof.
  revert gamma t z TERMINALS DERIVES. induction (lt_wf n) as [n _ IH]. intros gamma t z TERMINALS DERIVES.
  rewrite <- word_terminal_string with (G := G) in DERIVES.
  destruct gamma as [ | X gamma].
  - pose proof (terminal_string_derives_inv G _ [] _ DERIVES) as [_ EQ].
    rewrite !word_terminal_string in EQ. discriminate.
  - change (rtcn (derive G) n ([X] ++ gamma) (word (t :: z))) in DERIVES.
    obtain (left & right & n1 & n2 & EQ & SUM & HEAD & TAIL) with DERIVES by splitting.
    obtain (w & y & TARGET & LEFT & RIGHT) with EQ by word_terminal_string_eq_app. subst left right.
    destruct X as [A | c].
    + obtain (n0 & omega & N1 & RULE & REST) with HEAD by nonterminal_derives_inv.
      destruct w as [ | c w].
      * simpl in TARGET. subst y. eapply first_nullable with (A := A).
        { unfold isNullable. rewrite rtc_iff_rtcn. now exists n1. }
        { rewrite word_terminal_string in TAIL. eapply IH with (y := n2); eauto. lia. }
      * inv TARGET. eapply first_production with (A := A) (omega := omega); [exact RULE | ].
        rewrite word_terminal_string in REST. eapply IH with (y := n0); [lia | | exact REST].
        rewrite L.Forall_cons_iff, L.Forall_app in TERMINALS. destruct TERMINALS as (T_IN & W & Y). now econs.
    + change (rtcn (derive G) n1 (word [c]) (word w)) in HEAD.
      obtain [_ HEAD_EQ] with HEAD by terminal_string_derives_inv.
      obtain EQ' with HEAD_EQ by word_terminal_string_inj. subst w. inv TARGET.
      econs. now inv TERMINALS.
Qed.

Corollary first_derives (gamma : list Sigma) (t : T_aug T) (z : list (T_aug T))
  (TERMINALS : L.Forall (fun c => L.In c (terminal_symbols (G_aug G))) (t :: z))
  (DERIVES : rtc (derive G) gamma (map inr (t :: z)))
  : first gamma t.
Proof.
  rewrite rtc_iff_rtcn in DERIVES. destruct DERIVES as [n DERIVES]. eapply first_derives_n; eauto.
Qed.

Lemma first_terminal_symbol (gamma : list Sigma) (t : T_aug T)
  (FIRST : first gamma t)
  : L.In t (terminal_symbols (G_aug G)).
Proof.
  induction FIRST as [t gamma TERMINAL | A omega gamma t PRODUCTION FIRST IH | A gamma t NULL FIRST IH].
  - exact TERMINAL.
  - exact IH.
  - exact IH.
Qed.

End FIRST.

Section COMPUTATION.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_hasEqDec : hasEqDec N} {T_hasEqDec : hasEqDec T}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Fixpoint heads (gamma : list Sigma) : list Sigma :=
  match gamma with
  | [] => []
  | inr t :: _ => [inr t]
  | inl A :: beta => inl A :: (if Nullable.nonterminal G A then heads beta else [])
  end.

Definition children (X : Sigma) : list Sigma :=
  L.flat_map (fun rho => if Prelude.eqb (inl (fst rho)) X then heads (snd rho) else []) (production_rules (G_aug G)).

Definition reachable_heads : list Sigma -> list Sigma :=
  let close := Worklist.finite_closure (vocabulary (G_aug G)) children in
  fun gamma => close (heads gamma).

Definition first_set : list Sigma -> list (T_aug T) :=
  let reach := reachable_heads in
  fun gamma => L.mapMaybe (either (fun _ => None) (@Some _)) (reach gamma).

Lemma first_set_in (gamma : list Sigma) (t : T_aug T)
  : L.In t (first_set gamma) <-> L.In (inr t) (X.finite_closure (vocabulary (G_aug G)) children (heads gamma)).
Proof.
  unfold first_set, reachable_heads. rewrite L.in_mapMaybe_iff, Worklist.finite_closure_eq. split.
  - intros ([A | t'] & IN & EQ); inv EQ. exact IN.
  - intros IN. exists (inr t). now split.
Qed.

Lemma first_set_terminal (gamma : list Sigma) (t : T_aug T)
  (IN : L.In t (first_set gamma))
  : L.In t (terminal_symbols (G_aug G)).
Proof.
  rewrite first_set_in in IN. obtain DECLARED with IN by finite_closure_in_universe.
  rewrite in_vocabulary_iff with (G := G_aug G) in DECLARED. exact DECLARED.
Qed.

Lemma head_first (gamma : list Sigma) (X : Sigma) (t : T_aug T)
  (GOOD : isCFG G)
  (HEAD : L.In X (heads gamma))
  (FIRST : first G [X] t)
  : first G gamma t.
Proof.
  induction gamma as [ | [A | t'] gamma IH]; simpl in HEAD; [contradiction | | ].
  - destruct HEAD as [<- | HEAD].
    + inv FIRST.
      * eapply first_production; eauto.
      * match goal with F : first _ [] _ |- _ => inv F end.
    + destruct (Nullable.nonterminal G A) eqn: NULL; [ | contradiction].
      rewrite Nullable.nonterminal_spec in NULL by exact GOOD.
      eapply first_nullable; [exact (proj2 NULL) | now eapply IH].
  - destruct HEAD as [<- | []]. inv FIRST. now econs.
Qed.

Theorem first_set_spec (gamma : list Sigma) (t : T_aug T)
  (GOOD : isCFG G)
  : L.In t (first_set gamma) <-> first G gamma t.
Proof.
  rewrite first_set_in. split.
  - intros IN. pose proof IN as REACH. eapply finite_closure_least with (P := fun X => first G [X] t -> first G gamma t) in IN.
    + eapply IN. econs. eapply first_set_terminal with (gamma := gamma). now rewrite first_set_in.
    + intros X DECLARED HEAD FIRST. eapply head_first; eauto.
    + intros X Y DECLARED IH EDGE DECLARED' FIRST. unfold children in EDGE. rewrite L.in_flat_map in EDGE.
      destruct EDGE as ([A omega] & RULE & EDGE). simpl in EDGE.
      destruct (Prelude.eqb (inl A) X) eqn: EQ; [ | contradiction]. rewrite eqb_eq in EQ. subst X.
      eapply IH. eapply first_production; [exact RULE | ]. eapply head_first; eauto.
  - intros FIRST. remember (heads gamma) as seeds eqn: EQ.
    assert (COVER : forall X, L.In X (heads gamma) -> L.In X (vocabulary (G_aug G)) -> L.In X (X.finite_closure (vocabulary (G_aug G)) children seeds)).
    { subst seeds. intros X IN DECLARED. now eapply finite_closure_contains. }
    clear EQ. induction FIRST as [t gamma TERMINAL | A omega gamma t RULE FIRST IH | A gamma t NULL FIRST IH].
    + eapply COVER; [now left | ]. rewrite in_vocabulary_iff with (G := G_aug G). exact TERMINAL.
    + obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [DECLARED _] with RULE by RULES.
      eapply IH. intros X IN VALID. eapply finite_closure_closed with (x := inl A); [ | | exact VALID].
      * eapply COVER; [now left | ]. rewrite in_vocabulary_iff with (G := G_aug G). exact DECLARED.
      * unfold children. rewrite L.in_flat_map. exists (A, omega). split; [exact RULE | ]. simpl.
        destruct (Prelude.eqb (inl A : Sigma) (inl A)) eqn: EQ; [exact IN | now rewrite eqb_neq in EQ].
    + assert (DECLARED : L.In A (nonterminal_symbols (G_aug G))).
      { unfold isNullable in NULL. rewrite rtc_iff_rtcn in NULL. destruct NULL as [n DERIVES].
        change (rtcn (derive G) n [inl A] (word [])) in DERIVES.
        pose proof (nonterminal_derives_inv G n A [] DERIVES) as (m & omega & COUNT & RULE & STEP).
        obtain [_ RULES] with GOOD by G_aug_isCFG. now obtain [DECLARED _] with RULE by RULES.
      }
      assert (TEST : Nullable.nonterminal G A = true) by now rewrite Nullable.nonterminal_spec.
      eapply IH. intros X IN VALID. eapply COVER; [ | exact VALID].
      simpl. rewrite TEST. now right.
Qed.

End COMPUTATION.

Section REALIZATION.

Context {N : Type} {T : Type} (G : CFG.t N T).

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.

Lemma rm_derives_cons (X : Sigma) (alpha : list Sigma) (beta : list Sigma)
  (SYMBOL : L.In X (vocabulary (G_aug G)))
  (PATH : rtc (rm_derive G) alpha beta)
  : rtc (rm_derive G) (X :: alpha) (X :: beta).
Proof.
  assert (SINGLE : [X] ∈* vocabulary (G_aug G)) by now econs.
  exact (proj1 (rm_derives_closure G [X] alpha beta [] SINGLE (L.Forall_nil _) PATH)).
Qed.

Lemma first_realizes (gamma : list Sigma) (t : T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SYMBOLS : gamma ∈* vocabulary (G_aug G))
  (FIRST : first G gamma t)
  : exists z, (t :: z) ∈* terminal_symbols (G_aug G) /\ rtc (rm_derive G) gamma (map inr (t :: z)).
Proof.
  induction FIRST as [t gamma TERMINAL | A omega gamma t RULE FIRST IH | A gamma t NULL FIRST IH];
    rewrite L.Forall_cons_iff in SYMBOLS; destruct SYMBOLS as [HEAD TAIL].
  - obtain (z & Z & PATH) with GOOD PRODUCTIVE TAIL by all_productive_word.
    exists z. split; [now econs | ].
    exact (rm_derives_cons _ _ _ HEAD PATH).
  - obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with RULE by RULES.
    obtain (x & X & PATH) with RHS by IH.
    obtain (y & Y & REST) with GOOD PRODUCTIVE TAIL by all_productive_word.
    assert (WORD : (t :: x ++ y) ∈* terminal_symbols (G_aug G)).
    { change ((t :: x) ++ y ∈* terminal_symbols (G_aug G)). now rewrite L.Forall_app. }
    exists (x ++ y). split; [exact WORD | ].
    eapply rtc_trans with (y := [inl A] ++ map inr y).
    + exact (rm_derives_cons _ _ _ HEAD REST).
    + eapply rtc_cons with (y := omega ++ map inr y).
      * pose proof (rm_derive_intro G [] y A omega (L.Forall_nil _) Y RULE) as STEP.
        now rewrite word_terminal_string in STEP.
      * pose proof (rm_derives_closure G [] _ _ _ (L.Forall_nil _) Y PATH) as [_ APPEND].
        rewrite word_terminal_string, <- L.map_app in APPEND. exact APPEND.
  - obtain (z & Z & PATH) with TAIL by IH. exists z. split; [exact Z | ].
    eapply rtc_trans with (y := [inl A] ++ map inr (t :: z)).
    + exact (rm_derives_cons _ _ _ HEAD PATH).
    + eapply nullable_rightmost_context with (alpha := []) (gamma := [inl A]) (z := t :: z); eauto.
Qed.

End REALIZATION.

End First.

Module LR1Item.

Section CONSTRUCTION.

Context {N : Type} {T : Type} (G : CFG.t N T) {N_isPoset : isPoset N} {T_isPoset : isPoset T} {HsOrd_N : HsOrd N} {HsOrd_T : HsOrd T}.

#[local] Abbreviation Sigma := (N_aug N + T_aug T)%type.
#[local] Abbreviation Item := (LR0Item.t * T_aug T)%type.

Definition all : list Item :=
  L.list_prod (LR0Item.all G) (terminal_symbols (G_aug G)).

Definition tail (i : LR0Item.t) : list Sigma :=
  maybe [] (fun rho => L.skipn (S (snd i)) (snd rho)) (LR0Item.rule G i).

Definition predictions (i : LR0Item.t) : list Item * list LR0Item.t :=
  let js := LR0Item.epsilon G i in
  if L.null js then
    ([], [])
  else
    (L.list_prod js (First.first_set G (tail i)), if Nullable.word G (tail i) then js else []).

Definition epsilon : Item -> list Item :=
  let table := FPM.tabulate predictions (LR0Item.all G) in
  fun '(i, t) =>
  match FPM.lookup i table with
  | Some (fixed, inherited) => fixed ++ map (fun j => (j, t)) inherited
  | None => []
  end.

Lemma epsilon_spec (i : LR0Item.t) (j : LR0Item.t) (t : T_aug T) (t' : T_aug T)
  : L.In (j, t') (epsilon (i, t)) <-> (L.In j (LR0Item.epsilon G i) /\ (L.In t' (First.first_set G (tail i)) \/ Nullable.word G (tail i) = true /\ t' = t)).
Proof.
  unfold epsilon. rewrite FPM.lookup_tabulate.
  destruct (L.in_dec _ i (LR0Item.all G)) as [VALID | INVALID].
  - unfold predictions, L.null. destruct (LR0Item.epsilon G i) as [ | k js].
    + simpl. tauto.
    + rewrite L.in_app_iff, L.in_prod_iff, L.in_map_iff. destruct (Nullable.word G (tail i)).
      * split.
        { intros [(IN & FIRST) | (k' & EQ & IN)]; [tauto | ].
          inv EQ. tauto.
        }
        { intros (IN & [FIRST | (_ & ->)]); [tauto | ].
          right. now exists j.
        }
      * split.
        { intros [(IN & FIRST) | (k' & EQ & [])]. tauto. }
        { intros (IN & [FIRST | (EQ & _)]); [tauto | discriminate]. }
  - split; [intros [] | ]. intros [EDGE _]. rewrite LR0Item.epsilon_spec in EDGE.
    destruct EDGE as (A & NEXT & _). obtain [VALID _] with NEXT by LR0Item.next_valid.
    eapply INVALID. now rewrite LR0Item.all_spec.
Qed.

Lemma epsilon_in_all (p : Item)
  (VALID : L.In p all)
  : forall q, L.In q (epsilon p) -> L.In q all.
Proof.
  destruct p as [i t]. intros [j t'] EDGE. unfold all in VALID |- *. rewrite L.in_prod_iff in VALID |- *.
  rewrite epsilon_spec in EDGE. destruct EDGE as (IN & [FIRST | (_ & ->)]); split; eauto using LR0Item.epsilon_in_all, First.first_set_terminal.
  exact (proj2 VALID).
Qed.

Definition seeds : list Item -> fset Item :=
  let items := FS.fromList (LR0Item.all G) in
  let tokens := FS.fromList (terminal_symbols (G_aug G)) in
  fun I => FS.fromList (L.filter (fun '(i, t) => FS.mem i items && FS.mem t tokens) I).

Lemma seeds_spec (I : list Item) (p : Item)
  : L.In p (FSet.data (seeds I)) <-> (L.In p I /\ L.In p all).
Proof.
  destruct p as [i t]. unfold seeds, all.
  now rewrite FS.in_fromList_eq_iff, L.filter_In, Bool.andb_true_iff, !FS.mem_eq_spec, !FS.in_fromList_eq_iff, L.in_prod_iff.
Qed.

Corollary seeds_in_all (I : list Item)
  : forall p, L.In p (FSet.data (seeds I)) -> L.In p all.
Proof.
  intros p IN. now rewrite seeds_spec in IN.
Qed.

Definition closure_set : list Item -> fset Item :=
  let edges := epsilon in
  let init := seeds in
  let close := Worklist.closure edges (fun p => L.In p all) epsilon_in_all (Worklist.domain_finite_of_list all) in
  fun I => close (init I) (seeds_in_all I).

Definition closure : list Item -> list Item :=
  let close := closure_set in
  fun I => FSet.data (close I).

Corollary closure_in_all (I : list Item) (p : Item)
  (IN : L.In p (closure I))
  : L.In p all.
Proof.
  eapply Worklist.closure_in_domain with (domain := fun p : Item => L.In p all). exact IN.
Qed.

Lemma closure_complete (I : list Item)
  : (forall p, L.In p I -> L.In p all -> L.In p (closure I)) /\ (forall p, forall q, L.In p (closure I) -> L.In q (epsilon p) -> L.In q (closure I)).
Proof.
  pose proof (Worklist.closure_complete epsilon (fun p => L.In p all) epsilon_in_all (Worklist.domain_finite_of_list all) (seeds I) (seeds_in_all I)) as [START STEP].
  split; [ | exact STEP]. intros p IN VALID. eapply START. now rewrite seeds_spec.
Qed.

Definition shift (I : list Item) : Sigma -> list Item :=
  let moves := map (fun '(i, t) => (LR0Item.next G i, (LR0Item.advance i, t))) I in
  fun X => L.mapMaybe (fun '(Y, p) => if Prelude.eqb Y (Some X) then Some p else None) moves.

Definition goto : list Item -> Sigma -> list Item :=
  let close := closure in
  fun I => let step := shift I in fun X => close (step X).

Definition initial : list Item :=
  closure [((0, 0), EOF)].

Definition goto_word (gamma : list Sigma) : list Item :=
  L.fold_left goto gamma initial.

Lemma goto_contains (I : list Item) (X : Sigma) (i : LR0Item.t) (t : T_aug T)
  (IN : L.In (i, t) I)
  (TOKEN : L.In t (terminal_symbols (G_aug G)))
  (NEXT : LR0Item.next G i = Some X)
  : L.In (LR0Item.advance i, t) (goto I X).
Proof.
  pose proof (closure_complete (shift I X)) as [START _]. eapply START.
  - unfold shift. rewrite L.in_mapMaybe_iff. exists (LR0Item.next G i, (LR0Item.advance i, t)). split.
    + rewrite L.in_map_iff. now exists (i, t).
    + destruct (Prelude.eqb (LR0Item.next G i) (Some X)) eqn: EQ; [reflexivity | now rewrite eqb_neq in EQ].
  - unfold all. rewrite L.in_prod_iff, LR0Item.all_spec. split; [ | exact TOKEN]. now obtain [_ VALID] with NEXT by LR0Item.next_valid.
Qed.

Variant valid_prefix (gamma : list Sigma) (i : LR0Item.t) (t : T_aug T) : Prop :=
  | valid_prefix_intro (A : N_aug N) (beta : list Sigma) (omega : list Sigma) (alpha : list Sigma) (z : list (T_aug T))
    (LOOK : t = L.hd EOF z)
    (RULE : LR0Item.rule G i = Some (A, beta ++ omega))
    (DOT : snd i = length beta)
    (EQ : gamma = alpha ++ beta)
    (ALPHA : alpha ∈* vocabulary (G_aug G))
    (Z : z ∈* terminal_symbols (G_aug G))
    (DERIVES : rtc (rm_derive G) [inl start_symbol'] (alpha ++ inl A :: map inr z))
    : valid_prefix gamma i t.

Corollary initial_valid_prefix
  : valid_prefix [] (0, 0) EOF.
Proof.
  eapply valid_prefix_intro with (beta := []) (alpha := []) (z := []); try reflexivity; econs.
Qed.

Lemma valid_prefix_advance (gamma : list Sigma) (i : LR0Item.t) (t : T_aug T) (X : Sigma)
  (PREFIX : valid_prefix gamma i t)
  (NEXT : LR0Item.next G i = Some X)
  : valid_prefix (gamma ++ [X]) (LR0Item.advance i) t.
Proof.
  destruct PREFIX as [A beta omega alpha z LOOK RULE DOT EQ ALPHA Z DERIVES].
  unfold LR0Item.next, B.dollar in NEXT. rewrite RULE in NEXT. simpl in NEXT.
  rewrite DOT, L.nth_error_app2, Nat.sub_diag in NEXT by lia.
  destruct omega as [ | Y omega]; inv NEXT.
  eapply valid_prefix_intro with (beta := beta ++ [X]) (omega := omega) (alpha := alpha); eauto.
  - change (LR0Item.rule G i = Some (A, (beta ++ [X]) ++ omega)). now rewrite <- L.app_assoc.
  - simpl. rewrite L.length_app. simpl. lia.
  - now rewrite L.app_assoc.
Qed.

Lemma valid_prefix_predict (gamma : list Sigma) (i : LR0Item.t) (t : T_aug T) (j : LR0Item.t) (t' : T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (PREFIX : valid_prefix gamma i t)
  (EDGE : L.In (j, t') (epsilon (i, t)))
  : valid_prefix gamma j t'.
Proof.
  destruct PREFIX as [A beta omega alpha z LOOK RULE DOT EQ ALPHA Z DERIVES].
  rewrite epsilon_spec in EDGE. destruct EDGE as [EDGE PREDICT]. rewrite LR0Item.epsilon_spec in EDGE. destruct EDGE as (B & NEXT & ZERO & omega' & RULE').
  unfold LR0Item.next, B.dollar in NEXT. rewrite RULE in NEXT. simpl in NEXT.
  rewrite DOT, L.nth_error_app2, Nat.sub_diag in NEXT by lia.
  destruct omega as [ | Y omega]; inv NEXT.
  assert (PRODUCTION : L.In (A, beta ++ inl B :: omega) (production_rules (G_aug G))).
  { eapply L.nth_error_In. exact RULE. }
  obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ RHS] with PRODUCTION by RULES.
  rewrite L.Forall_app, L.Forall_cons_iff in RHS. destruct RHS as (BETA & B_IN & OMEGA).
  assert (SUFFIX : tail i = omega).
  { unfold tail. rewrite RULE, DOT. cbn [maybe B.maybe snd].
    rewrite L.skipn_app, L.skipn_all2 by lia. replace (S (length beta) - length beta) with 1 by lia. reflexivity.
  }
  rewrite SUFFIX, First.first_set_spec, Nullable.word_spec in PREDICT by assumption.
  assert (REAL : exists y, t' = L.hd EOF (y ++ z) /\ y ∈* terminal_symbols (G_aug G) /\ rtc (rm_derive G) omega (map inr y)).
  { destruct PREDICT as [FIRST | (NULL & ->)].
    - obtain (x & X & PATH) with GOOD PRODUCTIVE OMEGA FIRST by First.first_realizes.
      exists (t' :: x). now splits.
    - exists []. splits; [reflexivity | econs | ].
      unfold isNullable in NULL. rewrite rtc_iff_rtcn in NULL. destruct NULL as [n PATH].
      eapply rightmost_normalization with (z := []) (n := n); eauto.
  }
  destruct REAL as (y & HD & Y & TAIL).
  assert (CONTEXT : L.Forall (fun X => L.In X (vocabulary (G_aug G))) (alpha ++ beta ++ [inl B])).
  { rewrite !L.Forall_app. splits; eauto. }
  assert (EXPAND : rm_derive G (alpha ++ inl A :: map inr z) (alpha ++ beta ++ inl B :: omega ++ map inr z)).
  { replace (alpha ++ beta ++ inl B :: omega ++ map inr z) with (alpha ++ (beta ++ inl B :: omega) ++ map inr z) by now rewrite <- !L.app_assoc.
    obtain STEP with ALPHA Z PRODUCTION by rm_derive_intro.
    now rewrite word_terminal_string in STEP.
  }
  assert (FINISH : rtc (rm_derive G) (alpha ++ beta ++ inl B :: omega ++ map inr z) (alpha ++ beta ++ inl B :: map inr (y ++ z))).
  { rewrite <- word_terminal_string with (G := G) in TAIL.
    pose proof (rm_derives_closure G [] _ _ _ (L.Forall_nil _) Z TAIL) as [_ APPEND].
    assert (EMPTY : [] ∈* terminal_symbols (G_aug G)) by econs.
    obtain [PREPEND _] with CONTEXT EMPTY APPEND by rm_derives_closure.
    rewrite !word_terminal_string in PREPEND. rewrite L.map_app.
    simpl in PREPEND. rewrite <- !L.app_assoc in PREPEND. exact PREPEND.
  }
  eapply valid_prefix_intro with (beta := []) (alpha := alpha ++ beta) (z := y ++ z); simpl; eauto.
  - now rewrite L.app_nil_r.
  - now rewrite L.Forall_app.
  - now rewrite L.Forall_app.
  - rewrite <- L.app_assoc. eapply rtc_trans; [exact DERIVES | ].
    eapply rtc_cons; eauto.
Qed.

Lemma closure_valid (I : list Item) (gamma : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  (SEED : forall i, forall t, L.In (i, t) I -> valid_prefix gamma i t)
  : forall i, forall t, L.In (i, t) (closure I) -> valid_prefix gamma i t.
Proof.
  intros i t IN. eapply Worklist.closure_sound with (P := fun p => valid_prefix gamma (fst p) (snd p)) (x := (i, t)); [ | | exact IN].
  - intros [j t'] [k t''] PREFIX EDGE. eapply valid_prefix_predict; eauto.
  - intros [j t'] START. rewrite seeds_spec in START. now eapply SEED.
Qed.

Lemma goto_word_valid (gamma : list Sigma)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : forall i, forall t, L.In (i, t) (goto_word gamma) -> valid_prefix gamma i t.
Proof.
  unfold goto_word. induction gamma as [ | X gamma IH] using L.rev_ind.
  - eapply closure_valid; [exact GOOD | exact PRODUCTIVE | ].
    intros i t [EQ | []]. inv EQ. eapply initial_valid_prefix.
  - rewrite L.fold_left_app. cbn [L.fold_left]. eapply closure_valid; [exact GOOD | exact PRODUCTIVE | ].
    intros i t IN. unfold shift in IN. rewrite L.in_mapMaybe_iff in IN.
    destruct IN as (p & EDGE & EQ). rewrite L.in_map_iff in EDGE. destruct EDGE as ([j t'] & <- & IN).
    destruct (Prelude.eqb (LR0Item.next G j) (Some X)) eqn: NEXT; [ | discriminate].
    rewrite eqb_eq in NEXT. inv EQ. eapply valid_prefix_advance; eauto.
Qed.

Lemma goto_rule_prefix (I : list Item) (r : nat) (A : N_aug N) (beta : list Sigma) (omega : list Sigma) (t : T_aug T)
  (RULE : L.nth_error (LR0Item.rules G) r = Some (A, beta ++ omega))
  (TOKEN : L.In t (terminal_symbols (G_aug G)))
  (IN : L.In ((r, 0), t) I)
  : L.In ((r, length beta), t) (L.fold_left goto beta I).
Proof.
  revert omega RULE. induction beta as [ | X beta IH] using L.rev_ind; intros omega RULE.
  - exact IN.
  - rewrite L.fold_left_app, L.length_app. simpl.
    replace (length beta + 1) with (S (length beta)) by lia.
    change (L.In (LR0Item.advance (r, length beta), t) (goto (L.fold_left goto beta I) X)).
    eapply goto_contains; [ | exact TOKEN | ].
    + eapply IH with (omega := X :: omega). now rewrite <- L.app_assoc in RULE.
    + unfold LR0Item.next, LR0Item.rule, B.dollar. simpl. rewrite RULE. simpl.
      rewrite <- L.app_assoc, L.nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma goto_word_closed (gamma : list Sigma) (p : Item) (q : Item)
  (IN : L.In p (goto_word gamma))
  (EDGE : L.In q (epsilon p))
  : L.In q (goto_word gamma).
Proof.
  unfold goto_word in IN |- *. destruct gamma as [ | X gamma _] using L.rev_ind.
  - pose proof (closure_complete [((0, 0), EOF)]) as [_ NEXT]. eapply NEXT; eauto.
  - rewrite L.fold_left_app in IN |- *.
    pose proof (closure_complete (shift (L.fold_left goto gamma initial) X)) as [_ NEXT]. eapply NEXT; eauto.
Qed.

Corollary hd_terminal (z : list (T_aug T))
  (Z : z ∈* terminal_symbols (G_aug G))
  : L.In (L.hd EOF z) (terminal_symbols (G_aug G)).
Proof.
  destruct z; [now left | now inv Z].
Qed.

Definition predicts (gamma : list Sigma) : Prop :=
  forall alpha, forall A, forall beta, gamma = alpha ++ inl A :: beta -> forall r, forall omega, L.nth_error (LR0Item.rules G) r = Some (A, omega) -> forall t, forall z, (t :: z) ∈* terminal_symbols (G_aug G) -> rtc (derive G) (beta ++ [inr EOF]) (map inr (t :: z)) -> L.In ((r, 0), t) (goto_word alpha).

Lemma initial_predicts
  : predicts [inl start_symbol'].
Proof.
  intros alpha A beta EQ r omega RULE t z Z PATH. destruct alpha as [ | X alpha]; simpl in EQ.
  - inv EQ. destruct r as [ | r].
    + rewrite rtc_iff_rtcn in PATH. destruct PATH as [n PATH].
      pose proof (terminal_string_derives_inv G n [EOF] _ PATH) as [_ EQ]. simpl in EQ. inv EQ.
      pose proof (closure_complete [((0, 0), EOF)]) as [START _]. eapply START; [now left | ].
      unfold all. rewrite L.in_prod_iff, LR0Item.all_spec. split; [ | now left].
      econs; [reflexivity | ]. simpl. lia.
    + obtain NONSTART with RULE by LR0Item.rules_succ_nonstart. contradiction.
  - destruct alpha; discriminate EQ.
Qed.

Lemma predicts_terminal_suffix (alpha : list Sigma) (A : N_aug N) (z : list (T_aug T)) (r : nat) (omega : list Sigma)
  (PREDICTS : predicts (alpha ++ inl A :: map inr z))
  (Z : z ∈* terminal_symbols (G_aug G))
  (RULE : L.nth_error (LR0Item.rules G) r = Some (A, omega))
  : L.In ((r, 0), L.hd EOF z) (goto_word alpha).
Proof.
  assert (EXT : (z ++ [EOF]) ∈* terminal_symbols (G_aug G)).
  { rewrite L.Forall_app. split; [exact Z | ]. econs; [now left | econs]. }
  assert (EQ : z ++ [EOF] = L.hd EOF z :: L.tl (z ++ [EOF])) by now destruct z.
  eapply PREDICTS with (A := A) (beta := map inr z) (omega := omega) (z := L.tl (z ++ [EOF])); [reflexivity | exact RULE | | ].
  - now rewrite <- EQ.
  - rewrite <- EQ, L.map_app. econs.
Qed.

Lemma rm_derive_predicts (gamma : list Sigma) (gamma' : list Sigma)
  (GOOD : isCFG G)
  (PREDICTS : predicts gamma)
  (STEP : rm_derive G gamma gamma')
  : predicts gamma'.
Proof.
  destruct STEP as [alpha z A omega ALPHA Z RULE].
  rewrite word_terminal_string in PREDICTS |- *.
  change (predicts (alpha ++ inl A :: map inr z)) in PREDICTS.
  intros alpha' B beta' EQ r omega' RULE' t x X PATH.
  obtain [(beta & EARLIER) | (alpha'' & PREFIX & RHS)] with EQ by split_occurrence_app.
  - eapply PREDICTS with (A := B) (beta := beta ++ inl A :: map inr z) (omega := omega') (z := x); [ | exact RULE' | exact X | ].
    + rewrite EARLIER. now rewrite <- L.app_assoc.
    + rewrite EARLIER, <- L.app_assoc in EQ. apply L.app_inv_head in EQ. injection EQ as <-.
      rewrite <- !L.app_assoc in PATH |- *. simpl in PATH |- *.
      rewrite EARLIER, L.Forall_app, L.Forall_cons_iff in ALPHA. destruct ALPHA as (_ & _ & BETA).
      assert (END : (map inr z ++ [inr EOF]) ∈* vocabulary (G_aug G)).
      { rewrite L.Forall_app. split.
        - rewrite <- word_terminal_string with (G := G). now eapply terminal_string_in_vocabulary.
        - econs; [ | econs]. rewrite in_vocabulary_iff. now left.
      }
      eapply rtc_cons; [exact (derive_intro G beta _ A omega BETA END RULE) | now rewrite <- L.app_assoc in PATH].
  - obtain [(beta & INSIDE) | (alpha''' & PREFIX' & IMPOSSIBLE)] with RHS by split_occurrence_app.
    + obtain (s & INDEX) with RULE by L.In_nth_error.
      obtain START with PREDICTS Z INDEX by predicts_terminal_suffix.
      assert (ITEM : L.In ((s, length alpha''), L.hd EOF z) (goto_word alpha')).
      { unfold goto_word. rewrite PREFIX, L.fold_left_app. eapply goto_rule_prefix; [ | now eapply hd_terminal | exact START].
        rewrite <- INSIDE. exact INDEX.
      }
      eapply goto_word_closed; [exact ITEM | ]. rewrite epsilon_spec.
      assert (ITEM_RULE : LR0Item.rule G (s, length alpha'') = Some (A, omega)) by exact INDEX.
      split.
      * rewrite LR0Item.epsilon_spec. exists B. splits.
        { unfold LR0Item.next, B.dollar. rewrite ITEM_RULE, INSIDE. simpl.
          rewrite L.nth_error_app2 by lia. now rewrite Nat.sub_diag.
        }
        { reflexivity. }
        { now exists omega'. }
      * assert (SUFFIX : tail (s, length alpha'') = beta).
        { unfold tail. rewrite ITEM_RULE, INSIDE. cbn [maybe B.maybe snd].
          rewrite L.skipn_app, L.skipn_all2 by lia. replace (S (length alpha'') - length alpha'') with 1 by lia. reflexivity.
        }
        rewrite INSIDE, <- L.app_assoc in RHS. apply L.app_inv_head in RHS. injection RHS as <-.
        replace ((beta ++ map inr z) ++ [inr EOF]) with (beta ++ map inr (z ++ [EOF])) in PATH by now rewrite L.map_app, <- L.app_assoc.
        rewrite SUFFIX. obtain [(NULL & SAME) | (y & Y & DERIVES)] with X PATH by derives_before_terminal_suffix.
        { right. split.
          - rewrite Nullable.word_spec; [exact NULL | exact GOOD | ].
            obtain [_ RULES] with GOOD by G_aug_isCFG. obtain [_ SYMBOLS] with RULE by RULES.
            now rewrite INSIDE, L.Forall_app, L.Forall_cons_iff in SYMBOLS.
          - now destruct z; inv SAME.
        }
        { left. rewrite First.first_set_spec by exact GOOD. eapply First.first_derives; eauto. }
    + assert (IN : L.In (inl B) (map inr z)).
      { rewrite IMPOSSIBLE, L.in_app_iff. right. now left. }
      rewrite L.in_map_iff in IN. destruct IN as (t' & EQ' & IN). discriminate.
Qed.

Theorem goto_word_valid_iff (gamma : list Sigma) (i : LR0Item.t) (a : T_aug T)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : L.In (i, a) (goto_word gamma) <-> valid_prefix gamma i a.
Proof.
  split; [now eapply goto_word_valid | ].
  intros [A beta omega alpha z -> RULE DOT -> ALPHA Z DERIVES].
  assert (PREDICTS : predicts (alpha ++ inl A :: map inr z)).
  { induction DERIVES as [ | gamma gamma' PATH IH STEP].
    - eapply initial_predicts.
    - eapply rm_derive_predicts; eauto.
  }
  unfold goto_word. rewrite L.fold_left_app. destruct i as [r d]. simpl in DOT. subst d.
  eapply goto_rule_prefix; [exact RULE | now eapply hd_terminal | ].
  eapply predicts_terminal_suffix; eauto.
Qed.

Theorem goto_word_core (gamma : list Sigma) (i : LR0Item.t)
  (GOOD : isCFG G)
  (PRODUCTIVE : isAllProductive G)
  : L.In i (map fst (goto_word gamma)) <-> LR0Item.valid_prefix G gamma i.
Proof.
  rewrite L.in_map_iff. split.
  - intros ([j t] & EQ & IN). simpl in EQ. subst j. rewrite goto_word_valid_iff in IN by assumption.
    destruct IN as [A beta omega alpha z LOOK RULE DOT EQ ALPHA Z DERIVES]. econs; eauto.
  - intros [A beta omega alpha z RULE DOT EQ ALPHA Z DERIVES].
    exists (i, L.hd EOF z). split; [reflexivity | ]. rewrite goto_word_valid_iff by assumption. econs; eauto.
Qed.

End CONSTRUCTION.

End LR1Item.

End FactsAboutCFG.
