Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.

Module Scan.

Section STATEFUL.

Context {Sigma : Type} {Tag : Type} {State : Type}.
Context (finish : State -> bool) (step : State -> list Sigma -> option (Tag * list Sigma * list Sigma * State)).
Hypothesis PROGRESS : forall s, forall cs, forall tag, forall c, forall word, forall suffix, forall s', step s cs = Some (tag, c :: word, suffix, s') -> strict_suffix cs suffix.

(** The state travels with the remaining input. Only the input decreases.
    The final state can reject unfinished constructs at end of input. *)
Fixpoint scan_state_go (s : State) (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) {struct H_SN} : option (list (Tag * list Sigma)) :=
  if L.null cs then
    if finish s then Some [] else None
  else
    match B.Some_dec (step s cs) with
    | inl (@exist _ _ (tag, c :: word, suffix, s') ONE) => fmap (fun tokens : list (Tag * list Sigma) => (tag, c :: word) :: tokens) (scan_state_go s' suffix (SN.sn_inv cs H_SN suffix (PROGRESS s cs tag c word suffix s' ONE)))
    | _ => None
    end.

Lemma scan_state_go_pirrel (s : State) (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) (H_SN' : SN.sn strict_suffix cs)
  : scan_state_go s cs H_SN = scan_state_go s cs H_SN'.
Proof.
  revert s cs H_SN H_SN'. fix IH 3. intros s cs [MORE] [MORE'].
  destruct cs as [ | c cs]; [reflexivity | ].
  cbn [scan_state_go SN.sn_inv L.null].
  destruct (B.Some_dec (step s (c :: cs))) as [[[[[tag word] suffix] s'] ONE] | NONE]; [ | reflexivity].
  destruct word as [ | c' word]; [reflexivity | ]. simpl. f_equal. apply IH.
Qed.

Definition scan_state (s : State) (cs : list Sigma) : option (list (Tag * list Sigma)) :=
  scan_state_go s cs (SN.strict_suffix_hasSN cs).

Lemma scan_state_unfold (s : State) (cs : list Sigma)
  : scan_state s cs = if L.null cs then if finish s then Some [] else None else match step s cs with Some (tag, c :: word, suffix, s') => fmap (fun tokens : list (Tag * list Sigma) => (tag, c :: word) :: tokens) (scan_state s' suffix) | _ => None end.
Proof.
  unfold scan_state at 1. destruct (SN.strict_suffix_hasSN cs) as [MORE].
  destruct cs as [ | c cs]; [reflexivity | ].
  cbn [scan_state_go SN.sn_inv L.null].
  destruct (B.Some_dec (step s (c :: cs))) as [[[[[tag word] suffix] s'] ONE] | NONE].
  - destruct word as [ | c' word]; cbn beta iota.
    + now rewrite ONE.
    + rewrite scan_state_go_pirrel with (H_SN' := SN.strict_suffix_hasSN suffix). now rewrite ONE.
  - now rewrite NONE.
Qed.

End STATEFUL.

Section ITERATION.

Context {Sigma : Type} {Tag : Type} (SCAN : list Sigma -> option (Tag * list Sigma * list Sigma)).

Hypothesis SPLIT : forall cs : list Sigma, forall tag : Tag, forall word : list Sigma, forall suffix : list Sigma, SCAN cs = Some (tag, word, suffix) -> cs = word ++ suffix.

Lemma scan_strict_suffix (cs : list Sigma) (tag : Tag) (c : Sigma) (word : list Sigma) (suffix : list Sigma)
  (ONE : SCAN cs = Some (tag, c :: word, suffix))
  : strict_suffix cs suffix.
Proof.
  eapply strict_suffix_intro with (prefix := c :: word); [discriminate | ].
  eapply SPLIT. exact ONE.
Qed.

Definition stateless (_ : unit) (cs : list Sigma) : option (Tag * list Sigma * list Sigma * unit) :=
  fmap (fun token => (token, tt)) (SCAN cs).

Lemma stateless_progress (s : unit) (cs : list Sigma) (tag : Tag) (c : Sigma) (word : list Sigma) (suffix : list Sigma) (s' : unit)
  (ONE : stateless s cs = Some (tag, c :: word, suffix, s'))
  : strict_suffix cs suffix.
Proof.
  unfold stateless in ONE. destruct (SCAN cs) as [token | ] eqn: SCAN_ONE; [ | discriminate].
  inv ONE. exact (scan_strict_suffix cs tag c word suffix SCAN_ONE).
Qed.

Definition scan_all_go : forall cs : list Sigma, SN.sn strict_suffix cs -> option (list (Tag * list Sigma)) :=
  scan_state_go (fun _ => true) stateless stateless_progress tt.

Corollary scan_all_go_pirrel (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) (H_SN' : SN.sn strict_suffix cs)
  : scan_all_go cs H_SN = scan_all_go cs H_SN'.
Proof.
  apply scan_state_go_pirrel.
Qed.

Definition scan_all : list Sigma -> option (list (Tag * list Sigma)) :=
  scan_state (fun _ => true) stateless stateless_progress tt.

Lemma scan_all_unfold (cs : list Sigma)
  : scan_all cs = if L.null cs then Some [] else match SCAN cs with Some (tag, c :: word, suffix) => fmap (fun tokens : list (Tag * list Sigma) => (tag, c :: word) :: tokens) (scan_all suffix) | _ => None end.
Proof.
  unfold scan_all. rewrite scan_state_unfold. unfold stateless.
  destruct (SCAN cs) as [[[tag word] suffix] | ]; reflexivity.
Qed.

Inductive tokenizes : list Sigma -> list (Tag * list Sigma) -> Prop :=
  | tokenizes_nil
    : tokenizes [] []
  | tokenizes_cons (cs : list Sigma) (tag : Tag) (word : list Sigma) (suffix : list Sigma) (tokens : list (Tag * list Sigma))
    (ONE : SCAN cs = Some (tag, word, suffix))
    (NONEMPTY : word ≠ [])
    (REST : tokenizes suffix tokens)
    : tokenizes cs ((tag, word) :: tokens).

Lemma scan_all_sound (cs : list Sigma) (tokens : list (Tag * list Sigma))
  (ALL : scan_all cs = Some tokens)
  : tokenizes cs tokens.
Proof.
  pose proof (SN.strict_suffix_hasSN cs) as H_SN.
  revert tokens ALL.
  induction H_SN as [cs MORE IH]; intros tokens ALL.
  rewrite scan_all_unfold in ALL.
  destruct cs as [ | c cs].
  - inv ALL. econs.
  - destruct (SCAN (c :: cs)) as [[[tag word] suffix] | ] eqn: ONE; [ | discriminate].
    destruct word as [ | c' word]; [discriminate | ].
    destruct (scan_all suffix) as [tokens' | ] eqn: REST; [ | discriminate].
    cbn [maybe B.maybe] in ALL. inv ALL.
    eapply tokenizes_cons with (suffix := suffix).
    + exact ONE.
    + discriminate.
    + eapply IH; [ | exact REST].
      eapply scan_strict_suffix. exact ONE.
Qed.

Lemma scan_all_complete (cs : list Sigma) (tokens : list (Tag * list Sigma))
  (TOKENS : tokenizes cs tokens)
  : scan_all cs = Some tokens.
Proof.
  induction TOKENS as [ | cs tag word suffix tokens ONE NONEMPTY REST IH].
  - reflexivity.
  - obtain DECOMP with ONE by SPLIT.
    destruct word as [ | c word]; [contradiction | ].
    subst cs. rewrite scan_all_unfold, ONE, IH. reflexivity.
Qed.

Theorem scan_all_spec (cs : list Sigma) (tokens : list (Tag * list Sigma))
  : scan_all cs = Some tokens <-> tokenizes cs tokens.
Proof.
  split.
  - intros ALL. now eapply scan_all_sound.
  - intros TOKENS. now eapply scan_all_complete.
Qed.

Theorem scan_all_rejects (cs : list Sigma)
  : scan_all cs = None <-> (forall tokens : list (Tag * list Sigma), ~ tokenizes cs tokens).
Proof.
  split.
  - intros ALL tokens TOKENS.
    rewrite <- scan_all_spec in TOKENS. congruence.
  - intros REJECT.
    destruct (scan_all cs) as [tokens | ] eqn: ALL; [ | reflexivity].
    exfalso. eapply REJECT with (tokens := tokens).
    now rewrite <- scan_all_spec.
Qed.

Lemma tokenizes_consumes (cs : list Sigma) (tokens : list (Tag * list Sigma))
  (TOKENS : tokenizes cs tokens)
  : L.concat (L.map snd tokens) = cs.
Proof.
  induction TOKENS as [ | cs tag word suffix tokens ONE NONEMPTY REST IH].
  - reflexivity.
  - obtain DECOMP with ONE by SPLIT.
    simpl. now rewrite IH.
Qed.

Corollary scan_all_consumes (cs : list Sigma) (tokens : list (Tag * list Sigma))
  (ALL : scan_all cs = Some tokens)
  : L.concat (L.map snd tokens) = cs.
Proof.
  rewrite scan_all_spec in ALL. now eapply tokenizes_consumes.
Qed.

Definition prepend (tag : Tag) (word : list Sigma) (result : list (Tag * list Sigma) * list Sigma) : list (Tag * list Sigma) * list Sigma :=
  ((tag, word) :: fst result, snd result).

Fixpoint scan_until_go (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) {struct H_SN} : list (Tag * list Sigma) * list Sigma :=
  if L.null cs then
    ([], [])
  else
    match B.Some_dec (SCAN cs) with
    | inl (@exist _ _ (tag, c :: word, suffix) ONE) => prepend tag (c :: word) (scan_until_go suffix (SN.sn_inv cs H_SN suffix (scan_strict_suffix cs tag c word suffix ONE)))
    | _ => ([], cs)
    end.

Lemma scan_until_go_pirrel (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) (H_SN' : SN.sn strict_suffix cs)
  : scan_until_go cs H_SN = scan_until_go cs H_SN'.
Proof.
  revert cs H_SN H_SN'. fix IH 2. intros cs [MORE] [MORE'].
  destruct cs as [ | c cs]; [reflexivity | ].
  cbn [scan_until_go SN.sn_inv]. destruct (B.Some_dec (SCAN (c :: cs))) as [[[[tag word] suffix] ONE] | NONE]; [ | reflexivity].
  destruct word; [reflexivity | ]. cbn [L.null]. f_equal. apply IH.
Qed.

(** Scans maximal tokens until the input is empty or no token is found, and returns the tokens and the rest. *)
Definition scan_until (cs : list Sigma) : list (Tag * list Sigma) * list Sigma :=
  scan_until_go cs (SN.strict_suffix_hasSN cs).

Lemma scan_until_unfold (cs : list Sigma)
  : scan_until cs = if L.null cs then ([], []) else match SCAN cs with Some (tag, c :: word, suffix) => prepend tag (c :: word) (scan_until suffix) | _ => ([], cs) end.
Proof.
  unfold scan_until at 1. destruct (SN.strict_suffix_hasSN cs) as [MORE].
  destruct cs as [ | c cs]; [reflexivity | ].
  cbn [scan_until_go SN.sn_inv]. simpl.
  destruct (B.Some_dec (SCAN (c :: cs))) as [[[[tag word] suffix] ONE] | NONE].
  - destruct word as [ | c' word]; cbn beta iota; [now rewrite ONE | ].
    rewrite scan_until_go_pirrel with (H_SN' := SN.strict_suffix_hasSN suffix). now rewrite ONE.
  - now rewrite NONE.
Qed.

End ITERATION.

Lemma scan_all_ext {Sigma : Type} {Tag : Type} (SCAN : list Sigma -> option (Tag * list Sigma * list Sigma)) (SCAN' : list Sigma -> option (Tag * list Sigma * list Sigma)) (SPLIT : forall cs : list Sigma, forall tag : Tag, forall word : list Sigma, forall suffix : list Sigma, SCAN cs = Some (tag, word, suffix) -> cs = word ++ suffix) (SPLIT' : forall cs : list Sigma, forall tag : Tag, forall word : list Sigma, forall suffix : list Sigma, SCAN' cs = Some (tag, word, suffix) -> cs = word ++ suffix) (cs : list Sigma)
  (SAME : forall cs' : list Sigma, SCAN cs' = SCAN' cs')
  : scan_all SCAN SPLIT cs = scan_all SCAN' SPLIT' cs.
Proof.
  pose proof (SN.strict_suffix_hasSN cs) as H_SN.
  induction H_SN as [cs MORE IH].
  rewrite !scan_all_unfold.
  destruct cs as [ | c cs]; [reflexivity | ].
  rewrite <- SAME.
  destruct (SCAN (c :: cs)) as [[[tag word] suffix] | ] eqn: ONE; [ | reflexivity].
  destruct word as [ | c' word]; [reflexivity | ].
  rewrite IH; [reflexivity | ].
  eapply scan_strict_suffix; [exact SPLIT | exact ONE].
Qed.

Lemma scan_until_ext {Sigma : Type} {Tag : Type} (SCAN : list Sigma -> option (Tag * list Sigma * list Sigma)) (SCAN' : list Sigma -> option (Tag * list Sigma * list Sigma)) (SPLIT : forall cs : list Sigma, forall tag : Tag, forall word : list Sigma, forall suffix : list Sigma, SCAN cs = Some (tag, word, suffix) -> cs = word ++ suffix) (SPLIT' : forall cs : list Sigma, forall tag : Tag, forall word : list Sigma, forall suffix : list Sigma, SCAN' cs = Some (tag, word, suffix) -> cs = word ++ suffix) (cs : list Sigma)
  (SAME : forall cs' : list Sigma, SCAN cs' = SCAN' cs')
  : scan_until SCAN SPLIT cs = scan_until SCAN' SPLIT' cs.
Proof.
  induction (SN.strict_suffix_hasSN cs) as [cs _ IH].
  rewrite !scan_until_unfold, SAME. destruct (L.null cs); [reflexivity | ].
  destruct (SCAN' cs) as [[[tag [ | c word]] suffix] | ] eqn: ONE; try reflexivity.
  f_equal. apply IH. eapply scan_strict_suffix; [exact SPLIT' | exact ONE].
Qed.

End Scan.
