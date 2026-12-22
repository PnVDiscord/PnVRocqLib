Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Data.BinaryTrie.
Require Import PnV.Data.BalancedTree.
Require Import PnV.Data.Automata.
Require Import PnV.System.LGS.

Module LinearScan.

Import BinaryTrie.

Definition key : Set :=
  (N * N)%type.

Definition remember (pending : list key) : HSet.t -> HSet.t :=
  L.fold_left (fun seen => fun k => HSet.add k seen) pending.

Section SCANNER.

Context {Q : Type} {Sigma : Type} (CODE : Q -> N) (DEAD : Q -> bool) (NEXT : Q -> Sigma -> Q) (OUTPUT : Q -> option nat).

#[local] Abbreviation snapshot := (nat * list Sigma * list Sigma * N)%type.
Context (start : Q).

(** The live scanner instantiates the accumulator with [unit]. Only the
    transition-count model supplies [S] and carries a unary counter. *)
Section ACCUMULATOR.

Context {Count : Type} (tick : Count -> Count).

#[local] Abbreviation answer := (option snapshot * list key * Count)%type.

(** The snapshot holds the reversed lexeme, the suffix and its binary
    length at the last accept. A failed pair rules out a longer match,
    so an accept at that very pair must still be recorded. *)
Definition probe (failed : HSet.t) : Q -> list Sigma -> N -> list Sigma -> option snapshot -> list key -> Count -> answer :=
  fix go (q : Q) (cs : list Sigma) (i : N) (word : list Sigma) (best : option snapshot) (pending : list key) (cost : Count) {struct cs} : answer :=
    if DEAD q then
      (best, pending, cost)
    else
      let '(best', pending') :=
        match OUTPUT q with
        | None => (best, pending)
        | Some tag => (Some (tag, word, cs, i), [])
        end in
      match cs with
      | [] => (best', pending', cost)
      | c :: rest =>
        let k := (CODE q, i) in
        if HSet.mem k failed then
          (best', pending', cost)
        else
          go (NEXT q c) rest (N.pred i) (c :: word) best' (k :: pending') (tick cost)
      end.

(** Strict suffix descent depends only on how snapshots are formed.
    Even an arbitrary cache cannot make a snapshot skip any input. *)
Lemma probe_split (failed : HSet.t) (q : Q) (cs : list Sigma) (i : N) (word : list Sigma) (best : option snapshot) (pending : list key) (cost : Count) (tag : nat) (word' : list Sigma) (suffix : list Sigma) (i' : N) (pending' : list key) (cost' : Count)
  (BEST : best = Some (tag, word', suffix, i') -> L.rev word ++ cs = L.rev word' ++ suffix)
  (RUN : probe failed q cs i word best pending cost = (Some (tag, word', suffix, i'), pending', cost'))
  : L.rev word ++ cs = L.rev word' ++ suffix.
Proof.
  revert q i word best pending cost BEST RUN.
  induction cs as [ | c cs IH]; intros q i word best pending cost BEST RUN; cbn [probe] in RUN.
  - destruct (DEAD q).
    { apply BEST. congruence. }
    destruct (OUTPUT q); inv RUN; auto.
  - destruct (DEAD q).
    { apply BEST. congruence. }
    destruct (OUTPUT q) as [tag' | ]; destruct (HSet.mem (CODE q, i) failed).
    + inv RUN. reflexivity.
    + replace (L.rev word ++ c :: cs) with (L.rev (c :: word) ++ cs) by now simpl; rewrite <- L.app_assoc.
      eapply IH; [ | exact RUN]. intros EQ. inv EQ. simpl. now rewrite <- L.app_assoc.
    + apply BEST. congruence.
    + replace (L.rev word ++ c :: cs) with (L.rev (c :: word) ++ cs) by now simpl; rewrite <- L.app_assoc.
      eapply IH; [ | exact RUN]. intros EQ. simpl. rewrite <- L.app_assoc. now apply BEST.
Qed.

Definition inspect (failed : HSet.t) (cs : list Sigma) (i : N) (cost : Count) : { result : answer | probe failed start cs i [] None [] cost = result } :=
  @exist _ _ (probe failed start cs i [] None [] cost) eq_refl.

Lemma probe_shorter (failed : HSet.t) (cs : list Sigma) (i : N) (cost : Count) (tag : nat) (c : Sigma) (word : list Sigma) (suffix : list Sigma) (i' : N) (pending : list key) (cost' : Count)
  (RUN : probe failed start cs i [] None [] cost = (Some (tag, c :: word, suffix, i'), pending, cost'))
  : strict_suffix cs suffix.
Proof.
  eapply strict_suffix_intro with (prefix := L.rev (c :: word)).
  - rewrite <- L.length_zero_iff_nil, L.length_rev. discriminate.
  - obtain SPLIT with RUN by probe_split. exact SPLIT.
Qed.

Fixpoint scan_go (cs : list Sigma) (i : N) (failed : HSet.t) (tokens : list (nat * list Sigma)) (cost : Count) (H_SN : SN.sn strict_suffix cs) {struct H_SN} : option (list (nat * list Sigma)) * Count :=
  if L.null cs then
    (Some (L.rev_append tokens []), cost)
  else
    match inspect failed cs i cost with
    | @exist _ _ (Some (tag, c :: word, suffix, i'), pending, cost') RUN => scan_go suffix i' (remember pending failed) ((tag, L.rev_append (c :: word) []) :: tokens) cost' (SN.sn_inv cs H_SN suffix (probe_shorter failed cs i cost tag c word suffix i' pending cost' RUN))
    | @exist _ _ (_, _, cost') _ => (None, cost')
    end.

End ACCUMULATOR.

#[local] Abbreviation answer := (option snapshot * list key * nat)%type.

Lemma probe_erases (failed : HSet.t) (q : Q) (cs : list Sigma) (i : N) (word : list Sigma) (best : option snapshot) (pending : list key) (cost : nat)
  : fst (probe (@id unit) failed q cs i word best pending tt) = fst (probe S failed q cs i word best pending cost).
Proof.
  revert q i word best pending cost. induction cs as [ | c cs IH]; intros q i word best pending cost; cbn [probe].
  - destruct (DEAD q), (OUTPUT q); reflexivity.
  - destruct (DEAD q); [reflexivity | ]. destruct (OUTPUT q), (HSet.mem (CODE q, i) failed); try reflexivity; apply IH.
Qed.

Lemma scan_go_erases (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) (H_SN' : SN.sn strict_suffix cs)
  : forall i, forall failed, forall tokens, forall cost, fst (scan_go (@id unit) cs i failed tokens tt H_SN) = fst (scan_go S cs i failed tokens cost H_SN').
Proof.
  revert cs H_SN H_SN'. fix IH 2. intros cs [MORE] [MORE'] i failed tokens cost.
  cbn [scan_go SN.sn_inv]. destruct (L.null cs); [reflexivity | ].
  destruct (inspect (@id unit) failed cs i tt) as [[[best pending] []] OBS].
  destruct (inspect S failed cs i cost) as [[[best' pending'] cost'] OBS'].
  pose proof (probe_erases failed start cs i [] None [] cost) as EQ. rewrite OBS, OBS' in EQ.
  injection EQ as <- <-. destruct best as [[[[tag [ | c word]] suffix] i'] | ]; try reflexivity. apply IH.
Qed.

Definition size (cs : list Sigma) : N :=
  L.fold_left (fun n => fun _ : Sigma => N.succ n) cs 0%N.

Definition scan_using (cs : list Sigma) : option (list (nat * list Sigma)) * nat :=
  scan_go S cs (size cs) HSet.empty [] 0 (SN.strict_suffix_hasSN cs).

Definition scan_tokens (cs : list Sigma) : option (list (nat * list Sigma)) :=
  fst (scan_go (@id unit) cs (size cs) HSet.empty [] tt (SN.strict_suffix_hasSN cs)).

Corollary scan_tokens_spec (cs : list Sigma)
  : scan_tokens cs = fst (scan_using cs).
Proof.
  apply scan_go_erases.
Qed.

Section CORRECTNESS.

Context (LIVE : Q -> Prop) (original : list Sigma).
Hypothesis INJECTIVE : forall q, forall q', CODE q = CODE q' -> q = q'.
Hypothesis CLOSED : forall q, forall c, LIVE q -> LIVE (NEXT q c) \/ DEAD (NEXT q c) = true.

(** Each marked pair describes a unique suffix of this very input.
    The state at its left edge may itself be accepting. *)
Variant marked (k : key) : Prop :=
  | marked_intro (q : Q) (prefix : list Sigma) (c : Sigma) (rest : list Sigma)
    (LIVE_STATE : LIVE q)
    (KEY : k = (CODE q, N.of_nat (length (c :: rest))))
    (SPLIT : original = prefix ++ c :: rest)
    (NO_LONGER : LGS.scan_from_using DEAD NEXT OUTPUT (NEXT q c) rest = None).

Definition sound (failed : HSet.t) : Prop :=
  forall k, HSet.mem k failed = true -> marked k.

Lemma cached (failed : HSet.t) (q : Q) (prefix : list Sigma) (c : Sigma) (rest : list Sigma)
  (SOUND : sound failed)
  (SPLIT : original = prefix ++ c :: rest)
  (HIT : HSet.mem (CODE q, N.of_nat (length (c :: rest))) failed = true)
  : LGS.scan_from_using DEAD NEXT OUTPUT (NEXT q c) rest = None.
Proof.
  obtain [q' prefix' c' rest' STATE KEY INPUT BAD] with HIT by SOUND.
  injection KEY as CODE_EQ SIZE. obtain <- with CODE_EQ by INJECTIVE.
  assert (LEN : length (c :: rest) = length (c' :: rest')).
  { apply Nat2N.inj. simpl. congruence. }
  rewrite SPLIT in INPUT.
  assert (TOTAL : length (prefix ++ c :: rest) = length (prefix' ++ c' :: rest')) by now rewrite INPUT.
  rewrite !L.length_app in TOTAL.
  assert (PREFIX : length prefix = length prefix') by lia.
  obtain (_ & TAIL) with INPUT PREFIX by L.app_eq_length_inv.
  injection TAIL as -> ->. exact BAD.
Qed.

Variant fresh (failed : HSet.t) (n : nat) (ks : list key) : Prop :=
  | fresh_intro
    (UNIQUE : L.NoDup ks)
    (BOUNDED : forall k, L.In k ks -> N.to_nat (snd k) <= n)
    (UNSEEN : forall k, L.In k ks -> HSet.mem k failed = false)
    (SOUND : L.Forall marked ks).

Corollary fresh_nil (failed : HSet.t) (n : nat)
  : fresh failed n [].
Proof.
  econs; [econs | now intros k IN | now intros k IN | econs].
Qed.

Lemma fresh_weaken (failed : HSet.t) (n : nat) (ks : list key)
  (FRESH : fresh failed n ks)
  : fresh failed (S n) ks.
Proof.
  destruct FRESH as [UNIQUE BOUND UNSEEN SOUND]. econs; try assumption.
  intros k IN. obtain LE with IN by BOUND. lia.
Qed.

Lemma fresh_snoc (failed : HSet.t) (n : nat) (ks : list key) (k : key)
  (FRESH : fresh failed n ks)
  (SIZE : N.to_nat (snd k) = S n)
  (MISS : HSet.mem k failed = false)
  (BAD : marked k)
  : fresh failed (S n) (ks ++ [k]).
Proof.
  destruct FRESH as [UNIQUE BOUND UNSEEN SOUND]. econs.
  - apply L.NoDup_app; [exact UNIQUE | | ].
    + econs; [now simpl | econs].
    + intros k' IN [EQ | ABSURD]; [ | contradiction]. obtain LE with IN by BOUND. subst k'. lia.
  - intros k' IN. rewrite L.in_app_iff in IN. destruct IN as [IN | [<- | ABSURD]]; try contradiction; try lia.
    obtain LE with IN by BOUND. lia.
  - intros k' IN. rewrite L.in_app_iff in IN. destruct IN as [IN | [<- | ABSURD]]; try contradiction; auto.
  - rewrite L.Forall_app. split; [exact SOUND | ]. econs; [exact BAD | econs].
Qed.

Definition finish (found : option (nat * list Sigma * list Sigma)) (word : list Sigma) (best : option snapshot) (pending : list key) (cost : nat) (ks : list key) : answer :=
  match found with
  | Some (tag, more, suffix) => (Some (tag, L.rev_append more word, suffix, N.of_nat (length suffix)), ks, cost + length more + length ks)
  | None => (best, ks ++ pending, cost + length ks)
  end.

(** Every transition either contributes a character to the winning word
    or contributes one fresh key to the failed part of the scan. *)
Lemma probe_spec (failed : HSet.t) (cs : list Sigma)
  (SOUND : sound failed)
  : forall q, forall prefix, forall word, forall best, forall pending, forall cost, LIVE q \/ DEAD q = true -> original = prefix ++ cs -> exists ks, fresh failed (length cs) ks /\ probe S failed q cs (N.of_nat (length cs)) word best pending cost = finish (LGS.scan_from_using DEAD NEXT OUTPUT q cs) word best pending cost ks.
Proof.
  induction cs as [ | c cs IH]; intros q prefix word best pending cost STATE SPLIT; cbn [probe LGS.scan_from_using].
  - exists []. split; [apply fresh_nil | ]. destruct (DEAD q), (OUTPUT q); simpl; now rewrite ?Nat.add_0_r.
  - destruct (DEAD q) eqn: DEAD_Q.
    + exists []. split; [apply fresh_nil | ]. simpl. now rewrite Nat.add_0_r.
    + destruct STATE as [LIVE_Q | ABSURD]; [ | discriminate].
      set (k := (CODE q, N.of_nat (length (c :: cs)))).
      destruct (HSet.mem k failed) eqn: HIT.
      * obtain NONE with SOUND SPLIT HIT by cached. rewrite NONE. exists []. split; [apply fresh_nil | ].
        destruct (OUTPUT q); simpl; now rewrite ?Nat.add_0_r.
      * assert (SPLIT' : original = (prefix ++ [c]) ++ cs) by now rewrite <- L.app_assoc.
        pose proof (CLOSED q c LIVE_Q) as STATE'.
        remember (match OUTPUT q with None => (best, pending) | Some tag => (Some (tag, word, c :: cs, N.of_nat (length (c :: cs))), []) end) as entry eqn: ENTRY.
        destruct entry as [best' pending'].
        pose proof (IH (NEXT q c) (prefix ++ [c]) (c :: word) best' (k :: pending') (S cost) STATE' SPLIT') as (ks & FRESH & RUN).
        assert (PRED : N.pred (N.of_nat (length (c :: cs))) = N.of_nat (length cs)).
        { cbn [length]. now rewrite Nat2N.inj_succ, N.pred_succ. }
        rewrite PRED, RUN. destruct (LGS.scan_from_using DEAD NEXT OUTPUT (NEXT q c) cs) as [[[tag more] suffix] | ] eqn: REST.
        { exists ks. split; [now apply fresh_weaken | ]. cbn [finish L.rev_append length]. f_equal. lia. }
        { exists (ks ++ [k]). split.
          - apply fresh_snoc; [exact FRESH | | exact HIT | ].
            + unfold k. cbn [snd]. rewrite Nat2N.id. reflexivity.
            + eapply marked_intro; [exact LIVE_Q | reflexivity | exact SPLIT | exact REST].
          - destruct (OUTPUT q); inv ENTRY; simpl.
            + rewrite L.length_app. simpl. f_equal. lia.
            + rewrite L.length_app, <- L.app_assoc. simpl. f_equal. lia.
        }
Qed.

Variant records (failed : HSet.t) (ks : list key) : Prop :=
  | records_intro
    (UNIQUE : L.NoDup ks)
    (SOUND : L.Forall marked ks)
    (MEM : forall k, HSet.mem k failed = true <-> L.In k ks).

Lemma records_sound (failed : HSet.t) (ks : list key)
  (HISTORY : records failed ks)
  : sound failed.
Proof.
  destruct HISTORY as [UNIQUE SOUND MEM]. rewrite L.Forall_forall in SOUND.
  intros k HIT. rewrite MEM in HIT. now apply SOUND.
Qed.

Lemma records_remember (failed : HSet.t) (ks : list key) (more : list key) (n : nat)
  (HISTORY : records failed ks)
  (FRESH : fresh failed n more)
  : records (remember more failed) (more ++ ks).
Proof.
  destruct HISTORY as [UNIQUE SOUND MEM]. destruct FRESH as [UNIQUE' BOUND UNSEEN SOUND']. econs.
  - apply L.NoDup_app; [exact UNIQUE' | exact UNIQUE | ].
    intros k IN IN'. rewrite <- MEM in IN'. obtain MISS with IN by UNSEEN. congruence.
  - now rewrite L.Forall_app.
  - intros k. unfold remember. now rewrite HSet.mem_spec, HSet.fold_left_add_spec, <- HSet.mem_spec, MEM, L.in_app_iff.
Qed.

Hypothesis START : LIVE start.

(** The list ks is a proof-only history of distinct charged transitions.
    Failed scans, including an empty best match, are charged as well. *)
Lemma scan_go_spec (cs : list Sigma) (H_SN : SN.sn strict_suffix cs)
  : forall prefix, forall failed, forall ks, forall tokens, forall cost, original = prefix ++ cs -> records failed ks -> exists failed', exists ks', records failed' ks' /\ fst (scan_go S cs (N.of_nat (length cs)) failed tokens cost H_SN) = fmap (L.rev_append tokens) (LGS.scan_all_using DEAD NEXT OUTPUT start cs) /\ snd (scan_go S cs (N.of_nat (length cs)) failed tokens cost H_SN) + length ks <= cost + length cs + length ks'.
Proof.
  revert cs H_SN. fix IH 2. intros cs [MORE] prefix failed ks tokens cost SPLIT HISTORY.
  rewrite LGS.scan_all_using_unfold. destruct cs as [ | c cs].
  - exists failed, ks. split; [exact HISTORY | ]. simpl. split; [reflexivity | lia].
  - obtain SOUND with HISTORY by records_sound.
    pose proof (probe_spec failed (c :: cs) SOUND start prefix [] None [] cost (or_introl START) SPLIT) as (more & FRESH & RUN).
    obtain NEXT_HISTORY with HISTORY FRESH by records_remember.
    cbn [scan_go L.null SN.sn_inv]. destruct (inspect S failed (c :: cs) (N.of_nat (length (c :: cs))) cost) as [result OBS].
    assert (EQ : result = finish (LGS.scan_from_using DEAD NEXT OUTPUT start (c :: cs)) [] None [] cost more) by congruence.
    clear RUN. revert OBS. rewrite EQ. clear EQ result. intros OBS.
    destruct (LGS.scan_from_using DEAD NEXT OUTPUT start (c :: cs)) as [[[tag word] suffix] | ] eqn: ONE.
    + destruct word as [ | a word].
      * exists (remember more failed), (more ++ ks). split; [exact NEXT_HISTORY | ].
        simpl. rewrite L.length_app. split; [reflexivity | lia].
      * obtain DECOMP with ONE by LGS.scan_from_using_split.
        assert (SPLIT' : original = (prefix ++ a :: word) ++ suffix) by now rewrite <- L.app_assoc, SPLIT, DECOMP.
        assert (REVERSE : L.rev_append (a :: word) [] ≠ []).
        { rewrite L.rev_append_rev, L.app_nil_r, <- L.length_zero_iff_nil, L.length_rev. discriminate. }
        cbn [finish] in OBS |- *.
        remember (L.rev_append (a :: word) []) as revword eqn: REV. destruct revword as [ | b revword]; [contradiction | ].
        set (REL := probe_shorter S failed (c :: cs) (N.of_nat (length (c :: cs))) cost tag b revword suffix (N.of_nat (length suffix)) more (cost + length (a :: word) + length more) OBS).
        pose proof (IH suffix (MORE suffix REL) (prefix ++ a :: word) (remember more failed) (more ++ ks) ((tag, L.rev_append (b :: revword) []) :: tokens) (cost + length (a :: word) + length more) SPLIT' NEXT_HISTORY) as (failed' & ks' & FINAL & SAME & BOUND).
        exists failed', ks'. split; [exact FINAL | ]. split.
        { rewrite SAME. rewrite REV, !L.rev_append_rev, !L.app_nil_r, L.rev_involutive.
          destruct (LGS.scan_all_using DEAD NEXT OUTPUT start suffix); reflexivity.
        }
        { rewrite L.length_app in BOUND.
          assert (LEN : length (c :: cs) = length (a :: word) + length suffix) by now rewrite <- L.length_app, DECOMP.
          lia.
        }
    + exists (remember more failed), (more ++ ks). split; [exact NEXT_HISTORY | ].
      simpl. rewrite L.length_app. split; [reflexivity | lia].
Qed.

Corollary size_spec (cs : list Sigma)
  : size cs = N.of_nat (length cs).
Proof.
  apply N2Nat.inj. unfold size. rewrite BalancedTree.binary_length_spec, Nat2N.id. simpl. lia.
Qed.

Theorem scan_using_correct
  : exists failed, exists ks, records failed ks /\ fst (scan_using original) = LGS.scan_all_using DEAD NEXT OUTPUT start original /\ snd (scan_using original) <= length original + length ks.
Proof.
  assert (HISTORY : records HSet.empty []).
  { econs; [econs | econs | ]. intros k. rewrite HSet.mem_empty. simpl. intuition discriminate. }
  unfold scan_using. rewrite size_spec.
  pose proof (scan_go_spec original (SN.strict_suffix_hasSN original) [] HSet.empty [] [] O eq_refl HISTORY) as (failed & ks & RECORD & SAME & BOUND).
  exists failed, ks. split; [exact RECORD | ]. split.
  - rewrite SAME. destruct (LGS.scan_all_using DEAD NEXT OUTPUT start original); reflexivity.
  - now rewrite Nat.add_0_r in BOUND.
Qed.

(** Only positive suffix lengths are charged. The list of DFA states
    need not be duplicate-free. *)
Lemma records_bound (states : list N) (failed : HSet.t) (ks : list key)
  (FINITE : forall q, LIVE q -> L.In (CODE q) states)
  (HISTORY : records failed ks)
  : length ks <= length states * length original.
Proof.
  destruct HISTORY as [UNIQUE SOUND MEM].
  set (positions := L.map N.of_nat (L.seq 1 (length original))).
  assert (INCL : L.incl ks (L.list_prod states positions)).
  { intros k IN. rewrite L.Forall_forall in SOUND. obtain [q prefix c rest STATE -> SPLIT BAD] with IN by SOUND.
    apply L.in_prod; [now apply FINITE | ]. unfold positions. apply L.in_map.
    rewrite L.in_seq, SPLIT, L.length_app. simpl. lia.
  }
  obtain SIZE with UNIQUE INCL by L.NoDup_incl_length.
  transitivity (length (L.list_prod states positions)); [exact SIZE | ].
  assert (LEN : length positions = length original).
  { unfold positions. now rewrite L.length_map, L.length_seq. }
  rewrite <- LEN. exact (Nat.eq_le_incl _ _ (L.length_prod states positions)).
Qed.

Theorem scan_using_bound (states : list N)
  (FINITE : forall q, LIVE q -> L.In (CODE q) states)
  : snd (scan_using original) <= (length states + 1) * length original.
Proof.
  pose proof scan_using_correct as (failed & ks & HISTORY & SAME & BOUND).
  obtain LIMIT with FINITE HISTORY by records_bound. nia.
Qed.

End CORRECTNESS.

End SCANNER.

Section ABSTRACT.

Context {Sigma : Type} (M : DFA.t nat Sigma).

Definition measured : list Sigma -> option (list (nat * list Sigma)) * nat :=
  scan_using N.of_nat (fun q => Nat.eqb q 0) M.(DFA.transition) (DFA.output M) M.(DFA.start_state).

Definition scan_all_reps : list Sigma -> option (list (nat * list Sigma)) :=
  scan_tokens N.of_nat (fun q => Nat.eqb q 0) M.(DFA.transition) (DFA.output M) M.(DFA.start_state).

Definition scan_all_reps_cost (cs : list Sigma) : nat :=
  snd (measured cs).

Theorem scan_all_reps_spec (cs : list Sigma)
  : scan_all_reps cs = LGS.scan_all M cs.
Proof.
  unfold scan_all_reps. rewrite scan_tokens_spec.
  pose proof (scan_using_correct N.of_nat (fun q => Nat.eqb q 0) M.(DFA.transition) (DFA.output M) M.(DFA.start_state) (fun _ => True) cs Nat2N.inj (fun _ => fun _ => fun _ => or_introl I) I) as (failed & ks & HISTORY & SAME & LIMIT).
  exact SAME.
Qed.

Theorem scan_all_reps_cost_bound (cs : list Sigma)
  (PARTIAL : DFA.isPartialDFA M 0)
  : scan_all_reps_cost cs <= (length M.(DFA.states) + 1) * length cs.
Proof.
  destruct PARTIAL as [_ START CLOSED _ _ _].
  assert (STEP : forall q, forall c, L.In q M.(DFA.states) -> L.In (M.(DFA.transition) q c) M.(DFA.states) \/ Nat.eqb (M.(DFA.transition) q c) 0 = true).
  { intros q c STATE. rewrite Nat.eqb_eq. now apply CLOSED. }
  rewrite <- L.length_map with (f := N.of_nat) (l := M.(DFA.states)).
  apply scan_using_bound with (LIVE := fun q => L.In q M.(DFA.states)); [apply Nat2N.inj | exact STEP | exact START | ].
  intros q IN. now apply L.in_map.
Qed.

(** A cost model of the original scan counts one transition per symbol
    read before a dead state. Token boundaries come from scan_one itself. *)
Fixpoint scan_from_cost (q : nat) (cs : list Sigma) {struct cs} : nat :=
  match cs with
  | [] => 0
  | c :: rest => if Nat.eqb q 0 then 0 else S (scan_from_cost (M.(DFA.transition) q c) rest)
  end.

Fixpoint scan_all_cost_go (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) {struct H_SN} : nat :=
  if L.null cs then
    0
  else
    let cost := scan_from_cost M.(DFA.start_state) cs in
    match B.Some_dec (LGS.scan_one M cs) with
    | inl (@exist _ _ (tag, c :: word, suffix) ONE) => cost + scan_all_cost_go suffix (SN.sn_inv cs H_SN suffix (LGS.scan_from_using_strict_suffix _ _ _ _ cs tag c word suffix ONE))
    | _ => cost
    end.

Definition scan_all_cost (cs : list Sigma) : nat :=
  scan_all_cost_go cs (SN.strict_suffix_hasSN cs).

End ABSTRACT.

Section RUNTIME.

Context {Sigma : Type} (encode : Sigma -> N) (runtime : DFA.RuntimeTable).

Definition measured_runtime : list Sigma -> option (list (nat * list Sigma)) * nat :=
  scan_using id (fun q => N.eqb q 0%N) (DFA.runtime_next encode runtime) (DFA.runtime_tag runtime) (N.of_nat runtime.(DFA.runtime_start)).

Definition scan_runtime_reps : list Sigma -> option (list (nat * list Sigma)) :=
  scan_tokens id (fun q => N.eqb q 0%N) (DFA.runtime_next encode runtime) (DFA.runtime_tag runtime) (N.of_nat runtime.(DFA.runtime_start)).

Definition scan_runtime_reps_cost (cs : list Sigma) : nat :=
  snd (measured_runtime cs).

Theorem scan_runtime_reps_equiv (cs : list Sigma)
  : scan_runtime_reps cs = LGS.scan_runtime encode runtime cs.
Proof.
  unfold scan_runtime_reps. rewrite scan_tokens_spec.
  pose proof (scan_using_correct id (fun q => N.eqb q 0%N) (DFA.runtime_next encode runtime) (DFA.runtime_tag runtime) (N.of_nat runtime.(DFA.runtime_start)) (fun _ => True) cs (fun _ => fun _ => id) (fun _ => fun _ => fun _ => or_introl I) I) as (failed & ks & HISTORY & SAME & LIMIT).
  exact SAME.
Qed.

End RUNTIME.

Corollary scan_runtime_reps_spec {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (encode : Sigma -> N) (table : DFA.Table Sigma) (runtime : DFA.RuntimeTable) (cs : list Sigma)
  (INJECTIVE : forall c, forall c', encode c = encode c' -> c = c')
  (GENERATED : DFA.compile_runtime encode table = runtime)
  : scan_runtime_reps encode runtime cs = LGS.scan_all (DFA.table_to_dfa table) cs.
Proof.
  rewrite scan_runtime_reps_equiv. now apply LGS.scan_runtime_spec.
Qed.

Theorem scan_runtime_reps_cost_bound {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (encode : Sigma -> N) (table : DFA.Table Sigma) (runtime : DFA.RuntimeTable) (cs : list Sigma)
  (INJECTIVE : forall c, forall c', encode c = encode c' -> c = c')
  (GENERATED : DFA.compile_runtime encode table = runtime)
  (PARTIAL : DFA.isPartialDFA (DFA.table_to_dfa table) 0)
  : scan_runtime_reps_cost encode runtime cs <= (length table.(DFA.table_states) + 1) * length cs.
Proof.
  subst runtime. destruct PARTIAL as [_ START CLOSED _ _ _].
  set (states := L.map N.of_nat table.(DFA.table_states)).
  assert (LEN : length states = length table.(DFA.table_states)) by apply L.length_map.
  rewrite <- LEN. apply scan_using_bound with (LIVE := fun q => L.In q states).
  - intros q q' EQ. exact EQ.
  - intros q c IN. unfold states in IN |- *. rewrite L.in_map_iff in IN. destruct IN as (q' & <- & IN).
    rewrite DFA.compile_runtime_next by exact INJECTIVE. pose proof (CLOSED q' c IN) as [INSIDE | ZERO].
    + left. now apply L.in_map.
    + right. now rewrite ZERO.
  - apply L.in_map. exact START.
  - intros q IN. exact IN.
Qed.

End LinearScan.
