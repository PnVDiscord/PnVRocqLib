Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.NArith.NArith.
Require Import PnV.Data.BinaryTrie.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Control.Monad.
Require Import PnV.Control.Regex.
Require Import PnV.System.Scan.
Require Import PnV.Data.Automata.

Module LGS.

Section CONSTRUCTION.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (rules : list (regex Sigma)).

Definition build_data : DFA.Table Sigma :=
  DFA.tabulate_data (DFA.remove_dead_states (DFA.hopcroft (DFA.powerset (eNFA.thompson_rules rules)) alphabet) alphabet) alphabet.

Definition build : DFA.t nat Sigma :=
  DFA.table_to_dfa build_data.

Definition prepare : option (DFA.t nat Sigma) :=
  let M := build in
  match DFA.output M M.(DFA.start_state) with
  | None => Some M
  | Some _ => None
  end.

Theorem build_isPartialDFA
  (COMPLETE : forall c, L.In c alphabet)
  : DFA.isPartialDFA build 0.
Proof.
  unfold build.
  eapply DFA.tabulate_isPartialDFA; [ | exact COMPLETE].
  eapply DFA.remove_dead_states_isPartialDFA; [ | exact COMPLETE].
  eapply DFA.hopcroft_isTotalDFA; [ | exact COMPLETE].
  eapply DFA.powerset_isTotalDFA.
Qed.

Theorem build_accepts_powerset (cs : list Sigma) (tag : nat)
  (COMPLETE : forall c, L.In c alphabet)
  : DFA.accepts build cs tag <-> DFA.accepts (DFA.powerset (eNFA.thompson_rules rules)) cs tag.
Proof.
  assert (TOTAL : DFA.isTotalDFA (DFA.hopcroft (DFA.powerset (eNFA.thompson_rules rules)) alphabet)).
  { eapply DFA.hopcroft_isTotalDFA; [eapply DFA.powerset_isTotalDFA | exact COMPLETE]. }
  assert (PARTIAL : DFA.isPartialDFA (DFA.remove_dead_states (DFA.hopcroft (DFA.powerset (eNFA.thompson_rules rules)) alphabet) alphabet) 0).
  { eapply DFA.remove_dead_states_isPartialDFA; [exact TOTAL | exact COMPLETE]. }
  change (DFA.accepts (DFA.tabulate (DFA.remove_dead_states (DFA.hopcroft (DFA.powerset (eNFA.thompson_rules rules)) alphabet) alphabet) alphabet) cs tag <-> DFA.accepts (DFA.powerset (eNFA.thompson_rules rules)) cs tag).
  rewrite DFA.tabulate_accepts.
  - rewrite DFA.remove_dead_states_accepts by assumption.
    eapply DFA.hopcroft_accepts; [eapply DFA.powerset_isTotalDFA | exact COMPLETE].
  - exact PARTIAL.
  - exact COMPLETE.
Qed.

Theorem build_accepts (cs : list Sigma) (i : nat)
  (COMPLETE : forall c, L.In c alphabet)
  : DFA.accepts build cs (S i) <-> ((exists e, L.nth_error rules i = Some e /\ Re.in_regex eq cs e) /\ (forall j, j < i -> forall e, L.nth_error rules j = Some e -> ~ Re.in_regex eq cs e)).
Proof.
  rewrite build_accepts_powerset by exact COMPLETE.
  now rewrite <- DFA.powerset_thompson_rules_accepts.
Qed.

Corollary build_rejects_zero (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : ~ DFA.accepts build cs 0.
Proof.
  rewrite build_accepts_powerset by exact COMPLETE.
  rewrite DFA.powerset_correct by eapply eNFA.thompson_rules_isGood.
  intros [ACCEPT _].
  eapply eNFA.thompson_rules_rejects_zero.
  exact ACCEPT.
Qed.

Theorem build_output (cs : list Sigma) (i : nat)
  (COMPLETE : forall c, L.In c alphabet)
  : DFA.output build (DFA.run build cs build.(DFA.start_state)) = Some (S i) <-> ((exists e, L.nth_error rules i = Some e /\ Re.in_regex eq cs e) /\ (forall j, j < i -> forall e, L.nth_error rules j = Some e -> ~ Re.in_regex eq cs e)).
Proof.
  obtain [_ _ _ _ _ FUNCTIONAL] with COMPLETE by build_isPartialDFA.
  rewrite <- DFA.accepts_output_functional by exact FUNCTIONAL.
  now eapply build_accepts.
Qed.

Lemma prepare_Some (M : DFA.t nat Sigma)
  : prepare = Some M <-> (M = build /\ DFA.output M M.(DFA.start_state) = None).
Proof.
  unfold prepare.
  destruct (DFA.output build build.(DFA.start_state)) as [tag | ] eqn: OUTPUT; split.
  - discriminate.
  - intros [-> EQ].
    congruence.
  - intros EQ.
    injection EQ as <-.
    now split.
  - intros [-> _].
    reflexivity.
Qed.

Corollary prepare_from_data (data : DFA.Table Sigma)
  (GENERATED : build_data = data)
  (NONEMPTY : DFA.output (DFA.table_to_dfa data) (DFA.table_to_dfa data).(DFA.start_state) = None)
  : prepare = Some (DFA.table_to_dfa data).
Proof.
  unfold prepare, build. rewrite GENERATED, NONEMPTY. reflexivity.
Qed.

Lemma prepare_from_runtime (encode : Sigma -> BinNums.N) (data : DFA.Table Sigma) (runtime : DFA.RuntimeTable)
  (GENERATED : build_data = data)
  (COMPILED : DFA.compile_runtime encode data = runtime)
  (NONEMPTY : DFA.runtime_output runtime runtime.(DFA.runtime_start) = None)
  : prepare = Some (DFA.table_to_dfa data).
Proof.
  eapply prepare_from_data; [exact GENERATED | ].
  rewrite <- COMPILED, DFA.compile_runtime_output in NONEMPTY. exact NONEMPTY.
Qed.

Corollary prepare_isPartialDFA (M : DFA.t nat Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  (PREPARED : prepare = Some M)
  : DFA.isPartialDFA M 0.
Proof.
  rewrite prepare_Some in PREPARED.
  destruct PREPARED as [-> _].
  now eapply build_isPartialDFA.
Qed.

Theorem build_accepts_exists (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : (exists tag, DFA.accepts build cs tag) <-> (exists e, L.In e rules /\ Re.in_regex eq cs e).
Proof.
  split.
  - intros ([ | i] & ACCEPT).
    + exfalso.
      eapply build_rejects_zero; [exact COMPLETE | exact ACCEPT].
    + rewrite build_accepts in ACCEPT by exact COMPLETE.
      destruct ACCEPT as ((e & NTH & LANG) & _).
      exists e.
      split; [ | exact LANG].
      eapply L.nth_error_In.
      exact NTH.
  - intros (e & IN & LANG).
    obtain (i & NTH) with IN by L.In_nth_error.
    assert (ACCEPT : exists tag, eNFA.accepts (eNFA.thompson_rules rules) cs tag).
    { exists (S i).
      rewrite eNFA.thompson_rules_accepts.
      now exists e.
    }
    rewrite <- DFA.powerset_accepts_exists with (Sigma_hasEqDec := Sigma_hasEqDec) in ACCEPT by eapply eNFA.thompson_rules_isGood.
    destruct ACCEPT as (tag & ACCEPT).
    exists tag.
    rewrite build_accepts_powerset by exact COMPLETE.
    exact ACCEPT.
Qed.

Theorem prepare_None
  (COMPLETE : forall c, L.In c alphabet)
  : prepare = None <-> (exists e, L.In e rules /\ Re.in_regex eq [] e).
Proof.
  obtain [_ _ _ _ _ FUNCTIONAL] with COMPLETE by build_isPartialDFA.
  unfold prepare.
  destruct (DFA.output build build.(DFA.start_state)) as [tag | ] eqn: OUTPUT; split.
  - intros _.
    rewrite <- build_accepts_exists by exact COMPLETE.
    exists tag.
    rewrite DFA.accepts_output_functional by exact FUNCTIONAL.
    exact OUTPUT.
  - intros _.
    reflexivity.
  - discriminate.
  - intros MATCH.
    rewrite <- build_accepts_exists in MATCH by exact COMPLETE.
    destruct MATCH as (tag & ACCEPT).
    rewrite DFA.accepts_output_functional in ACCEPT by exact FUNCTIONAL.
    change (DFA.output build build.(DFA.start_state) = Some tag) in ACCEPT.
    congruence.
Qed.

Theorem prepare_no_empty (M : DFA.t nat Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  (PREPARED : prepare = Some M)
  : forall e, L.In e rules -> ~ Re.in_regex eq [] e.
Proof.
  intros e IN LANG.
  assert (REJECT : prepare = None).
  { rewrite prepare_None by exact COMPLETE.
    now exists e.
  }
  congruence.
Qed.

Theorem prepare_accepts (M : DFA.t nat Sigma) (cs : list Sigma) (i : nat)
  (COMPLETE : forall c, L.In c alphabet)
  (PREPARED : prepare = Some M)
  : DFA.accepts M cs (S i) <-> ((exists e, L.nth_error rules i = Some e /\ Re.in_regex eq cs e) /\ (forall j, j < i -> forall e, L.nth_error rules j = Some e -> ~ Re.in_regex eq cs e)).
Proof.
  rewrite prepare_Some in PREPARED.
  destruct PREPARED as [-> _].
  now eapply build_accepts.
Qed.

End CONSTRUCTION.

#[global]
Instance ascii_hasEqDec : hasEqDec ascii :=
  ascii_dec.

Definition ascii_alphabet : list ascii :=
  L.map ascii_of_nat (L.seq 0 256).

Lemma ascii_alphabet_complete (c : ascii)
  : L.In c ascii_alphabet.
Proof.
  unfold ascii_alphabet.
  rewrite L.in_map_iff.
  exists (nat_of_ascii c).
  split; [eapply ascii_nat_embedding | ].
  rewrite L.in_seq.
  pose proof (nat_ascii_bounded c) as BOUND.
  lia.
Qed.

Definition prepare_ascii : list (regex ascii) -> option (DFA.t nat ascii) :=
  prepare ascii_alphabet.

Section SCANNER.

Context {Q : Type} {Sigma : Type} (DEAD : Q -> bool) (NEXT : Q -> Sigma -> Q) (OUTPUT : Q -> option nat).

(* A recursive result takes precedence over the current accepting state. *)
Fixpoint scan_from_using (q : Q) (cs : list Sigma) : option (nat * list Sigma * list Sigma) :=
  if DEAD q then
    None
  else
    match cs with
    | [] => fmap (fun tag : nat => (tag, [], [])) (OUTPUT q)
    | c :: rest =>
      match scan_from_using (NEXT q c) rest with
      | Some (tag, word, suffix) => Some (tag, c :: word, suffix)
      | None => fmap (fun tag : nat => (tag, [], cs)) (OUTPUT q)
      end
    end.

Lemma scan_from_using_split (q : Q) (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (SCAN : scan_from_using q cs = Some (tag, word, suffix))
  : cs = word ++ suffix.
Proof.
  revert q tag word suffix SCAN.
  induction cs as [ | c cs IH]; intros q tag word suffix SCAN.
  - cbn [scan_from_using] in SCAN.
    destruct (DEAD q); [discriminate | ].
    destruct (OUTPUT q); [ | discriminate].
    now inv SCAN.
  - cbn [scan_from_using] in SCAN.
    destruct (DEAD q); [discriminate | ].
    destruct (scan_from_using (NEXT q c) cs) as [[[tag' word'] suffix'] | ] eqn: REST.
    + inv SCAN.
      simpl.
      f_equal.
      eapply IH.
      exact REST.
    + destruct (OUTPUT q); [ | discriminate].
      now inv SCAN.
Qed.

Lemma scan_from_using_strict_suffix (start : Q) (cs : list Sigma) (tag : nat) (c : Sigma) (word : list Sigma) (suffix : list Sigma)
  (SCAN : scan_from_using start cs = Some (tag, c :: word, suffix))
  : strict_suffix cs suffix.
Proof.
  eapply strict_suffix_intro with (prefix := c :: word); [discriminate | ].
  eapply scan_from_using_split. exact SCAN.
Qed.

Variable start : Q.

Definition scan_all_go_using (cs : list Sigma) : SN.sn strict_suffix cs -> option (list (nat * list Sigma)) :=
  Scan.scan_all_go (scan_from_using start) (scan_from_using_split start) cs.

Corollary scan_all_go_using_pirrel (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) (H_SN' : SN.sn strict_suffix cs)
  : scan_all_go_using cs H_SN = scan_all_go_using cs H_SN'.
Proof.
  eapply Scan.scan_all_go_pirrel.
Qed.

Definition scan_all_using : list Sigma -> option (list (nat * list Sigma)) :=
  Scan.scan_all (scan_from_using start) (scan_from_using_split start).

Corollary scan_all_using_unfold (cs : list Sigma)
  : scan_all_using cs = if L.null cs then Some [] else match scan_from_using start cs with Some (tag, c :: word, suffix) => fmap (fun tokens : list (nat * list Sigma) => (tag, c :: word) :: tokens) (scan_all_using suffix) | _ => None end.
Proof.
  eapply Scan.scan_all_unfold.
Qed.

End SCANNER.

Lemma scan_from_using_map {Q : Type} {Q' : Type} {Sigma : Type} (encode : Q -> Q') (DEAD : Q -> bool) (NEXT : Q -> Sigma -> Q) (OUTPUT : Q -> option nat) (DEAD' : Q' -> bool) (NEXT' : Q' -> Sigma -> Q') (OUTPUT' : Q' -> option nat) (q : Q) (cs : list Sigma)
  (FAILURE : forall q' : Q, DEAD' (encode q') = DEAD q')
  (TRANSITION : forall q' : Q, forall c : Sigma, NEXT' (encode q') c = encode (NEXT q' c))
  (FINAL : forall q' : Q, OUTPUT' (encode q') = OUTPUT q')
  : scan_from_using DEAD' NEXT' OUTPUT' (encode q) cs = scan_from_using DEAD NEXT OUTPUT q cs.
Proof.
  revert q. induction cs as [ | c cs IH]; intros q; simpl.
  - now rewrite FAILURE, FINAL.
  - rewrite FAILURE, TRANSITION, IH, FINAL. reflexivity.
Qed.

Lemma scan_all_using_map {Q : Type} {Q' : Type} {Sigma : Type} (encode : Q -> Q') (DEAD : Q -> bool) (NEXT : Q -> Sigma -> Q) (OUTPUT : Q -> option nat) (DEAD' : Q' -> bool) (NEXT' : Q' -> Sigma -> Q') (OUTPUT' : Q' -> option nat) (start : Q) (cs : list Sigma)
  (FAILURE : forall q : Q, DEAD' (encode q) = DEAD q)
  (TRANSITION : forall q : Q, forall c : Sigma, NEXT' (encode q) c = encode (NEXT q c))
  (FINAL : forall q : Q, OUTPUT' (encode q) = OUTPUT q)
  : scan_all_using DEAD' NEXT' OUTPUT' (encode start) cs = scan_all_using DEAD NEXT OUTPUT start cs.
Proof.
  pose proof (SN.strict_suffix_hasSN cs) as NORMAL. induction NORMAL as [cs MORE IH].
  rewrite !scan_all_using_unfold.
  destruct cs as [ | c cs]; [reflexivity | ].
  rewrite scan_from_using_map with (encode := encode) (DEAD := DEAD) (NEXT := NEXT) (OUTPUT := OUTPUT) by assumption.
  destruct (scan_from_using DEAD NEXT OUTPUT start (c :: cs)) as [[[tag word] suffix] | ] eqn: ONE; [ | reflexivity].
  destruct word as [ | c' word]; [reflexivity | ].
  rewrite IH; [reflexivity | ].
  eapply scan_from_using_strict_suffix. exact ONE.
Qed.

Section RUNNER.

Context {Sigma : Type} (M : DFA.t nat Sigma).

Definition scan_from : nat -> list Sigma -> option (nat * list Sigma * list Sigma) :=
  scan_from_using (fun q : nat => Nat.eqb q 0) M.(DFA.transition) (DFA.output M).

Definition scan_one : list Sigma -> option (nat * list Sigma * list Sigma) :=
  scan_from M.(DFA.start_state).

Corollary scan_from_split (q : nat) (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (SCAN : scan_from q cs = Some (tag, word, suffix))
  : cs = word ++ suffix.
Proof.
  eapply scan_from_using_split. exact SCAN.
Qed.

Corollary scan_one_split (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (SCAN : scan_one cs = Some (tag, word, suffix))
  : cs = word ++ suffix.
Proof.
  eapply scan_from_split.
  exact SCAN.
Qed.

Variant longest_prefix (q : nat) (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) : Prop :=
  | longest_prefix_intro
    (SPLIT : cs = word ++ suffix)
    (ACCEPT : DFA.output M (DFA.run M word q) = Some tag)
    (LONGEST : forall word', forall suffix', forall tag', cs = word' ++ suffix' -> DFA.output M (DFA.run M word' q) = Some tag' -> length word' <= length word).

Lemma longest_prefix_unique (q : nat) (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) (tag' : nat) (word' : list Sigma) (suffix' : list Sigma)
  (LEFT : longest_prefix q cs tag word suffix)
  (RIGHT : longest_prefix q cs tag' word' suffix')
  : tag = tag' /\ word = word' /\ suffix = suffix'.
Proof.
  destruct LEFT as [SPLIT ACCEPT LONGEST], RIGHT as [SPLIT' ACCEPT' LONGEST'].
  obtain LE with SPLIT' ACCEPT' by LONGEST.
  obtain GE with SPLIT ACCEPT by LONGEST'.
  assert (LEN : length word = length word') by lia.
  assert (EQ : word ++ suffix = word' ++ suffix') by congruence.
  obtain [-> ->] with EQ LEN by L.app_eq_length_inv.
  splits; congruence.
Qed.

Lemma scan_from_spec (q : nat) (cs : list Sigma)
  (PARTIAL : DFA.isPartialDFA M 0)
  : match scan_from q cs with Some (tag, word, suffix) => longest_prefix q cs tag word suffix | None => forall word, forall suffix, forall tag, cs = word ++ suffix -> DFA.output M (DFA.run M word q) ≠ Some tag end.
Proof.
  revert q.
  induction cs as [ | c cs IH]; intros q; cbn [scan_from scan_from_using].
  - destruct (Nat.eqb_spec q 0) as [-> | _].
    + intros word suffix tag SPLIT.
      rewrite DFA.run_failure, DFA.output_failure by exact PARTIAL.
      discriminate.
    + destruct (DFA.output M q) as [tag | ] eqn: OUTPUT; cbn [maybe B.maybe].
      * econs; [reflexivity | exact OUTPUT | ].
        intros word suffix tag' SPLIT ACCEPT.
        destruct word; [reflexivity | discriminate].
      * intros word suffix tag SPLIT.
        destruct word; [ | discriminate].
        change (DFA.output M q ≠ Some tag).
        now rewrite OUTPUT.
  - destruct (Nat.eqb_spec q 0) as [-> | _].
    + intros word suffix tag SPLIT.
      rewrite DFA.run_failure, DFA.output_failure by exact PARTIAL.
      discriminate.
    + pose proof (IH (M.(DFA.transition) q c)) as SPEC.
      destruct (scan_from (M.(DFA.transition) q c) cs) as [[[tag word] suffix] | ] eqn: SCAN.
      * destruct SPEC as [SPLIT ACCEPT LONGEST].
        econs; [ | exact ACCEPT | ].
        { now rewrite SPLIT. }
        intros [ | c' word'] suffix' tag' SPLIT' ACCEPT'; [apply Nat.le_0_l | ].
        injection SPLIT' as <- SPLIT'.
        obtain LE with SPLIT' ACCEPT' by LONGEST.
        simpl.
        lia.
      * destruct (DFA.output M q) as [tag | ] eqn: OUTPUT; cbn [maybe B.maybe].
        { econs; [reflexivity | exact OUTPUT | ].
          intros [ | c' word'] suffix' tag' SPLIT' ACCEPT'; [reflexivity | ].
          injection SPLIT' as <- SPLIT'.
          exfalso.
          eapply SPEC; [exact SPLIT' | exact ACCEPT'].
        }
        { intros [ | c' word'] suffix' tag' SPLIT' ACCEPT'.
          { change (DFA.output M q = Some tag') in ACCEPT'.
            congruence.
          }
          injection SPLIT' as <- SPLIT'.
          eapply SPEC; [exact SPLIT' | exact ACCEPT'].
        }
Qed.

Theorem scan_one_spec (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (PARTIAL : DFA.isPartialDFA M 0)
  : scan_one cs = Some (tag, word, suffix) <-> longest_prefix M.(DFA.start_state) cs tag word suffix.
Proof.
  pose proof (scan_from_spec M.(DFA.start_state) cs PARTIAL) as SPEC.
  unfold scan_one.
  destruct (scan_from M.(DFA.start_state) cs) as [[[tag' word'] suffix'] | ].
  - split.
    + intros EQ.
      now inv EQ.
    + intros BEST.
      obtain (-> & -> & ->) with SPEC BEST by longest_prefix_unique.
      reflexivity.
  - split; [discriminate | ].
    intros [SPLIT ACCEPT LONGEST].
    exfalso.
    eapply SPEC; [exact SPLIT | exact ACCEPT].
Qed.

Theorem scan_one_None (cs : list Sigma)
  (PARTIAL : DFA.isPartialDFA M 0)
  : scan_one cs = None <-> (forall word, forall suffix, forall tag, cs = word ++ suffix -> ~ DFA.accepts M word tag).
Proof.
  pose proof (scan_from_spec M.(DFA.start_state) cs PARTIAL) as SPEC.
  unfold scan_one.
  destruct (scan_from M.(DFA.start_state) cs) as [[[tag word] suffix] | ].
  - destruct SPEC as [SPLIT ACCEPT LONGEST].
    split; [discriminate | ].
    intros REJECT.
    exfalso.
    eapply REJECT; [exact SPLIT | ].
    rewrite DFA.partial_accepts_output with (failure := 0) by exact PARTIAL.
    exact ACCEPT.
  - split; [ | reflexivity].
    intros _ word suffix tag SPLIT ACCEPT.
    rewrite DFA.partial_accepts_output with (failure := 0) in ACCEPT by exact PARTIAL.
    eapply SPEC; [exact SPLIT | exact ACCEPT].
Qed.

Lemma scan_one_nonempty (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (PARTIAL : DFA.isPartialDFA M 0)
  (NO_EMPTY : DFA.output M M.(DFA.start_state) = None)
  (SCAN : scan_one cs = Some (tag, word, suffix))
  : word ≠ [].
Proof.
  rewrite scan_one_spec in SCAN by exact PARTIAL.
  destruct SCAN as [SPLIT ACCEPT LONGEST].
  intros EQ.
  subst word.
  change (DFA.output M M.(DFA.start_state) = Some tag) in ACCEPT.
  congruence.
Qed.

Lemma scan_one_strict_suffix (cs : list Sigma) (tag : nat) (c : Sigma) (word : list Sigma) (suffix : list Sigma)
  (SCAN : scan_one cs = Some (tag, c :: word, suffix))
  : strict_suffix cs suffix.
Proof.
  eapply strict_suffix_intro with (prefix := c :: word); [discriminate | ].
  eapply scan_one_split.
  exact SCAN.
Qed.

Definition scan_all_go (cs : list Sigma) : SN.sn strict_suffix cs -> option (list (nat * list Sigma)) :=
  scan_all_go_using (fun q : nat => Nat.eqb q 0) M.(DFA.transition) (DFA.output M) M.(DFA.start_state) cs.

Corollary scan_all_go_pirrel (cs : list Sigma) (H_SN : SN.sn strict_suffix cs) (H_SN' : SN.sn strict_suffix cs)
  : scan_all_go cs H_SN = scan_all_go cs H_SN'.
Proof.
  eapply scan_all_go_using_pirrel.
Qed.

Definition scan_all : list Sigma -> option (list (nat * list Sigma)) :=
  scan_all_using (fun q : nat => Nat.eqb q 0) M.(DFA.transition) (DFA.output M) M.(DFA.start_state).

Corollary scan_all_unfold (cs : list Sigma)
  : scan_all cs = if L.null cs then Some [] else match scan_one cs with Some (tag, c :: word, suffix) => fmap (fun tokens : list (nat * list Sigma) => (tag, c :: word) :: tokens) (scan_all suffix) | _ => None end.
Proof.
  eapply scan_all_using_unfold.
Qed.

Definition scan_until : list Sigma -> list (nat * list Sigma) * list Sigma :=
  Scan.scan_until scan_one scan_one_split.

Lemma scan_all_until (cs : list Sigma)
  : scan_all cs = let (tokens, rest) := scan_until cs in if L.null rest then Some tokens else None.
Proof.
  induction (SN.strict_suffix_hasSN cs) as [cs _ IH].
  unfold scan_until in *. rewrite scan_all_unfold, Scan.scan_until_unfold.
  destruct cs as [ | c cs]; [reflexivity | ].
  destruct (scan_one (c :: cs)) as [[[tag [ | c' word]] suffix] | ] eqn: ONE; try reflexivity.
  obtain STRICT with ONE by scan_one_strict_suffix. rewrite IH by exact STRICT.
  destruct (Scan.scan_until _ _ suffix) as [tokens rest]. destruct rest; reflexivity.
Qed.

Corollary scan_all_scan_until (cs : list Sigma) (tokens : list (nat * list Sigma))
  : scan_all cs = Some tokens <-> scan_until cs = (tokens, []).
Proof.
  rewrite scan_all_until. destruct (scan_until cs) as [tokens' [ | c rest]]; simpl; split; congruence.
Qed.

Inductive tokenizes : list Sigma -> list (nat * list Sigma) -> Prop :=
  | tokenizes_nil
    : tokenizes [] []
  | tokenizes_cons (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) (tokens : list (nat * list Sigma))
    (TOKEN : longest_prefix M.(DFA.start_state) cs tag word suffix)
    (NONEMPTY : word ≠ [])
    (REST : tokenizes suffix tokens)
    : tokenizes cs ((tag, word) :: tokens).

Lemma scan_all_sound (cs : list Sigma) (tokens : list (nat * list Sigma))
  (PARTIAL : DFA.isPartialDFA M 0)
  (SCAN : scan_all cs = Some tokens)
  : tokenizes cs tokens.
Proof.
  pose proof (SN.strict_suffix_hasSN cs) as H_SN.
  revert tokens SCAN.
  induction H_SN as [cs NEXT IH]; intros tokens SCAN.
  rewrite scan_all_unfold in SCAN.
  destruct cs as [ | c cs].
  - inv SCAN.
    econs.
  - destruct (scan_one (c :: cs)) as [[[tag word] suffix] | ] eqn: ONE; [ | discriminate].
    destruct word as [ | x word]; [discriminate | ].
    destruct (scan_all suffix) as [rest | ] eqn: ALL; [ | discriminate].
    cbn [maybe B.maybe] in SCAN.
    inv SCAN.
    eapply tokenizes_cons with (suffix := suffix).
    + now rewrite <- scan_one_spec by exact PARTIAL.
    + discriminate.
    + eapply IH; [ | exact ALL].
      eapply scan_one_strict_suffix.
      exact ONE.
Qed.

Lemma scan_all_complete (cs : list Sigma) (tokens : list (nat * list Sigma))
  (PARTIAL : DFA.isPartialDFA M 0)
  (TOKENS : tokenizes cs tokens)
  : scan_all cs = Some tokens.
Proof.
  induction TOKENS as [ | cs tag word suffix tokens TOKEN NONEMPTY REST IH].
  - reflexivity.
  - assert (ONE : scan_one cs = Some (tag, word, suffix)) by now rewrite scan_one_spec by exact PARTIAL.
    destruct TOKEN as [SPLIT ACCEPT LONGEST].
    destruct word as [ | c word]; [contradiction | ].
    subst cs.
    rewrite scan_all_unfold.
    rewrite ONE, IH.
    reflexivity.
Qed.

Theorem scan_all_spec (cs : list Sigma) (tokens : list (nat * list Sigma))
  (PARTIAL : DFA.isPartialDFA M 0)
  : scan_all cs = Some tokens <-> tokenizes cs tokens.
Proof.
  split.
  - intros SCAN.
    eapply scan_all_sound; [exact PARTIAL | exact SCAN].
  - intros TOKENS.
    eapply scan_all_complete; [exact PARTIAL | exact TOKENS].
Qed.

Theorem scan_all_None (cs : list Sigma)
  (PARTIAL : DFA.isPartialDFA M 0)
  : scan_all cs = None <-> (forall tokens, ~ tokenizes cs tokens).
Proof.
  split.
  - intros SCAN tokens TOKENS.
    rewrite <- scan_all_spec in TOKENS by exact PARTIAL.
    congruence.
  - intros REJECT.
    destruct (scan_all cs) as [tokens | ] eqn: SCAN; [ | reflexivity].
    exfalso.
    eapply REJECT with (tokens := tokens).
    now rewrite <- scan_all_spec by exact PARTIAL.
Qed.

Lemma tokenizes_consumes (cs : list Sigma) (tokens : list (nat * list Sigma))
  (TOKENS : tokenizes cs tokens)
  : L.concat (L.map snd tokens) = cs.
Proof.
  induction TOKENS as [ | cs tag word suffix tokens [SPLIT ACCEPT LONGEST] NONEMPTY REST IH].
  - reflexivity.
  - simpl.
    now rewrite IH.
Qed.

Corollary scan_all_consumes (cs : list Sigma) (tokens : list (nat * list Sigma))
  (PARTIAL : DFA.isPartialDFA M 0)
  (SCAN : scan_all cs = Some tokens)
  : L.concat (L.map snd tokens) = cs.
Proof.
  rewrite scan_all_spec in SCAN by exact PARTIAL.
  now eapply tokenizes_consumes.
Qed.

End RUNNER.

Definition scan_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : DFA.RuntimeTable) : list Sigma -> option (list (nat * list Sigma)) :=
  scan_all_using (fun q : BinNums.N => N.eqb q 0%N) (DFA.runtime_next encode runtime) (DFA.runtime_tag runtime) (N.of_nat runtime.(DFA.runtime_start)).

Theorem scan_runtime_spec {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (encode : Sigma -> BinNums.N) (table : DFA.Table Sigma) (runtime : DFA.RuntimeTable) (cs : list Sigma)
  (INJECTIVE : forall c : Sigma, forall c' : Sigma, encode c = encode c' -> c = c')
  (GENERATED : DFA.compile_runtime encode table = runtime)
  : scan_runtime encode runtime cs = scan_all (DFA.table_to_dfa table) cs.
Proof.
  subst runtime. unfold scan_runtime, scan_all. eapply scan_all_using_map with (encode := N.of_nat).
  - intros [ | q]; reflexivity.
  - intros q c. eapply DFA.compile_runtime_next. exact INJECTIVE.
  - intros q. eapply DFA.compile_runtime_output.
Qed.

Definition scan_until_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : DFA.RuntimeTable) : list Sigma -> list (nat * list Sigma) * list Sigma :=
  let DEAD := fun q : BinNums.N => N.eqb q 0%N in
  let q := N.of_nat runtime.(DFA.runtime_start) in
  Scan.scan_until (scan_from_using DEAD (DFA.runtime_next encode runtime) (DFA.runtime_tag runtime) q) (scan_from_using_split DEAD (DFA.runtime_next encode runtime) (DFA.runtime_tag runtime) q).

Theorem scan_until_runtime_spec {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (encode : Sigma -> BinNums.N) (table : DFA.Table Sigma) (runtime : DFA.RuntimeTable) (cs : list Sigma)
  (INJECTIVE : forall c : Sigma, forall c' : Sigma, encode c = encode c' -> c = c')
  (GENERATED : DFA.compile_runtime encode table = runtime)
  : scan_until_runtime encode runtime cs = scan_until (DFA.table_to_dfa table) cs.
Proof.
  subst runtime. unfold scan_until_runtime, scan_until. apply Scan.scan_until_ext. intros word.
  unfold scan_one, scan_from. eapply scan_from_using_map with (encode := N.of_nat).
  - intros [ | q]; reflexivity.
  - intros q c. eapply DFA.compile_runtime_next. exact INJECTIVE.
  - intros q. apply DFA.compile_runtime_output.
Qed.

Lemma ascii_encode_injective (c : ascii) (c' : ascii)
  (ENCODE : N_of_ascii c = N_of_ascii c')
  : c = c'.
Proof.
  rewrite <- ascii_N_embedding with (a := c), <- ascii_N_embedding with (a := c').
  now rewrite ENCODE.
Qed.

Section REGEX_SEMANTICS.

Context {Sigma : Type} (rules : list (regex Sigma)).

Variant maximal_munch (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) : Prop :=
  | maximal_munch_intro (i : nat) (e : regex Sigma)
    (TAG : tag = S i)
    (SPLIT : cs = word ++ suffix)
    (NONEMPTY : word ≠ [])
    (RULE : L.nth_error rules i = Some e)
    (MATCH : Re.in_regex eq word e)
    (FIRST : forall j, j < i -> forall e', L.nth_error rules j = Some e' -> ~ Re.in_regex eq word e')
    (LONGEST : forall word', forall suffix', forall e', cs = word' ++ suffix' -> L.In e' rules -> Re.in_regex eq word' e' -> length word' <= length word).

Inductive lexes : list Sigma -> list (nat * list Sigma) -> Prop :=
  | lexes_nil
    : lexes [] []
  | lexes_cons (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) (tokens : list (nat * list Sigma))
    (TOKEN : maximal_munch cs tag word suffix)
    (REST : lexes suffix tokens)
    : lexes cs ((tag, word) :: tokens).

Inductive lexes_until : list Sigma -> list (nat * list Sigma) -> list Sigma -> Prop :=
  | lexes_until_stop (cs : list Sigma)
    : lexes_until cs [] cs
  | lexes_until_cons (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) (tokens : list (nat * list Sigma)) (rest : list Sigma)
    (TOKEN : maximal_munch cs tag word suffix)
    (REST : lexes_until suffix tokens rest)
    : lexes_until cs ((tag, word) :: tokens) rest.

Variant stuck (cs : list Sigma) : Prop :=
  | stuck_intro
    (NONEMPTY : cs ≠ [])
    (BLOCKED : forall tag, forall word, forall suffix, ~ maximal_munch cs tag word suffix).

Lemma maximal_unique (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) (tag' : nat) (word' : list Sigma) (suffix' : list Sigma)
  (TOKEN : maximal_munch cs tag word suffix)
  (TOKEN' : maximal_munch cs tag' word' suffix')
  : tag = tag' /\ word = word' /\ suffix = suffix'.
Proof.
  destruct TOKEN as [i e -> EQ NE RULE MATCH FIRST LONGEST].
  destruct TOKEN' as [i' e' -> EQ' NE' RULE' MATCH' FIRST' LONGEST'].
  obtain IN with RULE by L.nth_error_In. obtain IN' with RULE' by L.nth_error_In.
  obtain LE with EQ' IN' MATCH' by LONGEST. obtain LE' with EQ IN MATCH by LONGEST'.
  assert (SPLIT : word ++ suffix = word' ++ suffix') by congruence.
  assert (LEN : length word = length word') by lia.
  obtain (-> & ->) with SPLIT LEN by L.app_eq_length_inv.
  destruct (Nat.lt_trichotomy i i') as [LT | [-> | GT]].
  - contradiction (FIRST' i LT e RULE MATCH).
  - now splits.
  - contradiction (FIRST i' GT e' RULE' MATCH').
Qed.

Corollary lexes_consumes (cs : list Sigma) (ts : list (nat * list Sigma))
  (LEXES : lexes cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  induction LEXES as [ | cs tag word suffix ts [i e TAG EQ NE RULE MATCH FIRST LONGEST] REST IH]; [reflexivity | ].
  simpl. now rewrite IH.
Qed.

(** No maximal munch starts at the end of the input. The trailing and
    modal backends apply this to the plain match inside their tokens. *)
Lemma maximal_nil (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (TOKEN : maximal_munch [] tag word suffix)
  : False.
Proof.
  destruct TOKEN as [i e TAG EQ NE RULE MATCH FIRST LONGEST]. symmetry in EQ.
  obtain (EMPTY & _) with EQ by L.app_eq_nil. contradiction.
Qed.

Lemma lexes_functional (cs : list Sigma) (ts : list (nat * list Sigma)) (ts' : list (nat * list Sigma))
  (LEXES : lexes cs ts)
  (LEXES' : lexes cs ts')
  : ts = ts'.
Proof.
  revert ts' LEXES'. induction LEXES as [ | cs tag word suffix ts TOKEN REST IH]; intros ts' LEXES'; inv LEXES'; try reflexivity.
  - contradiction (maximal_nil _ _ _ TOKEN).
  - contradiction (maximal_nil _ _ _ TOKEN).
  - obtain (-> & -> & ->) with TOKEN TOKEN0 by maximal_unique. f_equal. now apply IH.
Qed.

End REGEX_SEMANTICS.

Section CORRECTNESS.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (rules : list (regex Sigma)) (M : DFA.t nat Sigma).

Hypothesis COMPLETE : forall c, L.In c alphabet.

Hypothesis PREPARED : prepare alphabet rules = Some M.

Lemma prepared_longest_prefix (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  : longest_prefix M M.(DFA.start_state) cs tag word suffix <-> maximal_munch rules cs tag word suffix.
Proof.
  rewrite prepare_Some in PREPARED.
  destruct PREPARED as [-> NO_EMPTY].
  assert (PARTIAL : DFA.isPartialDFA (build alphabet rules) 0) by now eapply build_isPartialDFA.
  split.
  - intros [SPLIT ACCEPT LONGEST].
    assert (NONEMPTY : word ≠ []).
    { intros EQ.
      subst word.
      change (DFA.output (build alphabet rules) (build alphabet rules).(DFA.start_state) = Some tag) in ACCEPT.
      congruence.
    }
    destruct tag as [ | i].
    + exfalso.
      eapply build_rejects_zero; [exact COMPLETE | ].
      rewrite DFA.partial_accepts_output with (failure := 0) by exact PARTIAL.
      exact ACCEPT.
    + rewrite build_output in ACCEPT by exact COMPLETE.
      destruct ACCEPT as ((e & RULE & MATCH) & FIRST).
      eapply maximal_munch_intro with (i := i) (e := e); try assumption.
      * reflexivity.
      * intros word' suffix' e' SPLIT' IN MATCH'.
        assert (ACCEPT : exists tag', DFA.accepts (build alphabet rules) word' tag').
        { rewrite build_accepts_exists by exact COMPLETE.
          exists e'.
          split; [exact IN | exact MATCH'].
        }
        destruct ACCEPT as (tag' & ACCEPT).
        rewrite DFA.partial_accepts_output with (failure := 0) in ACCEPT by exact PARTIAL.
        eapply LONGEST; [exact SPLIT' | exact ACCEPT].
  - intros [i e -> SPLIT NONEMPTY RULE MATCH FIRST LONGEST].
    econs; [exact SPLIT | | ].
    + rewrite build_output by exact COMPLETE.
      split; [exists e | exact FIRST].
      split; [exact RULE | exact MATCH].
    + intros word' suffix' tag' SPLIT' ACCEPT.
      rewrite <- DFA.partial_accepts_output with (failure := 0) in ACCEPT by exact PARTIAL.
      assert (ACCEPTS : exists tag', DFA.accepts (build alphabet rules) word' tag') by now exists tag'.
      rewrite build_accepts_exists in ACCEPTS by exact COMPLETE.
      destruct ACCEPTS as (e' & IN & MATCH').
      eapply LONGEST; [exact SPLIT' | exact IN | exact MATCH'].
Qed.

Theorem scan_one_correct (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  : scan_one M cs = Some (tag, word, suffix) <-> maximal_munch rules cs tag word suffix.
Proof.
  obtain PARTIAL with COMPLETE PREPARED by prepare_isPartialDFA.
  rewrite scan_one_spec by exact PARTIAL.
  now rewrite <- prepared_longest_prefix.
Qed.

Theorem scan_one_rejects (cs : list Sigma)
  : scan_one M cs = None <-> (forall word, forall suffix, forall e, cs = word ++ suffix -> L.In e rules -> ~ Re.in_regex eq word e).
Proof.
  obtain PARTIAL with COMPLETE PREPARED by prepare_isPartialDFA.
  rewrite scan_one_None by exact PARTIAL.
  rewrite prepare_Some in PREPARED.
  destruct PREPARED as [-> _].
  split.
  - intros REJECT word suffix e SPLIT IN MATCH.
    assert (ACCEPT : exists tag, DFA.accepts (build alphabet rules) word tag).
    { rewrite build_accepts_exists by exact COMPLETE.
      exists e.
      split; [exact IN | exact MATCH].
    }
    destruct ACCEPT as (tag & ACCEPT).
    eapply REJECT; [exact SPLIT | exact ACCEPT].
  - intros REJECT word suffix tag SPLIT ACCEPT.
    assert (ACCEPTS : exists tag, DFA.accepts (build alphabet rules) word tag) by now exists tag.
    rewrite build_accepts_exists in ACCEPTS by exact COMPLETE.
    destruct ACCEPTS as (e & IN & MATCH).
    eapply REJECT; [exact SPLIT | exact IN | exact MATCH].
Qed.

Lemma tokenizes_lexes (cs : list Sigma) (tokens : list (nat * list Sigma))
  : tokenizes M cs tokens <-> lexes rules cs tokens.
Proof.
  split.
  - intros TOKENS.
    induction TOKENS as [ | cs tag word suffix tokens TOKEN NONEMPTY REST IH].
    + econs.
    + eapply lexes_cons with (suffix := suffix); [ | exact IH].
      now rewrite <- prepared_longest_prefix.
  - intros TOKENS.
    induction TOKENS as [ | cs tag word suffix tokens TOKEN REST IH].
    + econs.
    + eapply tokenizes_cons with (suffix := suffix).
      * now rewrite prepared_longest_prefix.
      * now destruct TOKEN.
      * exact IH.
Qed.

Theorem scan_all_correct (cs : list Sigma) (tokens : list (nat * list Sigma))
  : scan_all M cs = Some tokens <-> lexes rules cs tokens.
Proof.
  obtain PARTIAL with COMPLETE PREPARED by prepare_isPartialDFA.
  rewrite scan_all_spec by exact PARTIAL.
  now rewrite <- tokenizes_lexes.
Qed.

Corollary scan_all_rejects (cs : list Sigma)
  : scan_all M cs = None <-> (forall tokens, ~ lexes rules cs tokens).
Proof.
  obtain PARTIAL with COMPLETE PREPARED by prepare_isPartialDFA.
  rewrite scan_all_None by exact PARTIAL.
  now setoid_rewrite tokenizes_lexes.
Qed.

Theorem scan_until_correct (cs : list Sigma) (tokens : list (nat * list Sigma)) (rest : list Sigma)
  : scan_until M cs = (tokens, rest) <-> (lexes_until rules cs tokens rest /\ (rest = [] \/ stuck rules rest)).
Proof.
  unfold scan_until. split.
  - revert tokens rest. induction (SN.strict_suffix_hasSN cs) as [cs _ IH]. intros tokens rest.
    rewrite Scan.scan_until_unfold. destruct cs as [ | c cs].
    { intros EQ. inv EQ. split; [econs | now left]. }
    destruct (scan_one M (c :: cs)) as [[[tag word] suffix] | ] eqn: ONE.
    + assert (TOKEN : maximal_munch rules (c :: cs) tag word suffix).
      { now rewrite <- scan_one_correct. }
      destruct word as [ | c' word].
      { destruct TOKEN. contradiction. }
      obtain STRICT with ONE by scan_one_strict_suffix.
      pose proof (IH suffix STRICT) as MORE. destruct (Scan.scan_until _ _ suffix) as [tokens' rest'].
      pose proof (MORE tokens' rest' eq_refl) as [PREFIX STOP].
      intros EQ. inv EQ. split; [ | exact STOP].
      eapply lexes_until_cons; eassumption.
    + intros EQ. inv EQ. split; [econs | right]. econs; [discriminate | ].
      intros tag word suffix TOKEN. rewrite <- scan_one_correct in TOKEN. congruence.
  - intros [PREFIX STOP]. induction PREFIX as [cs | cs tag word suffix tokens rest TOKEN REST IH].
    + rewrite Scan.scan_until_unfold. destruct STOP as [-> | [NONEMPTY BLOCKED]]; [reflexivity | ].
      destruct cs as [ | c cs]; [contradiction | ].
      destruct (scan_one M (c :: cs)) as [[[tag word] suffix] | ] eqn: ONE; [ | reflexivity].
      exfalso. apply BLOCKED with (tag := tag) (word := word) (suffix := suffix).
      now rewrite <- scan_one_correct.
    + assert (SPLIT : cs = word ++ suffix /\ word ≠ []) by now destruct TOKEN.
      rewrite <- scan_one_correct in TOKEN.
      rewrite Scan.scan_until_unfold, TOKEN, IH by exact STOP. destruct SPLIT as [-> NONEMPTY].
      destruct word; [contradiction | reflexivity].
Qed.

End CORRECTNESS.

Definition scan_one_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : DFA.RuntimeTable) : list Sigma -> option (nat * list Sigma * list Sigma) :=
  scan_from_using (fun q : BinNums.N => N.eqb q 0%N) (DFA.runtime_next encode runtime) (DFA.runtime_tag runtime) (N.of_nat runtime.(DFA.runtime_start)).

End LGS.

Module LGS2.

Import DoNotations.

#[local] Open Scope monad_scope.

Module SplitMatch.

Section BOUNDARY.

Context {Sigma : Type} {Q : Type} {Q' : Type}.
Context (NEXT : Q -> Sigma -> Q) (ACCEPT : Q -> bool).
Context (NEXT' : Q' -> Sigma -> Q') (ACCEPT' : Q' -> bool) (start' : Q').

Fixpoint suffix_flags_using (cs : list Sigma) : Q' * list bool :=
  match cs with
  | [] => (start', [ACCEPT' start'])
  | c :: cs' =>
    let '(q', flags) := suffix_flags_using cs' in
    let q'' := NEXT' q' c in
    (q'', ACCEPT' q'' :: flags)
  end.

Fixpoint split_from_using (q : Q) (cs : list Sigma) (flags : list bool) : option (list Sigma * list Sigma) :=
  match flags with
  | [] => None
  | flag :: flags' =>
    let current := if ACCEPT q && flag then Some ([], cs) else None in
    match cs with
    | [] => current
    | c :: cs' =>
      match split_from_using (NEXT q c) cs' flags' with
      | Some (head, context) => Some (c :: head, context)
      | None => current
      end
    end
  end.

Definition split_word_using (q : Q) (cs : list Sigma) : option (list Sigma * list Sigma) :=
  split_from_using q cs (snd (suffix_flags_using cs)).

Lemma suffix_flags_using_state (cs : list Sigma)
  : fst (suffix_flags_using cs) = L.fold_left NEXT' (L.rev cs) start'.
Proof.
  induction cs as [ | c cs IH].
  - reflexivity.
  - simpl. destruct (suffix_flags_using cs) as [q' flags]. simpl in IH.
    rewrite L.fold_left_app. simpl. now rewrite <- IH.
Qed.

Lemma suffix_flags_using_head (cs : list Sigma)
  : L.hd_error (snd (suffix_flags_using cs)) = Some (ACCEPT' (L.fold_left NEXT' (L.rev cs) start')).
Proof.
  destruct cs as [ | c cs].
  - reflexivity.
  - simpl. pose proof (suffix_flags_using_state cs) as STATE.
    destruct (suffix_flags_using cs) as [q' flags]. simpl in STATE.
    rewrite L.fold_left_app. simpl. now rewrite <- STATE.
Qed.

Lemma suffix_flags_using_nth (head : list Sigma) (context : list Sigma)
  : L.nth_error (snd (suffix_flags_using (head ++ context))) (length head) = Some (ACCEPT' (L.fold_left NEXT' (L.rev context) start')).
Proof.
  induction head as [ | c head IH].
  - simpl. rewrite <- suffix_flags_using_head. destruct (snd (suffix_flags_using context)); reflexivity.
  - simpl. destruct (suffix_flags_using (head ++ context)) as [q' flags]. exact IH.
Qed.

Section CORRECTNESS.

Context (CONTEXT : list Sigma -> bool).

Definition flags_valid (cs : list Sigma) (flags : list bool) : Prop :=
  forall head, forall context, cs = head ++ context -> L.nth_error flags (length head) = Some (CONTEXT context).

Variant longest_split (q : Q) (cs : list Sigma) (head : list Sigma) (context : list Sigma) : Prop :=
  | longest_split_intro
    (SPLIT : cs = head ++ context)
    (HEAD : ACCEPT (L.fold_left NEXT head q) = true)
    (RIGHT : CONTEXT context = true)
    (LONGEST : forall head', forall context', cs = head' ++ context' -> ACCEPT (L.fold_left NEXT head' q) = true -> CONTEXT context' = true -> length head' <= length head).

Lemma split_from_using_correct (q : Q) (cs : list Sigma) (flags : list bool)
  (FLAGS : flags_valid cs flags)
  : match split_from_using q cs flags with Some (head, context) => longest_split q cs head context | None => forall head, forall context, cs = head ++ context -> ACCEPT (L.fold_left NEXT head q) = true -> CONTEXT context = true -> False end.
Proof.
  revert q flags FLAGS. induction cs as [ | c cs IH]; intros q flags FLAGS.
  - assert (FLAG : L.nth_error flags 0 = Some (CONTEXT [])).
    { eapply FLAGS with (head := []). reflexivity. }
    destruct flags as [ | flag flags]; [discriminate | ].
    simpl in FLAG. injection FLAG as ->. simpl.
    destruct (ACCEPT q && CONTEXT []) eqn: ACCEPTED.
    + rewrite andb_true_iff in ACCEPTED. destruct ACCEPTED as [HEAD RIGHT].
      econs; try assumption; [reflexivity | ].
      intros head context SPLIT _ _. destruct head; simpl in *; [lia | discriminate].
    + intros head context SPLIT HEAD RIGHT.
      destruct head as [ | c head]; [ | discriminate]. simpl in SPLIT. subst context.
      simpl in HEAD. rewrite HEAD, RIGHT in ACCEPTED. discriminate.
  - assert (FLAG : L.nth_error flags 0 = Some (CONTEXT (c :: cs))).
    { eapply FLAGS with (head := []). reflexivity. }
    destruct flags as [ | flag flags]; [discriminate | ].
    simpl in FLAG. injection FLAG as ->.
    assert (FLAGS' : flags_valid cs flags).
    { intros head context SPLIT.
      change (L.nth_error (CONTEXT (c :: cs) :: flags) (length (c :: head)) = Some (CONTEXT context)).
      eapply FLAGS. simpl. now rewrite <- SPLIT.
    }
    pose proof (IH (NEXT q c) flags FLAGS') as CORRECT.
    simpl. destruct (split_from_using (NEXT q c) cs flags) as [[head context] | ] eqn: SPLIT.
    + destruct CORRECT as [SPLIT' HEAD RIGHT LONGEST].
      econs; try assumption.
      * simpl. now rewrite <- SPLIT'.
      * intros [ | c' head'] context' SPLIT'' HEAD' RIGHT'; [simpl; lia | ].
        injection SPLIT'' as <- SPLIT''. simpl in HEAD'. simpl.
        obtain LE with SPLIT'' HEAD' RIGHT' by LONGEST. lia.
    + destruct (ACCEPT q && CONTEXT (c :: cs)) eqn: ACCEPTED.
      * rewrite andb_true_iff in ACCEPTED. destruct ACCEPTED as [HEAD RIGHT].
        econs; try assumption; [reflexivity | ].
        intros [ | c' head'] context' SPLIT' HEAD' RIGHT'; [simpl; lia | ].
        injection SPLIT' as <- SPLIT'. simpl in HEAD'.
        exfalso. eapply CORRECT; eassumption.
      * intros [ | c' head] context SPLIT' HEAD RIGHT.
        { simpl in SPLIT'. subst context. simpl in HEAD.
          rewrite HEAD, RIGHT in ACCEPTED. discriminate.
        }
        injection SPLIT' as <- SPLIT'. simpl in HEAD.
        eapply CORRECT; eassumption.
Qed.

Lemma longest_split_unique (q : Q) (cs : list Sigma) (head : list Sigma) (context : list Sigma) (head' : list Sigma) (context' : list Sigma)
  (SPLIT : longest_split q cs head context)
  (SPLIT' : longest_split q cs head' context')
  : head = head' /\ context = context'.
Proof.
  destruct SPLIT as [EQ HEAD RIGHT LONGEST].
  destruct SPLIT' as [EQ' HEAD' RIGHT' LONGEST'].
  obtain LE with EQ' HEAD' RIGHT' by LONGEST.
  obtain LE' with EQ HEAD RIGHT by LONGEST'.
  assert (LEN : length head = length head') by lia.
  assert (EQ'' : head ++ context = head' ++ context') by congruence.
  clear EQ EQ' HEAD HEAD' RIGHT RIGHT' LONGEST LONGEST' LE LE'.
  revert head' EQ'' LEN. induction head as [ | c head IH]; intros head' EQ LEN.
  - destruct head'; [simpl in EQ; now split | simpl in LEN; lia].
  - destruct head' as [ | c' head']; [simpl in LEN; lia | ].
    injection EQ as <- EQ. simpl in LEN.
    assert (LEN' : length head = length head') by lia.
    obtain [-> ->] with EQ LEN' by IH. now split.
Qed.

Theorem split_from_using_Some (q : Q) (cs : list Sigma) (flags : list bool) (head : list Sigma) (context : list Sigma)
  (FLAGS : flags_valid cs flags)
  : split_from_using q cs flags = Some (head, context) <-> longest_split q cs head context.
Proof.
  pose proof (split_from_using_correct q cs flags FLAGS) as CORRECT.
  destruct (split_from_using q cs flags) as [[head' context'] | ]; split.
  - intros EQ. injection EQ as <- <-. exact CORRECT.
  - intros SPLIT.
    obtain [-> ->] with CORRECT SPLIT by longest_split_unique. reflexivity.
  - discriminate.
  - intros [EQ HEAD RIGHT LONGEST]. exfalso. eapply CORRECT; eassumption.
Qed.

Theorem split_from_using_None (q : Q) (cs : list Sigma) (flags : list bool)
  (FLAGS : flags_valid cs flags)
  : split_from_using q cs flags = None <-> (forall head, forall context, cs = head ++ context -> ACCEPT (L.fold_left NEXT head q) = true -> CONTEXT context = true -> False).
Proof.
  pose proof (split_from_using_correct q cs flags FLAGS) as CORRECT.
  destruct (split_from_using q cs flags) as [[head context] | ]; split.
  - discriminate.
  - intros REJECT. destruct CORRECT as [EQ HEAD RIGHT LONGEST]. exfalso. eapply REJECT; eassumption.
  - intros _. exact CORRECT.
  - intros _. reflexivity.
Qed.

End CORRECTNESS.

Theorem split_word_using_spec (q : Q) (cs : list Sigma) (head : list Sigma) (context : list Sigma)
  : split_word_using q cs = Some (head, context) <-> longest_split (fun context' => ACCEPT' (L.fold_left NEXT' (L.rev context') start')) q cs head context.
Proof.
  eapply split_from_using_Some.
  intros head' context' ->. eapply suffix_flags_using_nth.
Qed.

Theorem split_word_using_None (q : Q) (cs : list Sigma)
  : split_word_using q cs = None <-> (forall head, forall context, cs = head ++ context -> ACCEPT (L.fold_left NEXT head q) = true -> ACCEPT' (L.fold_left NEXT' (L.rev context) start') = true -> False).
Proof.
  eapply split_from_using_None.
  intros head context ->. eapply suffix_flags_using_nth.
Qed.

End BOUNDARY.

Section SIMULATION.

Context {Sigma : Type} {Q : Type} {Q' : Type} {Q'' : Type} {Q''' : Type}.
Context (NEXT : Q -> Sigma -> Q) (ACCEPT : Q -> bool).
Context (NEXT' : Q' -> Sigma -> Q') (ACCEPT' : Q' -> bool).
Context (NEXT'' : Q'' -> Sigma -> Q'') (ACCEPT'' : Q'' -> bool).
Context (NEXT''' : Q''' -> Sigma -> Q''') (ACCEPT''' : Q''' -> bool).
Context (encode : Q -> Q'') (encode' : Q' -> Q''').
Context (NEXT_SPEC : forall q, forall c, NEXT'' (encode q) c = encode (NEXT q c)).
Context (ACCEPT_SPEC : forall q, ACCEPT'' (encode q) = ACCEPT q).
Context (NEXT_SPEC' : forall q', forall c, NEXT''' (encode' q') c = encode' (NEXT' q' c)).
Context (ACCEPT_SPEC' : forall q', ACCEPT''' (encode' q') = ACCEPT' q').

Lemma suffix_flags_using_simulation (start' : Q') (cs : list Sigma)
  : suffix_flags_using NEXT''' ACCEPT''' (encode' start') cs = (encode' (fst (suffix_flags_using NEXT' ACCEPT' start' cs)), snd (suffix_flags_using NEXT' ACCEPT' start' cs)).
Proof.
  induction cs as [ | c cs IH].
  - simpl. now rewrite ACCEPT_SPEC'.
  - simpl. rewrite IH.
    destruct (suffix_flags_using NEXT' ACCEPT' start' cs) as [q' flags]. simpl.
    rewrite NEXT_SPEC', ACCEPT_SPEC'. reflexivity.
Qed.

Lemma split_from_using_simulation (q : Q) (cs : list Sigma) (flags : list bool)
  : split_from_using NEXT'' ACCEPT'' (encode q) cs flags = split_from_using NEXT ACCEPT q cs flags.
Proof.
  revert q flags. induction cs as [ | c cs IH]; intros q flags.
  - destruct flags; [reflexivity | ]. simpl. now rewrite ACCEPT_SPEC.
  - destruct flags; [reflexivity | ]. simpl. rewrite NEXT_SPEC, IH, ACCEPT_SPEC. reflexivity.
Qed.

Theorem split_word_using_simulation (start' : Q') (q : Q) (cs : list Sigma)
  : split_word_using NEXT'' ACCEPT'' NEXT''' ACCEPT''' (encode' start') (encode q) cs = split_word_using NEXT ACCEPT NEXT' ACCEPT' start' q cs.
Proof.
  unfold split_word_using. rewrite suffix_flags_using_simulation. simpl.
  eapply split_from_using_simulation.
Qed.

End SIMULATION.

End SplitMatch.

(** A context is inspected for rule selection, but belongs to the next input.
    Ties use declaration order, then the longest body of the selected rule. *)
#[universes(template), projections(primitive)]
Record Rule (Sigma : Type) : Type :=
  mk_rule
  { body : regex Sigma
  ; right_context : option (regex Sigma)
  } as rule.

#[global] Arguments mk_rule {Sigma} _ _.
#[global] Arguments body {Sigma} _.
#[global] Arguments right_context {Sigma} _.

Definition plain {Sigma : Type} (e : regex Sigma) : Rule Sigma :=
  mk_rule e None.

Definition trailing {Sigma : Type} (e : regex Sigma) (e' : regex Sigma) : Rule Sigma :=
  mk_rule e (Some e').

Definition context_regex {Sigma : Type} (rule : Rule Sigma) : regex Sigma :=
  maybe Re.Empty id rule.(right_context).

Definition full_regex {Sigma : Type} (rule : Rule Sigma) : regex Sigma :=
  maybe rule.(body) (Re.Append rule.(body)) rule.(right_context).

Lemma full_regex_spec {Sigma : Type} (rule : Rule Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (full_regex rule) <-> (exists word, exists context, cs = word ++ context /\ Re.in_regex eq word rule.(body) /\ Re.in_regex eq context (context_regex rule)).
Proof.
  destruct rule as [e [e' | ]]; simpl; split.
  - intros MATCH. inv MATCH. now exists s1, s2.
  - intros (word & context & -> & BODY & CONTEXT). now econs.
  - intros MATCH. exists cs, []. rewrite L.app_nil_r. splits; auto. econs.
  - intros (word & context & -> & BODY & CONTEXT). inv CONTEXT. now rewrite L.app_nil_r.
Qed.

Definition valid_rules {Sigma : Type} (rules : list (Rule Sigma)) : Prop :=
  forall rule, L.In rule rules -> ~ Re.in_regex eq [] rule.(body).

Definition check_rules {Sigma : Type} : list (Rule Sigma) -> bool :=
  L.forallb (fun rule => negb (nullable_regex rule.(body))).

Lemma check_rules_spec {Sigma : Type} (rules : list (Rule Sigma))
  : check_rules rules = true <-> valid_rules rules.
Proof.
  unfold check_rules, valid_rules. rewrite L.forallb_forall.
  split; intros VALID rule IN.
  - obtain CHECK with IN by VALID. rewrite negb_true_iff in CHECK.
    intros MATCH. rewrite <- nullable_regex_spec in MATCH. congruence.
  - rewrite negb_true_iff. destruct (nullable_regex rule.(body)) eqn: NULL; [ | reflexivity].
    exfalso. eapply VALID; [exact IN | ]. now rewrite <- nullable_regex_spec.
Qed.

#[universes(template), projections(primitive)]
Record Table (Sigma : Type) : Type :=
  mk_table
  { whole : DFA.Table Sigma
  ; boundaries : list (option (DFA.Table Sigma * DFA.Table Sigma))
  } as data.

#[global] Arguments mk_table {Sigma} _ _.
#[global] Arguments whole {Sigma} _.
#[global] Arguments boundaries {Sigma} _.

Section CONSTRUCTION.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma).

Definition build_boundary (rule : Rule Sigma) : option (DFA.Table Sigma * DFA.Table Sigma) :=
  option_map (fun e' => (LGS.build_data alphabet [rule.(body)], LGS.build_data alphabet [reverse_regex e'])) rule.(right_context).

Definition build_data (rules : list (Rule Sigma)) : Table Sigma :=
  mk_table (LGS.build_data alphabet (L.map full_regex rules)) (L.map build_boundary rules).

Definition prepare (rules : list (Rule Sigma)) : option (Table Sigma) :=
  if check_rules rules then Some (build_data rules) else None.

Lemma prepare_Some (rules : list (Rule Sigma)) (data : Table Sigma)
  : prepare rules = Some data <-> (data = build_data rules /\ valid_rules rules).
Proof.
  unfold prepare. destruct (check_rules rules) eqn: CHECK; split.
  - intros EQ. injection EQ as <-. split; [reflexivity | now rewrite <- check_rules_spec].
  - intros [-> _]. reflexivity.
  - discriminate.
  - intros [_ VALID]. rewrite <- check_rules_spec in VALID. congruence.
Qed.

Theorem prepare_None (rules : list (Rule Sigma))
  : prepare rules = None <-> (exists rule, L.In rule rules /\ Re.in_regex eq [] rule.(body)).
Proof.
  unfold prepare. destruct (check_rules rules) eqn: CHECK; split.
  - discriminate.
  - intros (rule & IN & MATCH). rewrite check_rules_spec in CHECK.
    exfalso. eapply CHECK; eassumption.
  - intros _. unfold check_rules in CHECK. revert CHECK.
    induction rules as [ | rule rules IH]; intros CHECK; [discriminate | ].
    simpl in CHECK. destruct (nullable_regex rule.(body)) eqn: NULL.
    + exists rule. split; [now left | now rewrite <- nullable_regex_spec].
    + simpl in CHECK. obtain (rule' & IN & MATCH) with CHECK by IH.
      exists rule'. split; [now right | exact MATCH].
  - intros _. reflexivity.
Qed.

Lemma whole_prepared (rules : list (Rule Sigma))
  (COMPLETE : forall c, L.In c alphabet)
  (VALID : valid_rules rules)
  : LGS.prepare alphabet (L.map full_regex rules) = Some (DFA.table_to_dfa (build_data rules).(whole)).
Proof.
  destruct (LGS.prepare alphabet (L.map full_regex rules)) as [M | ] eqn: PREPARED.
  - rewrite LGS.prepare_Some in PREPARED. destruct PREPARED as [-> _]. reflexivity.
  - rewrite LGS.prepare_None in PREPARED by exact COMPLETE.
    destruct PREPARED as (e & IN & MATCH). rewrite L.in_map_iff in IN.
    destruct IN as (rule & <- & IN). rewrite full_regex_spec in MATCH.
    destruct MATCH as (word & context & EQ & BODY & CONTEXT).
    destruct word as [ | c word]; [ | discriminate].
    exfalso. eapply VALID; eassumption.
Qed.

End CONSTRUCTION.

Definition accepting {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : DFA.Table Sigma) (q : nat) : bool :=
  maybe false (fun tag => Nat.eqb tag 1) (DFA.output (DFA.table_to_dfa data) q).

Lemma accepting_spec {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : DFA.Table Sigma) (q : nat)
  : accepting data q = true <-> DFA.output (DFA.table_to_dfa data) q = Some 1.
Proof.
  unfold accepting. destruct (DFA.output (DFA.table_to_dfa data) q) as [tag | ]; simpl.
  - rewrite Nat.eqb_eq. split; congruence.
  - split; discriminate.
Qed.

Lemma build_accepting {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (e : regex Sigma) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : accepting (LGS.build_data alphabet [e]) (DFA.run (LGS.build alphabet [e]) cs (LGS.build alphabet [e]).(DFA.start_state)) = true <-> Re.in_regex eq cs e.
Proof.
  rewrite accepting_spec. change (DFA.output (LGS.build alphabet [e]) (DFA.run (LGS.build alphabet [e]) cs (LGS.build alphabet [e]).(DFA.start_state)) = Some (S 0) <-> Re.in_regex eq cs e).
  rewrite LGS.build_output by exact COMPLETE. simpl.
  split.
  - intros ((e' & EQ & MATCH) & _). now injection EQ as <-.
  - intros MATCH. split; [now exists e | ]. intros j LT. lia.
Qed.

Definition split_word {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : DFA.Table Sigma) (data' : DFA.Table Sigma) : list Sigma -> option (list Sigma * list Sigma) :=
  SplitMatch.split_word_using (DFA.table_to_dfa data).(DFA.transition) (accepting data) (DFA.table_to_dfa data').(DFA.transition) (accepting data') (DFA.table_to_dfa data').(DFA.start_state) (DFA.table_to_dfa data).(DFA.start_state).

Definition resolve {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : Table Sigma) (tag : nat) (cs : list Sigma) : option (list Sigma * list Sigma) :=
  match tag with
  | O => None
  | S i =>
    match L.nth_error data.(boundaries) i with
    | Some None => Some (cs, [])
    | Some (Some (data', data'')) => split_word data' data'' cs
    | None => None
    end
  end.

Definition resume_input {Sigma : Type} (cs : list Sigma) (word : list Sigma) (context : list Sigma) (suffix : list Sigma) : list Sigma :=
  if L.null context then suffix else L.skipn (length word) cs.

Lemma resume_input_spec {Sigma : Type} (cs : list Sigma) (word : list Sigma) (context : list Sigma) (suffix : list Sigma)
  (SPLIT : cs = word ++ context ++ suffix)
  : resume_input cs word context suffix = context ++ suffix.
Proof.
  destruct context as [ | c context]; [reflexivity | ].
  unfold resume_input. rewrite SPLIT, L.skipn_app, L.skipn_all, Nat.sub_diag. reflexivity.
Qed.

Definition scan_one {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : Table Sigma) (cs : list Sigma) : option (nat * list Sigma * list Sigma) := do
  '(tag, word, suffix) <- LGS.scan_one (DFA.table_to_dfa data.(whole)) cs;
  fmap (fun result => (tag, fst result, resume_input cs (fst result) (snd result) suffix)) (resolve data tag word).

Lemma resolve_split {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : Table Sigma) (tag : nat) (cs : list Sigma) (word : list Sigma) (context : list Sigma)
  (RESOLVE : resolve data tag cs = Some (word, context))
  : cs = word ++ context.
Proof.
  unfold resolve in RESOLVE. destruct tag as [ | i]; [discriminate | ].
  destruct (L.nth_error data.(boundaries) i) as [[[data' data''] | ] | ]; [ | | discriminate].
  - unfold split_word in RESOLVE. rewrite SplitMatch.split_word_using_spec in RESOLVE.
    now destruct RESOLVE.
  - injection RESOLVE as <- <-. now rewrite L.app_nil_r.
Qed.

Lemma scan_one_split {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : Table Sigma) (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (SCAN : scan_one data cs = Some (tag, word, suffix))
  : cs = word ++ suffix.
Proof.
  unfold scan_one in SCAN.
  destruct (LGS.scan_one (DFA.table_to_dfa data.(whole)) cs) as [[[tag' word'] suffix'] | ] eqn: ONE; [ | discriminate].
  simpl in SCAN. destruct (resolve data tag' word') as [[word'' context] | ] eqn: RESOLVE; [ | discriminate].
  simpl in SCAN. injection SCAN as <- <- <-.
  obtain SPLIT with ONE by LGS.scan_one_split.
  obtain SPLIT' with RESOLVE by resolve_split.
  rewrite SPLIT', <- L.app_assoc in SPLIT.
  rewrite resume_input_spec by exact SPLIT. exact SPLIT.
Qed.

Definition scan_all {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : Table Sigma) : list Sigma -> option (list (nat * list Sigma)) :=
  Scan.scan_all (scan_one data) (scan_one_split data).

#[projections(primitive)]
Record RuntimeTable : Type :=
  mk_runtime_table
  { runtime_whole : DFA.RuntimeTable
  ; runtime_boundaries : BinaryTrie.NMap.t (option (DFA.RuntimeTable * DFA.RuntimeTable))
  } as runtime.

Definition compile_boundary {Sigma : Type} (encode : Sigma -> BinNums.N) : option (DFA.Table Sigma * DFA.Table Sigma) -> option (DFA.RuntimeTable * DFA.RuntimeTable) :=
  option_map (fun data' => (DFA.compile_runtime encode (fst data'), DFA.compile_runtime encode (snd data'))).

Definition compile_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (data : Table Sigma) : RuntimeTable :=
  mk_runtime_table (DFA.compile_runtime encode data.(whole)) (BinaryTrie.NMap.indexed (L.map (compile_boundary encode) data.(boundaries))).

Definition runtime_accepting (runtime : DFA.RuntimeTable) (q : BinNums.N) : bool :=
  maybe false (fun tag => Nat.eqb tag 1) (DFA.runtime_tag runtime q).

Definition split_word_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : DFA.RuntimeTable) (runtime' : DFA.RuntimeTable) : list Sigma -> option (list Sigma * list Sigma) :=
  SplitMatch.split_word_using (DFA.runtime_next encode runtime) (runtime_accepting runtime) (DFA.runtime_next encode runtime') (runtime_accepting runtime') (N.of_nat runtime'.(DFA.runtime_start)) (N.of_nat runtime.(DFA.runtime_start)).

Definition resolve_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : RuntimeTable) (tag : nat) (cs : list Sigma) : option (list Sigma * list Sigma) :=
  match tag with
  | O => None
  | S i =>
    match BinaryTrie.NMap.lookup (N.of_nat i) runtime.(runtime_boundaries) with
    | Some None => Some (cs, [])
    | Some (Some (runtime', runtime'')) => split_word_runtime encode runtime' runtime'' cs
    | None => None
    end
  end.

Definition scan_one_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : RuntimeTable) (cs : list Sigma) : option (nat * list Sigma * list Sigma) := do
  '(tag, word, suffix) <- LGS.scan_one_runtime encode runtime.(runtime_whole) cs;
  fmap (fun result => (tag, fst result, resume_input cs (fst result) (snd result) suffix)) (resolve_runtime encode runtime tag word).

Lemma resolve_runtime_split {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : RuntimeTable) (tag : nat) (cs : list Sigma) (word : list Sigma) (context : list Sigma)
  (RESOLVE : resolve_runtime encode runtime tag cs = Some (word, context))
  : cs = word ++ context.
Proof.
  unfold resolve_runtime in RESOLVE. destruct tag as [ | i]; [discriminate | ].
  destruct (BinaryTrie.NMap.lookup (N.of_nat i) runtime.(runtime_boundaries)) as [[[runtime' runtime''] | ] | ]; [ | | discriminate].
  - unfold split_word_runtime in RESOLVE. rewrite SplitMatch.split_word_using_spec in RESOLVE.
    now destruct RESOLVE.
  - injection RESOLVE as <- <-. now rewrite L.app_nil_r.
Qed.

Lemma scan_one_runtime_split {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : RuntimeTable) (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (SCAN : scan_one_runtime encode runtime cs = Some (tag, word, suffix))
  : cs = word ++ suffix.
Proof.
  unfold scan_one_runtime in SCAN.
  destruct (LGS.scan_one_runtime encode runtime.(runtime_whole) cs) as [[[tag' word'] suffix'] | ] eqn: ONE; [ | discriminate].
  simpl in SCAN. destruct (resolve_runtime encode runtime tag' word') as [[word'' context] | ] eqn: RESOLVE; [ | discriminate].
  simpl in SCAN. injection SCAN as <- <- <-.
  obtain SPLIT with ONE by LGS.scan_from_using_split.
  obtain SPLIT' with RESOLVE by resolve_runtime_split.
  rewrite SPLIT', <- L.app_assoc in SPLIT.
  rewrite resume_input_spec by exact SPLIT. exact SPLIT.
Qed.

Definition scan_runtime {Sigma : Type} (encode : Sigma -> BinNums.N) (runtime : RuntimeTable) : list Sigma -> option (list (nat * list Sigma)) :=
  Scan.scan_all (scan_one_runtime encode runtime) (scan_one_runtime_split encode runtime).

Section RUNTIME_CORRECTNESS.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (encode : Sigma -> BinNums.N).
Hypothesis INJECTIVE : forall c : Sigma, forall c' : Sigma, encode c = encode c' -> c = c'.

Lemma compile_runtime_accepting (data : DFA.Table Sigma) (q : nat)
  : runtime_accepting (DFA.compile_runtime encode data) (N.of_nat q) = accepting data q.
Proof.
  unfold runtime_accepting, accepting.
  change (maybe false (fun tag => Nat.eqb tag 1) (DFA.runtime_output (DFA.compile_runtime encode data) q) = maybe false (fun tag => Nat.eqb tag 1) (DFA.output (DFA.table_to_dfa data) q)).
  now rewrite DFA.compile_runtime_output.
Qed.

Lemma split_word_runtime_spec (data : DFA.Table Sigma) (data' : DFA.Table Sigma) (cs : list Sigma)
  : split_word_runtime encode (DFA.compile_runtime encode data) (DFA.compile_runtime encode data') cs = split_word data data' cs.
Proof.
  unfold split_word_runtime, split_word.
  eapply SplitMatch.split_word_using_simulation with (encode := N.of_nat) (encode' := N.of_nat).
  - intros q c. eapply DFA.compile_runtime_next. exact INJECTIVE.
  - intros q. eapply compile_runtime_accepting.
  - intros q c. eapply DFA.compile_runtime_next. exact INJECTIVE.
  - intros q. eapply compile_runtime_accepting.
Qed.

Lemma resolve_runtime_spec (data : Table Sigma) (tag : nat) (cs : list Sigma)
  : resolve_runtime encode (compile_runtime encode data) tag cs = resolve data tag cs.
Proof.
  destruct tag as [ | i]; [reflexivity | ].
  unfold resolve_runtime, compile_runtime, resolve. simpl.
  rewrite BinaryTrie.NMap.lookup_indexed, L.nth_error_map.
  destruct (L.nth_error data.(boundaries) i) as [[[data' data''] | ] | ]; simpl; try reflexivity.
  eapply split_word_runtime_spec.
Qed.

Lemma scan_whole_runtime_spec (data : DFA.Table Sigma) (cs : list Sigma)
  : LGS.scan_one_runtime encode (DFA.compile_runtime encode data) cs = LGS.scan_one (DFA.table_to_dfa data) cs.
Proof.
  unfold LGS.scan_one_runtime, LGS.scan_one, LGS.scan_from.
  eapply LGS.scan_from_using_map with (encode := N.of_nat).
  - intros [ | q]; reflexivity.
  - intros q c. eapply DFA.compile_runtime_next. exact INJECTIVE.
  - intros q. eapply DFA.compile_runtime_output.
Qed.

Lemma scan_one_runtime_spec (data : Table Sigma) (cs : list Sigma)
  : scan_one_runtime encode (compile_runtime encode data) cs = scan_one data cs.
Proof.
  unfold scan_one_runtime.
  change (match LGS.scan_one_runtime encode (DFA.compile_runtime encode data.(whole)) cs with Some (tag, word, suffix) => fmap (fun result => (tag, fst result, resume_input cs (fst result) (snd result) suffix)) (resolve_runtime encode (compile_runtime encode data) tag word) | None => None end = scan_one data cs).
  rewrite scan_whole_runtime_spec. unfold scan_one.
  destruct (LGS.scan_one (DFA.table_to_dfa data.(whole)) cs) as [[[tag word] suffix] | ]; [ | reflexivity].
  now rewrite resolve_runtime_spec.
Qed.

Theorem scan_runtime_spec (data : Table Sigma) (runtime : RuntimeTable) (cs : list Sigma)
  (GENERATED : compile_runtime encode data = runtime)
  : scan_runtime encode runtime cs = scan_all data cs.
Proof.
  subst runtime. unfold scan_runtime, scan_all. eapply Scan.scan_all_ext.
  intros cs'. eapply scan_one_runtime_spec.
Qed.

End RUNTIME_CORRECTNESS.

Definition build_runtime {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (encode : Sigma -> BinNums.N) (rules : list (Rule Sigma)) : RuntimeTable :=
  compile_runtime encode (build_data alphabet rules).

Definition prepare_runtime {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (encode : Sigma -> BinNums.N) (rules : list (Rule Sigma)) : option RuntimeTable :=
  option_map (compile_runtime encode) (prepare alphabet rules).

Corollary prepare_runtime_None {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (encode : Sigma -> BinNums.N) (rules : list (Rule Sigma))
  : prepare_runtime alphabet encode rules = None <-> (exists rule, L.In rule rules /\ Re.in_regex eq [] rule.(body)).
Proof.
  unfold prepare_runtime. rewrite <- prepare_None with (alphabet := alphabet).
  destruct (prepare alphabet rules); simpl; split; congruence.
Qed.

#[local] Opaque LGS.build_data.

Variant longest_split {Sigma : Type} (rule : Rule Sigma) (cs : list Sigma) (word : list Sigma) (context : list Sigma) : Prop :=
  | longest_split_intro
    (SPLIT : cs = word ++ context)
    (BODY : Re.in_regex eq word rule.(body))
    (CONTEXT : Re.in_regex eq context (context_regex rule))
    (LONGEST : forall word', forall context', cs = word' ++ context' -> Re.in_regex eq word' rule.(body) -> Re.in_regex eq context' (context_regex rule) -> length word' <= length word).

Corollary build_accepting_fold {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (e : regex Sigma) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : accepting (LGS.build_data alphabet [e]) (L.fold_left (DFA.table_to_dfa (LGS.build_data alphabet [e])).(DFA.transition) cs (DFA.table_to_dfa (LGS.build_data alphabet [e])).(DFA.start_state)) = true <-> Re.in_regex eq cs e.
Proof.
  exact (build_accepting alphabet e cs COMPLETE).
Qed.

Lemma split_word_build_correct {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (e : regex Sigma) (e' : regex Sigma) (cs : list Sigma) (word : list Sigma) (context : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : split_word (LGS.build_data alphabet [e]) (LGS.build_data alphabet [reverse_regex e']) cs = Some (word, context) <-> longest_split (trailing e e') cs word context.
Proof.
  unfold split_word. rewrite SplitMatch.split_word_using_spec. split.
  - intros [SPLIT BODY CONTEXT LONGEST].
    rewrite build_accepting_fold in BODY by exact COMPLETE.
    rewrite build_accepting_fold, reverse_regex_spec in CONTEXT by exact COMPLETE.
    econs; try eassumption.
    intros word' context' SPLIT' BODY' CONTEXT'.
    eapply LONGEST; [exact SPLIT' | | ].
    + now rewrite build_accepting_fold by exact COMPLETE.
    + now rewrite build_accepting_fold, reverse_regex_spec by exact COMPLETE.
  - intros [SPLIT BODY CONTEXT LONGEST].
    econs; [exact SPLIT | | | ].
    + now rewrite build_accepting_fold by exact COMPLETE.
    + now rewrite build_accepting_fold, reverse_regex_spec by exact COMPLETE.
    + intros word' context' SPLIT' BODY' CONTEXT'.
      rewrite build_accepting_fold in BODY' by exact COMPLETE.
      rewrite build_accepting_fold, reverse_regex_spec in CONTEXT' by exact COMPLETE.
      eapply LONGEST; eassumption.
Qed.

Lemma split_word_build_exists {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (e : regex Sigma) (e' : regex Sigma) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  (MATCH : Re.in_regex eq cs (Re.Append e e'))
  : exists word, exists context, split_word (LGS.build_data alphabet [e]) (LGS.build_data alphabet [reverse_regex e']) cs = Some (word, context).
Proof.
  destruct (split_word (LGS.build_data alphabet [e]) (LGS.build_data alphabet [reverse_regex e']) cs) as [[word context] | ] eqn: SPLIT.
  - now exists word, context.
  - unfold split_word in SPLIT. rewrite SplitMatch.split_word_using_None in SPLIT.
    inv MATCH. exfalso. eapply SPLIT; [reflexivity | | ].
    + now rewrite build_accepting_fold by exact COMPLETE.
    + now rewrite build_accepting_fold, reverse_regex_spec by exact COMPLETE.
Qed.

Theorem resolve_correct {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (rules : list (Rule Sigma)) (rule : Rule Sigma) (i : nat) (cs : list Sigma) (word : list Sigma) (context : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  (RULE : L.nth_error rules i = Some rule)
  (MATCH : Re.in_regex eq cs (full_regex rule))
  : resolve (build_data alphabet rules) (S i) cs = Some (word, context) <-> longest_split rule cs word context.
Proof.
  unfold resolve, build_data. simpl. rewrite L.nth_error_map, RULE. simpl.
  destruct rule as [e [e' | ]]; simpl.
  - now apply split_word_build_correct.
  - split.
    + intros EQ. injection EQ as <- <-. econs.
      * now rewrite L.app_nil_r.
      * exact MATCH.
      * econs.
      * intros word' context' SPLIT BODY CONTEXT.
        assert (EMPTY : context' = []) by now inv CONTEXT.
        rewrite EMPTY, L.app_nil_r in SPLIT. subst word'. lia.
    + intros [SPLIT BODY CONTEXT LONGEST].
      assert (EMPTY : context = []) by now inv CONTEXT. subst context.
      rewrite L.app_nil_r in SPLIT. now subst cs.
Qed.

Theorem resolve_exists {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (rules : list (Rule Sigma)) (rule : Rule Sigma) (i : nat) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  (RULE : L.nth_error rules i = Some rule)
  (MATCH : Re.in_regex eq cs (full_regex rule))
  : exists word, exists context, resolve (build_data alphabet rules) (S i) cs = Some (word, context).
Proof.
  unfold resolve, build_data. simpl. rewrite L.nth_error_map, RULE. simpl.
  destruct rule as [e [e' | ]]; simpl in *.
  - now apply split_word_build_exists.
  - now exists cs, [].
Qed.

Lemma longest_split_unique {Sigma : Type} (rule : Rule Sigma) (cs : list Sigma) (word : list Sigma) (context : list Sigma) (word' : list Sigma) (context' : list Sigma)
  (SPLIT : longest_split rule cs word context)
  (SPLIT' : longest_split rule cs word' context')
  : word = word' /\ context = context'.
Proof.
  destruct SPLIT as [EQ BODY CONTEXT LONGEST].
  destruct SPLIT' as [EQ' BODY' CONTEXT' LONGEST'].
  obtain LE with EQ' BODY' CONTEXT' by LONGEST.
  obtain LE' with EQ BODY CONTEXT by LONGEST'.
  eapply L.app_eq_length_inv; [congruence | lia].
Qed.

Section REGEX_SEMANTICS.

Context {Sigma : Type} (rules : list (Rule Sigma)).

Variant maximal_munch (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) : Prop :=
  | maximal_munch_intro (i : nat) (rule : Rule Sigma) (full : list Sigma) (context : list Sigma) (suffix' : list Sigma)
    (TAG : tag = S i)
    (RULE : L.nth_error rules i = Some rule)
    (FULL : LGS.maximal_munch (L.map full_regex rules) cs tag full suffix')
    (BOUNDARY : longest_split rule full word context)
    (REST : suffix = context ++ suffix')
    (NONEMPTY : word ≠ []).

Inductive lexes : list Sigma -> list (nat * list Sigma) -> Prop :=
  | lexes_nil
    : lexes [] []
  | lexes_cons (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) (tokens : list (nat * list Sigma))
    (TOKEN : maximal_munch cs tag word suffix)
    (REST : lexes suffix tokens)
    : lexes cs ((tag, word) :: tokens).

Lemma maximal_unique (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma) (tag' : nat) (word' : list Sigma) (suffix' : list Sigma)
  (TOKEN : maximal_munch cs tag word suffix)
  (TOKEN' : maximal_munch cs tag' word' suffix')
  : tag = tag' /\ word = word' /\ suffix = suffix'.
Proof.
  destruct TOKEN as [i r full ctx tail -> RULE FULL BOUNDARY -> NE].
  destruct TOKEN' as [i' r' full' ctx' tail' -> RULE' FULL' BOUNDARY' -> NE'].
  obtain (EQ & -> & ->) with FULL FULL' by LGS.maximal_unique.
  injection EQ as ->. rewrite RULE' in RULE. injection RULE as <-.
  obtain (-> & ->) with BOUNDARY BOUNDARY' by longest_split_unique. now splits.
Qed.

Lemma token_split (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (TOKEN : maximal_munch cs tag word suffix)
  : cs = word ++ suffix /\ word ≠ [].
Proof.
  destruct TOKEN as [i r full ctx tail TAG RULE FULL BOUNDARY -> NE].
  destruct FULL as [j e TAG' EQ _ _ _ _ _]. destruct BOUNDARY as [SPLIT _ _ _].
  split; [now rewrite EQ, SPLIT, L.app_assoc | exact NE].
Qed.

Lemma lexes_consumes (cs : list Sigma) (ts : list (nat * list Sigma))
  (LEXES : lexes cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  induction LEXES as [ | cs tag word suffix ts TOKEN REST IH]; [reflexivity | ].
  obtain (-> & _) with TOKEN by token_split. simpl. now rewrite IH.
Qed.

Corollary maximal_nil (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (TOKEN : maximal_munch [] tag word suffix)
  : False.
Proof.
  destruct TOKEN as [i r full ctx tail _ _ FULL _ _ _]. exact (LGS.maximal_nil _ _ _ _ FULL).
Qed.

Lemma lexes_functional (cs : list Sigma) (ts : list (nat * list Sigma)) (ts' : list (nat * list Sigma))
  (LEXES : lexes cs ts)
  (LEXES' : lexes cs ts')
  : ts = ts'.
Proof.
  revert ts' LEXES'. induction LEXES as [ | cs tag word suffix ts TOKEN REST IH]; intros ts' LEXES'; inv LEXES'; try reflexivity.
  - contradiction (maximal_nil _ _ _ TOKEN).
  - contradiction (maximal_nil _ _ _ TOKEN).
  - obtain (-> & -> & ->) with TOKEN TOKEN0 by maximal_unique. f_equal. now apply IH.
Qed.

End REGEX_SEMANTICS.

Section CORRECTNESS.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (rules : list (Rule Sigma)).

Hypothesis COMPLETE : forall c, L.In c alphabet.
Hypothesis VALID : valid_rules rules.

Theorem scan_one_correct (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  : scan_one (build_data alphabet rules) cs = Some (tag, word, suffix) <-> maximal_munch rules cs tag word suffix.
Proof.
  pose proof (whole_prepared alphabet rules COMPLETE VALID) as PREPARED.
  split.
  - unfold scan_one. destruct (LGS.scan_one (DFA.table_to_dfa (build_data alphabet rules).(whole)) cs) as [[[tag' full] suffix'] | ] eqn: ONE; [ | discriminate].
    simpl. destruct (resolve (build_data alphabet rules) tag' full) as [[word' context] | ] eqn: RESOLVE; [ | discriminate].
    simpl. intros EQ. injection EQ as <- <- <-.
    rewrite LGS.scan_one_correct with (alphabet := alphabet) (rules := L.map full_regex rules) in ONE by assumption.
    pose proof ONE as FULL. destruct ONE as [i e TAG SPLIT NONEMPTY RULE MATCH FIRST LONGEST].
    subst tag'. rewrite L.nth_error_map in RULE.
    destruct (L.nth_error rules i) as [rule | ] eqn: RULE'; [ | discriminate].
    simpl in RULE. injection RULE as <-.
    rewrite resolve_correct in RESOLVE by eassumption.
    eapply maximal_munch_intro with (i := i) (rule := rule) (full := full) (context := context) (suffix' := suffix').
    + reflexivity.
    + exact RULE'.
    + exact FULL.
    + exact RESOLVE.
    + destruct RESOLVE as [SPLIT' _ _ _]. rewrite SPLIT', <- L.app_assoc in SPLIT.
      now eapply resume_input_spec.
    + destruct RESOLVE as [_ BODY _ _]. intros EQ. subst word'.
      eapply VALID; [eapply L.nth_error_In; exact RULE' | exact BODY].
  - intros [i rule full context suffix' TAG RULE FULL BOUNDARY REST NONEMPTY].
    assert (MATCH : Re.in_regex eq full (full_regex rule)).
    { rewrite full_regex_spec. destruct BOUNDARY as [SPLIT BODY CONTEXT LONGEST].
      now exists word, context.
    }
    assert (RESOLVE : resolve (build_data alphabet rules) (S i) full = Some (word, context)).
    { rewrite resolve_correct; eassumption. }
    pose proof FULL as FULL'. rewrite <- LGS.scan_one_correct with (alphabet := alphabet) (M := DFA.table_to_dfa (build_data alphabet rules).(whole)) in FULL' by assumption.
    unfold scan_one. rewrite FULL'. simpl. rewrite TAG, RESOLVE. simpl. subst suffix.
    destruct FULL as [i' e TAG' SPLIT _ _ _ _ _]. destruct BOUNDARY as [SPLIT' _ _ _].
    rewrite SPLIT', <- L.app_assoc in SPLIT.
    rewrite resume_input_spec by exact SPLIT. reflexivity.
Qed.

Corollary scan_one_nonempty (cs : list Sigma) (tag : nat) (word : list Sigma) (suffix : list Sigma)
  (SCAN : scan_one (build_data alphabet rules) cs = Some (tag, word, suffix))
  : word ≠ [].
Proof.
  rewrite scan_one_correct in SCAN. now destruct SCAN.
Qed.

Theorem scan_one_rejects (cs : list Sigma)
  : scan_one (build_data alphabet rules) cs = None <-> (forall tag, forall word, forall suffix, ~ maximal_munch rules cs tag word suffix).
Proof.
  split.
  - intros SCAN tag word suffix MATCH. rewrite <- scan_one_correct in MATCH. congruence.
  - intros REJECT. destruct (scan_one (build_data alphabet rules) cs) as [[[tag word] suffix] | ] eqn: SCAN; [ | reflexivity].
    exfalso. eapply REJECT with (tag := tag) (word := word) (suffix := suffix).
    now rewrite <- scan_one_correct.
Qed.

Lemma tokenizes_lexes (cs : list Sigma) (tokens : list (nat * list Sigma))
  : Scan.tokenizes (scan_one (build_data alphabet rules)) cs tokens <-> lexes rules cs tokens.
Proof.
  split.
  - intros TOKENS. induction TOKENS as [ | cs tag word suffix tokens ONE NONEMPTY REST IH].
    + econs.
    + eapply lexes_cons with (suffix := suffix); [ | exact IH]. now rewrite <- scan_one_correct.
  - intros TOKENS. induction TOKENS as [ | cs tag word suffix tokens TOKEN REST IH].
    + econs.
    + eapply Scan.tokenizes_cons with (suffix := suffix).
      * now rewrite scan_one_correct.
      * now destruct TOKEN.
      * exact IH.
Qed.

Theorem scan_all_correct (cs : list Sigma) (tokens : list (nat * list Sigma))
  : scan_all (build_data alphabet rules) cs = Some tokens <-> lexes rules cs tokens.
Proof.
  unfold scan_all. rewrite Scan.scan_all_spec. now rewrite <- tokenizes_lexes.
Qed.

Theorem scan_all_rejects (cs : list Sigma)
  : scan_all (build_data alphabet rules) cs = None <-> (forall tokens, ~ lexes rules cs tokens).
Proof.
  unfold scan_all. rewrite Scan.scan_all_rejects. now setoid_rewrite tokenizes_lexes.
Qed.

Variant next_input (cs : list Sigma) (suffix : list Sigma) : Prop :=
  | next_input_intro (tag : nat) (word : list Sigma)
    (SCAN : scan_one (build_data alphabet rules) cs = Some (tag, word, suffix)).

Theorem lexer_terminates (cs : list Sigma)
  : SN.sn next_input cs.
Proof.
  eapply SN.subrelation_sn with (R' := strict_suffix).
  - intros cs' suffix [tag word SCAN]. eapply strict_suffix_intro with (prefix := word).
    + eapply scan_one_nonempty. exact SCAN.
    + eapply scan_one_split. exact SCAN.
  - eapply SN.strict_suffix_hasSN.
Qed.

End CORRECTNESS.

Corollary scan_all_consumes {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (data : Table Sigma) (cs : list Sigma) (tokens : list (nat * list Sigma))
  (SCAN : scan_all data cs = Some tokens)
  : L.concat (L.map snd tokens) = cs.
Proof.
  eapply Scan.scan_all_consumes. exact SCAN.
Qed.

Section PREPARED.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (rules : list (Rule Sigma)) (data : Table Sigma).

Hypothesis COMPLETE : forall c, L.In c alphabet.
Hypothesis PREPARED : prepare alphabet rules = Some data.

Theorem prepared_correct (cs : list Sigma) (tokens : list (nat * list Sigma))
  : scan_all data cs = Some tokens <-> lexes rules cs tokens.
Proof.
  rewrite prepare_Some in PREPARED. destruct PREPARED as [-> VALID].
  now eapply scan_all_correct.
Qed.

Theorem prepared_rejects (cs : list Sigma)
  : scan_all data cs = None <-> (forall tokens, ~ lexes rules cs tokens).
Proof.
  rewrite prepare_Some in PREPARED. destruct PREPARED as [-> VALID].
  now eapply scan_all_rejects.
Qed.

End PREPARED.

Definition prepare_ascii : list (Rule ascii) -> option RuntimeTable :=
  prepare_runtime LGS.ascii_alphabet N_of_ascii.

Definition scan_ascii : RuntimeTable -> list ascii -> option (list (nat * list ascii)) :=
  scan_runtime N_of_ascii.

Theorem prepare_runtime_correct {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (encode : Sigma -> BinNums.N) (rules : list (Rule Sigma)) (runtime : RuntimeTable) (cs : list Sigma) (tokens : list (nat * list Sigma))
  (COMPLETE : forall c, L.In c alphabet)
  (INJECTIVE : forall c, forall c', encode c = encode c' -> c = c')
  (PREPARED : prepare_runtime alphabet encode rules = Some runtime)
  : scan_runtime encode runtime cs = Some tokens <-> lexes rules cs tokens.
Proof.
  unfold prepare_runtime in PREPARED.
  destruct (prepare alphabet rules) as [data | ] eqn: GENERATED; [ | discriminate].
  injection PREPARED as <-.
  rewrite scan_runtime_spec with (data := data); [ | exact INJECTIVE | reflexivity].
  eapply prepared_correct; eassumption.
Qed.

Theorem prepare_runtime_rejects {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (encode : Sigma -> BinNums.N) (rules : list (Rule Sigma)) (runtime : RuntimeTable) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  (INJECTIVE : forall c, forall c', encode c = encode c' -> c = c')
  (PREPARED : prepare_runtime alphabet encode rules = Some runtime)
  : scan_runtime encode runtime cs = None <-> (forall tokens, ~ lexes rules cs tokens).
Proof.
  unfold prepare_runtime in PREPARED.
  destruct (prepare alphabet rules) as [data | ] eqn: GENERATED; [ | discriminate].
  injection PREPARED as <-.
  rewrite scan_runtime_spec with (data := data); [ | exact INJECTIVE | reflexivity].
  eapply prepared_rejects; eassumption.
Qed.

Corollary prepare_ascii_correct (rules : list (Rule ascii)) (runtime : RuntimeTable) (cs : list ascii) (tokens : list (nat * list ascii))
  (PREPARED : prepare_ascii rules = Some runtime)
  : scan_ascii runtime cs = Some tokens <-> lexes rules cs tokens.
Proof.
  eapply prepare_runtime_correct; [eapply LGS.ascii_alphabet_complete | eapply LGS.ascii_encode_injective | exact PREPARED].
Qed.

Corollary prepare_ascii_rejects (rules : list (Rule ascii)) (runtime : RuntimeTable) (cs : list ascii)
  (PREPARED : prepare_ascii rules = Some runtime)
  : scan_ascii runtime cs = None <-> (forall tokens, ~ lexes rules cs tokens).
Proof.
  eapply prepare_runtime_rejects; [eapply LGS.ascii_alphabet_complete | eapply LGS.ascii_encode_injective | exact PREPARED].
Qed.

Section PLAIN_COMPATIBILITY.

Context {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (rules : list (regex Sigma)).

Lemma build_data_plain_whole
  : (build_data alphabet (L.map plain rules)).(whole) = LGS.build_data alphabet rules.
Proof.
  assert (RULES : L.map full_regex (L.map plain rules) = rules).
  { induction rules as [ | e rules' IH]; simpl; [reflexivity | now f_equal]. }
  change (LGS.build_data alphabet (L.map full_regex (L.map plain rules)) = LGS.build_data alphabet rules).
  now rewrite RULES.
Qed.

Lemma resolve_plain (i : nat) (e : regex Sigma) (cs : list Sigma)
  (RULE : L.nth_error rules i = Some e)
  : resolve (build_data alphabet (L.map plain rules)) (S i) cs = Some (cs, []).
Proof.
  unfold resolve, build_data. simpl.
  rewrite !L.nth_error_map, RULE. reflexivity.
Qed.

Hypothesis COMPLETE : forall c : Sigma, L.In c alphabet.

Theorem scan_one_plain (cs : list Sigma)
  : scan_one (build_data alphabet (L.map plain rules)) cs = LGS.scan_one (LGS.build alphabet rules) cs.
Proof.
  unfold scan_one. rewrite build_data_plain_whole.
  change (match LGS.scan_one (LGS.build alphabet rules) cs with Some (tag, word, suffix) => fmap (fun result => (tag, fst result, resume_input cs (fst result) (snd result) suffix)) (resolve (build_data alphabet (L.map plain rules)) tag word) | None => None end = LGS.scan_one (LGS.build alphabet rules) cs).
  destruct (LGS.scan_one (LGS.build alphabet rules) cs) as [[[tag word] suffix] | ] eqn: ONE; [ | reflexivity].
  assert (PARTIAL : DFA.isPartialDFA (LGS.build alphabet rules) 0) by now eapply LGS.build_isPartialDFA.
  rewrite LGS.scan_one_spec in ONE by exact PARTIAL.
  destruct ONE as [SPLIT ACCEPT LONGEST].
  destruct tag as [ | i].
  - exfalso. eapply LGS.build_rejects_zero with (cs := word); [exact COMPLETE | ].
    rewrite DFA.partial_accepts_output with (failure := 0) by exact PARTIAL. exact ACCEPT.
  - rewrite LGS.build_output in ACCEPT by exact COMPLETE.
    destruct ACCEPT as ((e & RULE & MATCH) & FIRST).
    rewrite resolve_plain with (e := e) by exact RULE. reflexivity.
Qed.

Theorem scan_all_plain (cs : list Sigma)
  : scan_all (build_data alphabet (L.map plain rules)) cs = LGS.scan_all (LGS.build alphabet rules) cs.
Proof.
  pose proof (SN.strict_suffix_hasSN cs) as NORMAL.
  induction NORMAL as [cs MORE IH].
  unfold scan_all at 1. rewrite Scan.scan_all_unfold, LGS.scan_all_unfold.
  destruct cs as [ | c cs]; [reflexivity | ].
  rewrite scan_one_plain.
  destruct (LGS.scan_one (LGS.build alphabet rules) (c :: cs)) as [[[tag word] suffix] | ] eqn: ONE; [ | reflexivity].
  destruct word as [ | c' word]; [reflexivity | ].
  rewrite <- IH; [reflexivity | ].
  eapply LGS.scan_one_strict_suffix. exact ONE.
Qed.

End PLAIN_COMPATIBILITY.

Theorem scan_one_rejects_matches {Sigma : Type} {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma) (rules : list (Rule Sigma)) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  (VALID : valid_rules rules)
  : scan_one (build_data alphabet rules) cs = None <-> (forall rule, forall word, forall context, forall suffix, L.In rule rules -> cs = word ++ context ++ suffix -> Re.in_regex eq word rule.(body) -> Re.in_regex eq context (context_regex rule) -> False).
Proof.
  pose proof (whole_prepared alphabet rules COMPLETE VALID) as PREPARED.
  assert (WHOLE_REJECT : scan_one (build_data alphabet rules) cs = None <-> LGS.scan_one (DFA.table_to_dfa (build_data alphabet rules).(whole)) cs = None).
  { unfold scan_one. destruct (LGS.scan_one (DFA.table_to_dfa (build_data alphabet rules).(whole)) cs) as [[[tag full] suffix] | ] eqn: ONE; [ | reflexivity].
    simpl.
    rewrite LGS.scan_one_correct with (alphabet := alphabet) (rules := L.map full_regex rules) in ONE by assumption.
    destruct ONE as [i e TAG SPLIT NONEMPTY RULE MATCH FIRST LONGEST].
    subst tag. rewrite L.nth_error_map in RULE.
    destruct (L.nth_error rules i) as [rule | ] eqn: RULE'; [ | discriminate].
    simpl in RULE. injection RULE as <-.
    obtain (word & context & RESOLVE) with COMPLETE RULE' MATCH by resolve_exists.
    rewrite RESOLVE. simpl. split; discriminate.
  }
  rewrite WHOLE_REJECT, LGS.scan_one_rejects with (alphabet := alphabet) (rules := L.map full_regex rules) by assumption.
  split.
  - intros REJECT rule word context suffix IN SPLIT BODY CONTEXT.
    eapply REJECT with (word := word ++ context) (suffix := suffix) (e := full_regex rule).
    + now rewrite <- L.app_assoc.
    + now apply L.in_map.
    + rewrite full_regex_spec. now exists word, context.
  - intros REJECT full suffix e SPLIT IN MATCH.
    rewrite L.in_map_iff in IN. destruct IN as (rule & <- & IN).
    rewrite full_regex_spec in MATCH. destruct MATCH as (word & context & -> & BODY & CONTEXT).
    eapply REJECT with (rule := rule) (word := word) (context := context) (suffix := suffix); try eassumption.
    now rewrite L.app_assoc.
Qed.

End LGS2.
