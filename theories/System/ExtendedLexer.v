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
Require Import PnV.System.FrontendBackend.

Import ListNotations.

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

Lemma in_char (c : Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (Re.Char c) <-> cs = [c].
Proof.
  split; intros IN.
  - inv IN. simpl in *. congruence.
  - subst cs. now econs.
Qed.

Lemma in_star (e : regex Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (Re.Star e) <-> exists xss, cs = L.concat xss /\ L.Forall (fun xs => Re.in_regex eq xs e) xss.
Proof.
  split.
  - intros IN. remember (Re.Star e) as e' eqn: EQ. induction IN; inv EQ.
    + exists []. split; [reflexivity | econs].
    + obtain (xss & -> & ALL) with * by IHIN0. exists (s1 :: xss). split; [reflexivity | now econs].
  - intros (xss & -> & ALL). induction ALL; simpl; now econs.
Qed.

Definition chars (xs : list Sigma) : regex Sigma :=
  L.fold_right Re.Union Re.Null (L.map Re.Char xs).

Lemma chars_spec (xs : list Sigma) (cs : list Sigma)
  : Re.in_regex eq cs (chars xs) <-> exists c, cs = [c] /\ L.In c xs.
Proof.
  induction xs as [ | c xs IH].
  - rewrite in_regex_null. split; [contradiction | intros (c & _ & [])].
  - change (Re.in_regex eq cs (Re.Union (Re.Char c) (chars xs)) <-> exists c', cs = [c'] /\ L.In c' (c :: xs)).
    rewrite in_regex_union, in_char, IH. split.
    + intros [-> | (c' & -> & IN)].
      * exists c. now split; [ | left].
      * exists c'. now split; [ | right].
    + intros (c' & -> & [-> | IN]); [now left | ]. right. now exists c'.
Qed.

End LANGUAGE.

Section BOOLEAN_OPERATIONS.

Context {Sigma : Type}.

Definition test (M : DFA.t nat Sigma) (q : nat) : bool :=
  match DFA.output M q with Some 1 => true | _ => false end.

Lemma test_spec (M : DFA.t nat Sigma) (cs : list Sigma)
  (TOTAL : DFA.isTotalDFA M)
  : test M (DFA.run M cs M.(DFA.start_state)) = true <-> DFA.accepts M cs 1.
Proof.
  rewrite DFA.accepts_output by exact TOTAL. unfold test.
  destruct (DFA.output M (DFA.run M cs M.(DFA.start_state))) as [[ | [ | tag]] | ]; intuition congruence.
Qed.

(** Compile a Boolean combination by tabulating the predicate on pairs.
    All states, including the sink, participate in the truth table. *)
Definition product (op : bool -> bool -> bool) (M : DFA.t nat Sigma) (M' : DFA.t nat Sigma) : DFA.t (nat * nat) Sigma :=
  let qs := L.list_prod M.(DFA.states) M'.(DFA.states) in
  let finals := L.filter (fun p => op (test M (fst p)) (test M' (snd p))) qs in
  DFA.mk (pair_hasEqdec nat_hasEqDec nat_hasEqDec) qs (M.(DFA.start_state), M'.(DFA.start_state)) (fun p => fun c => (M.(DFA.transition) (fst p) c, M'.(DFA.transition) (snd p) c)) (L.map (fun p => (p, 1)) finals).

Lemma product_total (op : bool -> bool -> bool) (M : DFA.t nat Sigma) (M' : DFA.t nat Sigma)
  (TOTAL : DFA.isTotalDFA M)
  (TOTAL' : DFA.isTotalDFA M')
  : DFA.isTotalDFA (product op M M').
Proof.
  destruct TOTAL as [START STEP _ _], TOTAL' as [START' STEP' _ _]. econs; simpl.
  - now apply L.in_prod.
  - intros (q & q') c IN. rewrite L.in_prod_iff in IN. simpl. apply L.in_prod; [now apply STEP | now apply STEP'].
  - intros p tag IN. rewrite L.in_map_iff in IN. destruct IN as (p' & EQ & IN). inv EQ.
    rewrite L.filter_In in IN. tauto.
  - intros p tag tag' IN IN'. rewrite L.in_map_iff in IN, IN'.
    destruct IN as (q & EQ & _), IN' as (q' & EQ' & _). congruence.
Qed.

Corollary product_run (op : bool -> bool -> bool) (M : DFA.t nat Sigma) (M' : DFA.t nat Sigma) (cs : list Sigma) (q : nat) (q' : nat)
  : DFA.run (product op M M') cs (q, q') = (DFA.run M cs q, DFA.run M' cs q').
Proof.
  revert q q'. induction cs as [ | c cs IH]; intros q q'; [reflexivity | ]. apply IH.
Qed.

Lemma product_spec (op : bool -> bool -> bool) (M : DFA.t nat Sigma) (M' : DFA.t nat Sigma) (cs : list Sigma)
  (TOTAL : DFA.isTotalDFA M)
  (TOTAL' : DFA.isTotalDFA M')
  : DFA.accepts (product op M M') cs 1 <-> op (test M (DFA.run M cs M.(DFA.start_state))) (test M' (DFA.run M' cs M'.(DFA.start_state))) = true.
Proof.
  split.
  - intros [p PATH FINAL]. rewrite DFA.reaches_run in PATH. subst p. simpl in FINAL.
    rewrite L.in_map_iff in FINAL. destruct FINAL as (p & EQ & IN). injection EQ as EQ.
    rewrite product_run in EQ. subst p. rewrite L.filter_In in IN. exact (proj2 IN).
  - intros YES. exists (DFA.run M cs M.(DFA.start_state), DFA.run M' cs M'.(DFA.start_state)).
    + rewrite DFA.reaches_run. apply product_run.
    + simpl. rewrite L.in_map_iff. eexists. split; [reflexivity | ]. rewrite L.filter_In. split; [ | exact YES].
      apply L.in_prod; apply DFA.run_closed; try assumption; [now destruct TOTAL | now destruct TOTAL'].
Qed.

Context {Sigma_hasEqDec : hasEqDec Sigma} (alphabet : list Sigma).

Definition combine (op : bool -> bool -> bool) (e : regex Sigma) (e' : regex Sigma) : regex Sigma :=
  DFA.to_regex (product op (DFA.regex_dfa e) (DFA.regex_dfa e')) alphabet 1.

Definition acceptsb (e : regex Sigma) (cs : list Sigma) : bool :=
  let M := DFA.regex_dfa e in
  test M (DFA.run M cs M.(DFA.start_state)).

Corollary acceptsb_spec (e : regex Sigma) (cs : list Sigma)
  : acceptsb e cs = true <-> Re.in_regex eq cs e.
Proof.
  unfold acceptsb. rewrite test_spec by apply DFA.regex_dfa_isTotalDFA. apply DFA.regex_dfa_accepts.
Qed.

Lemma combine_spec (op : bool -> bool -> bool) (e : regex Sigma) (e' : regex Sigma) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : Re.in_regex eq cs (combine op e e') <-> op (acceptsb e cs) (acceptsb e' cs) = true.
Proof.
  unfold combine. pose proof (DFA.regex_dfa_isTotalDFA e) as TOTAL.
  pose proof (DFA.regex_dfa_isTotalDFA e') as TOTAL'.
  rewrite DFA.to_regex_total; [now apply product_spec | now apply product_total | exact COMPLETE].
Qed.

Fixpoint to_regex (e : t Sigma) {struct e} : regex Sigma :=
  match e with
  | Null => Re.Null
  | Empty => Re.Empty
  | Char c => Re.Char c
  | Union e' e'' => Re.Union (to_regex e') (to_regex e'')
  | Append e' e'' => Re.Append (to_regex e') (to_regex e'')
  | Star e' => Re.Star (to_regex e')
  | Class p => chars (L.filter p alphabet)
  | And e' e'' => combine andb (to_regex e') (to_regex e'')
  | Not e' => combine (fun b => fun _ => negb b) (to_regex e') Re.Null
  end.

Theorem compile_correct (e : t Sigma) (cs : list Sigma)
  (COMPLETE : forall c, L.In c alphabet)
  : Re.in_regex eq cs (to_regex e) <-> matches e cs.
Proof.
  revert cs. induction e; intros cs; simpl to_regex; simpl matches.
  - apply in_regex_null.
  - apply in_regex_empty.
  - apply in_char.
  - now rewrite in_regex_union, IHe1, IHe2.
  - rewrite in_regex_append. now setoid_rewrite IHe1; setoid_rewrite IHe2.
  - rewrite in_star. setoid_rewrite L.Forall_forall. now setoid_rewrite IHe.
  - rewrite chars_spec. setoid_rewrite L.filter_In. split.
    + intros (c & -> & _ & OK). now exists c.
    + intros (c & -> & OK). exists c. splits; [reflexivity | apply COMPLETE | exact OK].
  - rewrite combine_spec by exact COMPLETE. now rewrite Bool.andb_true_iff, !acceptsb_spec, IHe1, IHe2.
  - rewrite combine_spec by exact COMPLETE. rewrite <- IHe, <- acceptsb_spec.
    destruct (acceptsb (to_regex e) cs); intuition discriminate.
Qed.

End BOOLEAN_OPERATIONS.

End XRe.

Module ModalLexer.

Import DoNotations.
#[local] Open Scope monad_scope.

Variant action : Set :=
  | Stay
  | Switch (m : nat)
  | Push (m : nat)
  | Pop.

Definition initial_mode : nat :=
  0.

Definition enter (m : nat) (stack : list nat) (a : action) : option (list nat) :=
  match a with
  | Stay => Some (m :: stack)
  | Switch m' => Some (m' :: stack)
  | Push m' => Some (m' :: m :: stack)
  | Pop => if L.null stack then None else Some stack
  end.

Definition ruleset : Type :=
  list (regex ascii * action).

Definition ModalRules : Type :=
  list ruleset.

Definition table : Type :=
  (DFA.t nat ascii * list action)%type.

Definition ModalRuntime : Type :=
  list table.

Definition prepare_mode (rules : ruleset) : option table :=
  fmap (fun M => (M, L.map snd rules)) (LGS.prepare LGS.ascii_alphabet (L.map fst rules)).

Definition modal_prepare : ModalRules -> option ModalRuntime :=
  traverse prepare_mode.

Corollary scan_one_ascii_spec (rs : ruleset) (M : DFA.t nat ascii) (cs : list ascii) (tag : nat) (word : list ascii) (suffix : list ascii)
  (TABLE : LGS.prepare LGS.ascii_alphabet (L.map fst rs) = Some M)
  : LGS.scan_one M cs = Some (tag, word, suffix) <-> LGS.maximal_munch (L.map fst rs) cs tag word suffix.
Proof.
  exact (LGS.scan_one_correct LGS.ascii_alphabet (L.map fst rs) M LGS.ascii_alphabet_complete TABLE cs tag word suffix).
Qed.

#[local] Opaque LGS.prepare LGS.scan_one.

Lemma prepared_lookup (rules : ModalRules) (r : ModalRuntime) (m : nat)
  (PREPARED : modal_prepare rules = Some r)
  : L.nth_error r m = bind (L.nth_error rules m) prepare_mode /\ (forall rs, L.nth_error rules m = Some rs -> exists M, LGS.prepare LGS.ascii_alphabet (L.map fst rs) = Some M).
Proof.
  revert m r PREPARED. unfold modal_prepare. induction rules as [ | rs rules IH]; intros m r PREPARED.
  - inv PREPARED. destruct m; simpl; split; [reflexivity | discriminate | reflexivity | discriminate].
  - simpl in PREPARED. unfold prepare_mode at 2 in PREPARED.
    destruct (LGS.prepare LGS.ascii_alphabet (L.map fst rs)) as [M | ] eqn: TABLE; [ | discriminate].
    destruct (traverse prepare_mode rules) as [r' | ] eqn: REST; [ | discriminate].
    inv PREPARED. destruct m as [ | m]; simpl.
    + split.
      * unfold prepare_mode. now rewrite TABLE.
      * intros rs' EQ. inv EQ. now exists M.
    + now apply IH.
Qed.

(** A mode is an index in a finite list. An invalid index fails on
    lookup, even at EOF. The current mode is the top of the stack. *)
Definition modal_one (r : ModalRuntime) (m : nat) (stack : list nat) (cs : list ascii) : option (nat * list ascii * list ascii * list nat) := do
  '(M, actions) <- L.nth_error r m;
  '(tag, word, suffix) <- LGS.scan_one M cs;
  match tag with
  | 0 => None
  | S i => do
    'a <- L.nth_error actions i;
    'stack' <- enter m stack a;
    ret (tag, word, suffix, stack')
  end.

Variant modal_step (rules : ModalRules) (m : nat) (stack : list nat) (cs : list ascii) (tag : nat) (word : list ascii) (suffix : list ascii) (stack' : list nat) : Prop :=
  | modal_step_intro (rs : ruleset) (i : nat) (a : action)
    (LOOKUP : L.nth_error rules m = Some rs)
    (TOKEN : LGS.maximal_munch (L.map fst rs) cs tag word suffix)
    (TAG : tag = S i)
    (ACTION : L.nth_error (L.map snd rs) i = Some a)
    (NEXT : enter m stack a = Some stack')
    : modal_step rules m stack cs tag word suffix stack'.

Lemma modal_one_correct (rules : ModalRules) (r : ModalRuntime) (m : nat) (stack : list nat) (cs : list ascii) (tag : nat) (word : list ascii) (suffix : list ascii) (stack' : list nat)
  (PREPARED : modal_prepare rules = Some r)
  : modal_one r m stack cs = Some (tag, word, suffix, stack') <-> modal_step rules m stack cs tag word suffix stack'.
Proof.
  pose proof (prepared_lookup rules r m PREPARED) as (LOOK & TABLES).
  unfold modal_one. rewrite LOOK. split.
  - intros ONE. destruct (L.nth_error rules m) as [rs | ] eqn: LOOKUP; [ | discriminate].
    pose proof (TABLES rs eq_refl) as (M & TABLE). simpl in ONE.
    unfold prepare_mode in ONE. rewrite TABLE in ONE. simpl in ONE.
    destruct (LGS.scan_one M cs) as [[[[ | i] xs] ys] | ] eqn: SCAN; try discriminate. simpl in ONE.
    destruct (L.nth_error (L.map snd rs) i) as [a | ] eqn: ACTION; [ | discriminate]. simpl in ONE.
    destruct (enter m stack a) as [modes | ] eqn: NEXT; [ | discriminate].
    inv ONE. eapply modal_step_intro with (i := i) (a := a) (rs := rs); try assumption; [ | reflexivity].
    rewrite <- scan_one_ascii_spec with (TABLE := TABLE). exact SCAN.
  - intros [rs i a LOOKUP TOKEN -> ACTION NEXT]. obtain (M & TABLE) with LOOKUP by TABLES.
    rewrite <- scan_one_ascii_spec with (TABLE := TABLE) in TOKEN.
    rewrite LOOKUP. simpl. unfold prepare_mode. rewrite TABLE. simpl. rewrite TOKEN. simpl.
    rewrite ACTION. simpl. now rewrite NEXT.
Qed.

Lemma modal_one_progress (r : ModalRuntime) (m : nat) (stack : list nat) (cs : list ascii) (tag : nat) (c : ascii) (word : list ascii) (suffix : list ascii) (stack' : list nat)
  (ONE : modal_one r m stack cs = Some (tag, c :: word, suffix, stack'))
  : strict_suffix cs suffix.
Proof.
  unfold modal_one in ONE.
  destruct (L.nth_error r m) as [[M actions] | ]; [ | discriminate]. simpl in ONE.
  destruct (LGS.scan_one M cs) as [[[[ | i] xs] ys] | ] eqn: SCAN; try discriminate. simpl in ONE.
  destruct (L.nth_error actions i) as [a | ]; [ | discriminate]. simpl in ONE.
  destruct (enter m stack a) as [modes | ]; [ | discriminate].
  inv ONE. now apply LGS.scan_one_strict_suffix with (SCAN := SCAN).
Qed.

Section SCAN.

Context (r : ModalRuntime).

Fixpoint modal_go (modes : list nat) (cs : list ascii) (H_SN : SN.sn strict_suffix cs) {struct H_SN} : option (list (nat * list ascii)) :=
  match modes with
  | [] => None
  | m :: stack =>
    if L.null cs then
      if L.null stack then fmap (fun _ => []) (L.nth_error r m) else None
    else
      match B.Some_dec (modal_one r m stack cs) with
      | inl (@exist _ _ (tag, c :: word, suffix, modes') ONE) => fmap (fun ts : list (nat * list ascii) => (tag, c :: word) :: ts) (modal_go modes' suffix (SN.sn_inv cs H_SN suffix (modal_one_progress r m stack cs tag c word suffix modes' ONE)))
      | _ => None
      end
  end.

Definition modal_scan (cs : list ascii) : option (list (nat * list ascii)) :=
  modal_go [initial_mode] cs (SN.strict_suffix_hasSN cs).

End SCAN.

Inductive lexes_modal (rules : ModalRules) : list nat -> list ascii -> list (nat * list ascii) -> Prop :=
  | modal_done (m : nat) (rs : ruleset)
    (LOOKUP : L.nth_error rules m = Some rs)
    : lexes_modal rules [m] [] []
  | modal_token (m : nat) (stack : list nat) (cs : list ascii) (tag : nat) (word : list ascii) (suffix : list ascii) (modes : list nat) (ts : list (nat * list ascii))
    (STEP : modal_step rules m stack cs tag word suffix modes)
    (REST : lexes_modal rules modes suffix ts)
    : lexes_modal rules (m :: stack) cs ((tag, word) :: ts).

Section CORRECTNESS.

Context (rules : ModalRules) (r : ModalRuntime).
Context (PREPARED : modal_prepare rules = Some r).

Lemma modal_go_sound (modes : list nat) (cs : list ascii) (H_SN : SN.sn strict_suffix cs) (ts : list (nat * list ascii))
  (SCAN : modal_go r modes cs H_SN = Some ts)
  : lexes_modal rules modes cs ts.
Proof.
  revert modes cs H_SN ts SCAN. fix IH 3. intros modes cs [MORE] ts SCAN. destruct modes as [ | m stack]; [discriminate | ].
  destruct cs as [ | c cs].
  - destruct stack; [ | discriminate]. simpl in SCAN.
    pose proof (prepared_lookup rules r m PREPARED) as (LOOK & _).
    rewrite LOOK in SCAN. destruct (L.nth_error rules m) as [rs | ] eqn: LOOKUP; [ | discriminate].
    simpl in SCAN. destruct (prepare_mode rs); [ | discriminate]. inv SCAN. now apply modal_done with (rs := rs).
  - cbn [modal_go SN.sn_inv L.null] in SCAN.
    destruct (B.Some_dec (modal_one r m stack (c :: cs))) as [[[[[tag word] suffix] modes'] ONE] | NONE]; [ | discriminate].
    destruct word as [ | c' word]; [discriminate | ].
    set (LT := modal_one_progress r m stack (c :: cs) tag c' word suffix modes' ONE) in SCAN.
    destruct (modal_go r modes' suffix (MORE suffix LT)) as [tokens | ] eqn: REST; [ | discriminate].
    injection SCAN as <-. apply modal_token with (suffix := suffix) (modes := modes').
    + rewrite <- modal_one_correct with (PREPARED := PREPARED). exact ONE.
    + exact (IH modes' suffix (MORE suffix LT) tokens REST).
Qed.

Lemma modal_go_complete (modes : list nat) (cs : list ascii) (H_SN : SN.sn strict_suffix cs) (ts : list (nat * list ascii))
  (LEX : lexes_modal rules modes cs ts)
  : modal_go r modes cs H_SN = Some ts.
Proof.
  revert H_SN. induction LEX; intros [MORE].
  - pose proof (prepared_lookup rules r m PREPARED) as (LOOK & TABLES). obtain (M & TABLE) with LOOKUP by TABLES.
    simpl. rewrite LOOK, LOOKUP. simpl. unfold prepare_mode. now rewrite TABLE.
  - assert (NE : word ≠ [] /\ cs = word ++ suffix).
    { destruct STEP as [rs i a _ TOKEN _ _ _]. destruct TOKEN. now split. }
    destruct NE as (NE & ->). destruct word as [ | c word]; [contradiction | ].
    rewrite <- modal_one_correct with (PREPARED := PREPARED) in STEP. simpl app in *.
    cbn [modal_go SN.sn_inv L.null].
    destruct (B.Some_dec (modal_one r m stack (c :: word ++ suffix))) as [[[[[tag' word'] suffix'] modes'] ONE] | NONE].
    + rewrite ONE in STEP. injection STEP as -> -> -> ->. simpl. now rewrite IHLEX.
    + unfold B.Prop_to_Set in NONE. congruence.
Qed.

Corollary modal_scan_correct (cs : list ascii) (ts : list (nat * list ascii))
  : modal_scan r cs = Some ts <-> lexes_modal rules [initial_mode] cs ts.
Proof.
  unfold modal_scan. split; [apply modal_go_sound | apply modal_go_complete].
Qed.

Corollary modal_scan_rejects (cs : list ascii)
  : modal_scan r cs = None <-> forall ts, ~ lexes_modal rules [initial_mode] cs ts.
Proof.
  setoid_rewrite <- modal_scan_correct. destruct (modal_scan r cs) as [ts | ].
  - split; [discriminate | ]. intros H. exfalso. now apply H with (ts := ts).
  - split; [discriminate | reflexivity].
Qed.

End CORRECTNESS.

Lemma modal_consumes (rules : ModalRules) (modes : list nat) (cs : list ascii) (ts : list (nat * list ascii))
  (LEX : lexes_modal rules modes cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  induction LEX; [reflexivity | ]. destruct STEP as [rs i a _ TOKEN _ _ _].
  destruct TOKEN. simpl. now rewrite IHLEX.
Qed.

End ModalLexer.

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
  : utf8_decode bs = Some cps <-> L.Forall scalar_value cps /\ utf8_encode cps = bs.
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
  : Re.in_regex eq bs (byte_interval base lo hi) <-> exists c, lo <= c <= hi /\ bs = [ascii_of_N (base + c)].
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
  (PREFIX : forall xs, Re.in_regex eq xs e <-> exists c, q <= c <= q' /\ xs = digits lead n c)
  : Re.in_regex eq bs (Re.Append e (byte_interval 128 lo hi)) <-> exists c, q <= c / 64 <= q' /\ lo <= c mod 64 <= hi /\ bs = digits lead (S n) c.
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
  : Re.in_regex eq bs (digits_range n lo hi) <-> exists c, lo <= c <= hi /\ bs = digits lead n c.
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
      assert (MIDDLE : forall xs, Re.in_regex eq xs (digits_range n (lo / 64 + 1) (hi / 64 - 1)) <-> exists c, lo / 64 + 1 <= c <= hi / 64 - 1 /\ xs = digits lead n c).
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
  : Re.in_regex eq bs (segment lead n a b lo hi) <-> exists c, lo <= c <= hi /\ a <= c <= b /\ bs = encode_scalar c.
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
  : Re.in_regex eq bs (range lo hi) <-> exists c, scalar c /\ lo <= c <= hi /\ bs = encode_scalar c.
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
  : Re.in_regex eq bs (utf8_range lo hi) <-> exists c, scalar_value c /\ (lo <= c <= hi)%nat /\ bs = utf8_encode [c].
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
  (SPEC : forall xs, Re.in_regex eq xs (compile e) <-> exists cps, matches e cps /\ xs = utf8_encode cps)
  : Re.in_regex eq bs (Re.Star (compile e)) <-> exists cps, matches (Star e) cps /\ bs = utf8_encode cps.
Proof.
  rewrite XRe.in_star. split.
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
  : Re.in_regex eq bs (compile e) <-> exists cps, matches e cps /\ bs = utf8_encode cps.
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

(** The Boolean and code-point languages share the verified byte scanner. *)
Module Type ToByteRegex.

Parameter Rule : Type.
Parameter compile : Rule -> regex ascii.

End ToByteRegex.

Module RegexBackend (Rules : ToByteRegex) <: LexerBackend.

#[local] Opaque PlainBackend.prepare PlainBackend.scan PlainBackend.lexes.

Definition Rule : Type :=
  Rules.Rule.

Definition Runtime : Type :=
  PlainBackend.Runtime.

Definition prepare (rules : list Rule) : option Runtime :=
  PlainBackend.prepare (L.map Rules.compile rules).

Definition scan : Runtime -> list ascii -> option (list (nat * list ascii)) :=
  PlainBackend.scan.

Definition lexes (rules : list Rule) : list ascii -> list (nat * list ascii) -> Prop :=
  PlainBackend.lexes (L.map Rules.compile rules).

Corollary scan_correct (rules : list Rule) (r : Runtime) (cs : list ascii) (ts : list (nat * list ascii))
  (PREPARED : prepare rules = Some r)
  : scan r cs = Some ts <-> lexes rules cs ts.
Proof.
  exact (PlainBackend.scan_correct (L.map Rules.compile rules) r cs ts PREPARED).
Qed.

Corollary scan_rejects (rules : list Rule) (r : Runtime) (cs : list ascii)
  (PREPARED : prepare rules = Some r)
  : scan r cs = None <-> forall ts, ~ lexes rules cs ts.
Proof.
  exact (PlainBackend.scan_rejects (L.map Rules.compile rules) r cs PREPARED).
Qed.

Corollary lexes_consumes (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  exact (PlainBackend.lexes_consumes (L.map Rules.compile rules) cs ts LEXES).
Qed.

Corollary lexes_functional (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii)) (ts' : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  (LEXES' : lexes rules cs ts')
  : ts = ts'.
Proof.
  exact (PlainBackend.lexes_functional (L.map Rules.compile rules) cs ts ts' LEXES LEXES').
Qed.

End RegexBackend.

Module ExtendedRules <: ToByteRegex.

Definition Rule : Type :=
  XRe.t ascii.

Definition compile : Rule -> regex ascii :=
  XRe.to_regex LGS.ascii_alphabet.

End ExtendedRules.

Module UnicodeRules <: ToByteRegex.

Definition Rule : Type :=
  URe.t.

Definition compile : Rule -> regex ascii :=
  URe.compile.

End UnicodeRules.

Module ExtendedBackend := RegexBackend ExtendedRules.
Module UnicodeBackend := RegexBackend UnicodeRules.

Module ModalBackend <: LexerBackend.

Import ModalLexer.

#[local] Opaque modal_prepare modal_scan.

Definition Rule : Type :=
  ruleset.

Definition Runtime : Type :=
  ModalRuntime.

Definition prepare : list Rule -> option Runtime :=
  modal_prepare.

Definition scan : Runtime -> list ascii -> option (list (nat * list ascii)) :=
  modal_scan.

Definition lexes (rules : list Rule) : list ascii -> list (nat * list ascii) -> Prop :=
  lexes_modal rules [initial_mode].

Corollary scan_correct (rules : list Rule) (r : Runtime) (cs : list ascii) (ts : list (nat * list ascii))
  (PREPARED : prepare rules = Some r)
  : scan r cs = Some ts <-> lexes rules cs ts.
Proof.
  exact (modal_scan_correct rules r PREPARED cs ts).
Qed.

Corollary scan_rejects (rules : list Rule) (r : Runtime) (cs : list ascii)
  (PREPARED : prepare rules = Some r)
  : scan r cs = None <-> forall ts, ~ lexes rules cs ts.
Proof.
  exact (modal_scan_rejects rules r PREPARED cs).
Qed.

Corollary lexes_consumes (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  : L.concat (L.map snd ts) = cs.
Proof.
  exact (modal_consumes rules [initial_mode] cs ts LEXES).
Qed.

Lemma unique (rules : ModalRules) (modes : list nat) (cs : list ascii) (ts : list (nat * list ascii)) (ts' : list (nat * list ascii))
  (LEXES : lexes_modal rules modes cs ts)
  (LEXES' : lexes_modal rules modes cs ts')
  : ts = ts'.
Proof.
  revert ts' LEXES'. induction LEXES; intros ts' LEXES'; inv LEXES'; try reflexivity.
  - destruct STEP as [rs' i a _ TOKEN _ _ _]. contradiction (PlainBackend.maximal_nil _ _ _ _ TOKEN).
  - destruct STEP as [rs' i a _ TOKEN _ _ _]. contradiction (PlainBackend.maximal_nil _ _ _ _ TOKEN).
  - destruct STEP as [rs i a LOOK TOKEN TAG ACTION NEXT], STEP0 as [rs' i' a' LOOK' TOKEN' TAG' ACTION' NEXT'].
    rewrite LOOK in LOOK'. injection LOOK' as <-.
    obtain (EQ & -> & ->) with TOKEN TOKEN' by PlainBackend.maximal_unique.
    assert (SAME : i = i') by congruence. subst i'. rewrite ACTION in ACTION'. injection ACTION' as <-.
    rewrite NEXT in NEXT'. injection NEXT' as <-. rewrite EQ. f_equal. now apply IHLEXES.
Qed.

Corollary lexes_functional (rules : list Rule) (cs : list ascii) (ts : list (nat * list ascii)) (ts' : list (nat * list ascii))
  (LEXES : lexes rules cs ts)
  (LEXES' : lexes rules cs ts')
  : ts = ts'.
Proof.
  exact (unique rules [initial_mode] cs ts ts' LEXES LEXES').
Qed.

End ModalBackend.
