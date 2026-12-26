Require Import Stdlib.Strings.Ascii.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Control.Regex.
Require Import PnV.Data.Automata.
Require Import PnV.System.LGS.
Require Import PnV.System.Scan.
Require Export PnV.System.UTF8.
Require Import PnV.System.VerifiedFrontend.

Import ListNotations.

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

Definition finish (r : ModalRuntime) (modes : list nat) : bool :=
  match modes with
  | [m] => maybe false (fun _ => true) (L.nth_error r m)
  | _ => false
  end.

Definition step (r : ModalRuntime) (modes : list nat) : list ascii -> option (nat * list ascii * list ascii * list nat) :=
  match modes with
  | [] => fun _ => None
  | m :: stack => modal_one r m stack
  end.

Lemma step_progress (r : ModalRuntime) (modes : list nat) (cs : list ascii) (tag : nat) (c : ascii) (word : list ascii) (suffix : list ascii) (modes' : list nat)
  (ONE : step r modes cs = Some (tag, c :: word, suffix, modes'))
  : strict_suffix cs suffix.
Proof.
  destruct modes as [ | m stack]; [discriminate | ].
  exact (modal_one_progress r m stack cs tag c word suffix modes' ONE).
Qed.

Definition modal_go (r : ModalRuntime) : list nat -> list ascii -> option (list (nat * list ascii)) :=
  Scan.scan_state (finish r) (step r) (step_progress r).

Definition modal_scan (r : ModalRuntime) : list ascii -> option (list (nat * list ascii)) :=
  modal_go r [initial_mode].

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

Lemma modal_go_sound (modes : list nat) (cs : list ascii) (ts : list (nat * list ascii))
  (SCAN : modal_go r modes cs = Some ts)
  : lexes_modal rules modes cs ts.
Proof.
  pose proof (SN.strict_suffix_hasSN cs) as NORMAL. revert modes ts SCAN.
  induction NORMAL as [cs MORE IH]; intros modes ts SCAN.
  unfold modal_go in SCAN. rewrite Scan.scan_state_unfold in SCAN.
  destruct cs as [ | c cs].
  - destruct modes as [ | m [ | m' stack]]; try discriminate.
    cbn [finish L.null] in SCAN. pose proof (prepared_lookup rules r m PREPARED) as (LOOK & _).
    rewrite LOOK in SCAN. destruct (L.nth_error rules m) as [rs | ] eqn: LOOKUP; [ | discriminate].
    simpl in SCAN. destruct (prepare_mode rs); [ | discriminate]. inv SCAN. now apply modal_done with (rs := rs).
  - destruct modes as [ | m stack]; [discriminate | ]. cbn [step L.null] in SCAN.
    destruct (modal_one r m stack (c :: cs)) as [[[[tag word] suffix] modes'] | ] eqn: ONE; [ | discriminate].
    destruct word as [ | c' word]; [discriminate | ]. fold (modal_go r) in SCAN.
    destruct (modal_go r modes' suffix) as [tokens | ] eqn: REST; [ | discriminate].
    injection SCAN as <-. apply modal_token with (suffix := suffix) (modes := modes').
    + rewrite <- modal_one_correct with (PREPARED := PREPARED). exact ONE.
    + eapply IH; [ | exact REST]. exact (modal_one_progress r m stack (c :: cs) tag c' word suffix modes' ONE).
Qed.

Lemma modal_go_complete (modes : list nat) (cs : list ascii) (ts : list (nat * list ascii))
  (LEX : lexes_modal rules modes cs ts)
  : modal_go r modes cs = Some ts.
Proof.
  unfold modal_go. induction LEX; rewrite Scan.scan_state_unfold.
  - pose proof (prepared_lookup rules r m PREPARED) as (LOOK & TABLES). obtain (M & TABLE) with LOOKUP by TABLES.
    cbn [finish L.null]. rewrite LOOK, LOOKUP. simpl. unfold prepare_mode. now rewrite TABLE.
  - assert (NE : word ≠ [] /\ cs = word ++ suffix).
    { destruct STEP as [rs i a _ TOKEN _ _ _]. destruct TOKEN. now split. }
    destruct NE as (NE & ->). destruct word as [ | c word]; [contradiction | ].
    rewrite <- modal_one_correct with (PREPARED := PREPARED) in STEP. simpl app in *.
    cbn [step L.null]. now rewrite STEP, IHLEX.
Qed.

Corollary modal_scan_correct (cs : list ascii) (ts : list (nat * list ascii))
  : modal_scan r cs = Some ts <-> lexes_modal rules [initial_mode] cs ts.
Proof.
  unfold modal_scan. split; [apply modal_go_sound | apply modal_go_complete].
Qed.

Corollary modal_scan_rejects (cs : list ascii)
  : modal_scan r cs = None <-> (forall ts, ~ lexes_modal rules [initial_mode] cs ts).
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
  : scan r cs = None <-> (forall ts, ~ lexes rules cs ts).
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
  XReDFA.to_regex LGS.ascii_alphabet.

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
  : scan r cs = None <-> (forall ts, ~ lexes rules cs ts).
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
  - destruct STEP as [rs' i a _ TOKEN _ _ _]. contradiction (LGS.maximal_nil _ _ _ _ TOKEN).
  - destruct STEP as [rs' i a _ TOKEN _ _ _]. contradiction (LGS.maximal_nil _ _ _ _ TOKEN).
  - destruct STEP as [rs i a LOOK TOKEN TAG ACTION NEXT], STEP0 as [rs' i' a' LOOK' TOKEN' TAG' ACTION' NEXT'].
    rewrite LOOK in LOOK'. injection LOOK' as <-.
    obtain (EQ & -> & ->) with TOKEN TOKEN' by LGS.maximal_unique.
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
