Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Strings.String.
Require Import Stdlib.NArith.NArith.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Control.Regex.
Require Import PnV.Data.Automata.
Require Import PnV.System.LGS.
Require Import PnV.System.VerifiedFrontend.
Require Import PnV.System.ExtendedLexer.
Require Import PnV.Applications.C99.

Import ListNotations.

Module ExtendedBlockComment.

#[local] Open Scope char_scope.

Definition all_words : XRe.t ascii :=
  XRe.Star (XRe.Class (fun _ => true)).

Definition opening : XRe.t ascii :=
  XRe.Append (XRe.Char "/") (XRe.Char "*").

Definition closing : XRe.t ascii :=
  XRe.Append (XRe.Char "*") (XRe.Char "/").

Definition body : XRe.t ascii :=
  XRe.Not (XRe.Append all_words (XRe.Append closing all_words)).

Definition comment : XRe.t ascii :=
  XRe.Append opening (XRe.Append body closing).

Lemma all_words_spec (cs : list ascii)
  : XRe.matches all_words cs.
Proof.
  induction cs as [ | c cs IH].
  - exists []. split; [reflexivity | econs].
  - destruct IH as (xss & -> & ALL).
    exists ([c] :: xss). split; [reflexivity | ]. econs; [now exists c | exact ALL].
Qed.

Corollary two_chars (c : ascii) (c' : ascii) (cs : list ascii)
  : XRe.matches (XRe.Append (XRe.Char c) (XRe.Char c')) cs <-> cs = [c; c'].
Proof.
  split.
  - intros (xs & ys & -> & -> & ->). reflexivity.
  - intros ->. now exists [c], [c'].
Qed.

Definition clean (cs : list ascii) : Prop :=
  forall xs, forall ys, cs ≠ xs ++ "*" :: "/" :: ys.

Lemma clean_iff (cs : list ascii)
  : XRe.matches body cs <-> clean cs.
Proof.
  split.
  - intros NO xs ys EQ. apply NO. exists xs, ("*" :: "/" :: ys). splits; [exact EQ | apply all_words_spec | ].
    exists ["*"; "/"], ys. splits; [reflexivity | | apply all_words_spec]. now exists ["*"], ["/"].
  - intros CLEAN (xs & rest & -> & _ & zs & ys & -> & CLOSE & _).
    unfold closing in CLOSE. rewrite two_chars in CLOSE. subst zs. now apply CLEAN with (xs := xs) (ys := ys).
Qed.

Lemma comment_spec (cs : list ascii)
  : XRe.matches comment cs <-> (exists xs, clean xs /\ cs = ["/"; "*"] ++ xs ++ ["*"; "/"]).
Proof.
  split.
  - intros (open & rest & -> & START & xs & close & -> & MATCH & END').
    unfold opening in START. unfold closing in END'. rewrite two_chars in START, END'.
    subst open close. exists xs. rewrite <- clean_iff. now split.
  - intros (xs & CLEAN & ->). exists ["/"; "*"], (xs ++ ["*"; "/"]).
    splits; [reflexivity | now exists ["/"], ["*"] | ].
    exists xs, ["*"; "/"]. splits; [reflexivity | now rewrite clean_iff | now exists ["*"], ["/"]].
Qed.

Corollary characters_spec (codes : list nat) (xs : list ascii)
  : Re.in_regex eq xs (C99Lexical.characters codes) <-> (exists c, xs = [c] /\ L.In c (L.map ascii_of_nat codes)).
Proof.
  apply XRe.chars_spec.
Qed.

Lemma except_spec (codes : list nat) (xs : list ascii)
  : Re.in_regex eq xs (C99Lexical.except codes) <-> (exists c, xs = [c] /\ ~ L.In (nat_of_ascii c) codes).
Proof.
  unfold C99Lexical.except. rewrite characters_spec. split.
  - intros (c & -> & IN). rewrite L.in_map_iff in IN. destruct IN as (n & <- & IN).
    rewrite L.filter_In, L.in_seq, Bool.negb_true_iff in IN. destruct IN as (BOUNDS & NO).
    eexists. split; [reflexivity | ]. rewrite nat_ascii_embedding by lia. intros IN.
    assert (YES : L.existsb (Nat.eqb n) codes = true).
    { rewrite L.existsb_exists. exists n. split; [exact IN | apply Nat.eqb_refl]. }
    congruence.
  - intros (c & -> & NO). exists c. split; [reflexivity | ]. rewrite L.in_map_iff.
    exists (nat_of_ascii c). split; [apply ascii_nat_embedding | ].
    rewrite L.filter_In, L.in_seq, Bool.negb_true_iff. split.
    + pose proof (nat_ascii_bounded c) as BOUND. lia.
    + destruct (L.existsb (Nat.eqb (nat_of_ascii c)) codes) eqn: TEST; [ | reflexivity].
      rewrite L.existsb_exists in TEST. destruct TEST as (n & IN & EQ).
      rewrite Nat.eqb_eq in EQ. subst n. contradiction.
Qed.

#[local] Opaque C99Lexical.except.

Corollary ascii_code (c : ascii) (c' : ascii)
  (EQ : nat_of_ascii c = nat_of_ascii c')
  : c = c'.
Proof.
  rewrite <- ascii_nat_embedding with (a := c), <- ascii_nat_embedding with (a := c'). now rewrite EQ.
Qed.

Definition piece : regex ascii :=
  Re.Union (C99Lexical.except [42]) (Re.Append (C99Lexical.plus (Re.Char "*")) (C99Lexical.except [42; 47])).

Definition stars : regex ascii :=
  Re.Star (Re.Char "*").

Lemma stars_spec (cs : list ascii)
  : Re.in_regex eq cs stars <-> L.Forall (eq "*") cs.
Proof.
  split.
  - intros IN. unfold stars in IN. remember (Re.Star (Re.Char "*")) as e eqn: EQ.
    induction IN; inv EQ; [econs | ].
    change (Re.in_regex eq s1 (Re.Char "*")) in H_in1. rewrite in_regex_char in H_in1. subst s1.
    econs; [reflexivity | now apply IHIN0].
  - intros ALL. induction ALL as [ | c cs EQ ALL IH]; [econs | ]. subst c.
    change (Re.in_regex eq (["*"] ++ cs) stars). apply Re.in_Star_app; [now econs | exact IH].
Qed.

Lemma plus_stars (cs : list ascii)
  : Re.in_regex eq cs (C99Lexical.plus (Re.Char "*")) <-> (L.Forall (eq "*") cs /\ cs ≠ []).
Proof.
  unfold C99Lexical.plus. rewrite in_regex_append. split.
  - intros (xs & ys & -> & IN & STARS). rewrite in_regex_char in IN. subst xs.
    split; [ | discriminate]. econs; [reflexivity | now rewrite <- stars_spec].
  - intros (ALL & NE). inv ALL; [contradiction | ].
    exists ["*"], l. splits; [reflexivity | now econs | ]. change (Re.in_regex eq l stars). now rewrite stars_spec.
Qed.

Lemma piece_spec (cs : list ascii)
  : Re.in_regex eq cs piece <-> (exists xs, exists c, cs = xs ++ [c] /\ L.Forall (eq "*") xs /\ c ≠ "*" /\ (xs ≠ [] -> c ≠ "/")).
Proof.
  unfold piece. rewrite in_regex_union, except_spec, in_regex_append. split.
  - intros [(c & -> & NO) | (xs & ys & -> & IN & LAST)].
    + exists [], c. splits; [reflexivity | econs | | contradiction].
      intros ->. apply NO. now left.
    + rewrite plus_stars in IN. rewrite except_spec in LAST.
      destruct LAST as (c & -> & NO). exists xs, c. splits; [reflexivity | tauto | | ].
      * intros ->. apply NO. now left.
      * intros _ ->. apply NO. right. now left.
  - intros (xs & c & -> & ALL & NE & NEXT).
    destruct xs as [ | x xs].
    + left. exists c. split; [reflexivity | ]. intros [EQ | []]. apply NE. symmetry. now apply ascii_code.
    + right. exists (x :: xs), [c]. rewrite plus_stars, except_spec. splits; [reflexivity | exact ALL | discriminate | ].
      exists c. split; [reflexivity | ]. intros [EQ | [EQ | []]].
      * apply NE. symmetry. now apply ascii_code.
      * apply NEXT; [discriminate | ]. symmetry. now apply ascii_code.
Qed.

Lemma clean_cons (c : ascii) (xs : list ascii)
  (CLEAN : clean xs)
  (HEAD : c = "*" -> forall ys, xs ≠ "/" :: ys)
  : clean (c :: xs).
Proof.
  intros [ | x xs'] ys EQ; simpl in EQ.
  - injection EQ as EQ EQ'. now apply HEAD with (ys := ys).
  - injection EQ as _ EQ. now apply CLEAN with (xs := xs') (ys := ys).
Qed.

Lemma clean_stars (xs : list ascii) (ys : list ascii)
  (ALL : L.Forall (eq "*") xs)
  (CLEAN : clean ys)
  (HEAD : xs ≠ [] -> forall zs, ys ≠ "/" :: zs)
  : clean (xs ++ ys).
Proof.
  induction ALL as [ | c xs EQ ALL IH]; [exact CLEAN | ]. subst c.
  apply clean_cons.
  - apply IH. intros _. apply HEAD. discriminate.
  - intros _ zs. destruct xs; [now apply HEAD | ]. inv ALL. discriminate.
Qed.

Lemma clean_prepend (xs : list ascii) (ys : list ascii)
  (PIECES : Re.in_regex eq xs (Re.Star piece))
  (CLEAN : clean ys)
  : clean (xs ++ ys).
Proof.
  rewrite in_regex_star in PIECES. destruct PIECES as (xss & -> & ALL).
  induction ALL as [ | xs xss PIECE ALL IH]; [exact CLEAN | ]. rewrite piece_spec in PIECE.
  destruct PIECE as (xs' & c & -> & STARS & NE & NEXT). simpl. rewrite <- !L.app_assoc.
  apply clean_stars; [exact STARS | | ].
  - apply clean_cons; [exact IH | contradiction].
  - intros NONEMPTY zs HIT. apply NEXT; [exact NONEMPTY | ]. now injection HIT.
Qed.

Lemma last_star (cs : list ascii)
  : Re.in_regex eq cs (C99Lexical.plus (Re.Char "*")) <-> (exists xs, cs = xs ++ ["*"] /\ L.Forall (eq "*") xs).
Proof.
  rewrite plus_stars. split.
  - intros (ALL & NE). destruct cs as [ | c xs _] using L.rev_ind; [contradiction | ].
    rewrite L.Forall_app in ALL. destruct ALL as (ALL & LAST). inv LAST. now exists xs.
  - intros (xs & -> & ALL). split.
    + rewrite L.Forall_app. split; [exact ALL | now repeat econs].
    + intros EMPTY. obtain (_ & LAST) with EMPTY by L.app_eq_nil. discriminate.
Qed.

Lemma body_spec (cs : list ascii)
  : clean cs <-> (exists xs, exists ys, cs = xs ++ ys /\ Re.in_regex eq xs (Re.Star piece) /\ L.Forall (eq "*") ys).
Proof.
  split.
  - induction cs as [ | c cs IH] using L.rev_ind; intros CLEAN.
    + exists [], []. splits; [reflexivity | econs | econs].
    + assert (PREFIX : clean cs).
      { intros xs ys EQ. subst cs. apply CLEAN with (xs := xs) (ys := ys ++ [c]). now rewrite <- L.app_assoc. }
      obtain (xs & ys & -> & IN & ALL) with PREFIX by IH.
      destruct (ascii_dec c "*") as [-> | NE].
      * exists xs, (ys ++ ["*"]). rewrite L.app_assoc, L.Forall_app.
        splits; [reflexivity | exact IN | exact ALL | now repeat econs].
      * exists ((xs ++ ys) ++ [c]), []. rewrite L.app_nil_r. splits; [reflexivity | | econs].
        rewrite <- L.app_assoc. apply in_regex_star_append; [exact IN | ]. apply star_intro1.
        change (Re.in_regex eq (ys ++ [c]) piece). rewrite piece_spec. exists ys, c. splits; [reflexivity | exact ALL | exact NE | ].
        intros NONEMPTY ->. destruct ys as [ | y ys _] using L.rev_ind; [contradiction | ].
        rewrite L.Forall_app in ALL. destruct ALL as (_ & LAST). inv LAST.
        apply CLEAN with (xs := xs ++ ys) (ys := []). now rewrite <- !L.app_assoc.
  - intros (xs & ys & -> & IN & ALL). apply clean_prepend; [exact IN | ].
    rewrite <- L.app_nil_r with (l := ys). apply clean_stars; [exact ALL | | ].
    + intros [ | c xs'] ys' EQ; discriminate.
    + discriminate.
Qed.

Lemma word_spec (cs : list ascii) (xs : list ascii)
  : Re.in_regex eq cs (C99Lexical.sequence (L.map Re.Char xs)) <-> cs = xs.
Proof.
  revert cs. induction xs as [ | c xs IH]; intros cs.
  - apply in_regex_empty.
  - change (Re.in_regex eq cs (Re.Append (Re.Char c) (C99Lexical.sequence (L.map Re.Char xs))) <-> cs = c :: xs).
    rewrite in_regex_append. split.
    + intros (first & rest & -> & EQ & IN). rewrite IH in IN. rewrite in_regex_char in EQ. now subst first rest.
    + intros ->. exists [c], xs. rewrite in_regex_char, IH. now splits.
Qed.

Lemma block_comment_spec (cs : list ascii)
  : Re.in_regex eq cs C99Lexical.block_comment <-> XRe.matches comment cs.
Proof.
  change (Re.in_regex eq cs (Re.Append (C99Lexical.sequence (L.map Re.Char ["/"; "*"])) (Re.Append (Re.Star piece) (Re.Append (C99Lexical.plus (Re.Char "*")) (C99Lexical.sequence (L.map Re.Char ["/"]))))) <-> XRe.matches comment cs).
  rewrite comment_spec, in_regex_append. split.
  - intros (open & rest & -> & START & IN). rewrite word_spec in START. subst open.
    rewrite in_regex_append in IN. destruct IN as (xs & rest' & -> & PIECES & IN).
    rewrite in_regex_append in IN. destruct IN as (ys & close & -> & STARS & END').
    rewrite word_spec in END'. subst close. rewrite last_star in STARS.
    destruct STARS as (ys' & -> & ALL). exists (xs ++ ys'). rewrite body_spec. split.
    + now exists xs, ys'.
    + now rewrite <- !L.app_assoc.
  - intros (inner & CLEAN & ->). rewrite body_spec in CLEAN.
    destruct CLEAN as (xs & ys & -> & PIECES & ALL). exists ["/"; "*"], ((xs ++ ys) ++ ["*"; "/"]).
    rewrite word_spec, in_regex_append. splits; [reflexivity | reflexivity | ].
    exists xs, (ys ++ ["*"; "/"]). rewrite in_regex_append. splits; [apply eq_sym, L.app_assoc | exact PIECES | ].
    exists (ys ++ ["*"]), ["/"]. rewrite last_star, word_spec. splits; [now rewrite <- L.app_assoc | now exists ys | reflexivity].
Qed.

Corollary block_comment_equiv (cs : list ascii)
  : Re.in_regex eq cs C99Lexical.block_comment <-> Re.in_regex eq cs (XReDFA.to_regex LGS.ascii_alphabet comment).
Proof.
  rewrite XReDFA.compile_correct by apply LGS.ascii_alphabet_complete. apply block_comment_spec.
Qed.

End ExtendedBlockComment.

Module ModalComments.

Import ModalLexer.
Import DoNotations.
#[local] Open Scope monad_scope.

Definition rules : ModalRules :=
  [ [(C99Lexical.word "/*"%string, Push 1); (C99Lexical.word "*/"%string, Pop); (Re.Char "x"%char, Stay)]
  ; [(C99Lexical.word "/*"%string, Push 1); (C99Lexical.word "*/"%string, Pop); (Re.Char "y"%char, Stay)]
  ].

Definition scan_tags (s : string) : option (list nat) := do
  'r <- ModalBackend.prepare rules;
  fmap (L.map fst) (ModalBackend.scan r (list_ascii_of_string s)).

Example nested_comment
  : scan_tags "x/*y/*y*/y*/x"%string = Some [3; 1; 3; 1; 3; 2; 3; 2; 3].
Proof.
  vm_compute. reflexivity.
Qed.

Example unfinished_comment
  : scan_tags "/*/**/"%string = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example unmatched_close
  : scan_tags "*/"%string = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example outside_comment
  : scan_tags "y"%string = None.
Proof.
  vm_compute. reflexivity.
Qed.

End ModalComments.

Module UnicodeIdentifier.

Import UTF8.
Import DoNotations.
#[local] Open Scope monad_scope.

Definition letter : URe.t :=
  URe.Range 945 947.

Definition ident : URe.t :=
  URe.Append letter (URe.Star (URe.Union letter (URe.Range 48 57))).

Definition scan (bs : list ascii) : option (list (nat * list ascii)) := do
  'r <- UnicodeBackend.prepare [ident];
  UnicodeBackend.scan r bs.

Definition input : list ascii :=
  L.map ascii_of_nat [206; 177; 206; 178; 48].

Example alpha_beta_zero
  : scan input = Some [(1, input)].
Proof.
  vm_compute. reflexivity.
Qed.

Example decoded
  : utf8_decode input = Some [945; 946; 48].
Proof.
  vm_compute. reflexivity.
Qed.

Example overlong
  : utf8_decode (L.map ascii_of_nat [192; 128]) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example surrogate
  : utf8_decode (L.map ascii_of_nat [237; 160; 128]) = None.
Proof.
  vm_compute. reflexivity.
Qed.

Example truncated
  : utf8_decode [ascii_of_nat 206] = None.
Proof.
  vm_compute. reflexivity.
Qed.

End UnicodeIdentifier.

(** Each frontend recognizes a nonempty sequence of tokens. The common
    grammar and classifier leave all distinctions to the lexer backend. *)
Module TokenSequence <: FrontendInput.

Definition N : Type :=
  nat.

Definition T : Type :=
  nat.

#[global]
Instance N_isPoset : isPoset N :=
  nat_isPoset.

#[global]
Instance T_isPoset : isPoset T :=
  nat_isPoset.

#[global]
Instance HsOrd_N : HsOrd N :=
  HsOrd_nat.

#[global]
Instance HsOrd_T : HsOrd T :=
  HsOrd_nat.

Definition grammar : CFG.t N T :=
  CFG.mk N T [0] [0] [(0, [inr 0]); (0, [inr 0; inl 0])] 0 (fun _ => None) (fun _ => None).

Definition rules : list (regex ascii) :=
  [Re.Char "x"%char].

Definition classify (_ : nat * list ascii) : option (list T) :=
  Some [0].

End TokenSequence.

Module Intersection <: FrontendRules ExtendedBackend.

Definition rules : list ExtendedBackend.Rule :=
  [XRe.And (XRe.Union (XRe.Char "x"%char) (XRe.Char "y"%char)) (XRe.Char "x"%char)].

End Intersection.

Module UnicodeRuleset <: FrontendRules UnicodeBackend.

Definition rules : list UnicodeBackend.Rule :=
  [UnicodeIdentifier.ident].

End UnicodeRuleset.

Module BooleanFrontend := VerifiedFrontendOver ExtendedBackend TokenSequence Intersection.
Module CommentFrontend := VerifiedFrontendOver ModalBackend TokenSequence ModalComments.
Module GreekFrontend := VerifiedFrontendOver UnicodeBackend TokenSequence UnicodeRuleset.

Module ExtendedFrontends.

Import FactsAboutCFG.
Import DoNotations.
#[local] Open Scope monad_scope.

Definition tokens {Error : Type} {Prepared : Type} (generate : Error + Prepared) (run : Prepared -> list ascii -> FrontendFailure nat nat + raw_parse_tree nat nat) (cs : list ascii) : option (FrontendFailure nat nat + list (T_aug nat)) :=
  match generate with
  | inl _ => None
  | inr prepared => Some (fmap yield (run prepared cs))
  end.

Definition intersection_tags (cs : list ascii) : option (list nat) := do
  'r <- ExtendedBackend.prepare Intersection.rules;
  fmap (L.map fst) (ExtendedBackend.scan r cs).

Example intersection_scan
  : intersection_tags (list_ascii_of_string "xx") = Some [1; 1].
Proof.
  vm_compute. reflexivity.
Qed.

Example intersection_tokens
  : tokens BooleanFrontend.generate BooleanFrontend.run (list_ascii_of_string "xx") = Some (inr [of_T 0; of_T 0]).
Proof.
  vm_compute. reflexivity.
Qed.

Example intersection_excludes_y
  : tokens BooleanFrontend.generate BooleanFrontend.run (list_ascii_of_string "y") = Some (inl LexicalFailure).
Proof.
  vm_compute. reflexivity.
Qed.

Example nested_comment_tokens
  : tokens CommentFrontend.generate CommentFrontend.run (list_ascii_of_string "/*/*y*/*/") = Some (inr (L.repeat (of_T 0) 5)).
Proof.
  vm_compute. reflexivity.
Qed.

Example unclosed_comment
  : tokens CommentFrontend.generate CommentFrontend.run (list_ascii_of_string "/*y") = Some (inl LexicalFailure).
Proof.
  vm_compute. reflexivity.
Qed.

Example unicode_token
  : tokens GreekFrontend.generate GreekFrontend.run UnicodeIdentifier.input = Some (inr [of_T 0]).
Proof.
  vm_compute. reflexivity.
Qed.

Example empty_syntax_error
  : exists error, tokens GreekFrontend.generate GreekFrontend.run [] = Some (inl (SyntaxFailure error)).
Proof.
  vm_compute. eexists. reflexivity.
Qed.

End ExtendedFrontends.
