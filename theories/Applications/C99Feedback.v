Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.FrontendFeedback.
Require Import PnV.Applications.C99.

Import FactsAboutCFG.
Import ListNotations.

(** The hooks operate on the C99 grammar's numbered nonterminals.
    A binding records membership in the ordinary identifier namespace.
    Tags, labels and members use separate namespaces. *)
Module C99Scope <: FeedbackInput C99Input.

Import C99TokenKind.
Import TokenTree.

Definition tree : Type :=
  TokenTree.t nat (Token.t nat).

Definition bindings : Type :=
  list (string * bool).

Variant scope : Type :=
  | File
  | Block
  | Control
  | Then
  | DoBody
  | Prototype
  | OldStyle
  | Parentheses
  | Aggregate
  | Enumeration
  | Initializer.

Definition stack : Type :=
  list (scope * bindings).

(** The roots are in reverse order. They distinguish a declarator after
    a type specifier from a use of a typedef as the type specifier. *)
#[projections(primitive)]
Record context : Type :=
  mk
  { scopes : stack
  ; roots : list tree
  } as ctx.

Definition Ctx : Type :=
  context.

Definition ctx0 : Ctx :=
  mk [(File, [])] [].

Definition is_typedef (name : string) : stack -> bool :=
  fix go (frames : stack) {struct frames} : bool :=
  match frames with
  | [] => false
  | (_, names) :: frames' => match L.lookup name names with Some b => b | None => go frames' end
  end.

Definition extend (names : bindings) (frames : stack) : stack :=
  match frames with
  | [] => [(File, names)]
  | (s, names') :: frames' => (s, names ++ names') :: frames'
  end.

Definition bind_names (is_type : bool) (names : list string) : stack -> stack :=
  extend (L.map (fun name => (name, is_type)) names).

Definition close (frames : stack) : stack :=
  match frames with
  | (Parentheses, names) :: frames' | (Aggregate, names) :: frames' | (Enumeration, names) :: frames' | (Initializer, names) :: frames' => extend names frames'
  | _ :: frames' => frames'
  | [] => []
  end.

Definition kind (token : Token.t nat) : C99TokenKind.t :=
  decode token.(Token.kind).

Definition is_kind (k : C99TokenKind.t) (token : Token.t nat) : bool :=
  Nat.eqb token.(Token.kind) (encode k).

Definition name_of (tau : tree) : list string :=
  match L.find (is_kind IDENTIFIER) (TokenTree.tokens tau) with
  | Some token => [token.(Token.lexeme)]
  | None => []
  end.

(** Only the first identifier of a declarator names its object.
    In particular, skip array bounds, nested prototypes, and initializers. *)
Fixpoint names_of (tau : tree) {struct tau} : list string :=
  match tau with
  | Node (of_N 39) _ => name_of tau
  | Node (of_N 23) taus | Node (of_N 24) taus | Node (of_N 43) taus | Node (of_N 44) taus | Node (of_N 45) taus => L.flat_map names_of taus
  | Node (of_N 46) _ => L.map Token.lexeme (L.filter (is_kind IDENTIFIER) (TokenTree.tokens tau))
  | _ => []
  end.

Definition typedef_specifier (tau : tree) : bool :=
  L.existsb (is_kind TYPEDEF) (TokenTree.tokens tau).

Fixpoint enum_constants (tau : tree) {struct tau} : list string :=
  match tau with
  | Node (of_N 36) (Leaf token :: _) => [token.(Token.lexeme)]
  | Node (of_N 39) _ => []
  | Node _ taus => L.flat_map enum_constants taus
  | _ => []
  end.

(** Descend through parentheses and pointers. The first function
    suffix encountered on the way back out belongs to the definition.
    An empty parameter list also stops the search, even if the result
    type contains another function prototype. *)
Fixpoint parameter_clause (tau : tree) {struct tau} : option tree :=
  match tau with
  | Node (of_N 39) [tau'] | Node (of_N 39) [_; tau'] | Node (of_N 40) [Leaf _; tau'; _] => parameter_clause tau'
  | Node (of_N 40) [tau'; Leaf token; params; _] =>
    match parameter_clause tau' with
    | Some params' => Some params'
    | None => if is_kind LPAREN token then Some params else None
    end
  | Node (of_N 40) [tau'; Leaf token; _] =>
    match parameter_clause tau' with
    | Some params' => Some params'
    | None => if is_kind LPAREN token then Some tau else None
    end
  | Node (of_N 40) (tau' :: _) => parameter_clause tau'
  | _ => None
  end.

Definition function_parameters (tau : tree) : list string :=
  match parameter_clause tau with
  | Some params => names_of params ++ enum_constants params
  | None => []
  end.

(** If an old-style definition has a declaration list (67), turn its
    temporary parameter frame into the block frame. A body immediately
    after the declarator binds the parameters in a fresh block frame.
    The braces of an initializer list, of a nested one and of a compound
    literal [( type_name ) {] do not open a scope. *)
Definition brace (taus : list tree) (frames : stack) : stack :=
  match taus with
  | Leaf token :: taus' =>
    match kind token, taus' with
    | ENUM, _ => (Enumeration, []) :: frames
    | IDENTIFIER, Leaf token' :: _ => if is_kind ENUM token' then (Enumeration, []) :: frames else (Block, []) :: frames
    | IDENTIFIER, Node (of_N 28) _ :: _ => (Aggregate, []) :: frames
    | ASSIGN, _ | RPAREN, Node (of_N 47) _ :: _ => (Initializer, []) :: frames
    | LBRACE, _ | COMMA, _ => match frames with (Initializer, _) :: _ => (Initializer, []) :: frames | _ => (Block, []) :: frames end
    | _, _ => (Block, []) :: frames
    end
  | Node (of_N 28) _ :: _ => (Aggregate, []) :: frames
  | (Node (of_N 39) _ as tau) :: _ => bind_names false (function_parameters tau) ((Block, []) :: frames)
  | Node (of_N 67) _ :: _ => match frames with (OldStyle, names) :: frames' => (Block, names) :: frames' | _ => (Block, []) :: frames end
  | _ => (Block, []) :: frames
  end.

Definition paren (taus : list tree) : scope :=
  match taus with
  | Node (of_N 40) _ :: _ => Prototype
  | _ => Parentheses
  end.

(** A condition extends into both branches. Declarations in the first
    arm stop at [else]. The body of a do loop ends before its test. *)
Definition end_control (frames : stack) : stack :=
  match frames with
  | (Then, _) :: (Control, _) :: frames' | (Control, _) :: frames' => frames'
  | _ => frames
  end.

Definition close_paren (taus : list tree) (frames : stack) : stack :=
  match taus with
  | _ :: Leaf token :: Leaf token' :: _ => if is_kind LPAREN token && is_kind IF token' then (Then, []) :: close frames else close frames
  | _ => close frames
  end.

(** The topmost root is the keyword [do]. A statement directly above it
    is the body of a do loop. *)
Definition follows_do (taus : list tree) : bool :=
  match taus with
  | Leaf token :: _ => is_kind DO token
  | _ => false
  end.

(** Open the parameter frame on the first shift of a declaration list.
    A file-scope declarator with an identifier list can also be followed
    directly by a body or end a declaration without a body. *)
Definition old_style (taus : list tree) (frames : stack) : stack :=
  match taus, frames with
  | (Node (of_N 39) _ as tau) :: Node (of_N 22) _ :: _, [(File, _)] =>
    match parameter_clause tau with
    | Some (Node (of_N 46) _) => bind_names false (function_parameters tau) ((OldStyle, []) :: frames)
    | _ => frames
    end
  | _, _ => frames
  end.

Definition on_shift (ctx : Ctx) (token : Token.t nat) : Ctx :=
  let frames := ctx.(scopes) in
  let taus := ctx.(roots) in
  let frames' :=
    match kind token with
    | LBRACE => brace taus frames
    | IF | SWITCH | FOR => (Control, []) :: frames
    | DO => (DoBody, []) :: (Control, []) :: frames
    | WHILE => match taus with Node (of_N 55) _ :: taus' => if follows_do taus' then frames else (Control, []) :: frames | _ => (Control, []) :: frames end
    | ELSE => match frames with (Then, _) :: frames' => frames' | _ => frames end
    | LPAREN => (paren taus, []) :: frames
    | RPAREN => close_paren taus frames
    | RBRACE => close frames
    | ASSIGN => frames
    | _ => old_style taus frames
    end in
  mk frames' (Leaf token :: taus).

(** Register a completed declarator before its initializer is scanned.
    A member declarator has a specifier-qualifier-list (31) to its left,
    so it does not enter this namespace. *)
Definition declarator (tau : tree) (taus : list tree) (frames : stack) : stack :=
  match taus with
  | (Node (of_N 22) _ as specs) :: _ => bind_names (typedef_specifier specs) (name_of tau) frames
  | Leaf token :: Node (of_N 23) _ :: (Node (of_N 22) _ as specs) :: _ => if is_kind COMMA token then bind_names (typedef_specifier specs) (name_of tau) frames else frames
  | _ => frames
  end.

Definition on_reduce (ctx : Ctx) (A : N_aug nat) (taus : list tree) : Ctx :=
  let frames := ctx.(scopes) in
  let rest := L.skipn (L.length taus) ctx.(roots) in
  let tau := Node A taus in
  let frames' :=
    match A, taus with
    | of_N 21, [specs; decls; _] => bind_names (typedef_specifier specs) (names_of decls) frames
    | of_N 36, Leaf token :: _ => bind_names false [token.(Token.lexeme)] frames
    | of_N 39, _ => declarator tau rest frames
    | of_N 45, _ => bind_names false (names_of tau) frames
    | of_N 55, _ => if follows_do rest then close frames else frames
    | of_N 61, _ | of_N 62, _ => end_control frames
    | _, _ => frames
    end in
  mk frames' (tau :: rest).

Definition type_token (token : Token.t nat) : bool :=
  match kind token with
  | TYPE_NAME | CHAR | SHORT | INT | LONG | SIGNED | UNSIGNED | FLOAT | DOUBLE | VOID | BOOL | COMPLEX | IMAGINARY | STRUCT | UNION | ENUM => true
  | _ => false
  end.

Fixpoint declarator_position (taus : list tree) {struct taus} : bool :=
  match taus with
  | [] => false
  | Node (of_N 26) _ :: _ | Node (of_N 27) _ :: _ | Node (of_N 34) _ :: _ => true
  | (Node (of_N 22) _ as tau) :: _ | (Node (of_N 31) _ as tau) :: _ => L.existsb type_token (TokenTree.tokens tau)
  | Node (of_N 25) _ :: taus' | Node (of_N 37) _ :: taus' | Node (of_N 38) _ :: taus' | Node (of_N 41) _ :: taus' | Node (of_N 42) _ :: taus' => declarator_position taus'
  | Leaf token :: taus' =>
    match kind token with
    | STAR | LPAREN | CONST | VOLATILE | RESTRICT | STATIC | INLINE | EXTERN | REGISTER | TYPEDEF | AUTO => declarator_position taus'
    | COMMA => match taus' with Node (of_N 23) _ :: _ | Node (of_N 32) _ :: _ => true | _ => false end
    | _ => type_token token
    end
  | _ => false
  end.

Definition ordinary_position (ctx : Ctx) : bool :=
  match ctx.(roots) with
  | Node (of_N 28) _ :: _ => true
  | Leaf token :: _ =>
    match kind token with
    | GOTO | DOT | PTR_OP => true
    | LPAREN => match ctx.(scopes) with (Parentheses, _) :: (Prototype, _) :: _ => false | _ => declarator_position ctx.(roots) end
    | LBRACE | COMMA => match ctx.(scopes) with (Enumeration, _) :: _ => true | _ => declarator_position ctx.(roots) end
    | _ => declarator_position ctx.(roots)
    end
  | _ => declarator_position ctx.(roots)
  end.

(** A pending short [if] may still shift [else]. An identifier cannot
    be that [else], so use the scopes outside the enclosing statements
    for this lookup only. The actual stack still awaits the reductions. *)
Fixpoint pending (taus : list tree) (frames : stack) {struct taus} : stack :=
  match taus with
  | Leaf token :: _ :: taus' =>
    match kind token with
    | ELSE => pending taus' frames
    | RPAREN =>
      match taus' with
      | Leaf _ :: Leaf token' :: taus'' =>
        match kind token' with
        | IF | SWITCH | WHILE => pending taus'' (end_control frames)
        | _ => frames
        end
      | Node _ _ :: Leaf _ :: Leaf token' :: taus''
      | Node _ _ :: Node _ _ :: Leaf _ :: Leaf token' :: taus'' =>
        match kind token' with FOR => pending taus'' (end_control frames) | _ => frames end
      | _ => frames
      end
    | _ => frames
    end
  | _ => frames
  end.

Definition identifier_scopes (ctx : Ctx) : stack :=
  match ctx.(roots) with
  | Node (of_N 55) _ :: taus => pending taus ctx.(scopes)
  | _ => ctx.(scopes)
  end.

Definition classify_identifier (ctx : Ctx) (name : string) : option (list nat) :=
  if is_typedef name (identifier_scopes ctx) then
    if ordinary_position ctx then Some [0] else Some [25]
  else Some [0].

Definition classify_in (ctx : Ctx) (lexeme : nat * list ascii) : option (list nat) :=
  match C99Lexical.classify lexeme with
  | Some [0] => classify_identifier ctx (string_of_list_ascii (snd lexeme))
  | other => other
  end.

End C99Scope.

Module C99Stream := StreamingFrontend C99Input C99Generated C99TokenKinds C99Tokens.

Module C99Feedback := FeedbackFrontend C99Input C99Generated C99Scope.

Module C99Visibility.

Import C99Scope.
Import C99Feedback.

(** Nearest visible binding. The search stops even when the nearest
    declaration binds an ordinary identifier in place of a typedef. *)
Inductive visible (name : string) : stack -> Prop :=
  | visible_here (s : scope) (names : bindings) (frames : stack)
    (FOUND : L.lookup name names = Some true)
    : visible name ((s, names) :: frames)
  | visible_outer (s : scope) (names : bindings) (frames : stack)
    (ABSENT : L.lookup name names = None)
    (OUTER : visible name frames)
    : visible name ((s, names) :: frames).

Lemma visible_spec (name : string) (frames : stack)
  : is_typedef name frames = true <-> visible name frames.
Proof.
  induction frames as [ | [s names] frames IH].
  - split; [discriminate | ]. intros SEEN. inv SEEN.
  - simpl. destruct (L.lookup name names) as [[ | ] | ] eqn: LOOKUP.
    + split; [ | reflexivity]. intros _. now econs.
    + split; [discriminate | ]. intros SEEN. inv SEEN; congruence.
    + rewrite IH. split.
      * intros SEEN. now econs 2.
      * intros SEEN. inv SEEN; congruence.
Qed.

Definition simple (result : option (list nat)) : bool :=
  match result with
  | Some [t] => negb (Nat.eqb t 25)
  | Some (_ :: _ :: _) => false
  | _ => true
  end.

Lemma simple_classification (lexeme : nat * list ascii)
  : simple (C99Lexical.classify lexeme) = true.
Proof.
  assert (ALL : L.forallb simple C99Lexical.conversions = true) by reflexivity.
  rewrite L.forallb_forall in ALL. unfold C99Lexical.classify. destruct (fst lexeme) as [ | tag]; [reflexivity | ].
  destruct (L.nth_error C99Lexical.conversions tag) as [result | ] eqn: LOOKUP; [ | reflexivity].
  change (simple result = true). apply ALL. eapply L.nth_error_In. exact LOOKUP.
Qed.

#[local] Opaque C99Lexical.classify C99Feedback.fetch_context C99Feedback.run_feedback.

Lemma classified_token (ctx : Ctx) (lexeme : nat * list ascii) (x : list (Token.t C99Input.T))
  (CLASSIFY : classify_token ctx lexeme = Some x)
  : x = [] \/ exists token, x = [token] /\ (Token.kind token = 0 \/ Token.kind token = 25 -> (Token.kind token = 25 <-> (visible (Token.lexeme token) (identifier_scopes ctx) /\ ordinary_position ctx = false))).
Proof.
  pose proof (simple_classification lexeme) as SIMPLE. unfold classify_token, classify_in, classify_identifier in CLASSIFY.
  destruct (C99Lexical.classify lexeme) as [[ | t [ | t' x']] | ]; try discriminate.
  - left. now injection CLASSIFY.
  - right. destruct t as [ | t].
    + destruct (is_typedef (string_of_list_ascii (snd lexeme)) (identifier_scopes ctx)) eqn: VISIBLE.
      * destruct (ordinary_position ctx) eqn: POSITION.
        { injection CLASSIFY as <-. eexists. split; [reflexivity | ]. simpl. rewrite <- visible_spec, VISIBLE. intuition discriminate. }
        { injection CLASSIFY as <-. eexists. split; [reflexivity | ]. simpl. rewrite <- visible_spec, VISIBLE. intuition discriminate. }
      * injection CLASSIFY as <-. eexists. split; [reflexivity | ]. simpl. rewrite <- visible_spec, VISIBLE. intuition discriminate.
    + injection CLASSIFY as <-. eexists. split; [reflexivity | ]. change (negb (Nat.eqb (S t) 25) = true) in SIMPLE.
      rewrite Bool.negb_true_iff, Nat.eqb_neq in SIMPLE. intros [EQ | EQ]; [discriminate | contradiction].
Qed.

Lemma classified_visible (tau : tree) (x : list (Token.t C99Input.T)) (lexemes : list (nat * list ascii)) (k : nat) (token : Token.t C99Input.T)
  (CLASSIFIED : classified tau x lexemes)
  (LATER : L.length x <= k)
  (INDEX : L.nth_error (TokenTree.tokens tau) k = Some token)
  (IDENTIFIER : Token.kind token = 0 \/ Token.kind token = 25)
  : Token.kind token = 25 <-> (visible (Token.lexeme token) (identifier_scopes (fetch_context tau k)) /\ ordinary_position (fetch_context tau k) = false).
Proof.
  induction CLASSIFIED as [x ALL | x y lexeme lexemes ctx <- CLASSIFY REST IH].
  - rewrite ALL in INDEX. rewrite <- L.nth_error_None in LATER. congruence.
  - obtain [-> | (token' & -> & SPEC)] with CLASSIFY by classified_token.
    + apply IH. now rewrite L.app_nil_r.
    + destruct (Nat.eq_dec (L.length x) k) as [<- | NE].
      * obtain (z & TOKENS) with REST by classified_prefix. rewrite TOKENS, <- L.app_assoc, L.nth_error_app2, Nat.sub_diag in INDEX by lia.
        injection INDEX as <-. now apply SPEC.
      * apply IH. rewrite L.length_app. simpl. lia.
Qed.

(** The environment at a fetch is the one reconstructed from the C99
    parser stack. This theorem does not assume a particular parse tree. *)
Theorem c99_visible_typedefs (cs : list ascii) (tau : tree) (k : nat) (token : Token.t C99Input.T)
  (RUN : run_feedback cs = inr tau)
  (INDEX : L.nth_error (TokenTree.tokens tau) k = Some token)
  (IDENTIFIER : Token.kind token = 0 \/ Token.kind token = 25)
  : Token.kind token = 25 <-> (visible (Token.lexeme token) (identifier_scopes (fetch_context tau k)) /\ ordinary_position (fetch_context tau k) = false).
Proof.
  rewrite run_feedback_correct in RUN. destruct RUN as [lexemes _ CONTEXT SELECTED].
  rewrite postorder_classified_iff in CONTEXT by exact SELECTED.
  eapply classified_visible; [exact CONTEXT | apply Nat.le_0_l | exact INDEX | exact IDENTIFIER].
Qed.

Corollary postorder_visible_typedefs (cs : list ascii) (tau : tree) (k : nat) (token : Token.t C99Input.T) (ctx : Ctx)
  (RUN : run_feedback cs = inr tau)
  (FETCH : postorder_context tau k ctx)
  (INDEX : L.nth_error (TokenTree.tokens tau) k = Some token)
  (IDENTIFIER : Token.kind token = 0 \/ Token.kind token = 25)
  : Token.kind token = 25 <-> (visible (Token.lexeme token) (identifier_scopes ctx) /\ ordinary_position ctx = false).
Proof.
  pose proof RUN as CONSISTENT. rewrite run_feedback_correct in CONSISTENT. destruct CONSISTENT as [_ _ _ SELECTED].
  rewrite postorder_context_iff in FETCH by exact SELECTED. subst ctx. exact (c99_visible_typedefs cs tau k token RUN INDEX IDENTIFIER).
Qed.

End C99Visibility.

(** A statement label can have the spelling of a typedef. Only this
    optional path inspects the next significant lexeme. Tag zero is
    reserved for an identifier immediately followed by a colon, and
    never emitted by the ordinary one-based maximal-munch scanner. *)
Module C99LabelScope <: FeedbackInput C99Input.

Import C99TokenKind.
Import TokenTree.

Definition Ctx : Type :=
  C99Scope.Ctx.

Definition ctx0 : Ctx :=
  C99Scope.ctx0.

Definition on_shift : Ctx -> Token.t nat -> Ctx :=
  C99Scope.on_shift.

Definition on_reduce : Ctx -> N_aug nat -> list C99Scope.tree -> Ctx :=
  C99Scope.on_reduce.

(** The closing parenthesis of [if], [switch], [while] or [for] ends the
    head of a control statement. The one of a cast does not. *)
Definition control_head (taus : list C99Scope.tree) : bool :=
  match taus with
  | Leaf token :: _ :: Leaf _ :: Leaf token' :: _ => C99Scope.is_kind RPAREN token && (C99Scope.is_kind IF token' || C99Scope.is_kind SWITCH token' || C99Scope.is_kind WHILE token')
  | Leaf token :: _ :: Node _ _ :: Leaf _ :: Leaf token' :: _ | Leaf token :: _ :: Node _ _ :: Node _ _ :: Leaf _ :: Leaf token' :: _ => C99Scope.is_kind RPAREN token && C99Scope.is_kind FOR token'
  | _ => false
  end.

(** A statement starts after a statement or a block item, after the
    opening brace of a block, after [else] and [do], after the head of a
    control statement, and after a label. The colon of a conditional
    expression or a bit-field follows a reduced expression or declarator. *)
Definition label_position (ctx : Ctx) : bool :=
  match ctx.(C99Scope.roots) with
  | Node (of_N 55) _ :: _ | Node (of_N 58) _ :: _ => true
  | (Leaf token :: taus') as taus =>
    match C99Scope.kind token, taus' with
    | LBRACE, _ => match ctx.(C99Scope.scopes) with (C99Scope.Block, _) :: _ => true | _ => false end
    | ELSE, _ | DO, _ => true
    | RPAREN, _ => control_head taus
    | COLON, Leaf token' :: _ => C99Scope.is_kind IDENTIFIER token' || C99Scope.is_kind DEFAULT token'
    | COLON, Node (of_N 20) _ :: Leaf token' :: _ => C99Scope.is_kind CASE token'
    | _, _ => false
    end
  | _ => false
  end.

Definition classify_in (ctx : Ctx) (lexeme : nat * list ascii) : option (list nat) :=
  match fst lexeme with
  | O =>
    if label_position ctx then
      Some [0]
    else
      C99Scope.classify_identifier ctx (string_of_list_ascii (snd lexeme))
  | S _ => C99Scope.classify_in ctx lexeme
  end.

End C99LabelScope.

Module C99Labels.

Module Frontend := FeedbackFrontend C99Input C99Generated C99LabelScope.

Import Frontend.
Import Frontend.Tokens.Core.Generator.Equality.

Fixpoint colon_follows (lexemes : list (nat * list ascii)) {struct lexemes} : bool :=
  match lexemes with
  | [] => false
  | lexeme :: lexemes' =>
    match C99Lexical.classify lexeme with
    | Some [] => colon_follows lexemes'
    | Some [84] => true
    | _ => false
    end
  end.

Fixpoint mark (lexemes : list (nat * list ascii)) {struct lexemes} : list (nat * list ascii) :=
  match lexemes with
  | [] => []
  | lexeme :: lexemes' =>
    let rest := mark lexemes' in
    match C99Lexical.classify lexeme with
    | Some [0] => if colon_follows lexemes' then (0, snd lexeme) :: rest else lexeme :: rest
    | _ => lexeme :: rest
    end
  end.

Lemma mark_spelling (lexemes : list (nat * list ascii))
  : L.map snd (mark lexemes) = L.map snd lexemes.
Proof.
  induction lexemes as [ | lexeme lexemes IH]; [reflexivity | ]. cbn [mark].
  destruct (C99Lexical.classify lexeme) as [[ | [ | t] [ | t' x]] | ]; try now simpl; rewrite IH.
  destruct (colon_follows lexemes); simpl; now rewrite IH.
Qed.

Definition run (cs : list ascii) : Failure + tree :=
  Stream.result (fmap (fun lexemes => L.fold_left (Stream.consume classify_at) (mark lexemes) (Some (Stream.replay []))) (Tokens.Core.lexer cs)).

Definition run_string (source : string) : Failure + tree :=
  run (list_ascii_of_string source).

Variant consistent (cs : list ascii) (tau : tree) : Prop :=
  | consistent_intro (lexemes : list (nat * list ascii))
    (LEXES : LGS.lexes C99Input.rules cs lexemes)
    (CONTEXT : classified_by tau (postorder_context tau) [] (mark lexemes))
    (SELECTED : AdvancedPGS.selected_parse_tree C99Input.grammar (L.map Token.kind (TokenTree.tokens tau)) (TokenTree.erase Token.kind tau)).

#[local] Opaque Tokens.Core.lexer Stream.complete Stream.replay Stream.advance context_at.

Theorem run_correct (cs : list ascii) (tau : tree)
  : run cs = inr tau <-> consistent cs tau.
Proof.
  unfold run. split.
  - destruct (Tokens.Core.lexer cs) as [lexemes | ] eqn: LEXER; [ | discriminate].
    simpl fmap. rewrite result_fold_iff. intros (CONTEXT & SELECTED).
    rewrite <- postorder_classified_iff in CONTEXT by exact SELECTED.
    eapply consistent_intro with (lexemes := lexemes); [now rewrite <- Tokens.Core.lexer_correct | exact CONTEXT | exact SELECTED].
  - intros [lexemes LEXES CONTEXT SELECTED]. rewrite <- Tokens.Core.lexer_correct in LEXES.
    rewrite postorder_classified_iff in CONTEXT by exact SELECTED.
    rewrite LEXES. simpl fmap. rewrite result_fold_iff. now split.
Qed.

End C99Labels.

Module C99ScopeExamples.

Import C99Frontend.Equality.

Definition row_counts (A : nat) : nat * nat :=
  let rows := L.filter (L.existsb (fun cell => match snd cell with Some (PGS.Reduce (of_N A') _) => Nat.eqb A' A | _ => false end)) C99Generated.parser_data.(PGS.action_rows) in
  let defaults := L.filter (fun row => maybe false (fun _ => true) (PGSDefault.default_row C99Input.grammar row)) rows in
  (L.length rows, L.length defaults).

Example nonassoc_has_no_tie
  : PGSDefault.no_ties C99Input.grammar = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** Total rows and uniform default rows for declaration, enumerator,
    declarator, parameter declaration, compound and iteration statement. *)
Example declaration_rows
  : L.map row_counts [21; 36; 39; 45; 57; 62] = [(2, 2); (2, 1); (2, 0); (3, 2); (2, 2); (6, 6)].
Proof.
  vm_compute. reflexivity.
Qed.

Definition kinds (source : string) : option (list nat) :=
  match C99Feedback.run_string source with
  | inl _ => None
  | inr tau => Some (L.map Token.kind (TokenTree.tokens tau))
  end.

Example typedef_then_declaration
  : kinds "typedef int T; T x;"%string = Some [26; 35; 0; 86; 25; 0; 86].
Proof.
  vm_compute. reflexivity.
Qed.

(** Check the actual token classes. In the inner block [T * x] is a
    multiplication. After the closing brace [T y] is a declaration. *)
Example block_shadow
  : kinds "typedef int T; void f(void) { int x; { int T; T * x; } T y; }"%string = Some [26; 35; 0; 86; 43; 0; 63; 43; 64; 68; 35; 0; 86; 68; 35; 0; 86; 0; 72; 0; 86; 69; 25; 0; 86; 69].
Proof.
  vm_compute. reflexivity.
Qed.

Example loop_scope
  : kinds "typedef int T; void f(void) { for (int T = 0; T < 3; T++) { T++; } T y; }"%string = Some [26; 35; 0; 86; 43; 0; 63; 43; 64; 68; 58; 63; 35; 0; 85; 1; 86; 0; 79; 1; 86; 0; 5; 64; 68; 0; 5; 86; 69; 25; 0; 86; 69].
Proof.
  vm_compute. reflexivity.
Qed.

Example label_and_typedef
  : match C99Labels.run_string "typedef int T; void f(void) { T /* label */ : ; T x; }"%string with inl _ => None | inr tau => Some (L.map Token.kind (TokenTree.tokens tau)) end = Some [26; 35; 0; 86; 43; 0; 63; 43; 64; 68; 0; 84; 86; 25; 0; 86; 69].
Proof.
  vm_compute. reflexivity.
Qed.

Definition accepted {A : Type} {B : Type} : A + B -> bool :=
  either (fun _ => false) (fun _ => true).

(** The braces of an initializer list, of a nested one and of a compound
    literal open no scope. The enumeration constant [T] declared inside
    hides the typedef until the end of the block. *)
Example initializer_scope
  : L.map (fun source => accepted (C99Feedback.run_string source))
    [ "typedef int T; int f(void) { int x = {sizeof(enum {T})}; return T; }"%string
    ; "typedef int T; int f(void) { int x = {sizeof(enum {T})}; T y; return 0; }"%string
    ; "typedef int T; int f(void) { int a[2][1] = {{sizeof(enum {T})}, {0}}; return T; }"%string
    ; "typedef int T; int f(void) { int *p = (int[]){sizeof(enum {T})}; T y; return 0; }"%string
    ] = [true; false; true; false].
Proof.
  vm_compute. reflexivity.
Qed.

(** A label may follow a label, [default :], [case 1 :] and a statement
    that still awaits [else]. The parenthesis of a cast does not end the
    head of a control statement, so the colon after it is no label. *)
Example label_positions
  : L.map (fun source => accepted (C99Labels.run_string source))
    [ "typedef int T; void f(void) { L: T: ; }"%string
    ; "typedef int T; void f(void) { if (0) ; T: ; }"%string
    ; "typedef int T; void f(void) { switch (0) { default: T: ; } }"%string
    ; "typedef int T; void f(void) { switch (0) { case 1: T: ; } }"%string
    ; "typedef int T; int f(int c) { return c ? (int) T : 1; }"%string
    ; "typedef int T; int f(int c) { switch (c) { case (int) T: ; } return 0; }"%string
    ] = [true; true; true; true; false; false].
Proof.
  vm_compute. reflexivity.
Qed.

Example parenthesized_parameters
  : accepted (C99Feedback.run_string "typedef int a; int (f)(int a) { return a; }"%string) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example nested_parameters
  : accepted (C99Feedback.run_string "typedef int a; int ((f))(int a) { return a; } a x;"%string) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example old_style_scope
  : accepted (C99Feedback.run_string "typedef int T; int f(x) enum { T } x; { return T; } T y;"%string) = true.
Proof.
  vm_compute. reflexivity.
Qed.

(** With no declaration list after [f] or [F], the file-scope typedef
    [T] must remain visible after the closing brace of [g]. *)
Example old_style_direct_body
  : accepted (C99Feedback.run_string "int f(x) { return x; } typedef int T; int g(y) int y; { return y; } T z;"%string) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example old_style_declaration
  : accepted (C99Feedback.run_string "int f(x); typedef int T; int g(y) int y; { return y; } T z;"%string) = true.
Proof.
  vm_compute. reflexivity.
Qed.

Example old_style_typedef
  : accepted (C99Feedback.run_string "typedef int F(x), T; int g(y) int y; { return y; } T z;"%string) = true.
Proof.
  vm_compute. reflexivity.
Qed.

End C99ScopeExamples.
