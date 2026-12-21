Require Import PnV.Prelude.PnVTacs.
Require Import PnV.System.FrontendSemantics.
Require Import PnV.Applications.C99.

Import ListNotations.
Import FactsAboutCFG.

Module C99Ast.

Definition token : Type :=
  Token.t C99TokenKind.t.

(** Declarations, type names and initializer lists keep the original
    lexemes. Statement and expression nodes discard punctuation and
    grammar levels while retaining the grouping chosen by the parser. *)
Definition spelling : Type :=
  list string.

Inductive expression : Type :=
  | Atom (t : token)
  | Index (e : expression) (i : expression)
  | Call (e : expression) (args : list expression)
  | Member (e : expression) (op : token) (field : string)
  | Postfix (e : expression) (op : token)
  | CompoundLiteral (ty : spelling) (init : spelling)
  | Prefix (op : token) (e : expression)
  | SizeOfType (ty : spelling)
  | Cast (ty : spelling) (e : expression)
  | Binary (op : token) (e : expression) (e' : expression)
  | Conditional (test : expression) (yes : expression) (no : expression).

Inductive statement : Type :=
  | Label (name : string) (body : statement)
  | Case (e : expression) (body : statement)
  | Default (body : statement)
  | Block (items : list statement)
  | Declaration (decl : spelling)
  | Expression (e : option expression)
  | If (test : expression) (yes : statement)
  | IfElse (test : expression) (yes : statement) (no : statement)
  | Switch (e : expression) (body : statement)
  | While (test : expression) (body : statement)
  | DoWhile (body : statement) (test : expression)
  | For (init : statement) (test : statement) (step : option expression) (body : statement)
  | Goto (name : string)
  | Continue
  | Break
  | Return (e : option expression).

Variant external : Type :=
  | PrototypeOrDeclaration (decl : spelling)
  | Function (specifiers : spelling) (declarator : spelling) (declarations : spelling) (body : statement).

Variant category : Set :=
  | KExpression
  | KArguments
  | KOperator
  | KStatement
  | KItems
  | KExternal
  | KProgram
  | KSpelling.

(** Numbers are the indices into [C99Syntax.nonterminal_names]. *)
Definition sort_of (A : N_aug nat) : category :=
  match A with
  | of_N 2 => KArguments
  | of_N 4 | of_N 18 => KOperator
  | of_N 58 => KItems
  | of_N 55 | of_N 56 | of_N 57 | of_N 59 | of_N 60 | of_N 61 | of_N 62 | of_N 63 => KStatement
  | of_N 64 => KProgram
  | of_N 65 | of_N 66 => KExternal
  | of_N n => if Nat.leb n 20 then KExpression else KSpelling
  | start_symbol' => KSpelling
  end.

Definition value (k : category) : Type :=
  match k with
  | KExpression => expression
  | KArguments => list expression
  | KOperator => token
  | KStatement => statement
  | KItems => list statement
  | KExternal => external
  | KProgram => list external
  | KSpelling => unit
  end.

(** A view of the typed tuple used to match one production. *)
Variant child : Type :=
  | Term (t : T_aug nat) (tok : token)
  | Expr (e : expression)
  | Args (es : list expression)
  | Op (tok : token)
  | Stmt (s : statement)
  | Items (ss : list statement)
  | External (d : external)
  | Program (ds : list external)
  | Spelling (xs : spelling).

Definition view (k : category) (xs : spelling) : value k -> child :=
  match k as k' return value k' -> child with
  | KExpression => Expr
  | KArguments => Args
  | KOperator => Op
  | KStatement => Stmt
  | KItems => Items
  | KExternal => External
  | KProgram => Program
  | KSpelling => fun _ => Spelling xs
  end.

Definition expression_of (args : list child) : option expression :=
  match args with
  | [Term _ t] => Some (Atom t)
  | [Expr e] => Some e
  | [Term _ _; Expr e; Term _ _] => Some e
  | [Expr e; Term _ _; Expr i; Term _ _] => Some (Index e i)
  | [Expr e; Term _ _; Term (of_T 64) _] => Some (Call e [])
  | [Expr e; Term _ _; Args es; Term _ _] => Some (Call e es)
  | [Expr e; Term _ op; Term _ t] => Some (Member e op t.(Token.lexeme))
  | [Expr e; Term _ op] => Some (Postfix e op)
  | [Term _ _; Spelling ty; Term _ _; Term _ _; Spelling init; Term _ _]
  | [Term _ _; Spelling ty; Term _ _; Term _ _; Spelling init; Term _ _; Term _ _] => Some (CompoundLiteral ty init)
  | [Term _ op; Expr e] | [Op op; Expr e] => Some (Prefix op e)
  | [Term _ _; Term _ _; Spelling ty; Term _ _] => Some (SizeOfType ty)
  | [Term _ _; Spelling ty; Term _ _; Expr e] => Some (Cast ty e)
  | [Expr e; Term _ op; Expr e'] | [Expr e; Op op; Expr e'] => Some (Binary op e e')
  | [Expr test; Term _ _; Expr yes; Term _ _; Expr no] => Some (Conditional test yes no)
  | _ => None
  end.

Definition statement_of (args : list child) : option statement :=
  match args with
  | [Stmt s] => Some s
  | [Spelling decl] => Some (Declaration decl)
  | [Term (of_T 52) _; Term _ _; Stmt s] => Some (Default s)
  | [Term _ t; Term _ _; Stmt s] => Some (Label t.(Token.lexeme) s)
  | [Term _ _; Expr e; Term _ _; Stmt s] => Some (Case e s)
  | [Term (of_T 68) _; Term _ _] => Some (Block [])
  | [Term _ _; Items ss; Term _ _] => Some (Block ss)
  | [Term _ _] => Some (Expression None)
  | [Expr e; Term _ _] => Some (Expression (Some e))
  | [Term (of_T 53) _; Term _ _; Expr e; Term _ _; Stmt s] => Some (If e s)
  | [Term _ _; Term _ _; Expr e; Term _ _; Stmt s; Term _ _; Stmt s'] => Some (IfElse e s s')
  | [Term (of_T 55) _; Term _ _; Expr e; Term _ _; Stmt s] => Some (Switch e s)
  | [Term _ _; Term _ _; Expr e; Term _ _; Stmt s] => Some (While e s)
  | [Term _ _; Stmt s; Term _ _; Term _ _; Expr e; Term _ _; Term _ _] => Some (DoWhile s e)
  | [Term _ _; Term _ _; Stmt init; Stmt test; Term _ _; Stmt s] => Some (For init test None s)
  | [Term _ _; Term _ _; Stmt init; Stmt test; Expr step; Term _ _; Stmt s] => Some (For init test (Some step) s)
  | [Term _ _; Term _ _; Spelling decl; Stmt test; Term _ _; Stmt s] => Some (For (Declaration decl) test None s)
  | [Term _ _; Term _ _; Spelling decl; Stmt test; Expr step; Term _ _; Stmt s] => Some (For (Declaration decl) test (Some step) s)
  | [Term _ _; Term _ t; Term _ _] => Some (Goto t.(Token.lexeme))
  | [Term (of_T 60) _; Term _ _] => Some Continue
  | [Term (of_T 61) _; Term _ _] => Some Break
  | [Term _ _; Term _ _] => Some (Return None)
  | [Term _ _; Expr e; Term _ _] => Some (Return (Some e))
  | _ => None
  end.

Definition reduce (k : category) (args : list child) : option (value k) :=
  match k as k' return option (value k') with
  | KExpression => expression_of args
  | KArguments =>
    match args with
    | [Expr e] => Some [e]
    | [Args es; Term _ _; Expr e] => Some (es ++ [e])
    | _ => None
    end
  | KOperator => match args with [Term _ op] => Some op | _ => None end
  | KStatement => statement_of args
  | KItems =>
    match args with
    | [Stmt s] => Some [s]
    | [Items ss; Stmt s] => Some (ss ++ [s])
    | _ => None
    end
  | KExternal =>
    match args with
    | [External d] => Some d
    | [Spelling decl] => Some (PrototypeOrDeclaration decl)
    | [Spelling specs; Spelling decl; Stmt body] => Some (Function specs decl [] body)
    | [Spelling specs; Spelling decl; Spelling ds; Stmt body] => Some (Function specs decl ds body)
    | _ => None
    end
  | KProgram =>
    match args with
    | [External d] => Some [d]
    | [Program ds; External d] => Some (ds ++ [d])
    | _ => None
    end
  | KSpelling => Some tt
  end.

End C99Ast.

Module C99Actions <: FrontendSemantics C99Input C99TokenKinds.

Import C99Ast.

#[local] Abbreviation Sigma := (N_aug nat + T_aug nat)%type.

Definition sem (A : N_aug nat) : Type :=
  (spelling * value (sort_of A))%type.

#[local] Abbreviation ssem := (@symbol_sem nat nat token sem).

Definition part (X : Sigma) : ssem X -> spelling * child :=
  match X as X' return ssem X' -> spelling * child with
  | inl A => fun v => (fst v, view (sort_of A) (fst v) (snd v))
  | inr t => fun tok => ([tok.(Token.lexeme)], Term t tok)
  end.

Fixpoint children (omega : list Sigma) : hlist ssem omega -> spelling * list child :=
  match omega as omega' return hlist ssem omega' -> spelling * list child with
  | [] => fun _ => ([], [])
  | X :: omega' =>
    fun args =>
      let v := part X (fst args) in
      let vs := children omega' (snd args) in
      (fst v ++ fst vs, snd v :: snd vs)
  end.

Definition action (A : N_aug nat) (omega : list Sigma) (args : hlist ssem omega) : option (sem A) :=
  let vs := children omega args in fmap (pair (fst vs)) (reduce (sort_of A) (snd vs)).

Definition covered (rho : N_aug nat * list Sigma) : Prop :=
  forall args, action (fst rho) (snd rho) args ≠ None.

Corollary rules_covered
  : L.Forall covered (L.tl (production_rules (G_aug C99Input.grammar))).
Proof.
  repeat econs; intros args; discriminate.
Qed.

Lemma action_total (A : N_aug nat) (omega : list Sigma) (args : hlist ssem omega)
  (RULE : L.In (A, omega) (production_rules (G_aug C99Input.grammar)))
  (SOURCE : A ≠ start_symbol')
  : action A omega args ≠ None.
Proof.
  destruct RULE as [EQ | IN]; [now injection EQ as <- <- | ].
  pose proof rules_covered as RULES. rewrite L.Forall_forall in RULES.
  exact (RULES (A, omega) IN args).
Qed.

End C99Actions.

Module C99Semantics := CompiledSemantics C99Input C99Generated C99TokenKinds C99Actions.

Definition parse_program (source : string) : C99Semantics.Tokens.Failure + list C99Ast.external :=
  fmap snd (C99Semantics.run_ast_total (list_ascii_of_string source)).

Theorem parse_program_selected (source : string) (ds : list C99Ast.external)
  : parse_program source = inr ds <-> exists tau : C99Semantics.Tokens.tree, exists xs : C99Ast.spelling, C99Semantics.Tokens.Core.selected_source_parse_tree (list_ascii_of_string source) (C99Semantics.Tokens.erase tau) /\ C99Semantics.Tokens.source_tokens (list_ascii_of_string source) (C99Semantics.Tokens.tokens tau) /\ C99Semantics.eval_root tau = Some (xs, ds).
Proof.
  unfold parse_program. split.
  - destruct (C99Semantics.run_ast_total (list_ascii_of_string source)) as [error | [xs ds']] eqn: RUN; [discriminate | ].
    intros EQ. injection EQ as <-. rewrite C99Semantics.run_ast_total_correct in RUN.
    destruct RUN as (tau & SELECTED & TOKENS & VALUE). now exists tau, xs.
  - intros (tau & xs & SELECTED & TOKENS & VALUE).
    assert (RUN : C99Semantics.run_ast_total (list_ascii_of_string source) = inr (xs, ds)).
    { rewrite C99Semantics.run_ast_total_correct. now exists tau. }
    now rewrite RUN.
Qed.

Module C99AstExamples.

Import C99Ast.
Import C99TokenKind.
#[local] Open Scope string_scope.

Example hello_world_ast
  : parse_program hello_world = inr [PrototypeOrDeclaration ["extern"; "int"; "puts"; "("; "const"; "char"; "*"; ")"; ";"]; Function ["int"] ["main"; "("; "void"; ")"] [] (Block [Expression (Some (Call (Atom (Token.mk IDENTIFIER "puts")) [Atom (Token.mk STRING_LITERAL """Hello, world!""")])); Return (Some (Atom (Token.mk CONSTANT "0")))])].
Proof.
  vm_compute. reflexivity.
Qed.

Definition integer (s : string) : expression :=
  Atom (Token.mk CONSTANT s).

Example expression_and_statement
  : parse_program "int f(void){ if(1) return 1+2*3; else return 0; }" = inr [Function ["int"] ["f"; "("; "void"; ")"] [] (Block [IfElse (integer "1") (Return (Some (Binary (Token.mk PLUS "+") (integer "1") (Binary (Token.mk STAR "*") (integer "2") (integer "3"))))) (Return (Some (integer "0")))])].
Proof.
  vm_compute. reflexivity.
Qed.

End C99AstExamples.
