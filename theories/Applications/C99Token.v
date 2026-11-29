Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.

(** Names for the 87 terminals in the C99 grammar.  The numerical encoding
    agrees with [C99Syntax.terminal_names]; [Unknown] preserves arbitrary
    terminal numbers supplied to the public parser API. *)
Module C99TokenKind.

Inductive t : Set :=
  | IDENTIFIER
  | CONSTANT
  | STRING_LITERAL
  | SIZEOF
  | PTR_OP
  | INC_OP
  | DEC_OP
  | LEFT_OP
  | RIGHT_OP
  | LE_OP
  | GE_OP
  | EQ_OP
  | NE_OP
  | AND_OP
  | OR_OP
  | MUL_ASSIGN
  | DIV_ASSIGN
  | MOD_ASSIGN
  | ADD_ASSIGN
  | SUB_ASSIGN
  | LEFT_ASSIGN
  | RIGHT_ASSIGN
  | AND_ASSIGN
  | XOR_ASSIGN
  | OR_ASSIGN
  | TYPE_NAME
  | TYPEDEF
  | EXTERN
  | STATIC
  | AUTO
  | REGISTER
  | INLINE
  | RESTRICT
  | CHAR
  | SHORT
  | INT
  | LONG
  | SIGNED
  | UNSIGNED
  | FLOAT
  | DOUBLE
  | CONST
  | VOLATILE
  | VOID
  | BOOL
  | COMPLEX
  | IMAGINARY
  | STRUCT
  | UNION
  | ENUM
  | ELLIPSIS
  | CASE
  | DEFAULT
  | IF
  | ELSE
  | SWITCH
  | WHILE
  | DO
  | FOR
  | GOTO
  | CONTINUE
  | BREAK
  | RETURN
  | LPAREN
  | RPAREN
  | LBRACKET
  | RBRACKET
  | DOT
  | LBRACE
  | RBRACE
  | COMMA
  | AMPERSAND
  | STAR
  | PLUS
  | MINUS
  | TILDE
  | BANG
  | SLASH
  | PERCENT
  | LT
  | GT
  | CARET
  | PIPE
  | QUESTION
  | COLON
  | ASSIGN
  | SEMICOLON
  | Unknown (t' : nat).

Definition decode (t' : nat) : t :=
  match t' with
  | 0 => IDENTIFIER
  | 1 => CONSTANT
  | 2 => STRING_LITERAL
  | 3 => SIZEOF
  | 4 => PTR_OP
  | 5 => INC_OP
  | 6 => DEC_OP
  | 7 => LEFT_OP
  | 8 => RIGHT_OP
  | 9 => LE_OP
  | 10 => GE_OP
  | 11 => EQ_OP
  | 12 => NE_OP
  | 13 => AND_OP
  | 14 => OR_OP
  | 15 => MUL_ASSIGN
  | 16 => DIV_ASSIGN
  | 17 => MOD_ASSIGN
  | 18 => ADD_ASSIGN
  | 19 => SUB_ASSIGN
  | 20 => LEFT_ASSIGN
  | 21 => RIGHT_ASSIGN
  | 22 => AND_ASSIGN
  | 23 => XOR_ASSIGN
  | 24 => OR_ASSIGN
  | 25 => TYPE_NAME
  | 26 => TYPEDEF
  | 27 => EXTERN
  | 28 => STATIC
  | 29 => AUTO
  | 30 => REGISTER
  | 31 => INLINE
  | 32 => RESTRICT
  | 33 => CHAR
  | 34 => SHORT
  | 35 => INT
  | 36 => LONG
  | 37 => SIGNED
  | 38 => UNSIGNED
  | 39 => FLOAT
  | 40 => DOUBLE
  | 41 => CONST
  | 42 => VOLATILE
  | 43 => VOID
  | 44 => BOOL
  | 45 => COMPLEX
  | 46 => IMAGINARY
  | 47 => STRUCT
  | 48 => UNION
  | 49 => ENUM
  | 50 => ELLIPSIS
  | 51 => CASE
  | 52 => DEFAULT
  | 53 => IF
  | 54 => ELSE
  | 55 => SWITCH
  | 56 => WHILE
  | 57 => DO
  | 58 => FOR
  | 59 => GOTO
  | 60 => CONTINUE
  | 61 => BREAK
  | 62 => RETURN
  | 63 => LPAREN
  | 64 => RPAREN
  | 65 => LBRACKET
  | 66 => RBRACKET
  | 67 => DOT
  | 68 => LBRACE
  | 69 => RBRACE
  | 70 => COMMA
  | 71 => AMPERSAND
  | 72 => STAR
  | 73 => PLUS
  | 74 => MINUS
  | 75 => TILDE
  | 76 => BANG
  | 77 => SLASH
  | 78 => PERCENT
  | 79 => LT
  | 80 => GT
  | 81 => CARET
  | 82 => PIPE
  | 83 => QUESTION
  | 84 => COLON
  | 85 => ASSIGN
  | 86 => SEMICOLON
  | _ => Unknown t'
  end.

Definition encode (kind : t) : nat :=
  match kind with
  | IDENTIFIER => 0
  | CONSTANT => 1
  | STRING_LITERAL => 2
  | SIZEOF => 3
  | PTR_OP => 4
  | INC_OP => 5
  | DEC_OP => 6
  | LEFT_OP => 7
  | RIGHT_OP => 8
  | LE_OP => 9
  | GE_OP => 10
  | EQ_OP => 11
  | NE_OP => 12
  | AND_OP => 13
  | OR_OP => 14
  | MUL_ASSIGN => 15
  | DIV_ASSIGN => 16
  | MOD_ASSIGN => 17
  | ADD_ASSIGN => 18
  | SUB_ASSIGN => 19
  | LEFT_ASSIGN => 20
  | RIGHT_ASSIGN => 21
  | AND_ASSIGN => 22
  | XOR_ASSIGN => 23
  | OR_ASSIGN => 24
  | TYPE_NAME => 25
  | TYPEDEF => 26
  | EXTERN => 27
  | STATIC => 28
  | AUTO => 29
  | REGISTER => 30
  | INLINE => 31
  | RESTRICT => 32
  | CHAR => 33
  | SHORT => 34
  | INT => 35
  | LONG => 36
  | SIGNED => 37
  | UNSIGNED => 38
  | FLOAT => 39
  | DOUBLE => 40
  | CONST => 41
  | VOLATILE => 42
  | VOID => 43
  | BOOL => 44
  | COMPLEX => 45
  | IMAGINARY => 46
  | STRUCT => 47
  | UNION => 48
  | ENUM => 49
  | ELLIPSIS => 50
  | CASE => 51
  | DEFAULT => 52
  | IF => 53
  | ELSE => 54
  | SWITCH => 55
  | WHILE => 56
  | DO => 57
  | FOR => 58
  | GOTO => 59
  | CONTINUE => 60
  | BREAK => 61
  | RETURN => 62
  | LPAREN => 63
  | RPAREN => 64
  | LBRACKET => 65
  | RBRACKET => 66
  | DOT => 67
  | LBRACE => 68
  | RBRACE => 69
  | COMMA => 70
  | AMPERSAND => 71
  | STAR => 72
  | PLUS => 73
  | MINUS => 74
  | TILDE => 75
  | BANG => 76
  | SLASH => 77
  | PERCENT => 78
  | LT => 79
  | GT => 80
  | CARET => 81
  | PIPE => 82
  | QUESTION => 83
  | COLON => 84
  | ASSIGN => 85
  | SEMICOLON => 86
  | Unknown t' => t'
  end.

Lemma encode_decode (t' : nat)
  : encode (decode t') = t'.
Proof.
  do 87 (destruct t' as [ | t']; [reflexivity | ]).
  reflexivity.
Qed.

End C99TokenKind.
