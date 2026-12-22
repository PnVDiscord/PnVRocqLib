Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Strings.String.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.X.
Require Import PnV.Data.HsOrd.
Require Import PnV.Control.Regex.
Require Import PnV.Control.CFGrammar.
Require Import PnV.System.VerifiedFrontend.
Require Export PnV.Applications.C99Token.

(** The complete 237-production C99 syntax grammar from Jutta Degener's
    https://www.quut.com/c/ANSI-C-grammar-y-1999.html, preserving the source
    production order and all 68 nonterminals and 87 terminals.  The only
    disambiguation is the usual preference to shift a dangling [else].

    This frontend consumes ASCII source after preprocessing.  The grammar's
    [TYPE_NAME] terminal is retained, but the stateless demonstration lexer
    classifies every identifier as [IDENTIFIER]; contextual typedef-name
    classification and C's semantic constraints are outside this example.
    Trigraphs, line splicing, and adjacent string-literal concatenation are
    likewise translation phases, not operations of this syntax frontend. *)

Module C99Syntax.

Definition production_rules : list (nat * list (nat + nat)) :=
  [ (0, [inr 0])
  ; (0, [inr 1])
  ; (0, [inr 2])
  ; (0, [inr 63; inl 19; inr 64])
  ; (1, [inl 0])
  ; (1, [inl 1; inr 65; inl 19; inr 66])
  ; (1, [inl 1; inr 63; inr 64])
  ; (1, [inl 1; inr 63; inl 2; inr 64])
  ; (1, [inl 1; inr 67; inr 0])
  ; (1, [inl 1; inr 4; inr 0])
  ; (1, [inl 1; inr 5])
  ; (1, [inl 1; inr 6])
  ; (1, [inr 63; inl 47; inr 64; inr 68; inl 51; inr 69])
  ; (1, [inr 63; inl 47; inr 64; inr 68; inl 51; inr 70; inr 69])
  ; (2, [inl 17])
  ; (2, [inl 2; inr 70; inl 17])
  ; (3, [inl 1])
  ; (3, [inr 5; inl 3])
  ; (3, [inr 6; inl 3])
  ; (3, [inl 4; inl 5])
  ; (3, [inr 3; inl 3])
  ; (3, [inr 3; inr 63; inl 47; inr 64])
  ; (4, [inr 71])
  ; (4, [inr 72])
  ; (4, [inr 73])
  ; (4, [inr 74])
  ; (4, [inr 75])
  ; (4, [inr 76])
  ; (5, [inl 3])
  ; (5, [inr 63; inl 47; inr 64; inl 5])
  ; (6, [inl 5])
  ; (6, [inl 6; inr 72; inl 5])
  ; (6, [inl 6; inr 77; inl 5])
  ; (6, [inl 6; inr 78; inl 5])
  ; (7, [inl 6])
  ; (7, [inl 7; inr 73; inl 6])
  ; (7, [inl 7; inr 74; inl 6])
  ; (8, [inl 7])
  ; (8, [inl 8; inr 7; inl 7])
  ; (8, [inl 8; inr 8; inl 7])
  ; (9, [inl 8])
  ; (9, [inl 9; inr 79; inl 8])
  ; (9, [inl 9; inr 80; inl 8])
  ; (9, [inl 9; inr 9; inl 8])
  ; (9, [inl 9; inr 10; inl 8])
  ; (10, [inl 9])
  ; (10, [inl 10; inr 11; inl 9])
  ; (10, [inl 10; inr 12; inl 9])
  ; (11, [inl 10])
  ; (11, [inl 11; inr 71; inl 10])
  ; (12, [inl 11])
  ; (12, [inl 12; inr 81; inl 11])
  ; (13, [inl 12])
  ; (13, [inl 13; inr 82; inl 12])
  ; (14, [inl 13])
  ; (14, [inl 14; inr 13; inl 13])
  ; (15, [inl 14])
  ; (15, [inl 15; inr 14; inl 14])
  ; (16, [inl 15])
  ; (16, [inl 15; inr 83; inl 19; inr 84; inl 16])
  ; (17, [inl 16])
  ; (17, [inl 3; inl 18; inl 17])
  ; (18, [inr 85])
  ; (18, [inr 15])
  ; (18, [inr 16])
  ; (18, [inr 17])
  ; (18, [inr 18])
  ; (18, [inr 19])
  ; (18, [inr 20])
  ; (18, [inr 21])
  ; (18, [inr 22])
  ; (18, [inr 23])
  ; (18, [inr 24])
  ; (19, [inl 17])
  ; (19, [inl 19; inr 70; inl 17])
  ; (20, [inl 16])
  ; (21, [inl 22; inr 86])
  ; (21, [inl 22; inl 23; inr 86])
  ; (22, [inl 25])
  ; (22, [inl 25; inl 22])
  ; (22, [inl 26])
  ; (22, [inl 26; inl 22])
  ; (22, [inl 37])
  ; (22, [inl 37; inl 22])
  ; (22, [inl 38])
  ; (22, [inl 38; inl 22])
  ; (23, [inl 24])
  ; (23, [inl 23; inr 70; inl 24])
  ; (24, [inl 39])
  ; (24, [inl 39; inr 85; inl 50])
  ; (25, [inr 26])
  ; (25, [inr 27])
  ; (25, [inr 28])
  ; (25, [inr 29])
  ; (25, [inr 30])
  ; (26, [inr 43])
  ; (26, [inr 33])
  ; (26, [inr 34])
  ; (26, [inr 35])
  ; (26, [inr 36])
  ; (26, [inr 39])
  ; (26, [inr 40])
  ; (26, [inr 37])
  ; (26, [inr 38])
  ; (26, [inr 44])
  ; (26, [inr 45])
  ; (26, [inr 46])
  ; (26, [inl 27])
  ; (26, [inl 34])
  ; (26, [inr 25])
  ; (27, [inl 28; inr 0; inr 68; inl 29; inr 69])
  ; (27, [inl 28; inr 68; inl 29; inr 69])
  ; (27, [inl 28; inr 0])
  ; (28, [inr 47])
  ; (28, [inr 48])
  ; (29, [inl 30])
  ; (29, [inl 29; inl 30])
  ; (30, [inl 31; inl 32; inr 86])
  ; (31, [inl 26; inl 31])
  ; (31, [inl 26])
  ; (31, [inl 37; inl 31])
  ; (31, [inl 37])
  ; (32, [inl 33])
  ; (32, [inl 32; inr 70; inl 33])
  ; (33, [inl 39])
  ; (33, [inr 84; inl 20])
  ; (33, [inl 39; inr 84; inl 20])
  ; (34, [inr 49; inr 68; inl 35; inr 69])
  ; (34, [inr 49; inr 0; inr 68; inl 35; inr 69])
  ; (34, [inr 49; inr 68; inl 35; inr 70; inr 69])
  ; (34, [inr 49; inr 0; inr 68; inl 35; inr 70; inr 69])
  ; (34, [inr 49; inr 0])
  ; (35, [inl 36])
  ; (35, [inl 35; inr 70; inl 36])
  ; (36, [inr 0])
  ; (36, [inr 0; inr 85; inl 20])
  ; (37, [inr 41])
  ; (37, [inr 32])
  ; (37, [inr 42])
  ; (38, [inr 31])
  ; (39, [inl 41; inl 40])
  ; (39, [inl 40])
  ; (40, [inr 0])
  ; (40, [inr 63; inl 39; inr 64])
  ; (40, [inl 40; inr 65; inl 42; inl 17; inr 66])
  ; (40, [inl 40; inr 65; inl 42; inr 66])
  ; (40, [inl 40; inr 65; inl 17; inr 66])
  ; (40, [inl 40; inr 65; inr 28; inl 42; inl 17; inr 66])
  ; (40, [inl 40; inr 65; inl 42; inr 28; inl 17; inr 66])
  ; (40, [inl 40; inr 65; inl 42; inr 72; inr 66])
  ; (40, [inl 40; inr 65; inr 72; inr 66])
  ; (40, [inl 40; inr 65; inr 66])
  ; (40, [inl 40; inr 63; inl 43; inr 64])
  ; (40, [inl 40; inr 63; inl 46; inr 64])
  ; (40, [inl 40; inr 63; inr 64])
  ; (41, [inr 72])
  ; (41, [inr 72; inl 42])
  ; (41, [inr 72; inl 41])
  ; (41, [inr 72; inl 42; inl 41])
  ; (42, [inl 37])
  ; (42, [inl 42; inl 37])
  ; (43, [inl 44])
  ; (43, [inl 44; inr 70; inr 50])
  ; (44, [inl 45])
  ; (44, [inl 44; inr 70; inl 45])
  ; (45, [inl 22; inl 39])
  ; (45, [inl 22; inl 48])
  ; (45, [inl 22])
  ; (46, [inr 0])
  ; (46, [inl 46; inr 70; inr 0])
  ; (47, [inl 31])
  ; (47, [inl 31; inl 48])
  ; (48, [inl 41])
  ; (48, [inl 49])
  ; (48, [inl 41; inl 49])
  ; (49, [inr 63; inl 48; inr 64])
  ; (49, [inr 65; inr 66])
  ; (49, [inr 65; inl 17; inr 66])
  ; (49, [inl 49; inr 65; inr 66])
  ; (49, [inl 49; inr 65; inl 17; inr 66])
  ; (49, [inr 65; inr 72; inr 66])
  ; (49, [inl 49; inr 65; inr 72; inr 66])
  ; (49, [inr 63; inr 64])
  ; (49, [inr 63; inl 43; inr 64])
  ; (49, [inl 49; inr 63; inr 64])
  ; (49, [inl 49; inr 63; inl 43; inr 64])
  ; (50, [inl 17])
  ; (50, [inr 68; inl 51; inr 69])
  ; (50, [inr 68; inl 51; inr 70; inr 69])
  ; (51, [inl 50])
  ; (51, [inl 52; inl 50])
  ; (51, [inl 51; inr 70; inl 50])
  ; (51, [inl 51; inr 70; inl 52; inl 50])
  ; (52, [inl 53; inr 85])
  ; (53, [inl 54])
  ; (53, [inl 53; inl 54])
  ; (54, [inr 65; inl 20; inr 66])
  ; (54, [inr 67; inr 0])
  ; (55, [inl 56])
  ; (55, [inl 57])
  ; (55, [inl 60])
  ; (55, [inl 61])
  ; (55, [inl 62])
  ; (55, [inl 63])
  ; (56, [inr 0; inr 84; inl 55])
  ; (56, [inr 51; inl 20; inr 84; inl 55])
  ; (56, [inr 52; inr 84; inl 55])
  ; (57, [inr 68; inr 69])
  ; (57, [inr 68; inl 58; inr 69])
  ; (58, [inl 59])
  ; (58, [inl 58; inl 59])
  ; (59, [inl 21])
  ; (59, [inl 55])
  ; (60, [inr 86])
  ; (60, [inl 19; inr 86])
  ; (61, [inr 53; inr 63; inl 19; inr 64; inl 55])
  ; (61, [inr 53; inr 63; inl 19; inr 64; inl 55; inr 54; inl 55])
  ; (61, [inr 55; inr 63; inl 19; inr 64; inl 55])
  ; (62, [inr 56; inr 63; inl 19; inr 64; inl 55])
  ; (62, [inr 57; inl 55; inr 56; inr 63; inl 19; inr 64; inr 86])
  ; (62, [inr 58; inr 63; inl 60; inl 60; inr 64; inl 55])
  ; (62, [inr 58; inr 63; inl 60; inl 60; inl 19; inr 64; inl 55])
  ; (62, [inr 58; inr 63; inl 21; inl 60; inr 64; inl 55])
  ; (62, [inr 58; inr 63; inl 21; inl 60; inl 19; inr 64; inl 55])
  ; (63, [inr 59; inr 0; inr 86])
  ; (63, [inr 60; inr 86])
  ; (63, [inr 61; inr 86])
  ; (63, [inr 62; inr 86])
  ; (63, [inr 62; inl 19; inr 86])
  ; (64, [inl 65])
  ; (64, [inl 64; inl 65])
  ; (65, [inl 66])
  ; (65, [inl 21])
  ; (66, [inl 22; inl 39; inl 67; inl 57])
  ; (66, [inl 22; inl 39; inl 57])
  ; (67, [inl 21])
  ; (67, [inl 67; inl 21])
  ].

Definition short_if_rule : nat * list (nat + nat) :=
  (61, [inr 53; inr 63; inl 19; inr 64; inl 55]).

Definition terminal_priority (t : nat) : option (nat * CFG.assoc) :=
  if Nat.eqb t 54 then Some (1, CFG.NonAssoc) else None.

Definition production_priority (rho : nat * list (nat + nat)) : option nat :=
  if Prelude.eqb rho short_if_rule then Some 0 else None.

Definition grammar : CFG.t nat nat :=
  CFG.mk nat nat (seq 0 68) (seq 0 87) production_rules 64 terminal_priority production_priority.

Definition terminal_names : list string :=
  [ "IDENTIFIER"%string
  ; "CONSTANT"%string
  ; "STRING_LITERAL"%string
  ; "SIZEOF"%string
  ; "PTR_OP"%string
  ; "INC_OP"%string
  ; "DEC_OP"%string
  ; "LEFT_OP"%string
  ; "RIGHT_OP"%string
  ; "LE_OP"%string
  ; "GE_OP"%string
  ; "EQ_OP"%string
  ; "NE_OP"%string
  ; "AND_OP"%string
  ; "OR_OP"%string
  ; "MUL_ASSIGN"%string
  ; "DIV_ASSIGN"%string
  ; "MOD_ASSIGN"%string
  ; "ADD_ASSIGN"%string
  ; "SUB_ASSIGN"%string
  ; "LEFT_ASSIGN"%string
  ; "RIGHT_ASSIGN"%string
  ; "AND_ASSIGN"%string
  ; "XOR_ASSIGN"%string
  ; "OR_ASSIGN"%string
  ; "TYPE_NAME"%string
  ; "TYPEDEF"%string
  ; "EXTERN"%string
  ; "STATIC"%string
  ; "AUTO"%string
  ; "REGISTER"%string
  ; "INLINE"%string
  ; "RESTRICT"%string
  ; "CHAR"%string
  ; "SHORT"%string
  ; "INT"%string
  ; "LONG"%string
  ; "SIGNED"%string
  ; "UNSIGNED"%string
  ; "FLOAT"%string
  ; "DOUBLE"%string
  ; "CONST"%string
  ; "VOLATILE"%string
  ; "VOID"%string
  ; "BOOL"%string
  ; "COMPLEX"%string
  ; "IMAGINARY"%string
  ; "STRUCT"%string
  ; "UNION"%string
  ; "ENUM"%string
  ; "ELLIPSIS"%string
  ; "CASE"%string
  ; "DEFAULT"%string
  ; "IF"%string
  ; "ELSE"%string
  ; "SWITCH"%string
  ; "WHILE"%string
  ; "DO"%string
  ; "FOR"%string
  ; "GOTO"%string
  ; "CONTINUE"%string
  ; "BREAK"%string
  ; "RETURN"%string
  ; "'('"%string
  ; "')'"%string
  ; "'['"%string
  ; "']'"%string
  ; "'.'"%string
  ; "'{'"%string
  ; "'}'"%string
  ; "','"%string
  ; "'&'"%string
  ; "'*'"%string
  ; "'+'"%string
  ; "'-'"%string
  ; "'~'"%string
  ; "'!'"%string
  ; "'/'"%string
  ; "'%'"%string
  ; "'<'"%string
  ; "'>'"%string
  ; "'^'"%string
  ; "'|'"%string
  ; "'?'"%string
  ; "':'"%string
  ; "'='"%string
  ; "';'"%string
  ].

Definition nonterminal_names : list string :=
  [ "primary_expression"%string
  ; "postfix_expression"%string
  ; "argument_expression_list"%string
  ; "unary_expression"%string
  ; "unary_operator"%string
  ; "cast_expression"%string
  ; "multiplicative_expression"%string
  ; "additive_expression"%string
  ; "shift_expression"%string
  ; "relational_expression"%string
  ; "equality_expression"%string
  ; "and_expression"%string
  ; "exclusive_or_expression"%string
  ; "inclusive_or_expression"%string
  ; "logical_and_expression"%string
  ; "logical_or_expression"%string
  ; "conditional_expression"%string
  ; "assignment_expression"%string
  ; "assignment_operator"%string
  ; "expression"%string
  ; "constant_expression"%string
  ; "declaration"%string
  ; "declaration_specifiers"%string
  ; "init_declarator_list"%string
  ; "init_declarator"%string
  ; "storage_class_specifier"%string
  ; "type_specifier"%string
  ; "struct_or_union_specifier"%string
  ; "struct_or_union"%string
  ; "struct_declaration_list"%string
  ; "struct_declaration"%string
  ; "specifier_qualifier_list"%string
  ; "struct_declarator_list"%string
  ; "struct_declarator"%string
  ; "enum_specifier"%string
  ; "enumerator_list"%string
  ; "enumerator"%string
  ; "type_qualifier"%string
  ; "function_specifier"%string
  ; "declarator"%string
  ; "direct_declarator"%string
  ; "pointer"%string
  ; "type_qualifier_list"%string
  ; "parameter_type_list"%string
  ; "parameter_list"%string
  ; "parameter_declaration"%string
  ; "identifier_list"%string
  ; "type_name"%string
  ; "abstract_declarator"%string
  ; "direct_abstract_declarator"%string
  ; "initializer"%string
  ; "initializer_list"%string
  ; "designation"%string
  ; "designator_list"%string
  ; "designator"%string
  ; "statement"%string
  ; "labeled_statement"%string
  ; "compound_statement"%string
  ; "block_item_list"%string
  ; "block_item"%string
  ; "expression_statement"%string
  ; "selection_statement"%string
  ; "iteration_statement"%string
  ; "jump_statement"%string
  ; "translation_unit"%string
  ; "external_declaration"%string
  ; "function_definition"%string
  ; "declaration_list"%string
  ].

End C99Syntax.

Module C99Lexical.

Definition characters (codes : list nat) : regex ascii :=
  XRe.chars (L.map ascii_of_nat codes).

Definition range (start : nat) (size : nat) : regex ascii :=
  characters (L.seq start size).

Definition alternatives : list (regex ascii) -> regex ascii :=
  L.fold_right Re.Union Re.Null.

Definition sequence : list (regex ascii) -> regex ascii :=
  L.fold_right Re.Append Re.Empty.

Definition optional : regex ascii -> regex ascii :=
  Re.Union Re.Empty.

Definition plus (e : regex ascii) : regex ascii :=
  Re.Append e (Re.Star e).

Definition word (s : string) : regex ascii :=
  sequence (L.map Re.Char (list_ascii_of_string s)).

Definition except (codes : list nat) : regex ascii :=
  characters (L.filter (fun n : nat => negb (L.existsb (Nat.eqb n) codes)) (L.seq 0 256)).

Definition decimal_digit : regex ascii :=
  range 48 10.

Definition octal_digit : regex ascii :=
  range 48 8.

Definition hexadecimal_digit : regex ascii :=
  alternatives [decimal_digit; range 65 6; range 97 6].

Definition identifier_start : regex ascii :=
  alternatives [range 65 26; range 97 26; Re.Char "_"%char].

Definition identifier : regex ascii :=
  Re.Append identifier_start (Re.Star (Re.Union identifier_start decimal_digit)).

Definition integer_suffix : regex ascii :=
  let unsigned := characters [85; 117] in
  let long := alternatives (L.map word ["l"; "L"; "ll"; "LL"]%string) in
  optional (Re.Union (Re.Append unsigned (optional long)) (Re.Append long (optional unsigned))).

Definition hexadecimal_prefix : regex ascii :=
  Re.Append (Re.Char "0"%char) (characters [88; 120]).

Definition integer : regex ascii :=
  Re.Append (alternatives [Re.Append (range 49 9) (Re.Star decimal_digit); Re.Append (Re.Char "0"%char) (Re.Star octal_digit); Re.Append hexadecimal_prefix (plus hexadecimal_digit)]) integer_suffix.

Definition exponent (markers : list nat) : regex ascii :=
  sequence [characters markers; optional (characters [43; 45]); plus decimal_digit].

Definition fractional (digit : regex ascii) : regex ascii :=
  Re.Union (sequence [plus digit; Re.Char "."%char; Re.Star digit]) (Re.Append (Re.Char "."%char) (plus digit)).

Definition floating : regex ascii :=
  let decimal := Re.Union (Re.Append (fractional decimal_digit) (optional (exponent [69; 101]))) (Re.Append (plus decimal_digit) (exponent [69; 101])) in
  let hexadecimal := sequence [hexadecimal_prefix; Re.Union (fractional hexadecimal_digit) (plus hexadecimal_digit); exponent [80; 112]] in
  Re.Append (Re.Union decimal hexadecimal) (optional (characters [70; 76; 102; 108])).

Definition escaped : regex ascii :=
  let simple := characters [39; 34; 63; 92; 97; 98; 102; 110; 114; 116; 118] in
  let octal := sequence [octal_digit; optional octal_digit; optional octal_digit] in
  let hexadecimal := Re.Append (Re.Char "x"%char) (plus hexadecimal_digit) in
  let universal := Re.Union (Re.Append (Re.Char "u"%char) (sequence (L.repeat hexadecimal_digit 4))) (Re.Append (Re.Char "U"%char) (sequence (L.repeat hexadecimal_digit 8))) in
  Re.Append (Re.Char (ascii_of_nat 92)) (alternatives [simple; octal; hexadecimal; universal]).

Definition quoted (quote : nat) (nonempty : bool) : regex ascii :=
  let body := Re.Union (except [10; 13; quote; 92]) escaped in
  sequence [optional (Re.Char "L"%char); Re.Char (ascii_of_nat quote); if nonempty then plus body else Re.Star body; Re.Char (ascii_of_nat quote)].

Definition whitespace : regex ascii :=
  plus (characters [9; 10; 11; 12; 13; 32]).

Definition line_comment : regex ascii :=
  Re.Append (word "//"%string) (Re.Star (except [10; 13])).

Definition block_comment : regex ascii :=
  sequence [word "/*"%string; Re.Star (Re.Union (except [42]) (Re.Append (plus (Re.Char "*"%char)) (except [42; 47]))); plus (Re.Char "*"%char); Re.Char "/"%char].

(** Each regular expression carries its token conversion, so extending the
    rule list cannot silently change the correspondence between lexer tags
    and grammar terminals.  [Some []] discards whitespace or a comment;
    [None] rejects preprocessing-only punctuators. *)

Definition keywords : list (string * nat) :=
  [ ("auto"%string, 29)
  ; ("break"%string, 61)
  ; ("case"%string, 51)
  ; ("char"%string, 33)
  ; ("const"%string, 41)
  ; ("continue"%string, 60)
  ; ("default"%string, 52)
  ; ("do"%string, 57)
  ; ("double"%string, 40)
  ; ("else"%string, 54)
  ; ("enum"%string, 49)
  ; ("extern"%string, 27)
  ; ("float"%string, 39)
  ; ("for"%string, 58)
  ; ("goto"%string, 59)
  ; ("if"%string, 53)
  ; ("inline"%string, 31)
  ; ("int"%string, 35)
  ; ("long"%string, 36)
  ; ("register"%string, 30)
  ; ("restrict"%string, 32)
  ; ("return"%string, 62)
  ; ("short"%string, 34)
  ; ("signed"%string, 37)
  ; ("sizeof"%string, 3)
  ; ("static"%string, 28)
  ; ("struct"%string, 47)
  ; ("switch"%string, 55)
  ; ("typedef"%string, 26)
  ; ("union"%string, 48)
  ; ("unsigned"%string, 38)
  ; ("void"%string, 43)
  ; ("volatile"%string, 42)
  ; ("while"%string, 56)
  ; ("_Bool"%string, 44)
  ; ("_Complex"%string, 45)
  ; ("_Imaginary"%string, 46)
  ].

Definition punctuators : list (string * option nat) :=
  [ ("["%string, Some 65)
  ; ("]"%string, Some 66)
  ; ("("%string, Some 63)
  ; (")"%string, Some 64)
  ; ("{"%string, Some 68)
  ; ("}"%string, Some 69)
  ; ("."%string, Some 67)
  ; ("->"%string, Some 4)
  ; ("++"%string, Some 5)
  ; ("--"%string, Some 6)
  ; ("&"%string, Some 71)
  ; ("*"%string, Some 72)
  ; ("+"%string, Some 73)
  ; ("-"%string, Some 74)
  ; ("~"%string, Some 75)
  ; ("!"%string, Some 76)
  ; ("/"%string, Some 77)
  ; ("%"%string, Some 78)
  ; ("<<"%string, Some 7)
  ; (">>"%string, Some 8)
  ; ("<"%string, Some 79)
  ; (">"%string, Some 80)
  ; ("<="%string, Some 9)
  ; (">="%string, Some 10)
  ; ("=="%string, Some 11)
  ; ("!="%string, Some 12)
  ; ("^"%string, Some 81)
  ; ("|"%string, Some 82)
  ; ("&&"%string, Some 13)
  ; ("||"%string, Some 14)
  ; ("?"%string, Some 83)
  ; (":"%string, Some 84)
  ; (";"%string, Some 86)
  ; ("..."%string, Some 50)
  ; ("="%string, Some 85)
  ; ("*="%string, Some 15)
  ; ("/="%string, Some 16)
  ; ("%="%string, Some 17)
  ; ("+="%string, Some 18)
  ; ("-="%string, Some 19)
  ; ("<<="%string, Some 20)
  ; (">>="%string, Some 21)
  ; ("&="%string, Some 22)
  ; ("^="%string, Some 23)
  ; ("|="%string, Some 24)
  ; (","%string, Some 70)
  ; ("#"%string, None)
  ; ("##"%string, None)
  ; ("<:"%string, Some 65)
  ; (":>"%string, Some 66)
  ; ("<%"%string, Some 68)
  ; ("%>"%string, Some 69)
  ; ("%:"%string, None)
  ; ("%:%:"%string, None)
  ].

Definition specifications : list (regex ascii * option (list nat)) :=
  L.map (fun entry : string * nat => (word (fst entry), Some [snd entry])) keywords ++ [(identifier, Some [0]); (integer, Some [1]); (floating, Some [1]); (quoted 39 true, Some [1]); (quoted 34 false, Some [2]); (whitespace, Some []); (line_comment, Some []); (block_comment, Some [])] ++ L.map (fun entry : string * option nat => (word (fst entry), option_map (fun t : nat => [t]) (snd entry))) punctuators.

Definition rules : list (regex ascii) :=
  L.map fst specifications.

Definition conversions : list (option (list nat)) :=
  Eval vm_compute in L.map snd specifications.

Corollary conversions_generated
  : L.map snd specifications = conversions.
Proof.
  reflexivity.
Qed.

Definition classify (lexeme : nat * list ascii) : option (list nat) :=
  match fst lexeme with
  | O => None
  | S tag => maybe None id (L.nth_error conversions tag)
  end.

Lemma classify_spec (lexeme : nat * list ascii)
  : classify lexeme = match fst lexeme with O => None | S tag => maybe None snd (L.nth_error specifications tag) end.
Proof.
  unfold classify. destruct (fst lexeme) as [ | tag]; [reflexivity | ].
  rewrite <- conversions_generated, L.nth_error_map.
  destruct (L.nth_error specifications tag); reflexivity.
Qed.

End C99Lexical.

Module C99Input <: FrontendInput.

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
  C99Syntax.grammar.

Definition rules : list (regex ascii) :=
  C99Lexical.rules.

Definition classify : (nat * list ascii) -> option (list T) :=
  C99Lexical.classify.

End C99Input.

Module C99TokenKinds <: FrontendTokenKinds C99Input.

Definition t : Type :=
  C99TokenKind.t.

Definition of_terminal : nat -> t :=
  C99TokenKind.decode.

Definition to_terminal : t -> nat :=
  C99TokenKind.encode.

Corollary to_of_terminal (t' : nat)
  : to_terminal (of_terminal t') = t'.
Proof.
  exact (C99TokenKind.encode_decode t').
Qed.

End C99TokenKinds.

Module C99Frontend := VerifiedFrontend C99Input.

(** A complete C99 translation unit: declaring [puts] directly keeps the
    example independent of a platform's header files and preprocessing. *)
Definition hello_world : string :=
  "extern int puts(const char *); int main(void) { puts(""Hello, world!""); return 0; }"%string.

Definition hello_world_characters : list ascii :=
  list_ascii_of_string hello_world.

(** Compute each table together with its provenance, so proving its origin
    does not run the generator a third time. Freeze only finite data; the
    compiled API interprets them with shared lookup tables and SN recursion. *)
Module C99Generated.

Import C99Frontend.Equality.

(** The uncompressed table is a logical reference. Only the executable
    binary table below is materialized, so no second DFA is stored. *)
Definition lexer_data : DFA.Table ascii :=
  LGS.build_data LGS.ascii_alphabet C99Input.rules.

Corollary lexer_data_generated
  : LGS.build_data LGS.ascii_alphabet C99Input.rules = lexer_data.
Proof.
  reflexivity.
Qed.

Definition lexer : DFA.t nat ascii :=
  DFA.table_to_dfa lexer_data.

Definition lexer_runtime_artifact : { data : DFA.RuntimeTable | DFA.compile_runtime N_of_ascii lexer_data = data }.
Proof.
  eexists. vm_compute. reflexivity.
Defined.

Definition lexer_runtime_data : DFA.RuntimeTable :=
  Eval vm_compute in proj1_sig lexer_runtime_artifact.

Corollary lexer_runtime_generated
  : DFA.compile_runtime N_of_ascii lexer_data = lexer_runtime_data.
Proof.
  exact (proj2_sig lexer_runtime_artifact).
Qed.

Definition parser_artifact : { data : PGS.BuildError nat nat + PGS.Parser nat nat | PGS.build C99Input.grammar = data }.
Proof.
  eexists. vm_compute. reflexivity.
Defined.

Definition parser_result : PGS.BuildError nat nat + PGS.Parser nat nat :=
  Eval vm_compute in proj1_sig parser_artifact.

Corollary parser_result_generated
  : PGS.build C99Input.grammar = parser_result.
Proof.
  exact (proj2_sig parser_artifact).
Qed.

Definition parser_data : PGS.Parser nat nat :=
  either (fun _ : PGS.BuildError nat nat => PGS.mk 0 [] []) id parser_result.

Definition parser_start : nat :=
  Eval vm_compute in parser_data.(PGS.start_state).

Corollary parser_starts
  : parser_data.(PGS.start_state) = parser_start.
Proof.
  reflexivity.
Qed.

Definition table : PGS.Parser nat nat :=
  parser_data.

#[local] Opaque lexer_data.

Corollary lexer_generated
  : LGS.prepare_ascii C99Input.rules = Some lexer.
Proof.
  unfold lexer, LGS.prepare_ascii.
  eapply LGS.prepare_from_runtime with (alphabet := LGS.ascii_alphabet) (rules := C99Input.rules) (encode := N_of_ascii) (data := lexer_data) (runtime := lexer_runtime_data).
  - exact lexer_data_generated.
  - exact lexer_runtime_generated.
  - vm_compute. reflexivity.
Qed.

Corollary parser_generated
  : PGS.build C99Input.grammar = inr parser_data.
Proof.
  rewrite parser_result_generated. reflexivity.
Qed.

Corollary table_generated
  : PGS.build C99Input.grammar = inr table.
Proof.
  exact parser_generated.
Qed.

Lemma table_normal
  : PGS.initial_termination table.
Proof.
  assert (CERTIFIED : maybe false (fun _ : PGS.initial_termination table => true) (PGS.generate_initial_certificate table) = true).
  { vm_compute. reflexivity. }
  destruct (PGS.generate_initial_certificate table) as [NORMAL | ].
  - exact NORMAL.
  - discriminate.
Qed.

Corollary parser_terminates
  : PGS.initial_termination parser_data.
Proof.
  exact table_normal.
Qed.

Definition runtime_artifact : { data : PGS.RuntimeTable nat nat | PGS.compile_runtime parser_data = data }.
Proof.
  eexists. rewrite <- @PGS.compile_runtime_ordered_spec with (N_HsOrd := C99Input.HsOrd_N) (T_HsOrd := C99Input.HsOrd_T). vm_compute. reflexivity.
Defined.

Definition runtime_data : PGS.RuntimeTable nat nat :=
  Eval vm_compute in proj1_sig runtime_artifact.

Corollary runtime_generated
  : PGS.compile_runtime parser_data = runtime_data.
Proof.
  exact (proj2_sig runtime_artifact).
Qed.

Definition terminal_encoder_artifact : { data : SymbolDictionary.Encoder (FactsAboutCFG.T_aug nat) | SymbolDictionary.compile_encoder (fst (fst runtime_data)) = data }.
Proof.
  eexists. vm_compute. reflexivity.
Defined.

Definition terminal_encoder_data : SymbolDictionary.Encoder (FactsAboutCFG.T_aug nat) :=
  Eval vm_compute in proj1_sig terminal_encoder_artifact.

Corollary terminal_encoder_generated
  : SymbolDictionary.compile_encoder (fst (fst runtime_data)) = terminal_encoder_data.
Proof.
  exact (proj2_sig terminal_encoder_artifact).
Qed.

Definition parser : PGS.PreparedParser nat nat :=
  PGS.mk_prepared_cached parser_data runtime_data runtime_generated parser_terminates.

Definition frontend : C99Frontend.PreparedFrontend :=
  C99Frontend.mk_frontend lexer parser lexer_generated table_generated.

Corollary frontend_generated
  : exists frontend' : C99Frontend.PreparedFrontend, C99Frontend.generate = inr frontend' /\ forall cs : list ascii, C99Frontend.run frontend cs = C99Frontend.run frontend' cs.
Proof.
  eapply C99Frontend.generated_run.
Qed.

End C99Generated.

(** Both public runners share the same generator and tables. The
    decorated leaves retain the token kind and source spelling. *)
Module C99Tokens := TokenFrontend C99Input C99Generated C99TokenKinds.

Module C99.

Include C99Tokens.Core.

Corollary run_string_erases (source : string)
  : fmap C99Tokens.erase (C99Tokens.run_string source) = run_string source.
Proof.
  exact (C99Tokens.run_erases (list_ascii_of_string source)).
Qed.

End C99.

(* The example must execute without unfolding generation or preparation. *)
#[local] Opaque LGS.build_data LGS.build LGS.prepare LGS.prepare_ascii DFA.compile_runtime.
#[local] Opaque PGS.build PGS.prepare PGS.build_prepared PGS.generate_initial_certificate PGS.compile_runtime.
#[local] Opaque SymbolDictionary.compile_encoder.
#[local] Opaque C99Generated.lexer_data C99Generated.parser_data.

Definition hello_world_lexemes : option (list (nat * string)) :=
  option_map (L.map (fun lexeme : nat * list ascii => (fst lexeme, string_of_list_ascii (snd lexeme)))) (C99.lexer hello_world_characters).

Theorem hello_world_parsed
  : exists tau : FactsAboutCFG.raw_parse_tree nat nat, C99.run hello_world_characters = inr tau /\ C99.source_parse_tree hello_world_characters tau.
Proof.
  assert (ACCEPTED : either (fun _ : C99.Failure => false) (fun _ : FactsAboutCFG.raw_parse_tree nat nat => true) (C99.run hello_world_characters) = true).
  { vm_compute. reflexivity. }
  destruct (C99.run hello_world_characters) as [error | tau] eqn: RUN; [discriminate | exists tau].
  split; [reflexivity | eapply C99.run_sound; exact RUN].
Qed.

Import FactsAboutCFG.

#[local] Set Printing Depth 1000.

Eval compute in hello_world_lexemes.
Eval compute in either (fun _ : C99Tokens.Core.Failure => None) (fun tau : C99Tokens.tree => Some (C99Tokens.tokens tau)) (C99Tokens.run_string hello_world).
Eval compute in C99Tokens.run_string hello_world.
