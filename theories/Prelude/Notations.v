Require Import PnV.Prelude.SfLib.

Reserved Notation "f '.[' x ']'" (left associativity, at level 1, format "f  .[ x ]").
Reserved Infix ".@" (left associativity, at level 10).

Reserved Infix "≝" (no associativity, at level 100).
Reserved Infix "==" (no associativity, at level 70).
Reserved Infix "≡" (no associativity, at level 70).
Reserved Infix "≡ₐ" (no associativity, at level 70).
Reserved Infix "≡ₑ" (no associativity, at level 70).
Reserved Infix "≈" (no associativity, at level 70).
Reserved Infix "≅" (no associativity, at level 70).
Reserved Infix "≃" (no associativity, at level 70).

Reserved Infix "≠" (no associativity, at level 70).

Reserved Infix "=<" (no associativity, at level 70).
Reserved Infix "⪳" (no associativity, at level 70).
Reserved Infix "⪵" (no associativity, at level 70).
Reserved Infix "≦" (no associativity, at level 70).
Reserved Infix "≨" (no associativity, at level 70).
Reserved Infix "≺" (no associativity, at level 70).
Reserved Infix "≼" (no associativity, at level 70).

Reserved Infix "≈ₜ" (no associativity, at level 70).
Reserved Infix "≳ₜ" (no associativity, at level 70).
Reserved Infix "≲ₜ" (no associativity, at level 70).
Reserved Infix "≃ₜ" (no associativity, at level 70).
Reserved Infix "≈ᵇ" (no associativity, at level 70).

Reserved Infix "≦ᵣ" (no associativity, at level 70).
Reserved Infix "=ᵣ" (no associativity, at level 70).
Reserved Infix "<ᵣ" (no associativity, at level 70).

Reserved Infix "⊑" (no associativity, at level 70).

Reserved Infix "\in" (no associativity, at level 70).
Reserved Infix "\subseteq" (no associativity, at level 70).

Reserved Infix "∈" (no associativity, at level 70).
Reserved Infix "⊆" (no associativity, at level 70).
Reserved Infix "∉" (no associativity, at level 70).

Reserved Infix "$" (right associativity, at level 100).
Reserved Infix ">>=" (left associativity, at level 90).
Reserved Infix ">=>" (right associativity, at level 45).
Reserved Infix "!!" (left associativity, at level 25).

Reserved Infix "⊢" (no associativity, at level 65).
Reserved Infix "⊨" (no associativity, at level 65).
Reserved Infix "⊧" (no associativity, at level 65).
Reserved Infix "⊬" (no associativity, at level 65).
Reserved Infix "⊭" (no associativity, at level 65).

Reserved Infix "=~=" (no associativity, at level 70).

Notation " '⟪' x ':' t '⟫' " := (NW (fun x : unit => match x with tt => t end)) (x name, t at level 200, no associativity, at level 0) : type_scope.

Reserved Notation " '`[' A '->' B ']' " (A at level 0, B at level 0, no associativity, at level 0, format "`[ A  ->  B ]").

Reserved Infix "~~>" (no associativity, at level 95).
Reserved Infix "~~>*" (no associativity, at level 95).
Reserved Infix "~~>⁺" (no associativity, at level 95).

Reserved Notation " src '~~~[' w ']~~>' tgt " (at level 70, no associativity).
Reserved Notation " src '---[' p ']-->' tgt " (at level 70, no associativity).
Reserved Notation " src '===[' t ']==>' tgt " (at level 70, no associativity).
Reserved Notation " src '~~~[' walk ']~~>*' tgt " (at level 70, no associativity).
Reserved Notation " src '---[' path ']-->*' tgt " (at level 70, no associativity).
Reserved Notation " src '===[' trail ']==>*' tgt " (at level 70, no associativity).

Reserved Notation " src '~~~[' w ']~~>*('  G  ')' tgt " (G at level 10, at level 70, no associativity).
Reserved Notation " src '---[' p ']-->*('  G  ')' tgt " (G at level 10, at level 70, no associativity).
Reserved Notation " src '===[' t ']==>*('  G  ')' tgt " (G at level 10, at level 70, no associativity).

Reserved Notation "Gamma '∋' x '⦂' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊧' M '⦂' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊢' M '⦂' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊢' M '=' N '⦂' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊢' M '⇉' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊢' M '⇇' A" (at level 65, no associativity).

Reserved Infix "~>β" (at level 70, no associativity).
Reserved Infix "~>β₁" (at level 70, no associativity).
Reserved Infix "~>βₐ" (at level 70, no associativity).
Reserved Infix "~>η" (at level 70, no associativity).
Reserved Infix "~>β*" (at level 70, no associativity).
Reserved Infix "~>η*" (at level 70, no associativity).
Reserved Infix "~>β₀" (at level 70, no associativity).
Reserved Infix "~>β₀*" (at level 70, no associativity).

Reserved Notation "Gamma '⊢' M '~>β' N '⦂' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊢' M '~>η' N '⦂' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊢' M '~>β*' N '⦂' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊢' M '~>η*' N '⦂' A" (at level 65, no associativity).
Reserved Notation "Gamma '⊢' M '~~>' N '⦂' A" (at level 65, no associativity).

Reserved Infix "⟿[  labels  ]" (at level 70, no associativity).
Reserved Infix "⟿⁺[  labels  ]" (at level 70, no associativity).
Reserved Infix "⟿*[  labels  ]" (at level 70, no associativity).

Reserved Infix "'⇒'" (at level 70, no associativity).
Reserved Infix "'⇒*'" (at level 70, no associativity).
Reserved Infix "⇒^[ n ]" (at level 70, no associativity).
Reserved Infix "'⇒rm'" (at level 70, no associativity).
Reserved Infix "'⇒rm*'" (at level 70, no associativity).

Reserved Infix " ∈* " (at level 70, no associativity).

Reserved Notation "↑ x" (at level 45, right associativity, format "↑ x").

Reserved Infix "∪" (at level 50, left associativity).
Reserved Infix "∩" (at level 50, left associativity).
Reserved Infix "⋃" (at level 50, left associativity).
Reserved Infix "⋂" (at level 50, left associativity).
Reserved Notation "∅" (at level 0, no associativity).

Declare Custom Entry math_mode.
Declare Scope math_scope.
Delimit Scope math_scope with math.

Reserved Notation "\( EXPR \)" (EXPR custom math_mode at level 10, at level 0, format "'\('  EXPR  '\)'").
(** Host terms include application and arithmetic, but stop before relations
    and logical connectives, which belong to the custom entry. *)
Notation "e" := e (e constr at level 50, in custom math_mode at level 0).
Notation "( e )" := e (in custom math_mode at level 0, e at level 10).

Reserved Notation "x = y" (in custom math_mode at level 2, no associativity).
Reserved Notation "x ≠ y" (in custom math_mode at level 2, no associativity).
Reserved Notation "x ∈ y" (in custom math_mode at level 2, no associativity).
Reserved Notation "¬ p" (in custom math_mode at level 3, right associativity).
Reserved Notation "p ∧ p'" (in custom math_mode at level 4, right associativity).
Reserved Notation "p ∨ p'" (in custom math_mode at level 5, right associativity).
Reserved Notation "p → p'" (in custom math_mode at level 8, right associativity).
Reserved Notation "p ↔ p'" (in custom math_mode at level 9, no associativity).
Reserved Notation "'∀' x , p" (in custom math_mode at level 10, x constr at level 0, p at level 10, right associativity).
Reserved Notation "'∃' x , p" (in custom math_mode at level 10, x constr at level 0, p at level 10, right associativity).

Notation "\( EXPR \)" := EXPR : math_scope.
