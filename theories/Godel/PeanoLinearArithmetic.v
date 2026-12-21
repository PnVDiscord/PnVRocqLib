Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Classes.Morphisms.
Require Import Stdlib.setoid_ring.Ring.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Control.Monad.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.LinearArithmetic.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoPrograms.

Import ListNotations.
Import FolNotations.
Import FolHilbert.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Lemma _PA_le_of_reverse_lt (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith) (t''' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (LE : Gamma ⊢ Le t'' t''')
  (LT : E.insert (Lt t' t) Gamma ⊢ Lt t''' t'')
  : Gamma ⊢ Le t t'.
Proof.
  apply ImplicationE with (A := Neg_frm (Lt t' t)).
  - eapply extend_proves; [exact EXTENDS | eapply PA_not_lt_le].
  - apply NegationI. apply ContradictionI with (A := Lt t'' t'').
    + eapply ImplicationE; [ | exact LT]. eapply proves_insert.
      eapply ImplicationE; [ | exact LE]. eapply extend_proves; [exact EXTENDS | eapply PA_le_lt_trans].
    + eapply proves_insert. eapply extend_proves; [exact EXTENDS | eapply PA_lt_irrefl].
Qed.

Lemma PA_le_add_cancel_l (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (t'' : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (LE : Gamma ⊢ Le (Plus t'' t) (Plus t'' t'))
  : Gamma ⊢ Le t t'.
Proof.
  eapply _PA_le_of_reverse_lt; [exact EXTENDS | exact LE | ].
  apply ImplicationE with (A := Lt t' t); [ | apply proves_insert_hyp].
  apply proves_insert. eapply extend_proves; [exact EXTENDS | apply PA_add_lt_mono_l].
Qed.

Lemma PA_round_le (Gamma : ensemble (frm L_arith)) (t : trm L_arith) (t' : trm L_arith) (m : trm L_arith) (r : trm L_arith)
  (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma)
  (BOUND : Gamma ⊢ Lt r m)
  (LE : Gamma ⊢ Le (Mult t m) (Plus (Mult t' m) r))
  : Gamma ⊢ Le t t'.
Proof.
  eapply _PA_le_of_reverse_lt; [exact EXTENDS | exact LE | ].
  apply ImplicationE with (A := Lt (Plus (Mult t' m) r) (Plus (Mult t m) Zero)).
  - apply Lt_cong; [apply EquationI | ]. apply proves_insert.
    eapply extend_proves; [exact EXTENDS | ]. apply PA_from_Q. apply Q3_inst.
  - eapply PA_remainder_quotient_lt; [ | eapply proves_insert_hyp | ].
    + intros p IN. rewrite E.in_insert_iff. right. exact (EXTENDS p IN).
    + eapply proves_insert. exact BOUND.
Qed.

Module PeanoLinearArithmetic.

Import LinearArithmetic.
Import DoNotations.

#[local] Open Scope monad_scope.
#[local] Open Scope Z_scope.

Fixpoint read_trm (t : trm L_arith) {struct t} : option expr :=
  match t with
  | Var_trm x => Some (Var x)
  | Con_trm _ => Some (Lit 0)
  | Fun_trm Succ_sym (S_trms _ t _) => fmap (fun a => Add a (Lit 1)) (read_trm t)
  | Fun_trm Plus_sym (S_trms _ t (S_trms _ t' _)) => liftM2 Add (read_trm t) (read_trm t')
  | Fun_trm Mult_sym (S_trms _ t (S_trms _ t' _)) => liftM2 Mul (read_trm t) (read_trm t')
  | _ => None
  end.

Definition read_atom (phi : frm L_arith) : option formula :=
  match phi with
  | Rel_frm _ (S_trms _ t (S_trms _ t' _)) => liftM2 (Atom Less) (read_trm t) (read_trm t')
  | _ => None
  end.

Definition read_pa : frm L_arith -> option formula :=
  read_formula read_trm read_atom.

Definition check_pa_raw (phi : frm L_arith) (c : certificate) : bool :=
  maybe false (fun p => check true p c) (read_pa phi).

Definition supported_pa (phi : frm L_arith) : bool :=
  maybe false (fun p => match prepare true p with Some _ => true | None => false end) (read_pa phi).

(** A pair represents the difference of two natural number terms. *)
Definition difference_term : Type@{Set_u} :=
  trm L_arith * trm L_arith.

Definition balanced (u : difference_term) (v : difference_term) : Prop :=
  PA_eq (Plus (fst u) (snd v)) (Plus (snd u) (fst v)).

Definition inject (t : trm L_arith) : difference_term :=
  (t, Zero).

Definition add (u : difference_term) (v : difference_term) : difference_term :=
  (Plus (fst u) (fst v), Plus (snd u) (snd v)).

Definition opp (u : difference_term) : difference_term :=
  (snd u, fst u).

Definition sub (u : difference_term) (v : difference_term) : difference_term :=
  add u (opp v).

Definition mul (u : difference_term) (v : difference_term) : difference_term :=
  (Plus (Mult (fst u) (fst v)) (Mult (snd u) (snd v)), Plus (Mult (fst u) (snd v)) (Mult (snd u) (fst v))).

Definition zero : difference_term :=
  inject Zero.

Definition one : difference_term :=
  inject (Succ Zero).

#[local] Infix "≃ₚ" := balanced (at level 70, no associativity).
#[local] Infix "⊕ₚ" := add (at level 50, left associativity).
#[local] Infix "⊗ₚ" := mul (at level 40, left associativity).
#[local] Infix "⊖ₚ" := sub (at level 50, left associativity).

#[local]
Instance balanced_equiv
  : Equivalence balanced.
Proof.
  econs.
  - intros [a b]. unfold balanced. simpl. pa_ring.
  - intros [a b] [c d] EQ. unfold balanced in *. simpl in *.
    transitivity (Plus b c); [pa_ring | ]. rewrite <- EQ. pa_ring.
  - intros [a b] [c d] [e f] EQ EQ'. unfold balanced in *. simpl in *.
    apply ImplicationE with (A := Eqn_frm (Plus (Plus c d) (Plus a f)) (Plus (Plus c d) (Plus b e))); [apply PA_add_cancel_l | ].
    change (PA_eq (Plus (Plus c d) (Plus a f)) (Plus (Plus c d) (Plus b e))).
    transitivity (Plus (Plus a d) (Plus c f)); [pa_ring | ]. rewrite EQ, EQ'. pa_ring.
Qed.

#[local]
Instance add_balanced
  : Proper (balanced ==> balanced ==> balanced) add.
Proof.
  intros [a b] [c d] EQ [e f] [g h] EQ'. unfold balanced, add in *. simpl in *.
  transitivity (Plus (Plus a d) (Plus e h)); [pa_ring | ]. rewrite EQ, EQ'. pa_ring.
Qed.

#[local]
Instance opp_balanced
  : Proper (balanced ==> balanced) opp.
Proof.
  intros [a b] [c d] EQ. unfold balanced, opp in *. simpl in *. now symmetry.
Qed.

#[local]
Instance sub_balanced
  : Proper (balanced ==> balanced ==> balanced) sub.
Proof.
  intros a b EQ c d EQ'. unfold sub. now rewrite EQ, EQ'.
Qed.

Lemma mul_balance (u : difference_term) (u' : difference_term) (v : difference_term)
  (EQ : u ≃ₚ u')
  : u ⊗ₚ v ≃ₚ u' ⊗ₚ v.
Proof.
  destruct u as [a b], u' as [c d], v as [e f]. unfold balanced, mul in *. simpl in *.
  transitivity (Plus (Mult (Plus a d) e) (Mult (Plus b c) f)); [pa_ring | ].
  transitivity (Plus (Mult (Plus b c) e) (Mult (Plus a d) f)); [now rewrite EQ | pa_ring].
Qed.

Corollary mul_comm (u : difference_term) (v : difference_term)
  : u ⊗ₚ v ≃ₚ v ⊗ₚ u.
Proof.
  unfold balanced, mul. simpl. pa_ring.
Qed.

#[local]
Instance mul_balanced
  : Proper (balanced ==> balanced ==> balanced) mul.
Proof.
  intros a b EQ c d EQ'. transitivity (b ⊗ₚ c); [now apply mul_balance | ].
  rewrite mul_comm, mul_comm with (u := b). now apply mul_balance.
Qed.

(** Polynomial identities for differences reduce to PA identities for
    their cross sums. The ring tactic never inserts subtraction in PA. *)
Corollary difference_ring
  : ring_theory zero one add mul sub opp balanced.
Proof.
  econs; intros; unfold balanced, sub, mul, add, zero, one, inject, opp; simpl; pa_ring.
Qed.

Add Ring difference_ring_instance : difference_ring.

Definition literal (m : Z) : difference_term :=
  (numeral (Z.to_nat m), numeral (Z.to_nat (-m))).

Corollary _numeral_add (n : nat) (m : nat)
  : PA_eq (Plus (numeral n) (numeral m)) (numeral (n + m)).
Proof.
  apply PA_from_Q. apply Q_numeral_add.
Qed.

Corollary _numeral_mul (n : nat) (m : nat)
  : PA_eq (Mult (numeral n) (numeral m)) (numeral (n * m)).
Proof.
  apply PA_from_Q. apply Q_numeral_mul.
Qed.

Corollary _numeral_eq (n : nat) (m : nat)
  (EQ : n = m)
  : PA_eq (numeral n) (numeral m).
Proof.
  now subst m.
Qed.

Corollary literal_add (m : Z) (m' : Z)
  : literal (m + m') ≃ₚ literal m ⊕ₚ literal m'.
Proof.
  unfold balanced, literal, add. cbn [fst snd]. rewrite !_numeral_add. apply _numeral_eq. lia.
Qed.

Corollary literal_mul (m : Z) (m' : Z)
  : literal (m * m') ≃ₚ literal m ⊗ₚ literal m'.
Proof.
  unfold balanced, literal, mul. cbn [fst snd]. rewrite !_numeral_mul, !_numeral_add. apply _numeral_eq. nia.
Qed.

Corollary literal_opp (m : Z)
  : literal (-m) ≃ₚ opp (literal m).
Proof.
  unfold literal, opp. rewrite Z.opp_involutive. reflexivity.
Qed.

Corollary literal_nonnegative (m : Z)
  (GE : 0 <= m)
  : literal m = inject (numeral (Z.to_nat m)).
Proof.
  unfold literal. replace (Z.to_nat (-m)) with 0%nat by lia. reflexivity.
Qed.

Corollary literal_zero
  : literal 0 = zero.
Proof.
  reflexivity.
Qed.

Corollary literal_one
  : literal 1 = one.
Proof.
  reflexivity.
Qed.

Corollary literal_minus_one
  : literal (-1) = opp one.
Proof.
  reflexivity.
Qed.

Corollary inject_add (t : trm L_arith) (t' : trm L_arith)
  : inject (Plus t t') ≃ₚ inject t ⊕ₚ inject t'.
Proof.
  unfold balanced, inject, add. cbn [fst snd]. pa_ring.
Qed.

Corollary inject_mul (t : trm L_arith) (t' : trm L_arith)
  : inject (Mult t t') ≃ₚ inject t ⊗ₚ inject t'.
Proof.
  unfold balanced, inject, mul. cbn [fst snd]. pa_ring.
Qed.

Lemma inject_succ (t : trm L_arith)
  : inject (Succ t) ≃ₚ inject t ⊕ₚ one.
Proof.
  unfold balanced, add, one, inject. cbn [fst snd].
  assert (EQ : PA_eq (Succ t) (Plus t (Succ Zero))) by apply PA_succ_add_one.
  rewrite EQ. pa_ring.
Qed.

Fixpoint total (a : list Z) (ts : list (trm L_arith)) {struct a} : difference_term :=
  match a, ts with
  | m :: a', t :: ts' => literal m ⊗ₚ inject t ⊕ₚ total a' ts'
  | _, _ => zero
  end.

Definition read_row (ts : list (trm L_arith)) (r : row) : difference_term :=
  total r.(coeff) ts ⊖ₚ literal r.(bound).

Definition nonpositive (Gamma : ensemble (frm L_arith)) (u : difference_term) : Prop :=
  Gamma ⊢ Le (fst u) (snd u).

Definition readable (Gamma : ensemble (frm L_arith)) (ts : list (trm L_arith)) (r : row) : Prop :=
  nonpositive Gamma (read_row ts r).

Lemma total_scale (a : list Z) (ts : list (trm L_arith)) (m : Z)
  : total (map (Z.mul m) a) ts ≃ₚ literal m ⊗ₚ total a ts.
Proof.
  revert ts. induction a as [ | n a IH]; intros [ | t ts]; cbn [map total]; try ring.
  rewrite literal_mul, IH. ring.
Qed.

Lemma total_weighted (a : list Z) (a' : list Z) (ts : list (trm L_arith)) (m : Z) (m' : Z)
  (LEN : length a = length a')
  : total (weighted m m' a a') ts ≃ₚ literal m ⊗ₚ total a ts ⊕ₚ literal m' ⊗ₚ total a' ts.
Proof.
  revert ts a' LEN. induction a as [ | n a IH]; intros [ | t ts] [ | n' a'] LEN; try discriminate; cbn [weighted total]; try ring.
  injection LEN as LEN. rewrite literal_add, !literal_mul, IH by exact LEN. ring.
Qed.

Corollary read_scale (ts : list (trm L_arith)) (m : Z) (r : row)
  : read_row ts (scale m r) ≃ₚ literal m ⊗ₚ read_row ts r.
Proof.
  unfold read_row, scale. cbn. rewrite total_scale, literal_mul. ring.
Qed.

Lemma read_lin (ts : list (trm L_arith)) (m : Z) (m' : Z) (r : row) (r' : row) (r'' : row)
  (LIN : lin m m' r r' = Some r'')
  : read_row ts r'' ≃ₚ literal m ⊗ₚ read_row ts r ⊕ₚ literal m' ⊗ₚ read_row ts r'.
Proof.
  unfold lin in LIN. destruct (Nat.eqb (length r.(coeff)) (length r'.(coeff))) eqn: LEN; inv LIN.
  rewrite Nat.eqb_eq in LEN. unfold read_row. cbn. rewrite total_weighted with (LEN := LEN), literal_add, !literal_mul. ring.
Qed.

Lemma total_zero (ts : list (trm L_arith)) (a : list Z)
  (ZERO : forallb (Z.eqb 0) a = true)
  : total a ts ≃ₚ zero.
Proof.
  revert ts. induction a as [ | n a IH]; intros [ | t ts]; try reflexivity.
  cbn [forallb] in ZERO. rewrite andb_true_iff, Z.eqb_eq in ZERO. destruct ZERO as (<- & ZERO).
  cbn [total]. rewrite literal_zero, IH by exact ZERO. ring.
Qed.

Lemma total_round (a : list Z) (ts : list (trm L_arith)) (d : Z)
  (DIV : forallb (fun n => (n mod d =? 0)) a = true)
  (POS : 0 < d)
  : total a ts ≃ₚ total (map (fun n => n / d) a) ts ⊗ₚ literal d.
Proof.
  revert ts. induction a as [ | n a IH]; intros [ | t ts]; cbn [map total]; try ring.
  cbn [forallb] in DIV. rewrite andb_true_iff, Z.eqb_eq in DIV. destruct DIV as (MOD & DIV).
  assert (EQ : literal n ≃ₚ literal d ⊗ₚ literal (n / d)).
  { rewrite <- literal_mul. rewrite Z.div_mod with (a := n) (b := d) at 1 by lia.
    now rewrite MOD, Z.add_0_r.
  }
  rewrite EQ, IH by exact DIV. ring.
Qed.

Lemma read_round (ts : list (trm L_arith)) (d : Z) (r : row) (r' : row)
  (ROUND : round d r = Some r')
  : read_row ts r ≃ₚ read_row ts r' ⊗ₚ literal d ⊖ₚ literal (r.(bound) mod d).
Proof.
  unfold round in ROUND.
  destruct ((0 <? d) && forallb (fun n => (n mod d =? 0)) r.(coeff)) eqn: DIV; inv ROUND.
  rewrite andb_true_iff, Z.ltb_lt in DIV. destruct DIV as (POS & DIV).
  assert (EQ : literal r.(bound) ≃ₚ literal d ⊗ₚ literal (r.(bound) / d) ⊕ₚ literal (r.(bound) mod d)).
  { rewrite <- literal_mul, <- literal_add. now rewrite <- Z.div_mod by lia. }
  unfold read_row. cbn. rewrite EQ, total_round with (DIV := DIV) by exact POS. ring.
Qed.

Corollary read_strict (ts : list (trm L_arith)) (r : row)
  : read_row ts (strict r) ≃ₚ read_row ts r ⊕ₚ one.
Proof.
  unfold read_row, strict. cbn. unfold Z.sub. rewrite literal_add, literal_opp, literal_one. ring.
Qed.

Corollary _round_product (u : difference_term) (m : trm L_arith) (r : trm L_arith)
  : u ⊗ₚ inject m ⊖ₚ inject r ≃ₚ (Mult (fst u) m, Plus (Mult (snd u) m) r).
Proof.
  unfold balanced, sub, add, mul, opp, inject. cbn [fst snd]. pa_ring.
Qed.

Corollary _mul_product (u : difference_term) (m : trm L_arith)
  : inject m ⊗ₚ u ≃ₚ (Mult (fst u) m, Mult (snd u) m).
Proof.
  unfold balanced, mul, inject. cbn [fst snd]. pa_ring.
Qed.

Section IN_CONTEXT.

Context (Gamma : ensemble (frm L_arith)).
Context (EXTENDS : FolTheory.ofTheory PA_rec \subseteq Gamma).

Lemma transfer (u : difference_term) (v : difference_term)
  (EQ : u ≃ₚ v)
  (LE : nonpositive Gamma u)
  : nonpositive Gamma v.
Proof.
  destruct u as [a b], v as [c d]. unfold balanced in EQ. unfold nonpositive in *. cbn [fst snd] in *.
  apply PA_le_add_cancel_l with (t'' := b); [exact EXTENDS | ].
  apply ImplicationE with (A := Le (Plus a d) (Plus b d)).
  - apply Le_cong; [ | apply EquationI]. exact (extend_proves _ _ _ EXTENDS EQ).
  - apply ImplicationE with (A := Le a b); [ | exact LE].
    eapply extend_proves; [exact EXTENDS | apply PA_add_le_mono_r].
Qed.

Lemma add_nonpositive (u : difference_term) (v : difference_term)
  (LE : nonpositive Gamma u)
  (LE' : nonpositive Gamma v)
  : nonpositive Gamma (u ⊕ₚ v).
Proof.
  unfold nonpositive, add in *. cbn [fst snd].
  eapply ImplicationE with (A := Le (Plus (snd u) (fst v)) (Plus (snd u) (snd v))).
  - eapply ImplicationE with (A := Le (Plus (fst u) (fst v)) (Plus (snd u) (fst v))).
    + eapply extend_proves; [exact EXTENDS | apply PA_le_trans].
    + eapply ImplicationE; [ | exact LE]. eapply extend_proves; [exact EXTENDS | apply PA_add_le_mono_r].
  - eapply ImplicationE; [ | exact LE']. eapply extend_proves; [exact EXTENDS | apply PA_add_le_mono_l].
Qed.

Lemma mul_nonpositive (u : difference_term) (m : Z)
  (GE : 0 <= m)
  (LE : nonpositive Gamma u)
  : nonpositive Gamma (literal m ⊗ₚ u).
Proof.
  rewrite literal_nonnegative by exact GE. eapply transfer.
  - symmetry. apply _mul_product.
  - unfold nonpositive in *. cbn [fst snd]. eapply ImplicationE; [ | exact LE].
    eapply extend_proves; [exact EXTENDS | apply PA_le_mul_r].
Qed.

Lemma readable_lin (ts : list (trm L_arith)) (m : Z) (m' : Z) (r : row) (r' : row) (r'' : row)
  (GE : 0 <= m)
  (GE' : 0 <= m')
  (LE : readable Gamma ts r)
  (LE' : readable Gamma ts r')
  (LIN : lin m m' r r' = Some r'')
  : readable Gamma ts r''.
Proof.
  eapply transfer with (u := literal m ⊗ₚ read_row ts r ⊕ₚ literal m' ⊗ₚ read_row ts r').
  - symmetry. now apply read_lin.
  - apply add_nonpositive; now apply mul_nonpositive.
Qed.

Lemma readable_round (ts : list (trm L_arith)) (d : Z) (r : row) (r' : row)
  (LE : readable Gamma ts r)
  (ROUND : round d r = Some r')
  : readable Gamma ts r'.
Proof.
  assert (POS : 0 < d).
  { unfold round in ROUND. destruct (0 <? d) eqn: POS; [now rewrite Z.ltb_lt in POS | discriminate]. }
  assert (REM : 0 <= r.(bound) mod d < d) by now apply Z.mod_pos_bound.
  unfold readable, nonpositive. apply PA_round_le with (m := numeral (Z.to_nat d)) (r := numeral (Z.to_nat (r.(bound) mod d))); [exact EXTENDS | | ].
  - eapply extend_proves; [exact EXTENDS | ]. apply PA_from_Q. apply Q_numeral_lt. lia.
  - change (nonpositive Gamma (Mult (fst (read_row ts r')) (numeral (Z.to_nat d)), Plus (Mult (snd (read_row ts r')) (numeral (Z.to_nat d))) (numeral (Z.to_nat (r.(bound) mod d))))).
    eapply transfer; [ | exact LE]. rewrite read_round with (ROUND := ROUND).
    rewrite !literal_nonnegative by lia. apply _round_product.
Qed.

Lemma readable_close (ts : list (trm L_arith)) (r : row)
  (LE : readable Gamma ts r)
  (CLOSE : closes r = true)
  : Gamma ⊢ Bot_frm.
Proof.
  unfold closes in CLOSE. rewrite andb_true_iff, Z.ltb_lt in CLOSE. destruct CLOSE as (LT & ZERO).
  apply ContradictionI with (A := Le (numeral (Z.to_nat (-r.(bound)))) Zero).
  - change (nonpositive Gamma (inject (numeral (Z.to_nat (-r.(bound)))))).
    eapply transfer; [ | exact LE]. unfold read_row. rewrite total_zero by exact ZERO.
    rewrite <- literal_nonnegative by lia. rewrite literal_opp. ring.
  - eapply extend_proves; [exact EXTENDS | ]. apply PA_from_Q.
    apply Q_numeral_nlt with (m := 1%nat). lia.
Qed.

End IN_CONTEXT.

Definition check_pa_full_using_raw (policy : nat -> list row -> list Z) (phi : frm L_arith) (cs : list Residue.tree) : bool :=
  maybe false (fun p => Residue.check_full_using policy true p cs) (read_pa phi).

Definition search_pa_full_using (policy : nat -> list row -> list Z) (phi : frm L_arith) : option (list Z + list Residue.tree) := do
  'p <- read_pa phi;
  Residue.search_full_using policy true p.

Definition search_pa_full : frm L_arith -> option (list Z + list Residue.tree) :=
  search_pa_full_using Residue.uniform_policy.

Definition check_pa_full_columns_raw : frm L_arith -> list Residue.tree -> bool :=
  check_pa_full_using_raw Residue.column_moduli.

Definition search_pa_full_columns : frm L_arith -> option (list Z + list Residue.tree) :=
  search_pa_full_using Residue.column_moduli.

Fixpoint expression (a : expr) : difference_term :=
  match a with
  | Lit m => literal m
  | Var x => inject (Var_trm x)
  | Add a a' => expression a ⊕ₚ expression a'
  | Sub a a' => expression a ⊖ₚ expression a'
  | Mul a a' => expression a ⊗ₚ expression a'
  end.

Lemma expression_closed (a : expr) (m : Z)
  (CLOSED : closed a = Some m)
  : expression a ≃ₚ literal m.
Proof.
  revert m CLOSED. induction a as [m | x | a IH a' IH' | a IH a' IH' | a IH a' IH']; intros n CLOSED; cbn [closed expression] in *.
  - now inv CLOSED.
  - discriminate.
  - destruct (closed a), (closed a'); inv CLOSED. rewrite literal_add, IH, IH' by reflexivity. reflexivity.
  - destruct (closed a), (closed a'); inv CLOSED. unfold Z.sub. rewrite literal_add, literal_opp, IH, IH' by reflexivity. reflexivity.
  - destruct (closed a), (closed a'); inv CLOSED. rewrite literal_mul, IH, IH' by reflexivity. reflexivity.
Qed.

Corollary total_constant (ts : list (trm L_arith)) (n : nat)
  : total (repeat 0 n) ts ≃ₚ zero.
Proof.
  apply total_zero. induction n; simpl; auto.
Qed.

Lemma total_basis (ts : list (trm L_arith)) (i : nat) (t : trm L_arith)
  (LOOKUP : nth_error ts i = Some t)
  : total (basis (length ts) i) ts ≃ₚ inject t.
Proof.
  unfold basis. revert i LOOKUP. induction ts as [ | t' ts IH]; intros [ | i] LOOKUP; try discriminate.
  - injection LOOKUP as ->. cbn [length seq map]. rewrite <- seq_shift, map_map.
    change (one ⊗ₚ inject t ⊕ₚ total (map (fun _ : nat => 0) (seq 0 (length ts))) ts ≃ₚ inject t).
    rewrite map_const, total_constant. ring.
  - cbn [length seq map]. rewrite <- seq_shift, map_map.
    change (zero ⊗ₚ inject t' ⊕ₚ total (map (fun j => if Nat.eqb j i then 1 else 0) (seq 0 (length ts))) ts ≃ₚ inject t).
    cbn [nth_error] in LOOKUP. rewrite IH with (LOOKUP := LOOKUP). ring.
Qed.

Lemma row_variable (xs : list ivar) (i : nat) (x : ivar)
  (LOOKUP : nth_error xs i = Some x)
  : read_row (map Var_trm xs) (variable (length xs) i) ≃ₚ inject (Var_trm x).
Proof.
  unfold read_row, variable. cbn [coeff bound].
  rewrite <- length_map with (f := @Var_trm L_arith). rewrite total_basis with (t := Var_trm x), literal_zero; [ring | ].
  now rewrite nth_error_map, LOOKUP.
Qed.

Lemma linearize_expression (xs : list ivar) (a : expr) (r : row)
  (READ : linearize xs a = Some r)
  : read_row (map Var_trm xs) r ≃ₚ expression a.
Proof.
  revert r READ. induction a as [m | x | a IH a' IH' | a IH a' IH' | a IH a' IH']; intros r READ; cbn [linearize expression] in *.
  - inv READ. unfold read_row, constant. cbn [coeff bound]. rewrite total_constant, literal_opp. ring.
  - destruct (list_index x xs) as [i | ] eqn: INDEX; inv READ.
    apply row_variable. now apply list_index_sound.
  - destruct (linearize xs a) as [r' | ], (linearize xs a') as [r'' | ]; try discriminate.
    change (lin 1 1 r' r'' = Some r) in READ.
    rewrite read_lin with (LIN := READ), IH, IH', literal_one by reflexivity. ring.
  - destruct (linearize xs a) as [r' | ], (linearize xs a') as [r'' | ]; try discriminate.
    change (lin 1 (-1) r' r'' = Some r) in READ.
    rewrite read_lin with (LIN := READ), IH, IH', literal_one, literal_minus_one by reflexivity. ring.
  - destruct (closed a) as [m | ] eqn: CLOSED.
    + destruct (linearize xs a') as [r' | ]; inv READ.
      rewrite read_scale, expression_closed with (CLOSED := CLOSED), IH' by reflexivity. reflexivity.
    + destruct (closed a') as [m | ] eqn: CLOSED'; [ | discriminate]. destruct (linearize xs a) as [r' | ]; inv READ.
      rewrite read_scale, expression_closed with (CLOSED := CLOSED'), IH by reflexivity. ring.
Qed.

(** One induction on the reader serves both PA replay and interpretation in N. *)
Lemma _read_trm_ind (P : trm L_arith -> expr -> Prop) (t : trm L_arith) (a : expr)
  (VAR : forall x, P (Var_trm x) (Var x))
  (ZERO : P Zero (Lit 0))
  (SUCC : forall t, forall a, P t a -> P (Succ t) (Add a (Lit 1)))
  (PLUS : forall t, forall t', forall a, forall a', P t a -> P t' a' -> P (Plus t t') (Add a a'))
  (MULT : forall t, forall t', forall a, forall a', P t a -> P t' a' -> P (Mult t t') (Mul a a'))
  (READ : read_trm t = Some a)
  : P t a.
Proof.
  remember (trm_depth t) as n eqn: DEPTH.
  assert (BOUND : (trm_depth t <= n)%nat) by lia. clear DEPTH.
  revert t a READ BOUND.
  induction n as [ | n IH]; intros [x | f ts | []] b READ BOUND; try solve [inv READ; apply VAR | inv READ; exact ZERO].
  - simpl in BOUND. lia.
  - destruct f; revert READ BOUND; pattern ts; revert ts; eapply trms_caseS; intros t ts.
    + pattern ts. revert ts. apply trms_case0. intros READ BOUND. simpl in READ, BOUND.
      destruct (read_trm t) as [a | ] eqn: ARG; inv READ. apply SUCC. apply IH; [exact ARG | lia].
    + pattern ts. revert ts. eapply trms_caseS. intros t' ts. pattern ts. revert ts. apply trms_case0. intros READ BOUND.
      simpl in READ, BOUND. destruct (read_trm t) as [a | ] eqn: ARG; [ | discriminate].
      destruct (read_trm t') as [a' | ] eqn: ARG'; inv READ. apply PLUS; apply IH; first [assumption | lia].
    + pattern ts. revert ts. eapply trms_caseS. intros t' ts. pattern ts. revert ts. apply trms_case0. intros READ BOUND.
      simpl in READ, BOUND. destruct (read_trm t) as [a | ] eqn: ARG; [ | discriminate].
      destruct (read_trm t') as [a' | ] eqn: ARG'; inv READ. apply MULT; apply IH; first [assumption | lia].
Qed.

Lemma read_trm_spec (t : trm L_arith) (a : expr)
  (READ : read_trm t = Some a)
  : expression a ≃ₚ inject t.
Proof.
  eapply _read_trm_ind with (P := fun t => fun a => expression a ≃ₚ inject t); [ | | | | | exact READ].
  - intros x. reflexivity.
  - reflexivity.
  - intros t' a' IH. cbn [expression]. rewrite IH. symmetry. apply inject_succ.
  - intros t' t'' a' a'' IH IH'. cbn [expression]. rewrite IH, IH'. symmetry. apply inject_add.
  - intros t' t'' a' a'' IH IH'. cbn [expression]. rewrite IH, IH'. symmetry. apply inject_mul.
Qed.

Lemma comparison_row (xs : list ivar) (t : trm L_arith) (t' : trm L_arith) (a : expr) (a' : expr) (r : row)
  (READ : read_trm t = Some a)
  (READ' : read_trm t' = Some a')
  (LIN : binary (-1) (linearize xs a) (linearize xs a') = Some r)
  : read_row (map Var_trm xs) r ≃ₚ (t, t').
Proof.
  destruct (linearize xs a) as [u | ] eqn: R, (linearize xs a') as [u' | ] eqn: R'; try discriminate.
  change (lin 1 (-1) u u' = Some r) in LIN.
  rewrite read_lin with (LIN := LIN), linearize_expression with (READ := R), linearize_expression with (READ := R').
  rewrite read_trm_spec with (READ := READ), read_trm_spec with (READ := READ'), literal_one, literal_minus_one.
  transitivity (inject t ⊖ₚ inject t'); [ring | ].
  unfold balanced, sub, add, opp, inject. cbn [fst snd]. pa_ring.
Qed.

Corollary reversed_row (ts : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (r : row)
  (EQ : read_row ts r ≃ₚ (t, t'))
  : read_row ts (scale (-1) r) ≃ₚ (t', t).
Proof.
  rewrite read_scale, literal_minus_one, EQ. change (opp one ⊗ₚ (t, t') ≃ₚ opp (t, t')). ring.
Qed.

Lemma strict_row (ts : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (r : row)
  (EQ : read_row ts r ≃ₚ (t, t'))
  : read_row ts (strict r) ≃ₚ (Succ t, t').
Proof.
  rewrite read_strict, EQ. unfold balanced, add, one, inject. cbn [fst snd].
  assert (SUCC : PA_eq (Succ t) (Plus t (Succ Zero))) by apply PA_succ_add_one.
  rewrite SUCC. pa_ring.
Qed.

(** A branch may be opened after introducing further assumptions. This
    allows the second half of a product to reuse the first half's rows. *)
Definition rejected (ps : list (frm L_arith)) (ts : list (trm L_arith)) (bs : branches) : Prop :=
  forall ps', PA_context ps \subseteq PA_context ps' -> forall rs, In rs bs -> Forall (readable (PA_context ps') ts) rs -> PA_context ps' ⊢ Bot_frm.

Definition polar (sign : bool) (phi : frm L_arith) : frm L_arith :=
  if sign then phi else Neg_frm phi.

Corollary _ctx_insert (ps : list (frm L_arith)) (phi : frm L_arith)
  : PA_context ps \subseteq PA_context (phi :: ps).
Proof.
  intros psi IN. cbn [PA_context]. rewrite E.in_insert_iff. now right.
Qed.

Corollary _ctx_identity (ps : list (frm L_arith))
  : PA_context ps \subseteq PA_context ps.
Proof.
  now intros psi IN.
Qed.

Lemma rejected_weaken (ps : list (frm L_arith)) (ps' : list (frm L_arith)) (ts : list (trm L_arith)) (bs : branches) (bs' : branches)
  (REJECT : rejected ps ts bs)
  (SUB : PA_context ps \subseteq PA_context ps')
  (INCL : incl bs' bs)
  : rejected ps' ts bs'.
Proof.
  intros qs LE rs IN SAT. eapply REJECT with (rs := rs); [ | now apply INCL | exact SAT].
  intros phi MEM. apply LE. now apply SUB.
Qed.

Corollary readable_le (ps : list (frm L_arith)) (ts : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (r : row)
  (EQ : read_row ts r ≃ₚ (t, t'))
  (LE : PA_context ps ⊢ Le t t')
  : readable (PA_context ps) ts r.
Proof.
  eapply transfer with (u := (t, t')); [apply PA_context_extends | now symmetry | exact LE].
Qed.

Lemma readable_lt (ps : list (frm L_arith)) (ts : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (r : row)
  (EQ : read_row ts r ≃ₚ (t, t'))
  (LT : PA_context ps ⊢ Lt t t')
  : readable (PA_context ps) ts (strict r).
Proof.
  apply readable_le with (t := Succ t) (t' := t'); [now apply strict_row | ].
  eapply ImplicationE; [ | exact LT]. eapply extend_proves; [apply PA_context_extends | apply PA_lt_succ_le].
Qed.

Lemma readable_eq (ps : list (frm L_arith)) (ts : list (trm L_arith)) (t : trm L_arith) (t' : trm L_arith) (r : row)
  (EQ : read_row ts r ≃ₚ (t, t'))
  (EQUAL : PA_context ps ⊢ Eqn_frm t t')
  : readable (PA_context ps) ts r.
Proof.
  eapply readable_le; [exact EQ | ]. apply ImplicationE with (A := Le t t).
  - apply Le_cong; [apply EquationI | exact EQUAL].
  - eapply extend_proves; [apply PA_context_extends | apply PA_le_refl].
Qed.

Lemma reject_eq (ps : list (frm L_arith)) (ts : list (trm L_arith)) (sign : bool) (t : trm L_arith) (t' : trm L_arith) (r : row)
  (EQ : read_row ts r ≃ₚ (t, t'))
  (REJECT : rejected ps ts (split_atom sign Equal r))
  (HYP : PA_context ps ⊢ polar sign (Eqn_frm t t'))
  : PA_context ps ⊢ Bot_frm.
Proof.
  obtain REV with EQ by reversed_row. destruct sign; cbn [split_atom polar] in *.
  - apply REJECT with (rs := [r; scale (-1) r]); [apply _ctx_identity | now left | ].
    econs; [now eapply readable_eq with (EQ := EQ) | ]. econs; [ | econs].
    eapply readable_eq; [exact REV | now apply proves_symmetry].
  - apply DisjunctionE with (A := Lt t t') (B := Dis_frm (Eqn_frm t t') (Lt t' t)).
    + eapply extend_proves; [apply PA_context_extends | ]. apply PA_from_Q. apply Q9_inst.
    + apply REJECT with (ps' := Lt t t' :: ps) (rs := [strict r]); [apply _ctx_insert | now left | ].
      econs; [ | econs]. eapply readable_lt; [exact EQ | apply proves_insert_hyp].
    + apply DisjunctionE with (A := Eqn_frm t t') (B := Lt t' t); [apply proves_insert_hyp | | ].
      * apply ContradictionI with (A := Eqn_frm t t'); [apply proves_insert_hyp | ].
        apply proves_insert. now apply proves_insert.
      * apply REJECT with (ps' := Lt t' t :: Dis_frm (Eqn_frm t t') (Lt t' t) :: ps) (rs := [strict (scale (-1) r)]).
        { intros phi IN. apply _ctx_insert. now apply _ctx_insert. }
        { right. now left. }
        { econs; [ | econs]. eapply readable_lt; [exact REV | apply proves_insert_hyp]. }
Qed.

Lemma reject_lt (ps : list (frm L_arith)) (ts : list (trm L_arith)) (sign : bool) (t : trm L_arith) (t' : trm L_arith) (r : row)
  (EQ : read_row ts r ≃ₚ (t, t'))
  (REJECT : rejected ps ts (split_atom sign Less r))
  (HYP : PA_context ps ⊢ polar sign (Lt t t'))
  : PA_context ps ⊢ Bot_frm.
Proof.
  destruct sign; cbn [split_atom polar] in *.
  - apply REJECT with (rs := [strict r]); [apply _ctx_identity | now left | ].
    econs; [ | econs]. now eapply readable_lt with (EQ := EQ).
  - apply REJECT with (rs := [scale (-1) r]); [apply _ctx_identity | now left | ].
    econs; [ | econs]. apply readable_le with (t := t') (t' := t); [now apply reversed_row | ].
    eapply ImplicationE; [ | exact HYP]. eapply extend_proves; [apply PA_context_extends | apply PA_not_lt_le].
Qed.

Lemma rejected_product (ps : list (frm L_arith)) (ps' : list (frm L_arith)) (ts : list (trm L_arith)) (bs : branches) (bs' : branches) (rs : list row)
  (REJECT : rejected ps ts (product bs bs'))
  (SUB : PA_context ps \subseteq PA_context ps')
  (IN : In rs bs)
  (SAT : Forall (readable (PA_context ps') ts) rs)
  : rejected ps' ts bs'.
Proof.
  intros qs SUB' rs' IN' SAT'. apply REJECT with (rs := rs ++ rs').
  - intros phi MEM. apply SUB'. now apply SUB.
  - unfold product. rewrite in_flat_map. exists rs. split; [exact IN | now apply in_map].
  - rewrite Forall_app. split; [ | exact SAT']. rewrite Forall_forall in SAT |- *.
    intros r MEM. eapply extend_proves; [exact SUB' | now apply SAT].
Qed.

Lemma _not_imp (Gamma : ensemble (frm L_arith)) (phi : frm L_arith) (psi : frm L_arith)
  (HYP : Gamma ⊢ Neg_frm (Imp_frm phi psi))
  : Gamma ⊢ phi /\ Gamma ⊢ Neg_frm psi.
Proof.
  split.
  - apply NegationE. apply ContradictionI with (A := Imp_frm phi psi); [ | now apply proves_insert].
    apply ImplicationI. apply ContradictionE. apply ContradictionI with (A := phi); [apply proves_insert_hyp | ].
    apply proves_insert. apply proves_insert_hyp.
  - apply NegationI. apply ContradictionI with (A := Imp_frm phi psi); [ | now apply proves_insert].
    apply ImplicationI. apply proves_insert. apply proves_insert_hyp.
Qed.

Lemma _polar_neg (Gamma : ensemble (frm L_arith)) (phi : frm L_arith) (sign : bool)
  (HYP : Gamma ⊢ polar sign (Neg_frm phi))
  : Gamma ⊢ polar (negb sign) phi.
Proof.
  destruct sign; [exact HYP | ]. apply NegationE.
  apply ContradictionI with (A := Neg_frm phi); [apply proves_insert_hyp | now apply proves_insert].
Qed.

Lemma decompose_refutes (xs : list ivar) (phi : frm L_arith) (p : formula) (ps : list (frm L_arith)) (sign : bool) (bs : branches)
  (READ : read_pa phi = Some p)
  (SPLIT : decompose xs sign p = Some bs)
  (REJECT : rejected ps (map Var_trm xs) bs)
  (HYP : PA_context ps ⊢ polar sign phi)
  : PA_context ps ⊢ Bot_frm.
Proof.
  unfold read_pa in READ. revert p ps sign bs READ SPLIT REJECT HYP.
  induction phi as [[] ts | t t' | phi IH | phi IH psi IH' | x phi IH]; intros p ps sign bs READ SPLIT REJECT HYP.
  - revert READ HYP. pattern ts. revert ts. eapply trms_caseS. intros t ts. pattern ts. revert ts. eapply trms_caseS.
    intros t' ts. pattern ts. revert ts. apply trms_case0. intros READ HYP.
    simpl in READ. destruct (read_trm t) as [a | ] eqn: A; [ | discriminate].
    destruct (read_trm t') as [a' | ] eqn: A'; inv READ.
    cbn [decompose] in SPLIT. destruct (binary (-1) _ _) as [r | ] eqn: ROW; inv SPLIT.
    eapply reject_lt; [ | exact REJECT | exact HYP]. eapply comparison_row; [exact A | exact A' | exact ROW].
  - simpl in READ. destruct (read_trm t) as [a | ] eqn: A; [ | discriminate].
    destruct (read_trm t') as [a' | ] eqn: A'; inv READ.
    cbn [decompose] in SPLIT. destruct (binary (-1) _ _) as [r | ] eqn: ROW; inv SPLIT.
    eapply reject_eq; [ | exact REJECT | exact HYP]. eapply comparison_row; [exact A | exact A' | exact ROW].
  - cbn [read_formula] in READ. destruct (bot_bodyb phi) eqn: BODY.
    + inv READ. destruct sign; inv SPLIT.
      * eapply proves_alpha_proves; [exact HYP | now apply bot_bodyb_alpha].
      * apply REJECT with (rs := []); [apply _ctx_identity | now left | econs].
    + destruct (read_formula read_trm read_atom phi) as [q | ] eqn: Q; inv READ.
      eapply IH with (sign := negb sign); [reflexivity | exact SPLIT | exact REJECT | now apply _polar_neg].
  - cbn [read_formula] in READ. destruct (read_formula read_trm read_atom phi) as [q | ] eqn: Q; [ | discriminate].
    destruct (read_formula read_trm read_atom psi) as [q' | ] eqn: Q'; inv READ.
    destruct sign; cbn [decompose] in SPLIT; cbn [polar] in HYP.
    + destruct (decompose xs false q) as [bs' | ] eqn: LEFT; [ | discriminate].
      destruct (decompose xs true q') as [bs'' | ] eqn: RIGHT; inv SPLIT.
      assert (FIRST : PA_context ps ⊢ phi).
      { apply NegationE. eapply IH with (p := q) (sign := false) (ps := Neg_frm phi :: ps).
        - reflexivity.
        - exact LEFT.
        - eapply rejected_weaken; [exact REJECT | apply _ctx_insert | ]. intros rs IN. rewrite in_app_iff. now left.
        - apply proves_insert_hyp.
      }
      eapply IH' with (p := q') (sign := true); [reflexivity | exact RIGHT | | ].
      * eapply rejected_weaken; [exact REJECT | apply _ctx_identity | ]. intros rs IN. rewrite in_app_iff. now right.
      * eapply ImplicationE; [exact HYP | exact FIRST].
    + destruct (decompose xs true q) as [bs' | ] eqn: LEFT; [ | discriminate].
      destruct (decompose xs false q') as [bs'' | ] eqn: RIGHT; inv SPLIT.
      obtain (FIRST & SECOND) with HYP by _not_imp.
      eapply IH with (p := q) (sign := true); [reflexivity | exact LEFT | | exact FIRST].
      intros ps' SUB rs IN SAT. eapply IH' with (p := q') (sign := false); [reflexivity | exact RIGHT | | ].
      * eapply rejected_product; [exact REJECT | exact SUB | exact IN | exact SAT].
      * exact (extend_proves _ _ _ SUB SECOND).
  - discriminate.
Qed.

Definition pa_inconsistent (n : nat) (rs : list row) : Prop :=
  forall ps, forall ts, length ts = n -> Forall (readable (PA_context ps) ts) rs -> PA_context ps ⊢ Bot_frm.

Lemma leaf_inconsistent (n : nat) (rs : list row) (steps : list step)
  (CHECK : check_leaf n rs steps = true)
  : pa_inconsistent n rs.
Proof.
  intros ps ts LEN INIT. unfold check_leaf in CHECK. rewrite andb_true_iff in CHECK. destruct CHECK as (_ & RUN).
  eapply check_steps_ind; [ | | | exact INIT | exact RUN].
  - intros m m' r r' r'' LE LE' LIN. eapply readable_lin with (m := Z.of_N m) (m' := Z.of_N m'); [apply PA_context_extends | lia | lia | exact LE | exact LE' | exact LIN].
  - intros d r r' LE ROUND. eapply readable_round; [apply PA_context_extends | exact LE | exact ROUND].
  - intros r LE CLOSE. eapply readable_close; [apply PA_context_extends | exact LE | exact CLOSE].
Qed.

Lemma initial_lower_bounds (ps : list (frm L_arith)) (xs : list ivar)
  : Forall (readable (PA_context ps) (map Var_trm xs)) (lower_bounds (length xs)).
Proof.
  unfold lower_bounds. rewrite Forall_forall. intros r IN. rewrite in_map_iff in IN. destruct IN as (i & <- & IN).
  rewrite in_seq in IN. assert (LT : (i < length xs)%nat) by lia.
  rewrite <- nth_error_Some in LT. destruct (nth_error xs i) as [x | ] eqn: INDEX; [ | contradiction].
  apply readable_le with (t := Zero) (t' := Var_trm x).
  - apply reversed_row. exact (row_variable xs i x INDEX).
  - eapply extend_proves; [apply PA_context_extends | apply PA_zero_le].
Qed.

Lemma prepare_proves (phi : frm L_arith) (p : formula) (bs : branches)
  (READ : read_pa phi = Some p)
  (DEFINED : prepare true p = Some bs)
  (REJECT : forall rs, In rs bs -> pa_inconsistent (length (columns p)) rs)
  : FolTheory.ofTheory PA_rec ⊢ phi.
Proof.
  unfold prepare in DEFINED. destruct (decompose (columns p) false p) as [bs' | ] eqn: SPLIT; inv DEFINED.
  apply NegationE. eapply decompose_refutes with (ps := [Neg_frm phi]); [exact READ | exact SPLIT | | apply proves_insert_hyp].
  intros ps SUB rs IN SAT. apply REJECT with (rs := rs ++ lower_bounds (length (columns p))) (ts := map Var_trm (columns p)).
  - now apply in_map with (f := fun rs => rs ++ lower_bounds (length (columns p))).
  - apply length_map.
  - rewrite Forall_app. split; [exact SAT | apply initial_lower_bounds].
Qed.

Theorem check_pa_proves (phi : frm L_arith) (c : LinearArithmetic.certificate)
  (CHECK : check_pa_raw phi c = true)
  : FolTheory.ofTheory PA_rec ⊢ phi.
Proof.
  unfold check_pa_raw in CHECK. destruct (read_pa phi) as [p | ] eqn: READ; [ | discriminate].
  change (check true p c = true) in CHECK. unfold check in CHECK.
  destruct (prepare true p) as [bs | ] eqn: DEFINED; [ | discriminate].
  eapply prepare_proves; [exact READ | exact DEFINED | ]. intros rs IN.
  change (check_branches (length (columns p)) bs c = true) in CHECK.
  obtain (steps & LEAF) with CHECK IN by checked_leaf. now apply leaf_inconsistent with (steps := steps).
Qed.

Import LinearArithmetic.Residue.

#[local] Close Scope Z_scope.

Lemma PA_lt_numeral_cases (ps : list (frm L_arith)) (t : trm L_arith) (n : nat)
  (LT : PA_context ps ⊢ Lt t (numeral n))
  (CASE : forall i : nat, (i < n)%nat -> PA_context ps ⊢ Imp_frm (Eqn_frm t (numeral i)) Bot_frm)
  : PA_context ps ⊢ Bot_frm.
Proof.
  revert ps LT CASE. induction n as [ | n IH]; intros ps LT CASE.
  - eapply ContradictionI; [exact LT | ]. eapply extend_proves; [apply PA_context_extends | ]. apply PA_from_Q. apply Q7_inst.
  - eapply DisjunctionE with (A := Lt t (numeral n)) (B := Eqn_frm t (numeral n)).
    + eapply BiconditionalE1; [ | exact LT]. eapply extend_proves; [apply PA_context_extends | ]. apply PA_from_Q. apply Q8_inst.
    + apply IH with (ps := Lt t (numeral n) :: ps).
      * apply proves_insert_hyp.
      * intros i BOUND. apply proves_insert. apply CASE. lia.
    + eapply ImplicationE; [ | apply proves_insert_hyp]. apply proves_insert. apply CASE. lia.
Qed.

Lemma PA_division_cases (ps : list (frm L_arith)) (t : trm L_arith) (d : Z)
  (D : (0 < d)%Z)
  (CASE : forall z : Z, forall q : trm L_arith, (0 <= z < d)%Z -> PA_context (Eqn_frm t (Plus (Mult q (numeral (Z.to_nat d))) (numeral (Z.to_nat z))) :: ps) ⊢ Bot_frm)
  : PA_context ps ⊢ Bot_frm.
Proof.
  set (m := numeral (Z.to_nat d)). set (s := cons_subst 0 m (one_subst 1 t)).
  assert (DIV : PA_context ps ⊢ subst_frm s (division_frm (Var_trm 1))).
  { eapply extend_proves; [apply PA_context_extends | ]. eapply ImplicationE with (A := Lt Zero m).
    - exact (PA_division_at t m).
    - apply PA_from_Q. apply Q_numeral_lt with (n := 0%nat) (m := Z.to_nat d). lia.
  }
  unfold division_frm in DIV.
  eapply PA_Exs_subst_case with (s := s) (x := 2); [exact DIV | ]. intros q.
  eapply PA_Exs_subst_case with (s := cons_subst 2 q s) (x := 3) (p := Con_frm (Eqn_frm (Var_trm 1) (Plus (Mult (Var_trm 2) (Var_trm 0)) (Var_trm 3))) (Lt (Var_trm 3) (Var_trm 0))).
  - apply proves_insert_hyp.
  - intros r. eapply PA_lt_numeral_cases with (t := r) (n := Z.to_nat d).
    + eapply ConjunctionE2 with (A := Eqn_frm t (Plus (Mult q m) r)). apply proves_insert_hyp.
    + intros i LT. apply ImplicationI.
      assert (RANGE : (0 <= Z.of_nat i < d)%Z) by lia.
      assert (REFUTE : PA_context ps ⊢ Imp_frm (Eqn_frm t (Plus (Mult q m) (numeral i))) Bot_frm).
      { apply ImplicationI. pose proof (CASE (Z.of_nat i) q RANGE) as PROVE. rewrite Nat2Z.id in PROVE. exact PROVE. }
      eapply ImplicationE with (A := Eqn_frm t (Plus (Mult q m) (numeral i))).
      * do 3 apply proves_insert. exact REFUTE.
      * eapply proves_transitivity with (t2 := Plus (Mult q m) r).
        { apply proves_insert. eapply ConjunctionE1 with (B := Lt r m). apply proves_insert_hyp. }
        { apply Plus_cong; [apply EquationI | apply proves_insert_hyp]. }
Qed.

Definition recovered_by (ds : list Z) (rem : list Z) (qs : list (trm L_arith)) : list (trm L_arith) :=
  map (fun '(d, (z, q)) => Plus (Mult q (numeral (Z.to_nat d))) (numeral (Z.to_nat z))) (combine ds (combine rem qs)).

Definition distributed_by (ds : list Z) (ts : list (trm L_arith)) (rem : list Z) (qs : list (trm L_arith)) : list (frm L_arith) :=
  map (fun '(t, t') => Eqn_frm t t') (combine ts (recovered_by ds rem qs)).

Lemma PA_residue_cases_by (ps : list (frm L_arith)) (ts : list (trm L_arith)) (ds : list Z)
  (LENGTH : length ds = length ts)
  (POS : Forall (Z.lt 0) ds)
  (CASE : forall rem, forall qs, In rem (residues_by ds) -> length qs = length ts -> PA_context (distributed_by ds ts rem qs ++ ps) ⊢ Bot_frm)
  : PA_context ps ⊢ Bot_frm.
Proof.
  revert ts LENGTH CASE. induction POS as [ | d ds D POS IH]; intros [ | t ts] LENGTH CASE; try discriminate.
  - apply CASE with (rem := []) (qs := []); [now left | reflexivity].
  - injection LENGTH as LENGTH. apply IH with (ts := ts); [exact LENGTH | ].
    intros rem qs IN LEN. eapply PA_division_cases with (t := t) (d := d); [exact D | ].
    intros z q RANGE. apply CASE with (rem := z :: rem) (qs := q :: qs).
    + rewrite residues_by_spec in IN |- *. now econs.
    + now simpl; rewrite LEN.
Qed.

#[local] Open Scope Z_scope.

Corollary _ctx_prefix (ps : list (frm L_arith)) (qs : list (frm L_arith))
  : PA_context ps \subseteq PA_context (qs ++ ps).
Proof.
  induction qs as [ | q qs IH]; [apply _ctx_identity | ]. intros phi IN. apply _ctx_insert. now apply IH.
Qed.

Lemma recovered_equations_by (ds : list Z) (ts : list (trm L_arith)) (rem : list Z) (qs : list (trm L_arith)) (Gamma : ensemble (frm L_arith))
  (LENGTH : length ds = length ts)
  (SIZE : length rem = length ts)
  (LEN : length qs = length ts)
  (USED : forall phi, In phi (distributed_by ds ts rem qs) -> phi \in Gamma)
  : Forall2 (fun t => fun t' => Gamma ⊢ Eqn_frm t t') ts (recovered_by ds rem qs).
Proof.
  revert ds rem qs LENGTH SIZE LEN USED. induction ts as [ | t ts IH]; intros [ | d ds] [ | z rem] [ | q qs] LENGTH SIZE LEN USED; try discriminate; [econs | ].
  injection LENGTH as LENGTH. injection SIZE as SIZE. injection LEN as LEN. econs.
  - apply ByAssumption. apply USED. now left.
  - apply IH; [exact LENGTH | exact SIZE | exact LEN | ]. intros phi IN. apply USED. now right.
Qed.

Lemma total_cong (Gamma : ensemble (frm L_arith)) (ts : list (trm L_arith)) (ts' : list (trm L_arith)) (a : list Z)
  (EQ : Forall2 (fun t => fun t' => Gamma ⊢ Eqn_frm t t') ts ts')
  : Gamma ⊢ Eqn_frm (fst (total a ts)) (fst (total a ts')) /\ Gamma ⊢ Eqn_frm (snd (total a ts)) (snd (total a ts')).
Proof.
  revert a. induction EQ as [ | t t' ts ts' EQ REST IH]; intros [ | m a]; try solve [split; apply EquationI].
  pose proof (IH a) as (LEFT & RIGHT).
  cbn [total add mul inject fst snd]. split.
  - apply Plus_cong; [ | exact LEFT]. apply Plus_cong; [ | apply EquationI]. apply Mult_cong; [apply EquationI | exact EQ].
  - apply Plus_cong; [ | exact RIGHT]. apply Plus_cong; [apply EquationI | ]. apply Mult_cong; [apply EquationI | exact EQ].
Qed.

Lemma readable_cong (Gamma : ensemble (frm L_arith)) (ts : list (trm L_arith)) (ts' : list (trm L_arith)) (r : row)
  (EQ : Forall2 (fun t => fun t' => Gamma ⊢ Eqn_frm t t') ts ts')
  (LE : readable Gamma ts r)
  : readable Gamma ts' r.
Proof.
  pose proof (total_cong Gamma ts ts' r.(coeff) EQ) as (LEFT & RIGHT).
  eapply ImplicationE; [ | exact LE]. apply Le_cong; apply Plus_cong; try apply EquationI; assumption.
Qed.

(** Once the residue of each remaining term is fixed, substituting
    [t = q * d + z] multiplies its coefficient by [d] and moves
    the constant contribution to the bound. *)
Lemma total_recovered_by (a : list Z) (ds : list Z) (rem : list Z) (qs : list (trm L_arith))
  (POS : Forall (Z.lt 0) ds)
  (BOUNDS : Forall2 (fun d => fun z => 0 <= z < d) ds rem)
  (LEN : length rem = length qs)
  : total a (recovered_by ds rem qs) ≃ₚ total (scale_by ds a) qs ⊕ₚ literal (dot a rem).
Proof.
  revert a qs POS LEN. induction BOUNDS as [ | d z ds rem RANGE BOUNDS IH]; intros [ | m a] [ | q qs] POS LEN; try discriminate; cbn [scale_by total map recovered_by combine dot]; try rewrite literal_zero; try ring.
  injection LEN as LEN. rewrite Forall_cons_iff in POS. destruct POS as (D & POS).
  unfold recovered_by, scale_by in IH. rewrite IH by assumption.
  rewrite literal_add, !literal_mul, inject_add, inject_mul.
  rewrite literal_nonnegative with (m := d) by lia. rewrite literal_nonnegative with (m := z) by lia. ring.
Qed.

Lemma recovered_row_by (t : trm L_arith) (ds : list Z) (rem : list Z) (qs : list (trm L_arith)) (r : row)
  (POS : Forall (Z.lt 0) ds)
  (BOUNDS : Forall2 (fun d => fun z => 0 <= z < d) ds rem)
  (LEN : length rem = length qs)
  (WIDTH : length r.(coeff) = S (length qs))
  : read_row (t :: recovered_by ds rem qs) r ≃ₚ read_row (t :: qs) (instantiate_by ds rem r).
Proof.
  destruct r as [[ | m a] b]; [discriminate | ]. unfold read_row, instantiate_by, head. cbn [coeff bound hd tl total].
  rewrite total_recovered_by with (POS := POS) (BOUNDS := BOUNDS) (LEN := LEN).
  unfold Z.sub. rewrite literal_add, literal_opp. ring.
Qed.

Lemma drop_row (ps : list (frm L_arith)) (t : trm L_arith) (ts : list (trm L_arith)) (a : list Z) (b : Z)
  (LE : readable (PA_context ps) (t :: ts) (mkRow (0 :: a) b))
  : readable (PA_context ps) ts (mkRow a b).
Proof.
  eapply transfer; [apply PA_context_extends | | exact LE].
  unfold read_row. cbn [coeff bound total]. rewrite literal_zero. ring.
Qed.

Lemma _ctx_member (ps : list (frm L_arith)) (phi : frm L_arith)
  (IN : In phi ps)
  : phi \in PA_context ps.
Proof.
  induction ps as [ | psi ps IH]; [contradiction | ].
  cbn [PA_context]. rewrite E.in_insert_iff. destruct IN as [<- | IN]; [now left | ]. right. now apply IH.
Qed.

Section REPLAY.

Context (policy : nat -> list row -> list Z).
Hypothesis COVER : covers policy.

Lemma children_inconsistent_using (n : nat) (rs : list row)
  (WIDTH : width (S n) rs)
  (CHILD : forall rem, In rem (residues_by (policy n (normalized rs))) -> pa_inconsistent n (child_by (policy n (normalized rs)) rem (normalized rs)))
  : pa_inconsistent (S n) rs.
Proof.
  intros ps [ | t ts] LEN INIT; [discriminate | ]. injection LEN as <-.
  obtain W with WIDTH by normalized_width. obtain [LENGTH POS] with W by COVER.
  set (ds := policy (length ts) (normalized rs)) in *.
  eapply PA_residue_cases_by with (ts := ts) (ds := ds); [exact LENGTH | exact POS | ]. intros rem qs IN LEN.
  set (ps' := distributed_by ds ts rem qs ++ ps). obtain SIZE with IN by residues_by_size.
  assert (EQ : Forall2 (fun t => fun t' => PA_context ps' ⊢ Eqn_frm t t') (t :: ts) (t :: recovered_by ds rem qs)).
  { econs; [apply EquationI | ]. apply recovered_equations_by; [exact LENGTH | congruence | exact LEN | ].
    intros phi MEM. apply _ctx_member. unfold ps'. rewrite in_app_iff. now left.
  }
  apply CHILD with (rem := rem) (ts := qs); [exact IN | exact LEN | ]. rewrite residues_by_spec in IN.
  eapply child_preserves_by with (P' := readable (PA_context ps') (t :: qs)); [exact LENGTH | exact WIDTH | exact INIT | | | | | ].
  - intros m r r' LE ROUND. eapply readable_round; [apply PA_context_extends | exact LE | exact ROUND].
  - intros r SIZE' LE. eapply transfer with (u := read_row (t :: recovered_by ds rem qs) r); [apply PA_context_extends | | ].
    + apply recovered_row_by; [exact POS | exact IN | congruence | congruence].
    + eapply readable_cong; [exact EQ | ]. eapply extend_proves; [apply _ctx_prefix | exact LE].
  - intros m r r' LE ROUND. eapply readable_round; [apply PA_context_extends | exact LE | exact ROUND].
  - intros r r' r'' LE LE' LIN. eapply readable_lin with (m := 1) (m' := 1); [apply PA_context_extends | lia | lia | exact LE | exact LE' | exact LIN].
  - intros a b LE. now apply drop_row with (t := t).
Qed.

End REPLAY.

Theorem check_pa_full_proves_using (policy : nat -> list row -> list Z) (phi : frm L_arith) (cs : list Residue.tree)
  (COVER : covers policy)
  (CHECK : check_pa_full_using_raw policy phi cs = true)
  : FolTheory.ofTheory PA_rec ⊢ phi.
Proof.
  unfold check_pa_full_using_raw in CHECK. destruct (read_pa phi) as [p | ] eqn: READ; [ | discriminate].
  pose proof (check_full_using_ind policy COVER pa_inconsistent true p cs leaf_inconsistent (children_inconsistent_using policy COVER) CHECK) as (bs & DEFINED & REJECT).
  eapply prepare_proves; [exact READ | exact DEFINED | exact REJECT].
Qed.

Corollary check_pa_full_columns_proves (phi : frm L_arith) (cs : list Residue.tree)
  (CHECK : check_pa_full_columns_raw phi cs = true)
  : FolTheory.ofTheory PA_rec ⊢ phi.
Proof.
  exact (check_pa_full_proves_using column_moduli phi cs columns_cover CHECK).
Qed.

(** A counterexample has nonnegative entries. Converting them to naturals
    preserves the evaluation of every term read from the PA language. *)
Section COUNTEREXAMPLE.

Context (rho : ivar -> Z).
Hypothesis NONNEG : admissible true rho.

Lemma read_trm_eval (t : trm L_arith) (a : expr)
  (READ : read_trm t = Some a)
  : eval rho a = Z.of_nat (interpret_trm N_structure (fun x => Z.to_nat (rho x)) t).
Proof.
  eapply _read_trm_ind with (P := fun t => fun a => eval rho a = Z.of_nat (interpret_trm N_structure (fun x => Z.to_nat (rho x)) t)); [ | | | | | exact READ].
  - intros x. simpl. rewrite Z2Nat.id; [reflexivity | now apply NONNEG].
  - reflexivity.
  - intros t' a' IH. cbn [eval]. rewrite interpret_Succ, Nat2Z.inj_succ, IH. lia.
  - intros t' t'' a' a'' IH IH'. cbn [eval]. now rewrite interpret_Plus, Nat2Z.inj_add, IH, IH'.
  - intros t' t'' a' a'' IH IH'. cbn [eval]. now rewrite interpret_Mult, Nat2Z.inj_mul, IH, IH'.
Qed.

Lemma read_pa_spec (phi : frm L_arith) (p : formula)
  (READ : read_pa phi = Some p)
  : interpret rho p <-> interpret_frm N_structure (fun x => Z.to_nat (rho x)) phi.
Proof.
  eapply read_formula_spec; [ | | exact READ].
  - intros [] ts. pattern ts. revert ts. eapply trms_caseS. intros t ts. pattern ts. revert ts. eapply trms_caseS.
    intros t' ts. pattern ts. revert ts. apply trms_case0. intros q ATOM.
    simpl in ATOM. destruct (read_trm t) as [a | ] eqn: ARG; [ | discriminate].
    destruct (read_trm t') as [a' | ] eqn: ARG'; inv ATOM.
    fold (Lt t t'). cbn [interpret compare]. rewrite interpret_Lt, read_trm_eval with (READ := ARG), read_trm_eval with (READ := ARG'). lia.
  - intros t t' a a' ARG ARG'. rewrite interpret_Eqn, read_trm_eval with (READ := ARG), read_trm_eval with (READ := ARG'). lia.
Qed.

End COUNTEREXAMPLE.

Lemma N_holds_stable (rho : ivar -> nat) (phi : frm L_arith)
  (STABLE : ~ ~ satisfies_frm N_structure rho phi)
  : satisfies_frm N_structure rho phi.
Proof.
  revert rho STABLE. unfold satisfies_frm. induction phi as [R ts | t t' | phi IH | phi IH psi IH' | x phi IH]; simpl; intros rho H.
  - unfold N_rel in *. lia.
  - change (~ ~ (interpret_trm N_structure rho t = interpret_trm N_structure rho t')) in H.
    change (interpret_trm N_structure rho t = interpret_trm N_structure rho t'). lia.
  - tauto.
  - intros SAT. apply IH'. intros NEG. apply H. intros STEP. exact (NEG (STEP SAT)).
  - intros d. apply IH. intros NEG. apply H. intros ALL. exact (NEG (ALL d)).
Qed.

Theorem search_pa_refutes_using (policy : nat -> list row -> list Z) (phi : frm L_arith) (vs : list Z)
  (VALID : valid_policy policy)
  (FOUND : search_pa_full_using policy phi = Some (inl vs))
  : ~ FolTheory.ofTheory PA_rec ⊢ phi.
Proof.
  unfold search_pa_full_using in FOUND. destruct (read_pa phi) as [p | ] eqn: READ; [ | discriminate].
  obtain COUNTER with VALID FOUND by search_full_using_refutes. rewrite refutes_spec in COUNTER.
  destruct COUNTER as (_ & NONNEG & REFUTE). intros PROVE. apply REFUTE.
  rewrite read_pa_spec with (READ := READ) by now apply assignment_admissible.
  exact (proves_sound_in_model N_structure N_holds_stable _ _ PROVE _ (N_models_PA_rec _)).
Qed.

Corollary search_pa_refutes (phi : frm L_arith) (vs : list Z)
  (FOUND : search_pa_full phi = Some (inl vs))
  : ~ FolTheory.ofTheory PA_rec ⊢ phi.
Proof.
  exact (search_pa_refutes_using uniform_policy phi vs uniform_policy_valid FOUND).
Qed.

Corollary search_pa_columns_refutes (phi : frm L_arith) (vs : list Z)
  (FOUND : search_pa_full_columns phi = Some (inl vs))
  : ~ FolTheory.ofTheory PA_rec ⊢ phi.
Proof.
  exact (search_pa_refutes_using column_moduli phi vs column_moduli_valid FOUND).
Qed.

End PeanoLinearArithmetic.
