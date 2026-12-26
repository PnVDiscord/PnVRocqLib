Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Data.Vector.
Require Import PnV.Math.ThN.
Require Import PnV.System.P.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.FolCoding.

Import ListNotations.
Import FolNotations.

Module FolSyntaxCoding.

(** A presentation numbers the symbols injectively and supplies primitive
    recursive tests for valid numbers and their arities. No enumeration or
    decidability assumption is imposed on the theory's axiom set here. *)
#[projections(primitive)]
Record symbols (A : Type) (arity : A -> nat) : Type :=
  { symbol_code : A -> nat
  ; symbol_code_inj : forall a : A, forall a' : A, symbol_code a = symbol_code a' -> a = a'
  ; symbol_valid : nat -> bool
  ; symbol_valid_spec : forall c : nat, symbol_valid c = true <-> (exists a : A, symbol_code a = c)
  ; symbol_valid_isPR : isPR1 (fun c => Nat.b2n (symbol_valid c))
  ; symbol_arity : nat -> nat
  ; symbol_arity_spec : forall a : A, symbol_arity (symbol_code a) = arity a
  ; symbol_arity_isPR : isPR1 symbol_arity
  } as s.

#[global] Arguments symbol_code {A} {arity}.
#[global] Arguments symbol_code_inj {A} {arity}.
#[global] Arguments symbol_valid {A} {arity}.
#[global] Arguments symbol_valid_spec {A} {arity}.
#[global] Arguments symbol_valid_isPR {A} {arity}.
#[global] Arguments symbol_arity {A} {arity}.
#[global] Arguments symbol_arity_spec {A} {arity}.
#[global] Arguments symbol_arity_isPR {A} {arity}.

#[projections(primitive)]
Record signature (L : language) : Type :=
  { functions : symbols L.(function_symbols) L.(function_arity_table)
  ; constants : symbols L.(constant_symbols) (fun _ => 0)
  ; relations : symbols L.(relation_symbols) L.(relation_arity_table)
  } as s.

#[global] Arguments functions {L}.
#[global] Arguments constants {L}.
#[global] Arguments relations {L}.

Section QUOTATION.

Context {L : language} (s : signature L).

(** These are quotations of syntax, not interpretations of the language.
    Closed markers distinguish constants, functions, relations and equality.
    Variables and binders are unchanged, allowing the existing arithmetic
    substitution certificate checker to be reused exactly. *)
Fixpoint quote_trm (t : trm L) {struct t} : trm L_arith :=
  match t with
  | Var_trm x => Var_trm x
  | Fun_trm f ts => Mult (numeral (s.(functions).(symbol_code) f)) (quote_trms ts)
  | Con_trm c => Plus Zero (numeral (s.(constants).(symbol_code) c))
  end
with quote_trms {n : nat} (ts : trms L n) {struct ts} : trm L_arith :=
  match ts with
  | O_trms => Zero
  | S_trms _ t ts' => Plus (quote_trm t) (quote_trms ts')
  end.

Fixpoint quote_frm (p : frm L) : frm L_arith :=
  match p with
  | Rel_frm R ts => Eqn_frm (Plus Zero (numeral (s.(relations).(symbol_code) R))) (quote_trms ts)
  | Eqn_frm t t' => Eqn_frm (Mult Zero (quote_trm t)) (quote_trm t')
  | Neg_frm p' => Neg_frm (quote_frm p')
  | Imp_frm p' p'' => Imp_frm (quote_frm p') (quote_frm p'')
  | All_frm x p' => All_frm x (quote_frm p')
  end.

Lemma numeral_inj (n : nat) (n' : nat)
  (EQ : numeral n = numeral n')
  : n = n'.
Proof.
  induction n as [ | n IH] in n', EQ |- *; destruct n' as [ | n']; simpl in EQ; try discriminate EQ.
  - reflexivity.
  - unfold Succ in EQ. injection EQ as EQ. f_equal. eapply IH. exact EQ.
Qed.

Fixpoint quote_trm_inj (t : trm L) {struct t}
  : forall t' : trm L, quote_trm t = quote_trm t' -> t = t'
with quote_trms_inj (n : nat) (ts : trms L n) {struct ts}
  : forall ts' : trms L n, quote_trms ts = quote_trms ts' -> ts = ts'.
Proof.
  - intros t' EQ. destruct t as [x | f ts | c], t' as [x' | f' ts' | c']; simpl in EQ; try discriminate EQ.
    + injection EQ as ->. reflexivity.
    + unfold Mult in EQ. injection EQ as EQ EQ'.
      obtain EQ_code with EQ by numeral_inj.
      obtain -> with EQ_code by symbol_code_inj.
      obtain -> with EQ' by quote_trms_inj. reflexivity.
    + unfold Plus in EQ. injection EQ as EQ.
      obtain EQ_code with EQ by numeral_inj.
      obtain -> with EQ_code by symbol_code_inj. reflexivity.
  - intros ts' EQ. destruct ts as [ | n t ts].
    + revert EQ. pattern ts'. revert ts'. apply trms_case0. intros EQ. reflexivity.
    + revert EQ. pattern ts'. revert ts'. apply trms_caseS. intros t' ts' EQ. simpl in EQ. unfold Plus in EQ. injection EQ as EQ EQ'.
      obtain -> with EQ by quote_trm_inj. obtain -> with EQ' by quote_trms_inj. reflexivity.
Qed.

Lemma quote_frm_inj (p : frm L) (p' : frm L)
  (EQ : quote_frm p = quote_frm p')
  : p = p'.
Proof.
  revert p' EQ. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros p'' EQ; destruct p'' as [R' ts' | u u' | p'' | p'' p''' | x' p'']; simpl in EQ; try discriminate EQ.
  - injection EQ as EQ EQ'.
    obtain EQ_code with EQ by numeral_inj. obtain -> with EQ_code by symbol_code_inj.
    obtain -> with EQ' by quote_trms_inj. reflexivity.
  - injection EQ as EQ EQ'.
    obtain -> with EQ by quote_trm_inj. obtain -> with EQ' by quote_trm_inj. reflexivity.
  - injection EQ as EQ. obtain -> with EQ by IH. reflexivity.
  - injection EQ as EQ EQ'. obtain -> with EQ by IH. obtain -> with EQ' by IH'. reflexivity.
  - injection EQ as -> EQ. obtain -> with EQ by IH. reflexivity.
Qed.

Lemma fvs_numeral (n : nat)
  : fvs_trm (numeral n) = [].
Proof.
  induction n as [ | n IH].
  - reflexivity.
  - simpl numeral. unfold Succ. rewrite fvs_trm_unfold. do 2 rewrite fvs_trms_unfold. rewrite IH. reflexivity.
Qed.

Fixpoint quote_trm_fvs (t : trm L) {struct t}
  : fvs_trm (quote_trm t) = fvs_trm t
with quote_trms_fvs (n : nat) (ts : trms L n) {struct ts}
  : fvs_trm (quote_trms ts) = fvs_trms ts.
Proof.
  - destruct t as [x | f ts | c]; simpl quote_trm.
    + reflexivity.
    + rewrite fvs_trm_Mult. rewrite fvs_numeral. simpl app. rewrite fvs_trm_unfold with (t := Fun_trm f ts). apply quote_trms_fvs.
    + rewrite fvs_trm_Plus. rewrite fvs_numeral. reflexivity.
  - destruct ts as [ | n t ts]; simpl quote_trms.
    + reflexivity.
    + rewrite fvs_trm_Plus. rewrite fvs_trms_unfold. rewrite quote_trm_fvs. rewrite quote_trms_fvs. reflexivity.
Qed.

Lemma quote_frm_fvs (p : frm L)
  : fvs_frm (quote_frm p) = fvs_frm p.
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; simpl quote_frm; rewrite fvs_frm_unfold.
  - rewrite fvs_trm_Plus. rewrite fvs_numeral. change ([] ++ fvs_trm (quote_trms ts) = fvs_frm (Rel_frm R ts)). simpl app. rewrite quote_trms_fvs. reflexivity.
  - rewrite fvs_trm_Mult. rewrite quote_trm_fvs. rewrite quote_trm_fvs. reflexivity.
  - exact IH.
  - rewrite IH. rewrite IH'. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma quote_frm_free (x : ivar) (p : frm L)
  : is_free_in_frm x (quote_frm p) = is_free_in_frm x p.
Proof.
  destruct (is_free_in_frm x (quote_frm p)) eqn: FREE, (is_free_in_frm x p) eqn: FREE'; try reflexivity.
  - rewrite <- fv_is_free_in_frm in FREE. rewrite quote_frm_fvs in FREE. rewrite fv_is_free_in_frm in FREE. congruence.
  - rewrite <- fv_is_free_in_frm in FREE'. rewrite <- quote_frm_fvs in FREE'. rewrite fv_is_free_in_frm in FREE'. congruence.
Qed.

Definition quote_subst (sigma : subst L) : subst L_arith :=
  fun x => quote_trm (sigma x).

Fixpoint quote_subst_trm (sigma : subst L) (t : trm L) {struct t}
  : quote_trm (subst_trm sigma t) = subst_trm (quote_subst sigma) (quote_trm t)
with quote_subst_trms (sigma : subst L) (n : nat) (ts : trms L n) {struct ts}
  : quote_trms (subst_trms sigma ts) = subst_trm (quote_subst sigma) (quote_trms ts).
Proof.
  - destruct t as [x | f ts | c]; rewrite subst_trm_unfold; simpl quote_trm.
    + reflexivity.
    + rewrite subst_trm_Mult. rewrite subst_trm_numeral. rewrite quote_subst_trms. reflexivity.
    + rewrite subst_trm_Plus. rewrite subst_trm_numeral. reflexivity.
  - destruct ts as [ | n t ts]; rewrite subst_trms_unfold; simpl quote_trms.
    + reflexivity.
    + rewrite subst_trm_Plus. rewrite quote_subst_trm. rewrite quote_subst_trms. reflexivity.
Qed.

Lemma quote_chi (sigma : subst L) (p : frm L)
  : chi_frm (quote_subst sigma) (quote_frm p) = chi_frm sigma p.
Proof.
  change (Name.succ_seed (maxs (List.map (fun x => last_ivar_trm (quote_subst sigma x)) (fvs_frm (quote_frm p)))) = Name.succ_seed (maxs (List.map (fun x => last_ivar_trm (sigma x)) (fvs_frm p)))).
  rewrite quote_frm_fvs. f_equal. f_equal. apply List.map_ext. intros x.
  unfold quote_subst, last_ivar_trm. rewrite quote_trm_fvs. reflexivity.
Qed.

Lemma quote_subst_cons (sigma : subst L) (x : ivar) (t : trm L) (z : ivar)
  : quote_subst (cons_subst x t sigma) z = cons_subst x (quote_trm t) (quote_subst sigma) z.
Proof.
  unfold quote_subst, cons_subst. destruct (B.decide (z = x)); reflexivity.
Qed.

Lemma quote_subst_frm (sigma : subst L) (p : frm L)
  : quote_frm (subst_frm sigma p) = subst_frm (quote_subst sigma) (quote_frm p).
Proof.
  revert sigma. induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH]; intros sigma.
  - change (Eqn_frm (Plus Zero (numeral (s.(relations).(symbol_code) R))) (quote_trms (subst_trms sigma ts)) = Eqn_frm (subst_trm (quote_subst sigma) (Plus Zero (numeral (s.(relations).(symbol_code) R)))) (subst_trm (quote_subst sigma) (quote_trms ts))).
    rewrite subst_trm_Plus. rewrite subst_trm_numeral. rewrite quote_subst_trms. reflexivity.
  - change (Eqn_frm (Mult Zero (quote_trm (subst_trm sigma t))) (quote_trm (subst_trm sigma t')) = Eqn_frm (subst_trm (quote_subst sigma) (Mult Zero (quote_trm t))) (subst_trm (quote_subst sigma) (quote_trm t'))).
    rewrite subst_trm_Mult. rewrite quote_subst_trm. rewrite quote_subst_trm. reflexivity.
  - change (Neg_frm (quote_frm (subst_frm sigma p)) = Neg_frm (subst_frm (quote_subst sigma) (quote_frm p))). rewrite IH. reflexivity.
  - change (Imp_frm (quote_frm (subst_frm sigma p)) (quote_frm (subst_frm sigma p')) = Imp_frm (subst_frm (quote_subst sigma) (quote_frm p)) (subst_frm (quote_subst sigma) (quote_frm p'))). rewrite IH. rewrite IH'. reflexivity.
  - change (All_frm (chi_frm sigma (All_frm x p)) (quote_frm (subst_frm (cons_subst x (Var_trm (chi_frm sigma (All_frm x p))) sigma) p)) = All_frm (chi_frm (quote_subst sigma) (quote_frm (All_frm x p))) (subst_frm (cons_subst x (Var_trm (chi_frm (quote_subst sigma) (quote_frm (All_frm x p)))) (quote_subst sigma)) (quote_frm p))).
    rewrite quote_chi. rewrite IH. f_equal. eapply equiv_subst_in_frm_implies_subst_frm_same.
    intros z FREE. apply quote_subst_cons.
Qed.

Corollary quote_one_subst (x : ivar) (t : trm L) (z : ivar)
  : quote_subst (one_subst x t) z = one_subst x (quote_trm t) z.
Proof.
  unfold one_subst. rewrite quote_subst_cons. reflexivity.
Qed.

Definition code_trm (t : trm L) : nat :=
  Arith2.code_trm (quote_trm t).

Definition code_frm (p : frm L) : nat :=
  Arith2.code_frm (quote_frm p).

Corollary code_frm_inj (p : frm L) (p' : frm L)
  (EQ : code_frm p = code_frm p')
  : p = p'.
Proof.
  apply quote_frm_inj. eapply Arith2.code_frm_inj. exact EQ.
Qed.

End QUOTATION.

#[global] Arguments quote_trm {L} (s) (t).
#[global] Arguments quote_trms {L} (s) {n} (ts).
#[global] Arguments quote_frm {L} (s) (p).
#[global] Arguments quote_subst {L} (s) (sigma).
#[global] Arguments code_trm {L} (s) (t).
#[global] Arguments code_frm {L} (s) (p).

Definition zero_code : nat :=
  node 1 [].

Definition args_code (cs : nat) : nat :=
  lrec (n := 0) (fun _ => zero_code) (fun c => fun _ => fun r => fun _ => node 3 [c; r]) cs VNil.

Definition mk_con (c : nat) : nat :=
  node 3 [zero_code; numeral_code c].

Definition mk_fun (f : nat) (cs : nat) : nat :=
  node 4 [numeral_code f; args_code cs].

Definition mk_rel (R : nat) (cs : nat) : nat :=
  node 6 [node 3 [zero_code; numeral_code R]; args_code cs].

Definition mk_eq (c : nat) (c' : nat) : nat :=
  node 6 [node 4 [zero_code; c]; c'].

#[local] Hint Resolve isPR2_node2 isPR1_node1 isPR1_numeral_code isPR1_tag_of isPR2_child isPR1_arity_of : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_])) => simple eapply isPR1_compose with (f := fun a => node tag [a]) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => node ?tag [_; _])) => simple eapply isPR2_compose with (f := fun a => fun b => node tag [a; b]) : pr.
#[local] Hint Resolve isPR1_cov_rec0 isPR2_cov_rec1 : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (result_shape _ _ _))) => simple eapply isPR3_compose with (f := fun r => fun tag => fun ar => Nat.b2n (result_shape r tag ar)) : pr.
#[local] Hint Resolve isPR3_result_shape : pr.

Lemma args_code_encode (cs : list nat)
  : args_code (encode_list id cs) = List.fold_right (fun c => fun r => node 3 [c; r]) zero_code cs.
Proof.
  induction cs as [ | c cs IH]; unfold args_code in *.
  - rewrite lrec_nil. reflexivity.
  - rewrite encode_list_cons. rewrite lrec_cons. rewrite IH. reflexivity.
Qed.

Lemma isPR1_args_code
  : isPR1 args_code.
Proof.
  unfold isPR1, args_code. eapply isPR_ext with (f := fun v => lrec (n := 0) (fun _ => zero_code) (fun c => fun _ => fun r => fun _ => node 3 [c; r]) (V.head v) (V.tail v)).
  - apply isPR_lrec; auto 30 with pr.
  - introVCons c v. revert v. introVNil. reflexivity.
Defined.

#[local] Hint Resolve isPR1_args_code : pr.

Corollary isPR1_mk_con
  : isPR1 mk_con.
Proof.
  unfold isPR1, mk_con. auto 30 with pr.
Defined.

Corollary isPR2_mk_fun
  : isPR2 mk_fun.
Proof.
  unfold isPR2, mk_fun. auto 30 with pr.
Defined.

Corollary isPR2_mk_rel
  : isPR2 mk_rel.
Proof.
  unfold isPR2, mk_rel. auto 30 with pr.
Defined.

Corollary isPR2_mk_eq
  : isPR2 mk_eq.
Proof.
  unfold isPR2, mk_eq. auto 30 with pr.
Defined.

Lemma code_quote_trms {L : language} (s : signature L) (n : nat) (ts : trms L n)
  : Arith2.code_trm (quote_trms s ts) = args_code (encode_list id (FolCoding.trms_codes (code_trm s) ts)).
Proof.
  rewrite args_code_encode. induction ts as [ | n t ts IH]; simpl quote_trms; simpl FolCoding.trms_codes; simpl List.fold_right.
  - reflexivity.
  - rewrite code_Plus. rewrite IH. reflexivity.
Qed.

Corollary code_trm_Con {L : language} (s : signature L) (c : L.(constant_symbols))
  : code_trm s (Con_trm c) = mk_con (s.(constants).(symbol_code) c).
Proof.
  unfold code_trm, mk_con. simpl quote_trm. rewrite code_Plus. rewrite numeral_code_spec. reflexivity.
Qed.

Corollary code_trm_Fun {L : language} (s : signature L) (f : L.(function_symbols)) (ts : trms L (L.(function_arity_table) f))
  : code_trm s (Fun_trm f ts) = mk_fun (s.(functions).(symbol_code) f) (encode_list id (FolCoding.trms_codes (code_trm s) ts)).
Proof.
  unfold code_trm at 1. simpl quote_trm. rewrite code_Mult. rewrite code_quote_trms. unfold mk_fun. rewrite numeral_code_spec. reflexivity.
Qed.

Corollary code_frm_Rel {L : language} (s : signature L) (R : L.(relation_symbols)) (ts : trms L (L.(relation_arity_table) R))
  : code_frm s (Rel_frm R ts) = mk_rel (s.(relations).(symbol_code) R) (encode_list id (FolCoding.trms_codes (code_trm s) ts)).
Proof.
  unfold code_frm. simpl quote_frm. change (node 6 [Arith2.code_trm (Plus Zero (numeral (s.(relations).(symbol_code) R))); Arith2.code_trm (quote_trms s ts)] = mk_rel (s.(relations).(symbol_code) R) (encode_list id (FolCoding.trms_codes (code_trm s) ts))).
  rewrite code_Plus. rewrite code_quote_trms. unfold mk_rel. rewrite numeral_code_spec. reflexivity.
Qed.

Corollary code_frm_Eqn {L : language} (s : signature L) (t : trm L) (t' : trm L)
  : code_frm s (Eqn_frm t t') = mk_eq (code_trm s t) (code_trm s t').
Proof.
  reflexivity.
Qed.

(** Decoding the closed numeral markers is primitive recursive. Zero means
    that the input is not a numeral code; a valid numeral n returns S n. *)
Definition numeral_value_body (c : nat) (H : nat) : nat :=
  if c =? zero_code then
    1
  else if result_shape c 2 1 && (0 <? hist_get H c (child c 0)) then
    S (hist_get H c (child c 0))
  else
    0.

Definition numeral_value (c : nat) : nat :=
  cov_rec (n := 0) (fun c => fun H => fun _ => numeral_value_body c H) c VNil.

Corollary isPR2_numeral_value_body
  : isPR2 numeral_value_body.
Proof.
  unfold isPR2, numeral_value_body. auto 40 with pr.
Defined.

Corollary isPR1_numeral_value
  : isPR1 numeral_value.
Proof.
  unfold numeral_value. apply isPR1_cov_rec0. exact isPR2_numeral_value_body.
Defined.

#[local] Hint Resolve isPR1_numeral_value : pr.

Lemma numeral_value_eq (c : nat)
  : numeral_value c = if c =? zero_code then 1 else if result_shape c 2 1 && (0 <? numeral_value (child c 0)) then S (numeral_value (child c 0)) else 0.
Proof.
  destruct c as [ | c].
  - reflexivity.
  - unfold numeral_value at 1. unfold cov_rec. cbv beta. unfold numeral_value_body.
    rewrite hist_get_child by lia. reflexivity.
Qed.

Lemma numeral_value_spec (n : nat)
  : numeral_value (numeral_code n) = S n.
Proof.
  rewrite numeral_code_spec. induction n as [ | n IH].
  - change (numeral_value zero_code = 1). rewrite numeral_value_eq. rewrite Nat.eqb_refl. reflexivity.
  - simpl numeral. rewrite code_Succ. rewrite numeral_value_eq. rewrite result_shape_node with (cs := [_]). rewrite child_node. simpl List.nth. rewrite IH.
    assert (NE : node 2 [Arith2.code_trm (numeral n)] <> zero_code).
    { intros EQ. unfold zero_code in EQ. obtain [EQ' _] with EQ by node_inj. discriminate EQ'. }
    rewrite <- Nat.eqb_neq in NE. rewrite NE. reflexivity.
Qed.

Lemma numeral_value_sound (c : nat)
  (POS : 0 < numeral_value c)
  : numeral_code (pred (numeral_value c)) = c.
Proof.
  induction (lt_wf c) as [c _ IH]. rewrite numeral_value_eq in POS |- *.
  destruct (c =? zero_code) eqn: ZERO.
  - rewrite Nat.eqb_eq in ZERO. subst c. reflexivity.
  - destruct (result_shape c 2 1 && (0 <? numeral_value (child c 0))) eqn: SHAPE; [ | lia].
    rewrite andb_true_iff in SHAPE. destruct SHAPE as [SHAPE SUB]. rewrite Nat.ltb_lt in SUB.
    obtain [c' EQ] with SHAPE by result_shape1. subst c. rewrite child_node in *. simpl List.nth in *.
    pose proof (node_child1 2 c') as LT. obtain EQ with LT SUB by IH.
    replace (numeral_value c') with (S (pred (numeral_value c'))) by lia.
    unfold numeral_code at 1. simpl primRec1. fold (numeral_code (pred (numeral_value c'))). rewrite EQ. reflexivity.
Qed.

Lemma result_shape_node_eq (tag : nat) (cs : list nat) (tag' : nat) (ar : nat)
  : result_shape (node tag cs) tag' ar = (tag =? tag') && (List.length cs =? ar).
Proof.
  unfold result_shape. rewrite tag_of_node. rewrite arity_of_node.
  assert (POS : (0 <? node tag cs) = true).
  { rewrite Nat.ltb_lt. apply node_pos. }
  rewrite POS. reflexivity.
Qed.

Section VALIDATION.

Context {L : language} (s : signature L).

Definition term_body (c : nat) (H : nat) : nat :=
  if result_shape c 0 1 then
    1
  else if result_shape c 3 2 && (child c 0 =? zero_code) && (0 <? numeral_value (child c 1)) && s.(constants).(symbol_valid) (pred (numeral_value (child c 1))) then
    1
  else if result_shape c 4 2 && (0 <? numeral_value (child c 0)) && (0 <? cp_snd (hist_get H c (child c 1))) && s.(functions).(symbol_valid) (pred (numeral_value (child c 0))) && (s.(functions).(symbol_arity) (pred (numeral_value (child c 0))) =? pred (cp_snd (hist_get H c (child c 1)))) then
    1
  else
    0.

Definition args_body (c : nat) (H : nat) : nat :=
  if c =? zero_code then
    1
  else if result_shape c 3 2 && (0 <? cp_fst (hist_get H c (child c 0))) && (0 <? cp_snd (hist_get H c (child c 1))) then
    S (cp_snd (hist_get H c (child c 1)))
  else
    0.

Definition syntax_body (c : nat) (H : nat) : nat :=
  cpInv (term_body c H) (args_body c H).

Definition syntax_value (c : nat) : nat :=
  cov_rec (n := 0) (fun c => fun H => fun _ => syntax_body c H) c VNil.

Definition term_value (c : nat) : nat :=
  cp_fst (syntax_value c).

Definition args_value (c : nat) : nat :=
  cp_snd (syntax_value c).

#[local] Hint Resolve symbol_valid_isPR symbol_arity_isPR : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (symbol_valid _ _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (symbol_valid _ c)) : pr.

Corollary isPR2_term_body
  : isPR2 term_body.
Proof.
  unfold isPR2, term_body. auto 60 with pr.
Defined.

Corollary isPR2_args_body
  : isPR2 args_body.
Proof.
  unfold isPR2, args_body. auto 40 with pr.
Defined.

#[local] Hint Resolve isPR2_term_body isPR2_args_body : pr.

Corollary isPR2_syntax_body
  : isPR2 syntax_body.
Proof.
  unfold isPR2, syntax_body. auto 30 with pr.
Defined.

Corollary isPR1_syntax_value
  : isPR1 syntax_value.
Proof.
  unfold syntax_value. apply isPR1_cov_rec0. exact isPR2_syntax_body.
Defined.

#[local] Hint Resolve isPR1_syntax_value : pr.

Corollary isPR1_term_value
  : isPR1 term_value.
Proof.
  unfold isPR1, term_value. auto 30 with pr.
Defined.

Corollary isPR1_args_value
  : isPR1 args_value.
Proof.
  unfold isPR1, args_value. auto 30 with pr.
Defined.

#[local] Hint Resolve isPR1_term_value isPR1_args_value : pr.

Lemma term_value_eq (c : nat)
  : term_value c = if result_shape c 0 1 then 1 else if result_shape c 3 2 && (child c 0 =? zero_code) && (0 <? numeral_value (child c 1)) && s.(constants).(symbol_valid) (pred (numeral_value (child c 1))) then 1 else if result_shape c 4 2 && (0 <? numeral_value (child c 0)) && (0 <? args_value (child c 1)) && s.(functions).(symbol_valid) (pred (numeral_value (child c 0))) && (s.(functions).(symbol_arity) (pred (numeral_value (child c 0))) =? pred (args_value (child c 1))) then 1 else 0.
Proof.
  destruct c as [ | c].
  - reflexivity.
  - unfold term_value at 1. unfold syntax_value at 1. unfold cov_rec. cbv beta. unfold syntax_body. rewrite cp_fst_spec. unfold term_body.
    rewrite hist_get_child by lia. reflexivity.
Qed.

Lemma args_value_eq (c : nat)
  : args_value c = if c =? zero_code then 1 else if result_shape c 3 2 && (0 <? term_value (child c 0)) && (0 <? args_value (child c 1)) then S (args_value (child c 1)) else 0.
Proof.
  destruct c as [ | c].
  - reflexivity.
  - unfold args_value at 1. unfold syntax_value at 1. unfold cov_rec. cbv beta. unfold syntax_body. rewrite cp_snd_spec. unfold args_body.
    rewrite hist_get_child by lia. rewrite hist_get_child by lia. reflexivity.
Qed.

Lemma syntax_value_sound (c : nat)
  : (0 < term_value c -> exists t : trm L, code_trm s t = c) /\ (0 < args_value c -> exists n : nat, exists ts : trms L n, Arith2.code_trm (quote_trms s ts) = c /\ args_value c = S n).
Proof.
  induction (lt_wf c) as [c _ IH]. split; intros POS.
  - rewrite term_value_eq in POS. destruct (result_shape c 0 1) eqn: VAR.
    + obtain [x EQ] with VAR by result_shape1. exists (Var_trm x). exact (eq_sym EQ).
    + destruct (result_shape c 3 2 && (child c 0 =? zero_code) && (0 <? numeral_value (child c 1)) && s.(constants).(symbol_valid) (pred (numeral_value (child c 1)))) eqn: CON.
      * repeat rewrite andb_true_iff in CON. destruct CON as (((SHAPE & ZERO) & NUM) & VALID).
        rewrite Nat.eqb_eq in ZERO. rewrite Nat.ltb_lt in NUM. rewrite symbol_valid_spec in VALID. destruct VALID as [a CODE].
        obtain (c' & c'' & EQ) with SHAPE by result_shape2. subst c. rewrite child_node in ZERO, NUM, CODE. simpl List.nth in ZERO, NUM, CODE. subst c'.
        obtain NUMBER with NUM by numeral_value_sound. exists (Con_trm a). rewrite code_trm_Con. unfold mk_con. rewrite CODE. rewrite NUMBER. reflexivity.
      * destruct (result_shape c 4 2 && (0 <? numeral_value (child c 0)) && (0 <? args_value (child c 1)) && s.(functions).(symbol_valid) (pred (numeral_value (child c 0))) && (s.(functions).(symbol_arity) (pred (numeral_value (child c 0))) =? pred (args_value (child c 1)))) eqn: FUN; [ | lia].
        repeat rewrite andb_true_iff in FUN. destruct FUN as ((((SHAPE & NUM) & ARGS) & VALID) & ARITY).
        rewrite Nat.ltb_lt in NUM, ARGS. rewrite Nat.eqb_eq in ARITY. rewrite symbol_valid_spec in VALID. destruct VALID as [f CODE].
        obtain (c' & c'' & EQ) with SHAPE by result_shape2. subst c. rewrite child_node in NUM, ARGS, CODE. repeat rewrite child_node in ARITY. simpl List.nth in NUM, ARGS, CODE, ARITY.
        pose proof (node_child2b 4 c' c'') as LT. pose proof (IH c'' LT) as [_ IH']. obtain (n & ts & EQ & LEN) with ARGS by IH'.
        rewrite <- CODE in ARITY. rewrite symbol_arity_spec in ARITY. rewrite LEN in ARITY. simpl pred in ARITY. subst n.
        obtain NUMBER with NUM by numeral_value_sound. exists (Fun_trm f ts). unfold code_trm. simpl quote_trm. rewrite code_Mult. rewrite <- numeral_code_spec. rewrite CODE. rewrite NUMBER. rewrite EQ. reflexivity.
  - rewrite args_value_eq in POS. destruct (c =? zero_code) eqn: ZERO.
    + rewrite Nat.eqb_eq in ZERO. subst c. exists 0, O_trms. split; [reflexivity | ]. rewrite args_value_eq. rewrite Nat.eqb_refl. reflexivity.
    + destruct (result_shape c 3 2 && (0 <? term_value (child c 0)) && (0 <? args_value (child c 1))) eqn: CONS; [ | lia].
      repeat rewrite andb_true_iff in CONS. destruct CONS as ((SHAPE & TERM) & ARGS). rewrite Nat.ltb_lt in TERM, ARGS.
      obtain (c' & c'' & EQ) with SHAPE by result_shape2. subst c. repeat rewrite child_node in TERM, ARGS. simpl List.nth in TERM, ARGS.
      pose proof (node_child2a 3 c' c'') as LT. pose proof (node_child2b 3 c' c'') as LT'.
      pose proof (IH c' LT) as [IH' _]. obtain [t EQ] with TERM by IH'.
      pose proof (IH c'' LT') as [_ IH'']. obtain (n & ts & EQ' & LEN) with ARGS by IH''.
      exists (S n), (S_trms n t ts). split.
      * simpl quote_trms. rewrite code_Plus. change (node 3 [code_trm s t; Arith2.code_trm (quote_trms s ts)] = node 3 [c'; c'']). rewrite EQ. rewrite EQ'. reflexivity.
      * rewrite args_value_eq. rewrite ZERO. rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
        rewrite <- Nat.ltb_lt in TERM, ARGS. rewrite TERM. rewrite ARGS. rewrite LEN. reflexivity.
Qed.

Fixpoint term_value_complete (t : trm L) {struct t}
  : term_value (code_trm s t) = 1
with args_value_complete (n : nat) (ts : trms L n) {struct ts}
  : args_value (Arith2.code_trm (quote_trms s ts)) = S n.
Proof.
  - destruct t as [x | f ts | c]; unfold code_trm at 1; simpl quote_trm.
    + change (term_value (node 0 [x]) = 1). rewrite term_value_eq. rewrite result_shape_node_eq. reflexivity.
    + rewrite code_Mult. rewrite term_value_eq. repeat rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
      rewrite <- numeral_code_spec. rewrite numeral_value_spec. rewrite args_value_complete. simpl pred.
      assert (VALID : s.(functions).(symbol_valid) (s.(functions).(symbol_code) f) = true).
      { rewrite symbol_valid_spec. now exists f. }
      rewrite VALID. rewrite symbol_arity_spec. rewrite Nat.eqb_refl. reflexivity.
    + rewrite code_Plus. rewrite term_value_eq. repeat rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
      rewrite <- numeral_code_spec. rewrite numeral_value_spec. simpl pred.
      assert (VALID : s.(constants).(symbol_valid) (s.(constants).(symbol_code) c) = true).
      { rewrite symbol_valid_spec. now exists c. }
      rewrite VALID. reflexivity.
  - destruct ts as [ | n t ts]; simpl quote_trms.
    + change (args_value zero_code = 1). rewrite args_value_eq. rewrite Nat.eqb_refl. reflexivity.
    + rewrite code_Plus. rewrite args_value_eq.
      assert (NE : node 3 [Arith2.code_trm (quote_trm s t); Arith2.code_trm (quote_trms s ts)] <> zero_code).
      { intros EQ. unfold zero_code in EQ. obtain [EQ' _] with EQ by node_inj. discriminate EQ'. }
      rewrite <- Nat.eqb_neq in NE. rewrite NE. rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
      change (Arith2.code_trm (quote_trm s t)) with (code_trm s t). rewrite term_value_complete. rewrite args_value_complete. reflexivity.
Qed.

Definition is_trm_code (c : nat) : bool :=
  0 <? term_value c.

Corollary isPR1_is_trm_code
  : isPR1 (fun c => Nat.b2n (is_trm_code c)).
Proof.
  unfold isPR1, is_trm_code. auto 30 with pr.
Defined.

Lemma is_trm_code_spec (c : nat)
  : is_trm_code c = true <-> (exists t : trm L, code_trm s t = c).
Proof.
  unfold is_trm_code. rewrite Nat.ltb_lt. split.
  - exact (proj1 (syntax_value_sound c)).
  - intros [t <-]. rewrite term_value_complete. lia.
Qed.

Definition relation_shape (c : nat) (c' : nat) : bool :=
  result_shape c 3 2 && (child c 0 =? zero_code) && (0 <? numeral_value (child c 1)) && s.(relations).(symbol_valid) (pred (numeral_value (child c 1))) && (0 <? args_value c') && (s.(relations).(symbol_arity) (pred (numeral_value (child c 1))) =? pred (args_value c')).

Definition equation_shape (c : nat) (c' : nat) : bool :=
  result_shape c 4 2 && (child c 0 =? zero_code) && is_trm_code (child c 1) && is_trm_code c'.

Definition formula_body (c : nat) (H : nat) : nat :=
  if result_shape c 6 2 then
    Nat.b2n (relation_shape (child c 0) (child c 1) || equation_shape (child c 0) (child c 1))
  else if result_shape c 7 1 then
    hist_get H c (child c 0)
  else if result_shape c 8 2 then
    hist_get H c (child c 0) * hist_get H c (child c 1)
  else if result_shape c 9 2 then
    hist_get H c (child c 1)
  else
    0.

Definition formula_value (c : nat) : nat :=
  cov_rec (n := 0) (fun c => fun H => fun _ => formula_body c H) c VNil.

Definition is_frm_code (c : nat) : bool :=
  0 <? formula_value c.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (is_trm_code _))) => simple eapply isPR1_compose with (f := fun c => Nat.b2n (is_trm_code c)) : pr.
#[local] Hint Resolve isPR1_is_trm_code : pr.

Corollary isPR2_relation_shape
  : isPR2 (fun c => fun c' => Nat.b2n (relation_shape c c')).
Proof.
  unfold isPR2, relation_shape. auto 50 with pr.
Defined.

Corollary isPR2_equation_shape
  : isPR2 (fun c => fun c' => Nat.b2n (equation_shape c c')).
Proof.
  unfold isPR2, equation_shape. auto 40 with pr.
Defined.

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (relation_shape _ _))) => simple eapply isPR2_compose with (f := fun c => fun c' => Nat.b2n (relation_shape c c')) : pr.
#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (equation_shape _ _))) => simple eapply isPR2_compose with (f := fun c => fun c' => Nat.b2n (equation_shape c c')) : pr.
#[local] Hint Resolve isPR2_relation_shape isPR2_equation_shape : pr.

Corollary isPR2_formula_body
  : isPR2 formula_body.
Proof.
  unfold isPR2, formula_body. auto 40 with pr.
Defined.

Corollary isPR1_formula_value
  : isPR1 formula_value.
Proof.
  unfold formula_value. apply isPR1_cov_rec0. exact isPR2_formula_body.
Defined.

#[local] Hint Resolve isPR1_formula_value : pr.

Corollary isPR1_is_frm_code
  : isPR1 (fun c => Nat.b2n (is_frm_code c)).
Proof.
  unfold isPR1, is_frm_code. auto 30 with pr.
Defined.

Lemma formula_value_eq (c : nat)
  : formula_value c = if result_shape c 6 2 then Nat.b2n (relation_shape (child c 0) (child c 1) || equation_shape (child c 0) (child c 1)) else if result_shape c 7 1 then formula_value (child c 0) else if result_shape c 8 2 then formula_value (child c 0) * formula_value (child c 1) else if result_shape c 9 2 then formula_value (child c 1) else 0.
Proof.
  destruct c as [ | c].
  - reflexivity.
  - unfold formula_value at 1. unfold cov_rec. cbv beta. unfold formula_body.
    rewrite hist_get_child by lia. rewrite hist_get_child by lia. reflexivity.
Qed.

Lemma relation_shape_sound (c : nat) (c' : nat)
  (SHAPE : relation_shape c c' = true)
  : exists p : frm L, code_frm s p = node 6 [c; c'].
Proof.
  unfold relation_shape in SHAPE. repeat rewrite andb_true_iff in SHAPE. destruct SHAPE as (((((SHAPE & ZERO) & NUM) & VALID) & ARGS) & ARITY).
  rewrite Nat.eqb_eq in ZERO, ARITY. rewrite Nat.ltb_lt in NUM, ARGS. rewrite symbol_valid_spec in VALID. destruct VALID as [R CODE].
  obtain (c'' & c''' & EQ) with SHAPE by result_shape2. subst c. rewrite child_node in ZERO, NUM, CODE, ARITY. simpl List.nth in ZERO, NUM, CODE, ARITY. subst c''.
  pose proof (syntax_value_sound c') as [_ IH]. obtain (n & ts & EQ & LEN) with ARGS by IH.
  rewrite <- CODE in ARITY. rewrite symbol_arity_spec in ARITY. rewrite LEN in ARITY. simpl pred in ARITY. subst n.
  obtain NUMBER with NUM by numeral_value_sound. exists (Rel_frm R ts). unfold code_frm. simpl quote_frm.
  change (node 6 [Arith2.code_trm (Plus Zero (numeral (s.(relations).(symbol_code) R))); Arith2.code_trm (quote_trms s ts)] = node 6 [node 3 [zero_code; c''']; c']).
  rewrite code_Plus. rewrite <- numeral_code_spec. rewrite CODE. rewrite NUMBER. rewrite EQ. reflexivity.
Qed.

Lemma equation_shape_sound (c : nat) (c' : nat)
  (SHAPE : equation_shape c c' = true)
  : exists p : frm L, code_frm s p = node 6 [c; c'].
Proof.
  unfold equation_shape in SHAPE. repeat rewrite andb_true_iff in SHAPE. destruct SHAPE as (((SHAPE & ZERO) & TERM) & TERM').
  rewrite Nat.eqb_eq in ZERO. obtain (c'' & c''' & EQ) with SHAPE by result_shape2. subst c. rewrite child_node in ZERO, TERM. simpl List.nth in ZERO, TERM. subst c''.
  rewrite is_trm_code_spec in TERM, TERM'. destruct TERM as [t EQ]. destruct TERM' as [t' EQ'].
  exists (Eqn_frm t t'). rewrite code_frm_Eqn. unfold mk_eq. rewrite EQ. rewrite EQ'. reflexivity.
Qed.

Lemma formula_value_sound (c : nat)
  (POS : 0 < formula_value c)
  : exists p : frm L, code_frm s p = c.
Proof.
  induction (lt_wf c) as [c _ IH]. rewrite formula_value_eq in POS.
  destruct (result_shape c 6 2) eqn: ATOM.
  - obtain (c' & c'' & EQ) with ATOM by result_shape2. subst c. repeat rewrite child_node in POS. simpl List.nth in POS.
    destruct (relation_shape c' c'') eqn: REL; [eapply relation_shape_sound; exact REL | ].
    destruct (equation_shape c' c'') eqn: EQN; [eapply equation_shape_sound; exact EQN | ]. simpl in POS. lia.
  - destruct (result_shape c 7 1) eqn: NEG.
    + obtain [c' EQ] with NEG by result_shape1. subst c. rewrite child_node in POS. simpl List.nth in POS.
      pose proof (node_child1 7 c') as LT. obtain [p EQ] with LT POS by IH.
      exists (Neg_frm p). change (node 7 [code_frm s p] = node 7 [c']). rewrite EQ. reflexivity.
    + destruct (result_shape c 8 2) eqn: IMP.
      * obtain (c' & c'' & EQ) with IMP by result_shape2. subst c. repeat rewrite child_node in POS. simpl List.nth in POS.
        pose proof (node_child2a 8 c' c'') as LT. pose proof (node_child2b 8 c' c'') as LT'.
        assert (POS' : 0 < formula_value c') by nia. assert (POS'' : 0 < formula_value c'') by nia.
        obtain [p EQ] with LT POS' by IH. obtain [p' EQ'] with LT' POS'' by IH.
        exists (Imp_frm p p'). change (node 8 [code_frm s p; code_frm s p'] = node 8 [c'; c'']). rewrite EQ. rewrite EQ'. reflexivity.
      * destruct (result_shape c 9 2) eqn: ALL; [ | lia].
        obtain (x & c' & EQ) with ALL by result_shape2. subst c. rewrite child_node in POS. simpl List.nth in POS.
        pose proof (node_child2b 9 x c') as LT. obtain [p EQ] with LT POS by IH.
        exists (All_frm x p). change (node 9 [x; code_frm s p] = node 9 [x; c']). rewrite EQ. reflexivity.
Qed.

Lemma relation_shape_complete (R : L.(relation_symbols)) (ts : trms L (L.(relation_arity_table) R))
  : relation_shape (node 3 [zero_code; numeral_code (s.(relations).(symbol_code) R)]) (Arith2.code_trm (quote_trms s ts)) = true.
Proof.
  unfold relation_shape. rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
  rewrite numeral_value_spec. rewrite args_value_complete. simpl pred.
  assert (VALID : s.(relations).(symbol_valid) (s.(relations).(symbol_code) R) = true).
  { rewrite symbol_valid_spec. now exists R. }
  rewrite VALID. rewrite symbol_arity_spec. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma equation_shape_complete (t : trm L) (t' : trm L)
  : equation_shape (node 4 [zero_code; code_trm s t]) (code_trm s t') = true.
Proof.
  unfold equation_shape. rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
  unfold is_trm_code. rewrite term_value_complete. rewrite term_value_complete. reflexivity.
Qed.

Lemma formula_value_complete (p : frm L)
  : formula_value (code_frm s p) = 1.
Proof.
  induction p as [R ts | t t' | p IH | p IH p' IH' | x p IH].
  - change (formula_value (node 6 [Arith2.code_trm (Plus Zero (numeral (s.(relations).(symbol_code) R))); Arith2.code_trm (quote_trms s ts)]) = 1).
    rewrite code_Plus. rewrite <- numeral_code_spec. change (Arith2.code_trm Zero) with zero_code.
    rewrite formula_value_eq. rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
    rewrite relation_shape_complete. reflexivity.
  - change (formula_value (node 6 [node 4 [zero_code; code_trm s t]; code_trm s t']) = 1).
    rewrite formula_value_eq. rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
    rewrite equation_shape_complete. rewrite orb_true_r. reflexivity.
  - change (formula_value (node 7 [code_frm s p]) = 1).
    rewrite formula_value_eq. repeat rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb. exact IH.
  - change (formula_value (node 8 [code_frm s p; code_frm s p']) = 1).
    rewrite formula_value_eq. repeat rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb.
    rewrite IH. rewrite IH'. reflexivity.
  - change (formula_value (node 9 [x; code_frm s p]) = 1).
    rewrite formula_value_eq. repeat rewrite result_shape_node_eq. repeat rewrite child_node. simpl List.nth. simpl List.length. simpl Nat.eqb. simpl andb. exact IH.
Qed.

Lemma is_frm_code_spec (c : nat)
  : is_frm_code c = true <-> (exists p : frm L, code_frm s p = c).
Proof.
  unfold is_frm_code. rewrite Nat.ltb_lt. split.
  - apply formula_value_sound.
  - intros [p <-]. rewrite formula_value_complete. lia.
Qed.

End VALIDATION.

#[global] Arguments term_value {L} (s) (c).
#[global] Arguments args_value {L} (s) (c).
#[global] Arguments formula_value {L} (s) (c).
#[global] Arguments is_trm_code {L} (s) (c).
#[global] Arguments is_frm_code {L} (s) (c).

Definition single_subst_check (x : nat) (ct : nat) : nat -> nat -> nat -> bool :=
  Arith2.subst_check (one_sigma' x ct).

#[local] Hint Extern 1 (isPR _ (fun _ => Nat.b2n (Arith2.subst_check _ _ _ _))) => simple eapply isPR4_compose with (f := fun sigma => fun c => fun r => fun tr => Nat.b2n (Arith2.subst_check sigma c r tr)) : pr.
#[local] Hint Resolve isPR4_subst_check isPR2_one_sigma' : pr.

Corollary isPR5_single_subst_check
  : isPR5 (fun x => fun ct => fun cp => fun cr => fun tr => Nat.b2n (single_subst_check x ct cp cr tr)).
Proof.
  unfold isPR5, single_subst_check. auto 40 with pr.
Defined.

Lemma quote_single_subst {L : language} (s : signature L) (x : ivar) (t : trm L) (p : frm L)
  : quote_frm s (subst_frm (one_subst x t) p) = subst_frm (one_subst x (quote_trm s t)) (quote_frm s p).
Proof.
  rewrite quote_subst_frm. apply equiv_subst_in_frm_implies_subst_frm_same. intros z FREE. apply quote_one_subst.
Qed.

Lemma single_subst_check_sound {L : language} (s : signature L) (x : ivar) (t : trm L) (p : frm L) (cr : nat) (tr : nat)
  (CHECK : single_subst_check x (code_trm s t) (code_frm s p) cr tr = true)
  : cr = code_frm s (subst_frm (one_subst x t) p).
Proof.
  unfold single_subst_check, code_trm, code_frm in CHECK. rewrite <- one_sigma_eq in CHECK.
  obtain EQ with CHECK by subst_check_one_sound. rewrite EQ. unfold code_frm. rewrite quote_single_subst. reflexivity.
Qed.

Definition single_subst_trace {L : language} (s : signature L) (x : ivar) (t : trm L) (p : frm L) : nat :=
  encode_list id (frm_trace (one_subst x (quote_trm s t)) (one_sigma x (quote_trm s t)) (quote_frm s p)).

Lemma single_subst_trace_check {L : language} (s : signature L) (x : ivar) (t : trm L) (p : frm L)
  : single_subst_check x (code_trm s t) (code_frm s p) (code_frm s (subst_frm (one_subst x t) p)) (single_subst_trace s x t p) = true.
Proof.
  unfold single_subst_check, single_subst_trace, code_trm, code_frm.
  rewrite quote_single_subst. rewrite <- one_sigma_eq. apply subst_check_one_complete.
Qed.

Corollary single_subst_check_complete {L : language} (s : signature L) (x : ivar) (t : trm L) (p : frm L)
  : exists tr : nat, single_subst_check x (code_trm s t) (code_frm s p) (code_frm s (subst_frm (one_subst x t) p)) tr = true.
Proof.
  exists (single_subst_trace s x t p). apply single_subst_trace_check.
Qed.

Lemma code_is_free_spec {L : language} (s : signature L) (x : ivar) (p : frm L)
  : Arith2.code_is_free x (code_frm s p) = Nat.b2n (is_free_in_frm x p).
Proof.
  unfold code_frm. rewrite code_is_free_frm. rewrite quote_frm_free. reflexivity.
Qed.

Lemma code_frm_imp_inv {L : language} (s : signature L) (p : frm L)
  (TAG : tag_of (code_frm s p) = 8)
  : exists p' : frm L, exists p'' : frm L, p = Imp_frm p' p''.
Proof.
  destruct p as [R ts | t t' | p | p p' | x p]; unfold code_frm in TAG; simpl quote_frm in TAG; simpl Arith2.code_frm in TAG; rewrite tag_of_node in TAG; try discriminate TAG.
  now exists p, p'.
Qed.

Definition syntax {L : language} (s : signature L) : FolCoding.syntax L :=
  {|
    FolCoding.code_trm := code_trm s;
    FolCoding.code_frm := code_frm s;
    FolCoding.code_frm_inj := code_frm_inj s;
    FolCoding.code_function := s.(functions).(symbol_code);
    FolCoding.code_constant := s.(constants).(symbol_code);
    FolCoding.code_relation := s.(relations).(symbol_code);
    FolCoding.mk_con := mk_con;
    FolCoding.mk_fun := mk_fun;
    FolCoding.mk_rel := mk_rel;
    FolCoding.mk_eq := mk_eq;
    FolCoding.mk_con_isPR := isPR1_mk_con;
    FolCoding.mk_fun_isPR := isPR2_mk_fun;
    FolCoding.mk_rel_isPR := isPR2_mk_rel;
    FolCoding.mk_eq_isPR := isPR2_mk_eq;
    FolCoding.code_trm_Var := fun _ => eq_refl;
    FolCoding.code_trm_Con := code_trm_Con s;
    FolCoding.code_trm_Fun := code_trm_Fun s;
    FolCoding.code_frm_Rel := code_frm_Rel s;
    FolCoding.code_frm_Eqn := code_frm_Eqn s;
    FolCoding.code_frm_Neg := fun _ => eq_refl;
    FolCoding.code_frm_Imp := fun _ => fun _ => eq_refl;
    FolCoding.code_frm_All := fun _ => fun _ => eq_refl;
    FolCoding.code_frm_imp_inv := code_frm_imp_inv s;
    FolCoding.is_trm_code := is_trm_code s;
    FolCoding.is_frm_code := is_frm_code s;
    FolCoding.is_trm_code_isPR := isPR1_is_trm_code s;
    FolCoding.is_frm_code_isPR := isPR1_is_frm_code s;
    FolCoding.is_trm_code_spec := is_trm_code_spec s;
    FolCoding.is_frm_code_spec := is_frm_code_spec s;
    FolCoding.code_is_free := Arith2.code_is_free;
    FolCoding.code_is_free_isPR := isPR2_code_is_free;
    FolCoding.code_is_free_spec := code_is_free_spec s;
    FolCoding.function_valid := s.(functions).(symbol_valid);
    FolCoding.relation_valid := s.(relations).(symbol_valid);
    FolCoding.function_arity := s.(functions).(symbol_arity);
    FolCoding.relation_arity := s.(relations).(symbol_arity);
    FolCoding.function_valid_isPR := s.(functions).(symbol_valid_isPR);
    FolCoding.relation_valid_isPR := s.(relations).(symbol_valid_isPR);
    FolCoding.function_arity_isPR := s.(functions).(symbol_arity_isPR);
    FolCoding.relation_arity_isPR := s.(relations).(symbol_arity_isPR);
    FolCoding.function_valid_spec := s.(functions).(symbol_valid_spec);
    FolCoding.relation_valid_spec := s.(relations).(symbol_valid_spec);
    FolCoding.function_arity_spec := s.(functions).(symbol_arity_spec);
    FolCoding.relation_arity_spec := s.(relations).(symbol_arity_spec);
    FolCoding.subst_check := single_subst_check;
    FolCoding.subst_check_isPR := isPR5_single_subst_check;
    FolCoding.subst_check_sound := single_subst_check_sound s;
    FolCoding.subst_check_complete := single_subst_check_complete s
  |}.

#[global] Arguments syntax {L} (s).

End FolSyntaxCoding.
