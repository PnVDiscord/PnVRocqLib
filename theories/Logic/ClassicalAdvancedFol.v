Require Import Stdlib.Arith.Wf_nat.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Prelude.ClassicalFacts.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.X.
Require Import PnV.Data.Vector.
Require Import PnV.Data.Aczel.
Require Import PnV.Math.ThN.
Require Import PnV.Math.BooleanAlgebra.
Require Import PnV.Math.SetTheory.
Require Import PnV.Math.ClassicalSetTheory.
Require Import PnV.Math.ClassicalCardinal.
Require Import PnV.Math.ClassicalTopology.
Require Import PnV.Logic.ClassicalFol.
Require Import PnV.Logic.ProofTheoryFol.
Require Export PnV.Logic.AdvancedFol.
Require Export PnV.Logic.ExtraFol.

#[local] Hint Rewrite @eqb_spec@{Set} @eqb_spec@{Set_u} : simplication_hints.

Module FolCardinal.

Import TypeTheoreticImplementation.

Theorem card_sentence_eq_card_frm {L : language}
  : Cardinality.ofType (sentence L) == Cardinality.ofType (frm L).
Proof.
  eapply antisymmetry.
  - eapply Cardinal2.Cardinality_ofType_le_ofType with (f := @proj1_sig (frm L) (fun p => L.null (fvs_frm p) = true)).
    intros [p Hp] [q Hq] EQ; simpl in EQ. now setoid_rewrite exist_eq_bool.
  - eapply Cardinal2.Cardinality_ofType_le_ofType with (f := fun p : frm L => @exist _ _ (closed_frm (Neg_frm p)) (closed_frm_is_sentence (Neg_frm p))).
    intros p q EQ.
    enough (INJ : forall xs, forall ys, close_ivars (Neg_frm p) xs = close_ivars (Neg_frm q) ys -> p = q).
    { eapply INJ. exact (f_equal (@proj1_sig _ _) EQ). }
    induction xs as [ | x xs IH], ys as [ | y ys]; simpl; intros H; try congruence.
    inv H; eapply IH; eauto.
Qed.

Lemma frm_nat_le {L : language}
  : Cardinality.ofType nat =< Cardinality.ofType (frm L).
Proof.
  eapply Cardinal2.Cardinality_ofType_le_ofType with (f := fun n => @Eqn_frm L (Var_trm n) (Var_trm n)).
  intros x1 x2 EQ. congruence.
Qed.

Lemma frm_square_le {L : language}
  : Cardinality.ofType (frm L * frm L) =< Cardinality.ofType (frm L).
Proof.
  eapply Cardinal2.Cardinality_ofType_le_ofType with (f := fun '(p, q) => @Imp_frm L p q).
  intros [p q] [p' q'] EQ. congruence.
Qed.

Section TERM_CARDINALITY.

Import ListNotations.

Context {L : language} {A : Type@{Set_u}}.

Fixpoint dummy_trms (n : nat) : trms L n :=
  match n with
  | O => O_trms
  | S n' => S_trms n' (Var_trm O) (dummy_trms n')
  end.

Variable label : (L.(function_symbols) + L.(constant_symbols) + nat)%type -> A.

Hypothesis label_inj : forall a, forall a', label a = label a' -> a = a'.

Fixpoint trm_rose (t : trm L) : B.rose A :=
  match t with
  | Var_trm x => B.leaf (label (inr x))
  | Fun_trm f ts => B.node [B.leaf (label (inl (inl f))); trms_rose ts]
  | Con_trm c => B.leaf (label (inl (inr c)))
  end
with trms_rose {n : nat} (ts : trms L n) : B.rose A :=
  match ts with
  | O_trms => B.node []
  | S_trms _ t ts => B.node [trm_rose t; trms_rose ts]
  end.

Lemma trm_rose_inj (t : trm L)
  : forall t', trm_rose t = trm_rose t' -> t = t'
with trms_rose_inj (n : nat) (ts : trms L n)
  : forall ts', trms_rose ts = trms_rose ts' -> ts = ts'.
Proof.
  - destruct t as [x | f ts | c]; intros t' EQ; destruct t' as [x' | f' ts' | c']; simpl in EQ; try discriminate.
    + injection EQ as EQ. apply label_inj in EQ. congruence.
    + injection EQ as EQ. apply label_inj in EQ. discriminate.
    + injection EQ as EQf EQts. apply label_inj in EQf.
      injection EQf as EQf. subst f'. f_equal. now eapply trms_rose_inj.
    + injection EQ as EQ. apply label_inj in EQ. discriminate.
    + injection EQ as EQ. apply label_inj in EQ. congruence.
  - destruct ts as [ | n t ts].
    + intros ts'. pattern ts'. revert ts'. eapply trms_case0. reflexivity.
    + intros ts'. pattern ts'. revert ts'. eapply trms_caseS. intros t' ts' EQ.
      simpl in EQ. injection EQ as EQt EQts. f_equal.
      * now eapply trm_rose_inj.
      * now eapply trms_rose_inj.
Qed.

End TERM_CARDINALITY.

Section FORMULA_CARDINALITY.

Import ListNotations.

Context {L : language}.

#[local] Abbreviation syntax_label := (L.(function_symbols) + L.(constant_symbols) + L.(relation_symbols) + nat)%type.

Definition term_label (a : L.(function_symbols) + L.(constant_symbols) + nat) : syntax_label :=
  match a with
  | inl s => inl (inl s)
  | inr n => inr n
  end.

Lemma term_label_inj a a'
  (H_EQ : term_label a = term_label a')
  : a = a'.
Proof.
  destruct a as [s | n], a' as [s' | n']; simpl in *; congruence.
Qed.

Fixpoint frm_rose (p : frm L) : B.rose syntax_label :=
  match p with
  | Rel_frm R ts => B.node [B.leaf (inr 0); B.leaf (inl (inr R)); trms_rose term_label ts]
  | Eqn_frm t1 t2 => B.node [B.leaf (inr 1); trm_rose term_label t1; trm_rose term_label t2]
  | Neg_frm p1 => B.node [B.leaf (inr 2); frm_rose p1]
  | Imp_frm p1 p2 => B.node [B.leaf (inr 3); frm_rose p1; frm_rose p2]
  | All_frm y p1 => B.node [B.leaf (inr 4); B.leaf (inr y); frm_rose p1]
  end.

Lemma frm_rose_inj (p : frm L)
  : forall p', frm_rose p = frm_rose p' -> p = p'.
Proof.
  induction p as [R ts | t u | p IH | p IHp q IHq | x p IH]; intros q' EQ; destruct q' as [R' ts' | t' u' | p' | p' q' | x' p']; simpl in EQ; try discriminate.
  - injection EQ as EQ1 EQ2. subst R'. f_equal. eapply trms_rose_inj; [exact term_label_inj | exact EQ2].
  - injection EQ as EQ1 EQ2. f_equal; eapply trm_rose_inj; try exact term_label_inj; eassumption.
  - injection EQ as EQ1. f_equal. now eapply IH.
  - injection EQ as EQ1 EQ2. f_equal; [now eapply IHp | now eapply IHq].
  - injection EQ as EQ1 EQ2. subst x'. f_equal. now eapply IH.
Qed.

End FORMULA_CARDINALITY.

Section CARDINALITY.

#[global]
Instance language_hasSize : hasSize language :=
  fun L : language => Cardinality.ofType (L.(function_symbols) + L.(constant_symbols) + L.(relation_symbols)).

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Lemma trm_card_eq (L : language)
  : size_of (trm L) == Cardinality.ofType (L.(function_symbols) + L.(constant_symbols) + nat)%type.
Proof.
  eapply antisymmetry.
  - transitivity (Cardinality.ofType (B.rose (L.(function_symbols) + L.(constant_symbols) + nat))).
    + eapply Cardinal2.Cardinality_ofType_le_ofType with (f := trm_rose (fun x => x)). eapply trm_rose_inj. auto.
    + eapply rose_le_infinite; [eapply Cardinal2.Cardinality_ofType_le_ofType with (f := @inr (L.(function_symbols) + L.(constant_symbols)) nat) | reflexivity]. congruence.
  - set (label := fun a =>
      match a with
      | inl (inl f) => Fun_trm f (dummy_trms (L.(function_arity_table) f))
      | inl (inr c) => Con_trm c
      | inr n => Var_trm n
      end
    ).
    eapply Cardinal2.Cardinality_ofType_le_ofType with (f := label).
    intros [[f | c] | n] [[f' | c'] | n'] EQ; simpl in EQ; congruence.
Qed.

Lemma frm_card_eq (L : language)
  : size_of (frm L) == Cardinality.ofType (L.(function_symbols) + L.(constant_symbols) + L.(relation_symbols) + nat)%type.
Proof.
  eapply antisymmetry.
  - transitivity (Cardinality.ofType (B.rose (L.(function_symbols) + L.(constant_symbols) + L.(relation_symbols) + nat))).
    + eapply Cardinal2.Cardinality_ofType_le_ofType with (f := @frm_rose L). exact frm_rose_inj.
    + eapply rose_le_infinite; [eapply Cardinal2.Cardinality_ofType_le_ofType with (f := @inr (L.(function_symbols) + L.(constant_symbols) + L.(relation_symbols)) nat) | reflexivity]. congruence.
  - set (label := fun a =>
      match a with
      | inl (inl (inl f)) => Eqn_frm (Fun_trm f (dummy_trms (L.(function_arity_table) f))) (Var_trm 0)
      | inl (inl (inr c)) => Eqn_frm (Con_trm c) (Var_trm 0)
      | inl (inr R) => Rel_frm R (dummy_trms (L.(relation_arity_table) R))
      | inr n => Eqn_frm (Var_trm n) (Var_trm 0)
      end
    ).
    eapply Cardinal2.Cardinality_ofType_le_ofType with (f := label).
    intros [[[f | c] | R] | n] [[[f' | c'] | R'] | n'] EQ; simpl in EQ; congruence.
Qed.

Theorem frm_card (L : language)
  : size_of (frm L) == Cardinality.add (size_of L) (size_of nat).
Proof.
  unfold size_of. unfold Type_hasSize, language_hasSize.
  rewrite <- Cardinal2.Cardinality_ofType_sum_eq. eapply frm_card_eq.
Qed.

End CARDINALITY.

Section AUGMENTED_SYNTAX.

Context {L : language} {C : Type@{Set_u}} (code_constant : C -> frm L).

Hypothesis code_constant_inj : forall c, forall c', code_constant c = code_constant c' -> c = c'.

#[local] Abbreviation L' := (augmented_language L C).

Fixpoint augmented_trm_code (t : trm L') : frm L :=
  match t with
  | Var_trm x => All_frm 0 (Eqn_frm (Var_trm x) (Var_trm 0))
  | Fun_trm f ts => All_frm 1 (Imp_frm (Eqn_frm (@Fun_trm L f (dummy_trms (function_arity_table L f))) (Var_trm 0)) (augmented_trms_code ts))
  | Con_trm (inl c) => All_frm 2 (Eqn_frm (Con_trm c) (Var_trm 0))
  | Con_trm (inr c) => All_frm 3 (code_constant c)
  end
with augmented_trms_code {n : nat} (ts : trms L' n) : frm L :=
  match ts with
  | O_trms => Bot_frm
  | S_trms _ t ts' => Imp_frm (augmented_trm_code t) (augmented_trms_code ts')
  end.

Fixpoint augmented_trm_code_inj (t : trm L') {struct t} : forall t', augmented_trm_code t = augmented_trm_code t' -> t = t'
with augmented_trms_code_inj (n : nat) (ts : trms L' n) {struct ts} : forall ts', augmented_trms_code ts = augmented_trms_code ts' -> ts = ts'.
Proof.
  - destruct t as [x | f ts | [c | c]]; intros t' EQ; destruct t' as [x' | f' ts' | [c' | c']]; simpl in EQ; try discriminate.
    + now injection EQ as ->.
    + injection EQ as EQf EQdummy EQts.
      assert (E : f = f') by exact EQf.
      subst f'. f_equal. eapply augmented_trms_code_inj. exact EQts.
    + now injection EQ as ->.
    + injection EQ as EQ. enough (c = c') by congruence. now eapply code_constant_inj.
  - destruct ts as [ | n t ts].
    + intros ts'. pattern ts'. revert ts'. eapply trms_case0. reflexivity.
    + intros ts'. pattern ts'. revert ts'. eapply trms_caseS. intros t' ts' EQ.
      simpl in EQ. injection EQ as EQt EQts. f_equal.
      * eapply augmented_trm_code_inj. exact EQt.
      * eapply augmented_trms_code_inj. exact EQts.
Qed.

Fixpoint augmented_frm_code (p : frm L') : frm L :=
  match p with
  | Rel_frm R ts => All_frm 0 (Imp_frm (@Rel_frm L R (dummy_trms (relation_arity_table L R))) (augmented_trms_code ts))
  | Eqn_frm t u => All_frm 1 (Imp_frm (augmented_trm_code t) (augmented_trm_code u))
  | Neg_frm p => All_frm 2 (augmented_frm_code p)
  | Imp_frm p q => All_frm 3 (Imp_frm (augmented_frm_code p) (augmented_frm_code q))
  | All_frm x p => All_frm 4 (All_frm x (augmented_frm_code p))
  end.

Lemma augmented_frm_code_inj (p : frm L')
  : forall q, augmented_frm_code p = augmented_frm_code q -> p = q.
Proof.
  induction p as [R ts | t u | p IH | p IHp q IHq | x p IH]; intros q' EQ; destruct q' as [R' ts' | t' u' | p' | p' q' | x' p']; simpl in EQ; try discriminate.
  - injection EQ as EQR EQdummy EQts.
    assert (R = R') as E by exact EQR.
    subst R'. f_equal. eapply augmented_trms_code_inj. exact EQts.
  - injection EQ as EQ1 EQ2. f_equal; eapply augmented_trm_code_inj; eassumption.
  - injection EQ as EQ. f_equal. now apply IH.
  - injection EQ as EQp EQq. f_equal; [now apply IHp | now apply IHq].
  - injection EQ as EQx EQp. subst x'. f_equal. now apply IH.
Qed.

End AUGMENTED_SYNTAX.

Lemma augmented_frm_le {L : language} {C : Type@{Set_u}}
  (C_LE : Cardinality.ofType C =< Cardinality.ofType (frm L))
  : Cardinality.ofType (frm (augmented_language L C)) =< Cardinality.ofType (frm L).
Proof.
  destruct C_LE as [f f_cong f_inj].
  eapply Cardinal2.Cardinality_ofType_le_ofType with (f := @augmented_frm_code L C f).
  eapply augmented_frm_code_inj. exact f_inj.
Qed.

Lemma augmented_trm_le {L : language} {C : Type@{Set_u}}
  (C_LE : Cardinality.ofType C =< Cardinality.ofType (frm L))
  : Cardinality.ofType (trm (augmented_language L C)) =< Cardinality.ofType (frm L).
Proof.
  destruct C_LE as [f f_cong f_inj].
  eapply Cardinal2.Cardinality_ofType_le_ofType with (f := @augmented_trm_code L C f).
  eapply augmented_trm_code_inj. exact f_inj.
Qed.

Section AUGMENTED_ROSE.

Import ListNotations.

Context {L : language} {C : Type@{Set_u}}.

#[local] Abbreviation L' := (augmented_language L C).
#[local] Abbreviation label := (frm L + C)%type.

Definition rose_tag (n : nat) : B.rose label :=
  B.leaf (inl (@Eqn_frm L (Var_trm n) (Var_trm n))).

Fixpoint augmented_trm_rose (t : trm L') : B.rose label :=
  match t with
  | Var_trm x => B.node [rose_tag 0; B.leaf (inl (Eqn_frm (Var_trm x) (Var_trm 0)))]
  | Fun_trm f ts => B.node [rose_tag 1; B.leaf (inl (Eqn_frm (@Fun_trm L f (@FolCardinal.dummy_trms L (function_arity_table L f))) (Var_trm 0))); augmented_trms_rose ts]
  | Con_trm (inl c) => B.node [rose_tag 2; B.leaf (inl (Eqn_frm (Con_trm c) (Var_trm 0)))]
  | Con_trm (inr c) => B.node [rose_tag 3; B.leaf (inr c)]
  end
with augmented_trms_rose {n : nat} (ts : trms L' n) : B.rose label :=
  match ts with
  | O_trms => B.node []
  | S_trms _ t ts' => B.node [augmented_trm_rose t; augmented_trms_rose ts']
  end.

Fixpoint augmented_trm_rose_inj (t : trm L') {struct t}
  : forall t', augmented_trm_rose t = augmented_trm_rose t' -> t = t'
with augmented_trms_rose_inj (n : nat) (ts : trms L' n) {struct ts}
  : forall ts', augmented_trms_rose ts = augmented_trms_rose ts' -> ts = ts'.
Proof.
  - destruct t as [x | f ts | [c | c]];
      intros t' EQ; destruct t' as [x' | f' ts' | [c' | c']];
      simpl in EQ; try discriminate.
    + now injection EQ as ->.
    + injection EQ as EQf EQdummy EQts.
      subst f'. f_equal. eapply augmented_trms_rose_inj. exact EQts.
    + now injection EQ as ->.
    + now injection EQ as ->.
  - destruct ts as [ | n t ts].
    + intros ts'. pattern ts'. revert ts'. eapply trms_case0. reflexivity.
    + intros ts'. pattern ts'. revert ts'. eapply trms_caseS. intros t' ts' EQ.
      simpl in EQ. injection EQ as EQt EQts. f_equal.
      * eapply augmented_trm_rose_inj. exact EQt.
      * eapply augmented_trms_rose_inj. exact EQts.
Qed.

Fixpoint augmented_frm_rose (p : frm L') : B.rose label :=
  match p with
  | Rel_frm R ts => B.node [rose_tag 0; B.leaf (inl (@Rel_frm L R (@FolCardinal.dummy_trms L (relation_arity_table L R)))); augmented_trms_rose ts]
  | Eqn_frm t u => B.node [rose_tag 1; augmented_trm_rose t; augmented_trm_rose u]
  | Neg_frm p => B.node [rose_tag 2; augmented_frm_rose p]
  | Imp_frm p q => B.node [rose_tag 3; augmented_frm_rose p; augmented_frm_rose q]
  | All_frm x p => B.node [rose_tag 4; rose_tag x; augmented_frm_rose p]
  end.

Lemma augmented_frm_rose_inj (p : frm L')
  : forall q, augmented_frm_rose p = augmented_frm_rose q -> p = q.
Proof.
  induction p as [R ts | t u | p IH | p IHp q IHq | x p IH];
    intros q' EQ; destruct q' as [R' ts' | t' u' | p' | p' q' | x' p'];
    simpl in EQ; try discriminate.
  - injection EQ as EQR EQdummy EQts.
    subst R'. f_equal. eapply augmented_trms_rose_inj. exact EQts.
  - injection EQ as EQt EQu. f_equal; eapply augmented_trm_rose_inj; eassumption.
  - injection EQ as EQ. f_equal. now apply IH.
  - injection EQ as EQp EQq. f_equal; [now apply IHp | now apply IHq].
  - injection EQ as EQx EQp. subst x'. f_equal. now apply IH.
Qed.

End AUGMENTED_ROSE.

Lemma augmented_frm_le_bound `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)} {L : language} {C : Type@{Set_u}} (A : Type@{Set_u})
  (FRM_LE : Cardinality.ofType (frm L) =< Cardinality.ofType A)
  (C_LE : Cardinality.ofType C =< Cardinality.ofType A)
  : Cardinality.ofType (frm (augmented_language L C)) =< Cardinality.ofType A.
Proof.
  assert (NAT_LE : Cardinality.ofType nat =< Cardinality.ofType A).
  { transitivity (Cardinality.ofType (frm L)); [exact (@FolCardinal.frm_nat_le L) | exact FRM_LE]. }
  transitivity (Cardinality.ofType (B.rose (frm L + C))).
  - eapply Cardinal2.Cardinality_ofType_le_ofType with (f := @augmented_frm_rose L C). exact augmented_frm_rose_inj.
  - eapply rose_le_infinite; eauto. eapply sum_le_infinite; eauto.
Qed.

End FolCardinal.

Module HenkinCardinal.

Import TypeTheoreticImplementation.

Section CARDINALITY.

Variable L : language.

Lemma sum_le_frm (A : Type@{Set_u}) (B : Type@{Set_u})
  (A_LE : Cardinality.ofType A =< Cardinality.ofType (frm L))
  (B_LE : Cardinality.ofType B =< Cardinality.ofType (frm L))
  : Cardinality.ofType (A + B) =< Cardinality.ofType (frm L).
Proof.
  destruct A_LE as [f f_cong f_inj], B_LE as [g g_cong g_inj].
  eapply Cardinal2.Cardinality_ofType_le_ofType with (f := B.either (fun p => Neg_frm (f p)) (fun p => All_frm O (g p))).
  intros [a | b] [a' | b'] EQ; inversion EQ; subst.
  - f_equal. now apply f_inj.
  - f_equal. now apply g_inj.
Qed.

Lemma ivar_prod_le_frm (A : Type@{Set_u})
  (LE : Cardinality.ofType A =< Cardinality.ofType (frm L))
  : Cardinality.ofType (ivar * A) =< Cardinality.ofType (frm L).
Proof.
  transitivity (Cardinality.ofType (frm L * frm L)).
  - eapply Cardinal2.Cardinality_ofType_prod_le.
    + exact (@FolCardinal.frm_nat_le L).
    + exact LE.
  - exact (@FolCardinal.frm_square_le L).
Qed.

Lemma stage_le_frm (k : nat)
  : Cardinality.ofType (AdvancedFol1_i.Henkin_constants_stage L k) =< Cardinality.ofType (frm L).
Proof.
  induction k as [ | k IH]; simpl.
  - eapply Cardinal2.Cardinality_ofType_le_ofType with (f := Empty_set_rect (fun _ => frm L)). intros [].
  - eapply sum_le_frm; eauto.
    eapply ivar_prod_le_frm. eapply FolCardinal.augmented_frm_le. exact IH.
Qed.

Context `{Axms : ClassicalAxioms (b_AC := true)}.

Theorem constants_le_frm
  : Cardinality.ofType (AdvancedFol1_i.Henkin_constants L) =< Cardinality.ofType (frm L).
Proof.
  assert (EMBED : forall k : nat, exists f : (ivar * frm (AdvancedFol1_i.L_stage L k)) -> frm L, forall xy, forall xy', f xy = f xy' -> xy = xy').
  { intros k.
    assert (BOUND : Cardinality.ofType (ivar * frm (AdvancedFol1_i.L_stage L k)) =< Cardinality.ofType (frm L)).
    { eapply ivar_prod_le_frm. eapply FolCardinal.augmented_frm_le. exact (stage_le_frm k). }
    destruct BOUND as [f f_cong f_inj]. exists f. exact f_inj.
  }
  obtain [f f_inj] with EMBED by Axiom_of_Choice.
  transitivity (Cardinality.ofType (ivar * frm L)).
  - eapply Cardinal2.Cardinality_ofType_le_ofType with (f := fun hc : AdvancedFol1_i.Henkin_constants L => (projT1 hc, f (projT1 hc) (projT2 hc))).
    intros [k xy] [k' xy'] EQ. cbn in EQ. injection EQ as EQ_k EQ_f. subst k'. f_equal. now apply f_inj.
  - eapply ivar_prod_le_frm. reflexivity.
Qed.

Theorem frm_le_frm
  : Cardinality.ofType (frm (augmented_language L (AdvancedFol1_i.Henkin_constants L))) =< Cardinality.ofType (frm L).
Proof.
  eapply FolCardinal.augmented_frm_le. exact constants_le_frm.
Qed.

Theorem trm_le_frm
  : Cardinality.ofType (trm (augmented_language L (AdvancedFol1_i.Henkin_constants L))) =< Cardinality.ofType (frm L).
Proof.
  eapply FolCardinal.augmented_trm_le. exact constants_le_frm.
Qed.

End CARDINALITY.

End HenkinCardinal.

Module AdvancedFol2.

Import FolNotations.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.
#[local] Abbreviation In := L.In.

Import FolHilbert.

#[local] Hint Resolve fact1_of_1_2_8 fact2_of_1_2_8 fact3_of_1_2_8 fact4_of_1_2_8 fact5_of_1_2_8 lemma1_of_1_2_11 : core.

Section COMPLETENESS_OF_HilbertCalculus.

Import AdvancedFol1_i.
Import AdvancedFol1_ii.

#[local] Existing Instance V.vec_isSetoid.

Context {L : language} {function_symbols_hasEqDec : hasEqDec L.(function_symbols)} {constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)} {relation_symbols_hasEqDec : hasEqDec L.(relation_symbols)}.

#[local] Abbreviation L' := (augmented_language L (Henkin_constants L)).

#[local] Existing Instance Henkin_constants_hasEqDec.

#[local] Existing Instance abstract_Henkin_constants_instance.

Variable X : ensemble (frm L).

Hypothesis CONSISTENT : X ⊬ Bot_frm.

Let Hbase : ensemble (frm L') :=
  E.union (HenkinAxiomSet (Henkin_constants_hasEqDec := Henkin_constants_hasEqDec)) (E.image embed_frm X).

Lemma Hbase_consistent
  : Hbase ⊬ Bot_frm.
Proof.
  intros H.
  assert (INC : inconsistent Hbase).
  { rewrite inconsistent_iff. exact H. }
  unfold Hbase in INC.
  rewrite <- AddHenkin_embed_equiconsistent in INC.
  rewrite inconsistent_iff in INC.
  erewrite @embed_frm_proves_iff with (Henkin_constants := Henkin_constants L) (p := Bot_frm) in INC.
  eapply CONSISTENT. exact INC.
Qed.

Section WITH_MCS.

Variable MaxCS : ensemble (frm L').

Hypothesis MaxCS_incl_Hbase : Hbase \subseteq MaxCS.

Hypothesis MaxCS_consistent : MaxCS ⊬ Bot_frm.

Hypothesis MaxCS_maximal : forall Delta' : ensemble (frm L'), MaxCS \subseteq Delta' -> Delta' ⊬ Bot_frm -> Delta' \subseteq MaxCS.

Lemma MaxCS_closed (phi : frm L')
  (PROVE : MaxCS ⊢ phi)
  : phi \in MaxCS.
Proof.
  assert (CONS : E.insert phi MaxCS ⊬ Bot_frm).
  { intros INC. eapply MaxCS_consistent.
    enough (MaxCS ⊢ Imp_frm phi Bot_frm).
    { eapply for_Imp_E; eauto. }
    eapply ImplicationI. exact INC.
  }
  eapply MaxCS_maximal with (Delta' := E.insert phi MaxCS).
  - intros psi Hpsi. right. exact Hpsi.
  - exact CONS.
  - left. reflexivity.
Qed.

Lemma MaxCS_infers_iff (phi : frm L')
  : MaxCS ⊢ phi <-> phi \in MaxCS.
Proof.
  split.
  - eapply MaxCS_closed.
  - intros IN. eapply ByAssumption. exact IN.
Qed.

Lemma MaxCS_complete (phi : frm L')
  : phi \in MaxCS \/ Neg_frm phi \in MaxCS.
Proof.
  pose proof (classic (phi \in MaxCS)) as [YES | NO]; [left; trivial | right].
  eapply MaxCS_closed. eapply NegationI.
  assert (INC : E.insert phi MaxCS ⊢ Bot_frm \/ E.insert phi MaxCS ⊬ Bot_frm) by eapply classic.
  destruct INC as [IN | NOT_IN]; trivial.
  exfalso. eapply NO. eapply MaxCS_maximal with (Delta' := E.insert phi MaxCS).
  - intros psi Hpsi. right. exact Hpsi.
  - exact NOT_IN.
  - left. reflexivity.
Qed.

Lemma MaxCS_neg_iff (phi : frm L')
  : phi \in MaxCS <-> (~ Neg_frm phi \in MaxCS).
Proof.
  split.
  - intros IN NEG. eapply MaxCS_consistent. eapply ContradictionI with (A := phi).
    + eapply ByAssumption. exact IN.
    + eapply ByAssumption. exact NEG.
  - intros NNEG. pose proof (MaxCS_complete phi) as [YES | NO]; trivial. contradiction.
Qed.

Lemma MaxCS_META_DN (phi : frm L')
  (NEGATION : Neg_frm phi \in MaxCS -> Bot_frm \in MaxCS)
  : phi \in MaxCS.
Proof.
  pose proof (MaxCS_complete phi) as [YES | NO]; trivial.
  exfalso. eapply MaxCS_consistent.
  eapply ByAssumption. eapply NEGATION. exact NO.
Qed.

Lemma MaxCS_IMPLICATION_FAITHFUL (phi : frm L') (psi : frm L')
  : Imp_frm phi psi \in MaxCS <-> (phi \in MaxCS -> psi \in MaxCS).
Proof.
  split.
  - intros IMP IN. eapply MaxCS_closed.
    eapply ImplicationE with (A := phi).
    + eapply ByAssumption. exact IMP.
    + eapply ByAssumption. exact IN.
  - intros IMP. pose proof (classic (phi \in MaxCS)) as [YES | NO].
    + eapply MaxCS_closed. eapply ImplicationI. eapply extend_proves with (Gamma := MaxCS).
      * intros r Hr. right. exact Hr.
      * eapply ByAssumption. eapply IMP. exact YES.
    + eapply MaxCS_closed.
      assert (NEG : Neg_frm phi \in MaxCS).
      { pose proof (MaxCS_complete phi) as [YES | NO']; [contradiction | exact NO']. }
      eapply ImplicationI. eapply ContradictionE.
      eapply ContradictionI with (A := phi).
      * eapply ByAssumption. left. reflexivity.
      * eapply ByAssumption. right. exact NEG.
Qed.

Lemma MaxCS_FORALL_FAITHFUL (x : ivar) (phi : frm L')
  : All_frm x phi \in MaxCS <-> (forall t : trm L', subst_frm (one_subst x t) phi \in MaxCS).
Proof.
  split.
  - intros UNIV t. eapply MaxCS_closed.
    eapply UniversalE with (A := phi). eapply ByAssumption. exact UNIV.
  - intros UNIV.
    pose proof (hc_decode_isSurjective (Henkin_constants_hasEqDec := Henkin_constants_hasEqDec) x phi) as [hc Hdec].
    assert (HEN_IN : HenkinAxiom (Henkin_constants_hasEqDec := Henkin_constants_hasEqDec) hc \in Hbase).
    { left. econs. }
    assert (HEN_IN_MCS : HenkinAxiom (Henkin_constants_hasEqDec := Henkin_constants_hasEqDec) hc \in MaxCS).
    { eapply MaxCS_incl_Hbase. exact HEN_IN. }
    unfold HenkinAxiom in HEN_IN_MCS. rewrite Hdec in HEN_IN_MCS.
    eapply MaxCS_IMPLICATION_FAITHFUL with (phi := subst_frm (one_subst x (@Con_trm L' (inr hc))) phi).
    + exact HEN_IN_MCS.
    + eapply UNIV.
Qed.

Let D : Type@{Set_u} :=
  { X : ensemble@{Set_u} (trm L') | exists lhs, forall rhs, rhs \in X <-> MaxCS ⊢ Eqn_frm lhs rhs }.

Let vecD (n : nat) : Type@{Set_u} :=
  { X : ensemble@{Set_u} (trms L' n) | exists lhs, forall rhs, rhs \in X <-> pairwise_equal MaxCS lhs rhs }.

#[refine]
Fixpoint to_vecD (n : nat) (ds : Vector.t D n) {struct ds} : vecD n :=
  match ds in Vector.t _ n return vecD n with
  | Vector.VNil => @exist _ _ (pure (isMonad := E.t_isMonad) (@O_trms L')) _
  | Vector.VCons n v vs => @exist _ _ (liftM2 (MONAD := E.t_isMonad) (@S_trms L' n) (proj1_sig v) (proj1_sig (to_vecD n vs))) _
  end.
Proof.
  - clear n ds. exists (@O_trms L').
    intros rhs; pattern rhs; revert rhs; eapply trms_case0.
    simpl; split; econs.
  - clear n0 ds. destruct v as [v1 [lhs1 H_lhs1]]; simpl. destruct (to_vecD n vs) as [vs2 [lhs2 H_lhs2]]; simpl. exists (@S_trms L' n lhs1 lhs2).
    intros rhs; pattern rhs; revert rhs; eapply trms_caseS. unfold "\in".
    intros t' ts'. split; [intros (t & Ht & ts & Hts & EQ) | intros [PROVE1 PROVE2]].
    + inv EQ. apply projT2_eq in H1. subst ts'. split; simpl.
      * rewrite <- H_lhs1. eauto.
      * rewrite <- H_lhs2. eauto.
    + simpl in *. exists t'. split. { change (t' \in v1). rewrite -> H_lhs1. eauto. }
      exists ts'. split. { change (ts' \in vs2). rewrite -> H_lhs2. eauto. }
      reflexivity.
Defined.

Lemma ivar_interpret_aux (x : ivar)
  : exists lhs : trm L', forall rhs : trm L', MaxCS ⊢ Eqn_frm (Var_trm x) rhs <-> MaxCS ⊢ Eqn_frm lhs rhs.
Proof.
  exists (@Var_trm L' x). intros rhs; reflexivity.
Qed.

Lemma constant_interpret_aux (c' : L'.(constant_symbols))
  : exists lhs : trm L', forall rhs : trm L', MaxCS ⊢ Eqn_frm (Con_trm c') rhs <-> MaxCS ⊢ Eqn_frm lhs rhs.
Proof.
  exists (@Con_trm L' c'). intros rhs; reflexivity.
Qed.

Lemma function_interpret_aux (f' : L'.(function_symbols)) (vs : Vector.t D (function_arity_table L' f'))
  : exists lhs : trm L', forall rhs : trm L', (exists ts : trms L' (function_arity_table L f'), (proj1_sig (to_vecD (function_arity_table L f') vs)) ts /\ MaxCS ⊢ Eqn_frm (Fun_trm f' ts) rhs) <-> MaxCS ⊢ Eqn_frm lhs rhs.
Proof.
  destruct (to_vecD (function_arity_table L f') vs) as [vs' [lhs H_lhs]]; simpl.
  exists (@Fun_trm L' f' lhs). intros rhs. split; [intros (ts' & Hvs' & Hrhs) | intros Hrhs].
  - eapply proves_transitivity with (t2 := @Fun_trm L' f' ts'); trivial.
    eapply proves_eqn_fun. rewrite <- H_lhs. exact Hvs'.
  - exists lhs. split; trivial. change (lhs \in vs'). rewrite -> H_lhs. eapply pairwise_equal_reflexive.
Qed.

Definition ivar_interpret (x : ivar) : D :=
  @exist _ _ (fun t => MaxCS ⊢ Eqn_frm (Var_trm x) t) (ivar_interpret_aux x).

Definition constant_interpret (c' : L'.(constant_symbols)) : D :=
  @exist _ _ (fun t => MaxCS ⊢ Eqn_frm (Con_trm c') t) (constant_interpret_aux c').

Definition function_interpret (f' : L'.(function_symbols)) (vs : Vector.t D (L.(function_arity_table) f')) : D :=
  @exist _ _ (fun t => exists ts, ts \in proj1_sig (to_vecD _ vs) /\ MaxCS ⊢ Eqn_frm (Fun_trm f' ts) t) (function_interpret_aux f' vs).

Definition relation_interpret (R' : L'.(relation_symbols)) (vs : Vector.t D (L.(relation_arity_table) R')) : Prop :=
  exists ts, ts \in proj1_sig (to_vecD _ vs) /\ MaxCS ⊢ Rel_frm R' ts.

Definition interpret_equation : forall lhs : D, forall rhs : D, Prop :=
  @eq D.

#[local, program]
Instance trmModel : isStructureOf L' :=
  { domain_of_discourse := D
  ; equation_interpret := {| eqProp := interpret_equation; eqProp_Equivalence := eq_equivalence; |}
  ; function_interpret := function_interpret
  ; constant_interpret := constant_interpret
  ; relation_interpret := relation_interpret
  }.
Next Obligation.
  econs. exact (ivar_interpret O).
Qed.
Next Obligation.
  red in EQ |- *. f_equal.
  now rewrite V.vec_ext_eq.
Qed.
Next Obligation.
  unfold interpret_equation in EQ.
  rewrite <- V.vec_ext_eq in EQ. subst vs2.
  reflexivity.
Qed.

Section TERM_MODEL_CARDINALITY.

Import TypeTheoreticImplementation.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Lemma D_cardinality_le_trm
  : Cardinality.ofType D =< Cardinality.ofType (trm L').
Proof.
  assert (REP : forall d : D, exists t : trm L', forall rhs, rhs \in proj1_sig d <-> MaxCS ⊢ Eqn_frm t rhs).
  { intros [P HP]. exact HP. }
  hexploit (Axiom_of_Choice D (fun _ => trm L') (fun d t => forall rhs, rhs \in proj1_sig d <-> MaxCS ⊢ Eqn_frm t rhs) REP).
  intros [pick Hpick]. eapply Cardinal2.Cardinality_ofType_le_ofType with (f := pick).
  intros d1 d2 EQ. eapply Cardinal2.sig_eq_from_proj1.
  eapply @Functional_Extensionality with (ClassicalAxioms := Axms). intros t.
  eapply @Propositional_Extensionality with (ClassicalAxioms := Axms).
  change (t \in proj1_sig d1 <-> t \in proj1_sig d2). do 2 rewrite Hpick. now rewrite EQ.
Qed.

Theorem D_cardinality_le_frm
  : Cardinality.ofType D =< Cardinality.ofType (frm L).
Proof.
  transitivity (Cardinality.ofType (trm L')).
  - eapply D_cardinality_le_trm.
  - eapply @HenkinCardinal.trm_le_frm with (L := L) (Axms := Axms).
Qed.

Corollary D_cardinality_le_nat
  (COUNTABLE : isCountable (frm L))
  : Cardinality.ofType D =< Cardinality.ofType nat.
Proof.
  transitivity (Cardinality.ofType (frm L)).
  - eapply D_cardinality_le_frm.
  - eapply Cardinal2.Cardinality_ofType_countable_le_nat.
Qed.

Corollary trmModel_cardinality_le_frm
  : Cardinality.ofType (@domain_of_discourse L' trmModel) =< Cardinality.ofType (frm L).
Proof.
  eapply D_cardinality_le_frm.
Qed.

End TERM_MODEL_CARDINALITY.

Lemma interpret_trm_trmModel (t : trm L')
  : t \in proj1_sig (interpret_trm trmModel ivar_interpret t)
with interpret_trms_trmModel (n : nat) (ts : trms L' n)
  : ts \in proj1_sig (to_vecD n (interpret_trms trmModel ivar_interpret ts)).
Proof.
  - destruct t as [x | f ts | c]; simpl; unfold "\in".
    + eapply proves_reflexivity.
    + exists ts. split; [eapply interpret_trms_trmModel | eapply proves_reflexivity].
    + eapply proves_reflexivity.
  - destruct ts as [ | n t ts]; simpl; unfold "\in".
    + reflexivity.
    + exists t. split. { eapply interpret_trm_trmModel. }
      exists ts. split. { eapply interpret_trms_trmModel. }
      reflexivity.
Qed.

Context `{Axms : ClassicalAxioms (b_fun_ext := true) (b_prop_ext := true)}.

Lemma interpret_equation_intro (lhs : D) (rhs : D)
  (EQ : forall t : trm L', t \in proj1_sig lhs <-> t \in proj1_sig rhs)
  : interpret_equation lhs rhs.
Proof.
  destruct lhs as [lhs H_lhs], rhs as [rhs H_rhs]; simpl in *.
  red. eapply exist_eq_iff.
  refine (@Functional_Extensionality _ _ _ Axms (trm L') (fun _ => Prop) lhs rhs _).
  intros t.
  refine (@Propositional_Extensionality _ _ _ Axms (lhs t) (rhs t) _).
  exact (EQ t).
Qed.

Theorem trmModel_isModel (phi : frm L')
  : phi \in MaxCS <-> interpret_frm trmModel ivar_interpret phi.
Proof.
  rewrite <- MaxCS_infers_iff. pattern phi. revert phi. eapply @frm_depth_lt_ind.
  intros [R ts | t1 t2 | phi | phi psi | y phi]; simpl; i.
  - unfold relation_interpret. pose proof (interpret_trms_trmModel _ ts) as HH.
    simpl in HH. destruct (to_vecD _ _) as [vs [ts' Hts']]; simpl in *. split.
    + intros INFERS. exists ts; split; eauto.
    + intros (vs' & Hvs' & INFERS). rewrite Hts' in HH, Hvs'. eapply for_Imp_E with (p := @Rel_frm L' R vs'); eauto.
      eapply @proves_eqn_rel. eapply pairwise_equal_transitive; [eapply pairwise_equal_symmetric | eapply HH]; eauto.
  - unfold interpret_equation. split; [intros INFERS | intros EQ].
    + eapply interpret_equation_intro. intros t; split.
      * pose proof (interpret_trm_trmModel t1) as HH1. pose proof (interpret_trm_trmModel t2) as HH2.
        destruct (interpret_trm _ _ _) as [t1' [v1 Ht1']]; simpl in *; destruct (interpret_trm _ _ _) as [t2' [v2 Ht2']]; simpl in *. intros H_in. 
        rewrite Ht1' in HH1, H_in. rewrite Ht2' in HH2 |- *.
        eapply proves_transitivity with (t2 := t2); eauto.
        eapply proves_symmetry.
        eapply proves_transitivity with (t2 := t1); eauto.
        eapply proves_transitivity with (t2 := v1); eauto.
        eapply proves_symmetry; eauto.
      * pose proof (interpret_trm_trmModel t1) as HH1. pose proof (interpret_trm_trmModel t2) as HH2.
        destruct (interpret_trm _ _ _) as [t1' [v1 Ht1']]; simpl in *; destruct (interpret_trm _ _ _) as [t2' [v2 Ht2']]; simpl in *. intros H_in. 
        rewrite Ht2' in HH2, H_in. rewrite -> Ht1' in HH1 |- *.
        eapply proves_transitivity with (t2 := t1); eauto.
        eapply proves_transitivity with (t2 := t2); eauto.
        eapply proves_transitivity with (t2 := v2); eauto.
        eapply proves_symmetry; eauto.
    + pose proof (interpret_trm_trmModel t1) as HH1. pose proof (interpret_trm_trmModel t2) as HH2.
      destruct (interpret_trm _ _ _) as [t1' [v1 Ht1']]; simpl in *; destruct (interpret_trm _ _ _) as [t2' [v2 Ht2']]; simpl in *. 
      apply exist_eq_iff in EQ. subst t2'. rewrite Ht1' in HH1, HH2.
      eapply proves_transitivity with (t2 := v1); eauto.
      eapply proves_symmetry; eauto.
  - rewrite <- IH with (p' := phi) by lia. split.
    + intros INFERS1 INFERS2. eapply MaxCS_consistent.
      eapply ContradictionI with (A := phi); trivial.
    + intros NO. rewrite MaxCS_infers_iff. eapply MaxCS_META_DN. intros YES.
      rewrite <- MaxCS_infers_iff in YES. contradiction NO.
      eapply NegationE. eapply ContradictionI with (A := Neg_frm phi).
      * eapply ByAssumption; done!.
      * eapply extend_infers with (Gamma := MaxCS); try done!.
  - rewrite <- IH with (p' := phi) by lia. rewrite <- IH with (p' := psi) by lia. split.
    + intros INFERS1 INFERS2. eapply ImplicationE with (A := phi); trivial.
    + intros INFERS. rewrite MaxCS_infers_iff.
      rewrite MaxCS_IMPLICATION_FAITHFUL. intros IN. rewrite <- MaxCS_infers_iff.
      eapply INFERS. rewrite MaxCS_infers_iff. exact IN.
  - unfold D. split.
    + intros INFERS [P [t Ht]]. rename y into x. set (s := one_subst x t). set (d := @exist _ _ _ _).
      assert (claim : interpret_frm trmModel ivar_interpret (subst_frm s phi) <-> interpret_frm trmModel (upd_env x d ivar_interpret) phi).
      { rewrite <- substitution_lemma_frm. eapply interpret_frm_ext. ii. unfold compose, upd_env, s, one_subst, cons_subst, nil_subst.
        destruct (B.decide (z = x)) as [EQ1 | NE1]; trivial. subst z. eapply interpret_equation_intro. simpl. intros t'.
        rewrite -> Ht. pose proof (interpret_trm_trmModel t) as HH. split.
        - destruct (interpret_trm trmModel ivar_interpret t) as [P'' [t'' IFF]]; simpl in *; intros Ht''.
          rewrite -> IFF in HH, Ht''. eapply proves_symmetry. eapply proves_transitivity with (t2 := t''); eauto. eapply proves_symmetry; eauto.
        - destruct (interpret_trm trmModel ivar_interpret t) as [P'' [t'' IFF]]; simpl in *; intros Ht''.
          rewrite -> IFF in HH |- *. simpl. eapply proves_transitivity with (t2 := t); eauto.
      }
      rewrite <- claim. rewrite <- IH with (p' := subst_frm s phi) by now rewrite subst_preserves_rank; lia.
      unfold s. eapply UniversalE. exact INFERS.
    + intros INTERPRET. rewrite MaxCS_infers_iff. rewrite MaxCS_FORALL_FAITHFUL.
      intros t. rewrite <- MaxCS_infers_iff. rewrite -> IH with (p' := subst_frm (one_subst y t) phi) by now rewrite subst_preserves_rank; lia.
      rewrite <- substitution_lemma_frm. rewrite interpret_frm_ext with (env' := upd_env y (interpret_trm trmModel ivar_interpret t) ivar_interpret); eauto.
      ii. unfold compose, upd_env, one_subst, cons_subst, nil_subst. destruct (B.decide (z = y)) as [EQ1 | NE1]; trivial.
Qed.

End WITH_MCS.

Let ConsistentExtension : Type@{Set_u} :=
  { Delta : ensemble@{Set_u} (frm L') | Hbase \subseteq Delta /\ Delta ⊬ Bot_frm }.

#[local]
Instance ConsistentExtension_isProset : isProset ConsistentExtension :=
  @subProset (ensemble (frm L')) E.ensemble_isProset (fun Delta => Hbase \subseteq Delta /\ Delta ⊬ Bot_frm).

Let ConsistentExtension_base : ConsistentExtension :=
  @exist _ _ Hbase (conj (reflexivity Hbase) Hbase_consistent).

Lemma chain_upperbound (C : ensemble ConsistentExtension)
  (NONEMPTY : exists d : ConsistentExtension, d \in C)
  (CHAIN : forall x1, forall x2, x1 \in C -> x2 \in C -> (x1 =< x2 \/ x2 =< x1))
  : exists u : ConsistentExtension, forall d, d \in C -> d =< u.
Proof.
  pose (U := fun phi : frm L' => exists d : ConsistentExtension, d \in C /\ phi \in proj1_sig d).
  assert (HSUB : Hbase \subseteq U).
  { intros phi Hphi. destruct NONEMPTY as [d0 Hd0]. exists d0. split; trivial.
    destruct d0 as [Delta0 [HB0 HC0]]. simpl. eapply HB0. exact Hphi.
  }
  enough (HCONS : U ⊬ Bot_frm).
  { exists (@exist _ _ U (conj HSUB HCONS)).
    intros d Hd. destruct d as [Delta [HBd HCd]]. simpl.
    intros phi Hphi. exists (@exist _ _ Delta (conj HBd HCd)). split; simpl; trivial.
  }
  intros PROV. destruct PROV as [phis [INCL [PF]]].
  assert (EACH : forall phi : frm L', In phi phis -> (exists d : ConsistentExtension, d \in C /\ phi \in proj1_sig d)).
  { intros phi Hphi. eapply INCL. rewrite E.in_fromList_iff. exact Hphi. }
  enough (exists d : ConsistentExtension, d \in C /\ (forall phi : frm L', In phi phis -> phi \in proj1_sig d)) as [d [Hd Hphis_in]].
  { destruct d as [Delta [HBd HCd]]. simpl in Hphis_in. eapply HCd. exists phis. split.
    - intros phi Hphi. rewrite E.in_fromList_iff in Hphi. eapply Hphis_in. exact Hphi.
    - econs. exact PF.
  }
  clear INCL PF. induction phis as [ | psi phis IH]; simpl in *.
  - destruct NONEMPTY as [d0 Hd0]. exists d0. split; trivial. intros phi [].
  - assert (IHok : forall phi : frm L', In phi phis -> (exists d : ConsistentExtension, d \in C /\ phi \in proj1_sig d)).
    { intros phi Hphi. eapply EACH. right. exact Hphi. }
    pose proof (IH IHok) as [d_tail [Hd_tail Htail]].
    pose proof (EACH psi (or_introl eq_refl)) as [d_psi [Hd_psi Hpsi_in]].
    pose proof (CHAIN d_psi d_tail Hd_psi Hd_tail) as [LE | LE].
    + exists d_tail. split; trivial. intros phi [-> | Hphi].
      * eapply LE. exact Hpsi_in.
      * eapply Htail. exact Hphi.
    + exists d_psi. split; trivial. intros phi [-> | Hphi].
      * exact Hpsi_in.
      * eapply LE. eapply Htail. exact Hphi.
Qed.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Lemma exists_MCS
  : exists Delta : ensemble (frm L'), Hbase \subseteq Delta /\ Delta ⊬ Bot_frm /\ (forall Delta' : ensemble (frm L'), Delta \subseteq Delta' -> Delta' ⊬ Bot_frm -> Delta' \subseteq Delta).
Proof.
  exploit (Zorn's_lemma ConsistentExtension ConsistentExtension_isProset); unnw.
  { econs. exact ConsistentExtension_base. }
  { intros C NONEMPTY CHAIN. eapply chain_upperbound; eauto. }
  intros [d_m MAX]. destruct d_m as (Delta & HBd & HCd). exists Delta. splits; eauto.
  intros Delta' SUB CONS'. exact (MAX (@exist _ _ Delta' (conj (transitivity HBd SUB) CONS')) SUB).
Qed.

End COMPLETENESS_OF_HilbertCalculus.

Definition entails' {L : language} (Gamma : ensemble (frm L)) (phi : frm L) : Prop :=
  forall STRUCTURE : isStructureOf L, (forall x : domain_of_discourse, forall x' : domain_of_discourse, equation_interpret.(eqProp) x x' -> x = x') -> forall env : ivar -> domain_of_discourse, forall SATISFY : satisfies_frms STRUCTURE env Gamma, satisfies_frm STRUCTURE env phi.

Infix "⊨" := entails' : type_scope.

Notation "Gamma ⊭ phi" := (~ entails' Gamma phi) : type_scope.

Section COMPLETENESS_THEOREM.

Import AdvancedFol1_i.
Import AdvancedFol1_ii.

#[local] Existing Instance V.vec_isSetoid.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

#[local] Existing Instance Henkin_constants_hasEqDec.

#[local] Existing Instance abstract_Henkin_constants_instance.

#[local] Hint Unfold E.In : core.

#[local] Hint Unfold E.insert : core.

Theorem HilbertCalculus_complete' (L : language) `(function_symbols_hasEqDec : hasEqDec L.(function_symbols)) `(constant_symbols_hasEqDec : hasEqDec L.(constant_symbols)) `(relation_symbols_hasEqDec : hasEqDec L.(relation_symbols))
  : forall X : ensemble (frm L), forall phi : frm L, forall CONSEQUENCE : X ⊨ phi, X ⊢ phi.
Proof.
  ii. eapply NNPP. intros NO. set (Gamma := E.insert (Neg_frm phi) X).
  assert (CONSISTENT : Gamma ⊬ Bot_frm).
  { intros INCONSISTENT. contradiction NO. eapply NegationE; eauto. }
  pose proof (exists_MCS Gamma CONSISTENT) as (MCS & HBsub & HCons & HMax).
  set (augmented_language L _) as L' in *. set (STRUCTURE := trmModel MCS). set (env := ivar_interpret MCS).
  assert (MODEL : forall psi : frm L, interpret_frm STRUCTURE env (embed_frm psi) <-> interpret_frm (restrict_structure STRUCTURE) env psi).
  { ii. now rewrite <- restrict_structure_frm. }
  assert (claim : Gamma ⊭ Bot_frm).
  { intros SAT. eapply SAT with (STRUCTURE := restrict_structure (trmModel MCS)) (env := ivar_interpret MCS).
    - ii; eauto.
    - red. fold env. fold STRUCTURE. intros psi IN. red. rewrite <- MODEL with (psi := psi).
      unfold STRUCTURE, env. rewrite <- trmModel_isModel with (X := Gamma) (MaxCS := MCS); eauto.
      eapply HBsub. right. subst L'. rewrite E.in_image_iff. exists psi; eauto.
    - simpl. intros t. unfold interpret_equation. reflexivity.
  }
  contradiction claim. subst STRUCTURE env. intros ? H_eqProp_iff_eq ? ? SAT. unfold Gamma in SATISFY.
  red in SATISFY. pose proof (SATISFY (Neg_frm phi)) as CONTRA. simpl in CONTRA.
  contradiction CONTRA; eauto. eapply CONSEQUENCE; eauto. ii. eapply SATISFY; eauto.
Qed.

End COMPLETENESS_THEOREM.

Theorem HilbertCalculus_complete `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)} `{L : language} (Gamma : ensemble (frm L)) (phi : frm L)
  (CONSEQUENCE : Gamma ⊨ phi)
  : Gamma ⊢ phi.
Proof.
  hexploit (AC_implies_inhabited_hasEqDec L.(function_symbols)); intros [function_symbols_hasEqDec].
  hexploit (AC_implies_inhabited_hasEqDec L.(relation_symbols)); intros [relation_symbols_hasEqDec].
  hexploit (AC_implies_inhabited_hasEqDec L.(constant_symbols)); intros [constant_symbols_hasEqDec].
  eapply HilbertCalculus_complete'; eauto.
Qed.

Lemma satisfiable_consistent {L : language} (Gamma : ensemble (frm L)) (M : isStructureOf L) (env : ivar -> M.(domain_of_discourse))
  (MODEL : satisfies_frms M env Gamma)
  : Gamma ⊬ Bot_frm.
Proof.
  intros CONTRA.
  obtain BOT with M env MODEL by ClassicalFol.HilbertCalculus_sound.
  unfold satisfies_frm in BOT. simpl in BOT. contradiction BOT. eauto with *.
Qed.

Lemma finite_satisfiability_consistent {L : language} (Gamma : ensemble (frm L))
  (FINITE_SAT : forall phis : list (frm L), E.fromList phis \subseteq Gamma -> exists M : isStructureOf L, exists env : ivar -> M.(domain_of_discourse), satisfies_frms M env (E.fromList phis))
  : Gamma ⊬ Bot_frm.
Proof.
  intros (phis & INCL & PF).
  obtain (M & env & MODEL) with INCL by FINITE_SAT.
  eapply satisfiable_consistent with (Gamma := E.fromList phis) (env := env); eauto.
  exists phis. split; done.
Qed.

Theorem consistent_has_model `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)} {L : language} (Gamma : ensemble (frm L))
  (CONSISTENT : Gamma ⊬ Bot_frm)
  : exists STRUCTURE : isStructureOf L, exists env : ivar -> STRUCTURE.(domain_of_discourse), ⟪ eqProp_eq : forall x, forall x', @eqProp STRUCTURE.(domain_of_discourse) STRUCTURE.(equation_interpret) x x' -> x = x' ⟫ /\ satisfies_frms STRUCTURE env Gamma.
Proof.
  hexploit (AC_implies_inhabited_hasEqDec L.(function_symbols)); intros [function_symbols_hasEqDec].
  hexploit (AC_implies_inhabited_hasEqDec L.(constant_symbols)); intros [constant_symbols_hasEqDec].
  hexploit (AC_implies_inhabited_hasEqDec L.(relation_symbols)); intros [relation_symbols_hasEqDec].
  find* (MCS & HBsub & HCons & HMax) by (exists_MCS Gamma CONSISTENT).
  exists (restrict_structure (trmModel MCS)), (ivar_interpret MCS). split.
  - now ii.
  - intros phi IN. red. rewrite <- restrict_structure_frm.
    rewrite <- trmModel_isModel with (MaxCS := MCS) (phi := embed_frm phi); eauto.
    eapply HBsub. right. rewrite E.in_image_iff. exists phi; eauto.
Qed.

End AdvancedFol2.

Module FolTheory.

Import FolHilbert.
Import TypeTheoreticImplementation.
Include PnV.Logic.ExtraFol.FolTheory.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Section METHODS.

Context `{L : !language}.

Lemma ofTheory_in_iff (T : Theory L) (sigma : sentence L)
  : proj1_sig sigma \in ofTheory T <-> sigma \in T.
Proof.
  unfold ofTheory. rewrite E.in_image_iff. split.
  - intros (sigma' & EQ & IN).
    enough (EQ' : sigma' = sigma).
    { now rewrite <- EQ'. }
    destruct sigma as [phi CLOSED], sigma' as [psi CLOSED']; simpl in EQ.
    now setoid_rewrite exist_eq_bool.
  - intros IN. exists sigma. split; trivial.
Qed.

Lemma Thm_proves_iff (T : Theory L) (phi : frm L)
  : ofTheory (Thm T) ⊢ phi <-> ofTheory T ⊢ phi.
Proof.
  split.
  - intros (phis & INCL & PF).
    assert (ALL : forall psi, psi \in E.fromList phis -> ofTheory T ⊢ psi).
    { intros psi IN. apply INCL in IN. unfold ofTheory in IN. rewrite E.in_image_iff in IN. destruct IN as [sigma [? IN]]; subst psi. exact IN. }
    assert (PROVE : E.fromList phis ⊢ phi).
    { exists phis. split; trivial. reflexivity. }
    clear INCL PF. revert phi ALL PROVE. induction phis as [ | psi phis IH]; intros phi ALL PROVE.
    + eapply extend_infers with (Gamma := E.fromList []); done!.
    + eapply for_Imp_E with (p := psi).
      * eapply IH.
        { intros r IN. eapply ALL. done!. }
        { eapply for_Imp_I. eapply extend_infers with (Gamma := E.fromList (psi :: phis)); done!. }
      * eapply ALL. done!.
  - intros PROVE. eapply extend_infers; [exact PROVE | ].
    intros psi IN. unfold ofTheory in *. rewrite E.in_image_iff in *.
    destruct IN as [sigma [? IN]]; subst psi. exists sigma. split; trivial.
    eapply for_ByHyp. unfold ofTheory. rewrite E.in_image_iff. exists sigma. split; trivial.
Qed.

Lemma Thm_in_iff (T : Theory L) (sigma : sentence L)
  : proj1_sig sigma \in ofTheory (Thm T) <-> ofTheory (Thm T) ⊢ proj1_sig sigma.
Proof.
  rewrite ofTheory_in_iff, Thm_proves_iff. reflexivity.
Qed.

Lemma ofTheory_monotonic (T : Theory L) (T' : Theory L)
  (SUBSET : T \subseteq T')
  : ofTheory T \subseteq ofTheory T'.
Proof.
  intros phi IN. unfold ofTheory in *. rewrite E.in_image_iff in *.
  destruct IN as [sigma [? IN]]; subst phi. exists sigma. split; done!.
Qed.

Lemma consistent_Thm_iff (T : Theory L)
  : consistent (Thm T) <-> consistent T.
Proof.
  unfold consistent. now rewrite Thm_proves_iff.
Qed.

Lemma maximally_consistent_ext (T : Theory L) (T' : Theory L)
  (T_eq_T' : T == T')
  (MAXIMAL : maximally_consistent T)
  : maximally_consistent T'.
Proof.
  destruct MAXIMAL as [CONSISTENT MAX]; unnw. split.
  - intros H_contra. contradiction CONSISTENT. eapply extend_infers; eauto.
    eapply ofTheory_monotonic. intros sigma IN. now rewrite -> T_eq_T'.
  - intros T'' CONSISTENT' SUBSET sigma IN. rewrite <- T_eq_T'. eapply MAX; eauto.
    intros tau IN'. eapply SUBSET. now rewrite <- T_eq_T'.
Qed.

Lemma ofTheory_insert_subset (T : Theory L) (sigma : sentence L)
  : ofTheory (E.insert sigma T) \subseteq E.insert (proj1_sig sigma) (ofTheory T).
Proof.
  intros phi IN. unfold ofTheory in IN. rewrite E.in_image_iff in IN. destruct IN as [sigma' [-> [-> | IN]]].
  - left. reflexivity.
  - right. unfold ofTheory. rewrite E.in_image_iff. exists sigma'. split; trivial.
Qed.

Theorem maximally_consistent_proves_exactly_one (T : Theory L)
  (COMPLETE : maximally_consistent T)
  : forall sigma : sentence L, exists b : bool, if b then ofTheory T ⊢ proj1_sig sigma /\ ofTheory T ⊬ Neg_frm (proj1_sig sigma) else ofTheory T ⊬ proj1_sig sigma /\ ofTheory T ⊢ Neg_frm (proj1_sig sigma).
Proof.
  destruct COMPLETE as [CONSISTENT MAX]; unnw. intros sigma.
  pose proof (classic (ofTheory T ⊢ proj1_sig sigma)) as [YES | NO].
  - exists true. split; trivial. intros NEG.
    contradiction CONSISTENT. eapply ContradictionI with (A := proj1_sig sigma); eassumption.
  - exists false. split; trivial. eapply NNPP. intros NEG.
    assert (CONSISTENT' : consistent (E.insert sigma T)).
    { intros H_contra. apply NEG. eapply NegationI. eapply extend_proves; [eapply ofTheory_insert_subset | exact H_contra]. }
    apply NO. eapply ByAssumption. unfold ofTheory. rewrite E.in_image_iff.
    exists sigma. split; auto. eapply MAX with (T' := E.insert sigma T); auto.
    + intros tau IN. right. exact IN.
    + left. reflexivity.
Qed.

Lemma closed_exactly_one_maximally_consistent (T : Theory L)
  (CLOSED : forall sigma : sentence L, proj1_sig sigma \in ofTheory T <-> ofTheory T ⊢ proj1_sig sigma)
  (EXACTLY_ONE : forall sigma : sentence L, exists b : bool, if b then ofTheory T ⊢ proj1_sig sigma /\ ofTheory T ⊬ Neg_frm (proj1_sig sigma) else ofTheory T ⊬ proj1_sig sigma /\ ofTheory T ⊢ Neg_frm (proj1_sig sigma))
  : maximally_consistent T.
Proof.
  split.
  - intros CONTRA.
    pose proof (EXACTLY_ONE (@exist (frm L) (fun phi => L.null (fvs_frm phi) = true) Bot_frm eq_refl)) as [b EXACT].
    destruct b; simpl in EXACT; destruct EXACT as [H1 H2].
    + contradiction H2. now eapply ContradictionE.
    + exact (H1 CONTRA).
  - intros T' CONSISTENT SUBSET sigma IN.
    pose proof (EXACTLY_ONE sigma) as [b EXACT]. destruct b; simpl in EXACT; destruct EXACT as [H1 H2].
    + rewrite <- ofTheory_in_iff. now eapply CLOSED.
    + contradiction CONSISTENT. eapply ContradictionI with (A := proj1_sig sigma).
      * eapply ByAssumption. now rewrite -> ofTheory_in_iff.
      * eapply extend_proves with (Gamma := ofTheory T); auto.
        intros phi Hphi. unfold ofTheory in *. rewrite E.in_image_iff in *.
        destruct Hphi as [tau [? Htau]]; subst phi. exists tau. split; [reflexivity | now eapply SUBSET].
Qed.

Theorem complete_iff (T : Theory L)
  : complete T <-> (consistent T /\ ⟪ proves_exactly_one : forall sigma : sentence L, exists b : bool, if b then ofTheory T ⊢ proj1_sig sigma /\ ofTheory T ⊬ Neg_frm (proj1_sig sigma) else ofTheory T ⊬ proj1_sig sigma /\ ofTheory T ⊢ Neg_frm (proj1_sig sigma) ⟫).
Proof.
  split; unnw.
  - intros COMPLETE. split.
    + destruct COMPLETE as [CONSISTENT MAX]. intros H_contra. contradiction CONSISTENT.
      now rewrite Thm_proves_iff.
    + intros sigma. obtain [b EXACT] with COMPLETE sigma by maximally_consistent_proves_exactly_one.
      exists b. destruct b; simpl in *; now rewrite !Thm_proves_iff in EXACT.
  - intros [CONSISTENT EXACTLY_ONE]. eapply closed_exactly_one_maximally_consistent.
    + intros sigma. now rewrite <- Thm_in_iff.
    + intros sigma. pose proof (EXACTLY_ONE sigma) as [b EXACT].
      exists b. destruct b; simpl in *; now rewrite !Thm_proves_iff.
Qed.

End METHODS.

End FolTheory.

Module FolModel.

Import FolTheory.
Import FolHilbert.
Import TypeTheoreticImplementation.
Include PnV.Logic.ExtraFol.FolModel.

Section METHODS.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Context `{L : !language}.

Lemma models_consistent (T : Theory L) (M : StructureOf L)
  (MODEL : M ⊧ T)
  : consistent T.
Proof.
  rewrite models_iff_exists_env in MODEL. destruct MODEL as [env MODEL].
  eapply AdvancedFol2.satisfiable_consistent; eauto.
Qed.

Lemma provable_in_Th (T : Theory L) (M : StructureOf L) (sigma : sentence L)
  (MODEL : M ⊧ T)
  (PROVE : ofTheory T ⊢ proj1_sig sigma)
  : sigma \in Th M.
Proof.
  pose proof M.(domain_is_nonempty) as [d0]. exists (fun _ : ivar => d0).
  eapply ClassicalFol.HilbertCalculus_sound; eauto.
Qed.

Lemma maximally_consistent_Th (M : StructureOf L)
  : maximally_consistent (Th M).
Proof.
  pose proof M.(domain_is_nonempty) as [d0].
  pose (env := fun _ : ivar => d0). split.
  - eapply models_consistent. eapply models_Th.
  - intros T' CONSISTENT SUBSET sigma IN. eapply NNPP. intros NOT_IN.
    assert (NEG : neg_sentence sigma \in Th M).
    { exists env. unfold satisfies_frm, neg_sentence. simpl. intros SAT. contradiction NOT_IN. exists env. exact SAT. }
    contradiction CONSISTENT. eapply ContradictionI with (A := proj1_sig sigma).
    + eapply ByAssumption. now rewrite -> ofTheory_in_iff.
    + eapply ByAssumption with (C := proj1_sig (neg_sentence sigma)).
      rewrite -> ofTheory_in_iff. now eapply SUBSET.
Qed.

Lemma complete_model_Th (T : Theory L) (M : StructureOf L)
  (COMPLETE : complete T)
  (MODEL : M ⊧ T)
  : Th M == Thm T.
Proof.
  destruct COMPLETE as [CONSISTENT MAX]; unnw. eapply antisymmetry.
  - eapply MAX.
    + eapply models_consistent. eapply models_Th.
    + intros sigma PROVE. eapply provable_in_Th; eauto.
  - intros sigma PROVE. eapply provable_in_Th; eauto.
Qed.

Section COMPLETENESS.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Lemma consistent_has_model (T : Theory L)
  (CONSISTENT : consistent T)
  : exists M : StructureOf L, M ⊧ T.
Proof.
  obtain (STRUCTURE & env & EQ & MODEL) with CONSISTENT by AdvancedFol2.consistent_has_model.
  exists {| structure := STRUCTURE; eqProp_eq := EQ |}.
  now eapply satisfies_frms_models with (env := env).
Qed.

Lemma proves_iff_models (T : Theory L) (sigma : sentence L)
  : ofTheory T ⊢ proj1_sig sigma <-> (forall M : StructureOf L, M ⊧ T -> sigma \in Th M).
Proof.
  split.
  - intros PROVE M MODEL. eapply provable_in_Th; eauto.
  - intros ENTAILS. eapply AdvancedFol2.HilbertCalculus_complete.
    intros STRUCTURE EQ env MODEL.
    pose (M := {| structure := STRUCTURE; eqProp_eq := EQ |}).
    assert (MODEL' : M ⊧ T).
    { now eapply satisfies_frms_models with (env := env). }
    obtain [env' TRUE] with M MODEL' by ENTAILS.
    change (satisfies_frm M.(structure) env (proj1_sig sigma)).
    now erewrite sentence_env_irrelevant with (env' := env').
Qed.

Theorem complete_iff_1 (T : Theory L)
  : complete T <-> (exists M : StructureOf L, Th M == Thm T).
Proof.
  split.
  - intros COMPLETE. pose proof COMPLETE as [CONSISTENT MAX].
    rewrite consistent_Thm_iff in CONSISTENT.
    obtain [M MODEL] with CONSISTENT by consistent_has_model.
    exists M. now eapply complete_model_Th.
  - intros [M EQ].
    eapply maximally_consistent_ext with (T := Th M); auto.
    eapply maximally_consistent_Th.
Qed.

Theorem complete_iff_2 (T : Theory L)
  : complete T <-> (exists M : StructureOf L, M ⊧ T /\ (forall N : StructureOf L, N ⊧ T -> M ≡ₑ N)).
Proof.
  split.
  - intros COMPLETE. pose proof COMPLETE as [CONSISTENT MAX].
    rewrite consistent_Thm_iff in CONSISTENT.
    obtain [M MODEL] with CONSISTENT by consistent_has_model.
    exists M. split; trivial. intros N MODEL'. unfold elementarily_equivalent.
    now do 2 rewrite -> complete_model_Th with (T := T) by eauto.
  - intros (M & MODEL & UNIQUE). rewrite complete_iff_1. exists M. intros sigma. split.
    + intros IN. do 2 red. rewrite -> proves_iff_models. intros N MODEL'.
      obtain H with MODEL' sigma by UNIQUE. tauto.
    + intros PROVE. eapply provable_in_Th; eauto.
Qed.

End COMPLETENESS.

End METHODS.

End FolModel.

(** Complete types of formulae whose free variables lie in the finite list [xs].
    The topology is generated by membership of individual scoped formulae. *)
Module FolStone.

Import FolTheory.
Import FolModel.
Import FolHilbert.
Import TypeTheoreticImplementation.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Definition of_type {L : language} {xs : list ivar} : ensemble (scoped_frm L xs) -> ensemble (frm L) :=
  E.image (@proj1_sig (frm L) (fun phi : frm L => forall z : ivar, is_free_in_frm z phi = true -> L.In z xs)).

Variant isCompleteType {L : language} {xs : list ivar} (P : ensemble (scoped_frm L xs)) : Prop :=
  | isCompleteType_intro
    (CONSISTENT : of_type P ⊬ Bot_frm)
    (CLOSED : forall phi : scoped_frm L xs, of_type P ⊢ proj1_sig phi -> phi \in P)
    (COMPLETE : forall phi : scoped_frm L xs, phi \in P \/ sNeg phi \in P)
    : isCompleteType P.

Definition t (L : language) (xs : list ivar) : Type@{Set_u} :=
  { P : ensemble (scoped_frm L xs) | isCompleteType P }.

Section METHODS.

Context {L : language} {xs : list ivar}.

Definition theory (p : FolStone.t L xs) : ensemble (scoped_frm L xs) :=
  proj1_sig p.

Definition basic (phi : scoped_frm L xs) : ensemble (FolStone.t L xs) :=
  fun p : FolStone.t L xs => phi \in theory p.

Lemma of_type_in_iff (P : ensemble (scoped_frm L xs)) (phi : scoped_frm L xs)
  : proj1_sig phi \in of_type P <-> phi \in P.
Proof.
  unfold of_type. rewrite E.in_image_iff. split.
  - intros (psi & EQ & IN).
    assert (EQ' : phi = psi).
    { destruct phi as [phi SCOPED], psi as [psi SCOPED']. now setoid_rewrite exist_eq_iff. }
    now rewrite EQ'.
  - intros IN. exists phi. split; [reflexivity | exact IN].
Qed.

Corollary theory_consistent (p : FolStone.t L xs)
  : of_type (theory p) ⊬ Bot_frm.
Proof.
  pose proof (proj2_sig p) as [CONSISTENT CLOSED COMPLETE]. exact CONSISTENT.
Qed.

Lemma mem_iff_proves (p : FolStone.t L xs) (phi : scoped_frm L xs)
  : phi \in theory p <-> of_type (theory p) ⊢ proj1_sig phi.
Proof.
  split.
  - intros IN. eapply ByAssumption. now rewrite of_type_in_iff.
  - intros PROVE. pose proof (proj2_sig p) as [CONSISTENT CLOSED COMPLETE]. now eapply CLOSED.
Qed.

Lemma basic_neg (phi : scoped_frm L xs)
  : basic (sNeg phi) == E.complement (basic phi).
Proof.
  intros p. change (sNeg phi \in theory p <-> ~ phi \in theory p). split.
  - intros NEG IN. rewrite mem_iff_proves in NEG, IN.
    eapply theory_consistent with (p := p). eapply ContradictionI with (A := proj1_sig phi); eassumption.
  - intros OUT. pose proof (proj2_sig p) as [CONSISTENT CLOSED COMPLETE].
    pose proof (COMPLETE phi) as [IN | NEG]; [contradiction | exact NEG].
Qed.

Corollary bot_scoped_closed (z : ivar)
  : is_free_in_frm z (@Bot_frm L) = true -> L.In z xs.
Proof.
  simpl. destruct z; simpl; discriminate.
Qed.

Definition bot_scoped : scoped_frm L xs :=
  @exist (frm L) (fun phi : frm L => forall z : ivar, is_free_in_frm z phi = true -> L.In z xs) Bot_frm bot_scoped_closed.

Definition top_scoped : scoped_frm L xs :=
  sNeg bot_scoped.

Definition and_scoped (phi : scoped_frm L xs) (psi : scoped_frm L xs) : scoped_frm L xs :=
  sNeg (sImp phi (sNeg psi)).

Definition or_scoped (phi : scoped_frm L xs) (psi : scoped_frm L xs) : scoped_frm L xs :=
  sNeg (and_scoped (sNeg phi) (sNeg psi)).

Lemma basic_bot
  : basic bot_scoped == E.empty.
Proof.
  intros p. split; [ | intros []].
  intros IN. exfalso. eapply theory_consistent with (p := p).
  change (bot_scoped \in theory p) in IN. now rewrite mem_iff_proves in IN.
Qed.

Lemma basic_top
  : basic top_scoped == E.full.
Proof.
  unfold top_scoped. rewrite basic_neg, basic_bot.
  intros p. split.
  - intros _. econs.
  - intros _ [].
Qed.

Lemma basic_and (phi : scoped_frm L xs) (psi : scoped_frm L xs)
  : basic (and_scoped phi psi) == E.intersection (basic phi) (basic psi).
Proof.
  intros p. rewrite E.in_intersection_iff.
  change (and_scoped phi psi \in theory p <-> (phi \in theory p /\ psi \in theory p)).
  rewrite !mem_iff_proves.
  change (of_type (theory p) ⊢ Con_frm (proj1_sig phi) (proj1_sig psi) <-> (of_type (theory p) ⊢ proj1_sig phi /\ of_type (theory p) ⊢ proj1_sig psi)).
  split.
  - intros PROVE. split.
    + eapply ConjunctionE1. exact PROVE.
    + eapply ConjunctionE2. exact PROVE.
  - intros (PROVE & PROVE'). now eapply ConjunctionI.
Qed.

Lemma basic_or (phi : scoped_frm L xs) (psi : scoped_frm L xs)
  : basic (or_scoped phi psi) == E.union (basic phi) (basic psi).
Proof.
  unfold or_scoped. rewrite basic_neg, basic_and, !basic_neg.
  intros p. change (~ p \in E.intersection (E.complement (basic phi)) (E.complement (basic psi)) <-> p \in E.union (basic phi) (basic psi)).
  rewrite E.in_union_iff, E.in_intersection_iff. unfold E.complement, E.In. tauto.
Qed.

Definition model_type (M : isStructureOf L) (env : ivar -> M.(domain_of_discourse)) : ensemble (scoped_frm L xs) :=
  fun phi : scoped_frm L xs => satisfies_frm M env (proj1_sig phi).

Lemma model_type_complete (M : isStructureOf L) (env : ivar -> M.(domain_of_discourse))
  : isCompleteType (model_type M env).
Proof.
  assert (MODEL : satisfies_frms M env (of_type (model_type M env))).
  { intros phi IN. unfold of_type in IN. rewrite E.in_image_iff in IN. destruct IN as (psi & EQ & IN). now rewrite EQ. }
  econs.
  - eapply AdvancedFol2.satisfiable_consistent. exact MODEL.
  - intros phi PROVE. eapply ClassicalFol.HilbertCalculus_sound; eauto.
  - intros phi. change (satisfies_frm M env (proj1_sig phi) \/ ~ satisfies_frm M env (proj1_sig phi)). eapply classic.
Qed.

Definition of_model (M : isStructureOf L) (env : ivar -> M.(domain_of_discourse)) : FolStone.t L xs :=
  @exist _ _ (model_type M env) (model_type_complete M env).

Section CLASSICAL.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Lemma point_eq (p : FolStone.t L xs) (q : FolStone.t L xs)
  (EQ : theory p == theory q)
  : p = q.
Proof.
  destruct p as [P COMPLETE], q as [P' COMPLETE'].
  setoid_rewrite exist_eq_iff. eapply @Functional_Extensionality with (ClassicalAxioms := Axms).
  intros phi. eapply @Propositional_Extensionality with (ClassicalAxioms := Axms). exact (EQ phi).
Qed.

Lemma exists_extension (P : ensemble (scoped_frm L xs))
  (CONSISTENT : of_type P ⊬ Bot_frm)
  : exists p : FolStone.t L xs, P \subseteq theory p.
Proof.
  obtain (M & env & EQ & MODEL) with CONSISTENT by AdvancedFol2.consistent_has_model.
  exists (of_model M env). intros phi IN. eapply MODEL. now rewrite of_type_in_iff.
Qed.

End CLASSICAL.

(** The basic open for [phi] consists of the complete types containing it. *)
Variant basic_set (U : ensemble (FolStone.t L xs)) : Prop :=
  | basic_set_intro (phi : scoped_frm L xs)
    (EQ : U == basic phi)
    : basic_set U.

Lemma basic_axioms
  : AxiomsForBasis basic_set.
Proof.
  econs.
  - intros p. exists (basic top_scoped). split.
    + econs. reflexivity.
    + rewrite basic_top. econs.
  - intros U U' p [phi EQ] [psi EQ'] IN IN'.
    exists (basic (and_scoped phi psi)). splits.
    + econs. reflexivity.
    + rewrite basic_and. econs.
      * now rewrite <- EQ.
      * now rewrite <- EQ'.
    + intros q IN_AND. rewrite EQ, EQ', <- basic_and. exact IN_AND.
Qed.

#[global]
Instance Stone_topology : topology (FolStone.t L xs) :=
  topologyFromBasis basic_set basic_axioms.

Corollary basic_isBasis
  : isBasis basic_set.
Proof.
  eapply topologyFromBasis_isBasis.
Qed.

Lemma basic_isOpen (phi : scoped_frm L xs)
  : isOpen (basic phi).
Proof.
  eapply basis_isOpen with (B := basic_set).
  - eapply basic_isBasis.
  - econs. reflexivity.
Qed.

Lemma basic_isClopen (phi : scoped_frm L xs)
  : isClopen (basic phi).
Proof.
  split.
  - eapply basic_isOpen.
  - unfold isClosed. rewrite <- basic_neg. eapply basic_isOpen.
Qed.

Lemma Stone_isZeroDimensional
  : @isZeroDimensional (FolStone.t L xs) Stone_topology.
Proof.
  eapply clopen_basis_isZeroDimensional with (B := basic_set).
  - eapply basic_isBasis.
  - intros U [phi EQ]. rewrite EQ. eapply basic_isClopen.
Qed.

(** A set of scoped formulae cuts out its closed locus of complete extensions. *)
Definition extensions (P : ensemble (scoped_frm L xs)) : ensemble (FolStone.t L xs) :=
  fun p : FolStone.t L xs => P \subseteq theory p.

Lemma extensions_isClosed (P : ensemble (scoped_frm L xs))
  : isClosed (extensions P).
Proof.
  assert (EQ : extensions P == E.intersections (E.image basic P)).
  { intros p. split.
    - intros EXT U [phi -> IN]. exact (EXT phi IN).
    - intros ALL phi IN. eapply ALL with (X := basic phi).
      econs; [reflexivity | exact IN].
  }
  rewrite EQ. eapply intersections_isClosed.
  intros U [phi -> IN]. pose proof (basic_isClopen phi) as [_ CLOSED]. exact CLOSED.
Qed.

Corollary extensions_antitone (P : ensemble (scoped_frm L xs)) (P' : ensemble (scoped_frm L xs))
  (SUBSET : P \subseteq P')
  : extensions P' \subseteq extensions P.
Proof.
  intros p EXT phi IN. eapply EXT, SUBSET, IN.
Qed.

Section TOPOLOGY_CLASSICAL.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Lemma basic_separates (p : FolStone.t L xs) (q : FolStone.t L xs)
  (NE : p ≠ q)
  : exists phi : scoped_frm L xs, p \in basic phi /\ ~ q \in basic phi.
Proof.
  eapply NNPP. intros NONE. contradiction NE. eapply point_eq.
  intros phi. split.
  - intros IN. eapply NNPP. intros OUT. contradiction NONE. now exists phi.
  - intros IN. eapply NNPP. intros OUT. contradiction NONE.
    exists (sNeg phi). rewrite basic_neg. unfold E.complement. split; [exact OUT | ].
    intros NOT_IN. exact (NOT_IN IN).
Qed.

Lemma Stone_isHausdorff
  : @isHausdorff (FolStone.t L xs) Stone_topology.
Proof.
  eapply totallySeparated_isHausdorff. intros p q NE.
  obtain (phi & IN & OUT) with NE by basic_separates.
  exists (basic phi). splits; try assumption. eapply basic_isClopen.
Qed.

Lemma extensions_inhabited_iff (P : ensemble (scoped_frm L xs))
  : (exists p : FolStone.t L xs, p \in extensions P) <-> of_type P ⊬ Bot_frm.
Proof.
  split.
  - intros (p & EXT) PROVE. eapply theory_consistent with (p := p).
    eapply extend_infers; [exact PROVE | ].
    intros phi [psi -> IN]. econs; [reflexivity | now eapply EXT].
  - intros CONSISTENT. now eapply exists_extension.
Qed.

Lemma basic_inhabited_iff (phi : scoped_frm L xs)
  : (exists p : FolStone.t L xs, p \in basic phi) <-> of_type (E.singleton phi) ⊬ Bot_frm.
Proof.
  rewrite <- extensions_inhabited_iff. split.
  - intros (p & IN). exists p. intros psi EQ.
    rewrite E.in_singleton_iff in EQ. now subst psi.
  - intros (p & EXT). exists p. eapply EXT. econs.
Qed.

End TOPOLOGY_CLASSICAL.

Section STONE_PROPERTIES.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Variant cover_constraint (Os : ensemble (ensemble (FolStone.t L xs))) (phi : scoped_frm L xs) : Prop :=
  | cover_constraint_intro (U : ensemble (FolStone.t L xs))
    (MEMBER : U \in Os)
    (COVER : E.complement (basic phi) \subseteq U)
    : cover_constraint Os phi.

Lemma _finite_constraints_cover (Os : ensemble (ensemble (FolStone.t L xs))) (phis : list (frm L))
  (SUBSET : E.fromList phis \subseteq of_type (cover_constraint Os))
  : exists Us : list (ensemble (FolStone.t L xs)), L.is_finsubset_of Us Os /\ (forall p : FolStone.t L xs, ~ p \in E.unions (E.fromList Us) -> E.fromList phis \subseteq of_type (theory p)).
Proof.
  induction phis as [ | phi phis IH].
  - exists []. split; [intros U [] | intros p OUT phi []].
  - assert (MEMBER : phi \in of_type (cover_constraint Os)).
    { apply SUBSET. now left. }
    destruct MEMBER as [psi EQ CONSTRAINT]. destruct CONSTRAINT as [U IN_U COVERS].
    assert (SUBSET' : E.fromList phis \subseteq of_type (cover_constraint Os)).
    { intros phi' IN. apply SUBSET. now right. }
    obtain (Us & IN_Us & COVERS') with SUBSET' by IH.
    exists (U :: Us). split.
    + intros U' [EQ' | IN]; [now subst U' | now apply IN_Us].
    + intros p OUT phi' [EQ' | IN].
      * subst phi'. rewrite EQ. eapply E.In_image with (x := psi); [reflexivity | ].
        apply NNPP. intros NOT_IN.
        apply OUT. exists U; [now apply COVERS | now left].
      * eapply COVERS'; [ | exact IN]. intros CONTRA. apply OUT.
        destruct CONTRA as [U' IN' MEMBER']. exists U'; [exact IN' | now right].
Qed.

Theorem Stone_isCompactSpace
  : @isCompactSpace (FolStone.t L xs) Stone_topology.
Proof.
  intros Os OPEN COVER.
  assert (INCONSISTENT : ~ (of_type (cover_constraint Os) ⊬ Bot_frm)).
  { intros CONSISTENT.
    obtain (p & EXTENSION) with CONSISTENT by exists_extension.
    assert (IN : p \in E.unions Os) by now apply COVER.
    destruct IN as [U IN MEMBER].
    assert (OPEN_U : isOpen U) by now apply OPEN.
    pose proof basic_isBasis as BASIS.
    obtain (U' & IN_B & IN_U' & SUBSET) with BASIS OPEN_U IN by basis_refinement.
    destruct IN_B as [phi EQ].
    assert (NEG_IN : sNeg phi \in cover_constraint Os).
    { eapply cover_constraint_intro with (U := U); [exact MEMBER | ].
      intros q NOT_NEG. apply SUBSET. apply EQ. apply NNPP. intros NOT_IN.
      apply NOT_NEG. now rewrite basic_neg.
    }
    assert (NEG_IN' : p \in basic (sNeg phi)) by now apply EXTENSION.
    rewrite basic_neg in NEG_IN'. apply NEG_IN'. now apply EQ.
  }
  assert (CONTRADICTION : of_type (cover_constraint Os) ⊢ Bot_frm) by now apply NNPP.
  destruct CONTRADICTION as (phis & SUBSET & PF).
  obtain (Us & MEMBER & COVERS) with SUBSET by _finite_constraints_cover.
  exists Us. split; [exact MEMBER | ]. intros p IN_FULL. apply NNPP. intros OUT.
  eapply theory_consistent with (p := p). exists phis. split; [now apply COVERS | exact PF].
Qed.

Theorem Stone_isStoneSpace
  : @isStoneSpace (FolStone.t L xs) Stone_topology.
Proof.
  split.
  - eapply Stone_isCompactSpace.
  - eapply Stone_isHausdorff.
  - eapply Stone_isZeroDimensional.
Qed.

Lemma extensions_isCompact (P : ensemble (scoped_frm L xs))
  : isCompact (extensions P).
Proof.
  eapply closed_isCompact.
  - eapply Stone_isCompactSpace.
  - eapply extensions_isClosed.
Qed.

(** Inclusion in a basic clopen is exactly logical consequence. *)
Lemma extensions_proves_iff (P : ensemble (scoped_frm L xs)) (phi : scoped_frm L xs)
  : extensions P \subseteq basic phi <-> of_type P ⊢ proj1_sig phi.
Proof.
  split.
  - intros SUBSET. eapply AdvancedFol2.HilbertCalculus_complete.
    intros M EQ env MODEL. change (of_model M env \in basic phi).
    eapply SUBSET. intros psi IN. eapply MODEL. now rewrite of_type_in_iff.
  - intros PROVE p EXT. change (phi \in theory p). rewrite mem_iff_proves.
    eapply extend_infers; [exact PROVE | ].
    intros psi [psi' -> IN]. econs; [reflexivity | now eapply EXT].
Qed.

Lemma of_model_eq_on_scope (M : isStructureOf L) (env : ivar -> M.(domain_of_discourse)) (env' : ivar -> M.(domain_of_discourse))
  (AGREE : forall z : ivar, L.In z xs -> env z = env' z)
  : of_model M env = of_model M env'.
Proof.
  eapply point_eq. intros phi.
  change (satisfies_frm M env (proj1_sig phi) <-> satisfies_frm M env' (proj1_sig phi)).
  unfold satisfies_frm. eapply interpret_frm_ext.
  intros z FREE. eapply AGREE. exact (proj2_sig phi z FREE).
Qed.

Lemma realized (p : FolStone.t L xs)
  : exists M : isStructureOf L, exists env : ivar -> M.(domain_of_discourse), of_model M env = p.
Proof.
  pose proof (theory_consistent p) as CONSISTENT.
  obtain (M & env & EQ & MODEL) with CONSISTENT by AdvancedFol2.consistent_has_model.
  exists M. exists env. eapply point_eq. intros phi. split.
  - intros SAT. eapply NNPP. intros OUT.
    assert (NEG : sNeg phi \in theory p).
    { change (p \in basic (sNeg phi)). now rewrite basic_neg. }
    assert (FALSE : satisfies_frm M env (proj1_sig (sNeg phi))).
    { eapply MODEL. now rewrite of_type_in_iff. }
    exact (FALSE SAT).
  - intros IN. eapply MODEL. now rewrite of_type_in_iff.
Qed.

Lemma _finite_basic_union (Us : list (ensemble (FolStone.t L xs)))
  (BASIC : forall U : ensemble (FolStone.t L xs), L.In U Us -> basic_set U)
  : exists phi : scoped_frm L xs, E.unions (E.fromList Us) == basic phi.
Proof.
  induction Us as [ | U Us IH].
  - exists bot_scoped. rewrite basic_bot. intros p.
    rewrite E.in_unions_iff, E.in_empty_iff. split.
    + intros (U & IN & CONTRA). exact CONTRA.
    + intros CONTRA. contradiction.
  - assert (MEMBER : L.In U (U :: Us)) by now left.
    obtain [phi EQ] with MEMBER by BASIC.
    assert (BASIC' : forall U' : ensemble (FolStone.t L xs), L.In U' Us -> basic_set U').
    { intros U' IN. eapply BASIC. now right. }
    obtain (psi & EQ') with BASIC' by IH.
    exists (or_scoped phi psi). rewrite basic_or. intros p.
    rewrite E.in_union_iff. rewrite <- EQ, <- EQ'.
    rewrite !E.in_unions_iff. split.
    + intros (U' & IN & [SAME | MEMBER']).
      * subst U'. now left.
      * right. now exists U'.
    + intros [IN | (U' & IN & MEMBER')].
      * exists U. split; [exact IN | now left].
      * exists U'. split; [exact IN | now right].
Qed.

(** Every clopen is defined by one scoped formula. *)
Theorem clopen_iff_basic (U : ensemble (FolStone.t L xs))
  : isClopen U <-> (exists phi : scoped_frm L xs, U == basic phi).
Proof.
  split.
  - intros CLOPEN. pose proof Stone_isStoneSpace as STONE.
    pose proof basic_isBasis as BASIS.
    obtain (Us & SUBSET & EQ) with STONE BASIS CLOPEN by Stone_clopen_finite_basis_cover.
    obtain (phi & EQ') with SUBSET by _finite_basic_union.
    exists phi. now transitivity (E.unions (E.fromList Us)).
  - intros (phi & EQ). rewrite EQ. eapply basic_isClopen.
Qed.

End STONE_PROPERTIES.

End METHODS.

End FolStone.

Module LöwenheimSkolem.

Import FolNotations.
Import FolHilbert.
Import TypeTheoreticImplementation.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Section DOWNWARD.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)} {L : language}.

Theorem downward_Löwenheim_Skolem (Gamma : ensemble (frm L))
  (CONSISTENT : Gamma ⊬ Bot_frm)
  : exists STRUCTURE : isStructureOf L, exists env : ivar -> STRUCTURE.(domain_of_discourse), ⟪ eqProp_eq : forall x, forall x', @eqProp STRUCTURE.(domain_of_discourse) STRUCTURE.(equation_interpret) x x' -> x = x' ⟫ /\ satisfies_frms STRUCTURE env Gamma /\ Cardinality.ofType STRUCTURE.(domain_of_discourse) =< Cardinality.ofType (frm L).
Proof.
  hexploit (AC_implies_inhabited_hasEqDec L.(function_symbols)); intros [function_symbols_hasEqDec].
  hexploit (AC_implies_inhabited_hasEqDec L.(constant_symbols)); intros [constant_symbols_hasEqDec].
  hexploit (AC_implies_inhabited_hasEqDec L.(relation_symbols)); intros [relation_symbols_hasEqDec].
  pose proof (AdvancedFol2.exists_MCS Gamma CONSISTENT) as (MCS & HBsub & HCons & HMax).
  exists (restrict_structure (AdvancedFol2.trmModel MCS)), (AdvancedFol2.ivar_interpret MCS). splits.
  - now ii.
  - intros phi IN. red. rewrite <- restrict_structure_frm.
    rewrite <- AdvancedFol2.trmModel_isModel with (MaxCS := MCS) (phi := embed_frm phi); eauto.
    eapply HBsub. right. rewrite E.in_image_iff. exists phi; eauto.
  - eapply AdvancedFol2.trmModel_cardinality_le_frm; eauto.
Qed.

Corollary downward_Löwenheim_Skolem_bounded (Gamma : ensemble (frm L)) (kappa : Cardinality.t)
  (CONSISTENT : Gamma ⊬ Bot_frm)
  (BOUND : Cardinality.ofType (frm L) =< kappa)
  : exists STRUCTURE : isStructureOf L, exists env : ivar -> STRUCTURE.(domain_of_discourse), ⟪ eqProp_eq : forall x, forall x', @eqProp STRUCTURE.(domain_of_discourse) STRUCTURE.(equation_interpret) x x' -> x = x' ⟫ /\ satisfies_frms STRUCTURE env Gamma /\ Cardinality.ofType STRUCTURE.(domain_of_discourse) =< kappa.
Proof.
  obtain (STRUCTURE & env & EQ & MODEL & LE) with CONSISTENT by downward_Löwenheim_Skolem.
  exists STRUCTURE, env. splits; eauto. transitivity (Cardinality.ofType (frm L)); trivial.
Qed.

Corollary downward_Löwenheim_Skolem_countable (Gamma : ensemble (frm L))
  (CONSISTENT : Gamma ⊬ Bot_frm)
  (COUNTABLE : isCountable (frm L))
  : exists STRUCTURE : isStructureOf L, exists env : ivar -> STRUCTURE.(domain_of_discourse), ⟪ eqProp_eq : forall x, forall x', @eqProp STRUCTURE.(domain_of_discourse) STRUCTURE.(equation_interpret) x x' -> x = x' ⟫ /\ satisfies_frms STRUCTURE env Gamma /\ Cardinality.ofType STRUCTURE.(domain_of_discourse) =< Cardinality.ofType nat.
Proof.
  eapply downward_Löwenheim_Skolem_bounded; trivial.
  eapply Cardinal2.Cardinality_ofType_countable_le_nat.
Qed.

Corollary first_order_compactness (Gamma : ensemble (frm L))
  (FINITE_SAT : forall phis : list (frm L), E.fromList phis \subseteq Gamma -> exists STRUCTURE : isStructureOf L, exists env : ivar -> STRUCTURE.(domain_of_discourse), satisfies_frms STRUCTURE env (E.fromList phis))
  : exists STRUCTURE : isStructureOf L, exists env : ivar -> STRUCTURE.(domain_of_discourse), ⟪ eqProp_eq : forall x, forall x', @eqProp STRUCTURE.(domain_of_discourse) STRUCTURE.(equation_interpret) x x' -> x = x' ⟫ /\ satisfies_frms STRUCTURE env Gamma /\ Cardinality.ofType STRUCTURE.(domain_of_discourse) =< Cardinality.ofType (frm L).
Proof.
  eapply downward_Löwenheim_Skolem. now eapply AdvancedFol2.finite_satisfiability_consistent.
Qed.

End DOWNWARD.

Section UPWARD.

Context {L : language} {C : Type@{Set_u}}.

#[local] Abbreviation L' := (augmented_language L C).

#[local]
Instance expand_structure (STRUCTURE : isStructureOf L) (new_constant : C -> STRUCTURE.(domain_of_discourse)) : isStructureOf L' :=
  { domain_of_discourse := STRUCTURE.(domain_of_discourse)
  ; equation_interpret := STRUCTURE.(equation_interpret)
  ; function_interpret (f : L.(function_symbols)) := STRUCTURE.(function_interpret) f
  ; constant_interpret (c : L.(constant_symbols) + C) := B.either STRUCTURE.(constant_interpret) new_constant c
  ; relation_interpret (R : L.(relation_symbols)) := STRUCTURE.(relation_interpret) R
  ; domain_is_nonempty := STRUCTURE.(domain_is_nonempty)
  ; function_interpret_preserves_eqProp := STRUCTURE.(function_interpret_preserves_eqProp)
  ; relation_interpret_preserves_eqProp := STRUCTURE.(relation_interpret_preserves_eqProp)
  }.

Definition distinct_constants (c : C) (c' : C) : frm L' :=
  Neg_frm (Eqn_frm (@Con_trm (augmented_language L C) (inr c)) (@Con_trm (augmented_language L C) (inr c'))).

Definition upward_theory (Gamma : ensemble (frm L)) : ensemble (frm L') :=
  E.union (E.image embed_frm Gamma) { phi : frm L' | exists c, exists c', c <> c' /\ phi = distinct_constants c c' }.

Section FINITE_CONSTANTS.

Context {C_hasEqDec : hasEqDec C}.

Fixpoint constant_index (cs : list C) (c : C) : nat :=
  match cs with
  | [] => O
  | c' :: cs' => if B.decide (c = c') then O else S (constant_index cs' c)
  end.

Lemma constant_index_inj (cs : list C) (c : C) (c' : C)
  (IN : In c cs)
  (IN' : In c' cs)
  (EQ : constant_index cs c = constant_index cs c')
  : c = c'.
Proof.
  revert c c' IN IN' EQ. induction cs as [ | d cs IH]; simpl; intros c c' IN IN' EQ.
  - contradiction.
  - des_ifs. eapply IH; intuition congruence.
Qed.

Lemma upward_theory_consistent (Gamma : ensemble (frm L)) (STRUCTURE : isStructureOf L) (env : ivar -> STRUCTURE.(domain_of_discourse))
  (eqProp_eq : forall x, forall x', @eqProp STRUCTURE.(domain_of_discourse) STRUCTURE.(equation_interpret) x x' -> x = x')
  (MODEL : satisfies_frms STRUCTURE env Gamma)
  (INFINITE : Cardinality.ofType nat =< Cardinality.ofType STRUCTURE.(domain_of_discourse))
  : upward_theory Gamma ⊬ Bot_frm.
Proof.
  eapply AdvancedFol2.finite_satisfiability_consistent. intros phis INCL.
  destruct INFINITE as [f f_cong f_inj].
  pose (cs := flat_map accum_HCs_frm phis).
  pose (STRUCTURE' := expand_structure STRUCTURE (fun c => f (constant_index cs c))).
  enough (SAT : satisfies_frms STRUCTURE' env (E.fromList phis)).
  { exists STRUCTURE', env. exact SAT. }
  intros phi IN. obtain HIN with IN by INCL. destruct HIN as [HIN | [c [c' [NE ->]]]].
  - rewrite E.in_image_iff in HIN. destruct HIN as [psi [? Hpsi]]; subst phi.
    unfold satisfies_frm. erewrite @restrict_structure_frm with (L := L) (Henkin_constants := C). exact (MODEL psi Hpsi).
  - simpl. intros HEQ. apply eqProp_eq in HEQ. apply f_inj in HEQ.
    contradiction NE. eapply constant_index_inj with (cs := cs); auto.
    + unfold cs. rewrite L.in_flat_map. exists (distinct_constants c c'). split.
      * now rewrite E.in_fromList_iff in IN.
      * unfold distinct_constants. simpl. rewrite !accum_HCs_trm_Con_trm. done!.
    + unfold cs. rewrite L.in_flat_map. exists (distinct_constants c c'). split.
      * now rewrite E.in_fromList_iff in IN.
      * unfold distinct_constants. simpl. rewrite !accum_HCs_trm_Con_trm. done!.
Qed.

End FINITE_CONSTANTS.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Theorem upward_Löwenheim_Skolem (Gamma : ensemble (frm L)) (STRUCTURE : isStructureOf L) (env : ivar -> STRUCTURE.(domain_of_discourse))
  (eqProp_eq : forall x, forall x', @eqProp STRUCTURE.(domain_of_discourse) STRUCTURE.(equation_interpret) x x' -> x = x')
  (MODEL : satisfies_frms STRUCTURE env Gamma)
  (INFINITE : Cardinality.ofType nat =< Cardinality.ofType STRUCTURE.(domain_of_discourse))
  (LARGE : Cardinality.ofType (frm L) =< Cardinality.ofType C)
  : exists STRUCTURE' : isStructureOf L, exists env' : ivar -> STRUCTURE'.(domain_of_discourse), ⟪ eqProp_eq : forall x, forall x', @eqProp STRUCTURE'.(domain_of_discourse) STRUCTURE'.(equation_interpret) x x' -> x = x' ⟫ /\ satisfies_frms STRUCTURE' env' Gamma /\ Cardinality.ofType STRUCTURE'.(domain_of_discourse) == Cardinality.ofType C.
Proof.
  hexploit (AC_implies_inhabited_hasEqDec C); intros [C_hasEqDec].
  pose proof (upward_theory_consistent Gamma STRUCTURE env eqProp_eq MODEL INFINITE) as CONSISTENT.
  obtain (STRUCTURE' & env' & eqProp_eq' & MODEL' & LE) with CONSISTENT by downward_Löwenheim_Skolem.
  exists (restrict_structure STRUCTURE'), env'. splits.
  - exact eqProp_eq'.
  - intros phi IN. unfold satisfies_frm.
    erewrite <- @restrict_structure_frm with (L := L) (Henkin_constants := C); eauto.
    eapply MODEL'. left. rewrite E.in_image_iff. exists phi. split; trivial.
  - eapply antisymmetry.
    + transitivity (Cardinality.ofType (frm (augmented_language L C))); auto.
      eapply FolCardinal.augmented_frm_le_bound; eauto with *.
    + eapply Cardinal2.Cardinality_ofType_le_ofType with (f := fun c : C => @constant_interpret L' STRUCTURE' (inr c)).
      intros c c' HEQ. eapply NNPP. intros NE.
      assert (IN : distinct_constants c c' \in upward_theory Gamma).
      { right. exists c, c'. split; trivial. }
      obtain HNE with IN by MODEL'.
      simpl in HNE. contradiction HNE. now rewrite HEQ.
Qed.

End UPWARD.

Section PUBLIC_API.

Import FolTheory.
Import FolModel.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)} {L : language}.

Variable kappa : Cardinality.t.

Hypothesis kappa_ge : Cardinality.ofType (frm L) =< kappa.

Theorem downwardThm (T : Theory L)
  (CONSISTENT : consistent T)
  : exists M : StructureOf L, M ⊧ T /\ FolModel.CardOf M =< kappa.
Proof.
  obtain (STRUCTURE & env & H & MODEL & LE) with CONSISTENT kappa_ge by downward_Löwenheim_Skolem_bounded.
  exists {| structure := STRUCTURE; eqProp_eq := H |}. split; auto. now eapply satisfies_frms_models with (env := env).
Qed.

Theorem upwardThm (T : Theory L) (M : StructureOf L) (lambda : Cardinality.t)
  (MODEL : M ⊧ T)
  (INFINITE : Cardinality.ofType nat =< CardOf M)
  (lambda_ge : kappa =< lambda)
  : exists M' : StructureOf L, M' ⊧ T /\ FolModel.CardOf M' == lambda.
Proof.
  pose proof (Cardinal3.Cardinality_exists_ofType lambda) as [C' C'_eq].
  assert (LARGE : Cardinality.ofType (frm L) =< Cardinality.ofType C').
  { rewrite C'_eq. transitivity kappa; trivial. }
  rewrite models_iff_exists_env in MODEL. destruct MODEL as [env MODEL].
  obtain (STRUCTURE' & env' & eqProp_eq' & MODEL' & SIZE) with (M.(eqProp_eq)) MODEL INFINITE LARGE by upward_Löwenheim_Skolem.
  exists {| structure := STRUCTURE'; eqProp_eq := eqProp_eq' |}. split.
  - now eapply satisfies_frms_models with (env := env').
  - transitivity (Cardinality.ofType C'); trivial.
Qed.

Theorem Thm
  : ⟪ kappa_infinite : Cardinality.ofType nat =< kappa ⟫ /\ ⟪ downward : forall T : Theory L, consistent T -> (exists M : StructureOf L, M ⊧ T /\ size_of M =< kappa) ⟫ /\ ⟪ upward : forall M : StructureOf L, Cardinality.ofType nat =< size_of M -> forall T : Theory L, M ⊧ T -> forall lambda : Cardinality.t, kappa =< lambda -> (exists N : StructureOf L, N ⊧ T /\ size_of N == lambda) ⟫.
Proof.
  splits; unnw.
  - transitivity (Cardinality.ofType (frm L)); auto. eapply FolCardinal.frm_nat_le.
  - now i; eapply downwardThm.
  - now i; eapply upwardThm with (M := M).
Qed.

End PUBLIC_API.

End LöwenheimSkolem.

Module FolDiagram.

Import FolModel.
Import FolTheory.
Import ListNotations.

#[local] Infix "\in" := E.In.

Section DIAGRAM.

Context {L : language}.

Definition named_language (M : StructureOf L) : language :=
  augmented_language L M.(domain_of_discourse).

Definition expand {C : Type@{Set_u}} (M : StructureOf L) (names : C -> M.(domain_of_discourse)) : StructureOf (augmented_language L C) :=
  {|
    structure := LöwenheimSkolem.expand_structure M names;
    eqProp_eq := M.(eqProp_eq);
  |}.

Definition reduct {C : Type@{Set_u}} (N : StructureOf (augmented_language L C)) : StructureOf L :=
  {|
    structure := @restrict_structure L C N;
    eqProp_eq := N.(eqProp_eq);
  |}.

Definition is_literal_frm {L' : language} (phi : frm L') : bool :=
  match phi with
  | Neg_frm psi => is_atomic_frm psi
  | _ => is_atomic_frm phi
  end.

Lemma is_literal_frm_qf {L' : language} (phi : frm L')
  (LITERAL : is_literal_frm phi = true)
  : is_qf_frm phi = true.
Proof.
  destruct phi as [ | | psi | | ]; try reflexivity; try discriminate.
  destruct psi; try reflexivity; discriminate.
Qed.

Section NAMED.

Context (M : StructureOf L).

Definition diagram_map (N : StructureOf (named_language M)) (d : M.(domain_of_discourse)) : N.(domain_of_discourse) :=
  N.(constant_interpret) (inr d).

Definition elementary_diagram : Theory (named_language M) :=
  FolModel.Th (expand M id).

Variant atomic_diagram (sigma : sentence (named_language M)) : Prop :=
  | atomic_diagram_intro
    (LITERAL : is_literal_frm (proj1_sig sigma) = true)
    (TRUE : sigma \in elementary_diagram)
    : atomic_diagram sigma.

Definition diagram_frm (rho : ivar -> M.(domain_of_discourse)) (phi : frm L) : frm (named_language M) :=
  subst_frm (fun x => @Con_trm (named_language M) (inr (rho x))) (embed_frm phi).

Lemma diagram_frm_closed (rho : ivar -> M.(domain_of_discourse)) (phi : frm L)
  : L.null (fvs_frm (diagram_frm rho phi)) = true.
Proof.
  rewrite L.null_spec. destruct (fvs_frm (diagram_frm rho phi)) as [ | y ys] eqn: VARS; [reflexivity | ].
  assert (IN : List.In y (fvs_frm (diagram_frm rho phi))).
  { rewrite VARS. now left. }
  rewrite fv_is_free_in_frm in IN. exfalso. revert IN. change (is_free_in_frm y (diagram_frm rho phi) ≠ true).
  unfold diagram_frm. rewrite not_true_iff_false, <- frm_is_fresh_in_subst_iff.
  unfold frm_is_fresh_in_subst. rewrite List.forallb_forall. intros x _. reflexivity.
Qed.

Corollary diagram_frm_atomic (rho : ivar -> M.(domain_of_discourse)) (phi : frm L)
  (ATOM : is_atomic_frm phi = true)
  : is_atomic_frm (diagram_frm rho phi) = true.
Proof.
  destruct phi; try discriminate; unfold diagram_frm; rewrite subst_frm_unfold; reflexivity.
Qed.

Lemma diagram_frm_spec (N : StructureOf (named_language M)) (eta : ivar -> N.(domain_of_discourse)) (rho : ivar -> M.(domain_of_discourse)) (phi : frm L)
  : satisfies_frm N eta (diagram_frm rho phi) <-> satisfies_frm (reduct N) (fun x => diagram_map N (rho x)) phi.
Proof.
  unfold diagram_frm, satisfies_frm. rewrite <- substitution_lemma_frm.
  exact (@restrict_structure_frm L M.(domain_of_discourse) N (fun x => diagram_map N (rho x)) phi).
Qed.

Lemma _diagram_transfer (N : StructureOf (named_language M)) (phi : frm (named_language M)) (rho : ivar -> M.(domain_of_discourse)) (eta : ivar -> N.(domain_of_discourse)) (T : Theory (named_language M))
  (MODEL : N ⊧ T)
  (CLOSED : L.null (fvs_frm phi) = true)
  (POS : forall sigma, proj1_sig sigma = phi -> sigma \in elementary_diagram -> sigma \in T)
  (NEG : forall sigma, proj1_sig sigma = Neg_frm phi -> sigma \in elementary_diagram -> sigma \in T)
  : satisfies_frm (expand M id) rho phi <-> satisfies_frm N eta phi.
Proof.
  split; intros SAT.
  - apply MODEL. apply E.In_image with (x := @exist _ _ phi CLOSED); [reflexivity | ].
    apply POS; [reflexivity | ]. now exists rho.
  - apply NNPP. intros NOT. assert (NOT' : satisfies_frm N eta (Neg_frm phi)).
    { apply MODEL. apply E.In_image with (x := @exist _ _ (Neg_frm phi) CLOSED); [reflexivity | ].
      apply NEG; [reflexivity | ]. now exists rho.
    }
    exact (NOT' SAT).
Qed.

Theorem elementary_diagram_isElementary (N : StructureOf (named_language M))
  (MODEL : N ⊧ elementary_diagram)
  : isElementary M (reduct N) (diagram_map N).
Proof.
  intros rho phi. pose proof N.(domain_is_nonempty) as [d].
  rewrite <- diagram_frm_spec with (eta := fun _ => d).
  rewrite <- _diagram_transfer with (rho := rho) (T := elementary_diagram) by auto using diagram_frm_closed.
  exact (iff_sym (diagram_frm_spec (expand M id) rho rho phi)).
Qed.

Theorem atomic_diagram_isEmbedding (N : StructureOf (named_language M))
  (MODEL : N ⊧ atomic_diagram)
  : isEmbedding M (reduct N) (diagram_map N).
Proof.
  apply isEmbedding_of_atomic. intros rho phi ATOM. pose proof N.(domain_is_nonempty) as [d].
  rewrite <- diagram_frm_spec with (eta := fun _ => d).
  rewrite <- _diagram_transfer with (rho := rho) (T := atomic_diagram); [ | exact MODEL | apply diagram_frm_closed | | ].
  - exact (iff_sym (diagram_frm_spec (expand M id) rho rho phi)).
  - intros sigma EQ TRUE. econs; [ | exact TRUE]. rewrite EQ.
    assert (ATOM' : is_atomic_frm (diagram_frm rho phi) = true) by now apply diagram_frm_atomic.
    now destruct (diagram_frm rho phi).
  - intros sigma EQ TRUE. econs; [ | exact TRUE]. rewrite EQ. now apply diagram_frm_atomic.
Qed.

End NAMED.

Section PARAMETERS.

Context {C : Type@{Set_u}}.

#[local] Abbreviation L' := (augmented_language L C).

(** Variables use the even slots. Each new constant gets its own odd slot,
    so the translation does not compare elements of the carrier. *)
Fixpoint erase_names_trm (k : nat) (t : trm L') {struct t} : trm L :=
  match t with
  | Var_trm x => Var_trm (2 * x)
  | Fun_trm f ts => @Fun_trm L f (erase_names_trms k ts)
  | Con_trm c =>
    match c with
    | inl c' => @Con_trm L c'
    | inr _ => Var_trm (S (2 * k))
    end
  end
with erase_names_trms {n : nat} (k : nat) (ts : trms L' n) {struct ts} : trms L n :=
  match ts with
  | O_trms => O_trms
  | S_trms n' t ts' => S_trms n' (erase_names_trm k t) (erase_names_trms (k + List.length (accum_HCs_trm t)) ts')
  end.

Fixpoint erase_names (k : nat) (phi : frm L') {struct phi} : frm L :=
  match phi with
  | Rel_frm R ts => @Rel_frm L R (erase_names_trms k ts)
  | Eqn_frm t t' => Eqn_frm (erase_names_trm k t) (erase_names_trm (k + List.length (accum_HCs_trm t)) t')
  | Neg_frm psi => Neg_frm (erase_names k psi)
  | Imp_frm psi psi' => Imp_frm (erase_names k psi) (erase_names (k + List.length (accum_HCs_frm psi)) psi')
  | All_frm y psi => All_frm (2 * y) (erase_names k psi)
  end.

Section INTERPRETATION.

Context (M : StructureOf L) (names : C -> M.(domain_of_discourse)).

Definition _slots (eta : ivar -> M.(domain_of_discourse)) (k : nat) (cs : list C) : Prop :=
  forall i : nat, forall c, List.nth_error cs i = Some c -> eta (S (2 * (k + i))) = names c.

Lemma _slots_app (eta : ivar -> M.(domain_of_discourse)) (k : nat) (cs : list C) (cs' : list C)
  (SLOTS : _slots eta k (cs ++ cs'))
  : _slots eta k cs /\ _slots eta (k + List.length cs) cs'.
Proof.
  split; intros i c NTH.
  - apply SLOTS. rewrite List.nth_error_app1; [exact NTH | ]. rewrite <- List.nth_error_Some. congruence.
  - rewrite <- Nat.add_assoc. apply SLOTS. rewrite List.nth_error_app2 by lia.
    replace (List.length cs + i - List.length cs) with i by lia. exact NTH.
Qed.

Lemma erase_names_trm_spec (rho : ivar -> M.(domain_of_discourse)) (eta : ivar -> M.(domain_of_discourse)) (k : nat) (t : trm L')
  (ENV : forall x, eta (2 * x) = rho x)
  (SLOTS : _slots eta k (accum_HCs_trm t))
  : interpret_trm M eta (erase_names_trm k t) = interpret_trm (expand M names) rho t
with erase_names_trms_spec (rho : ivar -> M.(domain_of_discourse)) (eta : ivar -> M.(domain_of_discourse)) (k : nat) (n : nat) (ts : trms L' n)
  (ENV : forall x, eta (2 * x) = rho x)
  (SLOTS : _slots eta k (accum_HCs_trms ts))
  : interpret_trms M eta (erase_names_trms k ts) = interpret_trms (expand M names) rho ts.
Proof.
  - destruct t as [x | f ts | [c | c]].
    + exact (ENV x).
    + rewrite accum_HCs_trm_Fun_trm in SLOTS. simpl. f_equal. now apply erase_names_trms_spec.
    + reflexivity.
    + rewrite accum_HCs_trm_Con_trm in SLOTS.
      pose proof (SLOTS 0 c eq_refl) as SLOT. rewrite Nat.add_0_r in SLOT. exact SLOT.
  - revert k SLOTS. induction ts as [ | n t ts IH]; intros k SLOTS.
    + reflexivity.
    + rewrite accum_HCs_trms_S_trms in SLOTS. obtain (HEAD & TAIL) with SLOTS by _slots_app.
      simpl. f_equal.
      * now apply erase_names_trm_spec.
      * now apply IH.
Qed.

Lemma erase_names_spec (rho : ivar -> M.(domain_of_discourse)) (eta : ivar -> M.(domain_of_discourse)) (k : nat) (phi : frm L')
  (ENV : forall x, eta (2 * x) = rho x)
  (SLOTS : _slots eta k (accum_HCs_frm phi))
  : satisfies_frm M eta (erase_names k phi) <-> satisfies_frm (expand M names) rho phi.
Proof.
  unfold satisfies_frm. revert rho eta k ENV SLOTS.
  induction phi as [R ts | t t' | phi IH | phi IH psi IH' | x phi IH]; intros rho eta k ENV SLOTS; simpl in SLOTS |- *.
  - now rewrite erase_names_trms_spec with (rho := rho).
  - obtain (LEFT & RIGHT) with SLOTS by _slots_app.
    now rewrite !erase_names_trm_spec with (rho := rho).
  - now rewrite IH with (rho := rho).
  - obtain (LEFT & RIGHT) with SLOTS by _slots_app.
    now rewrite IH with (rho := rho), IH' with (rho := rho).
  - assert (BODY : forall d, interpret_frm M (upd_env (2 * x) d eta) (erase_names k phi) <-> interpret_frm (expand M names) (upd_env x d rho) phi).
    { intros d. apply IH.
      - intros y. unfold upd_env. destruct (B.decide ((2 * y : ivar) = 2 * x)), (B.decide ((y : ivar) = x)); try lia; try reflexivity. apply ENV.
      - intros i c NTH. unfold upd_env.
        destruct (B.decide ((S (2 * (k + i)) : ivar) = 2 * x)); [lia | ]. now apply SLOTS.
    }
    split; intros ALL d.
    + exact (proj1 (BODY d) (ALL d)).
    + exact (proj2 (BODY d) (ALL d)).
Qed.

Definition name_env (rho : ivar -> M.(domain_of_discourse)) (cs : list C) (x : ivar) : M.(domain_of_discourse) :=
  if Nat.even x then rho (Nat.div2 x) else maybe (rho 0) names (List.nth_error cs (Nat.div2 x)).

Corollary name_env_even (rho : ivar -> M.(domain_of_discourse)) (cs : list C) (x : ivar)
  : name_env rho cs (2 * x) = rho x.
Proof.
  unfold name_env. rewrite Nat.div2_double, Nat.even_mul. reflexivity.
Qed.

Lemma name_env_odd (rho : ivar -> M.(domain_of_discourse)) (cs : list C)
  : _slots (name_env rho cs) 0 cs.
Proof.
  intros i c NTH. unfold name_env. rewrite Nat.add_0_l, Nat.div2_succ_double, NTH.
  rewrite Nat.even_succ, <- Nat.negb_even, Nat.even_mul. reflexivity.
Qed.

End INTERPRETATION.

Theorem isElementary_expand (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse)) (names : C -> M.(domain_of_discourse))
  (ELEMENTARY : isElementary M M' h)
  : isElementary (expand M names) (expand M' (fun d => h (names d))) h.
Proof.
  intros rho phi. set (cs := accum_HCs_frm phi).
  set (eta := name_env M names rho cs).
  pose proof (name_env_odd M names rho cs) as ODD.
  rewrite <- erase_names_spec with (eta := eta) (k := 0); [ | apply name_env_even | exact ODD].
  rewrite <- erase_names_spec with (M := M') (eta := fun x => h (eta x)) (k := 0).
  - apply ELEMENTARY.
  - intros x. unfold eta. now rewrite name_env_even.
  - intros i c NTH. unfold eta. now rewrite ODD with (c := c).
Qed.

Lemma isEmbedding_expand (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse)) (names : C -> M.(domain_of_discourse))
  (EMBED : isEmbedding M M' h)
  : isEmbedding (expand M names) (expand M' (fun d => h (names d))) h.
Proof.
  destruct EMBED as [INJ FUN CONST REL]. econs; [exact INJ | exact FUN | | exact REL].
  intros [c | c]; [apply CONST | reflexivity].
Qed.

End PARAMETERS.

Theorem isElementary_models_elementary_diagram (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse))
  (ELEMENTARY : isElementary M M' h)
  : expand M' h ⊧ elementary_diagram M.
Proof.
  rewrite <- isElementary_models with (M := expand M id) (M' := expand M' h) (h := h); [apply models_Th | ].
  exact (isElementary_expand M M' h id ELEMENTARY).
Qed.

Theorem isEmbedding_models_atomic_diagram (M : StructureOf L) (M' : StructureOf L) (h : M.(domain_of_discourse) -> M'.(domain_of_discourse))
  (EMBED : isEmbedding M M' h)
  : expand M' h ⊧ atomic_diagram M.
Proof.
  pose proof M.(domain_is_nonempty) as [d]. apply satisfies_frms_models with (M := expand M' h) (env := fun _ => h d).
  intros phi IN. unfold ofTheory in IN. rewrite E.in_image_iff in IN.
  destruct IN as (sigma & -> & IN). destruct IN as [LITERAL TRUE].
  rewrite <- isEmbedding_satisfies_qf with (M := expand M id) (M' := expand M' h) (h := h) (rho := fun _ => d).
  - apply models_Th. apply E.In_image with (x := sigma); [reflexivity | exact TRUE].
  - exact (isEmbedding_expand M M' h id EMBED).
  - now apply is_literal_frm_qf.
Qed.

End DIAGRAM.

End FolDiagram.

(** Finite realizability always uses a single assignment for each finite
    family. In the elementary extension the assignment may be outside the
    image of the original model. *)
Module FolRealization.

Import FolModel.
Import FolTheory.
Import FolDiagram.
Import FolHilbert.
Import TypeTheoreticImplementation.
Import ListNotations.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Section REALIZATION.

Context {L : language}.

Definition consistent_over (M : StructureOf L) (Gamma : ensemble (frm L)) : Prop :=
  E.union (ofTheory (FolModel.Th M)) Gamma ⊬ Bot_frm.

Definition finitely_realized (M : StructureOf L) (Gamma : ensemble (frm L)) : Prop :=
  forall phis : list (frm L), E.fromList phis \subseteq Gamma -> exists rho : ivar -> M.(domain_of_discourse), satisfies_frms M rho (E.fromList phis).

Variant realized_in_extension (M : StructureOf L) (Gamma : ensemble (frm L)) : Prop :=
  | realized_in_extension_intro (N : StructureOf L) (h : M.(domain_of_discourse) -> N.(domain_of_discourse)) (eta : ivar -> N.(domain_of_discourse))
    (ELEMENTARY : isElementary M N h)
    (SAT : satisfies_frms N eta Gamma).

Lemma realized_finitely_realized (M : StructureOf L) (Gamma : ensemble (frm L)) (rho : ivar -> M.(domain_of_discourse))
  (SAT : satisfies_frms M rho Gamma)
  : finitely_realized M Gamma.
Proof.
  intros phis SUB. exists rho.
  intros phi IN. apply SAT. now apply SUB.
Qed.

Lemma _finite_imp_intro (M : StructureOf L) (rho : ivar -> M.(domain_of_discourse)) (phis : list (frm L))
  (UNSAT : ~ satisfies_frms M rho (E.fromList phis))
  : satisfies_frm M rho (L.fold_right Imp_frm Bot_frm phis).
Proof.
  induction phis as [ | phi phis IH].
  - exfalso. apply UNSAT. intros phi IN. contradiction.
  - intros SAT. apply IH. intros SAT'. apply UNSAT.
    intros psi [<- | IN]; [exact SAT | now apply SAT'].
Qed.

Lemma _finite_imp_elim (Gamma : ensemble (frm L)) (phis : list (frm L))
  (SUB : E.fromList phis \subseteq Gamma)
  (PF : Gamma ⊢ L.fold_right Imp_frm Bot_frm phis)
  : Gamma ⊢ Bot_frm.
Proof.
  induction phis as [ | phi phis IH]; [exact PF | ]. apply IH.
  - intros psi IN. apply SUB. now right.
  - eapply for_Imp_E; [exact PF | ]. apply for_ByHyp, SUB. now left.
Qed.

Theorem consistent_over_finitely_realized (M : StructureOf L) (Gamma : ensemble (frm L))
  (CON : consistent_over M Gamma)
  : finitely_realized M Gamma.
Proof.
  intros phis SUB. apply NNPP. intros UNSAT. apply CON.
  apply _finite_imp_elim with (phis := phis).
  - intros phi IN. right. now apply SUB.
  - apply extend_proves with (Gamma := ofTheory (FolModel.Th M)).
    + intros phi IN. now left.
    + apply proves_of_valid_in_model. intros rho. apply _finite_imp_intro.
      intros SAT. apply UNSAT. now exists rho.
Qed.

(** A finite set of constraints translated into a second language
    needs only finitely many original formulae. The other constraints
    already hold under every assignment in the target model. *)
Lemma _finite_support {L' : language} (Gamma : ensemble (frm L)) (Delta : ensemble (frm L')) (f : frm L -> frm L') (psis : list (frm L'))
  (SUB : E.fromList psis \subseteq E.union Delta (E.image f Gamma))
  : exists phis : list (frm L), E.fromList phis \subseteq Gamma /\ E.fromList psis \subseteq E.union Delta (E.image f (E.fromList phis)).
Proof.
  induction psis as [ | psi psis IH].
  - exists []. split; intros phi IN; contradiction.
  - assert (TAIL : E.fromList psis \subseteq E.union Delta (E.image f Gamma)).
    { intros psi' IN. apply SUB. now right. }
    obtain (phis & INCL & COVER) with TAIL by IH.
    assert (HEAD : psi \in E.union Delta (E.image f Gamma)).
    { apply SUB. now left. }
    destruct HEAD as [VALID | IMAGE].
    + exists phis. split; [exact INCL | ].
      intros psi' [<- | IN]; [now left | now apply COVER].
    + rewrite E.in_image_iff in IMAGE. destruct IMAGE as (phi & -> & MEM).
      exists (phi :: phis). split.
      * intros phi' [<- | IN]; [exact MEM | now apply INCL].
      * intros psi' [<- | IN].
        { right. apply E.In_image with (x := phi); [reflexivity | now left]. }
        obtain [VALID | IMAGE] with IN by COVER; [now left | ].
        rewrite E.in_image_iff in IMAGE. destruct IMAGE as (phi' & -> & MEM').
        right. apply E.In_image with (x := phi'); [reflexivity | now right].
Qed.

Theorem finitely_realized_consistent_over (M : StructureOf L) (Gamma : ensemble (frm L))
  (FINITE : finitely_realized M Gamma)
  : consistent_over M Gamma.
Proof.
  apply AdvancedFol2.finite_satisfiability_consistent. intros psis SUB.
  assert (COVER : E.fromList psis \subseteq E.union (ofTheory (FolModel.Th M)) (E.image id Gamma)).
  { intros psi IN. obtain [VALID | MEM] with IN by SUB; [now left | ].
    right. now apply E.In_image with (x := psi).
  }
  obtain (phis & INCL & SUPPORT) with COVER by _finite_support.
  obtain (rho & SAT) with INCL by FINITE. exists M.(structure), rho.
  intros psi IN. obtain [VALID | IMAGE] with IN by SUPPORT.
  - now apply models_Th.
  - rewrite E.in_image_iff in IMAGE. destruct IMAGE as (phi & -> & MEM). exact (SAT phi MEM).
Qed.

Theorem consistent_over_iff_finitely_realized (M : StructureOf L) (Gamma : ensemble (frm L))
  : consistent_over M Gamma <-> finitely_realized M Gamma.
Proof.
  split.
  - apply consistent_over_finitely_realized.
  - apply finitely_realized_consistent_over.
Qed.

Theorem extension_consistent_over (M : StructureOf L) (Gamma : ensemble (frm L))
  (EXT : realized_in_extension M Gamma)
  : consistent_over M Gamma.
Proof.
  destruct EXT as [N h eta ELEMENTARY SAT].
  assert (MODEL : N ⊧ FolModel.Th M).
  { rewrite <- isElementary_models with (ELEMENTARY := ELEMENTARY). apply models_Th. }
  eapply AdvancedFol2.satisfiable_consistent with (env := eta).
  intros phi [IN | IN]; [now apply MODEL | now apply SAT].
Qed.

Corollary extension_finitely_realized (M : StructureOf L) (Gamma : ensemble (frm L))
  (EXT : realized_in_extension M Gamma)
  : finitely_realized M Gamma.
Proof.
  now apply consistent_over_finitely_realized, extension_consistent_over.
Qed.

End REALIZATION.

Section DIAGRAM.

Context {L : language}.

(** The image preserves free variables. Replacing it by [diagram_frm]
    would freeze the tuple at values already in the original model. *)
Definition diagram_with (M : StructureOf L) (Gamma : ensemble (frm L)) : ensemble (frm (named_language M)) :=
  E.union (ofTheory (elementary_diagram M)) (E.image embed_frm Gamma).

Lemma finitely_realized_diagram (M : StructureOf L) (Gamma : ensemble (frm L))
  (FINITE : finitely_realized M Gamma)
  : finitely_realized (expand M id) (diagram_with M Gamma).
Proof.
  intros psis SUB. unfold diagram_with in SUB.
  obtain (phis & INCL & SUPPORT) with SUB by _finite_support.
  obtain (rho & SAT) with INCL by FINITE. exists rho.
  intros psi IN. obtain [VALID | IMAGE] with IN by SUPPORT.
  - exact (models_Th (expand M id) rho psi VALID).
  - rewrite E.in_image_iff in IMAGE. destruct IMAGE as (phi & -> & MEM).
    unfold satisfies_frm. erewrite @restrict_structure_frm with (L := L) (Henkin_constants := M.(domain_of_discourse)).
    exact (SAT phi MEM).
Qed.

Lemma diagram_with_extension (M : StructureOf L) (Gamma : ensemble (frm L)) (N : StructureOf (named_language M)) (eta : ivar -> N.(domain_of_discourse))
  (SAT : satisfies_frms N eta (diagram_with M Gamma))
  : isElementary M (reduct N) (diagram_map M N) /\ satisfies_frms (reduct N) eta Gamma.
Proof.
  split.
  - apply elementary_diagram_isElementary. eapply satisfies_frms_models with (env := eta).
    intros phi IN. apply SAT. now left.
  - intros phi IN. unfold satisfies_frm.
    rewrite <- @restrict_structure_frm with (L := L) (Henkin_constants := M.(domain_of_discourse)) (STRUCTURE := N.(structure)).
    apply SAT. right. now apply E.In_image with (x := phi).
Qed.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Theorem finitely_realized_extension_bounded (M : StructureOf L) (Gamma : ensemble (frm L))
  (FINITE : finitely_realized M Gamma)
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), exists eta : ivar -> N.(domain_of_discourse), isElementary M N h /\ satisfies_frms N eta Gamma /\ size_of N =< Cardinality.ofType (frm (named_language M)).
Proof.
  assert (FINITE' : forall psis : list (frm (named_language M)), E.fromList psis \subseteq diagram_with M Gamma -> exists S : isStructureOf (named_language M), exists eta : ivar -> S.(domain_of_discourse), satisfies_frms S eta (E.fromList psis)).
  { intros psis SUB. exists (expand M id).(structure).
    exact (finitely_realized_diagram M Gamma FINITE psis SUB).
  }
  obtain (S & eta & EQ & SAT & SIZE) with FINITE' by LöwenheimSkolem.first_order_compactness.
  pose (N :=
    {|
      structure := S;
      eqProp_eq := EQ;
    |}
  ).
  exists (reduct N), (diagram_map M N), eta.
  assert (SAT' : satisfies_frms N eta (diagram_with M Gamma)) by exact SAT.
  obtain (ELEMENTARY & MODEL) with SAT' by diagram_with_extension.
  splits; assumption.
Qed.

Theorem finitely_realized_extension (M : StructureOf L) (Gamma : ensemble (frm L))
  (FINITE : finitely_realized M Gamma)
  : realized_in_extension M Gamma.
Proof.
  obtain (N & h & eta & ELEMENTARY & SAT & SIZE) with FINITE by finitely_realized_extension_bounded.
  econs; [exact ELEMENTARY | exact SAT].
Qed.

Theorem finitely_realized_iff_extension (M : StructureOf L) (Gamma : ensemble (frm L))
  : finitely_realized M Gamma <-> realized_in_extension M Gamma.
Proof.
  split.
  - apply finitely_realized_extension.
  - apply extension_finitely_realized.
Qed.

Corollary consistent_over_iff_extension (M : StructureOf L) (Gamma : ensemble (frm L))
  : consistent_over M Gamma <-> realized_in_extension M Gamma.
Proof.
  now rewrite consistent_over_iff_finitely_realized, finitely_realized_iff_extension.
Qed.

End DIAGRAM.

Section PARAMETERS.

Context {L : language}.

Theorem elementary_reduct (M : StructureOf L) (C : Type@{Set_u}) (names : C -> M.(domain_of_discourse)) (N : StructureOf (augmented_language L C)) (h : M.(domain_of_discourse) -> N.(domain_of_discourse))
  (ELEMENTARY : isElementary (expand M names) N h)
  : isElementary M (reduct N) h.
Proof.
  intros rho phi. pose proof (ELEMENTARY rho (embed_frm phi)) as SAT.
  unfold satisfies_frm in SAT. rewrite !@restrict_structure_frm with (L := L) (Henkin_constants := C) in SAT.
  exact SAT.
Qed.

(** Original constants are preserved by reduction. The new ones agree
    because an elementary map preserves the interpretation of each name. *)
Definition reexpand_isomorphism (M : StructureOf L) (C : Type@{Set_u}) (names : C -> M.(domain_of_discourse)) (N : StructureOf (augmented_language L C)) (h : M.(domain_of_discourse) -> N.(domain_of_discourse)) (ELEMENTARY : isElementary (expand M names) N h)
  : isomorphism N (expand (reduct N) (fun c => h (names c))).
Proof.
  refine (@Build_isomorphism _ N (expand (reduct N) (fun c => h (names c))) Equipotent_Reflexive _ _ _).
  - intros f vs. change (N.(function_interpret) f vs = N.(function_interpret) f (V.map id vs)). now rewrite V.map_id.
  - intros [c | c]; [reflexivity | ].
    obtain [_ _ CONSTANTS _] with ELEMENTARY by isElementary_isEmbedding.
    symmetry. exact (CONSTANTS (inr c)).
  - intros R vs. change (N.(relation_interpret) R vs <-> N.(relation_interpret) R (V.map id vs)). now rewrite V.map_id.
Defined.

Theorem extension_over_parameters_iff (M : StructureOf L) (C : Type@{Set_u}) (names : C -> M.(domain_of_discourse)) (Gamma : ensemble (frm (augmented_language L C)))
  : realized_in_extension (expand M names) Gamma <-> (exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), exists eta : ivar -> N.(domain_of_discourse), isElementary M N h /\ satisfies_frms (expand N (fun c => h (names c))) eta Gamma).
Proof.
  split.
  - intros [N h eta ELEMENTARY SAT]. exists (reduct N), h, eta. split.
    + now apply elementary_reduct with (names := names).
    + intros phi IN. rewrite <- isomorphism_satisfies_frm with (ISO := reexpand_isomorphism M C names N h ELEMENTARY) (env := eta) by reflexivity.
      now apply SAT.
  - intros (N & h & eta & ELEMENTARY & SAT). econs; [exact (isElementary_expand M N h names ELEMENTARY) | exact SAT].
Qed.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Theorem realize_type_over_parameters (M : StructureOf L) (C : Type@{Set_u}) (names : C -> M.(domain_of_discourse)) (xs : list ivar) (p : ensemble (scoped_frm (augmented_language L C) xs))
  (FINITE : finitely_realized (expand M names) (FolStone.of_type p))
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), exists eta : ivar -> N.(domain_of_discourse), isElementary M N h /\ satisfies_frms (expand N (fun c => h (names c))) eta (FolStone.of_type p).
Proof.
  rewrite <- extension_over_parameters_iff.
  now apply finitely_realized_extension.
Qed.

Corollary realize_consistent_type_over_parameters (M : StructureOf L) (C : Type@{Set_u}) (names : C -> M.(domain_of_discourse)) (xs : list ivar) (p : ensemble (scoped_frm (augmented_language L C) xs))
  (CON : consistent_over (expand M names) (FolStone.of_type p))
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), exists eta : ivar -> N.(domain_of_discourse), isElementary M N h /\ satisfies_frms (expand N (fun c => h (names c))) eta (FolStone.of_type p).
Proof.
  now apply realize_type_over_parameters, consistent_over_finitely_realized.
Qed.

Corollary realize_type_over_set (M : StructureOf L) (A : ensemble M.(domain_of_discourse)) (xs : list ivar) (p : ensemble (scoped_frm (augmented_language L { d | d \in A }) xs))
  (FINITE : finitely_realized (expand M (@proj1_sig _ A)) (FolStone.of_type p))
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), exists eta : ivar -> N.(domain_of_discourse), isElementary M N h /\ satisfies_frms (expand N (fun c : { d | d \in A } => h (proj1_sig c))) eta (FolStone.of_type p).
Proof.
  exact (realize_type_over_parameters M _ (@proj1_sig _ A) xs p FINITE).
Qed.

End PARAMETERS.

Section COMPLETE_TYPES.

Context {L : language}.

Lemma of_model_background (M : StructureOf L) (rho : ivar -> M.(domain_of_discourse)) (xs : list ivar)
  : ofTheory (FolModel.Th M) \subseteq FolStone.of_type (FolStone.theory (@FolStone.of_model L xs M rho)).
Proof.
  intros phi IN. assert (SAT : satisfies_frm M rho phi) by now apply models_Th.
  unfold ofTheory in IN. rewrite E.in_image_iff in IN.
  destruct IN as ([psi CLOSED] & -> & _). simpl in SAT |- *.
  assert (SCOPED : forall z, is_free_in_frm z psi = true -> L.In z xs).
  { intros z FREE. rewrite <- fv_is_free_in_frm in FREE.
    rewrite L.null_spec in CLOSED. rewrite CLOSED in FREE. contradiction.
  }
  apply E.In_image with (x := @exist _ _ psi SCOPED); [reflexivity | exact SAT].
Qed.

Lemma complete_type_consistent_over (M : StructureOf L) (xs : list ivar) (q : FolStone.t L xs)
  (BACKGROUND : ofTheory (FolModel.Th M) \subseteq FolStone.of_type (FolStone.theory q))
  : consistent_over M (FolStone.of_type (FolStone.theory q)).
Proof.
  intros BOT. apply FolStone.theory_consistent with (p := q).
  eapply extend_proves; [ | exact BOT].
  intros phi [IN | IN]; [now apply BACKGROUND | exact IN].
Qed.

Lemma complete_type_realization_iff (M : StructureOf L) (rho : ivar -> M.(domain_of_discourse)) (xs : list ivar) (q : FolStone.t L xs)
  (SAT : satisfies_frms M rho (FolStone.of_type (FolStone.theory q)))
  : forall phi : scoped_frm L xs, phi \in FolStone.theory q <-> satisfies_frm M rho (proj1_sig phi).
Proof.
  intros phi. split.
  - intros IN. apply SAT. now rewrite FolStone.of_type_in_iff.
  - intros TRUE. pose proof (proj2_sig q) as [_ _ COMPLETE].
    pose proof (COMPLETE phi) as [IN | NEG]; [exact IN | ].
    assert (FALSE : satisfies_frm M rho (proj1_sig (sNeg phi))).
    { apply SAT. now rewrite FolStone.of_type_in_iff. }
    exact (False_rect _ (FALSE TRUE)).
Qed.

End COMPLETE_TYPES.

Section COMPLETE_PARAMETERS.

Context {L : language}.
Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Theorem realize_complete_type_over_parameters (M : StructureOf L) (C : Type@{Set_u}) (names : C -> M.(domain_of_discourse)) (xs : list ivar) (q : FolStone.t (augmented_language L C) xs)
  (BACKGROUND : ofTheory (FolModel.Th (expand M names)) \subseteq FolStone.of_type (FolStone.theory q))
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), exists eta : ivar -> N.(domain_of_discourse), isElementary M N h /\ forall phi : scoped_frm (augmented_language L C) xs, phi \in FolStone.theory q <-> satisfies_frm (expand N (fun c => h (names c))) eta (proj1_sig phi).
Proof.
  obtain CON with BACKGROUND by complete_type_consistent_over.
  obtain (N & h & eta & ELEMENTARY & SAT) with CON by realize_consistent_type_over_parameters.
  exists N, h, eta. split; [exact ELEMENTARY | now apply complete_type_realization_iff].
Qed.

Corollary complete_type_is_point_of_extension (M : StructureOf L) (C : Type@{Set_u}) (names : C -> M.(domain_of_discourse)) (xs : list ivar) (q : FolStone.t (augmented_language L C) xs)
  (BACKGROUND : ofTheory (FolModel.Th (expand M names)) \subseteq FolStone.of_type (FolStone.theory q))
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), exists eta : ivar -> N.(domain_of_discourse), isElementary M N h /\ FolStone.of_model (expand N (fun c => h (names c))) eta = q.
Proof.
  obtain (N & h & eta & ELEMENTARY & IFF) with BACKGROUND by realize_complete_type_over_parameters.
  exists N, h, eta. split; [exact ELEMENTARY | ].
  apply FolStone.point_eq. intros phi. symmetry. exact (IFF phi).
Qed.

End COMPLETE_PARAMETERS.

End FolRealization.

Module FolHull.

Import FolModel.
Import FolDiagram.
Import TypeTheoreticImplementation.
Import ListNotations.

#[local] Infix "\in" := E.In.
#[local] Infix "\subseteq" := E.isSubsetOf.

Section EXTENSION.

Context {L : language} (M : StructureOf L).

Theorem upward_Löwenheim_Skolem_extension `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)} (lambda : Cardinality.t)
  (INFINITE : Cardinality.ofType nat =< size_of M)
  (FRM_LE : Cardinality.ofType (frm L) =< lambda)
  (MODEL_LE : size_of M =< lambda)
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), isElementary M N h /\ size_of N == lambda.
Proof.
  pose proof (Cardinal3.Cardinality_exists_ofType lambda) as [K EQ].
  assert (BOUND : Cardinality.ofType (frm (named_language M)) =< lambda).
  { rewrite <- EQ. apply FolCardinal.augmented_frm_le_bound; now rewrite EQ. }
  pose proof (FolModel.models_Th (expand M id)) as MODEL.
  assert (LE : lambda =< lambda) by reflexivity.
  obtain (N & DIAGRAM & SIZE) with BOUND MODEL INFINITE LE by LöwenheimSkolem.upwardThm.
  exists (reduct N), (diagram_map M N). split; [now apply elementary_diagram_isElementary | exact SIZE].
Qed.

Theorem upward_Löwenheim_Skolem_proper `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)} (lambda : Cardinality.t)
  (INFINITE : Cardinality.ofType nat =< size_of M)
  (FRM_LE : Cardinality.ofType (frm L) =< lambda)
  (STRICT : Cardinality.lt (size_of M) lambda)
  : exists N : StructureOf L, exists h : M.(domain_of_discourse) -> N.(domain_of_discourse), isElementary M N h /\ size_of N == lambda /\ (exists e, ~ e \in E.image h E.full).
Proof.
  destruct STRICT as [LE NE].
  obtain (N & h & ELEMENTARY & SIZE) with INFINITE FRM_LE LE by upward_Löwenheim_Skolem_extension.
  exists N, h. splits; [exact ELEMENTARY | exact SIZE | ].
  apply NNPP. intros NONE.
  assert (ONTO : forall e : N.(domain_of_discourse), exists d, e = h d).
  { intros e. apply NNPP. intros MISS. apply NONE. exists e.
    intros IN. rewrite E.in_image_iff in IN. destruct IN as (d & EQ & _). apply MISS. now exists d.
  }
  obtain [g RIGHT] with ONTO by Axiom_of_Choice.
  apply NE. apply antisymmetry; [exact LE | ]. rewrite <- SIZE.
  apply Cardinal2.Cardinality_ofType_le_ofType with (f := g). intros e e' EQ.
  rewrite RIGHT with (x := e), RIGHT with (x := e'). now rewrite EQ.
Qed.

Section SUBSTRUCTURE.

Context (A : ensemble M.(domain_of_discourse)).

Definition has_witnesses : Prop :=
  forall rho : ivar -> M.(domain_of_discourse), (forall y, rho y \in A) -> forall x : ivar, forall phi : frm L, (exists d, satisfies_frm M (upd_env x d rho) phi) -> exists d, d \in A /\ satisfies_frm M (upd_env x d rho) phi.

Theorem TarskiVaught_subset_iff_witness
  : TarskiVaught_subset M A <-> has_witnesses.
Proof.
  split.
  - intros TV rho IMAGE x phi [d SAT]. apply NNPP. intros NONE.
    assert (NEG : forall e, e \in A -> satisfies_frm M (upd_env x e rho) (Neg_frm phi)).
    { intros e IN YES. apply NONE. now exists e. }
    exact (TV rho IMAGE x (Neg_frm phi) NEG d SAT).
  - intros W rho IMAGE x phi ALL d. apply NNPP. intros NEG.
    assert (EX : exists e, satisfies_frm M (upd_env x e rho) (Neg_frm phi)) by now exists d.
    obtain (e & IN & NO) with IMAGE EX by W. exact (NO (ALL e IN)).
Qed.

Lemma _term_in_subset (rho : ivar -> M.(domain_of_discourse)) (t : trm L) (d : M.(domain_of_discourse))
  (W : has_witnesses)
  (IMAGE : forall x, rho x \in A)
  (TERM : forall e, interpret_trm M (upd_env 0 e rho) t = d)
  : d \in A.
Proof.
  assert (EX : exists e, satisfies_frm M (upd_env 0 e rho) (Eqn_frm (Var_trm 0) t)).
  { exists d. change (d == interpret_trm M (upd_env 0 d rho) t). now rewrite TERM. }
  obtain (e & IN & EQ) with IMAGE EX by W.
  change (e == interpret_trm M (upd_env 0 e rho) t) in EQ. rewrite TERM in EQ.
  apply M.(eqProp_eq) in EQ. now rewrite <- EQ.
Qed.

Lemma Tarski_Vaught_subuniverse (d : M.(domain_of_discourse))
  (IN : d \in A)
  (TV : TarskiVaught_subset M A)
  : isSubuniverse M A.
Proof.
  rewrite TarskiVaught_subset_iff_witness in TV. econs.
  - now exists d.
  - intros c. apply _term_in_subset with (rho := fun _ => d) (t := Con_trm c); [exact TV | now intros | reflexivity].
  - intros f vs ALL.
    set (rho := fun x => match x with O => d | S i => List.nth i (V.to_list vs) d end).
    apply _term_in_subset with (rho := rho) (t := Fun_trm f (argument_vars _ 1)); [exact TV | | ].
    + intros [ | i]; [exact IN | ]. unfold rho.
      destruct (Nat.lt_ge_cases i (List.length (V.to_list vs))) as [LT | GE].
      * assert (NTH : List.In (List.nth i (V.to_list vs) d) (V.to_list vs)) by now apply List.nth_In.
        rewrite V.in_to_list_iff in NTH. destruct NTH as [j EQ]. now rewrite <- EQ.
      * now rewrite List.nth_overflow.
    + intros e. simpl. f_equal. transitivity (V.map id vs); [ | apply V.map_id].
      apply interpret_argument_vars with (M := M) (d := d). reflexivity.
Qed.

Section INDUCED.

Context (SUB : isSubuniverse M A).

Definition induced_structure : StructureOf L.
Proof.
  unshelve refine (
    {|
      structure :=
        {|
          domain_of_discourse := { d : M.(domain_of_discourse) | d \in A };
          equation_interpret := mkSetoid_from_eq;
          function_interpret := fun f => fun vs => @exist _ _ (M.(function_interpret) f (V.map (@proj1_sig _ A) vs)) _;
          constant_interpret := fun c => @exist _ _ (M.(constant_interpret) c) _;
          relation_interpret := fun R => fun vs => M.(relation_interpret) R (V.map (@proj1_sig _ A) vs);
          domain_is_nonempty := _;
          function_interpret_preserves_eqProp := _;
          relation_interpret_preserves_eqProp := _;
        |};
      eqProp_eq := _;
    |}
  ).
  - destruct SUB as [_ _ FUN]. apply FUN. intros i. rewrite <- V.map_spec. exact (proj2_sig (V.nth vs i)).
  - destruct SUB as [_ CONST _]. apply CONST.
  - destruct SUB as [(d & IN) _ _]. exact (inhabits (@exist _ _ d IN)).
  - intros f vs vs' EQ. assert (SAME : vs = vs') by now rewrite V.vec_ext_eq. now subst vs'.
  - intros R vs vs' EQ. assert (SAME : vs = vs') by now rewrite V.vec_ext_eq. now subst vs'.
  - intros d d' EQ. exact EQ.
Defined.

Corollary induced_structure_isEmbedding
  : isEmbedding induced_structure M (@proj1_sig _ A).
Proof.
  econs; intros; try reflexivity. now apply Cardinal2.sig_eq_from_proj1.
Qed.

Lemma Tarski_Vaught_subset_criterion
  (TV : TarskiVaught_subset M A)
  : isElementary induced_structure M (@proj1_sig _ A).
Proof.
  apply Tarski_Vaught_criterion; [apply induced_structure_isEmbedding | ].
  intros rho x phi IMAGE. apply TV.
  - intros y. exact (proj2_sig (rho y)).
  - intros d IN. exact (IMAGE (@exist _ _ d IN)).
Qed.

End INDUCED.

End SUBSTRUCTURE.

(** Only a finite tuple of values is needed to select a counterexample. *)
Section WITNESSES.

Context (d0 : M.(domain_of_discourse)).

Definition witness_env (phi : frm L) (ds : list M.(domain_of_discourse)) (x : ivar) : M.(domain_of_discourse) :=
  maybe d0 (fun i => List.nth i ds d0) (list_index x (fvs_frm phi)).

Lemma witness_env_spec (rho : ivar -> M.(domain_of_discourse)) (phi : frm L) (x : ivar) (d : M.(domain_of_discourse))
  : satisfies_frm M (upd_env x d (witness_env phi (List.map rho (fvs_frm phi)))) phi <-> satisfies_frm M (upd_env x d rho) phi.
Proof.
  unfold satisfies_frm. apply interpret_frm_ext. intros y FREE. unfold upd_env.
  destruct (B.decide (y = x)); [reflexivity | ].
  rewrite <- fv_is_free_in_frm in FREE. obtain (i & INDEX) with FREE by list_index_complete.
  unfold witness_env. rewrite INDEX. simpl. apply List.nth_error_nth.
  rewrite List.nth_error_map. obtain NTH with INDEX by list_index_sound. now rewrite NTH.
Qed.

Definition witness_request : Type@{Set_u} :=
  (ivar * frm L * list M.(domain_of_discourse))%type.

Definition counterexample (r : witness_request) (d : M.(domain_of_discourse)) : Prop :=
  let '((x, phi), ds) := r in
  let rho := witness_env phi ds in
  satisfies_frm M (upd_env x d rho) phi -> forall e, satisfies_frm M (upd_env x e rho) phi.

Lemma counterexample_exists (r : witness_request)
  : exists d, counterexample r d.
Proof.
  destruct r as [[x phi] ds]. unfold counterexample. set (rho := witness_env phi ds).
  pose proof (classic (exists e, ~ satisfies_frm M (upd_env x e rho) phi)) as [(d & NOT) | ALL].
  - exists d. intros SAT. contradiction.
  - exists d0. intros _ e. apply NNPP. intros NEG. apply ALL. now exists e.
Qed.

(** The leaves name parameters or witness requests. An equality with the
    value of a term already requests a witness for a function or constant,
    as proved in Tarski_Vaught_subuniverse. *)
Section TREES.

Context (A : ensemble M.(domain_of_discourse)) (pick : witness_request -> M.(domain_of_discourse)).

Definition hull_label : Type@{Set_u} :=
  ({ d : M.(domain_of_discourse) | d \in A } + (ivar * frm L))%type.

Definition hull_entry : Type@{Set_u} :=
  (M.(domain_of_discourse) + (ivar * frm L))%type.

Definition hull_value : hull_entry -> M.(domain_of_discourse) :=
  either id (fun _ => d0).

Definition hull_seed : hull_label -> hull_entry :=
  either (fun a => inl (proj1_sig a)) inr.

Definition hull_node (args : list hull_entry) : hull_entry :=
  match args with
  | inr op :: rest => inl (pick (op, List.map hull_value rest))
  | _ => inl d0
  end.

Definition hull_eval (t : B.rose hull_label) : M.(domain_of_discourse) :=
  hull_value (B.eval_rose hull_node hull_seed t).

Definition hull : ensemble M.(domain_of_discourse) :=
  E.image hull_eval E.full.

Lemma hull_in (d : M.(domain_of_discourse))
  : d \in hull <-> (exists t, d = hull_eval t).
Proof.
  unfold hull. rewrite E.in_image_iff. split.
  - intros (t & EQ & _). now exists t.
  - intros (t & EQ). exists t. split; [exact EQ | econs].
Qed.

Corollary hull_seed_subset
  : A \subseteq hull.
Proof.
  intros d IN. rewrite hull_in. exists (B.leaf (inl (@exist _ _ d IN))). reflexivity.
Qed.

Corollary hull_default
  : d0 \in hull.
Proof.
  rewrite hull_in. now exists (B.node []).
Qed.

Lemma hull_representatives (ds : list M.(domain_of_discourse))
  (IN : forall d, List.In d ds -> d \in hull)
  : exists ts : list (B.rose hull_label), List.map hull_eval ts = ds.
Proof.
  induction ds as [ | d ds IH].
  - now exists [].
  - assert (HEAD : d \in hull).
    { apply IN. now left. }
    rewrite hull_in in HEAD. destruct HEAD as [t EQ].
    assert (TAIL : forall e, List.In e ds -> e \in hull).
    { intros e IN'. apply IN. now right. }
    obtain [ts TAIL'] with TAIL by IH. exists (t :: ts). simpl. now rewrite TAIL', EQ.
Qed.

Lemma hull_pick (op : ivar * frm L) (ds : list M.(domain_of_discourse))
  (IN : forall d, List.In d ds -> d \in hull)
  : pick (op, ds) \in hull.
Proof.
  obtain [ts EQ] with IN by hull_representatives. rewrite hull_in.
  exists (B.node (B.leaf (inr op) :: ts)).
  change (pick (op, ds) = pick (op, List.map hull_value (List.map (B.eval_rose hull_node hull_seed) ts))).
  rewrite List.map_map. now rewrite <- EQ.
Qed.

Lemma hull_Tarski_Vaught
  (PICK : forall r, counterexample r (pick r))
  : TarskiVaught_subset M hull.
Proof.
  intros rho IMAGE x phi ALL d. set (ds := List.map rho (fvs_frm phi)).
  assert (IN : forall e, List.In e ds -> e \in hull).
  { intros e IN. unfold ds in IN. rewrite List.in_map_iff in IN.
    destruct IN as (y & <- & _). apply IMAGE.
  }
  pose proof (PICK (x, phi, ds)) as STEP. unfold counterexample in STEP.
  rewrite <- witness_env_spec. apply STEP. unfold ds. rewrite witness_env_spec.
  apply ALL. now apply hull_pick.
Qed.

End TREES.

End WITNESSES.

Section DOWNWARD.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.
Context (kappa : Cardinality.t) (FRM_LE : Cardinality.ofType (frm L) =< kappa).

Lemma hull_bound (A : ensemble M.(domain_of_discourse)) (d0 : M.(domain_of_discourse)) (pick : witness_request -> M.(domain_of_discourse))
  (A_LE : Cardinality.ofType { d : M.(domain_of_discourse) | d \in A } =< kappa)
  : Cardinality.ofType { d : M.(domain_of_discourse) | d \in hull d0 A pick } =< kappa.
Proof.
  transitivity (Cardinality.ofType (B.rose (hull_label A))).
  - apply Cardinal2.Cardinality_ofType_image_le with (f := hull_eval d0 A pick). apply hull_in.
  - pose proof (Cardinal3.Cardinality_exists_ofType kappa) as [K EQ].
    assert (NAT_LE : Cardinality.ofType nat =< Cardinality.ofType K).
    { rewrite EQ. transitivity (Cardinality.ofType (frm L)); [apply FolCardinal.frm_nat_le | exact FRM_LE]. }
    rewrite <- EQ. apply rose_le_infinite; [exact NAT_LE | ].
    apply sum_le_infinite; [exact NAT_LE | now rewrite EQ | ].
    rewrite EQ. transitivity (Cardinality.ofType (frm L)); [ | exact FRM_LE].
    apply HenkinCardinal.ivar_prod_le_frm. reflexivity.
Qed.

Theorem downward_Löwenheim_Skolem_subset (A : ensemble M.(domain_of_discourse))
  (A_LE : Cardinality.ofType { d : M.(domain_of_discourse) | d \in A } =< kappa)
  : exists H : ensemble M.(domain_of_discourse), A \subseteq H /\ isSubuniverse M H /\ TarskiVaught_subset M H /\ Cardinality.ofType { d : M.(domain_of_discourse) | d \in H } =< kappa.
Proof.
  pose proof M.(domain_is_nonempty) as [d0].
  pose proof (counterexample_exists d0) as EXISTS. obtain [pick PICK] with EXISTS by Axiom_of_Choice.
  exists (hull d0 A pick). obtain TV with PICK by hull_Tarski_Vaught.
  splits.
  - apply hull_seed_subset.
  - apply Tarski_Vaught_subuniverse with (d := d0); [apply hull_default | exact TV].
  - exact TV.
  - now apply hull_bound.
Qed.

Theorem downward_Löwenheim_Skolem_substructure (A : ensemble M.(domain_of_discourse))
  (A_LE : Cardinality.ofType { d : M.(domain_of_discourse) | d \in A } =< kappa)
  : exists N : StructureOf L, exists h : N.(domain_of_discourse) -> M.(domain_of_discourse), isElementary N M h /\ A \subseteq E.image h E.full /\ size_of N =< kappa.
Proof.
  obtain (H & SUB & STRUCT & TV & LE) with A_LE by downward_Löwenheim_Skolem_subset.
  exists (induced_structure H STRUCT), (@proj1_sig _ H). splits.
  - now apply Tarski_Vaught_subset_criterion.
  - intros d IN. apply E.In_image with (x := @exist _ _ d (SUB d IN)); [reflexivity | econs].
  - exact LE.
Qed.

Theorem downward_Löwenheim_Skolem_exact (A : ensemble M.(domain_of_discourse))
  (A_LE : Cardinality.ofType { d : M.(domain_of_discourse) | d \in A } =< kappa)
  (LE_M : kappa =< size_of M)
  : exists N : StructureOf L, exists h : N.(domain_of_discourse) -> M.(domain_of_discourse), isElementary N M h /\ A \subseteq E.image h E.full /\ size_of N == kappa.
Proof.
  pose proof (Cardinal3.Cardinality_exists_ofType kappa) as [K EQ].
  rewrite <- EQ in LE_M. destruct LE_M as [f _ INJ].
  set (seed := either (@proj1_sig _ A) (f : K -> M.(domain_of_discourse))).
  set (A' := E.image seed E.full).
  assert (A'_LE : Cardinality.ofType { d : M.(domain_of_discourse) | d \in A' } =< kappa).
  { transitivity (Cardinality.ofType ({ d : M.(domain_of_discourse) | d \in A } + K)).
    - apply Cardinal2.Cardinality_ofType_image_le with (f := seed). intros d.
      change (d \in A' <-> (exists a, d = seed a)). unfold A'. rewrite E.in_image_iff. split.
      + intros (a & SAME & _). now exists a.
      + intros (a & SAME). exists a. split; [exact SAME | econs].
    - rewrite <- EQ. apply sum_le_infinite; [ | now rewrite EQ | reflexivity].
      rewrite EQ. transitivity (Cardinality.ofType (frm L)); [apply FolCardinal.frm_nat_le | exact FRM_LE].
  }
  obtain (H & SUB & STRUCT & TV & LE) with A'_LE by downward_Löwenheim_Skolem_subset.
  exists (induced_structure H STRUCT), (@proj1_sig _ H). splits.
  - now apply Tarski_Vaught_subset_criterion.
  - intros d IN. assert (IN' : d \in H).
    { apply SUB. apply E.In_image with (x := inl (@exist _ _ d IN)); [reflexivity | econs]. }
    apply E.In_image with (x := @exist _ _ d IN'); [reflexivity | econs].
  - apply antisymmetry; [exact LE | ]. rewrite <- EQ.
    assert (IN : forall a : K, f a \in H).
    { intros a. apply SUB. apply E.In_image with (x := inr a); [reflexivity | econs]. }
    apply Cardinal2.Cardinality_ofType_le_ofType with (f := fun a : K => @exist _ _ (f a) (IN a)).
    intros a a' SAME. apply INJ. exact (f_equal (@proj1_sig _ H) SAME).
Qed.

End DOWNWARD.

Section TYPE_PRESERVATION.

Context (N : StructureOf L) (h : M.(domain_of_discourse) -> N.(domain_of_discourse)).
Context (ELEMENTARY : isElementary M N h).

Corollary isElementary_model_type (xs : list ivar) (rho : ivar -> M.(domain_of_discourse)) (phi : scoped_frm L xs)
  : phi \in FolStone.model_type M rho <-> phi \in FolStone.model_type N (fun x => h (rho x)).
Proof.
  exact (ELEMENTARY rho (proj1_sig phi)).
Qed.

Lemma _lift_parameters (xs : list ivar) (rho : ivar -> N.(domain_of_discourse))
  (IMAGE : forall x, List.In x xs -> rho x \in E.image h E.full)
  : exists eta : ivar -> M.(domain_of_discourse), forall x, List.In x xs -> h (eta x) = rho x.
Proof.
  induction xs as [ | x xs IH].
  - pose proof M.(domain_is_nonempty) as [d]. exists (fun _ => d). intros y [].
  - assert (IN : rho x \in E.image h E.full).
    { apply IMAGE. now left. }
    rewrite E.in_image_iff in IN. destruct IN as (d & EQ & _).
    assert (TAIL : forall y, List.In y xs -> rho y \in E.image h E.full).
    { intros y IN. apply IMAGE. now right. }
    obtain (eta & AGREES) with TAIL by IH. exists (upd_env x d eta). intros y IN.
    unfold upd_env. destruct (B.decide (y = x)) as [-> | NE]; [now symmetry | ].
    destruct IN as [EQ' | IN]; [congruence | now apply AGREES].
Qed.

Theorem isElementary_lift_type (xs : list ivar) (rho : ivar -> N.(domain_of_discourse))
  (IMAGE : forall x, List.In x xs -> rho x \in E.image h E.full)
  : exists eta : ivar -> M.(domain_of_discourse), (forall x, List.In x xs -> h (eta x) = rho x) /\ (forall phi : scoped_frm L xs, phi \in FolStone.model_type M eta <-> phi \in FolStone.model_type N rho).
Proof.
  obtain (eta & AGREES) with IMAGE by _lift_parameters. exists eta. split; [exact AGREES | ].
  intros phi. rewrite isElementary_model_type. apply interpret_frm_ext.
  intros x FREE. apply AGREES. exact (proj2_sig phi x FREE).
Qed.

End TYPE_PRESERVATION.

End EXTENSION.

End FolHull.

Module ClassicalFolProofTheory.

Import FolHilbert.
Import FolProofTheory.
Import FolSequent.
Import ListNotations.

Section SEMANTICS.

Context {L : language}.

Corollary entails_implies_entails' (Gamma : ensemble (frm L)) (phi : frm L)
  (VALID : entails Gamma phi)
  : AdvancedFol2.entails' Gamma phi.
Proof.
  intros S _ rho SAT. exact (VALID S rho SAT).
Qed.

Corollary nd_sound (Gamma : ensemble (frm L)) (phi : frm L)
  (PROVE : nd_proves Gamma phi)
  : entails Gamma phi.
Proof.
  now apply HilbertCalculus_sound, nd_proves_implies_proves.
Qed.

Lemma lk_sound (CUT : bool) (n : nat) (Gamma : list (frm L)) (Delta : list (frm L)) (PF : lk_proof CUT n Gamma Delta) (S : isStructureOf L) (rho : ivar -> S.(domain_of_discourse))
  (SAT : forall phi, L.In phi Gamma -> satisfies_frm S rho phi)
  : exists phi, L.In phi Delta /\ satisfies_frm S rho phi.
Proof.
  apply NNPP. intros NONE.
  eapply lk_no_counterexample with (sat := satisfies_frm S) (rho := rho); [ | | | | | exact PF | exact SAT | ].
  - intros rho' phi. apply NNPP.
  - intros rho' phi. reflexivity.
  - intros rho' phi psi. reflexivity.
  - intros rho' x t phi ALL. unfold satisfies_frm. rewrite <- substitution_lemma_frm.
    rewrite <- interpret_frm_ext with (env := upd_env x (interpret_trm S rho' t) rho').
    + exact (ALL (interpret_trm S rho' t)).
    + intros z _. unfold "∘", upd_env, one_subst, cons_subst, nil_subst. destruct (B.decide (z = x)); reflexivity.
  - intros rho' x y phi FREE STEP d.
    rewrite rotate_witness with (y := y).
    + apply STEP. intros psi OUT. now apply not_free_no_effect_on_interpret_frm.
    + rewrite is_free_in_frm_unfold, andb_false_iff, negb_false_iff, Nat.eqb_eq in FREE. exact FREE.
  - intros phi IN H. apply NONE. now exists phi.
Qed.

Corollary eq_axm_valid (c : eq_axm L)
  : entails E.empty (eq_axm_frm c).
Proof.
  apply HilbertCalculus_sound. exists []. split; [easy | ]. econs. apply eq_axm_proof.
Qed.

Theorem lk_proves_sound (Gamma : ensemble (frm L)) (phi : frm L)
  (PROVE : lk_proves Gamma phi)
  : entails Gamma phi.
Proof.
  destruct PROVE as [n ps SUB PF]. intros S rho SAT.
  assert (LEFT : forall psi, L.In psi ps -> satisfies_frm S rho psi).
  { intros psi IN. obtain [HYP | AX] with IN by SUB.
    - now apply SAT.
    - destruct AX as [c <-]. apply eq_axm_valid. intros psi IN'. contradiction.
  }
  obtain (psi & IN & H) with PF LEFT by lk_sound.
  destruct IN as [-> | IN]; [exact H | contradiction].
Qed.

Section CHOICE.

Context `{Axms : ClassicalAxioms (b_AC := true)}.

#[local] Tactic Notation "compare_symbols" :=
  pose proof (AC_implies_inhabited_hasEqDec L.(function_symbols)) as [F];
  pose proof (AC_implies_inhabited_hasEqDec L.(constant_symbols)) as [C];
  pose proof (AC_implies_inhabited_hasEqDec L.(relation_symbols)) as [R].

Corollary nd_proves_iff_proves (Gamma : ensemble (frm L)) (phi : frm L)
  : nd_proves Gamma phi <-> Gamma ⊢ phi.
Proof.
  compare_symbols. now apply nd_proves_iff_proves'.
Qed.

Corollary lk_proves_iff_proves (Gamma : ensemble (frm L)) (phi : frm L)
  : lk_proves Gamma phi <-> Gamma ⊢ phi.
Proof.
  compare_symbols. now apply lk_proves_iff_proves'.
Qed.

Corollary proves_iff_lk_cutfree_proves (Gamma : ensemble (frm L)) (phi : frm L)
  : Gamma ⊢ phi <-> lk_cutfree_proves Gamma phi.
Proof.
  compare_symbols. now apply proves_iff_lk_cutfree_proves'.
Qed.

End CHOICE.

Context `{Axms : ClassicalAxioms (b_AC := true) (b_fun_ext := true) (b_prop_ext := true)}.

Corollary HilbertCalculus_complete_setoid (Gamma : ensemble (frm L)) (phi : frm L)
  (VALID : entails Gamma phi)
  : Gamma ⊢ phi.
Proof.
  apply AdvancedFol2.HilbertCalculus_complete. now apply entails_implies_entails'.
Qed.

Theorem entails_iff_entails' (Gamma : ensemble (frm L)) (phi : frm L)
  : entails Gamma phi <-> AdvancedFol2.entails' Gamma phi.
Proof.
  split; [apply entails_implies_entails' | ]. intros VALID.
  apply HilbertCalculus_sound. now apply AdvancedFol2.HilbertCalculus_complete.
Qed.

Corollary nd_complete (Gamma : ensemble (frm L)) (phi : frm L)
  (VALID : entails Gamma phi)
  : nd_proves Gamma phi.
Proof.
  rewrite nd_proves_iff_proves. now apply HilbertCalculus_complete_setoid.
Qed.

Corollary lk_proves_complete (Gamma : ensemble (frm L)) (phi : frm L)
  (VALID : entails Gamma phi)
  : lk_proves Gamma phi.
Proof.
  rewrite lk_proves_iff_proves. now apply HilbertCalculus_complete_setoid.
Qed.

End SEMANTICS.

End ClassicalFolProofTheory.
